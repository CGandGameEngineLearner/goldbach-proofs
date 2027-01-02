import Conjectures.YesMetaSetTheory.JensenSteelSupportRestrictionFactor.SupportFactor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.UltraCertificate
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Value
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember

/-! # 指定长短超幂的代表对应

短支撑限制作用于给定的两个传递呈示。保持同一个支撑和同一个源函数，
并在原常值箭头与短常值箭头之间给出交换图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 把原支撑限制的定向极限因子移到指定的短、长坍塌。实际因子保存
    同一代表，覆盖所有保留支撑的原值，并与两条常值箭头交换。 -/
theoremₛ js_cover_short_factor_rows_l
    {ω ν K X R c L F B F₀ H J O U A p T V q C W b Y S d e i j
      J₀ O₀ U₀ A₀ p₀ T₀ V₀ q₀ C₀ W₀ b₀ N S₀ d₀ e₀ i₀ j₀ : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R) (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω ν L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν L X F)
    (below : M.MemberSubset B L) (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H)
    (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F₀ F H)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν L X R F J O U A p T V)
    (limit : Di_limit_d A p T V q C W) (quotient : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b C W)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (collapse : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d C Y e)
    (constantMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) i X C) (constants : Ep_constants_d X q i)
    (longArrow : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y) (longComp : It_comp_d i e j)
    (short : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν B X R F₀ J₀ O₀ U₀ A₀ p₀ T₀ V₀)
    (shortLimit : Di_limit_d A₀ p₀ T₀ V₀ q₀ C₀ W₀)
    (shortQuotient : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₀ C₀ W₀)
    (shortTarget : Smem_d (kp_pair_l (ZF.modelsKP Z)) d₀ N S₀) (shortCollapse : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₀ d₀ C₀ N e₀)
    (shortBij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e₀ C₀ N)
    (shortConstants : Ep_constants_d X q₀ i₀)
    (shortArrow : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j₀ X N) (shortComp : It_comp_d i₀ e₀ j₀) :
    ∃ σ, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d₀ d N Y σ ∧ It_comp_d j₀ σ j ∧ Em_source_d ω ν B X F₀ ∧
      (∀ a f x y, Ep_value_d q₀ e₀ a f x →
        (Rd_entry_d x y σ ↔ Ep_value_d q e a f y)) ∧
      ∀ {n a f y}, Fn0_d n B a → Ep_value_d q e a f y →
        ∃ x, Ep_value_d q₀ e₀ a f x ∧ Rd_entry_d x y σ := by
  obtain_dep ⟨H', F', J', O', U', A', p', T', V', q', b', C', W', g,
    supports', restriction', family₀, system', limit', quotient', _, gMap, gRep⟩ :=
    ep_support_factor_l Z root family coherent below full limit quotient
  have sameH : H' = H := Z.1.eq_of_same_members H' H fun a =>
    (supports' a).trans (supports a).symm
  subst H'
  have sameF : F' = F₀ := Structure.IsRestrictionOf.eq Z.1 restriction' restriction
  subst F'
  obtain_dep ⟨h, hInj, hRel, hRep⟩ :=
    ep_inclusion_l Z rootModel rootModel (fun _ hx => hx) family₀ family₀
      short shortLimit system' limit'
  have onto E' (hE' : M.mem E' C') : ∃ E, M.mem E C₀ ∧ Rd_entry_d E E' h := by
    obtain_dep ⟨_, a, _, f, _, haJ, ha, space, hf, ff, repr'⟩ :=
      ep_repr_surjective_l Z family₀ system' limit' hE'
    obtain_dep ⟨E, hE, repr⟩ := ep_repr_exists_l Z family₀ short shortLimit
      ((short.indices a).mpr ((system'.indices a).mp haJ)) ha space hf ff
    exact ⟨E, hE, (hRep a f E E' repr).mpr repr'⟩
  have hMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₀ b' C₀ C' h :=
    smap_of_iso_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega shortQuotient quotient' ⟨hInj, onto⟩ hRel
  obtain_dep ⟨k, kMap, kRead⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z hMap gMap
  have kRep {a f E E'} (repr : Ep_repr_d q₀ a f E) :
      Rd_entry_d E E' k ↔ Ep_repr_d q a f E' := by
    constructor
    · intro edge
      obtain_dep ⟨_, P, hEP, gPE'⟩ := (kRead E E').mp edge
      exact (gRep a f P E' ((hRep a f E P repr).mp hEP)).mp gPE'
    · intro old
      have hE : M.mem E C₀ := by
        obtain_dep ⟨u, _, _, _, uE⟩ := repr
        exact (shortLimit.projection.bound_l uE).2
      obtain_dep ⟨P, _, hEP⟩ := hInj.1.2.2 E hE
      exact (kRead E E').mpr ⟨hE, P, hEP,
        (gRep a f P E' ((hRep a f E P repr).mp hEP)).mpr old⟩
  obtain_dep ⟨inv, invBij, inverse⟩ := ZF.exists_inverseBijectionWithPairs Z (kp_pair_l (ZF.modelsKP Z)) shortBij
  have invMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d₀ b₀ N C₀ inv :=
    smap_of_iso_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega shortTarget.1 shortQuotient invBij
      (fun x y E E' xE yE' => (shortCollapse.relation_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega
        shortQuotient shortTarget.1 ((inverse x E).mp xE) ((inverse y E').mp yE')).symm)
  obtain_dep ⟨aMap, aElementary, aRead⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z kMap collapse
  obtain_dep ⟨σ, factor, factorRead⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z invMap aElementary
  have graph {E x y} (Ex : Rd_entry_d E x e₀) :
      Rd_entry_d x y σ ↔ ∃ E', Rd_entry_d E E' k ∧ Rd_entry_d E' y e := by
    constructor
    · intro xy
      obtain_dep ⟨_, P, xP, Py⟩ := (factorRead x y).mp xy
      obtain_dep ⟨_, E', PE', E'y⟩ := (aRead P y).mp Py
      have eq := invBij.1.1.1.2 x P E xP ((inverse x E).mpr Ex)
      exact ⟨E', eq ▸ PE', E'y⟩
    · rintro ⟨E', EE', E'y⟩
      exact (factorRead x y).mpr ⟨shortBij.1.1.output_mem_of_pairMember Ex, E,
        (inverse x E).mpr Ex,
        (aRead E y).mpr ⟨shortBij.1.1.input_mem_of_pairMember Ex, E', EE', E'y⟩⟩
  have values a f x y (small : Ep_value_d q₀ e₀ a f x) :
      Rd_entry_d x y σ ↔ Ep_value_d q e a f y := by
    obtain_dep ⟨E, repr, Ex⟩ := small
    constructor
    · intro xy
      obtain_dep ⟨E', EE', E'y⟩ := (graph Ex).mp xy
      exact ⟨E', (kRep repr).mp EE', E'y⟩
    · intro long
      obtain_dep ⟨E', repr', E'y⟩ := long
      exact (graph Ex).mpr ⟨E', (kRep repr).mpr repr', E'y⟩
  have commute x v y (xv : Rd_entry_d x v j₀) (vy : Rd_entry_d v y σ) :
      Rd_entry_d x y j := by
    obtain_dep ⟨E₀, xE₀, E₀v⟩ := (shortComp.2 x v).mp xv
    obtain_dep ⟨u, a, P, f, _, _, sf, fc, hfP, pair, uE⟩ := shortConstants x E₀ xE₀
    obtain_dep ⟨E, repr, Ey⟩ :=
      (values a f v y ⟨E₀, ⟨u, P, pair, hfP, uE⟩, E₀v⟩).mp vy
    obtain_dep ⟨E', _, xE'⟩ := constantMap.2.2 x (shortArrow.input_mem_of_pairMember xv)
    obtain_dep ⟨w, a', P', f', _, _, sf', fc', hf'P, pair', wE'⟩ := constants x E' xE'
    have same : E = E' := ep_repr_constant_l Z root family full limit
      (sf.function_l root.transitive) (sf'.function_l root.transitive) fc fc'
      repr ⟨w, P', pair', hf'P, wE'⟩
    exact (longComp.2 x y).mpr ⟨E', xE', same ▸ Ey⟩
  have comp : It_comp_d j₀ σ j := by
    refine ⟨longComp.1, fun x y => ⟨?_, fun ⟨v, xv, vy⟩ => commute x v y xv vy⟩⟩
    intro xy
    obtain_dep ⟨v, hv, xv⟩ := shortArrow.2.2 x (longArrow.input_mem_of_pairMember xy)
    obtain_dep ⟨z, _, vz⟩ := factor.1.1.2.2 v hv
    exact ⟨v, xv, longArrow.1.2 x z y (commute x v z xv vz) xy ▸ vz⟩
  refine ⟨σ, factor, comp, family₀, values, ?_⟩
  intro n a f y ha value
  obtain_dep ⟨E, repr, Ey⟩ := value
  obtain_dep ⟨hf, m, hm, ha', D, space, ff⟩ := repr.source_l Z family full limit
  have same := ha'.domain_eq_l Z.1 ha
  subst m
  obtain_dep ⟨_, _, _, inj⟩ := (full.indices a).mp (repr.index_l Z full limit)
  have haJ := (short.indices a).mpr ⟨n, hm, ha, inj⟩
  obtain_dep ⟨E₀, hE₀, repr₀⟩ := ep_repr_exists_l Z family₀ short shortLimit haJ ha space hf ff
  obtain_dep ⟨x, _, E₀x⟩ := shortBij.1.1.2.2 E₀ hE₀
  have value₀ : Ep_value_d q₀ e₀ a f x := ⟨E₀, repr₀, E₀x⟩
  exact ⟨x, value₀, (values a f x y value₀).mpr ⟨E, repr, Ey⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
