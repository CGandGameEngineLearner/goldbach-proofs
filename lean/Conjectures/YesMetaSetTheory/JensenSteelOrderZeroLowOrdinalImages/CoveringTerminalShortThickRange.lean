import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CoveringTerminalShortFactorRows
import Conjectures.YesMetaSetTheory.JensenSteelThickHullIntersectionCollapse.ThickFilter
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SeedCollapse
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed

/-! # 原比较的厚种子进入指定短因子

原常值箭头通过指定短超幂分解。原比较的厚种子和每个长代表的值域界
进入短因子值域。保留支撑给出参数和覆盖段的原像，传递性识别覆盖段。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_short_factor_fixed_l
    {ω ν K X R L F B F₀ θ μ support J O U A p T V q C W Y e
      J₀ O₀ U₀ A₀ p₀ T₀ V₀ q₀ C₀ W₀ N e₀ σ : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R)
    (family : Em_source_d ω ν L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν L X F)
    (atoms : Ea_atoms_d ω ν L F) (normal : En_source_d ω ν L X F)
    (oν : M.IsOrdinal ν) (oL : M.IsOrdinal L) (oμ : M.IsOrdinal μ)
    (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ k, Rd_entry_d k x support))
    (tN : M.TransitiveSet N) (tY : M.TransitiveSet Y) (μY : M.mem μ Y)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν L X R F J O U A p T V) (limit : Di_limit_d A p T V q C W)
    (collapse : Wc_graph_d C W e) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y)
    (shortFamily : Em_source_d ω ν B X F₀)
    (short : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν B X R F₀ J₀ O₀ U₀ A₀ p₀ T₀ V₀)
    (shortLimit : Di_limit_d A₀ p₀ T₀ V₀ q₀ C₀ W₀)
    (shortFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e₀ C₀ N)
    (factor : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) σ N Y)
    (member : ∀ {a b x y}, Rd_entry_d a x σ → Rd_entry_d b y σ →
      (M.mem a b ↔ M.mem x y))
    (values : ∀ a f x y, Ep_value_d q₀ e₀ a f x →
      (Rd_entry_d x y σ ↔ Ep_value_d q e a f y))
    (back : ∀ {n a f y}, Fn0_d n B a → Ep_value_d q e a f y →
      ∃ x, Ep_value_d q₀ e₀ a f x ∧ Rd_entry_d x y σ) :
    ∀ x, M.mem x θ → Rd_entry_d x x σ := by
  have below : M.MemberSubset B L := fun x hx => ((cut x).mp hx).1
  obtain_dep ⟨θ', oθ', succ'⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oμ
  have oθ : M.IsOrdinal θ := (Structure.SuccessorOf.eq Z.1 succ' succ) ▸ oθ'
  have seeds := (ep_seed_collapse_l Z root oν.transitive oL.transitive family coherent atoms normal
    full limit collapse (fn0_of_function_l (ZF.modelsKP Z) bij.1.1)).2
  have covered x (hx : M.mem x θ) : ∃ v, Rd_entry_d v x σ := by
    have xOr : M.mem x μ ∨ x = μ := ((succ x).mp hx).imp id (Z.1.eq_of_same_members x μ)
    by_cases μL : M.mem μ L
    · have xL := xOr.elim (oL.transitive μ μL x) (fun eq => eq.symm ▸ μL)
      have xB := (cut x).mpr ⟨xL, Or.inl hx⟩
      obtain_dep ⟨E₀, hE₀, n, a, k, D, f, ha, kx, space, coord, repr₀⟩ :=
        ep_seed_exists_l Z root shortFamily short shortLimit xB
      obtain_dep ⟨v, hv, E₀v⟩ := shortFn.2.2 E₀ hE₀
      obtain_dep ⟨y, _, vy⟩ := factor.1.2.2 v hv
      obtain_dep ⟨E, repr, Ey⟩ :=
        (values a f v y ⟨E₀, repr₀, E₀v⟩).mp vy
      have Ex := seeds x E ⟨n, a, k, D, f, ha.mono_target_l below, kx, space, coord, repr⟩
      exact ⟨v, bij.1.1.1.2 E y x Ey Ex ▸ vy⟩
    · have Lμ : M.MemberSubset L μ := by
        rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oL oμ with eq | lt | gt
        · exact fun x hx => eq ▸ hx
        · exact oμ.transitive L lt
        · exact (μL gt).elim
      have LB : M.MemberSubset L B := fun x hx =>
        (cut x).mpr ⟨hx, Or.inl ((succ x).mpr (Or.inl (Lμ x hx)))⟩
      have xY := xOr.elim (tY μ μY x) (fun eq => eq.symm ▸ μY)
      obtain_dep ⟨E, hE, Ex⟩ := bij.2 x xY
      obtain_dep ⟨_, a, _, f, _, _, ha, _, _, _, repr⟩ :=
        ep_repr_surjective_l Z family full limit hE
      obtain_dep ⟨v, _, vx⟩ := back (ha.mono_target_l LB) ⟨E, repr, Ex⟩
      exact ⟨v, vx⟩
  exact (mem_embedding_fixed_l Z tN factor (fun _ _ _ _ ab cd => member ab cd)
    oθ.transitive covered).2

/-- 每个长超幂元素属于一个原常值像。界取自该元素的实际源函数的值域。 -/
private theoremₛ js_cover_long_constant_bounds_l
    {ω ν K X R L F J O U A p T V q C W b Y S d e i j : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R) (family : Em_source_d ω ν L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν L X R F J O U A p T V)
    (limit : Di_limit_d A p T V q C W) (quotient : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b C W)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (collapse : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d C Y e)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y)
    (constants : Ep_constants_d X q i)
    (longArrow : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y) (longComp : It_comp_d i e j) :
    ∀ y, M.mem y Y → ∃ x z, Rd_entry_d x z j ∧ M.mem y z := by
  intro y hy
  obtain_dep ⟨E, hE, Ey⟩ := bij.2 y hy
  obtain_dep ⟨n, a, D, f, hn, _, ha, space, hf, ff, repr⟩ :=
    ep_repr_surjective_l Z family full limit hE
  obtain_dep ⟨_, code⟩ := root.code
  obtain_dep ⟨P, hP, range⟩ := sc_range_source_l Z root.omega root.transitive code root.theory hf
  have bounded : Fn0_d D P f := ff.retarget_l fun s u su => (range u).mpr ⟨s, su⟩
  obtain_dep ⟨Q, _, PQ⟩ := longArrow.2.2 P hP
  obtain_dep ⟨E', PE', E'Q⟩ := (longComp.2 P Q).mp PQ
  obtain_dep ⟨u, _, B, g, _, _, sg, constant, gB, pair, uE'⟩ := constants P E' PE'
  have inside : Rd_entry_d E E' W := ep_repr_bound_mem_l Z root family full limit
    (sg.function_l root.transitive) constant ⟨u, B, pair, gB, uE'⟩ hP hn ha space bounded repr
  have yQ := (collapse.relation_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega quotient target.1 Ey E'Q).mp inside
  exact ⟨P, Q, PQ, ((target.2 y Q).mp yQ).2.2⟩

/-- 在给定的两份传递呈示上，短因子保留覆盖段和原有限参数。原比较中的厚集
    和长超幂的各个常值界通过原常值图的交换式逐点进入该因子值域。 -/
theoremₛ js_cover_short_thick_factor_l
    {ω ν K X R c L F B F₀ H J O U A p T V q C W b Y S d e i j
      J₀ O₀ U₀ A₀ p₀ T₀ V₀ q₀ C₀ W₀ b₀ N S₀ d₀ e₀ i₀ j₀
      θ μ n a f z Γ height τ allowed : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R) (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω ν L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν L X F)
    (atoms : Ea_atoms_d ω ν L F) (normal : En_source_d ω ν L X F)
    (oν : M.IsOrdinal ν) (oL : M.IsOrdinal L) (oμ : M.IsOrdinal μ)
    (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ k, Rd_entry_d k x a))
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F₀ F H)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν L X R F J O U A p T V)
    (limit : Di_limit_d A p T V q C W) (quotient : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b C W)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (collapse : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d C Y e)
    (oldCollapse : Wc_graph_d C W e) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y)
    (constantMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) i X C) (constants : Ep_constants_d X q i)
    (longArrow : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y) (longComp : It_comp_d i e j)
    (short : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν B X R F₀ J₀ O₀ U₀ A₀ p₀ T₀ V₀)
    (shortLimit : Di_limit_d A₀ p₀ T₀ V₀ q₀ C₀ W₀)
    (shortQuotient : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₀ C₀ W₀)
    (shortTarget : Smem_d (kp_pair_l (ZF.modelsKP Z)) d₀ N S₀) (shortCollapse : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₀ d₀ C₀ N e₀)
    (shortBij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e₀ C₀ N)
    (shortConstants : Ep_constants_d X q₀ i₀)
    (shortArrow : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j₀ X N) (shortComp : It_comp_d i₀ e₀ j₀)
    (tN : M.TransitiveSet N) (tY : M.TransitiveSet Y) (μY : M.mem μ Y)
    (ha : Fn0_d n L a) (parameter : Ep_value_d q e a f z)
    (originalThick : Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y height τ allowed Γ)
    (originalImage : ∀ y, M.mem y Γ → ∃ x, Rd_entry_d x y j) :
    ∃ σ ran v, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d₀ d N Y σ ∧ It_comp_d j₀ σ j ∧
      M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) ran σ ∧ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y height τ allowed ran ∧
      (∀ x, M.mem x θ → Rd_entry_d x x σ) ∧
      Ep_value_d q₀ e₀ a f v ∧ Rd_entry_d v z σ ∧
      (∀ a f x y, Ep_value_d q₀ e₀ a f x → (Rd_entry_d x y σ ↔ Ep_value_d q e a f y)) ∧
      (∀ x, M.mem x N → ∃ a f, Ep_value_d q₀ e₀ a f x) ∧
      ∀ y, M.mem y Y → ∃ x z, Rd_entry_d x z σ ∧ M.mem y z := by
  have below : M.MemberSubset B L := fun x hx => ((cut x).mp hx).1
  obtain_dep ⟨σ, factor, comp, shortFamily, values, back⟩ :=
    js_cover_short_factor_rows_l Z root rootModel family coherent below supports restriction
      full limit quotient target collapse constantMap constants longArrow longComp
      short shortLimit shortQuotient shortTarget shortCollapse shortBij shortConstants shortArrow shortComp
  have fixed := js_cover_short_factor_fixed_l Z root family coherent atoms normal oν oL oμ succ cut
    tN tY μY full limit oldCollapse bij shortFamily short shortLimit shortBij.1.1 factor.1
    (fun ab cd => factor.member_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega shortTarget target ab cd) values back
  have haB : Fn0_d n B a :=
    ha.retarget_l fun k x kx => (cut x).mpr ⟨(ha.bound_l kx).2, Or.inr ⟨k, kx⟩⟩
  obtain_dep ⟨v, vValue, vz⟩ := back haB parameter
  have fn := factor.1.1
  obtainₛ ran, range := ⟪ranₛ(σ)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have thick : Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y height τ allowed ran := by
    obtain_dep ⟨_, C, strong, sub⟩ := originalThick
    refine ⟨?_, C, strong, ?_⟩
    · intro y hy
      obtain_dep ⟨x, xy⟩ := (range y).mp hy
      exact factor.1.1.output_mem_of_pairMember xy
    · intro y hy
      obtain_dep ⟨x, xy⟩ := originalImage y (sub y hy)
      obtain_dep ⟨u, _, uy⟩ := (comp.2 x y).mp xy
      exact (range y).mpr ⟨u, uy⟩
  have represented x (hx : M.mem x N) : ∃ a f, Ep_value_d q₀ e₀ a f x := by
    obtain_dep ⟨E, hE, Ex⟩ := shortBij.2 x hx
    obtain_dep ⟨_, a, _, f, _, _, _, _, _, _, repr⟩ :=
      ep_repr_surjective_l Z shortFamily short shortLimit hE
    exact ⟨a, f, E, repr, Ex⟩
  have cofinal y (hy : M.mem y Y) : ∃ x z, Rd_entry_d x z σ ∧ M.mem y z := by
    obtain_dep ⟨x, z, xz, yz⟩ := js_cover_long_constant_bounds_l Z root family full limit
      quotient target collapse bij constants longArrow longComp y hy
    obtain_dep ⟨u, _, uz⟩ := (comp.2 x z).mp xz
    exact ⟨u, z, uz, yz⟩
  exact ⟨σ, ran, v, factor, comp, range, thick, fixed, vValue, vz, values, represented, cofinal⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
