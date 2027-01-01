import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply
import Conjectures.YesMetaSetTheory.JensenSteelCoveringWeaselFirstStepFactor.SupportFactor
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed

/-! # 有限支撑比较值在真实超幂间的传递

从目标元素的真实代表取支撑，构造该支撑的超幂坍塌与到原目标的初等因子。
因子的像由保留支撑上的实际求值刻画。这个局部步骤供 4.23(1) 比较并栈使用。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- A restricted quotient, its collapse, and the factor to the original
ultrapower.  The last two fields say that factorisation preserves values and
that every collapsed element has a finite-support representative. -/
noncomputable def Js_stack_finite_support_ultra_d
    {ω Ω K L X R F J O U A p T V q c C W d Y e B N σ q₀ collapse₀ g : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω K X R)
    (family : Em_source_d ω Ω L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X R F J O U A p T V)
    (limit : Di_limit_d A p T V q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W)
    (he : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d C Y e) : Prop :=
  ∃ H G J₀ O₀ U₀ A₀ p₀ T₀ V₀ c₀ C₀ W₀ b S₀,
    M.MemberSubset B L ∧
    Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F H ∧
    Em_source_d ω Ω B X G ∧
    Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω Ω B X R G J₀ O₀ U₀ A₀ p₀ T₀ V₀ ∧
    Di_limit_d A₀ p₀ T₀ V₀ q₀ C₀ W₀ ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c₀ C₀ W₀ ∧
    Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω O₀ A₀ p₀ T₀ V₀ ∧
    Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ c C₀ C g ∧
    Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ b C₀ N collapse₀ ∧
    Smem_d (kp_pair_l (ZF.modelsKP Z)) b N S₀ ∧ M.TransitiveSet N ∧
    Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d N Y σ ∧
    (∀ a f E E', Ep_repr_d q₀ a f E →
      (Rd_entry_d E E' g ↔ Ep_repr_d q a f E')) ∧
    (∀ a f x, Ep_value_d q₀ collapse₀ a f x →
      ∃ y, Rd_entry_d x y σ ∧ Ep_value_d q e a f y) ∧
    (∀ y, (∃ x, Rd_entry_d x y σ) ↔ ∃ n a D f,
      M.mem n ω ∧ M.mem a J ∧ Fn0_d n B a ∧ Ep_space_d Ω n D ∧
      M.mem f X ∧ Fn0_d D X f ∧ Ep_value_d q e a f y)

/-- An actual target element and a finite-support representative which factors
to it.  The representative uses the same support in both quotients. -/
noncomputable def Js_stack_finite_support_representative_d
    {ω Ω K L X R F J O U A p T V q c C W d Y e B N σ x z q₀ collapse₀ g : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω K X R)
    (family : Em_source_d ω Ω L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X R F J O U A p T V)
    (limit : Di_limit_d A p T V q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W)
    (he : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d C Y e) : Prop :=
  Js_stack_finite_support_ultra_d Z source family coherent full limit model he
    (B := B) (N := N) (σ := σ) (q₀ := q₀) (collapse₀ := collapse₀) (g := g) ∧
  M.mem x N ∧ Rd_entry_d x z σ ∧
  ∃ n a D f E₀ E',
    M.mem n ω ∧ M.mem a J ∧ Fn0_d n B a ∧ Ep_space_d Ω n D ∧
    M.mem f X ∧ Fn0_d D X f ∧
    Ep_repr_d q₀ a f E₀ ∧ Rd_entry_d E₀ E' g ∧ Ep_repr_d q a f E' ∧
    Ep_value_d q₀ collapse₀ a f x ∧ Ep_value_d q e a f z

/-- Values commute with the support factor.  This is the point at which the
original evaluation and the stack-side restricted evaluation are identified. -/
theoremₛ js_stack_support_factor_value_l
    {ω c c₀ b d C C₀ Y N e e₀ g k σ inv q q₀ a f x : M.Domain}
    (hg : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ c C₀ C g)
    (he : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d C Y e)
    (he₀ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ b C₀ N e₀)
    (hkk : ∀ E y, Rd_entry_d E y k ↔
      M.mem E C₀ ∧ ∃ E', Rd_entry_d E E' g ∧ Rd_entry_d E' y e)
    (hσσ : ∀ x y, Rd_entry_d x y σ ↔
      M.mem x N ∧ ∃ E, Rd_entry_d x E inv ∧ Rd_entry_d E y k)
    (hinvEq : ∀ E x, Rd_entry_d x E inv ↔ Rd_entry_d E x e₀)
    (reps : ∀ a f E E', Ep_repr_d q₀ a f E →
      (Rd_entry_d E E' g ↔ Ep_repr_d q a f E'))
    (value : Ep_value_d q₀ e₀ a f x) :
    ∃ y, Rd_entry_d x y σ ∧ Ep_value_d q e a f y := by
  obtain_dep ⟨E, repr₀, Ex⟩ := value
  have hE : M.mem E C₀ := he₀.1.1.input_mem_of_pairMember Ex
  obtain_dep ⟨E', _, EE'⟩ := hg.1.1.2.2 E hE
  have oldRep : Ep_repr_d q a f E' := (reps a f E E' repr₀).mp EE'
  obtain_dep ⟨y, _, E'y⟩ := he.1.1.2.2 E' (hg.1.1.output_mem_of_pairMember EE')
  have Ey : Rd_entry_d E y k := (hkk E y).mpr ⟨hE, E', EE', E'y⟩
  have xN : M.mem x N := he₀.1.1.output_mem_of_pairMember Ex
  exact ⟨y, (hσσ x y).mpr ⟨xN, E, (hinvEq E x).mpr Ex, Ey⟩,
    ⟨E', oldRep, E'y⟩⟩

/-- Choose the support from an actual target representative, restrict the
original system, collapse the restricted quotient, and retain the factor value
of the chosen target element. -/
theoremₛ js_stack_finite_support_representative_l
    {ω Ω K L X R F J O U A p T V q c C W d Y e z : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω K X R)
    (family : Em_source_d ω Ω L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X R F J O U A p T V)
    (limit : Di_limit_d A p T V q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W)
    (wc : Wc_graph_d C W e)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y)
    (he : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d C Y e)
    (zY : M.mem z Y) :
    ∃ B N σ x q₀ collapse₀ g,
      Js_stack_finite_support_representative_d Z source family coherent full limit
        model he (B := B) (N := N) (σ := σ) (x := x) (z := z)
        (q₀ := q₀) (collapse₀ := collapse₀) (g := g) := by
  obtain_dep ⟨E', hE', E'z⟩ := bij.2 z zY
  obtain_dep ⟨n, a, D, f, hn, haJ, ha, space, hfX, hf, oldRep⟩ :=
    ep_repr_surjective_l Z family full limit hE'
  obtainₛ B, read := ⟪x ∈ L | ∃ i, rd_entry0_sat_l(i, x, a)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have below : M.MemberSubset B L := fun x hx => ((read x).mp hx).1
  have haB : Fn0_d n B a :=
    ha.retarget_l fun i x ix => (read x).mpr ⟨(ha.bound_l ix).2, i, ix⟩
  obtain_dep ⟨H, G, J₀, O₀, U₀, A₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, g,
    supports, restricted, family₀, small, limit₀, model₀, elem₀, hg, reps⟩ :=
    ep_support_factor_l Z source family coherent below full limit model
  have wf := wf_of_collapse_l Z (fn0_of_function_l (ZF.modelsKP Z) bij.1.1) wc
  have wf₀ : Wf_rel_d C₀ W₀ := wf_of_map_l Z wf (fn0_of_function_l (ZF.modelsKP Z) hg.1.1)
    (fun E E' r s rel Er E's => (hg.relation_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega model₀ model Er E's).mp rel)
  obtain_dep ⟨_, _, _, N, collapse₀, inv₀, b, S₀, _, _, _, _, tN,
    _, bij₀, targetModel, hc₀, _, inverse, hinv₀, _, _, _⟩ :=
    ep_collapse_l Z source family₀ small limit₀ model₀ elem₀ wf₀
  obtain_dep ⟨k, hk, kk⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z hg he
  obtain_dep ⟨σ, hσ, σspec⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z hinv₀ hk
  have forward {a f x} (value : Ep_value_d q₀ collapse₀ a f x) :
      ∃ y, Rd_entry_d x y σ ∧ Ep_value_d q e a f y :=
    js_stack_support_factor_value_l Z hg he hc₀ kk σspec inverse reps value
  have preimage {m s D' f' E' : M.Domain} (hm : M.mem m ω) (sJ : M.mem s J)
      (hs : Fn0_d m B s) (sp : Ep_space_d Ω m D')
      (hf'X : M.mem f' X) (hf' : Fn0_d D' X f')
      (old : Ep_repr_d q s f' E') :
      ∃ E, Ep_repr_d q₀ s f' E ∧ Rd_entry_d E E' g := by
    obtain_dep ⟨_, _, _, inj⟩ := (full.indices s).mp sJ
    have sJ₀ := (small.indices s).mpr ⟨m, hm, hs, inj⟩
    obtain_dep ⟨E, _, new⟩ := ep_repr_exists_l Z family₀ small limit₀ sJ₀ hs sp hf'X hf'
    exact ⟨E, new, (reps s f' E E' new).mpr old⟩
  have lift {E E' y} (EE' : Rd_entry_d E E' g) (Ey : Rd_entry_d E' y e) :
      ∃ x, M.mem x N ∧ Rd_entry_d E x collapse₀ ∧ Rd_entry_d x y σ := by
    have hE := hg.1.1.input_mem_of_pairMember EE'
    obtain_dep ⟨x, hx, Ex⟩ := bij₀.1.1.2.2 E hE
    exact ⟨x, hx, Ex, (σspec x y).mpr
      ⟨hx, E, (inverse E x).mpr Ex, (kk E y).mpr ⟨hE, E', EE', Ey⟩⟩⟩
  have image (y : M.Domain) : (∃ x, Rd_entry_d x y σ) ↔ ∃ m s D' f',
      M.mem m ω ∧ M.mem s J ∧ Fn0_d m B s ∧ Ep_space_d Ω m D' ∧
      M.mem f' X ∧ Fn0_d D' X f' ∧ Ep_value_d q e s f' y := by
    constructor
    · rintro ⟨x, xy⟩
      obtain_dep ⟨_, E, xE, _⟩ := (σspec x y).mp xy
      have hE := hinv₀.1.1.output_mem_of_pairMember xE
      obtain_dep ⟨m, s, D', f', hm, sJ₀, hs, sp, hf'X, hf', repr₀⟩ :=
        ep_repr_surjective_l Z family₀ small limit₀ hE
      obtain_dep ⟨_, _, _, inj⟩ := (small.indices s).mp sJ₀
      have sJ := (full.indices s).mpr ⟨m, hm, hs.mono_target_l below, inj⟩
      have value₀ : Ep_value_d q₀ collapse₀ s f' x := ⟨E, repr₀, (inverse E x).mp xE⟩
      obtain_dep ⟨y', xy', value⟩ := forward value₀
      have same := hσ.1.1.1.2 x y' y xy' xy
      exact ⟨m, s, D', f', hm, sJ, hs, sp, hf'X, hf', same ▸ value⟩
    · rintro ⟨m, s, D', f', hm, sJ, hs, sp, hf'X, hf', E', old, Ey⟩
      obtain_dep ⟨E, _, EE'⟩ := preimage hm sJ hs sp hf'X hf' old
      obtain_dep ⟨x, _, _, xy⟩ := lift EE' Ey
      exact ⟨x, xy⟩
  obtain_dep ⟨E₀, newRep, E₀E'⟩ := preimage hn haJ haB space hfX hf oldRep
  obtain_dep ⟨x, hx, Ex, xz⟩ := lift E₀E' E'z
  have value₀ : Ep_value_d q₀ collapse₀ a f x := ⟨E₀, newRep, Ex⟩
  have value : Ep_value_d q e a f z := ⟨E', oldRep, E'z⟩
  have ultra : Js_stack_finite_support_ultra_d Z source family coherent full limit model he
      (B := B) (N := N) (σ := σ) (q₀ := q₀) (collapse₀ := collapse₀) (g := g) := by
    refine ⟨H, G, J₀, O₀, U₀, A₀, p₀, T₀, V₀, c₀, C₀, W₀, b, S₀,
      below, supports, restricted, family₀, small, limit₀, model₀, elem₀, hg, hc₀,
      targetModel, tN, hσ, reps, (fun _ _ _ value => forward value), image⟩
  exact ⟨B, N, σ, x, q₀, collapse₀, g, ultra, hx, xz,
    n, a, D, f, E₀, E', hn, haJ, haB, space, hfX, hf, newRep, E₀E', oldRep,
    value₀, value⟩

/-- The representative construction applied to an actual ultrapower step of
the original comparison.  No surjectivity of a stack extension is assumed. -/
theoremₛ js_stack_iteration_extension_representative_l
    {ω Ω K L X R F c d j Y S z : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω K X R)
    (family : Em_source_d ω Ω L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X F)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L F c d j)
    (zY : M.mem z Y) :
    ∃ B N σ x q₀ collapse₀ g J O U A p T V q e b C W,
      ∃ (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X R F J O U A p T V)
        (limit : Di_limit_d A p T V q C W) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b C W)
        (he : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d C Y e),
        Js_stack_finite_support_representative_d Z source family coherent full limit
          model he (J := J) (O := O) (U := U) (A := A) (p := p) (T := T) (V := V)
          (q := q) (c := b) (C := C) (W := W) (d := d) (Y := Y) (e := e)
          (B := B) (N := N) (σ := σ) (x := x) (z := z)
          (q₀ := q₀) (collapse₀ := collapse₀) (g := g) := by
  obtain_dep ⟨X', R', Y', S', J, O, U, A, p, T, V, q, b, C, W, _, e, mx', my', full,
    limit, model, wc, bij, he, _, _, _, _⟩ := ultra
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx'.1 mx.1
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) my'.1 my.1
  obtain_dep ⟨B, N, σ, x, q₀, collapse₀, g, representative⟩ :=
    js_stack_finite_support_representative_l Z source family coherent full limit
      model wc bij he zY
  exact ⟨B, N, σ, x, q₀, collapse₀, g, J, O, U, A, p, T, V, q, e, b, C, W,
    full, limit, model, he, representative⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
