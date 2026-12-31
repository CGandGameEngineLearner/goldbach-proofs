import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoveringTerminalSharedNumbering

/-! # 终端短扩张子的源内坐标单射

支撑坐标先用已有的有限列编号给出源内全纯关系，再以源内有界统一化取出实际函数。
测试坐标先由已有的有限 `κ` 列编号得到 `Kκ → μ` 的单射，再在拥有者源内把该编号
有界限制到实际测试空间 `T`。两个函数都在拥有者源内构造，并且与固定载体 `β`
及固定基数 `μ` 一起送入已有的共同编号消费者。

本文的形式化支撑空间是 `Fseq_space_d I ω B H`，测试空间是
`Ep_space_d κ n T`，即 `Fn0_d n κ` 的全部有限函数。它们不是论文中记为 `H` 的
末模型，也不是论文中记为 `T` 或 `𝒯` 的迭代树。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从源满射中为子空间 `T ⊆ A` 有界选择原像，得到实际的 `T → μ` 单射。

这里只使用满射、载体包含 `β ⊆ μ` 和源内有界统一化；不假设 `T` 或 `b` 已有编号。 -/
theoremₛ js_source_subspace_coordinate_injection_of_surjection_l
    {ω ν K X R μ β A b T : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R)
    (hμ : M.mem μ X) (hβ : M.mem β X) (hb : M.mem b X)
    (number : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) b β A)
    (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) b β A)
    (hβμ : M.MemberSubset β μ)
    (hT : M.mem T X) (hTA : ∀ t, M.mem t T → M.mem t A) :
    ∃ g, M.mem g X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g T μ := by
  obtain_dep ⟨c, model⟩ := source.code
  let ρ : Env M 1 := ⟨fun _ => b, fun _ => b⟩
  let φ : BinarySchema 1 := { code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2) }
  have sat x y : φ.denote ρ x y ↔
      Rd_entry_d y x b := readₛ rd_entry0_sat_l Z.1 ..
  have total : ∀ x, M.mem x T → ∃ y, M.mem y β ∧ φ.denote ρ x y := by
    intro x hx
    obtain_dep ⟨i, hi, hix⟩ := onto x (hTA x hx)
    exact ⟨i, hi, (sat x i).mpr hix⟩
  obtain_dep ⟨g, hg, hfn, select⟩ :=
    sc_uniform_source_l Z source.omega source.transitive model source.theory φ
      (by
        simp only [schema_read, φ]
        exact rd_entry0_delta_l ..)
      ρ (fun _ => hb) hT hβ total
  have hgμ : Fn0_d T μ g :=
    hfn.retarget_l (fun _ y hxy => hβμ y (hfn.bound_l hxy).2)
  refine ⟨g, hg, fn0_function_l (ZF.modelsKP Z) hgμ, ?_⟩
  intro x x' y hx hx'
  exact number.1.2 y x x' ((sat x y).mp (select x y hx))
    ((sat x' y).mp (select x' y hx'))

/-- 有限支撑空间的源内实际坐标单射。

`js_cover_owner_short_support_index_l` 提供由有限列界得到的全纯关系；这里用有界
统一化把该关系变成实际函数，并用原编号的单射性证明新函数单射。 -/
theoremₛ js_cover_owner_short_support_coordinate_injection_l
    {ω κ K O R L F μ n a θ B H : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ L F)
    (hn : M.mem n ω) (support : Fn0_d n L a) (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ j, Rd_entry_d j x a))
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H)
    (hBO : M.mem B O) (hHO : M.mem H O) (hμL : M.mem μ L)
    (oμ : M.IsOrdinal μ) (hωμ : M.MemberSubset ω μ) :
    ∃ f, M.mem f O ∧ Sc_index_d μ H f ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f H μ := by
  have hμO : M.mem μ O := js_cover_owner_short_cardinal_mem_l Z owner locality hμL
  obtain_dep ⟨c, model⟩ := owner.code
  obtain_dep ⟨f₀, hf₀O, idx⟩ :=
    js_cover_owner_short_support_index_l Z owner locality hn support succ cut space
      hBO hHO hμL oμ hωμ
  let ρ : Env M 1 := ⟨fun _ => f₀, fun _ => f₀⟩
  let φ : BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  have sat x y : φ.denote ρ x y ↔ Rd_entry_d x y f₀ :=
    readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨f, hfO, hfn, select⟩ :=
    sc_uniform_source_l Z owner.omega owner.transitive model owner.theory φ (by
        simp only [schema_read, φ]
        exact rd_entry0_delta_l ..)
      ρ (fun _ => hf₀O) hHO hμO (fun x hx => by
        obtain_dep ⟨y, hy, hxy⟩ := idx.total x hx
        exact ⟨y, hy, (sat x y).mpr hxy⟩)
  have hf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f H μ := by
    refine ⟨fn0_function_l (ZF.modelsKP Z) hfn, ?_⟩
    intro x x' y hx hx'
    exact idx.injective x (hfn.bound_l hx).1 x' (hfn.bound_l hx').1 y
      (hfn.bound_l hx).2
      ((sat x y).mp (select x y hx))
      ((sat x' y).mp (select x' y hx'))
  exact ⟨f, hfO, Sc_index_d.of_injection_l (ZF.modelsKP Z) oμ hf, hf⟩

/-- 实际终端短扩张子的支撑与测试坐标单射，以及共同编号所需的固定数据。

支撑空间是实际短因子中的 `H = Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H`；测试空间是同一有限支撑
长度 `n` 的实际扩张子测试空间 `T = Ep_space_d κ n T`。已有有限列编号给出
`Kκ → μ` 的单射且 `T ⊆ Kκ`；在拥有者源内对该编号作有界统一化，即得实际的
`T → μ` 单射。 -/
theoremₛ js_cover_owner_short_terminal_coordinate_injections_l
    {ω μ K' W S K O R F H T c d j χ χ' β A b κ L n a θ B : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' W S)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W S) (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d O R)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W O j) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W j χ χ')
    (hμχ : M.mem μ χ) (hβχ : M.mem β χ)
    (hAW : M.mem A W) (power : Source_d W μ A) (hbW : M.mem b W)
    (number : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) b β A) (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) b β A)
    (hωμ : M.MemberSubset ω μ) (hβμ : M.MemberSubset β μ)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ L F)
    (hn : M.mem n ω) (support : Fn0_d n L a) (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ i, Rd_entry_d i x a))
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H)
    (hBO : M.mem B O) (hHO : M.mem H O) (hμL : M.mem μ L)
    (oμ : M.IsOrdinal μ) (hκμ : M.MemberSubset κ μ)
    (spaceT : Ep_space_d κ n T) :
    ∃ f g, M.mem f O ∧ M.mem g O ∧ M.mem T O ∧
      Sc_index_d μ H f ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f H μ ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g T μ ∧
      M.mem μ W ∧ M.mem μ O ∧ Rd_entry_d μ μ j ∧
      M.mem β W ∧ M.mem β O ∧ Rd_entry_d β β j ∧
      M.mem A W ∧ M.mem A O ∧ Rd_entry_d A A j ∧
      M.mem b W ∧ M.mem b O := by
  have hμW : M.mem μ W := root.cardinal_mem
  have hμfix : Rd_entry_d μ μ j := critical.fixed μ hμχ
  have hμO : M.mem μ O := compare.1.1.output_mem_of_pairMember hμfix
  have hβfix : Rd_entry_d β β j := critical.fixed β hβχ
  have hβW : M.mem β W := compare.1.1.input_mem_of_pairMember hβfix
  have hβO : M.mem β O := compare.1.1.output_mem_of_pairMember hβfix
  obtain_dep ⟨hAO, _, hAfix, fixedMember, _⟩ :=
    compare.enumerated_power_fixed_l Z owner.omega root.transitive owner.transitive
      rootModel ownerModel hμfix
      (fun x hx => critical.fixed x (critical.ordinal.transitive μ hμχ x hx))
      hβfix
      (fun i hi => critical.fixed i (critical.ordinal.transitive μ hμχ i (hβμ i hi)))
      hAW power hbW (fn0_of_function_l (ZF.modelsKP Z) number) onto
  have hbfix : Rd_entry_d b b j :=
    Smap_d.fixed_function_l Z root.omega root.transitive owner.transitive
      rootModel ownerModel compare hβfix
      (fun i hi => critical.fixed i (critical.ordinal.transitive β hβχ i hi))
      hAW hbW (fn0_of_function_l (ZF.modelsKP Z) number)
      (fun _ y hxy => fixedMember y (number.output_mem_of_pairMember hxy))
  have hbO : M.mem b O := compare.1.1.output_mem_of_pairMember hbfix
  obtain_dep ⟨f, hfO, idxH, hf⟩ :=
    js_cover_owner_short_support_coordinate_injection_l Z owner locality hn support succ cut
      space hBO hHO hμL oμ hωμ
  have ord := locality.ordinals_l (ZF.modelsKP Z) owner.transitive owner.code
  obtain_dep ⟨_, hκO, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp locality
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  obtain_dep ⟨_, ownerκ⟩ := owner.rebase_l hκO (ord.1.transitive ω pre.1.2.2.1)
    (sc_ordinal_small_l Z owner.omega owner.transitive ownerModel owner.theory hκO ord.1)
  have hTO : M.mem T O := ownerκ.space_mem_l Z hn spaceT
  obtain_dep ⟨Kκ, g₀, _, hg₀O, _, idxκ, subκ⟩ :=
    js_cover_owner_short_test_space_index_l Z owner locality hμL oμ hωμ hκμ
  have hTKκ : M.MemberSubset T Kκ := subκ n T hn spaceT
  obtain_dep ⟨_, model⟩ := owner.code
  let ρ : Env M 1 := ⟨fun _ => g₀, fun _ => g₀⟩
  let φ : BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  have sat x y : φ.denote ρ x y ↔ Rd_entry_d x y g₀ :=
    readₛ rd_entry0_sat_l Z.1 ..
  have hg_exists : ∃ g, M.mem g O ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g T μ := by
    obtain_dep ⟨g, hgO, hfn, select⟩ :=
      sc_uniform_source_l Z owner.omega owner.transitive model owner.theory φ
        (by
          simp only [schema_read, φ]
          exact rd_entry0_delta_l ..)
        ρ (fun _ => hg₀O) hTO hμO (fun x hx => by
          obtain_dep ⟨y, hy, hxy⟩ := idxκ.total x (hTKκ x hx)
          exact ⟨y, hy, (sat x y).mpr hxy⟩)
    refine ⟨g, hgO, ⟨fn0_function_l (ZF.modelsKP Z) hfn, ?_⟩⟩
    intro x x' y hx hx'
    have hxT : M.mem x T := (hfn.bound_l hx).1
    have hx'T : M.mem x' T := (hfn.bound_l hx').1
    exact idxκ.injective x (hTKκ x hxT) x' (hTKκ x' hx'T) y
      (hfn.bound_l hx).2
      ((sat x y).mp (select x y hx))
      ((sat x' y).mp (select x' y hx'))
  obtain_dep ⟨g, hgO, hg⟩ := hg_exists
  exact ⟨f, g, hfO, hgO, hTO, idxH, hf, hg, hμW, hμO, hμfix,
    hβW, hβO, hβfix, hAW, hAO, hAfix, hbW, hbO⟩

/-- 实际终端坐标单射的共同编号消费者。

本定理把上一生产者返回的实际 `f : H → μ`、`g : T → μ`、载体 `β` 的成员资格与
固定性，以及固定 `μ`，直接送入 `js_cover_owner_short_extender_shared_numbering_l`。
随后只在根模型 `W` 中解码同一个码，得到论文末段所需的序数标签图。 -/
theoremₛ js_cover_owner_short_terminal_shared_numbering_l
    {ω μ K' W S K O R F H T c d j χ χ' β A b κ L n a θ B : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' W S)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W S) (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d O R)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W O j) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W j χ χ')
    (hμχ : M.mem μ χ) (hβχ : M.mem β χ)
    (hAW : M.mem A W) (power : Source_d W μ A) (hbW : M.mem b W)
    (number : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) b β A) (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) b β A)
    (hωμ : M.MemberSubset ω μ) (hβμ : M.MemberSubset β μ)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ L F)
    (hn : M.mem n ω) (support : Fn0_d n L a) (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ i, Rd_entry_d i x a))
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H)
    (hBO : M.mem B O) (hHO : M.mem H O) (hμL : M.mem μ L)
    (oμ : M.IsOrdinal μ) (hκμ : M.MemberSubset κ μ)
    (spaceT : Ep_space_d κ n T) :
    ∃ Γ P C q f g, M.mem Γ W ∧ M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) Γ ∧
      (∀ z, M.mem z Γ ↔ M.mem z P ∧ ∃ r, M.mem r C ∧ Rd_entry_d z r q) ∧
      (∀ α, M.mem α μ → ∃ S, M.mem S W ∧ M.MemberSubset S μ ∧
        ∀ β', M.mem β' μ →
          (M.mem β' S ↔ ∃ z, KPair_d M z α β' ∧ M.mem z Γ)) ∧
      (∀ p t, M.mem p H → M.mem t T →
        ((∃ U, Rd_entry_d p U F ∧ M.mem t U) ↔
          ∃ α β z, Rd_entry_d p α f ∧ Rd_entry_d t β g ∧
            KPair_d M z α β ∧ M.mem z Γ)) ∧
      M.mem f O ∧ M.mem g O ∧ M.mem T O ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f H μ ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g T μ ∧
      M.mem μ W ∧ M.mem μ O ∧ Rd_entry_d μ μ j := by
  obtain_dep ⟨f, g, hfO, hgO, hTO, _, hf, hg,
    hμW, hμO, hμfix, _, _, _, _, _, _, _, _⟩ :=
    js_cover_owner_short_terminal_coordinate_injections_l Z owner root rootModel ownerModel
      compare critical hμχ hβχ hAW power hbW number onto hωμ hβμ locality hn support succ cut
      space hBO hHO hμL oμ hκμ spaceT
  obtain_dep ⟨_, _, _, hFO, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp locality
  obtain_dep ⟨C, e, D, P, q, hCW, hCO, hCfix, heO, hDO, productD, numberE,
    hPW, hPO, hqW, hqO, productP, numberQ, hPfix, hqfix, sub, decode, common⟩ :=
    js_cover_owner_short_extender_shared_numbering_l Z owner root rootModel ownerModel compare
      critical hμχ hβχ hAW power hbW number onto hωμ hFO hHO hTO hfO hgO
      hf.1 hf.2 hg.1 hg.2
  obtain_dep ⟨Γ, hΓW, rel, rows, sections, equations⟩ :=
    js_cover_owner_short_extender_code_decode_l Z root hCW hqW hPW productP numberQ
      productD numberE hf.1 hf.2 hg.1 hg.2 decode common
  exact ⟨Γ, P, C, q, f, g, hΓW, rel, rows, sections, equations,
    hfO, hgO, hTO, hf, hg, hμW, hμO, hμfix⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
