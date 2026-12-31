import YesMetaZFC.Model.SetTheory.Internal.Isomorphism
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimitRows
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Construction

/-! # Claim 5.23 的下部成员初段复制 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 第 114 轮的同一张限制图在两侧实际成员模型上保持全部内部公式。
    双射给出两侧的量词见证，原比较给出成员原子的保持和反映。 -/
theoremₛ js_cover_downstairs_initial_segment_elementary_l
    {ω c d X R Y S π b b' U R₀ V S₀ k : M.Domain}
    (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (lowSource : Smem_d (kp_pair_l (ZF.modelsKP Z)) b U R₀) (lowTarget : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' V S₀)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V) (restrict : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) k π U) :
    Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' U V k := by
  apply smap_of_iso_l (kp_pair_l (ZF.modelsKP Z)) Z hw lowSource.1 lowTarget.1 bij
  intro x y x' y' xx' yy'
  have left := (restrict.2 x x').mp xx'
  have right := (restrict.2 y y').mp yy'
  have move := compare.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw source target left.2 right.2
  have hx' := bij.1.1.output_mem_of_pairMember xx'
  have hy' := bij.1.1.output_mem_of_pairMember yy'
  exact ⟨fun h => (lowTarget.2 x' y').mpr ⟨hx', hy', move.mp ((lowSource.2 x y).mp h).2.2⟩,
    fun h => (lowSource.2 x y).mpr ⟨left.1, right.1, move.mpr ((lowTarget.2 x' y').mp h).2.2⟩⟩

private theoremₛ js_cover_downstairs_original_entry_l
    {ω c d X R Y S π f g x x' y y' : M.Domain}
    (hw : M.IsOmega ω) (transX : M.TransitiveSet X) (transY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (fg : Rd_entry_d f g π) (xx' : Rd_entry_d x x' π) (yy' : Rd_entry_d y y' π) :
    Rd_entry_d x y f ↔ Rd_entry_d x' y' g := by
  have tr := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw transX transY source target compare (n := 3)
    (rd_entry0_m (.bound 2) (.bound 1) .newest)
    (by simp -implicitDefEqProofs) (rd_entry0_delta_l ..)
    ⟨Fin.cases f (Fin.cases y (fun _ => x)), fun _ => x⟩
    ⟨Fin.cases g (Fin.cases y' (fun _ => x')), fun _ => x'⟩
    (Fin.cases fg (Fin.cases yy' (fun _ => xx')))
  simp only [schema_eval, rd_entry0_sat_l Z.1] at tr
  exact tr

/-- 实际低段行给出复制表的 `typed` 字段。若一条实际原树边的图
    在 `π` 下送到上方实际树边，则两条同一原图的限制给出该边的 `square`。 -/
theoremₛ js_cover_downstairs_initial_segment_copy_rows_l
    {ω c d X R Y S π b Q G Q' G' F : M.Domain}
    (hw : M.IsOmega ω) (transX : M.TransitiveSet X) (transY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (lowerModels : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q) (upperModels : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q')
    (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F) (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) b F)
    (segments : ∀ i k, Rd_entry_d i k F → ∃ e U T e' V T',
      Rd_entry_d i e Q ∧ Rd_entry_d i e' Q' ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) e U T ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) e' V T' ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) k π U)
    (images : ∀ i j f, M.mem i b → M.mem j b → It_map_d G i j f →
      ∃ g, It_map_d G' i j g ∧ Rd_entry_d f g π) :
    Js_cover_copy_rows_d Z ω b Q G Q' G' F := by
  refine ⟨function, fun i => (domain i).mp, ?_, ?_⟩
  · intro i k e U T e' V T' ik ie ie' low high
    obtain_dep ⟨e₀, U₀, T₀, e₁, V₀, T₁, ie₀, ie₁, src, dst, bij, restrict⟩ := segments i k ik
    have eq₀ := lowerModels.2 i e₀ e ie₀ ie
    have eq₁ := upperModels.2 i e₁ e' ie₁ ie'
    subst e₀ e₁
    obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) low src.1
    obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) high dst.1
    exact js_cover_downstairs_initial_segment_elementary_l Z hw source target compare src dst bij restrict
  · have original (i k x y : M.Domain) (ik : Rd_entry_d i k F) (xy : Rd_entry_d x y k) :
        Rd_entry_d x y π := by
      obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, restrict⟩ := segments i k ik
      exact ((restrict.2 x y).mp xy).2
    intro i j f hi hj edge
    obtain_dep ⟨g, upperEdge, fg⟩ := images i j f hi hj edge
    refine ⟨g, upperEdge, ?_⟩
    intro k l ik jl x x' y y' xx' xy yy'
    exact (js_cover_downstairs_original_entry_l Z hw transX transY source target compare fg
      (original i k x x' ik xx') (original j l y y' jl yy')).mp xy

/-- 把由原比较生产的复制行直接交给特殊 phalanx 的极限腿构造。 -/
theoremₛ js_cover_downstairs_initial_segment_copy_limit_legs_l
    {ω c d X R Y S π a T D b B B' Q G Q' G' F e W T' P : M.Domain}
    (transX : M.TransitiveSet X) (transY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (lowerModels : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q) (upperModels : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q')
    (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F) (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) b F)
    (segments : ∀ i k, Rd_entry_d i k F → ∃ h U A h' V A',
      Rd_entry_d i h Q ∧ Rd_entry_d i h' Q' ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) h U A ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) h' V A' ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) k π U)
    (images : ∀ i j f, M.mem i b → M.mem j b → It_map_d G i j f →
      ∃ g, It_map_d G' i j g ∧ Rd_entry_d f g π)
    (inBranch : M.MemberSubset B b) (inUpper : M.MemberSubset B B')
    (upperRows : ∀ i, M.mem i B' → ∃ h U A, Rd_entry_d i h Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) h U A)
    (upper : It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω B' Q' G' e W T' P) :
    ∃ C, It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G e W T' C ∧
      ∀ i h, Rd_entry_d i h C ↔ M.mem i B ∧
        ∃ k q, Rd_entry_d i k F ∧ Rd_entry_d i q P ∧ It_comp_d k q h := by
  have copy := js_cover_downstairs_initial_segment_copy_rows_l Z maps.omega transX transY
    source target compare lowerModels upperModels function domain segments images
  have lowerRows i (hi : M.mem i B) : ∃ h U A, Rd_entry_d i h Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) h U A := by
    obtain_dep ⟨k, ik⟩ := copy.total i (inBranch i hi)
    obtain_dep ⟨h, U, A, _, _, _, ih, _, low, _, _, _⟩ := segments i k ik
    exact ⟨h, U, A, ih, low.1⟩
  exact copy.limit_legs_l Z inBranch inUpper lowerRows upperRows maps.typed upper

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
