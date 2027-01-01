import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverCountableTestsTable

/-! # §5.22 可数测度测试的共同回拉与两根读回

把测试表和两根的普通代表同时交给一个坐标实现。在每条测度记录上，按
原编号读取活动支撑、测度图和低段子集，从真值测试推出实际的成员判定。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 两个普通函数根图由同一次回拉构造，并兑现编号表上的每个测度原子。 -/
theoremₛ js_cover_countable_test_roots_l (CM : M.Models ZFC)
    {ω N V V₀ δ P P' π L K K' Atoms Slots Rows S C U A₀ B₀ G E₀ E₁ X₀ X₁ Y₀ Y₁ H : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N) (closed : Ec_closed_d ω N)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V₀) (limit : M.IsLimitOrdinal δ) (power : M.IsPowerSetOf V V₀)
    (ωL : M.MemberSubset ω L) (low : M.MemberSubset L V₀) (upper : M.MemberSubset L K')
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π)
    (imageK : Rd_entry_d K K' π)
    (spaces : ∀ n, M.mem n ω → ∃ D, M.mem D N ∧ Ep_space_d K n D)
    (atoms : ∀ p, M.mem p Atoms → ∃ v, Rt_tuple_d v p ∧ Js_countable_measure_atom_d ω L π v)
    (sub : M.MemberSubset Slots ω) (rows : Fn0_d Slots Atoms Rows)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S) (baseA : Fn0_d ω S A₀) (baseB : Fn0_d ω C B₀)
    (baseHits : ∀ i a T, Rd_entry_d i a A₀ → Rd_entry_d i T B₀ →
      ∃ T', Rd_entry_d T T' π ∧ M.mem a T')
    (fG : Fn0_d ω U G) (index₀ : Fn0_d X₀ ω E₀) (index₁ : Fn0_d X₁ ω E₁)
    (outside₀ : ∀ x i, Rd_entry_d x i E₀ → ¬ M.mem i Slots)
    (outside₁ : ∀ x i, Rd_entry_d x i E₁ → ¬ M.mem i Slots)
    (types₀ : ∀ x i T h, Rd_entry_d x i E₀ → Rd_entry_d i T B₀ → Rd_entry_d i h G →
      ∃ Dom, Fn0_d Dom Y₀ h ∧ M.MemberSubset T Dom)
    (types₁ : ∀ x i T h, Rd_entry_d x i E₁ → Rd_entry_d i T B₀ → Rd_entry_d i h G →
      ∃ Dom, Fn0_d Dom Y₁ h ∧ M.MemberSubset T Dom)
    (overlap₀ : M.MemberSubset H X₀) (overlap₁ : M.MemberSubset H X₁)
    (sameRows : ∀ x, M.mem x H → ∀ i k a b h e,
      Rd_entry_d x i E₀ → Rd_entry_d x k E₁ → Rd_entry_d i a A₀ → Rd_entry_d k b A₀ →
      Rd_entry_d i h G → Rd_entry_d k e G → a = b ∧ h = e) :
    ∃ A B Pool Saved f g j₀ j₁, Js_countable_test_tables_d ω N L K K' π Slots Rows S A₀ B₀ A B Pool Saved ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L ∧ M.mem g N ∧ Fn0_d ω K g ∧
      (∀ i k x y s t, Rd_entry_d i x f → Rd_entry_d k y f →
        Rd_entry_d i s g → Rd_entry_d k t g → M.mem x y → M.mem s t) ∧
      (∀ i a T, Rd_entry_d i a A → Rd_entry_d i T B →
        ∃ r, M.mem r T ∧ Ec_eval_d ω K L f g a r) ∧
      Fn0_d X₀ Y₀ j₀ ∧ Fn0_d X₁ Y₁ j₁ ∧
      (∀ x y, Rd_entry_d x y j₀ ↔ M.mem x X₀ ∧ Jcr_value_d ω K L f g E₀ A B G x y) ∧
      (∀ x y, Rd_entry_d x y j₁ ↔ M.mem x X₁ ∧ Jcr_value_d ω K L f g E₁ A B G x y) ∧
      (∀ x, M.mem x H → ∀ y, Rd_entry_d x y j₀ ↔ Rd_entry_d x y j₁) ∧
      ∀ i p W, Rd_entry_d i p Rows → Rd_entry_d i W Saved →
        ∀ v : Fin 26 → M.Domain, Rt_tuple_d v p →
        ∀ x₀ x₁ x₂ i₀ i₁ i₂ a F x,
          Rd_entry_d x₀ i₀ E₀ → Rd_entry_d x₁ i₁ E₀ → Rd_entry_d x₂ i₂ E₁ →
          Rd_entry_d i₀ (v 3) A₀ → Rd_entry_d i₁ (v 4) A₀ → Rd_entry_d i₂ (v 5) A₀ →
          Rd_entry_d i₀ (v 12) G → Rd_entry_d i₁ (v 14) G → Rd_entry_d i₂ (v 16) G →
          Rd_entry_d x₀ a j₀ → Rd_entry_d x₁ F j₀ → Rd_entry_d x₂ x j₁ →
          M.mem x₂ H → Fn0_d (v 18) (v 24) F →
          ∃ w : Fin 8 → M.Domain, ∃ T, Rt_tuple_d w W ∧
            Rd_entry_d x₂ x j₀ ∧ Rd_entry_d a T F ∧ (M.mem x T ↔ Js_countable_measure_upper_d K' v w) := by
  obtain_dep ⟨A, B, Pool, Saved, table⟩ := js_cover_countable_tests_table_l Z CM hw tN tV emb rud
    rank limit power ωL low upper fixedω fixed imageK spaces atoms sub rows supports baseA baseB baseHits
  have type₀ x i T h (xi : Rd_entry_d x i E₀) (it : Rd_entry_d i T B) (ih : Rd_entry_d i h G) :=
    types₀ x i T h xi ((table.base_test i T (outside₀ x i xi)).mp it) ih
  have type₁ x i T h (xi : Rd_entry_d x i E₁) (it : Rd_entry_d i T B) (ih : Rd_entry_d i h G) :=
    types₁ x i T h xi ((table.base_test i T (outside₁ x i xi)).mp it) ih
  have same x hx i k a b h e (xi : Rd_entry_d x i E₀) (xk : Rd_entry_d x k E₁)
      (ia : Rd_entry_d i a A) (kb : Rd_entry_d k b A) (ih : Rd_entry_d i h G) (ke : Rd_entry_d k e G) :=
    sameRows x hx i k a b h e xi xk ((table.base_support i a (outside₀ x i xi)).mp ia)
      ((table.base_support k b (outside₁ x k xk)).mp kb) ih ke
  obtain_dep ⟨f, g, j₀, j₁, ff, gN, fg, order, realizes, fj₀, fj₁, read₀, read₁, agree⟩ :=
    js_cover_countable_root_maps_l Z hw tN tV emb rud closed fixedω fixed imageK ωL upper rank limit power low
      supports table.supports table.tests fG table.hits index₀ index₁ type₀ type₁ overlap₀ overlap₁ same
  refine ⟨A, B, Pool, Saved, f, g, j₀, j₁, table, ff, gN, fg, order, realizes, fj₀, fj₁,
    read₀, read₁, agree, ?_⟩
  intro i p W ip iW v pack x₀ x₁ x₂ i₀ i₁ i₂ a F x xi₀ xi₁ xi₂
    a₀ a₁ a₂ h₀ h₁ h₂ val₀ val₁ val₂ common family
  obtain_dep ⟨w, cw, layout, ic, iT⟩ := table.row i p W ip iW v pack
  obtain_dep ⟨v', cv', hv'⟩ := atoms p (rows.bound_l ip).2
  have atom : Js_countable_measure_atom_d ω L π v := rt_tuple_inj_l cv' pack ▸ hv'
  have test := Js_countable_measure_record_d.test_l layout
  obtain_dep ⟨_, hc, fq₀, p₀, fq₁, p₁, fq₂, p₂, _, _, _, _, _⟩ := layout
  have sa₀ := (table.base_support i₀ (v 3) (outside₀ x₀ i₀ xi₀)).mpr a₀
  have sa₁ := (table.base_support i₁ (v 4) (outside₀ x₁ i₁ xi₁)).mpr a₁
  have sa₂ := (table.base_support i₂ (v 5) (outside₁ x₂ i₂ xi₂)).mpr a₂
  obtain_dep ⟨T, both, comp, correct⟩ := js_cover_countable_measure_on_roots_l Z ff fg table.supports fG
    index₀ index₁ read₀ read₁ agree realizes ic iT hc test atom.source₀ atom.source₁ atom.source₂
    fq₀ fq₁ fq₂ p₀ p₁ p₂ xi₀ xi₁ xi₂ sa₀ sa₁ sa₂ h₀ h₁ h₂ val₀ val₁ val₂ common family
  exact ⟨w, T, cw, both, comp, correct⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
