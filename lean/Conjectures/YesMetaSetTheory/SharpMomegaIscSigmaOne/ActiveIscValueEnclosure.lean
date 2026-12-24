import YesMetaZFC.SetTheory.LargeCardinal.Extender.UltraCertificate
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation

/-! # 原短超幂常值像中的有限见证

任意目标元素的原代表值都落入包含其函数图的传递集合。使用原常值代表和
原坍塌图，证明该元素属于这个集合的实际常值像。有限组原实参共享一个源内窗。
-/

namespace YesMetaZFC.SetTheory.InnerModel

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_isc_constant_enclosure_l
    {ω κ K L X R F J O P A p T S q b c C W d N i y : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O P A p T S) (limit : Di_limit_d A p T S q C W)
    (real : Ep_realizer_d Z ω X q b c C W d N i) (hy : M.mem y N) :
    ∃ f, M.mem f X ∧ ∀ U U', M.TransitiveSet U → M.mem f U →
      Rd_entry_d U U' i → M.mem y U' := by
  obtain_dep ⟨t, h, _, constants, wc, bij, _, images⟩ := real
  obtain_dep ⟨v, vC, vy⟩ := bij.2 y hy
  obtain_dep ⟨n, a, D, f, hn, _, ha, space, fX, fn, fv⟩ :=
    ep_repr_surjective_l Z family system limit vC
  refine ⟨f, fX, ?_⟩
  intro U U' tr fU UU'
  obtain_dep ⟨uX, B, UB, BU'⟩ := (images U U').mp UU'
  obtain_dep ⟨node, a', P', f', D', _, sf, const, fP', pair, nodeB⟩ := constants U B UB
  have f'B : Ep_repr_d q a' f' B := ⟨node, P', pair, fP', nodeB⟩
  have fn' : Fn0_d D U f := fn.retarget_l (fun _ _ edge => (rd_entry_transitive_l tr fU edge).2)
  exact (wc.member_l (fn0_of_function_l (ZF.modelsKP Z) bij.1.1) bij.1.2 vy BU').mp
    (ep_repr_bound_mem_l Z source family system limit (sf.function_l source.transitive)
      const f'B uX hn ha space fn' fv)

private theoremₛ momega_isc_finite_choices_l :
    ∀ {n} (P : Fin n → M.Domain → Prop), (∀ j, ∃ z, P j z) →
      ∃ f : Fin n → M.Domain, ∀ j, P j (f j) := by
  intro n
  induction n with
  | zero => exact fun _ _ => ⟨Fin.elim0, fun j => Fin.elim0 j⟩
  | succ n ih =>
    intro P all
    obtain_dep ⟨z, hz⟩ := all 0
    obtain_dep ⟨f, hf⟩ := ih (fun j => P j.succ) (fun j => all j.succ)
    exact ⟨Fin.cases z f, Fin.cases hz hf⟩

/-- 任意有限目标元组都被原源层中一个传递集合的实际常值像包住。 -/
theoremₛ momega_isc_finite_value_enclosure_l
    {E α ω κ K L X R F J O P A p T S q b c C W d N i : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d E α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O P A p T S) (limit : Di_limit_d A p T S q C W)
    (real : Ep_realizer_d Z ω X q b c C W d N i)
    {n} (v : Fin n → M.Domain) (inside : ∀ j, M.mem (v j) N) :
    ∃ U, M.mem U X ∧ M.TransitiveSet U ∧
      ∀ U', Rd_entry_d U U' i → ∀ j, M.mem (v j) U' := by
  obtain_dep ⟨f, covers⟩ := momega_isc_finite_choices_l
    (fun j f => M.mem f X ∧ ∀ U U', M.TransitiveSet U → M.mem f U →
      Rd_entry_d U U' i → M.mem (v j) U')
    (fun j => momega_isc_constant_enclosure_l Z source family system limit real (inside j))
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa level).1
  obtain_dep ⟨U₀, u₀X, tr₀, _⟩ := ja_transitive_enclosure_l Z level source.omega_mem
  obtain_dep ⟨U, uX, tr, _, insideU⟩ :=
    rd_finite_enclosed_l (ZF.modelsKP Z) cl u₀X tr₀ (List.ofFn f) (by
      intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact ja_transitive_enclosure_l Z level (covers j).1)
  exact ⟨U, uX, tr, fun U' UU' j =>
    (covers j).2 U U' tr (insideU (f j) (List.mem_ofFn.mpr ⟨j, rfl⟩)) UU'⟩

end YesMetaZFC.SetTheory.InnerModel

