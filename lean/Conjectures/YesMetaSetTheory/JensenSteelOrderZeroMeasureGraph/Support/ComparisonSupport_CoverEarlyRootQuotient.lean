import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootShift.CoverEarlyRootAtoms
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 提前根移位在规范超幂上的关系嵌入

先沿原坐标拉回取得共同支撑。所属腿搬运支撑，施加腿限制代表。
共同支撑上的测度原子判定保证图的单值性、单射性及隶属的保持和反映。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Js_early_root_value_d / js_early_root_value_m (ω κ L X Y π σ q a f E) in M :=
  ⟪∃ n ∈ ω, ∃ D a' g, Fn0_d(n, L, a) ∧ Ep_space_d(κ, n, D) ∧ Fn0_d(D, X, f) ∧
    rd_entry0_sat_l(a, a', σ) ∧ Js_early_root_rep_d(π, D, Y, f, g) ∧ Ep_repr_d(q, a', g, E)⟫

/-- 集合函数代表的提早根 Shift。支撑由所属腿取像，函数由根腿取像再限制。
    在两个规范商之间构造实际图，兼容原商中的一切共同支撑选择，并沿此图回拉良基性。 -/
theoremₛ js_cover_early_root_shift_l
    {ω κ κ' K K' K₀ K₁ X R Y S N T N' T' c d b b' π σ L L' F F'
      J O B A p H V q C W J' O' B' A' p' H' V' q' C' W' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T') (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (κfixed : Rd_entry_d κ κ σ) (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (agree : Ea_agree_d ω κ X N) (agree' : Ea_agree_d ω κ Y N')
    (length : Rd_entry_d L L' σ) (fF : Rd_entry_d F F' σ)
    (family : Em_source_d ω κ L X F) (family' : Em_source_d ω κ L' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O B A p H V) (limit : Di_limit_d A p H V q C W)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L' Y S F' J' O' B' A' p' H' V') (limit' : Di_limit_d A' p' H' V' q' C' W') :
    ∃ k, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C C' ∧
      (∀ E H E' H', Rd_entry_d E E' k → Rd_entry_d H H' k → (Rd_entry_d E H W ↔ Rd_entry_d E' H' W')) ∧
      (∀ E E', Rd_entry_d E E' k ↔ M.mem E C ∧
        ∃ a f, Ep_repr_d q a f E ∧ Js_early_root_value_d ω κ L X Y π σ q' a f E') ∧
      (Wf_rel_d C' W' → Wf_rel_d C W) := by
  have support {a} (haJ : M.mem a J) : ∃ a', Rd_entry_d a a' σ ∧ M.mem a' J' := by
    obtain_dep ⟨n, hn, ha, injective⟩ := (system.indices a).mp haJ
    have alg := owner.algebra_l (ZF.modelsKP Z)
    have aN := sc_finite_function_l (ZF.modelsKP Z) owner.omega owner.transitive alg.pair alg.union
      owner.omega_mem (owner.transitive L (map.1.1.input_mem_of_pairMember length)) hn ha
    obtain_dep ⟨a', _, aσ⟩ := map.1.1.2.2 a aN
    exact ⟨a', aσ, (system'.indices a').mpr
      (ec_support_image_l Z owner.omega owner.transitive owner'.transitive mn mn' map
        owner.omega_mem length aσ ⟨n, hn, ha, injective⟩)⟩
  have nat := map.natural_l Z owner.omega owner.transitive owner'.transitive mn mn' owner.omega_mem
  have supportFn {n a a'} (hn : M.mem n ω) (ha : Fn0_d n L a) (aσ : Rd_entry_d a a' σ) : Fn0_d n L' a' :=
    (map.function_l Z owner.omega owner.transitive owner'.transitive mn mn' (nat n hn) length aσ).mp ha
  have lifted {n D a a' f} (hn : M.mem n ω) (ha : Fn0_d n L a) (space : Ep_space_d κ n D)
      (aσ : Rd_entry_d a a' σ) (ha'J : M.mem a' J') (hf : M.mem f X) (ff : Fn0_d D X f) :
      ∃ g E', Js_early_root_rep_d π D Y f g ∧ Ep_repr_d q' a' g E' := by
    obtain_dep ⟨g, copy⟩ := js_cover_early_root_representative_l Z source target mx my root crit hn space hf ff
    obtain_dep ⟨hg, gg, _, _, _⟩ := copy.read_l Z target.transitive
    obtain_dep ⟨E', _, value⟩ := ep_repr_exists_l Z family' system' limit' ha'J (supportFn hn ha aσ) space hg gg
    exact ⟨g, E', copy, value⟩
  have atoms {n a a' D f g f' g' E P E' P'} (hn : M.mem n ω) (ha : Fn0_d n L a) (space : Ep_space_d κ n D)
      (aσ : Rd_entry_d a a' σ) (hf : M.mem f X) (hg : M.mem g X) (ff : Fn0_d D X f) (gg : Fn0_d D X g)
      (fc : Js_early_root_rep_d π D Y f f') (gc : Js_early_root_rep_d π D Y g g')
      (fv : Ep_repr_d q a f E) (gv : Ep_repr_d q a g P) (fv' : Ep_repr_d q' a' f' E') (gv' : Ep_repr_d q' a' g' P') :
      (E = P ↔ E' = P') ∧ (Rd_entry_d E P W ↔ Rd_entry_d E' P' W') := by
    obtain_dep ⟨U, aU⟩ := family.total n a hn ha
    have uN := (rd_entry_transitive_l owner.transitive (map.1.1.input_mem_of_pairMember fF) aU).2
    obtain_dep ⟨U', _, uu'⟩ := map.1.1.2.2 U uN
    have aU' := (map.entry_l Z owner.omega owner.transitive owner'.transitive mn mn' aσ uu' fF).mp aU
    have ultra := family.at_l Z.1 aU ha space
    have ultra' := family'.at_l Z.1 aU' (supportFn hn ha aσ) space
    have copy := js_cover_early_root_atoms_l Z source target mx my root crit owner owner' mn mn' map
      κfixed low agree agree' hn space fF aσ (family'.transfer_l agree') aU aU' ultra ultra' hf hg ff gg fc gc
    have old := ep_repr_atoms_l Z family system limit aU fv gv
    have new := ep_repr_atoms_l Z family' system' limit' aU' fv' gv'
    exact ⟨old.1.trans (copy.1.trans new.1.symm), old.2.trans (copy.2.trans new.2.symm)⟩
  have move {m a a' D f f' E E' n s s' Q} (hm : M.mem m ω) (ha : Fn0_d m L a)
      (space : Ep_space_d κ m D) (hf : M.mem f X) (ff : Fn0_d D X f)
      (aσ : Rd_entry_d a a' σ) (fc : Js_early_root_rep_d π D Y f f')
      (fv : Ep_repr_d q a f E) (fv' : Ep_repr_d q' a' f' E')
      (hn : M.mem n ω) (hs : Fn0_d n L s) (space' : Ep_space_d κ n Q)
      (hsJ : M.mem s J) (sσ : Rd_entry_d s s' σ) (hs'J : M.mem s' J') (edge : Rd_entry_d a s O) :
      ∃ g g', M.mem g X ∧ Fn0_d Q X g ∧ Js_early_root_rep_d π Q Y g g' ∧
        Ep_repr_d q s g E ∧ Ep_repr_d q' s' g' E' := by
    obtain_dep ⟨_, _, r, m', n', _, _, hr, hs', comp⟩ := (system.order_spec a s).mp edge
    have em := comp.1.domain_eq_l Z.1 ha
    have en := hs'.domain_eq_l Z.1 hs
    subst m' n'
    obtain_dep ⟨g, hg, gg, pull, gv⟩ := ep_repr_reindex_l Z source family system limit
      hm hn hr hsJ hs comp space space' hf ff fv
    obtain_dep ⟨g', P', gc, gv'⟩ := lifted hn hs space' sσ hs'J hg gg
    obtain_dep ⟨hsImage, comp'⟩ := ec_index_image_l Z owner.omega owner.transitive owner'.transitive mn mn' map
      owner.theory owner.omega_mem length aσ sσ hm hn hr hs comp
    have pull' := js_cover_early_root_pullback_l Z source target mx my root crit hm hn space space' fc gc pull
    have same := ep_repr_pull_l Z system' limit' hm hn hr hsImage comp' pull' fv' gv'
    exact ⟨g, g', hg, gg, gc, gv, same.symm ▸ gv'⟩
  have compare {a b f g E P E' P'} (fv : Ep_repr_d q a f E) (gv : Ep_repr_d q b g P)
      (fc : Js_early_root_value_d ω κ L X Y π σ q' a f E')
      (gc : Js_early_root_value_d ω κ L X Y π σ q' b g P') :
      (E = P ↔ E' = P') ∧ (Rd_entry_d E P W ↔ Rd_entry_d E' P' W') := by
    obtain_dep ⟨m, hm, D, a', f', ha, space, ff, aσ, fc', fv'⟩ := fc
    obtain_dep ⟨n, hn, Q, b', g', hb, space', gg, bσ, gc', gv'⟩ := gc
    obtain_dep ⟨s, hsJ, leftEdge, rightEdge⟩ := system.order.directed a b
      (fv.index_l Z system limit) (gv.index_l Z system limit)
    obtain_dep ⟨l, hl, hs, _⟩ := (system.indices s).mp hsJ
    obtain_dep ⟨U, _, su⟩ := source.space_l Z hl
    obtain_dep ⟨s', sσ, hs'J⟩ := support hsJ
    obtain_dep ⟨u, u', hu, fu, uc, uv, uv'⟩ := move hm ha space (fv.source_l Z family system limit).1 ff
      aσ fc' fv fv' hl hs su hsJ sσ hs'J leftEdge
    obtain_dep ⟨v, v', hv, fvn, vc, vv, vv'⟩ := move hn hb space' (gv.source_l Z family system limit).1 gg
      bσ gc' gv gv' hl hs su hsJ sσ hs'J rightEdge
    exact atoms hl hs su sσ hu hv fu fvn uc vc uv vv uv' vv'
  obtainₛ k, hk, spec := ⟪E ∈ C ↦ E' ∈ C' |
    ∃ a f, Ep_repr_d(q, a, f, E) ∧ Js_early_root_value_d(ω, κ, L, X, Y, π, σ, q', a, f, E')⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro E hE
    obtain_dep ⟨n, a, D, f, hn, haJ, ha, space, hf, ff, fv⟩ := ep_repr_surjective_l Z family system limit hE
    obtain_dep ⟨a', aσ, ha'J⟩ := support haJ
    obtain_dep ⟨g, E', copy, value⟩ := lifted hn ha space aσ ha'J hf ff
    exact ⟨E', a, f, fv, n, hn, D, a', g, ha, space, ff, aσ, copy, value⟩
  case unique =>
    rintro E _ E' P' ⟨a, f, fv, fc⟩ ⟨b, g, gv, gc⟩
    exact (compare fv gv fc gc).1.mp rfl
  case bound =>
    rintro E E' _ ⟨a, f, _, copied⟩
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, value⟩ := copied
    obtain_dep ⟨u, B₀, _, _, hu⟩ := value
    exact (limit'.projection.bound_l hu).2
  have relate E P E' P' (hE : Rd_entry_d E E' k) (hP : Rd_entry_d P P' k) :
      Rd_entry_d E P W ↔ Rd_entry_d E' P' W' := by
    obtain_dep ⟨_, a, f, fv, fc⟩ := (spec E E').mp hE
    obtain_dep ⟨_, b, g, gv, gc⟩ := (spec P P').mp hP
    exact (compare fv gv fc gc).2
  refine ⟨k, ⟨hk, ?_⟩, relate, spec, fun wf =>
    wf_of_map_l Z wf (fn0_of_function_l (ZF.modelsKP Z) hk) (fun E P E' P' ep he hp =>
      (relate E P E' P' he hp).mp ep)⟩
  intro E P E' hE hP
  obtain_dep ⟨_, a, f, fv, fc⟩ := (spec E E').mp hE
  obtain_dep ⟨_, b, g, gv, gc⟩ := (spec P E').mp hP
  exact (compare fv gv fc gc).1.mpr rfl

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
