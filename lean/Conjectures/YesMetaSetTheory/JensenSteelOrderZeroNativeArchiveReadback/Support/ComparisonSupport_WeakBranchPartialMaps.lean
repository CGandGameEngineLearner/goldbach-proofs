import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_SelectedPathTotal
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_WeakBranchRule

/-! # 从选中分支的部分箭头得到无下降路径 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

/-- 拟迭代树在选中分支上的关系数据。Q 记录阶段模型，N 记录有限度数。
    G 可以只有部分箭头。D 与 J 分别记录模型下降和度数下降发生的节点。
    后继读取实际前驱箭头，极限只需提供共尾的入腿。 -/
structure It_weak_partial_branch_d (I : kpair_convention_l.Interpretation M)
    (ω α T B Q G D J N : M.Domain) : Prop where
  model_function : M.IsSetFunction I Q
  model_domain : M.IsDomainOf I α Q
  models : ∀ i c, Rd_entry_d i c Q → ∃ X S, Smdl_d I c X S
  degrees : Fn0_d α ω N
  cut : ∀ i j f c X R d Y S, M.mem i B → M.mem j B → Rd_entry_d i j T →
    M.mem i j → It_map_d G i j f → Rd_entry_d i c Q → Rd_entry_d j d Q →
    Smdl_d I c X R → Smdl_d I d Y S →
    ∃ P, M.MemberSubset P X ∧ M.IsSetInjectionFromTo I f P Y ∧
      (P ≠ X → ∃ b, M.mem b D ∧ M.mem i b ∧ Rd_entry_d i b T ∧ Rd_entry_d b j T) ∧
      ∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f →
        (Rd_entry_d x y R ↔ Rd_entry_d u v S)
  degree_drop : ∀ i j k l, M.mem i B → M.mem j B → Rd_entry_d i j T →
    M.mem i j → Rd_entry_d i k N → Rd_entry_d j l N → k ≠ l →
    ∃ b, M.mem b J ∧ M.mem i b ∧ Rd_entry_d i b T ∧ Rd_entry_d b j T
  step : ∀ i j, M.mem j B → It_pred_d T i j → ∃ f, It_map_d G i j f
  limit_legs : ∀ j, M.mem j B → M.IsLimitOrdinal j → ∀ i, M.mem i j →
    ∃ k f, M.mem k j ∧ Rd_entry_d k j T ∧ (i = k ∨ M.mem i k) ∧ It_map_d G k j f

variable (Z : M.Models ZF)

/-- 在选中分支上，部分箭头的源截段等于完整模型。
    同一张图是原载体上的全域关系嵌入，端点保持同一有限度数。 -/
theorem It_weak_partial_branch_d.full_l {ω α T B Q G D J N i j f c X R d Y S : M.Domain}
    (branch : It_maximal_branch_d α T B)
    (moves : It_weak_partial_branch_d (kp_pair_l (ZF.modelsKP Z)) ω α T B Q G D J N)
    (modelStable : ∀ b, M.mem b B → ¬ M.mem b D)
    (degreeStable : ∀ b, M.mem b B → ¬ M.mem b J)
    (iB : M.mem i B) (jB : M.mem j B) (ij : Rd_entry_d i j T) (lt : M.mem i j)
    (map : It_map_d G i j f) (ic : Rd_entry_d i c Q) (jd : Rd_entry_d j d Q)
    (source : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S) :
    (M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Y ∧
      (∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f → (Rd_entry_d x y R ↔ Rd_entry_d u v S))) ∧
    ∃ k, M.mem k ω ∧ Rd_entry_d i k N ∧ Rd_entry_d j k N := by
  obtain ⟨P, _, inj, drops, atoms⟩ := moves.cut i j f c X R d Y S iB jB ij lt map ic jd source target
  have full : P = X := by
    apply Classical.byContradiction
    intro properCut
    obtain ⟨b, bD, _, _, bj⟩ := drops properCut
    exact modelStable b (branch.down b j bj jB) bD
  obtain ⟨k, kω, ik⟩ := moves.degrees.2.1 i (branch.subset i iB)
  obtain ⟨l, _, jl⟩ := moves.degrees.2.1 j (branch.subset j jB)
  have same : k = l := by
    apply Classical.byContradiction
    intro different
    obtain ⟨b, bJ, _, _, bj⟩ := moves.degree_drop i j k l iB jB ij lt ik jl different
    exact degreeStable b (branch.down b j bj jB) bJ
  subst P l
  exact ⟨⟨inj, atoms⟩, k, kω, ik, jl⟩

/-- II 选中的原分支在稳定轮次内有一张实际路径图。
    后继可跨过原树编号，极限入腿只需共尾。未被选中的节点无需全域图。 -/
theorem it_weak_selected_branch_paths_l {ω α T B δ U Q G D J N : M.Domain}
    (tree : It_order_d α T) (selected : It_weak_selected_branch_d α T B δ U)
    (moves : It_weak_partial_branch_d (kp_pair_l (ZF.modelsKP Z)) ω α T B Q G D J N)
    (modelStable : ∀ b, M.mem b B → ¬ M.mem b D)
    (degreeStable : ∀ b, M.mem b B → ¬ M.mem b J) :
    ∃ A p R E H, It_tag_d B Q A p R ∧ Di_step_closure_d A E H ∧
      (∀ a b, Rd_entry_d a b E ↔ M.mem a A ∧ M.mem b A ∧
        ∃ i j x y f, Rd_entry_d a i p ∧ Rd_entry_d b j p ∧ Rd_entry_d i j T ∧
          M.mem i j ∧ KPair_d M a i x ∧ KPair_d M b j y ∧ It_map_d G i j f ∧ Rd_entry_d x y f) ∧
      (∀ a b i j, Rd_entry_d a i p → Rd_entry_d b j p → Rd_entry_d a b H →
        Rd_entry_d i j T) ∧
      (∀ a i j, Rd_entry_d a i p → M.mem j B → Rd_entry_d i j T →
        ∃ b, Rd_entry_d b j p ∧ Rd_entry_d a b H) ∧
      (∀ a b i j, Rd_entry_d a i p → Rd_entry_d b j p → Rd_entry_d a b H →
        ∃ k, M.mem k ω ∧ Rd_entry_d i k N ∧ Rd_entry_d j k N) := by
  obtain ⟨branch, _⟩ := selected.maximal_l Z tree
  obtain ⟨V, transitive, qV⟩ := KPi.transitive_cover_l (ZF.models_kpi_l Z) Q
  obtain ⟨A, p, R, tags⟩ := it_tags_kp_l (ZF.modelsKP Z) (ZF.separates_l Z) (B := B) transitive qV
  obtain ⟨W, family⟩ := it_model_family_l (ZF.modelsKP Z) moves.model_function moves.model_domain
  obtainₛ E, _graph, read :=
    ⟪a, b ∈ A | ∃ i j x y f, Rd_entry_d(a, i, p) ∧ Rd_entry_d(b, j, p) ∧
      Rd_entry_d(i, j, T) ∧ i ∈ j ∧ KPair_d(a, i, x) ∧ KPair_d(b, j, y) ∧
      It_map_d(G, i, j, f) ∧ Rd_entry_d(x, y, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have data (i j f : M.Domain) (iB : M.mem i B) (jB : M.mem j B) (ij : Rd_entry_d i j T)
      (lt : M.mem i j) (map : It_map_d G i j f) :
      ∃ c X S d Y V, Rd_entry_d i c Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S ∧ Rd_entry_d j d Q ∧
        Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y V ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Y ∧
        ∃ k, M.mem k ω ∧ Rd_entry_d i k N ∧ Rd_entry_d j k N := by
    obtain ⟨c, ic⟩ := (moves.model_domain i).mp (branch.subset i iB)
    obtain ⟨d, jd⟩ := (moves.model_domain j).mp (branch.subset j jB)
    obtain ⟨X, S, source⟩ := moves.models i c ic
    obtain ⟨Y, V, target⟩ := moves.models j d jd
    have full := moves.full_l Z branch modelStable degreeStable iB jB ij lt map ic jd source target
    exact ⟨c, X, S, d, Y, V, ic, source, jd, target, full.1.1, full.2⟩
  have extend (a i j f : M.Domain) (ai : Rd_entry_d a i p) (jB : M.mem j B)
      (ij : Rd_entry_d i j T) (lt : M.mem i j) (map : It_map_d G i j f) :
      ∃ b, Rd_entry_d b j p ∧ Rd_entry_d a b E := by
    obtain ⟨aA, iB⟩ := tags.projection.bound_l ai
    obtain ⟨x, ax, own⟩ := tags.label_l ai
    obtain ⟨c, X, S, d, Y, V, ic, source, jd, target, inj, _⟩ := data i j f iB jB ij lt map
    have hx := (ep_at_read_l family ic source.1).mp own
    obtain ⟨y, hy, xy⟩ := inj.1.2.2 x hx
    obtain ⟨b, by'⟩ := ((kp_pair_l (ZF.modelsKP Z))).total j y
    have bA := (tags.nodes b).mpr ⟨j, y, jB, by', (ep_at_read_l family jd target.1).mpr hy⟩
    have bj := (tags.index b j y by').mpr bA
    exact ⟨b, bj, (read a b).mpr ⟨aA, bA, i, j, x, y, f, ai, bj, ij, lt, ax, by', map, xy⟩⟩
  have edgeOrder (a b : M.Domain) (ab : Rd_entry_d a b E) :
      ∃ i j, Rd_entry_d a i p ∧ Rd_entry_d b j p ∧ Rd_entry_d i j T := by
    obtain ⟨_, _, i, j, _, _, _, ai, bj, ij, _⟩ := (read a b).mp ab
    exact ⟨i, j, ai, bj, ij⟩
  obtain ⟨H, paths, forward, total⟩ := it_branch_path_closure_l Z tree branch tags.projection edgeOrder
    (fun a i j ai jB pred => by
      obtain ⟨f, map⟩ := moves.step i j jB pred
      have iα := tree.ordinal.transitive j (branch.subset j jB) i pred.1
      exact extend a i j f ai jB ((pred.2 i).mpr (Or.inr (tree.refl i iα))) pred.1 map)
    (fun j jB lim i lt => by
      obtain ⟨k, f, kj, edge, above, map⟩ := moves.limit_legs j jB lim i lt
      exact ⟨k, kj, edge, above, fun a ak => extend a k j f ak jB edge kj map⟩)
  have pf := fn0_function_l (ZF.modelsKP Z) tags.projection
  have nf := fn0_function_l (ZF.modelsKP Z) moves.degrees
  have stepDegree (a b i j : M.Domain) (ai : Rd_entry_d a i p) (bj : Rd_entry_d b j p)
      (ab : Rd_entry_d a b E) : ∃ k, M.mem k ω ∧ Rd_entry_d i k N ∧ Rd_entry_d j k N := by
    obtain ⟨_, _, i', j', _, _, f, ai', bj', edge, strict, _, _, map, _⟩ := (read a b).mp ab
    have eqi := pf.1.2 a i' i ai' ai
    have eqj := pf.1.2 b j' j bj' bj
    subst i' j'
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, deg⟩ :=
      data i j f (tags.projection.bound_l ai).2 (tags.projection.bound_l bj).2 edge strict map
    exact deg
  refine ⟨A, p, R, E, H, tags, paths, read, forward, total, ?_⟩
  intro a b i j ai bj ab
  have iB := (tags.projection.bound_l ai).2
  obtain ⟨k, kω, ik⟩ := moves.degrees.2.1 i (branch.subset i iB)
  obtainₛ Same, same := ⟪u ∈ A | ∃ l ∈ B, Rd_entry_d(u, l, p) ∧ Rd_entry_d(l, k, N)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have closes (u : M.Domain) (hu : M.mem u Same) (v : M.Domain) (hv : M.mem v A)
      (uv : Rd_entry_d u v E) : M.mem v Same := by
    obtain ⟨_, l, _, ul, lk⟩ := (same u).mp hu
    obtain ⟨l', m, ul', vm, _⟩ := edgeOrder u v uv
    have sameIndex := pf.1.2 u l' l ul' ul
    subst l'
    obtain ⟨e, _, le, me⟩ := stepDegree u v l m ul vm uv
    have sameDegree := nf.1.2 l e k le lk
    exact (same v).mpr ⟨hv, m, (tags.projection.bound_l vm).2, vm, sameDegree ▸ me⟩
  have aSame := (same a).mpr ⟨(tags.projection.bound_l ai).1, i, iB, ai, ik⟩
  have bSame := paths.invariant a b Same ab (fun u hu => ((same u).mp hu).1) closes aSame
  obtain ⟨_, l, _, bl, lk⟩ := (same b).mp bSame
  exact ⟨k, kω, ik, pf.1.2 b l j bl bj ▸ lk⟩

end YesMetaZFC.SetTheory.LargeCardinal
