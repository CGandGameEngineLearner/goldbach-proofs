import Conjectures.YesMetaSetTheory.SharpNondomesticLimitFullLengthMeasureRows.TopExtenderPredicateHistory
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor

/-! # 原顶迭代上相容阶段复制的覆盖极限 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ nd_top_limit_factor_l
    {ω α T Q G B d N W P d' Y S P'}
    (hw : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G)
    (branch : It_branch_d α T B) (nonempty : ∃ i, M.mem i B)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d N W P) (maps : It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d' Y S P') :
    ∃ t, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' N Y t ∧
      ∀ i f g x y z, Rd_entry_d i f P → Rd_entry_d i g P' →
        Rd_entry_d x y f → Rd_entry_d x z g → Rd_entry_d y z t := by
  obtain_dep ⟨L, A, p, H, R, q, c, D, V, _, system, elementary, limit, model⟩ :=
    it_branch_data_l Z hw diagram branch nonempty
  obtain_dep ⟨a, ma, readA⟩ := it_embedding_factor_l Z hw diagram branch.subset system elementary
    limit model cone.toIt_embedding_d
  obtain_dep ⟨b, mb, readB⟩ := it_embedding_factor_l Z hw diagram branch.subset system elementary
    limit model maps
  have tag i x (hi : M.mem i B) {e X U} (ie : Rd_entry_d i e Q) (mx : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e X U)
      (hx : M.mem x X) : ∃ v w, KPair_d M v i x ∧ Rd_entry_d v w q := by
    obtain_dep ⟨v, pair⟩ := ((kp_pair_l (ZF.modelsKP Z))).total i x
    have hv := (system.tags.nodes v).mpr ⟨i, x, hi, pair, e, X, U, ie, mx.1, hx⟩
    obtain_dep ⟨w, _, vw⟩ := limit.projection.2.1 v hv
    exact ⟨v, w, pair, vw⟩
  have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) a D N := by
    intro y hy
    obtain_dep ⟨i, f, x, hf, xy⟩ := cone.cover y hy
    have hi := (cone.domain i).mpr ⟨f, hf⟩
    obtain_dep ⟨e, X, U, ie, mx⟩ := diagram.model_l Z (branch.subset i hi)
    have map := cone.elementary i f e X U hf ie mx
    obtain_dep ⟨v, w, pair, vw⟩ := tag i x hi ie mx (map.1.1.input_mem_of_pairMember xy)
    exact ⟨w, (limit.projection.bound_l vw).2, readA v i x f w y pair hf vw xy⟩
  obtain_dep ⟨r, inverse, readR⟩ := ZF.exists_inverseBijectionWithPairs Z (kp_pair_l (ZF.modelsKP Z)) ⟨ma.1, onto⟩
  have mr : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d c N D r := smap_of_iso_l (kp_pair_l (ZF.modelsKP Z)) Z hw cone.model model inverse
    (fun x y x' y' xx yy =>
      (ma.relation_l (kp_pair_l (ZF.modelsKP Z)) Z hw model cone.model ((readR x x').mp xx) ((readR y y').mp yy)).symm)
  obtain_dep ⟨t, mt, readT⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z mr mb
  refine ⟨t, mt, ?_⟩
  intro i f g x y z hf hg xy xz
  have hi := (cone.domain i).mpr ⟨f, hf⟩
  obtain_dep ⟨e, X, U, ie, mx⟩ := diagram.model_l Z (branch.subset i hi)
  have map := cone.elementary i f e X U hf ie mx
  obtain_dep ⟨v, w, pair, vw⟩ := tag i x hi ie mx (map.1.1.input_mem_of_pairMember xy)
  exact (readT y z).mpr ⟨map.1.1.output_mem_of_pairMember xy, w,
    (readR y w).mpr (readA v i x f w y pair hf vw xy), readB v i x g w z pair hg vw xz⟩

/-- The index assignment and the stage copies are internal sets. The squares
use the original arrows in both histories. -/
structure Nd_top_copy_diagram_d (ω α β Q G Q' G' H U : M.Domain) : Prop where
  indices : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) H α β
  function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) U
  domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α U
  elementary : ∀ i k s c X R b Y S, Rd_entry_d i k H → Rd_entry_d i s U →
    Rd_entry_d i c Q → Rd_entry_d k b Q' → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R → Smdl_d (kp_pair_l (ZF.modelsKP Z)) b Y S →
    Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c b X Y s
  square : ∀ i j k l f s t, It_map_d G i j f → Rd_entry_d i k H → Rd_entry_d j l H →
    Rd_entry_d i s U → Rd_entry_d j t U → ∃ g, It_map_d G' k l g ∧
      ∀ x y a b, Rd_entry_d x y f → Rd_entry_d x a s → Rd_entry_d y b t → Rd_entry_d a b g

/-- The covering cone gives the full graph, including its exact internal row
test. Each row uses one stage copy and the two original incoming legs. -/
structure Nd_top_limit_copy_d (ω d N d' Y P P' H U t : M.Domain) : Prop where
  map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' N Y t
  rows : ∀ x y, Rd_entry_d x y t ↔ ∃ i k f g s a b,
    Rd_entry_d i k H ∧ Rd_entry_d i s U ∧ Rd_entry_d i f P ∧ Rd_entry_d k g P' ∧
    Rd_entry_d a x f ∧ Rd_entry_d a b s ∧ Rd_entry_d b y g

private set_predicate Nd_top_copy_leg_d / nd_top_copy_leg_m (H U P i f) in M using Z.1 :=
  ⟪∃ k s g, rd_entry0_sat_l(i,k,H) ∧ rd_entry0_sat_l(i,s,U) ∧
    rd_entry0_sat_l(k,g,P) ∧ it_comp_sat_l(s,g,f)⟫

/-- Compose every bounded stage copy with its actual target leg inside the
object model. The original stage squares make the resulting table a cocone.
The source covering cone then produces a map with the exact row law. -/
theoremₛ Nd_top_predicate_history_d.limit_copy_graph_l
    {ω c₀ α T Q G E C β T' Q' G' E' C' d N W P d' Y S P' H U}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (h' : Nd_top_predicate_history_d Z ω c₀ β T' Q' G' E' C')
    (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (other : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω β Q' G' d' Y S P')
    (stage : Nd_top_copy_diagram_d Z ω α β Q G Q' G' H U) :
    ∃ t, Nd_top_limit_copy_d Z ω d N d' Y P P' H U t := by
  let src := h.tree.diagram
  let dst := h'.tree.diagram
  have composed {i k s g c X R}
      (ik : Rd_entry_d i k H) (hs : Rd_entry_d i s U) (kg : Rd_entry_d k g P')
      (ic : Rd_entry_d i c Q) (mx : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) :
      ∃ f, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d' X Y f ∧ It_comp_d s g f := by
    obtain_dep ⟨b, V, O, kb, mv⟩ := dst.model_l Z (stage.indices.output_mem_of_pairMember ik)
    exact it_comp_elementary_l Z (stage.elementary i k s c X R b V O ik hs ic kb mx mv)
      (other.elementary k g b V O kg kb mv)
  obtainₛ J, _range, V, vf, read := ⟪i ∈ α ↦ f | Nd_top_copy_leg_d(H,U,P',i,f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨k, hk, ik⟩ := stage.indices.2.2 i hi
    obtain_dep ⟨s, hs⟩ := (stage.domain i).mp hi
    obtain_dep ⟨g, kg⟩ := (other.domain k).mp hk
    obtain_dep ⟨c, X, R, ic, mx⟩ := src.model_l Z hi
    obtain_dep ⟨f, _, comp⟩ := composed ik hs kg ic mx
    exact ⟨f, k, s, g, ik, hs, kg, comp⟩
  case unique =>
    intro i _ f f' left right
    obtain_dep ⟨k, s, g, ik, hs, kg, comp⟩ := left
    obtain_dep ⟨k', s', g', ik', hs', kg', comp'⟩ := right
    have eqk := stage.indices.1.2 i k k' ik ik'
    have eqs := stage.function.2 i s s' hs hs'
    subst k' s'
    have eqg := other.function.2 k g g' kg kg'
    exact comp.unique_l Z.1 (eqg.symm ▸ comp')
  have typed i f c X R (entry : Rd_entry_d i f V) (ic : Rd_entry_d i c Q) (mx : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) :
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d' X Y f := by
    obtain_dep ⟨_, k, s, g, ik, hs, kg, comp⟩ := (read i f).mp entry
    obtain_dep ⟨f', map, comp'⟩ := composed ik hs kg ic mx
    exact (comp.unique_l Z.1 comp').symm ▸ map
  have commute i j f a b (edge : It_map_d G i j f) (ia : Rd_entry_d i a V) (jb : Rd_entry_d j b V) :
      ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z b → Rd_entry_d x z a := by
    intro x y z xy yz
    obtain_dep ⟨hi, k, s, g, ik, hs, kg, comp⟩ := (read i a).mp ia
    obtain_dep ⟨hj, l, t, g', jl, jt, lg', comp'⟩ := (read j b).mp jb
    obtain_dep ⟨v, kv, square⟩ := stage.square i j k l f s t edge ik jl hs jt
    obtain_dep ⟨c, X, R, ic, mx⟩ := src.model_l Z hi
    obtain_dep ⟨c', X', R', jc', mx'⟩ := src.model_l Z hj
    obtain_dep ⟨e, Y₀, W₀, ke, my⟩ := dst.model_l Z (stage.indices.output_mem_of_pairMember ik)
    have old := src.elementary i j f c X R c' X' R' edge ic jc' mx mx'
    have copy := stage.elementary i k s c X R e Y₀ W₀ ik hs ic ke mx my
    obtain_dep ⟨u, _, xu⟩ := copy.1.1.2.2 x (old.1.1.input_mem_of_pairMember xy)
    obtain_dep ⟨w, yw, wz⟩ := (comp'.2 y z).mp yz
    have uw := square x y u w xy xu yw
    exact (comp.2 x z).mpr ⟨u, xu, other.commute k l v g g' kv kg lg' u w z uw wz⟩
  have cocone : It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d' Y S V := ⟨other.model, vf.1, vf.2.1, typed, commute⟩
  obtain_dep ⟨t, map, equation⟩ := nd_top_limit_factor_l Z h.tree.omega src h.linear lim.2.1 cone cocone
  have along i k f g s a b x y (ik : Rd_entry_d i k H) (hs : Rd_entry_d i s U)
      (hf : Rd_entry_d i f P) (hg : Rd_entry_d k g P') (ax : Rd_entry_d a x f)
      (ab : Rd_entry_d a b s) (by' : Rd_entry_d b y g) : Rd_entry_d x y t := by
    have hi := (cone.domain i).mpr ⟨f, hf⟩
    obtain_dep ⟨c, X, R, ic, mx⟩ := src.model_l Z hi
    obtain_dep ⟨p, _, comp⟩ := composed ik hs hg ic mx
    have hp := (read i p).mpr ⟨hi, k, s, g, ik, hs, hg, comp⟩
    exact equation i f p a x y hf hp ax ((comp.2 a y).mpr ⟨b, ab, by'⟩)
  refine ⟨t, ⟨map, ?_⟩⟩
  intro x y
  constructor
  · intro xy
    obtain_dep ⟨i, f, a, hf, ax⟩ := cone.cover x (map.1.1.input_mem_of_pairMember xy)
    have hi := (cone.domain i).mpr ⟨f, hf⟩
    obtain_dep ⟨k, hk, ik⟩ := stage.indices.2.2 i hi
    obtain_dep ⟨s, hs⟩ := (stage.domain i).mp hi
    obtain_dep ⟨g, hg⟩ := (other.domain k).mp hk
    obtain_dep ⟨c, X, R, ic, mx⟩ := src.model_l Z hi
    obtain_dep ⟨e, B, O, ke, mb⟩ := dst.model_l Z hk
    have left := cone.elementary i f c X R hf ic mx
    have copy := stage.elementary i k s c X R e B O ik hs ic ke mx mb
    obtain_dep ⟨b, hb, ab⟩ := copy.1.1.2.2 a (left.1.1.input_mem_of_pairMember ax)
    obtain_dep ⟨y', _, by'⟩ := (other.elementary k g e B O hg ke mb).1.1.2.2 b hb
    have eq := map.1.1.1.2 x y' y (along i k f g s a b x y' ik hs hf hg ax ab by') xy
    exact ⟨i, k, f, g, s, a, b, ik, hs, hf, hg, ax, ab, eq ▸ by'⟩
  · rintro ⟨i, k, f, g, s, a, b, ik, hs, hf, hg, ax, ab, by'⟩
    exact along i k f g s a b x y ik hs hf hg ax ab by'

end YesMetaZFC.SetTheory.LargeCardinal
