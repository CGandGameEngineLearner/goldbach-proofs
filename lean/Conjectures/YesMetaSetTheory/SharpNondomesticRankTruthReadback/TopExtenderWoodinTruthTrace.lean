import YesMetaZFC.Model.SetTheory.Internal.SyntaxSource

/-! # 传递载体中的同一内部真值步 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

section

variable (K : M.Models KP) {X : M.Domain} (tx : M.TransitiveSet X)
  (nx : Nonempty {x : M.Domain // M.mem x X})
  (px : ∀ a b, M.mem a X → M.mem b X → ∃ p, M.mem p X ∧ Pair_d M p a b)

private theoremₛ nd_rt_update_l (f i x g : (rt_model_l X nx).Domain) :
    Senv_update_d (rt_pair_l tx nx K.1 px) f i x g ↔ Senv_update_d (kp_pair_l K) f.val i.val x.val g.val := by
  have entry := rt_entry_l tx nx K.1
  have eq (a b : (rt_model_l X nx).Domain) : a.val = b.val ↔ a = b := ⟨Subtype.ext, congrArg Subtype.val⟩
  constructor
  · rintro ⟨rel, update⟩
    refine ⟨(rt_relation_l K.1 (KP.exists_pair K) tx nx px g).mp rel, fun j y => ⟨?_, ?_⟩⟩
    · intro h
      have jy := rd_entry_transitive_l tx g.property h
      let j' : (rt_model_l X nx).Domain := ⟨j, jy.1⟩
      let y' : (rt_model_l X nx).Domain := ⟨y, jy.2⟩
      rcases (update j' y').mp ((entry j' y' g).mpr h) with ⟨ji, yx⟩ | ⟨ji, old⟩
      · exact Or.inl ⟨(eq j' i).mpr ji, (eq y' x).mpr yx⟩
      · exact Or.inr ⟨fun h => ji ((eq j' i).mp h), (entry j' y' f).mp old⟩
    · rintro (⟨rfl, rfl⟩ | ⟨ji, old⟩)
      · exact (entry i x g).mp ((update i x).mpr (Or.inl ⟨rfl, rfl⟩))
      · have jy := rd_entry_transitive_l tx f.property old
        let j' : (rt_model_l X nx).Domain := ⟨j, jy.1⟩
        let y' : (rt_model_l X nx).Domain := ⟨y, jy.2⟩
        exact (entry j' y' g).mp ((update j' y').mpr
          (Or.inr ⟨fun e => ji ((eq j' i).mpr e), (entry j' y' f).mpr old⟩))
  · rintro ⟨rel, update⟩
    refine ⟨(rt_relation_l K.1 (KP.exists_pair K) tx nx px g).mpr rel, fun j y => ?_⟩
    exact (entry j y g).trans ((update j.val y.val).trans (or_congr
      (and_congr (eq j i) (eq y x)) (and_congr (not_congr (eq j i)) (entry j y f).symm)))

private theoremₛ nd_rt_truth_argument_l (A R H f i j : (rt_model_l X nx).Domain) (k : Nat) :
    Sarg_d (rt_pair_l tx nx K.1 px) k A R H f i j ↔ Sarg_d (kp_pair_l K) k A.val R.val H.val f.val i.val j.val := by
  have entry := rt_entry_l tx nx K.1
  rcases k with _ | (_ | (_ | k))
  · constructor
    · rintro ⟨x, y, hx, hy, hxy⟩
      exact ⟨x.val, y.val, (entry i x f).mp hx, (entry j y f).mp hy, (entry x y R).mp hxy⟩
    · rintro ⟨x, y, hx, hy, hxy⟩
      let x' : (rt_model_l X nx).Domain := ⟨x, (rd_entry_transitive_l tx f.property hx).2⟩
      let y' : (rt_model_l X nx).Domain := ⟨y, (rd_entry_transitive_l tx f.property hy).2⟩
      exact ⟨x', y', (entry i x' f).mpr hx, (entry j y' f).mpr hy, (entry x' y' R).mpr hxy⟩
  · constructor
    · rintro ⟨x, hx, hy⟩
      exact ⟨x.val, (entry i x f).mp hx, (entry j x f).mp hy⟩
    · rintro ⟨x, hx, hy⟩
      let x' : (rt_model_l X nx).Domain := ⟨x, (rd_entry_transitive_l tx f.property hx).2⟩
      exact ⟨x', (entry i x' f).mpr hx, (entry j x' f).mpr hy⟩
  · constructor
    · rintro ⟨U, V, hu, hv, hf⟩
      exact ⟨U.val, V.val, (entry i U H).mp hu, (entry j V H).mp hv, hf⟩
    · rintro ⟨U, V, hu, hv, hf⟩
      let U' : (rt_model_l X nx).Domain := ⟨U, (rd_entry_transitive_l tx H.property hu).2⟩
      let V' : (rt_model_l X nx).Domain := ⟨V, (rd_entry_transitive_l tx H.property hv).2⟩
      exact ⟨U', V', (entry i U' H).mpr hu, (entry j V' H).mpr hv, hf⟩
  · constructor
    · rintro ⟨U, hu, x, g, hx, update, hg⟩
      exact ⟨U.val, (entry j U H).mp hu, x.val, g.val, hx, (nd_rt_update_l K tx nx px f i x g).mp update, hg⟩
    · rintro ⟨U, hu, x, g, hx, update, hg⟩
      let U' : (rt_model_l X nx).Domain := ⟨U, (rd_entry_transitive_l tx H.property hu).2⟩
      let x' : (rt_model_l X nx).Domain := ⟨x, tx A.val A.property x hx⟩
      let g' : (rt_model_l X nx).Domain := ⟨g, tx U U'.property g hg⟩
      exact ⟨U', (entry j U' H).mpr hu, x', g', hx, (nd_rt_update_l K tx nx px f i x' g').mpr update, hg⟩

private theoremₛ nd_rt_truth_node_l (A R H c f : (rt_model_l X nx).Domain) :
    Snode_d (rt_pair_l tx nx K.1 px) A R H c f ↔ Snode_d (kp_pair_l K) A.val R.val H.val c.val f.val := by
  have op := rt_sop_l K.1 (KP.exists_pair K) tx nx px
  constructor
  · rintro ⟨k, i, j, code, value⟩
    exact ⟨k, i.val, j.val, (op k.val c i j).mp code,
      (nd_rt_truth_argument_l K tx nx px A R H f i j k.val).mp value⟩
  · rintro ⟨k, i, j, code, value⟩
    have parts := code
    obtain_dep ⟨a, o, _, ha, hc⟩ := parts
    have haX := (hc.mem_l M tx c.property).2
    obtain ⟨hi, hj⟩ := ha.mem_l M tx haX
    let i' : (rt_model_l X nx).Domain := ⟨i, hi⟩
    let j' : (rt_model_l X nx).Domain := ⟨j, hj⟩
    exact ⟨k, i', j', (op k.val c i' j').mpr code,
      (nd_rt_truth_argument_l K tx nx px A R H f i' j' k.val).mpr value⟩

private theoremₛ nd_rt_truth_at_l (A R F H f : (rt_model_l X nx).Domain) :
    Seval_at_d (rt_pair_l tx nx K.1 px) A R F H f ↔ Seval_at_d (kp_pair_l K) A.val R.val F.val H.val f.val := by
  have entry := rt_entry_l tx nx K.1
  have domain := rt_domain_l K.1 (KP.exists_pair K) tx nx px
  constructor
  · rintro ⟨i, c, dom, code, value⟩
    exact ⟨i.val, c.val, (domain i H).mp dom, (entry i c F).mp code,
      (nd_rt_truth_node_l K tx nx px A R H c f).mp value⟩
  · rintro ⟨i, c, dom, code, value⟩
    obtain ⟨hi, hc⟩ := rd_entry_transitive_l tx F.property code
    let i' : (rt_model_l X nx).Domain := ⟨i, hi⟩
    let c' : (rt_model_l X nx).Domain := ⟨c, hc⟩
    exact ⟨i', c', (domain i' H).mpr dom, (entry i' c' F).mpr code,
      (nd_rt_truth_node_l K tx nx px A R H c' f).mpr value⟩

private theoremₛ nd_rt_truth_step_l (A R E F P Y : (rt_model_l X nx).Domain) :
    Seval_step_d (rt_pair_l tx nx K.1 px) A R E F P Y ↔ Seval_step_d (kp_pair_l K) A.val R.val E.val F.val P.val Y.val := by
  have atRow := nd_rt_truth_at_l K tx nx px A R F P
  constructor
  · intro step f
    constructor
    · intro hf
      let f' : (rt_model_l X nx).Domain := ⟨f, tx Y.val Y.property f hf⟩
      obtain ⟨inSpace, value⟩ := (step f').mp hf
      exact ⟨inSpace, (atRow f').mp value⟩
    · rintro ⟨hf, value⟩
      let f' : (rt_model_l X nx).Domain := ⟨f, tx E.val E.property f hf⟩
      exact (step f').mpr ⟨hf, (atRow f').mpr value⟩
  · intro step f
    exact (step f.val).trans (and_congr Iff.rfl (atRow f).symm)

/-- 每一步的原限制图仍可在背景中直接核验。 -/
theoremₛ nd_rt_truth_table_l (A R E F n H : (rt_model_l X nx).Domain) (run : Seval_d (rt_pair_l tx nx K.1 px) A R E F n H) :
    Seval_d (kp_pair_l K) A.val R.val E.val F.val n.val H.val := by
  have entry := rt_entry_l tx nx K.1
  have cut := rt_restriction_l K.1 (KP.exists_pair K) tx nx px
  refine ⟨(rt_sequence_l K tx nx px H n).mp run.1, ?_⟩
  intro i hi Y hiy
  obtain ⟨hiX, hYX⟩ := rd_entry_transitive_l tx H.property hiy
  let i' : (rt_model_l X nx).Domain := ⟨i, hiX⟩
  let Y' : (rt_model_l X nx).Domain := ⟨Y, hYX⟩
  obtain_dep ⟨P, hp, step⟩ := run.2 i' hi Y' ((entry i' Y' H).mpr hiy)
  exact ⟨P.val, (cut P H i').mp hp, (nd_rt_truth_step_l K tx nx px A R E F P Y').mp step⟩

end

section

variable (K : M.Models KP) {X V : M.Domain}
  (tx : M.TransitiveSet X) (nx : Nonempty {x : M.Domain // M.mem x X})
  (px : ∀ a b, M.mem a X → M.mem b X → ∃ p, M.mem p X ∧ Pair_d M p a b)
  (tv : M.TransitiveSet V) (nv : Nonempty {x : M.Domain // M.mem x V})
  (pv : ∀ a b, M.mem a V → M.mem b V → ∃ p, M.mem p V ∧ Pair_d M p a b)

/-- 保留表的同一集合码，并用每一步的同一限制图验证目标递归。 -/
theoremₛ nd_rt_truth_table_copy_l (A R E F n H : (rt_model_l X nx).Domain) (run : Seval_d (rt_pair_l tx nx K.1 px) A R E F n H)
    (aV : M.mem A.val V) (rV : M.mem R.val V) (eV : M.mem E.val V)
    (fV : M.mem F.val V) (nV : M.mem n.val V) (hV : M.mem H.val V)
    (restrictionInside : ∀ P i : (rt_model_l X nx).Domain, (rt_model_l X nx).IsRestrictionOf (rt_pair_l tx nx K.1 px) P H i → M.mem P.val V) :
    Seval_d (rt_pair_l tv nv K.1 pv) ⟨A.val, aV⟩ ⟨R.val, rV⟩ ⟨E.val, eV⟩ ⟨F.val, fV⟩ ⟨n.val, nV⟩ ⟨H.val, hV⟩ := by
  let H' : (rt_model_l V nv).Domain := ⟨H.val, hV⟩
  have entryX := rt_entry_l tx nx K.1
  have entryV := rt_entry_l tv nv K.1
  have cutX := rt_restriction_l K.1 (KP.exists_pair K) tx nx px
  have cutV := rt_restriction_l K.1 (KP.exists_pair K) tv nv pv
  refine ⟨(rt_sequence_l K tv nv pv H' ⟨n.val, nV⟩).mpr ((rt_sequence_l K tx nx px H n).mp run.1), ?_⟩
  intro i hi Y hiy
  have row := (entryV i Y H').mp hiy
  obtain ⟨hiX, hYX⟩ := rd_entry_transitive_l tx H.property row
  let i₀ : (rt_model_l X nx).Domain := ⟨i.val, hiX⟩
  let Y₀ : (rt_model_l X nx).Domain := ⟨Y.val, hYX⟩
  obtain_dep ⟨P, hp, step⟩ := run.2 i₀ hi Y₀ ((entryX i₀ Y₀ H).mpr row)
  let P' : (rt_model_l V nv).Domain := ⟨P.val, restrictionInside P i₀ hp⟩
  exact ⟨P', (cutV P' H' i).mpr ((cutX P H i₀).mp hp),
    (nd_rt_truth_step_l K tv nv pv ⟨A.val, aV⟩ ⟨R.val, rV⟩ ⟨E.val, eV⟩ ⟨F.val, fV⟩ P' Y).mpr
      ((nd_rt_truth_step_l K tx nx px A R E F P Y₀).mp step)⟩

end

end YesMetaZFC.SetTheory.LargeCardinal
