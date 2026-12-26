import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01ArBase
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01bArRank
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03Stage
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03bMotion
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03cPortal
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03dBundle1
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03eBundle2
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03fBundle3
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03gBundle4
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03hBundle5
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03iWc

-- Copyright 2025 OpenAI. All rights reserved.
-- Licensed under the Apache License, Version 2.0.
-- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
-- (OAI/NumberTheory/ShaFiniteness/Bundle/WC/Spec.lean)


/-! Consequences of the specialization laws. -/

section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle
open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A B : W.Bundle)


theorem rank_loc (v) : (A.loc v).rank = A.obj.vol := by
  rw [← Tower.Sub.rank_top, ← A.red_top v, A.rank_red v ⊤, Obj.len_top]

theorem len_trace (v) {d} (hd : 0 ≤ d) (X) :
    len (A.trace v d X) = len X * d := by
  change len ((A.red v X).cut (A.base v) ((A.base v).down d)) = len X * d
  rw [Tower.Sub.len_cut_down _ _ hd, W.unit, one_mul, rank_red]

omit [W.Sound] in
theorem trace_mono (v d) : Monotone (A.trace v d) :=
  fun _ _ h => Tower.Sub.cut_mono (A.red_mono v h) _ _

theorem trace_top (v d) : A.trace v d ⊤ = ⊤ := by
  change (A.red v ⊤).cut (A.base v) ((A.base v).down d) = ⊤
  rw [A.red_top v]; exact Tower.Sub.cut_top _ _
theorem trace_bot (v d) : A.trace v d ⊥ = ⊥ := by
  change (A.red v ⊥).cut (A.base v) ((A.base v).down d) = ⊥
  rw [A.red_bot v]; exact Tower.Sub.cut_bot _ _

variable {A B} {C D : W.Bundle} {f f' : (Stage.Obj.Hom (A.obj) (B.obj))} {v : V}
  {g g' : (Tower.Hom (A.loc v) (B.loc v))}

omit [W.Sound] in
theorem sync_iff : A.Sync B f v g ↔ (A.prod B).red v f.graph = g.graph := by
  constructor
  · intro h; apply Tower.Sub.ext; rintro ⟨x, y⟩; exact (h x y).trans (Tower.Hom.mem_graph g (z := (x, y))).symm
  · intro h x y; exact show (x, y) ∈ (A.prod B).red v f.graph ↔ g x = y by rw [h]; exact Tower.Hom.mem_graph g (z := (x, y))

omit [W.Sound] in
theorem Sync.graph (h : A.Sync B f v g) : (A.prod B).red v f.graph = g.graph :=
  sync_iff.mp h

theorem graphOn_top {C : Stage} {X Y : C.Obj} (f : (Stage.Obj.Hom (X) (Y))) :
    f.graphOn ⊤ = f.graph := by apply Cut.ext; rintro ⟨x, y⟩; exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

theorem len_graph {C : Stage} {X Y : C.Obj} (f : (Stage.Obj.Hom (X) (Y))) :
    len f.graph = X.vol := by rw [← graphOn_top f, Stage.Obj.Hom.len_graphOn, Obj.len_top]


theorem sync_of_le (h : (A.prod B).red v f.graph ≤ g.graph) :
    A.Sync B f v g := by
  have hr : g.graph.rank ≤ ((A.prod B).red v f.graph).rank := by
    have h1 : ((A.prod B).red v f.graph).rank = A.obj.vol :=
      (Bundle.rank_red (A.prod B) v f.graph).trans (len_graph f)
    have h2 : g.graph.rank = A.obj.vol :=
      (Tower.Hom.rank_graph g).trans (rank_loc A v)
    rw [h1, h2]
  exact sync_iff.mpr (Tower.Sub.eq_of_rank h hr)

theorem sync_of_ge (h : g.graph ≤ (A.prod B).red v f.graph) :
    A.Sync B f v g := by
  have hr : ((A.prod B).red v f.graph).rank ≤ g.graph.rank := by
    have h1 : ((A.prod B).red v f.graph).rank = A.obj.vol :=
      (Bundle.rank_red (A.prod B) v f.graph).trans (len_graph f)
    have h2 : g.graph.rank = A.obj.vol :=
      (Tower.Hom.rank_graph g).trans (rank_loc A v)
    rw [h1, h2]
  exact sync_iff.mpr (Tower.Sub.eq_of_rank h hr).symm

theorem Sync.prod {f' : (Stage.Obj.Hom (A.obj) (C.obj))} {g' : (Tower.Hom (A.loc v) (C.loc v))}
    (h : A.Sync B f v g) (k : A.Sync C f' v g') :
    A.Sync (B.prod C) (f.prod f') v (g.prod g') := by
  have hs := ((B.spec_inl C v).sync.comp h).add ((B.spec_inr C v).sync.comp k)
  have hf : f.prod f' = (B.obj.inl C.obj).comp f + (B.obj.inr C.obj).comp f' :=
    Obj.Hom.ext fun _ => Prod.ext (add_zero _).symm (zero_add _).symm
  have hg : g.prod g' = ((B.loc v).inl (C.loc v)).comp g + ((B.loc v).inr (C.loc v)).comp g' :=
    Tower.Hom.ext fun _ => Prod.ext (add_zero _).symm (zero_add _).symm
  exact (congrArg₂ (fun p q => A.Sync (B.prod C) p v q) hf hg).mpr hs

theorem Sync.prodMap {f' : (Stage.Obj.Hom (C.obj) (D.obj))} {g' : (Tower.Hom (C.loc v) (D.loc v))}
    (h : A.Sync B f v g) (k : C.Sync D f' v g') :
    (A.prod C).Sync (B.prod D) (f.prodMap f') v (g.prodMap g') :=
  (h.comp (A.spec_fst C v).sync).prod (k.comp (A.spec_snd C v).sync)


/-- Reflect along a specializing monomorphism. -/
theorem Sync.of_comp_injective {f' : (Stage.Obj.Hom (B.obj) (C.obj))} {g' : (Tower.Hom (B.loc v) (C.loc v))}
    (h : B.Sync C f' v g') (hi : Function.Injective g')
    (k : A.Sync C (f'.comp f) v (g'.comp g)) : A.Sync B f v g := by
  apply sync_of_le
  rintro ⟨x,y⟩ hx
  have hmg : (x, y) ∈ g.graph ↔ g x = y := Tower.Hom.mem_graph g (z := (x, y))
  exact hmg.mpr (hi ((k _ _).mp (((A.spec_id v).sync.prodMap h).carries
    (Obj.Hom.map_le.mpr fun _ hz => congrArg f' (Obj.Hom.mem_graph.mp hz)) hx)))

theorem Sync.of_comp_surjective {f' : (Stage.Obj.Hom (C.obj) (A.obj))} {g' : (Tower.Hom (C.loc v) (A.loc v))}
    (h : C.Sync A f' v g') (hs : Function.Surjective g')
    (k : C.Sync B (f.comp f') v (g.comp g')) : A.Sync B f v g := by
  apply sync_of_ge
  rintro ⟨x,y⟩ hx
  obtain ⟨x,rfl⟩ := hs x
  have hx' := (k x y).mpr ((Tower.Hom.mem_graph g).mp hx)
  exact (h.prodMap (B.spec_id v).sync).carries
    (Obj.Hom.map_le.mpr fun _ hz => hz) hx'


theorem Sync.inverse {f' : (Stage.Obj.Hom (B.obj) (A.obj))} {g' : (Tower.Hom (B.loc v) (A.loc v))}
    (h : A.Sync B f v g)
    (l : Function.LeftInverse f' f)
    (l' : Function.LeftInverse g' g)
    (r' : Function.RightInverse g' g) :
    B.Sync A f' v g' := by
  apply h.of_comp_surjective r'.surjective
  rw [show f'.comp f = A.obj.id from Obj.Hom.ext l,
    show g'.comp g = (A.loc v).id from Tower.Hom.ext l']
  exact (A.spec_id v).sync

theorem Sync.leftInverse {f' : (Stage.Obj.Hom (B.obj) (A.obj))} {g' : (Tower.Hom (B.loc v) (A.loc v))}
    (h : A.Sync B f v g) (k : B.Sync A f' v g') (l : Function.LeftInverse f' f) :
    Function.LeftInverse g' g := by
  have h' := k.comp h
  rw [show f'.comp f = A.obj.id from Obj.Hom.ext l] at h'
  exact DFunLike.congr_fun (h'.unique (A.spec_id v).sync)


namespace Spec

theorem carries (h : A.Spec B f v g) {X Y} (k : f.map X ≤ Y) :
    g.Carries (A.red v X) (B.red v Y) := h.sync.carries k

theorem bar_map_le (h : A.Spec B f v g) (d) {X Y} (k : f.map X ≤ Y) :
    (h.bar d).map (A.trace v d X) ≤ B.trace v d Y := by
  rw [Obj.Hom.map_le]
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Tower.Sub.mem_cut.mp hz
  rw [bar]
  change (g.win h.sends (h.sends.down d)) ((A.base v).cls ((A.base v).down d) x) ∈ B.trace v d Y
  rw [Tower.Hom.win_cls]
  exact Tower.Sub.mem_cut.mpr ⟨_,h.carries k hx,rfl⟩

theorem comp {f' : (Stage.Obj.Hom (B.obj) (C.obj))} {g' : (Tower.Hom (B.loc v) (C.loc v))}
    (h : B.Spec C f' v g') (k : A.Spec B f v g) : A.Spec C (f'.comp f) v (g'.comp g) :=
  ⟨h.sync.comp k.sync,h.sends.comp k.sends⟩

theorem add (h : A.Spec B f v g) (k : A.Spec B f' v g') : A.Spec B (f+f') v (g+g') :=
  ⟨h.sync.add k.sync,h.sends.add k.sends⟩

theorem neg (h : A.Spec B f v g) : A.Spec B (-f) v (-g) :=
  ⟨h.sync.neg,h.sends.neg⟩

theorem sub (h : A.Spec B f v g) (k : A.Spec B f' v g') : A.Spec B (f-f') v (g-g') := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add k.neg


theorem prod {f' : (Stage.Obj.Hom (A.obj) (C.obj))} {g' : (Tower.Hom (A.loc v) (C.loc v))}
    (h : A.Spec B f v g) (k : A.Spec C f' v g') :
    A.Spec (B.prod C) (f.prod f') v (g.prod g') :=
  ⟨h.sync.prod k.sync, fun _ hx => ⟨h.sends hx,k.sends hx⟩⟩

theorem prodMap {f' : (Stage.Obj.Hom (C.obj) (D.obj))} {g' : (Tower.Hom (C.loc v) (D.loc v))}
    (h : A.Spec B f v g) (k : C.Spec D f' v g') :
    (A.prod C).Spec (B.prod D) (f.prodMap f') v (g.prodMap g') :=
  ⟨h.sync.prodMap k.sync, fun _ hx => ⟨h.sends hx.1,k.sends hx.2⟩⟩

end Spec
end Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle
