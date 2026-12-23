import Mathlib
import Conjectures.Bsd.ClosureP02EvalTheory.Assembly

/- Modified from openai/math, BSD/RADCOM/Cat/Factor.lean and FactorIso.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Here factorizations also carry their image and kernel equations. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core
variable {C : Sheet} {X Y : C.Ob} {f i p : C.Arr}

theorem graph_exists {R : C.Cut} (le : R ≤ (X.plus Y).full)
    (h : ∀ x, ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ R) :
    ∃ g : C.Arr, g.On X Y ∧ ∀ x, X.zip Y x (g x) ∈ R := by
  choose g hg using fun x => (h x).exists
  have e {x y} (hy : y ∈ Y.full) (m : X.zip Y x y ∈ R) : g x = y :=
    (h x).unique (hg x) ⟨hy,m⟩
  let G : C.El →+ C.El := {
    toFun := g
    map_zero' := e Y.full.zero_mem (by rw [Ob.zip_zero_zero];exact R.zero_mem)
    map_add' := fun x y => e (Y.full.add_mem (hg x).1 (hg y).1)
      (by rw [Ob.zip_add]; exact R.add_mem (hg x).2 (hg y).2) }
  have a : G ∈ C.arrows X Y := by
    refine C.graph_rule X Y G (fun x => e (hg x).1 (by change X.zip Y (X.id x) (g x) ∈ R; rw [Ob.zip_id_left];exact (hg x).2))
      (fun x => (hg x).1) ?_
    suffices (C.fiber X).map (C.inl X Y + (C.inr X Y).comp G) = R.sg by
      rw [this];exact R.adm
    ext z
    change (∃ x ∈ X.full, X.zip Y x (g x) = z) ↔ z ∈ R
    constructor
    · rintro ⟨x,_,rfl⟩
      exact (hg x).2
    · intro hz
      have q := Ob.unzip z (le hz)
      refine ⟨_,Ob.fst_mem (X := X) (Y := Y) z,?_⟩
      rw [e (Ob.snd_mem (X := X) (Y := Y) z) (q.symm ▸ hz)]
      exact q
  exact ⟨⟨X,Y,G,a⟩,⟨rfl,rfl⟩,fun x => (hg x).2⟩

theorem factor_mono (mi : i.Mono) (t : f.tgt = i.tgt) (le : f.im ≤ i.im) :
    ∃ g : C.Arr, g.On f.src i.src ∧ i.comp g = f ∧ g.ker = f.ker ∧
      g.im = i.comap f.im := by
  let d := (f.comp (f.src.fst i.src)) - (i.comp (f.src.snd i.src))
  have par : (f.comp (f.src.fst i.src)).Par (i.comp (f.src.snd i.src)) := ⟨rfl,t⟩
  have m (x y : C.El) : f.src.zip i.src x y ∈ d.ker ↔ f x = i y := by
    rw [Arr.mem_ker,and_iff_right (show f.src.zip i.src x y ∈ d.src.full from Ob.zip_mem _ _)]
    unfold d
    rw [Arr.sub_apply par,Arr.comp_apply,Arr.comp_apply,Ob.fst_zip,Ob.snd_zip,
      Arr.apply_id rfl,Arr.apply_id rfl,sub_eq_zero]
  have total' (x) : ∃! y, y ∈ i.src.full ∧ f.src.zip i.src x y ∈ d.ker := by
    obtain ⟨y,hy,a⟩ := Arr.mem_im.mp (le (f.apply_mem_im x))
    exact ⟨y,⟨hy,(m x y).mpr a.symm⟩,
      fun z hz => mi.inj hz.1 hy (((m x z).mp hz.2).symm.trans a.symm)⟩
  obtain ⟨g,hg,eq⟩ := graph_exists (X := f.src) (Y := i.src) d.ker_le_full total'
  have q : i.comp g = f := Arr.extA _ _ hg.src t.symm fun x => ((m x _).mp (eq x)).symm
  refine ⟨g,hg,q,by rw [← mi.ker_comp hg.tgt,q],?_⟩
  have a := mi.comap_map (show g.im ≤ i.src.full by rw [← hg.tgt];exact g.im_le_full)
  rw [← Arr.im_comp,q] at a
  exact a.symm

theorem factor_epi (ep : p.Epi) (s : f.src = p.src) (le : p.ker ≤ f.ker) :
    ∃ g : C.Arr, g.On p.tgt f.tgt ∧ g.comp p = f ∧ g.im = f.im ∧
      g.ker = p.map f.ker := by
  have m (x : C.El) : p.tgt.zip f.tgt (p x) (f x) ∈ (p.pair f).im := by
    rw [← Arr.pair_apply s.symm]
    exact (p.pair f).apply_mem_im _
  have total' (y) : ∃! z, z ∈ f.tgt.full ∧ p.tgt.zip f.tgt y z ∈ (p.pair f).im := by
    obtain ⟨x,hx,e⟩ := ep.surj (p.tgt.id_mem y)
    refine ⟨f x,⟨f.apply_mem _,by rw [← Ob.zip_id_left y (f x),← e]; exact m x⟩,?_⟩
    rintro z ⟨hz,h⟩
    obtain ⟨a,ha,b⟩ := Arr.mem_im.mp h
    rw [Arr.pair_apply s.symm] at b
    have bx := congrArg (fun t => p.tgt.fst f.tgt t) b
    have bz := congrArg (fun t => p.tgt.snd f.tgt t) b
    rw [Ob.fst_zip,Ob.fst_zip,Ob.id_apply (p.apply_mem a),← e] at bx
    rw [Ob.snd_zip,Ob.snd_zip,Ob.id_apply (f.apply_mem a),Ob.id_apply hz] at bz
    have hk : a-x ∈ p.ker := Arr.mem_ker.mpr ⟨Cut.sub_mem _ ha hx,by rw [map_sub,bx,sub_self]⟩
    have z' := (Arr.mem_ker.mp (le hk)).2
    rwa [map_sub,bz,sub_eq_zero] at z'
  obtain ⟨g,hg,eq⟩ := graph_exists (X := p.tgt) (Y := f.tgt) (p.pair f).im_le_full total'
  have q : g.comp p = f := by
    refine Arr.extA _ _ s.symm hg.tgt fun x => ?_
    exact (total' (p x)).unique ⟨hg.apply_mem _,eq _⟩ ⟨f.apply_mem _,m x⟩
  refine ⟨g,hg,q,by rw [← ep.im_comp hg.src.symm,q],?_⟩
  have a := ep.map_comap (show g.ker ≤ p.tgt.full by rw [← hg.src];exact g.ker_le_full)
  rw [← Arr.ker_comp hg.src.symm,q] at a
  exact a.symm

end EvalReduction.Core
