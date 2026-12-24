import Mathlib
import Conjectures.Bsd.ClosureC04RTheory.Compat
import Conjectures.Bsd.ClosureC04RTheory.RightNeutral
import Conjectures.Bsd.ClosureC04RTheory.KernelBalanced

/- Adapted from openai/math, Copyright OpenAI contributors, Apache-2.0,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/BSD/RADCOM/C04/Exact/Proof/{Tests,Stage}.lean
   and C04/Slot/SharpCut.lean. Also uses the tensor factorization
   argument from ClosureP02EvalTheory.Tensor.
   Changes: use the right tensor and the symmetry to compute the
   degrees of reductions, prove the sum formula from projections,
   and verify the two transport directions on the underlying maps. -/
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07
open Sheet.Map.Total RNeutral Conjectures.Bsd.C04RTheoryKB
open MeasureTheory Filter Topology
noncomputable section
namespace BStage

section
variable {W : Coh} [W.Here] {A B : W.C.Ob} {f : W.C.Arr}
theorem cutIm (W : Coh) (f : W.C.Arr) : W.η.cut f.im = (W.η.arr f).im := by
  rw [Arr.im,Conjectures.Bsd.C04RTheoryCompat.cut_map W.η _ _ (all _) (all _) le_rfl,Conjectures.Bsd.C04RTheoryCompat.cut_full W.η (all _),Arr.im,(Conjectures.Bsd.C04RTheoryCompat.arr_on W.η _).src]

theorem epiGen (e : f.Epi) : (W.η.arr f).Epi := by
  rw [Arr.Epi,← cutIm,show f.im = f.tgt.full from e,Conjectures.Bsd.C04RTheoryCompat.cut_full W.η (all _),(Conjectures.Bsd.C04RTheoryCompat.arr_on W.η _).tgt]

theorem rankSplit (W : Coh) (f : W.C.Arr) :
    len (W.η.cut f.im) + len (W.η.cut f.ker) = W.r f.src := by
  rw [cutIm,cutKer,Coh.r,← (Conjectures.Bsd.C04RTheoryCompat.arr_on W.η f).src]
  exact (W.η.arr f).len_add_ker

theorem rankQuot (W : Coh) (A : W.C.Ob) {U : W.C.Cut} (h : U ≤ A.full) :
    W.r (A.quot U) + len (W.η.cut U) = W.r A := by
  have e := rankSplit W (A.proj U)
  rw [Ob.ker_proj h,show (A.proj U).im = _ from (Ob.epi_proj A U : (A.proj U).im = (A.proj U).tgt.full),
    Conjectures.Bsd.C04RTheoryCompat.cut_full W.η (all _),Ob.len_full,Ob.tgt_proj,Ob.src_proj] at e
  exact e

theorem zeroCut {U : W.C.Cut} (u : U ≤ A.full)
    (r : len (W.η.cut U) = 0) (d : W.charge U = 0) : U = ⊥ := by
  have t : W.Tor (A.sub U) := (rankSub W A u).trans r
  have k : W.d (A.sub U) = 0 := (W.charge.obj_sub A U u).trans d
  have eq : (A.sub U).full = ⊥ := by
    by_contra h
    exact (W.tor_pos t h).ne k.symm
  have im : (A.incl U).im = U := Ob.im_incl u
  rw [← im,Arr.im,Ob.src_incl,eq,Arr.map_bot]

theorem isoM (m : f.Mono) (r : W.r f.src = W.r f.tgt) (d : W.d f.src = W.d f.tgt) : f.Iso := by
  have rm : len (W.η.cut f.im) = W.r f.tgt := by
    rw [cutIm]
    exact (arrMono W.η m).len_eq.trans (by rw [(Conjectures.Bsd.C04RTheoryCompat.arr_on W.η f).src];exact r)
  have dm : W.charge f.im = W.d f.tgt := (chargeMapMono W.charge m le_rfl).trans d
  have eq := rankQuot W f.tgt f.im_le_full
  rw [rm] at eq
  have t : W.Tor (f.tgt.quot f.im) := by unfold Coh.Tor; linarith
  have h : W.d (f.tgt.quot f.im) = 0 :=
    (W.charge.obj_quot _ _ f.im_le_full).trans (sub_eq_zero.mpr dm.symm)
  have z : (f.tgt.quot f.im).full = ⊥ := by
    by_contra hz
    exact (W.tor_pos t hz).ne h.symm
  have e := (Ob.epi_proj f.tgt f.im : (f.tgt.proj f.im).im = (f.tgt.proj f.im).tgt.full)
  rw [Arr.Epi,Ob.tgt_proj,z] at e
  refine ⟨m,le_antisymm f.im_le_full ?_⟩
  have j := (Arr.map_eq_bot_iff (f:=f.tgt.proj f.im) le_rfl).mp e
  rw [Ob.src_proj,Ob.ker_proj f.im_le_full] at j
  exact j

theorem isoE (e : f.Epi) (r : W.r f.src = W.r f.tgt) (d : W.d f.src = W.d f.tgt) : f.Iso := by
  have rr := rankSplit W f
  rw [cutIm,show len (W.η.arr f).im = _ from (epiGen e).len_eq,(Conjectures.Bsd.C04RTheoryCompat.arr_on W.η _).tgt,r] at rr
  have dd := chargeKerAdd W.charge f
  rw [show f.im = f.tgt.full from e] at dd
  refine ⟨zeroCut f.ker_le_full ?_ ?_,e⟩
  · unfold Coh.r at rr
    linarith
  · unfold Coh.d at d
    linarith
end

section
variable {W : Coh} [W.Here] {A B D E : W.C.Ob} {f g i j : W.C.Arr}

theorem rankPlus (W : Coh) [W.Here] (A B : W.C.Ob) :
    W.r (A.plus B) = W.r A + W.r B := by
  have e := (Conjectures.Bsd.C04RTheoryCompat.arr_on W.η (A.fst B)).src
  rw [Map.StrictAdd.fst A B (all _) (all _)] at e
  change (W.η.ob A).plus (W.η.ob B) = W.η.ob (A.plus B) at e
  unfold Coh.r
  rw [← e,Ob.rk_plus]

theorem irr (W : Coh) [W.Here] {A B : W.C.Ob} {f : W.C.Arr} (a : f.On A B) (e : W.r A = W.r B) :
    (W.η.arr f).src.rk = (W.η.arr f).tgt.rk := by
  rw [(Conjectures.Bsd.C04RTheoryCompat.arr_on W.η _).src,(Conjectures.Bsd.C04RTheoryCompat.arr_on W.η _).tgt,a.src,a.tgt]
  exact e

theorem genericTop (a : f.On A B) (b : g.On D E) (u : i.On A D) (v : j.On B E)
    (sq : j.comp f = g.comp i) (m : i.Mono) (ig : (W.η.arr g).Iso) (e : W.r A = W.r B) :
    (W.η.arr f).Iso := by
  have p := u.tgt.trans b.src.symm
  have c := congrArg W.η.arr sq
  rw [W.η.arr_comp' _ _ (a.tgt.trans v.src.symm) (all _) (all _) (all _),
      W.η.arr_comp' _ _ p (all _) (all _) (all _)] at c
  have mm := ig.1.comp (arrMono W.η m) (by rw [(Conjectures.Bsd.C04RTheoryCompat.arr_on W.η _).tgt,(Conjectures.Bsd.C04RTheoryCompat.arr_on W.η _).src,p])
  rw [← c] at mm
  exact mm.of_comp.iso_of_le (irr W a e).ge

theorem genericBot (a : f.On A B) (b : g.On D E) (u : i.On A D) (v : j.On B E)
    (sq : j.comp f = g.comp i) (ep : j.Epi) (ig : (W.η.arr f).Iso) (e : W.r D = W.r E) :
    (W.η.arr g).Iso := by
  have p := a.tgt.trans v.src.symm
  have c := congrArg W.η.arr sq
  rw [W.η.arr_comp' _ _ p (all _) (all _) (all _),
      W.η.arr_comp' _ _ (u.tgt.trans b.src.symm) (all _) (all _) (all _)] at c
  have mm := (epiGen ep).comp ig.2 (by rw [(Conjectures.Bsd.C04RTheoryCompat.arr_on W.η _).tgt,(Conjectures.Bsd.C04RTheoryCompat.arr_on W.η _).src,p])
  rw [c] at mm
  exact mm.of_comp.iso_of_le (irr W b e).le
end

section
variable {C : Sheet} [C.Tensor] {f : C.Arr}
theorem braidI (A B : C.Ob) : (Tensor.braid A B).Iso := by
  refine ⟨Arr.mono_of_left_inv (g:=Tensor.braid B A) ?_,Arr.epi_of_right_inv (g:=Tensor.braid B A) ?_⟩
  · rw [Tensor.braid_braid,(Tensor.braid_on A B).src]
  · rw [Tensor.braid_braid,(Tensor.braid_on A B).tgt]

theorem swapM {f g : C.Arr} (m : (f*g).Mono) : (g*f).Mono := by
  have h := (braidI f.tgt g.tgt).1.comp m (by rw [Tensor.tgt_mul,(Tensor.braid_on _ _).src])
  rw [Tensor.braid_nat] at h
  have e := h.comp (braidI g.src f.src).1 (by rw [Arr.src_comp,(Tensor.braid_on _ _).tgt,(Tensor.braid_on _ _).src])
  rw [Arr.comp_assoc, Tensor.braid_braid, Arr.comp_id (Tensor.src_mul g f)] at e
  exact e

theorem swapE {f g : C.Arr} (m : (f*g).Epi) : (g*f).Epi := by
  have h := (braidI f.tgt g.tgt).2.comp m (by rw [Tensor.tgt_mul,(Tensor.braid_on _ _).src])
  rw [Tensor.braid_nat] at h
  exact h.of_comp

theorem swapI {f g : C.Arr} (m : (f*g).Iso) : (g*f).Iso := ⟨swapM m.1,swapE m.2⟩
end

section
variable {W : Coh} [W.Here] {A B D E T : W.C.Ob} {f g i j : W.C.Arr}

theorem torR (h : W.Tor T) (A : W.C.Ob) : W.r (A*T) = 0 := by
  rw [rank_mul,show W.r T = 0 from h,mul_zero]

theorem degR (h : W.Tor T) (a : W.Bundle A) : W.d (A*T) = W.r A * W.d T := by
  rw [W.d_mul a,show W.r T = 0 from h,mul_zero,add_zero]

theorem monoR (h : W.Tor T) (a : W.Bundle A) (b : W.Bundle B) (u : i.On A B)
    (m : i.Mono) (s : W.Saturated B i.im) : (i*T.id).Mono := by
  have q := rankQuot W B s.le
  have l : len (W.η.cut i.im) = W.r A := by
    rw [cutIm]
    exact (arrMono W.η m).len_eq.trans (by rw [(Conjectures.Bsd.C04RTheoryCompat.arr_on W.η i).src,u.src];rfl)
  rw [l] at q
  have z := Conjectures.Bsd.C04RTheoryCompat.charge_mul_full (W:=W) s.le T
  rw [degR h s.bundle,degR h b,← q,add_mul] at z
  have k := chargeKerAdd W.charge (i*T.id)
  rw [im_right, (onR u T).src] at k
  change _ + _ = W.d (A*T) at k
  rw [degR h a] at k
  have rr : len (W.η.cut (i*T.id).ker) = 0 := by
    have x := rankSplit W (i*T.id)
    rw [(onR u T).src,torR h] at x
    have la := (W.η.cut (i*T.id).im).len_nonneg
    have lb := (W.η.cut (i*T.id).ker).len_nonneg
    linarith
  exact zeroCut (i*T.id).ker_le_full rr (by linarith)

theorem rTop (a : f.On A B) (b : g.On D E) (u : i.On A D) (v : j.On B E)
    (sq : j.comp f = g.comp i) (m : (i*T.id).Mono) (ig : (T.id*g).Iso) :
    (f*T.id).Mono := by
  have c := congrArg (· * T.id) sq
  change _ * T.id = _ * T.id at c
  rw [rcomp (a.tgt.trans v.src.symm),rcomp (u.tgt.trans b.src.symm)] at c
  have mm := (swapM ig.1).comp m ((onR u T).tgt.trans (onR b T).src.symm)
  rw [← c] at mm
  exact mm.of_comp

theorem rBot (a : f.On A B) (b : g.On D E) (u : i.On A D) (v : j.On B E)
    (sq : j.comp f = g.comp i) (ep : j.Epi) (ig : (T.id*f).Iso) :
    (g*T.id).Epi := by
  have c := congrArg (· * T.id) sq
  change _ * T.id = _ * T.id at c
  rw [rcomp (a.tgt.trans v.src.symm),rcomp (u.tgt.trans b.src.symm)] at c
  have mm := (RightExact.epi T ep).comp (swapE ig.2) ((onR a T).tgt.trans (onR v T).src.symm)
  rw [c] at mm
  exact mm.of_comp

theorem isoRed (h : W.Tor T) (a : f.On A B) (e : W.d (A*T) = W.d (B*T))
    (k : (f*T.id).Mono ∨ (f*T.id).Epi) : (T.id*f).Iso := by
  have r : W.r (f*T.id).src = W.r (f*T.id).tgt := by
    rw [(onR a T).src,(onR a T).tgt,torR h,torR h]
  have d : W.d (f*T.id).src = W.d (f*T.id).tgt := by rw [(onR a T).src,(onR a T).tgt,e]
  exact swapI (k.elim (fun m => isoM m r d) (fun p => isoE p r d))
end

section
open Conjectures.Bsd.C04RTheoryCompat
variable {W : Coh} [W.Here] {A B D E : W.C.Ob} {f g i j : W.C.Arr} {v : W.Place} {d l u : ℝ}

theorem pm (v : W.Place) (d : ℝ) (x : W.C.Arr) (hd : 0 ≤ d) :
    x.map (v.power d x.src) = (W.incl (v.line (-d)) 1).im * x.im := by
  let s := W.incl (v.line (-d)) 1
  have on := (incl_spec (below_tape v hd)).1
  have le : s.im ≤ (1 : W.C.Ob).full := s.im_le_full.trans (congrArg Ob.full on.tgt).le
  have e := Rectangle.map_mul (f := (1 : W.C.Ob).id) (g := x)
    (U := s.im) (V := x.src.full) (show s.im ≤ (1 : W.C.Ob).id.src.full from le) le_rfl
  rw [Ob.map_id,inf_eq_left.mpr le,Tensor.id_one,one_mul] at e
  unfold Coh.Place.power Coh.Place.incoming
  rw [im_right]
  exact e

theorem redKer (v : W.Place) (hd : 0 ≤ d) (a : W.Bundle A) :
    (v.tapeProj d * A.id).ker = v.power d A := by
  have on := (incl_spec (below_tape v hd)).1
  have le : (W.incl (v.line (-d)) 1).im ≤ (1 : W.C.Ob).full :=
    (W.incl (v.line (-d)) 1).im_le_full.trans (congrArg Ob.full on.tgt).le
  rw [ker_right _ a.flat, Coh.Place.power,Coh.Place.incoming,im_right]
  exact congrArg (· * A.full) (Ob.ker_proj le)

theorem redSq (v : W.Place) (d : ℝ) (x : W.C.Arr) :
    (v.tapeProj d * x.tgt.id).comp x =
    ((v.tape d).id * x).comp (v.tapeProj d * x.src.id) := by
  let z := v.tapeProj d
  have e : z*x = (z*x.tgt.id).comp (z.src.id*x) := by
    rw [← Tensor.comp_mul_comp (show z.src.id.tgt = z.src from rfl)
      (show x.tgt = x.tgt.id.src from rfl),Arr.comp_id rfl,Arr.id_comp rfl]
  have e' : z*x = (z.tgt.id*x).comp (z*x.src.id) := by
    rw [← Tensor.comp_mul_comp (show z.tgt = z.tgt.id.src from rfl)
      (show x.src.id.tgt = x.src from rfl),Arr.id_comp rfl,Arr.comp_id rfl]
  rw [show z.src = 1 from Ob.src_proj ..,Tensor.id_one,one_mul] at e
  exact e.symm.trans e'

theorem pullPower (v : W.Place) (hd : 0 ≤ d) (a : W.Bundle A) (b : W.Bundle D)
    (h : i.On A D) (m : i.Mono) (s : W.Saturated D i.im) :
    i.comap (v.power d D) = v.power d A := by
  have mon := swapM (monoR (T:=v.tape d) (tape_r v hd) a b h m s)
  have eq := redSq v d i
  rw [h.src,h.tgt] at eq
  have mid : i.tgt = (v.tapeProj d * D.id).src := by
    rw [h.tgt,Tensor.src_mul,show (v.tapeProj d).src = 1 from Ob.src_proj ..,one_mul,Ob.src_id]
  have mid' : (v.tapeProj d * A.id).tgt = ((v.tape d).id * i).src := by
    rw [Tensor.tgt_mul,Tensor.src_mul,Ob.tgt_id,Ob.src_id,h.src]; rfl
  rw [← redKer v hd b,← Arr.ker_comp mid,eq,mon.ker_comp mid',redKer v hd a]

theorem pullIm (a : f.On A B) (b : g.On D E) (u : i.On A D) (v : j.On B E)
    (sq : j.comp f = g.comp i) (s : W.Saturated D i.im)
    (tf : (W.η.arr f).Iso) (tg : (W.η.arr g).Iso) :
    g.comap j.im ≤ i.im := by
  have p : j.im ≤ g.tgt.full := by rw [b.tgt,← v.tgt]; exact j.im_le_full
  apply leOfSaturated W s (by rw [← b.src]; exact g.comap_le_full _)
  have c := congrArg W.η.arr sq
  rw [W.η.arr_comp' _ _ (a.tgt.trans v.src.symm) (all _) (all _) (all _),
      W.η.arr_comp' _ _ (u.tgt.trans b.src.symm) (all _) (all _) (all _)] at c
  have mid := (Conjectures.Bsd.C04RTheoryCompat.arr_on W.η f).tgt.trans ((congrArg W.η.ob (a.tgt.trans v.src.symm)).trans
    (Conjectures.Bsd.C04RTheoryCompat.arr_on W.η j).src.symm)
  rw [Conjectures.Bsd.C04RTheoryCompat.cut_comap W.η _ _ (all _) (all _) p,cutIm,cutIm,
    ← tf.2.im_comp mid,c,Arr.im_comp,tg.1.comap_map]
  · rw [(Conjectures.Bsd.C04RTheoryCompat.arr_on W.η g).src,b.src,← u.tgt,← (Conjectures.Bsd.C04RTheoryCompat.arr_on W.η i).tgt]
    exact Arr.im_le_full _

theorem sharpTop (a : f.On A B) (u1 : i.On A D) (v1 : j.On B E)
    (sq : j.comp f = g.comp i) (s : W.Saturated D i.im) (t : W.Saturated E j.im)
    (mj : j.Mono) (hf : W.Isogeny A B f) (hg : v.Sharp D E g l u) :
    v.Sharp A B f l u := by
  refine ⟨hf,hg.nonneg,hg.le,?_,?_⟩
  · rw [← pullPower v hg.nonneg hf.target hg.target v1 mj t]
    have aux : j.map f.im ≤ v.power l E := by
      rw [← Arr.im_comp,sq]
      exact (Arr.im_comp_le_im g i).trans hg.lower
    rw [← mj.comap_map (show f.im ≤ j.src.full by rw [v1.src,← a.tgt]; exact f.im_le_full)]
    exact comapMono j aux
  · have sub := pullIm a hg.on u1 v1 sq s hf.generic hg.generic
    have hh := hg.hi_nonneg
    have pe : j.map (v.power u B) ≤ v.power u E := by
      rw [← v1.src,pm _ _ _ hh,Coh.Place.power,Coh.Place.incoming,im_right]
      exact mul_le_mul_cut le_rfl (by rw [← v1.tgt];exact j.im_le_full)
    have le : v.power u B ≤ j.src.full := by
      have z := (incl_spec (below_tape v hh)).1
      rw [Coh.Place.power,Coh.Place.incoming,v1.src]
      exact (Arr.im_le_full _).trans (by rw [Tensor.tgt_mul,z.tgt,Ob.tgt_id,one_mul])
    apply (mj.map_le_map_iff le).mp
    rw [← Arr.im_comp,sq,Arr.im_comp]
    refine le_trans ?_ (g.map_mono sub)
    rw [Arr.map_comap]
    exact le_inf (pe.trans hg.upper) (j.map_le_im _)

theorem sharpBot (b : g.On D E) (u1 : i.On A D) (v1 : j.On B E)
    (sq : j.comp f = g.comp i) (ei : i.Epi) (ej : j.Epi)
    (hf : v.Sharp A B f l u) (hg : W.Isogeny D E g) :
    v.Sharp D E g l u := by
  have eq : g.im = j.map f.im := by
    rw [← Arr.im_comp,sq,ei.im_comp (u1.tgt.trans b.src.symm)]
  have power {d : ℝ} (hd : 0 ≤ d) : v.power d E = j.map (v.power d B) := by
    rw [← v1.src,pm _ _ _ hd,show j.im = j.tgt.full from ej,v1.tgt,
      Coh.Place.power,Coh.Place.incoming,im_right]
  refine ⟨hg,hf.nonneg,hf.le,?_,?_⟩
  · rw [eq,power hf.nonneg];exact j.map_mono hf.lower
  · rw [eq,power hf.hi_nonneg];exact j.map_mono hf.upper
end

section
variable {C : Sheet} {ι : Type} [Finite ι] (s t : C.Stack ι)

theorem incMono (i : ι) : (s.inc i).Mono :=
  Arr.mono_of_left_inv (g:=s.pr i) ((s.pr_inc i).trans (congrArg Ob.id (s.inc_on i).src.symm))

theorem spanInc {U : C.Cut} (h : ∀ i, (s.inc i).im ≤ U) : s.total.full ≤ U := by
  let _ := Fintype.ofFinite ι
  intro x hx
  have e := congrArg (fun a : C.Arr => a.run x) s.sum_inc_pr
  change (s.total.sumAll s.total _).run x = C.pr s.total x at e
  rw [Ob.sumAll_apply (fun i => (s.inc_on i).comp (s.pr_on i)),C.pr_self s.total hx] at e
  rw [← e]
  apply U.sg.sum_mem
  intro i _
  exact h i ((Arr.im_comp_le_im (s.inc i) (s.pr i))
    ((memMap _ _ _).mpr ⟨x,by rw [Arr.src_comp,(s.pr_on i).src];exact hx,rfl⟩))

theorem stackDegree [Fintype ι] (q : C.Charge) : q.obj s.total = ∑ i, q.obj (s.part i) := by
  classical
  let V := fun i => (s.inc i).im
  have allV : s.total.full = Finset.univ.sup V := by
    refine le_antisymm (spanInc s (fun i => Finset.le_sup (f:=V) (Finset.mem_univ i))) ?_
    exact Finset.sup_le fun i _ => (s.inc i).im_le_full.trans (congrArg Ob.full (s.inc_on i).tgt).le
  have val (I : Finset ι) : q (I.sup V) = ∑ i ∈ I, q.obj (s.part i) := by
    induction I using Finset.induction_on with
    | empty => simp [q.zero]
    | @insert i I hi ih =>
      have hker : I.sup V ≤ (s.pr i).ker := by
        apply Finset.sup_le
        intro j hj
        have ne : i ≠ j := fun e => hi (e ▸ hj)
        have le : V j ≤ (s.pr i).src.full := by
          rw [(s.pr_on i).src,← (s.inc_on j).tgt];exact Arr.im_le_full _
        apply (Arr.map_eq_bot_iff le).mp
        unfold V
        rw [← Arr.im_comp,s.pr_inc_ne ne]
        exact bot_unique (fun x hx => by
          obtain ⟨_,_,rfl⟩ := (memMap _ _ _).mp hx
          exact (memBot _).mpr rfl)
      have dis : V i ⊓ I.sup V = ⊥ := by
        apply bot_unique
        intro x hx
        obtain ⟨y,hy,hyx⟩ := (memMap _ _ _).mp ((memInf _ _ _).mp hx).1
        have hz := ((memKer _ _).mp (hker ((memInf _ _ _).mp hx).2)).2
        rw [← hyx,← Arr.comp_apply,s.pr_inc] at hz
        rw [(s.inc_on i).src] at hy
        have zy := (C.pr_self (s.part i) hy).symm.trans hz
        rw [← hyx,zy,map_zero]
        exact (memBot _).mpr rfl
      have e := q.val (V i) (I.sup V)
      have qv : q (V i) = q.obj (s.part i) :=
        (chargeMapMono q (incMono s i) le_rfl).trans (congrArg q.obj (s.inc_on i).src)
      rw [dis,q.zero,zero_add,qv,ih] at e
      rw [Finset.sup_insert,Finset.sum_insert hi,e]
  exact (congrArg q.eval allV).trans (val _)

def along (m : ι → C.Arr) := s.desc t.total fun i => (t.inc i).comp (m i)

theorem alongInc {m : ι → C.Arr} (hm : ∀ i, (m i).On (s.part i) (t.part i)) (i : ι) :
    (along s t m).comp (s.inc i) = (t.inc i).comp (m i) := by
  classical
  let _ := Fintype.ofFinite ι
  have ht (j : ι) := (t.inc_on j).comp (hm j)
  refine Arr.ext ((s.inc_on i).src.trans (ht i).src.symm) (ht i).tgt.symm fun x => ?_
  unfold along Stack.desc
  rw [Arr.comp_apply,Ob.sumAll_apply (fun j => (ht j).comp (s.pr_on j)),Finset.sum_eq_single i]
  · rw [Arr.comp_apply,← Arr.comp_apply (s.pr i),s.pr_inc,← Arr.comp_apply,Arr.comp_id (ht i).src]
  · intro j _ hji
    rw [Arr.comp_apply,← Arr.comp_apply (s.pr j),s.pr_inc_ne hji]
    exact map_zero _
  · simp

theorem alongEpi {m : ι → C.Arr} (hm : ∀ i, (m i).On (s.part i) (t.part i))
    (e : ∀ i, (m i).Epi) : (along s t m).Epi := by
  refine le_antisymm (Arr.im_le_full _) (spanInc t ?_)
  intro i
  have le := Arr.im_comp_le_im (along s t m) (s.inc i)
  rw [alongInc s t hm,(e i).im_comp ((hm i).tgt.trans (t.inc_on i).src.symm)] at le
  exact le

theorem liftSq {m : ι → C.Arr} (hm : ∀ i, (m i).On (s.part i) (t.part i))
    {X Y : C.Ob} {a b : ι → C.Arr} {f : C.Arr}
    (ha : ∀ i, (a i).On X (s.part i)) (hb : ∀ i, (b i).On Y (t.part i))
    (hf : f.On X Y) (sq : ∀ i, (m i).comp (a i) = (b i).comp f) :
    (along s t m).comp (s.lift X a) = (t.lift Y b).comp f := by
  let _ := Fintype.ofFinite ι
  refine Arr.ext hf.src.symm rfl fun x => ?_
  unfold Stack.lift
  rw [Arr.comp_apply,Arr.comp_apply,Ob.sumAll_apply (fun i => (s.inc_on i).comp (ha i)),
    Ob.sumAll_apply (fun i => (t.inc_on i).comp (hb i)),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Arr.comp_apply,← Arr.comp_apply (along _ _ _),alongInc s t hm,Arr.comp_apply,
    ← Arr.comp_apply (m i),sq,Arr.comp_apply,Arr.comp_apply]
end

theorem periodMass {p : Nat.Primes} {h : ℝ} {ι : Type} [Fintype ι] {A : ι → Box}
    (part : Box.Period p h A) : ∑ i, (A i).mass = h * logPrime p := by
  obtain ⟨x,hx⟩ := part.exists_part
  have d : Pairwise (Function.onFun Disjoint (fun i => (A i).band.oc)) := by
    intro i j ne
    rw [Function.onFun,Set.disjoint_left]
    intro y h1 h2
    rcases hx.disj ne with k | k
    · exact (not_lt_of_ge (h1.2.trans k)) h2.1
    · exact (not_lt_of_ge (h2.2.trans k)) h1.1
  have e := measureReal_iUnion_fintype (μ:=volume) d (fun i => measurableSet_Ioc)
    (fun i => measure_Ioc_lt_top.ne)
  rw [hx.union_oc,Real.volume_real_Ioc,add_sub_cancel_left,
    max_eq_left (show 0 ≤ logPrime p from Real.log_nonneg (by exact_mod_cast p.property.one_le))] at e
  calc
    _ = ∑ i, h * volume.real (A i).band.oc := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Box.mass,part.thick,Band.oc,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr (A i).band.lo_lt_hi.le)]; rfl
    _ = _ := by rw [← Finset.mul_sum,← e]

section
variable {C : Sheet} {X Y Z D E H : C.Ob} {a b c d i j k : C.Arr}

theorem coM (ha : a.On X Z) (hb : b.On Y Z) (hc : c.On D H) (hd : d.On E H)
    (hi : i.On X D) (hj : j.On Y E)
    (sa : k.comp a = c.comp i) (sb : k.comp b = d.comp j)
    (mi : i.Mono) (mj : j.Mono) (m : (c.copair d).Mono) : (a.copair b).Mono := by
  refine bot_unique ?_
  intro z hz
  obtain ⟨hz,h0⟩ := (memKer _ _).mp hz
  let x := C.fst a.src b.src z
  let y := C.snd a.src b.src z
  have hx : x ∈ C.fiber i.src := by rw [hi.src,← ha.src]; exact C.tgt_rule (C.fst_rule _ _) z
  have hy : y ∈ C.fiber j.src := by rw [hj.src,← hb.src]; exact C.tgt_rule (C.snd_rule _ _) z
  have ux : i.run x ∈ C.fiber c.src := by rw [hc.src,← hi.tgt];exact C.tgt_rule i.good _
  have uy : j.run y ∈ C.fiber d.src := by rw [hd.src,← hj.tgt];exact C.tgt_rule j.good _
  rw [copairRun _ _ (ha.tgt.trans hb.tgt.symm)] at h0
  have eq : c.run (i.run x) + d.run (j.run y) = 0 := by
    rw [← Arr.comp_apply,← Arr.comp_apply d,← sa,← sb,Arr.comp_apply,Arr.comp_apply,← map_add]
    exact (congrArg k.run h0).trans (map_zero _)
  obtain ⟨ex,ey⟩ := copairInj (hc.tgt.trans hd.tgt.symm) m ux uy eq
  have ez : C.inl a.src b.src x + C.inr a.src b.src y = z :=
    (C.pair_fst_snd _ _ z).trans (C.pr_self _ hz)
  rw [monoInj mi hx ex,monoInj mj hy ey,map_zero,map_zero,add_zero] at ez
  exact (memBot z).mpr ez.symm

theorem coE (ha : a.On X Z) (hb : b.On Y Z) (hc : c.On D H) (hd : d.On E H)
    (hi : i.On X D) (hj : j.On Y E) (hk : k.On Z H)
    (sa : k.comp a = c.comp i) (sb : k.comp b = d.comp j)
    (ek : k.Epi) (e : (a.copair b).Epi) : (c.copair d).Epi := by
  refine le_antisymm (Arr.im_le_full _) ?_
  intro z hz
  change z ∈ C.fiber c.tgt at hz
  rw [hc.tgt,← hk.tgt] at hz
  obtain ⟨w,hw,rfl⟩ := epiSurj ek hz
  rw [hk.src,← ha.tgt] at hw
  obtain ⟨x,hx,y,hy,hxy⟩ := copairSurj (ha.tgt.trans hb.tgt.symm) e hw
  let u := C.inl c.src d.src (i.run x) + C.inr c.src d.src (j.run y)
  have ux : i.run x ∈ C.fiber c.src := by rw [hc.src,← hi.tgt];exact C.tgt_rule i.good _
  have uy : j.run y ∈ C.fiber d.src := by rw [hd.src,← hj.tgt];exact C.tgt_rule j.good _
  apply (memMap _ _ _).mpr
  refine ⟨u,(C.fiber _).add_mem (C.tgt_rule (C.inl_rule _ _) _) (C.tgt_rule (C.inr_rule _ _) _),?_⟩
  unfold u
  rw [copairRun _ _ (hc.tgt.trans hd.tgt.symm),C.fst_pair,C.snd_pair,C.pr_self _ ux,C.pr_self _ uy,
    ← Arr.comp_apply,← Arr.comp_apply d,← sa,← sb,Arr.comp_apply,Arr.comp_apply,← map_add,hxy]
end

structure Data {W : Coh} (F : W.C.RF) (P : GoodSet) : Prop where
  law : F.RFLaws P
  bun : ∀ i, W.Bundle (F.obj i)
  neu : ∀ w, W.Neutral (F.T w)
  rank : ∀ i, W.r (F.obj i) = F.ρ * i.scale

section
variable {W : Coh} [W.Here] {P : GoodSet} {F G : W.C.RF} {m : SlotV → W.C.Arr}

theorem rt (x : Data F P) (w : ℝ) : W.r (F.T w) = F.ρ * max w 0 := x.rank (.tape w)
theorem rs (x : Data F P) (B : Box) (w : ℝ) : W.r (F.S B w) = F.ρ * B.mass := x.rank (.slot B w)

theorem mkTape (x : Data F P)
    (two : ∀ {p q : Nat.Primes}, p ∈ P → q ∈ P → p ≠ q → ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v →
      let a := F.tape.rad p u (u+v)
      let b := F.tape.rad q v (u+v)
      (a.copair b).Mono ∨ (a.copair b).Epi) : F.tape.IsTape P := by
  refine ⟨x.law.tape_laws,x.neu,rt x,?_⟩
  intro p q hp hq hn u v hu hv
  let a := F.tape.rad p u (u+v)
  let b := F.tape.rad q v (u+v)
  have aa : a.On (F.T u) (F.T (u+v)) := x.law.valid.tape.rad ..
  have bb : b.On (F.T v) (F.T (u+v)) := x.law.valid.tape.rad ..
  have r : W.r (a.copair b).src = W.r (a.copair b).tgt := by
    change W.r (a.src.plus b.src) = W.r a.tgt
    rw [rankPlus,aa.src,bb.src,aa.tgt,rt x,rt x,rt x,max_eq_left hu,max_eq_left hv,
      max_eq_left (add_nonneg hu hv),mul_add]
  have d : W.d (a.copair b).src = W.d (a.copair b).tgt := by
    change W.d (a.src.plus b.src) = W.d a.tgt
    rw [aa.src,bb.src,aa.tgt, show W.d ((F.T u).plus (F.T v)) = W.d (F.T u) + W.d (F.T v) from
      W.charge.obj_plus ..,(x.neu _).eq,(x.neu _).eq,(x.neu _).eq,add_zero]
  exact (two hp hq hn hu hv).elim (fun k => isoM k r d) (fun k => isoE k r d)

theorem tapeTop (x : Data F P) (y : G.WeakRF P) (h : F.IsHom G m)
    (mo : ∀ i, (m i).Mono) : F.tape.IsTape P := by
  apply mkTape x
  intro p q hp hq hn u v hu hv
  left
  exact coM (x.law.valid.tape.rad p u (u+v)) (x.law.valid.tape.rad q v (u+v))
    (y.tape.valid.rad p u (u+v)) (y.tape.valid.rad q v (u+v))
    (h.tape.on u) (h.tape.on v) (h.tape.rad ..) (h.tape.rad ..) (mo _) (mo _)
    (y.tape.two hp hq hn hu hv).1

theorem tapeBot (x : Data F P) (y : G.WeakRF P) (h : G.IsHom F m)
    (ep : ∀ i, (m i).Epi) : F.tape.IsTape P := by
  apply mkTape x
  intro p q hp hq hn u v hu hv
  right
  exact coE (y.tape.valid.rad p u (u+v)) (y.tape.valid.rad q v (u+v))
    (x.law.valid.tape.rad p u (u+v)) (x.law.valid.tape.rad q v (u+v))
    (h.tape.on u) (h.tape.on v) (h.tape.on (u+v)) (h.tape.rad ..) (h.tape.rad ..) (ep _)
    (y.tape.two hp hq hn hu hv).2
end

section
variable {W : Coh} [W.Here] {P : GoodSet} {F G : W.C.RF} {m : SlotV → W.C.Arr}

theorem jointDeg (x : Data F P) {T : W.C.Ob} (t : W.Tor T)
    {p : Nat.Primes} {h : ℝ} {ι : Type} [Finite ι] {A : ι → Box} (part : Box.Period p h A) :
    W.d (F.T (h * logPrime p) * T) =
      W.d ((F.slots A (h * logPrime p)).total * T) := by
  let _ := Fintype.ofFinite ι
  let w := h * logPrime p
  have nn : 0 ≤ h * logPrime p := (periodMass part).symm ▸ Finset.sum_nonneg (fun i _ => (A i).mass_nonneg)
  rw [degR t (x.neu _).bundle,rt x,max_eq_left nn]
  have e : W.d ((F.slots A w).total * T) = ∑ i, W.d (F.S (A i) w * T) :=
    stackDegree (tens (F.slots A w) T) W.charge
  rw [e]
  calc
    _ = F.ρ * (∑ i, (A i).mass) * W.d T := by rw [periodMass part]
    _ = _ := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [degR t (show W.Bundle (F.S (A i) w) from x.bun (.slot (A i) w)),rs x]

theorem alongSq (x : F.Valid) (y : G.Valid) (h : F.IsHom G m) {ι : Type} [Finite ι]
    (A : ι → Box) (w : ℝ) :
    (along (F.slots A w) (G.slots A w) (fun i => m (.slot (A i) w))).comp (F.joint A w) =
      (G.joint A w).comp (m (.tape w)) :=
  liftSq (F.slots A w) (G.slots A w) (fun i => h.on (.slot (A i) w))
    (fun i => x.eval (A i) w) (fun i => y.eval (A i) w) (h.on (.tape w)) (fun i => h.eval (A i) w)

theorem perTop (x : Data F P) (y : G.WeakRF P) (h : F.IsHom G m)
    (mo : ∀ i, (m i).Mono) (sa : ∀ i, W.Saturated (G.obj i) (m i).im) : F.PeriodRF P where
  toRFLaws := x.law
  tape := tapeTop x y h mo
  bundle_S B w := x.bun (.slot B w)
  rank_S := rs x
  period := by
    intro p hp r ι inst A part d hd
    let w := r * logPrime p
    let T := (W.place p).tape d
    have t : W.Tor T := Conjectures.Bsd.C04RTheoryCompat.tape_r (W.place p) hd
    have mo' := monoR t (x.neu w).bundle (y.tape.bundle w) (h.on (.tape w)) (mo _) (sa _)
    exact isoRed t (F.joint_on A w) (jointDeg x t part) (Or.inl
      (rTop (F.joint_on A w) (G.joint_on A w) (h.on (.tape w)) ⟨rfl,rfl⟩
        (alongSq x.law.valid y.toRFLaws.valid h A w) mo' (y.period hp part d hd)))
  other := by
    intro B p q hp hq hn u v hu d hd
    let T := (W.place p).tape d
    have t : W.Tor T := Conjectures.Bsd.C04RTheoryCompat.tape_r (W.place p) hd
    have a : W.Bundle (F.S B u) := x.bun (.slot B u)
    have b : W.Bundle (F.S B v) := x.bun (.slot B v)
    have mo' := monoR t a (y.bundle_S B u) (h.on (.slot B u)) (mo _) (sa _)
    have e : W.d (F.S B u * T) = W.d (F.S B v * T) := by rw [degR t a,degR t b,rs x,rs x]
    exact isoRed t ((x.law.valid.slot B).rad q u v) e (Or.inl
      (rTop ((x.law.valid.slot B).rad q u v) ((y.toRFLaws.valid.slot B).rad q u v)
        ((h.slot B).on u) ((h.slot B).on v) ((h.slot B).rad ..) mo' (y.other B hp hq hn hu d hd)))

theorem perBot (x : Data F P) (y : G.WeakRF P) (h : G.IsHom F m)
    (ep : ∀ i, (m i).Epi) : F.PeriodRF P where
  toRFLaws := x.law
  tape := tapeBot x y h ep
  bundle_S B w := x.bun (.slot B w)
  rank_S := rs x
  period := by
    intro p hp r ι inst A part d hd
    let w := r * logPrime p
    let T := (W.place p).tape d
    have t : W.Tor T := Conjectures.Bsd.C04RTheoryCompat.tape_r (W.place p) hd
    have ee := alongEpi (G.slots A w) (F.slots A w) (fun i => h.on (.slot (A i) w))
      (fun i => ep (.slot (A i) w))
    exact isoRed t (F.joint_on A w) (jointDeg x t part) (Or.inr
      (rBot (G.joint_on A w) (F.joint_on A w) (h.on (.tape w)) ⟨rfl,rfl⟩
        (alongSq y.toRFLaws.valid x.law.valid h A w) ee (y.period hp part d hd)))
  other := by
    intro B p q hp hq hn u v hu d hd
    let T := (W.place p).tape d
    have t : W.Tor T := Conjectures.Bsd.C04RTheoryCompat.tape_r (W.place p) hd
    have a : W.Bundle (F.S B u) := x.bun (.slot B u)
    have b : W.Bundle (F.S B v) := x.bun (.slot B v)
    have e : W.d (F.S B u * T) = W.d (F.S B v * T) := by rw [degR t a,degR t b,rs x,rs x]
    exact isoRed t ((x.law.valid.slot B).rad q u v) e (Or.inr
      (rBot ((y.toRFLaws.valid.slot B).rad q u v) ((x.law.valid.slot B).rad q u v)
        ((h.slot B).on u) ((h.slot B).on v) ((h.slot B).rad ..) (ep _) (y.other B hp hq hn hu d hd)))

theorem massRank (x : Data F P) (B : Box) : W.r (F.T B.mass) = W.r (F.S B B.mass) := by
  rw [rt x,rs x,max_eq_left B.mass_nonneg]

theorem radRank (x : Data F P) (B : Box) (u v : ℝ) : W.r (F.S B u) = W.r (F.S B v) := by
  rw [rs x,rs x]

theorem massIso [Conjectures.Bsd.C04RTheoryCompat.SlotTheory] (y : G.WeakRF P) (B : Box) : (W.η.arr (G.eval B B.mass)).Iso :=
  ⟨(Conjectures.Bsd.C04RTheoryCompat.maxEval_of y).eval_mono le_rfl,(Conjectures.Bsd.C04RTheoryCompat.maxEval_of y).eval_epi le_rfl⟩

theorem radTop (x : Data F P) (y : G.WeakRF P) (h : F.IsHom G m)
    (mo : ∀ i, (m i).Mono) (sa : ∀ i, W.Saturated (G.obj i) (m i).im)
    (B : Box) (p : Nat.Primes) (u v : ℝ) (hp : p ∈ P) (hu : u ≤ v) :
    (W.place p).Sharp (F.S B u) (F.S B v) ((F.slot B).rad p u v)
      (B.lowDepth p (v-u)) (B.highDepth p (v-u)) := by
  have a := (x.law.valid.slot B).rad p u v
  have g := y.sharp B hp hu
  have e := genericTop a g.on ((h.slot B).on u) ((h.slot B).on v) ((h.slot B).rad ..)
    (mo _) g.generic (radRank x B u v)
  exact sharpTop a ((h.slot B).on u) ((h.slot B).on v) ((h.slot B).rad ..)
    (sa _) (sa _) (mo _) ⟨x.bun (.slot B u),x.bun (.slot B v),a,e⟩ g

theorem radBot (x : Data F P) (y : G.WeakRF P) (h : G.IsHom F m)
    (ep : ∀ i, (m i).Epi) (B : Box) (p : Nat.Primes) (u v : ℝ) (hp : p ∈ P) (hu : u ≤ v) :
    (W.place p).Sharp (F.S B u) (F.S B v) ((F.slot B).rad p u v)
      (B.lowDepth p (v-u)) (B.highDepth p (v-u)) := by
  have b := (x.law.valid.slot B).rad p u v
  have f := y.sharp B hp hu
  have e := genericBot f.on b ((h.slot B).on u) ((h.slot B).on v) ((h.slot B).rad ..)
    (ep _) f.generic (radRank x B u v)
  exact sharpBot b ((h.slot B).on u) ((h.slot B).on v) ((h.slot B).rad ..)
    (ep _) (ep _) f ⟨x.bun (.slot B u),x.bun (.slot B v),b,e⟩
end

end BStage
end
open BStage

theorem Conjectures.Bsd.C04RTheoryImpl_TestTransport : (∀ (W : Conjectures.Bsd.SeedC03.Coh) [W.Here] [Conjectures.Bsd.C04RTheoryCompat.SlotTheory] (P : Conjectures.Bsd.SeedC04.GoodSet) (F G : W.C.RF), G.WeakRF P → F.RFLaws P → (∀ (i : Conjectures.Bsd.SeedC04.SlotV), W.Bundle (F.obj i)) → (∀ (w : ℝ), W.Neutral (F.T w)) → (∀ (i : Conjectures.Bsd.SeedC04.SlotV), W.r (F.obj i) = F.ρ * i.scale) → ((∀ (m : Conjectures.Bsd.SeedC04.SlotV → W.C.Arr), F.IsHom G m → (∀ (i : Conjectures.Bsd.SeedC04.SlotV), (m i).Mono) → (∀ (i : Conjectures.Bsd.SeedC04.SlotV), W.Saturated (G.obj i) (m i).im) → F.PeriodRF P ∧ (∀ (B : Conjectures.Bsd.SeedC04.Box) (p : Nat.Primes) (u v : ℝ), p ∈ P → u ≤ v → (W.place p).Sharp (F.S B u) (F.S B v) ((F.slot B).rad p u v) (B.lowDepth p (v - u)) (B.highDepth p (v - u))) ∧ (∀ (B : Conjectures.Bsd.SeedC04.Box), (W.η.arr (F.eval B B.mass)).Iso)) ∧ (∀ (m : Conjectures.Bsd.SeedC04.SlotV → W.C.Arr), G.IsHom F m → (∀ (i : Conjectures.Bsd.SeedC04.SlotV), (m i).Epi) → F.PeriodRF P ∧ (∀ (B : Conjectures.Bsd.SeedC04.Box) (p : Nat.Primes) (u v : ℝ), p ∈ P → u ≤ v → (W.place p).Sharp (F.S B u) (F.S B v) ((F.slot B).rad p u v) (B.lowDepth p (v - u)) (B.highDepth p (v - u))) ∧ (∀ (B : Conjectures.Bsd.SeedC04.Box), (W.η.arr (F.eval B B.mass)).Iso)))) := by
  intro W inst slot P F G y law bun neu rank
  have x : BStage.Data F P := ⟨law,bun,neu,rank⟩
  constructor
  · intro m h mo sa
    refine ⟨perTop x y h mo sa,radTop x y h mo sa,?_⟩
    intro B
    exact genericTop (law.valid.eval B B.mass) (y.toRFLaws.valid.eval B B.mass)
      (h.on (.tape B.mass)) (h.on (.slot B B.mass)) (h.eval B B.mass) (mo _)
      (massIso y B) (massRank x B)
  · intro m h ep
    refine ⟨perBot x y h ep,radBot x y h ep,?_⟩
    intro B
    exact genericBot (y.toRFLaws.valid.eval B B.mass) (law.valid.eval B B.mass)
      (h.on (.tape B.mass)) (h.on (.slot B B.mass)) (h.eval B B.mass) (ep _)
      (massIso y B) (massRank x B)
