import Conjectures.Bsd.ClosureRadcomStrongBuildTheory.Step10

-- Adapted from OpenAI math RADCOM under Apache 2.0, revised for SeedC03 and version 4.36.
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
-- Cat.Tensor.Cross
section
namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr Cut

variable {C : Sheet} [C.Tensor] [C.Rectangle]
  {X Y : C.Ob} {U V U' V' : C.Cut} {f g : C.Arr}

namespace Ob

theorem cross_le_full (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y U V ≤ (X*Y).full :=
  sup_le (mul_le_full hu le_rfl) (mul_le_full le_rfl hv)

theorem cross_mono (X Y : C.Ob) (hu : U ≤ U') (hv : V ≤ V') :
    X.cross Y U V ≤ X.cross Y U' V' :=
  sup_le_sup (mul_le_mul_left hu _) (mul_le_mul_right hv _)

@[simp] theorem cross_bot_left (X Y : C.Ob) (V : C.Cut) :
    X.cross Y ⊥ V = X.full * V := by simp [cross]

@[simp] theorem cross_bot_right (X Y : C.Ob) (U : C.Cut) :
    X.cross Y U ⊥ = U * Y.full := by simp [cross]

theorem cross_full_left (X : C.Ob) (hv : V ≤ Y.full) :
    X.cross Y X.full V = (X*Y).full := by
  rw [cross, full_mul, sup_of_le_left (mul_le_mul_right hv _)]

theorem cross_full_right (hu : U ≤ X.full) (Y : C.Ob) :
    X.cross Y U Y.full = (X*Y).full := by
  rw [cross, full_mul, sup_of_le_right (mul_le_mul_left hu _)]

theorem cross_unit_left (Y : C.Ob) (V : C.Cut) :
    (1 : C.Ob).cross Y ⊥ V = V := by rw [cross_bot_left, full_one, one_mul]

theorem cross_unit_right (X : C.Ob) (U : C.Cut) :
    X.cross 1 U ⊥ = U := by rw [cross_bot_right, full_one, mul_one]

theorem cross_assoc (X Y Z : C.Ob) (U V W : C.Cut) :
    (X*Y).cross Z (X.cross Y U V) W =
      X.cross (Y*Z) U (Y.cross Z V W) := by
  simp only [cross,full_mul,sup_mul_cut,mul_sup_cut,sup_assoc,mul_assoc]

theorem cross_sup_sup (X Y : C.Ob) (U U' V V' : C.Cut) :
    X.cross Y (U ⊔ U') (V ⊔ V') =
      X.cross Y U V ⊔ X.cross Y U' V' := by
  simp only [cross,sup_mul_cut,mul_sup_cut]
  exact sup_sup_sup_comm ..

theorem cross_sup_left (X Y : C.Ob) (U U' V : C.Cut) :
    X.cross Y (U ⊔ U') V = X.cross Y U V ⊔ X.cross Y U' V := by
  rw [← cross_sup_sup, sup_idem]

theorem cross_sup_right (X Y : C.Ob) (U V V' : C.Cut) :
    X.cross Y U (V ⊔ V') = X.cross Y U V ⊔ X.cross Y U V' := by
  rw [← cross_sup_sup, sup_idem]

theorem cross_finset_sup_sup {ι : Type*}
    (X Y : C.Ob) (s : Finset ι) (U V : ι → C.Cut) :
    X.cross Y (s.sup U) (s.sup V) =
      s.sup (fun i => X.cross Y (U i) (V i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp only [Finset.sup_insert, cross_sup_sup, ih]

theorem mul_le_cross (X : C.Ob) (U : C.Cut) (hv : V ≤ Y.full) :
    U*V ≤ X.cross Y U V :=
  (mul_le_mul_right hv _).trans le_sup_left

theorem map_swap_cross (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).map (X.cross Y U V) = Y.cross X V U := by
  rw [cross, map_sup, map_swap_mul hu le_rfl, map_swap_mul le_rfl hv, sup_comm, cross]

theorem comap_swap_cross (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).comap (Y.cross X V U) = X.cross Y U V := by
  rw [comap_swap, map_swap_cross hv hu]

theorem Apart.cross_comm (p : X.Apart Y) (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y U V = Y.cross X V U := by
  rw [← map_swap_cross hu hv, p.swap, map_id, inf_of_le_left (cross_le_full hu hv)]

end Ob

namespace Arr

theorem map_mul_cross (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) =
      f.map U * g.im ⊔ f.im * g.map V := by
  rw [cross, map_sup, map_mul_cut hu le_rfl, map_mul_cut le_rfl hv,
      map_full rfl, map_full rfl]

theorem map_mul_cross_le (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) ≤
      f.tgt.cross g.tgt (f.map U) (g.map V) := by
  rw [map_mul_cross hu hv]
  exact sup_le_sup (mul_le_mul_right (by exact im_le_full g) _) (mul_le_mul_left (by exact im_le_full f) _)

theorem Epi.map_mul_cross (ef : f.Epi) (eg : g.Epi)
    (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) =
      f.tgt.cross g.tgt (f.map U) (g.map V) := by
  rw [Arr.map_mul_cross hu hv, ef.im, eg.im]
  rfl

theorem cross_le_comap_mul (f g : C.Arr) (U V : C.Cut) :
    f.src.cross g.src (f.comap U) (g.comap V) ≤
      (f*g).comap (f.tgt.cross g.tgt U V) := by
  (focus (rewrite [← map_le_iff_le_comap]; rotate_left; (focus (rename_i auxH1 auxH0; exact le_trans (cross_le_full (comap_le_full f U) (comap_le_full g V)) (Eq.mpr (congrArg (fun x => full (src f * src g) ≤ full x) (src_mul f g)) (le_refl (full (src f * src g))))))))
  refine (map_mul_cross_le (by exact comap_le_full f U) (by exact comap_le_full g V)).trans ?_
  rw [map_comap,map_comap]
  exact cross_mono _ _ inf_le_right inf_le_right

theorem cross_le_ker_mul (f g : C.Arr) :
    f.src.cross g.src f.ker g.ker ≤ (f*g).ker :=
  sup_le (ker_mul_le ..) (mul_ker_le ..)

namespace Epi

variable [C.Reg] [C.RightExact]

theorem ker_mul (ef : f.Epi) (eg : g.Epi) :
    (f*g).ker = f.src.cross g.src f.ker g.ker := by
  (focus (rewrite [mul_eq_comp', ker_comp, eg.ker_id_mul,
       ef.comap_mul_id_mul, comap_full rfl]; rotate_left; exact le_refl (full (tgt f)); exact ker_le_full g; (focus (rename_i auxH3 _ _ _; exact Eq.trans (Eq.trans (tgt_mul f (Ob.id (src g))) (congrArg (fun x => tgt f * x) (tgt_id (src g)))) (Eq.symm (Eq.trans (src_mul (Ob.id (tgt f)) g) (congrArg (fun x => x * src g) (src_id (tgt f)))))))))
  rfl

theorem comap_mul_cross (ef : f.Epi) (eg : g.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (f.tgt.cross g.tgt U V) =
      f.src.cross g.src (f.comap U) (g.comap V) := by
  have h := ef.map_mul_cross eg (f.comap_le_full U) (g.comap_le_full V)
  rw [ef.map_comap hu, eg.map_comap hv] at h
  rw [← h, comap_map_of_le _ (by (focus (rename_i auxH3 auxH2 _ _; exact le_trans (cross_le_full (comap_le_full f U) (comap_le_full g V)) (Eq.mpr (congrArg (fun x => full (src f * src g) ≤ full x) (src_mul f g)) (le_refl (full (src f * src g)))))))]
  rw [ef.ker_mul eg]
  exact cross_mono _ _ (ker_le_comap ..) (ker_le_comap ..)

theorem comap_mul_id_cross (ef : f.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.cross Y U V) =
      f.src.cross Y (f.comap U) V := by
  have h := ef.comap_mul_cross Y.epi_id hu hv
  rwa [src_id,tgt_id,comap_id,inf_of_le_left hv] at h

theorem comap_id_mul_cross (eg : g.Epi)
    (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.cross g.tgt U V) =
      X.cross g.src U (g.comap V) := by
  have h := X.epi_id.comap_mul_cross eg hu hv
  rwa [src_id,tgt_id,comap_id,inf_of_le_left hu] at h

end Epi

theorem Epi.comap_mul_mul (ef : f.Epi) (eg : g.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (U*V) =
      (f*g).ker ⊔ f.comap U * g.comap V := by
  have h := map_mul_cut (f.comap_le_full U) (g.comap_le_full V)
  rw [ef.map_comap hu, eg.map_comap hv] at h
  (focus (rewrite [← h, comap_map, inf_of_le_left]; rotate_left; (focus (rename_i auxH1 auxH0; exact Eq.mpr (congrArg (fun x => comap f U * comap g V ≤ full x) (src_mul f g)) (mul_le_full (comap_le_full f U) (comap_le_full g V)))); with_reducible rfl))

theorem ker_mul [C.Reg] [C.Biexact] (f g : C.Arr) :
    (f*g).ker = f.src.cross g.src f.ker g.ker := by
  obtain ⟨p,i,m,e,h,rfl⟩ := f.exists_epi_mono_fact
  obtain ⟨q,j,n,d,k,rfl⟩ := g.exists_epi_mono_fact
  (focus (rewrite [comp_mul_comp, (h.mul k).ker_comp, h.ker_comp, k.ker_comp,
       src_comp, src_comp, e.ker_mul d]; rotate_left; exact n; exact m; (focus (rename_i auxH3 _ _ _; exact Eq.trans (Eq.trans (tgt_mul p q) (Eq.trans (congrArg (fun x => x * tgt q) m) (congrArg (fun x => src i * x) n))) (Eq.symm (src_mul i j)))); exact m; exact n; with_reducible rfl))

section
variable [C.Reg] [C.RightExact]

theorem Epi.comap_id_mul_cyl (e : g.Epi) (hu : U ≤ X.full) :
    (X.id * g).comap (U * g.tgt.full) =
      X.cross g.src U g.ker := by
  rw [← cross_bot_right, e.comap_id_mul_cross hu bot_le, comap_bot]

theorem Epi.comap_mul_id_cyl (e : f.Epi) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.full * V) =
      f.src.cross Y f.ker V := by
  rw [← cross_bot_left, e.comap_mul_id_cross bot_le hv, comap_bot]

theorem comap_mul_id_cross_ker (eg : g.Epi) (h : g.tgt.Flat)
    (hu : U ≤ f.tgt.full) :
    (f * g.src.id).comap (f.tgt.cross g.src U g.ker) =
      f.src.cross g.src (f.comap U) g.ker := by
  (focus (rewrite [← eg.comap_id_mul_cyl, ← comap_comp, ← cylinder_comm,
       comap_comp, h.comap_mul_id, eg.comap_id_mul_cyl]; rotate_left; exact comap_le_full f U; exact hu; (focus (rename_i auxH3 _ _ _; exact Eq.trans (Eq.trans (tgt_mul (Ob.id (src f)) g) (congrArg (fun x => x * tgt g) (tgt_id (src f)))) (Eq.symm (Eq.trans (src_mul f (Ob.id (tgt g))) (congrArg (fun x => src f * x) (src_id (tgt g))))))); (focus (rename_i auxH3 _ _ _; exact Eq.trans (Eq.trans (tgt_mul f (Ob.id (src g))) (congrArg (fun x => tgt f * x) (tgt_id (src g)))) (Eq.symm (Eq.trans (src_mul (Ob.id (tgt f)) g) (congrArg (fun x => x * src g) (src_id (tgt f))))))); exact hu; with_reducible rfl))

theorem comap_id_mul_cross_ker (ef : f.Epi) (h : f.tgt.Flat)
    (hv : V ≤ g.tgt.full) :
    (f.src.id * g).comap (f.src.cross g.tgt f.ker V) =
      f.src.cross g.src f.ker (g.comap V) := by
  (focus (rewrite [← ef.comap_mul_id_cyl, ← comap_comp, cylinder_comm,
       comap_comp, h.comap_id_mul, ef.comap_mul_id_cyl]; rotate_left; exact comap_le_full g V; exact hv; (focus (rename_i auxH3 _ _ _; exact Eq.trans (Eq.trans (tgt_mul f (Ob.id (src g))) (congrArg (fun x => tgt f * x) (tgt_id (src g)))) (Eq.symm (Eq.trans (src_mul (Ob.id (tgt f)) g) (congrArg (fun x => x * src g) (src_id (tgt f))))))); (focus (rename_i auxH3 _ _ _; exact Eq.trans (Eq.trans (tgt_mul (Ob.id (src f)) g) (congrArg (fun x => x * tgt g) (tgt_id (src f)))) (Eq.symm (Eq.trans (src_mul f (Ob.id (tgt g))) (congrArg (fun x => src f * x) (src_id (tgt g))))))); exact hv; with_reducible rfl))

theorem cross_inf_ker (eg : g.Epi) (h : g.tgt.Flat)
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) :
    X.cross g.src (U ⊓ U') g.ker =
      X.cross g.src U g.ker ⊓ X.cross g.src U' g.ker := by
  (focus (rewrite [← eg.comap_id_mul_cyl, h.inf_mul_full hu hu', comap_inf,
       eg.comap_id_mul_cyl, eg.comap_id_mul_cyl]; rotate_left; exact hu'; exact hu; exact le_trans inf_le_left hu; with_reducible rfl))

theorem cross_ker_inf (ef : f.Epi) (h : f.tgt.Flat)
    (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    f.src.cross Y f.ker (V ⊓ V') =
      f.src.cross Y f.ker V ⊓ f.src.cross Y f.ker V' := by
  (focus (rewrite [← ef.comap_mul_id_cyl, h.full_mul_inf hv hv', comap_inf,
       ef.comap_mul_id_cyl, ef.comap_mul_id_cyl]; rotate_left; exact hv'; exact hv; exact le_trans inf_le_left hv; with_reducible rfl))

end
end Arr

section
variable [C.Ab] [C.RightExact]

theorem Ob.Flat.cross_inf_left (h : (Y.quot V).Flat)
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (U ⊓ U') V = X.cross Y U V ⊓ X.cross Y U' V := by
  simpa only [src_proj, ker_proj hv] using cross_inf_ker (epi_proj Y V) h hu hu'

theorem Ob.Flat.cross_inf_right (h : (X.quot U).Flat)
    (hu : U ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    X.cross Y U (V ⊓ V') = X.cross Y U V ⊓ X.cross Y U V' := by
  simpa only [src_proj, ker_proj hu] using cross_ker_inf (epi_proj X U) h hv hv'

theorem Ob.Flat.comap_mul_id_cross (h : (Y.quot V).Flat)
    (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.cross Y U V) = f.src.cross Y (f.comap U) V := by
  simpa only [src_proj, ker_proj hv] using comap_mul_id_cross_ker (epi_proj Y V) h hu

theorem Ob.Flat.comap_id_mul_cross (h : (X.quot U).Flat)
    (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.cross g.tgt U V) = X.cross g.src U (g.comap V) := by
  simpa only [src_proj, ker_proj hu] using comap_id_mul_cross_ker (epi_proj X U) h hv

theorem Ob.Flat.cross_finset_inf'_left (h : (Y.quot V).Flat)
    {ι : Type*} {s : Finset ι} {U : ι → C.Cut} (hs : s.Nonempty)
    (hu : ∀ i ∈ s, U i ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (s.inf' hs U) V = s.inf' hs (fun i => X.cross Y (U i) V) :=
  inf'_of_local_inf (fun P => X.cross Y P V) (fun _ _ a b => h.cross_inf_left a b hv) hs hu

theorem Ob.Flat.cross_finset_inf'_right (h : (X.quot U).Flat)
    {ι : Type*} {s : Finset ι} {V : ι → C.Cut} (hs : s.Nonempty)
    (hu : U ≤ X.full) (hv : ∀ i ∈ s, V i ≤ Y.full) :
    X.cross Y U (s.inf' hs V) = s.inf' hs (fun i => X.cross Y U (V i)) :=
  inf'_of_local_inf (X.cross Y U) (fun _ _ => h.cross_inf_right hu) hs hv

end

section

private theorem modularRect {L : Type*} [Lattice L] [IsModularLattice L]
    {a b c d e : L} (he : e ≤ a) (hd : d ≤ b)
    (h : (a ⊔ b) ⊓ c = e ⊔ d) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ e := by
  have h' : (b ⊔ c) ⊓ (a ⊔ b) = b ⊔ e := by
    rw [sup_inf_assoc_of_le _ le_sup_right, inf_comm, h,
        sup_comm e, ← sup_assoc, sup_of_le_left hd]
  rw [inf_sup_assoc_of_le _ he, ← h', inf_comm _ (a ⊔ b),
      ← inf_assoc, inf_of_le_left (show a ≤ a ⊔ b from le_sup_left)]

variable [C.PureRects]

namespace Cut
variable {P Q : C.Cut}

theorem inf_sup_rect_left
    (hu : U ≤ P) (hu' : U' ≤ P) (hv : V ≤ Q)
    (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    U*Q ⊓ (U'*Q ⊔ P*V) = (U ⊓ U') * Q ⊔ U*V := by
  rw [inf_mul_cut (hu.trans hp) (hu'.trans hp) hq]
  apply modularRect (mul_le_mul_right hv _) (mul_le_mul_right hv _)
  rw [← sup_mul_cut, mul_inf_mul_cut ((sup_le hu hu').trans hp) hp hq (hv.trans hq),
      inf_of_le_left (sup_le hu hu'), inf_of_le_right hv, sup_mul_cut]

theorem inf_sup_rect_right
    (hu : U ≤ P) (hv : V ≤ Q) (hv' : V' ≤ Q)
    (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    P*V ⊓ (P*V' ⊔ U*Q) = P * (V ⊓ V') ⊔ U*V := by
  rw [mul_inf_cut hp (hv.trans hq) (hv'.trans hq)]
  apply modularRect (mul_le_mul_left hu _) (mul_le_mul_left hu _)
  rw [← mul_sup_cut, mul_inf_mul_cut hp (hu.trans hp) ((sup_le hv hv').trans hq) hq,
      inf_of_le_right hu, inf_of_le_left (sup_le hv hv'), mul_sup_cut]

theorem inf_sup_rect
    (hu : U ≤ P) (hu' : U' ≤ P) (hv : V ≤ Q) (hv' : V' ≤ Q)
    (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    U*V ⊓ (U'*Q ⊔ P*V') = (U ⊓ U')*V ⊔ U*(V ⊓ V') := by
  conv => lhs; lhs; rw [← inf_of_le_left (mul_le_mul_right hv U)]
  rw [inf_assoc, inf_sup_rect_left hu hu' hv' hp hq,
      sup_comm _ (U*V'), inf_sup_rect_right inf_le_left hv hv' (hu.trans hp) hq, sup_comm]

theorem mul_inf_cross (hu : U ≤ X.full) (hu' : U' ≤ X.full)
    (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    U*V ⊓ X.cross Y U' V' = (U ⊓ U')*V ⊔ U*(V ⊓ V') :=
  inf_sup_rect hu hu' hv hv' le_rfl le_rfl

end Cut

namespace Ob

theorem cross_inf_left (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (U ⊓ U') V = X.cross Y U V ⊓ X.cross Y U' V := by
  symm
  unfold cross
  rw [sup_comm (U * Y.full), sup_inf_assoc_of_le _ le_sup_right,
      inf_sup_rect_left hu hu' hv le_rfl le_rfl,
      sup_comm _ (U*V), ← sup_assoc,
      sup_of_le_left (mul_le_mul_left hu V), sup_comm]

theorem cross_inf_right (hu : U ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    X.cross Y U (V ⊓ V') = X.cross Y U V ⊓ X.cross Y U V' := by
  symm
  unfold cross
  rw [sup_inf_assoc_of_le _ le_sup_left, sup_comm _ (X.full * V'),
      inf_sup_rect_right hu hv hv' le_rfl le_rfl,
      sup_comm _ (U*V), ← sup_assoc, sup_of_le_left (mul_le_mul_right hv U)]

theorem cross_finset_inf'_left {ι : Type*} {s : Finset ι} {U : ι → C.Cut} (hs : s.Nonempty)
    (hu : ∀ i ∈ s, U i ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (s.inf' hs U) V = s.inf' hs (fun i => X.cross Y (U i) V) :=
  inf'_of_local_inf (fun P => X.cross Y P V) (fun _ _ a b => cross_inf_left a b hv) hs hu

theorem cross_finset_inf'_right {ι : Type*} {s : Finset ι} {V : ι → C.Cut} (hs : s.Nonempty)
    (hu : U ≤ X.full) (hv : ∀ i ∈ s, V i ≤ Y.full) :
    X.cross Y U (s.inf' hs V) = s.inf' hs (fun i => X.cross Y U (V i)) :=
  inf'_of_local_inf (X.cross Y U) (fun _ _ => cross_inf_right hu) hs hv

end Ob

namespace Arr

theorem comap_mul_id_cross (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.cross Y U V) = f.src.cross Y (f.comap U) V := by
  have e : (f * Y.id).map ((f * Y.id).comap (f.tgt.cross Y U V)) =
      (f * Y.id).map (f.src.cross Y (f.comap U) V) := by
    rw [map_comap, im_mul, im_id, mul_inf_cross (by exact im_le_full f) hu le_rfl hv]
    have h := map_mul_cross (comap_le_full f U) (g := Y.id) hv
    rw [src_id, map_id, im_id, map_comap, inf_of_le_left hv] at h
    rw [h, inf_of_le_right hv]
  have e := congrArg (f * Y.id).comap e
  rw [comap_map_of_le (ker_le_comap ..) (by (focus (rename_i auxH3 auxH2 _ _; exact comap_le_full (f * Ob.id Y) (cross (tgt f) Y U V)))), comap_map_of_le _ (by (focus (rename_i auxH3 auxH2 _ _; exact le_trans (cross_le_full (comap_le_full f U) hv) (Eq.mpr (congrArg (fun x => full (src f * Y) ≤ full x) (Eq.trans (src_mul f (Ob.id Y)) (congrArg (fun x => src f * x) (src_id Y)))) (le_refl (full (src f * Y)))))))] at e
  · exact e
  rw [ker_mul_id]
  exact (mul_le_mul_left (ker_le_comap ..) _).trans le_sup_left

theorem comap_id_mul_cross (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.cross g.tgt U V) = X.cross g.src U (g.comap V) := by
  have h := swap_map_comap_mul g X.id (g.tgt.cross X V U)
  rw [src_id, tgt_id, map_swap_cross hv hu, comap_mul_id_cross hv hu,
      map_swap_cross (by exact comap_le_full g V) hu] at h
  exact h.symm

theorem comap_mul_cross (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (f.tgt.cross g.tgt U V) = f.src.cross g.src (f.comap U) (g.comap V) := by
  (focus (rewrite [mul_eq_comp, comap_comp, comap_mul_id_cross, comap_id_mul_cross]; rotate_left; exact comap_le_full f U; exact hv; exact hu; exact hv; (focus (rename_i auxH2 _ _; exact Eq.trans (Eq.trans (tgt_mul (Ob.id (src f)) g) (congrArg (fun x => x * tgt g) (tgt_id (src f)))) (Eq.symm (Eq.trans (src_mul f (Ob.id (tgt g))) (congrArg (fun x => src f * x) (src_id (tgt g))))))); with_reducible rfl))

theorem ker_mul_pure (f g : C.Arr) :
    (f*g).ker = f.src.cross g.src f.ker g.ker := by
  rw [ker, ker, ker, ← comap_mul_cross bot_le bot_le, cross_bot_left, mul_bot_cut]

theorem map_mul_cross_eq (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) =
      (f*g).im ⊓ f.tgt.cross g.tgt (f.map U) (g.map V) := by
  (focus (rewrite [map_mul_cross, im_mul, mul_inf_cross,
       inf_of_le_right (map_le_im ..), inf_of_le_right (map_le_im ..)]; rotate_left; exact im_le_full f; exact map_le_full f U; exact im_le_full g; exact map_le_full g V; exact hu; exact hv; with_reducible rfl))

end Arr
end
end Conjectures.Bsd.SeedC03.Sheet
end
-- Cat.Tensor.EpiKernel
section
namespace Conjectures.Bsd.SeedC03.Sheet.Arr.Epi
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.RightExact] [C.Reg] {f g : C.Arr}

theorem ker_mul_id_rect (ef : f.Epi) (Y : C.Ob) :
    (f * Y.id).ker = f.ker * Y.full := by
  exact ef.ker_mul_id Y

theorem ker_id_mul_rect (eg : g.Epi) (X : C.Ob) :
    (X.id * g).ker = X.full * g.ker := by
  exact eg.ker_id_mul X

theorem ker_mul_rect (ef : f.Epi) (eg : g.Epi) :
    (f*g).ker = f.ker * g.src.full ⊔ f.src.full * g.ker := by
  exact ef.ker_mul eg

end Conjectures.Bsd.SeedC03.Sheet.Arr.Epi
end
-- Cat.Slice.Tensor
section
namespace Conjectures.Bsd.SeedC03.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable [C.Tensor] {s' t' u' : C.Slice} {f' g' : C.Arr}

@[simp] theorem host_mul (s t : C.Slice) :
    (s * t).host = s.host * t.host := rfl

@[simp] theorem mid_mul (s t : C.Slice) :
    (s * t).mid = s.mid * t.mid := rfl

@[simp] theorem obj_mul (s t : C.Slice) :
    (s * t).obj = s.obj * t.obj := rfl

@[simp] theorem i_mul (s t : C.Slice) :
    (s * t).i = s.i * t.i := rfl

@[simp] theorem p_mul (s t : C.Slice) :
    (s * t).p = s.p * t.p := rfl

@[simp] theorem host_one :
    (1 : C.Slice).host = 1 := rfl

@[simp] theorem mid_one :
    (1 : C.Slice).mid = 1 := rfl

@[simp] theorem obj_one :
    (1 : C.Slice).obj = 1 := rfl

@[simp] theorem i_one :
    (1 : C.Slice).i = 1 := rfl

@[simp] theorem p_one :
    (1 : C.Slice).p = 1 := rfl


theorem whole_mul (X Y : C.Ob) : (X*Y).whole = X.whole*Y.whole :=
  Slice.ext rfl rfl rfl (Ob.id_mul X Y) (Ob.id_mul X Y)

theorem whole_one : (1 : C.Ob).whole = 1 :=
  Slice.ext rfl rfl rfl Ob.id_one Ob.id_one

@[simp] theorem valid_one : (1 : C.Slice).Valid := by rw [← whole_one]; (focus (rename_i auxH0; exact Ob.valid_whole 1))

theorem Valid.mul_flat [C.RightExact] (hs : s.Valid) (ht : t.Valid)
    (x : s.host.Flat) (y : t.mid.Flat) : (s*t).Valid := by
  refine ⟨hs.i.mul ht.i, hs.p.mul ht.p, ?_, hs.epi.mul ht.epi⟩
  rw [i_mul, Arr.mul_eq_comp', hs.i.tgt, ht.i.src]
  exact (x.mono_id_mul ht.mono).comp (y.mono_mul_id hs.mono) (by (focus (rename_i auxH1 _; exact Eq.trans (Eq.trans (Arr.tgt_mul (Slice.i s) (Ob.id (mid t))) (Eq.trans (congrArg (fun x => x * Arr.tgt (Ob.id (mid t))) (tgt_i hs)) (congrArg (fun x => host s * x) (Ob.tgt_id (mid t))))) (Eq.symm (Eq.trans (Arr.src_mul (Ob.id (host s)) (Slice.i t)) (Eq.trans (congrArg (fun x => x * Arr.src (Slice.i t)) (Ob.src_id (host s))) (congrArg (fun x => host s * x) (src_i ht))))))))

theorem Valid.mul_whole (h : s.Valid) (x : X.Flat) : (s*X.whole).Valid :=
  ⟨h.i.mul X.valid_whole.i, h.p.mul X.valid_whole.p,
    x.mono_mul_id h.mono, x.epi_mul_id h.epi⟩

theorem Valid.whole_mul (h : s.Valid) (x : X.Flat) : (X.whole*s).Valid :=
  ⟨X.valid_whole.i.mul h.i, X.valid_whole.p.mul h.p,
    x.mono_id_mul h.mono, x.epi_id_mul h.epi⟩

theorem Over.mul_of_valid (l : Over s t f g) (r : Over s' t' f' g')
    (vs : (s*s').Valid) (vt : (t*t').Valid) : Over (s*s') (t*t') (f*f') (g*g') := by
  obtain ⟨a,ha,ia,pa⟩ := l.sq
  obtain ⟨b,hb,ib,pb⟩ := r.sq
  have := l.arr; have := r.arr; have := l.obj; have := r.obj
  refine ⟨vs,vt,l.arr.mul r.arr,l.obj.mul r.obj,a*b,ha.mul hb,?_,?_⟩
  · (focus (rewrite [i_mul,i_mul,← Arr.comp_mul_comp,ia,ib,Arr.comp_mul_comp]; rotate_left; exact Eq.trans (And.right (Iff.mp Arr.on_iff ha)) (Eq.symm (Valid.src_i (And.right (And.left (Iff.mp over_iff l))))); exact Eq.trans (And.right (Iff.mp Arr.on_iff hb)) (Eq.symm (Valid.src_i (And.right (And.left (Iff.mp over_iff r))))); (focus (rename_i auxH2 _ _; exact Eq.trans (Valid.tgt_i (And.left (And.left (Iff.mp over_iff l)))) (Eq.symm (And.left (Iff.mp Arr.on_iff auxH2))))); (focus (rename_i auxH1 _; exact Eq.trans (Valid.tgt_i (And.left (And.left (Iff.mp over_iff r)))) (Eq.symm (And.left (Iff.mp Arr.on_iff auxH1))))); with_reducible rfl))
  · (focus (rewrite [p_mul,p_mul,← Arr.comp_mul_comp,pa,pb,Arr.comp_mul_comp]; rotate_left; exact Eq.trans (And.right (Iff.mp Arr.on_iff ha)) (Eq.symm (Valid.src_p (And.right (And.left (Iff.mp over_iff l))))); exact Eq.trans (And.right (Iff.mp Arr.on_iff hb)) (Eq.symm (Valid.src_p (And.right (And.left (Iff.mp over_iff r))))); (focus (rename_i auxH0; exact Eq.trans (Valid.tgt_p (And.left (And.left (Iff.mp over_iff l)))) (Eq.symm (And.left (Iff.mp Arr.on_iff auxH0))))); exact Eq.trans (Valid.tgt_p (And.left (And.left (Iff.mp over_iff r)))) (Eq.symm (And.left (Iff.mp Arr.on_iff this))); with_reducible rfl))

theorem Valid.over_swap_of_valid (hs : s.Valid) (ht : t.Valid)
    (v : (s*t).Valid) (w : (t*s).Valid) :
    Over (s*t) (t*s) (s.host.swap t.host) (s.obj.swap t.obj) :=
  ⟨v,w, by (focus (rename_i auxH0; exact Iff.mpr Arr.on_iff ⟨Eq.trans (Ob.src_swap (host s) (host t)) (Eq.symm (host_mul s t)), Eq.trans (Ob.tgt_swap (host s) (host t)) (Eq.symm (host_mul t s))⟩)), by (focus (rename_i auxH0; exact Iff.mpr Arr.on_iff ⟨Eq.trans (Ob.src_swap (obj s) (obj t)) (Eq.symm (obj_mul s t)), Eq.trans (Ob.tgt_swap (obj s) (obj t)) (Eq.symm (obj_mul t s))⟩)), s.mid.swap t.mid, by (focus (rename_i auxH0; exact Iff.mpr Arr.on_iff ⟨Eq.trans (Ob.src_swap (mid s) (mid t)) (Eq.symm (mid_mul s t)), Eq.trans (Ob.tgt_swap (mid s) (mid t)) (Eq.symm (mid_mul t s))⟩)), Ob.swap_nat_on hs.i ht.i,
    Ob.swap_nat_on hs.p ht.p⟩

theorem SubFlat.mul_of_valid (l : SubFlat s t u) (r : SubFlat s' t' u')
    (vs : (s*s').Valid) (vt : (t*t').Valid) (vu : (u*u').Valid) :
    SubFlat (s*s') (t*t') (u*u') := by
  obtain ⟨g, lg, rg⟩ := l.witness
  obtain ⟨k, lk, rk⟩ := r.witness
  have valid : (u.mid.whole*u'.mid.whole).Valid := by rw [← whole_mul]; (focus (rename_i auxH0; exact Ob.valid_whole (Slice.mid u * Slice.mid u')))
  apply SubFlat.of_witness (g := g*k) vu <;> rw [mid_mul,whole_mul]
  · exact lg.mul_of_valid lk valid vs
  · exact rg.mul_of_valid rk valid vt

theorem Same.mul_of_valid (l : Same s t) (r : Same s' t')
    (vs : (s*s').Valid) (vt : (t*t').Valid) : Same (s*s') (t*t') := by
  have h := l.overH.mul_of_valid r.overH vs vt
  have k := l.symm.overH.mul_of_valid r.symm.overH vt vs
  rw [← Ob.id_mul,← Ob.id_mul] at h k
  exact h.same (le_antisymm h.hi k.hi)

section
variable [C.Biexact]

theorem Valid.mul (hs : s.Valid) (ht : t.Valid) : (s*t).Valid :=
  hs.mul_flat ht (by (focus (rename_i auxH1 auxH0; exact Ob.flat (host s)))) (by (focus (rename_i auxH1 auxH0; exact Ob.flat (mid t))))

theorem Over.mul (l : Over s t f g) (r : Over s' t' f' g') :
    Over (s*s') (t*t') (f*f') (g*g') :=
  l.mul_of_valid r (by (focus (rename_i auxH1 auxH0; exact Valid.mul (And.left (And.left (Iff.mp over_iff l))) (And.left (And.left (Iff.mp over_iff r)))))) (by (focus (rename_i auxH1 auxH0; exact Valid.mul (And.right (And.left (Iff.mp over_iff l))) (And.right (And.left (Iff.mp over_iff r))))))

theorem Span.mul (l : Span s t f) (r : Span s' t' f') : Span (s*s') (t*t') (f*f') :=
  (l.overH.mul r.overH).span

theorem Valid.over_swap (hs : s.Valid) (ht : t.Valid) :
    Over (s*t) (t*s) (s.host.swap t.host) (s.obj.swap t.obj) :=
  hs.over_swap_of_valid ht (by (focus (rename_i auxH1 auxH0; exact mul hs ht))) (by (focus (rename_i auxH1 auxH0; exact mul ht hs)))

theorem SubFlat.mul (l : SubFlat s t u) (r : SubFlat s' t' u') :
    SubFlat (s*s') (t*t') (u*u') :=
  l.mul_of_valid r (l.fst.mul r.fst) (l.snd.mul r.snd) (l.tot.mul r.tot)

theorem Same.mul (l : Same s t) (r : Same s' t') : Same (s*s') (t*t') :=
  l.mul_of_valid r (l.src.mul r.src) (l.tgt.mul r.tgt)

theorem Flatten.over_mul (l : Flatten s t u) (r : Flatten s' t' u') {v : C.Slice}
    (vflat : Flatten (s*s') (t*t') v) :
    Over (u*u') v (u*u').host.id (u*u').obj.id :=
  (l.sub.mul r.sub).over_id vflat
end

section
variable [C.Rectangle]

theorem hi_mul (s t : C.Slice) : (s*t).hi = s.hi*t.hi := Arr.im_mul _ _

namespace Valid
variable (hs : s.Valid) (ht : t.Valid)
include hs ht

theorem push_mul_of_valid (v : (s*t).Valid) (hu : U ≤ s.hi) (hv : V ≤ t.hi) :
    (s*t).push (U*V) = s.push U * t.push V := by
  (focus (rewrite [push,push,push,p_mul,← Arr.map_mul_cut]; rotate_left; exact le_trans (Arr.comap_le_full (Slice.i s) U) (Eq.mpr (Eq.trans (congrArg (fun x => Ob.full x ≤ Ob.full (Arr.src (Slice.p s))) (src_i hs)) (congrArg (fun x => Ob.full (mid s) ≤ Ob.full x) (src_p hs))) (le_refl (Ob.full (mid s)))); exact le_trans (Arr.comap_le_full (Slice.i t) V) (Eq.mpr (Eq.trans (congrArg (fun x => Ob.full x ≤ Ob.full (Arr.src (Slice.p t))) (src_i ht)) (congrArg (fun x => Ob.full (mid t) ≤ Ob.full x) (src_p ht))) (le_refl (Ob.full (mid t))))))
  congr 1
  apply (v.mono.map_inj (by (focus (rename_i auxH1 auxH0; exact Arr.comap_le_full (Slice.i (s * t)) (U * V)))) (by rw [v.i.src]; (focus (rename_i auxH1 auxH0; exact Eq.mpr (congrArg (fun x => Arr.comap (Slice.i s) U * Arr.comap (Slice.i t) V ≤ Ob.full x) (mid_mul s t)) (Cut.mul_le_full (le_trans (Arr.comap_le_full (Slice.i s) U) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full (mid s)) (src_i hs)) (le_refl (Ob.full (mid s))))) (le_trans (Arr.comap_le_full (Slice.i t) V) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full (mid t)) (src_i ht)) (le_refl (Ob.full (mid t)))))))))).mp
  have h : U*V ≤ (s*t).hi := by rw [hi_mul]; exact mul_le_mul' hu hv
  (focus (rewrite [Arr.map_comap_of_le h, i_mul, Arr.map_mul_cut,
    Arr.map_comap_of_le hu, Arr.map_comap_of_le hv]; rotate_left; exact Arr.comap_le_full (Slice.i s) U; exact Arr.comap_le_full (Slice.i t) V; with_reducible rfl))

theorem pull_mul_of_valid (v : (s*t).Valid) (hu : U ≤ s.obj.full) (hv : V ≤ t.obj.full) :
    (s*t).pull (U*V) = s.pull U * t.pull V ⊔ (s*t).lo := by
  have e := hs.push_mul_of_valid ht v (s.pull_le_hi U) (t.pull_le_hi V)
  rw [hs.push_pull hu, ht.push_pull hv] at e
  have h : s.pull U * t.pull V ≤ (s*t).hi := by
    rw [hi_mul]
    exact mul_le_mul' (s.pull_le_hi _) (t.pull_le_hi _)
  rw [← e,v.pull_push',inf_eq_left.mpr h]

theorem lo_mul [C.Reg] [C.RightExact] :
    (s*t).lo = s.lo * t.hi ⊔ s.hi * t.lo := by
  (focus (rewrite [lo_eq,i_mul,p_mul,hs.epi.ker_mul_rect ht.epi,Arr.map_sup,hs.p_src,ht.p_src,
    Arr.map_mul_cut,Arr.map_mul_cut]; rotate_left; exact le_refl (Ob.full (Arr.src (Slice.i s))); exact le_trans (Arr.ker_le_full (Slice.p t)) (Eq.mpr (Eq.trans (congrArg (fun x => Ob.full x ≤ Ob.full (Arr.src (Slice.i t))) (src_p ht)) (congrArg (fun x => Ob.full (mid t) ≤ Ob.full x) (src_i ht))) (le_refl (Ob.full (mid t)))); exact le_trans (Arr.ker_le_full (Slice.p s)) (Eq.mpr (Eq.trans (congrArg (fun x => Ob.full x ≤ Ob.full (Arr.src (Slice.i s))) (src_p hs)) (congrArg (fun x => Ob.full (mid s) ≤ Ob.full x) (src_i hs))) (le_refl (Ob.full (mid s)))); exact le_refl (Ob.full (Arr.src (Slice.i t)))))
  rfl

variable [C.Biexact]

theorem push_mul (hu : U ≤ s.hi) (hv : V ≤ t.hi) :
    (s*t).push (U*V) = s.push U * t.push V :=
  hs.push_mul_of_valid ht (hs.mul ht) hu hv

theorem pull_mul (hu : U ≤ s.obj.full) (hv : V ≤ t.obj.full) :
    (s*t).pull (U*V) = s.pull U * t.pull V ⊔ (s*t).lo :=
  hs.pull_mul_of_valid ht (hs.mul ht) hu hv

theorem push_mul_any [C.PureRects] (hu : U ≤ s.host.full) (hv : V ≤ t.host.full) :
    (s*t).push (U*V) = s.push U * t.push V := by
  (focus (rewrite [← (hs.mul ht).push_inf_hi,hi_mul,
    Cut.mul_inf_mul_cut hu hs.hi_le hv ht.hi_le,
    hs.push_mul ht inf_le_right inf_le_right, hs.push_inf_hi, ht.push_inf_hi]; with_reducible rfl))

end Valid

section
variable [C.Reg] [C.RightExact]

theorem Valid.lo_mul_whole (hs : s.Valid) (X : C.Ob) :
    (s*X.whole).lo = s.lo * X.full := by
  simp [hs.lo_mul X.valid_whole]

theorem Valid.lo_whole_mul (hs : s.Valid) (X : C.Ob) :
    (X.whole*s).lo = X.full * s.lo := by
  simp [X.valid_whole.lo_mul hs]

theorem Valid.pull_mul_whole (hs : s.Valid) (x : X.Flat) (hu : U ≤ s.obj.full) :
    (s*X.whole).pull (U*X.full) = s.pull U * X.full := by
  rw [hs.pull_mul_of_valid (V := X.full) X.valid_whole (hs.mul_whole x) hu le_rfl, Ob.pull_whole,
      inf_idem,hs.lo_mul_whole,sup_eq_left.mpr (mul_le_mul' (s.lo_le_pull _) le_rfl)]

theorem Valid.pull_whole_mul (hs : s.Valid) (x : X.Flat) (hu : U ≤ s.obj.full) :
    (X.whole*s).pull (X.full*U) = X.full * s.pull U := by
  rw [X.valid_whole.pull_mul_of_valid (U := X.full) hs (hs.whole_mul x) le_rfl hu, Ob.pull_whole,
      inf_idem,hs.lo_whole_mul,sup_eq_left.mpr (mul_le_mul' le_rfl (s.lo_le_pull _))]

theorem Flatten.mul_whole (h : Flatten s t u) (x : X.Flat) :
    Flatten (s*X.whole) (t*X.whole) (u*X.whole) := by
  have w : Flatten X.whole X.whole X.whole := X.valid_whole.flatten_whole
  apply (h.sub.mul_of_valid w.sub (h.fst.mul_whole x) (h.snd.mul_whole x)
    (h.tot.mul_whole x)).flat
  rw [hi_mul,hi_mul,Ob.hi_whole,h.fst.pull_mul_whole x,h.hi]
  rw [h.mid]; exact h.snd.hi_le

theorem Flatten.whole_mul (h : Flatten s t u) (x : X.Flat) :
    Flatten (X.whole*s) (X.whole*t) (X.whole*u) := by
  have w : Flatten X.whole X.whole X.whole := X.valid_whole.flatten_whole
  apply (w.sub.mul_of_valid h.sub (h.fst.whole_mul x) (h.snd.whole_mul x)
    (h.tot.whole_mul x)).flat
  rw [hi_mul,hi_mul,Ob.hi_whole,h.fst.pull_whole_mul x,h.hi]
  rw [h.mid]; exact h.snd.hi_le
end

end

theorem Valid.over_plusMul_of_valid (hs : s.Valid) (ht : t.Valid) (hu : u.Valid)
    (a : (((HasPlus.plus (s)  (t)))*u).Valid) (b : ((HasPlus.plus (s*u)  (t*u))).Valid) :
    Over (((HasPlus.plus (s)  (t)))*u) ((HasPlus.plus (s*u)  (t*u)))
      (Ob.plusMul s.host t.host u.host) (Ob.plusMul s.obj t.obj u.obj) ∧
    (Ob.plusMul s.host t.host u.host).map (((HasPlus.plus (s)  (t)))*u).hi = ((HasPlus.plus (s*u)  (t*u))).hi := by
  have e : (Arr.comp (Ob.plusMul s.host t.host u.host)  ((((HasPlus.plus (s)  (t)))*u).i)) =
      (Arr.comp (((HasPlus.plus (s*u)  (t*u))).i)  (Ob.plusMul s.mid t.mid u.mid)) :=
    Ob.plusMul_nat_on hs.i ht.i hu.i
  constructor
  · exact ⟨a,b,by (focus (rename_i auxH0; exact Iff.mpr Arr.on_iff ⟨Eq.trans (Ob.src_plusMul (host s) (host t) (host u)) (Eq.symm (Eq.trans (host_mul (HasPlus.plus s t) u) (congrArg (fun x => x * host u) (host_plus s t)))), Eq.trans (Ob.tgt_plusMul (host s) (host t) (host u)) (Eq.symm (Eq.trans (host_plus (s * u) (t * u)) (Eq.trans (congrArg (fun x => HasPlus.plus x (host (t * u))) (host_mul s u)) (congrArg (fun x => HasPlus.plus (host s * host u) x) (host_mul t u)))))⟩)),by (focus (rename_i auxH0; exact Iff.mpr Arr.on_iff ⟨Eq.trans (Ob.src_plusMul (obj s) (obj t) (obj u)) (Eq.symm (Eq.trans (obj_mul (HasPlus.plus s t) u) (congrArg (fun x => x * obj u) (obj_plus s t)))), Eq.trans (Ob.tgt_plusMul (obj s) (obj t) (obj u)) (Eq.symm (Eq.trans (obj_plus (s * u) (t * u)) (Eq.trans (congrArg (fun x => HasPlus.plus x (obj (t * u))) (obj_mul s u)) (congrArg (fun x => HasPlus.plus (obj s * obj u) x) (obj_mul t u)))))⟩)),_,by (focus (rename_i auxH0; exact Iff.mpr Arr.on_iff ⟨Eq.trans (Ob.src_plusMul (mid s) (mid t) (mid u)) (Eq.symm (Eq.trans (mid_mul (HasPlus.plus s t) u) (congrArg (fun x => x * mid u) (mid_plus s t)))), Eq.trans (Ob.tgt_plusMul (mid s) (mid t) (mid u)) (Eq.symm (Eq.trans (mid_plus (s * u) (t * u)) (Eq.trans (congrArg (fun x => HasPlus.plus x (mid (t * u))) (mid_mul s u)) (congrArg (fun x => HasPlus.plus (mid s * mid u) x) (mid_mul t u)))))⟩)),e,Ob.plusMul_nat_on hs.p ht.p hu.p⟩
  · rw [hi,← Arr.im_comp,e,Arr.Epi.im_comp (by (focus (rename_i auxH0; exact Arr.Iso.epi (Ob.iso_plusMul (mid s) (mid t) (mid u))))) (by (focus (rename_i auxH0; exact Eq.trans (Ob.tgt_plusMul (mid s) (mid t) (mid u)) (Eq.symm (Eq.trans (src_i b) (Eq.trans (mid_plus (s * u) (t * u)) (Eq.trans (congrArg (fun x => HasPlus.plus x (mid (t * u))) (mid_mul s u)) (congrArg (fun x => HasPlus.plus (mid s * mid u) x) (mid_mul t u)))))))))]
    rfl

theorem Valid.over_mulPlus_of_valid (hs : s.Valid) (ht : t.Valid) (hu : u.Valid)
    (a : (u*((HasPlus.plus (s)  (t)))).Valid) (b : ((HasPlus.plus (u*s)  (u*t))).Valid) :
    Over (u*((HasPlus.plus (s)  (t)))) ((HasPlus.plus (u*s)  (u*t)))
      (Ob.mulPlus u.host s.host t.host) (Ob.mulPlus u.obj s.obj t.obj) ∧
    (Ob.mulPlus u.host s.host t.host).map (u*((HasPlus.plus (s)  (t)))).hi = ((HasPlus.plus (u*s)  (u*t))).hi := by
  have e : (Arr.comp (Ob.mulPlus u.host s.host t.host)  ((u*((HasPlus.plus (s)  (t)))).i)) =
      (Arr.comp (((HasPlus.plus (u*s)  (u*t))).i)  (Ob.mulPlus u.mid s.mid t.mid)) :=
    Ob.mulPlus_nat_on hs.i ht.i hu.i
  constructor
  · exact ⟨a,b,by (focus (rename_i auxH0; exact Iff.mpr Arr.on_iff ⟨Eq.trans (Ob.src_mulPlus (host u) (host s) (host t)) (Eq.symm (Eq.trans (host_mul u (HasPlus.plus s t)) (congrArg (fun x => host u * x) (host_plus s t)))), Eq.trans (Ob.tgt_mulPlus (host u) (host s) (host t)) (Eq.symm (Eq.trans (host_plus (u * s) (u * t)) (Eq.trans (congrArg (fun x => HasPlus.plus x (host (u * t))) (host_mul u s)) (congrArg (fun x => HasPlus.plus (host u * host s) x) (host_mul u t)))))⟩)),by (focus (rename_i auxH0; exact Iff.mpr Arr.on_iff ⟨Eq.trans (Ob.src_mulPlus (obj u) (obj s) (obj t)) (Eq.symm (Eq.trans (obj_mul u (HasPlus.plus s t)) (congrArg (fun x => obj u * x) (obj_plus s t)))), Eq.trans (Ob.tgt_mulPlus (obj u) (obj s) (obj t)) (Eq.symm (Eq.trans (obj_plus (u * s) (u * t)) (Eq.trans (congrArg (fun x => HasPlus.plus x (obj (u * t))) (obj_mul u s)) (congrArg (fun x => HasPlus.plus (obj u * obj s) x) (obj_mul u t)))))⟩)),_,by (focus (rename_i auxH0; exact Iff.mpr Arr.on_iff ⟨Eq.trans (Ob.src_mulPlus (mid u) (mid s) (mid t)) (Eq.symm (Eq.trans (mid_mul u (HasPlus.plus s t)) (congrArg (fun x => mid u * x) (mid_plus s t)))), Eq.trans (Ob.tgt_mulPlus (mid u) (mid s) (mid t)) (Eq.symm (Eq.trans (mid_plus (u * s) (u * t)) (Eq.trans (congrArg (fun x => HasPlus.plus x (mid (u * t))) (mid_mul u s)) (congrArg (fun x => HasPlus.plus (mid u * mid s) x) (mid_mul u t)))))⟩)),e,Ob.mulPlus_nat_on hs.p ht.p hu.p⟩
  · rw [hi,← Arr.im_comp,e,Arr.Epi.im_comp (by (focus (rename_i auxH0; exact Arr.Iso.epi (Ob.iso_mulPlus (mid u) (mid s) (mid t))))) (by (focus (rename_i auxH0; exact Eq.trans (Ob.tgt_mulPlus (mid u) (mid s) (mid t)) (Eq.symm (Eq.trans (src_i b) (Eq.trans (mid_plus (u * s) (u * t)) (Eq.trans (congrArg (fun x => HasPlus.plus x (mid (u * t))) (mid_mul u s)) (congrArg (fun x => HasPlus.plus (mid u * mid s) x) (mid_mul u t)))))))))]
    rfl

end Conjectures.Bsd.SeedC03.Sheet.Slice
end
-- Cat.Abel.MonoCheck
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr
open Slice

variable {C D E : Sheet}

private lemma over_via_iso {s t : E.Slice} (hs : s.Valid)
    (ti : (Arr.On (t.i)  (t.mid)  (t.host))) (tp : (Arr.On (t.p)  (t.mid)  (t.obj)))
    {f g b} (hf : (Arr.On (f)  (s.host)  (t.host))) (hg : (Arr.On (g)  (s.obj)  (t.obj)))
    (hb : (Arr.On (b)  (s.mid)  (t.mid)))
    (fi : f.Iso) (gi : g.Iso) (bi : b.Iso)
    (l : (Arr.comp (f)  (s.i)) = (Arr.comp (t.i)  (b))) (r : (Arr.comp (g)  (s.p)) = (Arr.comp (t.p)  (b))) :
    Over s t f g := by
  refine ⟨hs, ⟨ti,tp,?_,?_⟩, hf, hg, b, hb, l, r⟩
  · have m := fi.mono.comp hs.mono (hs.i.tgt.trans hf.src.symm)
    rw [l] at m
    have e := m.comp bi.inv.mono (Presentation.on_inv b.on_self).tgt
    rw [comp_assoc, bi.comp_inv, comp_id (ti.src.trans hb.tgt.symm)] at e
    exact e
  · have e := gi.epi.comp hs.epi (hs.p.tgt.trans hg.src.symm)
    rw [r] at e
    exact e.of_comp

variable [D.Tensor] [E.Tensor]

structure Split (H : D.Map E) (s : D.Ob → D.Ob → E.Arr) : Prop where
  on (X Y) : (Arr.On (s X Y)  (H.ob (X*Y))  (H.ob X * H.ob Y))
  iso (X Y) : (s X Y).Iso
  nat {X Y Z W f g} : ((Arr.On (f)  (X)  (Z))) → ((Arr.On (g)  (Y)  (W))) →
    (Arr.comp (H.arr f * H.arr g)  (s X Y)) = (Arr.comp (s Z W)  (H.arr (f*g)))

lemma split_ok (H : D.Map E) [H.Total] [H.Sym] : Split H H.split where
  on := H.split_on
  iso _ _ := H.iso_split (H.dom_all _) (H.dom_all _)
  nat hf hg := H.split_nat_on hf hg (H.dom_all _) (H.dom_all _) (H.dom_all _) (H.dom_all _)

variable {j : C.Map D} {H K : D.Map E} [H.Total] [H.PP]

lemma Split.overH {σ} (h : Split H σ) {s t : D.Slice} (hs : s.Valid) (ht : t.Valid)
    (v : (s*t).Valid) :
    Over (H.slice (s*t)) (H.slice s * H.slice t)
      (σ s.host t.host) (σ s.obj t.obj) :=
  over_via_iso (v.map H) ((H.arr_on hs.i).mul (H.arr_on ht.i))
    ((H.arr_on hs.p).mul (H.arr_on ht.p))
    (h.on ..) (h.on ..) (h.on s.mid t.mid) (h.iso ..) (h.iso ..) (h.iso ..)
    (h.nat hs.i ht.i).symm (h.nat hs.p ht.p).symm

lemma flat_ob (j : C.Map D) [j.FlatImage] {X} (d : j.Dom X) : (j.ob X).Flat :=
  Map.FlatImage.flat_sub d (on_self _) (mono_id _)

variable [j.FlatImage]

lemma Presentation.host_flat (P : Presentation j) : P.host.Flat :=
  P.host_eq ▸ flat_ob j P.dom

lemma Presentation.mid_flat (P : Presentation j) : P.mid.Flat :=
  Map.FlatImage.flat_sub P.dom (P.host_eq ▸ P.valid.i) P.valid.mono

variable [D.RightExact]

lemma Presentation.mul_valid (P Q : Presentation j) : (P.toSlice * Q.toSlice).Valid :=
  P.valid.mul_flat Q.valid P.host_flat Q.mid_flat

variable [K.Total] [K.PP] [K.Sym] [H.Sym]

lemma monoidal (j : C.Map D) [j.Spans] [j.FlatImage]
    (η : H.Trans K)
    (unit : (Arr.comp (K.unit)  (η.app 1)) = H.unit)
    (split : ∀ X Y, j.Dom X → j.Dom Y →
      (Arr.comp (K.split (j.ob X) (j.ob Y))  (η.app (j.ob X * j.ob Y))) =
      (Arr.comp (η.app (j.ob X) * η.app (j.ob Y))  (H.split (j.ob X) (j.ob Y)))) :
    η.Monoidal where
  unit := unit
  split A B _ _ := by
    obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
    obtain ⟨Q,rfl⟩ := Presentation.exists_obj j B
    have v := P.mul_valid Q
    have h := (split_ok H).overH P.valid Q.valid v
    have k := (split_ok K).overH P.valid Q.valid v
    have l := k.comp (trans_over η v)
    have r := ((trans_over η P.valid).mul_of_valid
        (trans_over η Q.valid) h.tgt k.tgt).comp h
    rw [host_mul, P.host_eq, Q.host_eq] at l
    rw [P.host_eq, Q.host_eq, ← split _ _ P.dom Q.dom] at r
    exact l.unique r

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Compare
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr Slice

lemma ratio_spec {E : Sheet} {A B C : E.Ob} {a b : E.Arr}
    (ha : (Arr.On (a)  (A)  (B))) (hb : (Arr.On (b)  (A)  (C))) (ia : a.Iso) (ib : b.Iso) :
    let r := (Arr.comp (b)  (a.inv))
    ((Arr.On (r)  (B)  (C))) ∧ r.Iso ∧ (Arr.comp (r)  (a)) = b := by
  have hai := Presentation.on_inv ha
  refine ⟨hb.comp hai, ib.comp ia.inv (hai.tgt.trans hb.src.symm), ?_⟩
  rw [comp_assoc, ia.inv_comp, comp_id (hb.src.trans ha.src.symm)]

variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable {j : C.Map D} [j.PP] [j.Sym]
variable {F : C.Map E} [F.PP] [F.Sym]
variable {H : D.Map E} [H.Total] [H.PP]
variable (h : H.ExtendsAlong j F)

omit [H.Total] in
def cmp (_h : H.ExtendsAlong j F) (X Y : C.Ob) : E.Arr :=
  (Arr.comp (F.split X Y)  ((H.arr (j.split X Y)).inv))

lemma cmp_spec {X Y} (dx : j.Dom X) (dy : j.Dom Y) :
    ((Arr.On (cmp h X Y)  (H.ob (j.ob X * j.ob Y))  (H.ob (j.ob X) * H.ob (j.ob Y)))) ∧
    (cmp h X Y).Iso ∧
    (Arr.comp (cmp h X Y)  (H.arr (j.split X Y))) = F.split X Y := by
  rw [h.ob _ dx, h.ob _ dy]
  have hh := H.arr_on (j.split_on X Y)
  rw [h.ob _ (j.dom_mul dx dy)] at hh
  exact ratio_spec hh (F.split_on X Y)
    (H.iso_arrT (j.iso_split dx dy)) (F.iso_split (h.dom dx) (h.dom dy))

include h in
lemma unit_choice :
    ∃ u, ((Arr.On (u)  (H.ob 1)  (1))) ∧ u.Iso ∧ (Arr.comp (u)  (H.arr j.unit)) = F.unit := by
  have hh := H.arr_on j.unit_on
  rw [h.ob _ j.dom_one] at hh
  exact ⟨_, ratio_spec hh F.unit_on (H.iso_arrT j.iso_unit) F.iso_unit⟩

lemma cmp_nat {a b : C.Arr} (d : j.Dom a.src) (e : j.Dom a.tgt)
    (d' : j.Dom b.src) (e' : j.Dom b.tgt) :
    (Arr.comp (H.arr (j.arr a) * H.arr (j.arr b))  (cmp h a.src b.src)) =
    (Arr.comp (cmp h a.tgt b.tgt)  (H.arr (j.arr a * j.arr b))) := by
  obtain ⟨on,_,eq⟩ := cmp_spec h d d'
  obtain ⟨_,_,eq'⟩ := cmp_spec h e e'
  apply (H.iso_arrT (j.iso_split d d')).epi.cancel (by (focus (rename_i auxH11 auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 _ auxH3 _ _ _; exact Eq.trans (Eq.trans (Map.tgt_arr H (Map.split j (src a) (src b))) (congrArg (fun x => H.5 x) (Map.tgt_split j (src a) (src b)))) (Eq.symm (Eq.trans (src_comp (Map.arr H (Map.arr j a) * Map.arr H (Map.arr j b)) (cmp h (src a) (src b))) (And.left (Iff.mp on_iff on))))))) (by (focus (rename_i auxH11 auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 _ auxH3 _ _ _; exact Eq.trans (Eq.trans (Map.tgt_arr H (Map.split j (src a) (src b))) (congrArg (fun x => H.5 x) (Map.tgt_split j (src a) (src b)))) (Eq.symm (Eq.trans (src_comp (cmp h (tgt a) (tgt b)) (Map.arr H (Map.arr j a * Map.arr j b))) (Eq.trans (Map.src_arr H (Map.arr j a * Map.arr j b)) (congrArg (fun x => H.5 x) (Eq.trans (src_mul (Map.arr j a) (Map.arr j b)) (Eq.trans (congrArg (fun x => x * src (Map.arr j b)) (Map.src_arr j a)) (congrArg (fun x => Map.ob j (src a) * x) (Map.src_arr j b)))))))))))
  (focus (rewrite [comp_assoc, eq, h.arr _ d e, h.arr _ d' e', comp_assoc, ← H.arr_compT,
    j.split_nat d e d' e', H.arr_compT, ← comp_assoc (cmp h a.tgt b.tgt), eq',
    h.arr (a*b)]; rotate_left; (focus (rename_i auxH11 auxH10 _ _ auxH7 _ _ _ _ _ _ _; exact Eq.mpr (congrArg (fun x => j.1 x) (src_mul a b)) (Map.dom_mul j d d'))); (focus (rename_i auxH11 auxH10 _ _ auxH7 _ _ _ _ _ _ _; exact Eq.mpr (congrArg (fun x => j.1 x) (tgt_mul a b)) (Map.dom_mul j e e'))); (focus (rename_i auxH11 auxH10 _ _ auxH7 _ _ _ _ _ _ _; exact Eq.trans (Eq.trans (Map.tgt_arr j (a * b)) (congrArg (fun x => j.5 x) (tgt_mul a b))) (Eq.symm (Map.src_split j (tgt a) (tgt b))))); (focus (rename_i auxH11 auxH10 _ _ auxH7 _ _ _ _ _ _ _; exact Eq.trans (Map.tgt_split j (src a) (src b)) (Eq.symm (Eq.trans (src_mul (Map.arr j a) (Map.arr j b)) (Eq.trans (congrArg (fun x => x * src (Map.arr j b)) (Map.src_arr j a)) (congrArg (fun x => Map.ob j (src a) * x) (Map.src_arr j b)))))))))
  exact F.split_nat (h.dom d) (h.dom e) (h.dom d') (h.dom e')

section
variable [F.FlatImage] (P : Presentation j)
include h

omit [C.Tensor] [D.Tensor] [j.Sym] [F.Sym]

omit [H.Total] in
lemma image_host_flat : (H.slice P.toSlice).host.Flat := by
  rw [H.host_slice, P.host_eq, h.ob _ P.dom]
  exact flat_ob F (h.dom P.dom)

lemma image_mid_flat : (H.slice P.toSlice).mid.Flat :=
  Map.FlatImage.flat_sub (h.dom P.dom) (by
    rw [← h.ob _ P.dom, ← P.host_eq]
    exact (P.valid.map H).i) (P.valid.map H).mono

lemma image_mul_valid [E.RightExact] (Q : Presentation j) :
    (H.slice P.toSlice * H.slice Q.toSlice).Valid :=
  (P.valid.map H).mul_flat (Q.valid.map H) (image_host_flat h P) (image_mid_flat h Q)

end

variable [C.Rectangle] [D.Rectangle] [E.Rectangle] [j.CutSurj] [j.Rect] [F.Rect]

lemma cmp_cut {X Y} (dx : j.Dom X) (dy : j.Dom Y) {A B}
    (ha : A ≤ (j.ob X).full) (hb : B ≤ (j.ob Y).full) :
    (cmp h X Y).map (H.cut (A * B)) = H.cut A * H.cut B := by
  obtain ⟨U,hu,rfl⟩ := Map.CutSurj.cut_surj X dx A ha
  obtain ⟨V,hv,rfl⟩ := Map.CutSurj.cut_surj Y dy B hb
  (focus (rewrite [← Map.Rect.split_cut X Y dx dy U V hu hv, H.cut_mapT, ← map_comp,
    (cmp_spec h dx dy).2.2, h.cut _ (j.dom_mul dx dy), h.cut _ dx, h.cut _ dy]; rotate_left; exact hv; exact hu; (focus (rename_i auxH14 _ _ _ _ _ _ _ _ auxH5 _ _ _ _ _; exact Cut.mul_le_full hu hv)); (focus (rename_i auxH14 auxH13 _ auxH11 auxH10 _ _ _ _ auxH5 _ _ _ _ _; exact Eq.mpr (congrArg (fun x => Map.cut j (U * V) ≤ full x) (Map.src_split j X Y)) (Map.cut_le_full j (Map.dom_mul j dx dy) (Cut.mul_le_full hu hv))))))
  exact Map.Rect.split_cut X Y (h.dom dx) (h.dom dy) U V hu hv

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.GeneratorCoherence
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable {j : C.Map D} [j.PP] [j.Sym]
variable {F : C.Map E} [F.PP] [F.Sym]
variable {H : D.Map E} [H.Total] [H.PP]
variable (h : H.ExtendsAlong j F)

structure Compatible (_h : H.ExtendsAlong j F) (u : E.Arr) (σ : D.Ob → D.Ob → E.Arr) : Prop
    extends Split H σ where
  unit_on : (Arr.On (u)  (H.ob 1)  (1))
  unit_iso : u.Iso
  unit : (Arr.comp (u)  (H.arr j.unit)) = F.unit
  eq (X Y) : j.Dom X → j.Dom Y →
    (Arr.comp (σ (j.ob X) (j.ob Y))  (H.arr (j.split X Y))) = F.split X Y

private structure Path (_h : H.ExtendsAlong j F) (X : C.Ob) (A : D.Ob) (d : D.Arr) (e a : E.Arr) : Prop where
  dom : j.Dom X
  d_on : (Arr.On (d)  (j.ob X)  (A))
  iso : d.Iso
  src : a.src = H.ob A
  tri : (Arr.comp (a)  (H.arr d)) = e

variable {X Y : C.Ob} {A B : D.Ob}

omit [C.Tensor] [D.Tensor] [E.Tensor] [j.Sym] [F.Sym] in
private lemma path_atom (dx : j.Dom X) :
    Path h X (j.ob X) (j.ob X).id (F.ob X).id (H.ob (j.ob X)).id :=
  ⟨dx, on_self _, iso_id _, rfl, by rw [H.arr_idT, comp_id (src_id _), h.ob _ dx]⟩

variable {h}

omit [C.Tensor] [D.Tensor] [E.Tensor] [j.Sym] [F.Sym] in
private lemma Path.unique {d e a b}
    (p : Path h X A d e a) (q : Path h X A d e b) : a = b := by
  have t := (H.arr_on p.d_on).tgt
  exact (H.iso_arrT p.iso).epi.cancel (t.trans p.src.symm) (t.trans q.src.symm)
    (p.tri.trans q.tri.symm)

namespace Compatible

variable {u σ} (k : Compatible h u σ)

include k

omit [H.Total] in
private lemma path_unit : Path h 1 1 j.unit F.unit u :=
  ⟨j.dom_one, j.unit_on, j.iso_unit, k.unit_on.src, k.unit⟩

omit [H.Total] in
private lemma path_pair (dx : j.Dom X) (dy : j.Dom Y) :
    Path h (X*Y) (j.ob X * j.ob Y)
      (j.split X Y) (F.split X Y) (σ (j.ob X) (j.ob Y)) :=
  ⟨j.dom_mul dx dy, j.split_on X Y, j.iso_split dx dy, (k.on ..).src, k.eq X Y dx dy⟩

private lemma mul {d d' e e' a b} (p : Path h X A d e a) (q : Path h Y B d' e' b) :
    Path h (X*Y) (A*B)
      ((Arr.comp (d*d')  (j.split X Y))) ((Arr.comp (e*e')  (F.split X Y))) ((Arr.comp (a*b)  (σ A B))) := by
  have dd := p.d_on.mul q.d_on
  have mid := (j.tgt_split X Y).trans dd.src.symm
  refine ⟨j.dom_mul p.dom q.dom, dd.comp (j.split_on X Y),
    (p.iso.mul q.iso).comp (j.iso_split p.dom q.dom) mid,
    (k.on A B).src, ?_⟩
  rw [H.arr_compT mid, comp_assoc, ← comp_assoc (σ A B), ← k.nat p.d_on q.d_on,
    comp_assoc _ (σ _ _), k.eq X Y p.dom q.dom,
    ← comp_assoc, ← comp_mul_comp ((H.arr_on p.d_on).tgt.trans p.src.symm)
      ((H.arr_on q.d_on).tgt.trans q.src.symm), p.tri, q.tri]

lemma gen_left (dx : j.Dom X) :
    (Arr.comp (u * (H.ob (j.ob X)).id)  (σ 1 (j.ob X))) = (H.ob (j.ob X)).id := by
  have p := path_atom h dx
  have q := k.mul k.path_unit p
  rw [j.split_one_mul dx, F.split_one_mul (h.dom dx), one_mul, one_mul] at q
  exact q.unique p

lemma gen_right (dx : j.Dom X) :
    (Arr.comp ((H.ob (j.ob X)).id * u)  (σ (j.ob X) 1)) = (H.ob (j.ob X)).id := by
  have p := path_atom h dx
  have q := k.mul p k.path_unit
  rw [j.split_mul_one dx, F.split_mul_one (h.dom dx), mul_one, mul_one] at q
  exact q.unique p

lemma gen_assoc {Z} (dx : j.Dom X) (dy : j.Dom Y) (dz : j.Dom Z) :
    (Arr.comp (σ (j.ob X) (j.ob Y) * (H.ob (j.ob Z)).id)  (σ (j.ob X * j.ob Y) (j.ob Z))) =
    (Arr.comp ((H.ob (j.ob X)).id * σ (j.ob Y) (j.ob Z))  (σ (j.ob X) (j.ob Y * j.ob Z))) := by
  have l := k.mul (k.path_pair dx dy) (path_atom h dz)
  have r := k.mul (path_atom h dx) (k.path_pair dy dz)
  rw [j.split_assoc dx dy dz, F.split_assoc (h.dom dx) (h.dom dy) (h.dom dz),
    mul_assoc X, mul_assoc (j.ob X)] at l
  exact l.unique r

lemma gen_swap (dx : j.Dom X) (dy : j.Dom Y) :
    (Arr.comp ((H.ob (j.ob X)).swap (H.ob (j.ob Y)))  (σ (j.ob X) (j.ob Y))) =
      (Arr.comp (σ (j.ob Y) (j.ob X))  (H.arr ((j.ob X).swap (j.ob Y)))) := by
  have on := k.on (j.ob X) (j.ob Y)
  apply (H.iso_arrT (j.iso_split dx dy)).epi.cancel (by (focus (rename_i auxH8 auxH7 auxH6 _ auxH4 _ _ _ _; exact Eq.trans (Eq.trans (Map.tgt_arr H (Map.split j X Y)) (congrArg (fun x => H.5 x) (Map.tgt_split j X Y))) (Eq.symm (Eq.trans (src_comp (swap (Map.ob H (Map.ob j X)) (Map.ob H (Map.ob j Y))) (σ (Map.ob j X) (Map.ob j Y))) (And.left (Iff.mp on_iff on))))))) (by (focus (rename_i auxH8 auxH7 _ _ auxH4 _ _ _ _; exact Eq.trans (Eq.trans (Map.tgt_arr H (Map.split j X Y)) (congrArg (fun x => H.5 x) (Map.tgt_split j X Y))) (Eq.symm (Eq.trans (src_comp (σ (Map.ob j Y) (Map.ob j X)) (Map.arr H (swap (Map.ob j X) (Map.ob j Y)))) (Eq.trans (Map.src_arr H (swap (Map.ob j X) (Map.ob j Y))) (congrArg (fun x => H.5 x) (src_swap (Map.ob j X) (Map.ob j Y)))))))))
  (focus (rewrite [comp_assoc, k.eq _ _ dx dy, comp_assoc, ← H.arr_compT,
    j.split_swap dx dy, H.arr_compT, ← comp_assoc, k.eq _ _ dy dx, h.arr,
    h.ob _ dx, h.ob _ dy]; rotate_left; (focus (rename_i auxH8 auxH7 _ _ auxH4 _ _ _ _; exact Eq.mpr (congrArg (fun x => j.1 x) (src_swap X Y)) (Map.dom_mul j dx dy))); (focus (rename_i auxH8 auxH7 _ _ auxH4 _ _ _ _; exact Eq.mpr (congrArg (fun x => j.1 x) (tgt_swap X Y)) (Map.dom_mul j dy dx))); (focus (rename_i auxH8 auxH7 _ _ auxH4 _ _ _ _; exact Eq.trans (Eq.trans (Map.tgt_arr j (swap X Y)) (congrArg (fun x => j.5 x) (tgt_swap X Y))) (Eq.symm (Map.src_split j Y X)))); (focus (rename_i auxH8 auxH7 _ _ auxH4 _ _ _ _; exact Eq.trans (Map.tgt_split j X Y) (Eq.symm (src_swap (Map.ob j X) (Map.ob j Y)))))))
  exact F.split_swap (h.dom dx) (h.dom dy)

end Compatible

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.LiftSplit
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr Slice

variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable {j : C.Map D} [j.PP] [j.Sym]
variable {F : C.Map E} [F.PP] [F.Sym]
variable {H : D.Map E} [H.Total] [H.PP]
variable (h : H.ExtendsAlong j F)

private def Lift (P Q : Presentation j) (u : E.Arr) : Prop :=
  Over (H.slice (P.toSlice * Q.toSlice)) (H.slice P.toSlice * H.slice Q.toSlice)
    (cmp h P.X Q.X) u

omit [H.Total] in
private lemma Lift.on {h : H.ExtendsAlong j F} {P Q u} (l : Lift h P Q u) :
    (Arr.On (u)  (H.ob (P.obj * Q.obj))  (H.ob P.obj * H.ob Q.obj)) := Over.obj l

private lemma lift_gen {X Y} (dx : j.Dom X) (dy : j.Dom Y) :
    Lift h (.gen dx) (.gen dy) (cmp h X Y) := by
  change Over (H.slice ((j.ob X).whole * (j.ob Y).whole))
    (H.slice (j.ob X).whole * H.slice (j.ob Y).whole) (cmp h X Y) _
  (focus (rewrite [← whole_mul, H.slice_whole, H.slice_whole, H.slice_whole, ← whole_mul]; rotate_left; (focus (rename_i auxH1 _; exact Map.dom_all H (Map.ob j Y))); (focus (rename_i auxH1 _; exact Map.dom_all H (Map.ob j X))); (focus (rename_i auxH7 _ _ _ _ _ auxH1 _; exact Map.dom_all H (Map.ob j X * Map.ob j Y)))))
  exact over_whole (cmp_spec h dx dy).1

variable [D.RightExact] [j.FlatImage]

private lemma natural_induced_pair {P Q R S : Presentation j} {f g : D.Arr}
    (hf : P.Induced R f) (hg : Q.Induced S g)
    {u v} (pu : Lift h P Q u) (pv : Lift h R S v) :
    (Arr.comp (H.arr f * H.arr g)  (u)) = (Arr.comp (v)  (H.arr (f*g))) := by
  obtain ⟨a,ha,t⟩ := hf
  obtain ⟨b,hb,w⟩ := hg
  have e := cmp_nat h (ha.src ▸ P.dom) (ha.tgt ▸ R.dom)
    (hb.src ▸ Q.dom) (hb.tgt ▸ S.dom)
  rw [ha.src, ha.tgt, hb.src, hb.tgt] at e
  unfold Lift at pu pv
  have l := ((t.map H).mul_of_valid (w.map H) pu.tgt pv.tgt).comp pu
  have r := pv.comp ((t.mul_of_valid w (P.mul_valid Q) (R.mul_valid S)).map H)
  rw [e] at l
  exact l.unique r

variable [C.Rectangle] [D.Rectangle] [E.Rectangle]
variable [D.Reg] [E.Reg] [E.RightExact]
variable [j.CutSurj] [j.Rect] [F.Rect] [F.FlatImage]

private lemma has_lift (P Q : Presentation j) :
    ∃ u, Lift h P Q u ∧ u.Iso := by
  have f := cmp_spec h P.dom Q.dom
  have phi : P.hi ≤ (j.ob P.X).full := P.host_eq ▸ P.valid.hi_le
  have qhi : Q.hi ≤ (j.ob Q.X).full := Q.host_eq ▸ Q.valid.hi_le
  have plo : P.lo ≤ (j.ob P.X).full := P.host_eq ▸ P.valid.lo_le
  have qlo : Q.lo ≤ (j.ob Q.X).full := Q.host_eq ▸ Q.valid.lo_le
  have v := P.mul_valid Q
  refine over_iso (v.map H) (image_mul_valid h P Q) ?_ f.2.1 ?_ ?_
  · rw [host_mul, H.host_slice, H.host_slice, H.host_slice, host_mul, P.host_eq, Q.host_eq]
    exact f.1
  · rw [v.lo_map H, P.valid.lo_mul Q.valid, H.cut_sup, map_sup,
      cmp_cut h P.dom Q.dom plo qhi, cmp_cut h P.dom Q.dom phi qlo,
      (P.valid.map H).lo_mul (Q.valid.map H), P.valid.lo_map H, Q.valid.lo_map H,
      P.valid.hi_map H, Q.valid.hi_map H]
  · rw [v.hi_map H, hi_mul, cmp_cut h P.dom Q.dom phi qhi, hi_mul,
      P.valid.hi_map H, Q.valid.hi_map H]

private lemma natural_pair {P Q R S : Presentation j} {f g : D.Arr}
    (hf : (Arr.On (f)  (P.obj)  (R.obj))) (hg : (Arr.On (g)  (Q.obj)  (S.obj)))
    {u v} (pu : Lift h P Q u) (pv : Lift h R S v) :
    (Arr.comp (H.arr f * H.arr g)  (u)) = (Arr.comp (v)  (H.arr (f*g))) := by
  obtain ⟨T,et,l,r⟩ := Presentation.fork hf
  obtain ⟨U,eu,l',r'⟩ := Presentation.fork hg
  obtain ⟨w,pw,_⟩ := has_lift h T U
  have on := pw.on
  rw [et,eu] at on
  have eq := natural_induced_pair h l l' pw pu
  rw [H.arr_idT, H.arr_idT, ← Ob.id_mul, ← Ob.id_mul, H.arr_idT,
    id_comp on.tgt, comp_id pu.on.src] at eq
  exact eq ▸ natural_induced_pair h r r' pw pv

include h in
lemma build_split [j.Spans] :
    ∃ σ, Split H σ ∧ ∀ X Y, j.Dom X → j.Dom Y →
      (Arr.comp (σ (j.ob X) (j.ob Y))  (H.arr (j.split X Y))) = F.split X Y := by
  choose P e using Presentation.exists_obj j
  choose σ l i using fun A B => has_lift h (P A) (P B)
  have on (A B) : (Arr.On (σ A B)  (H.ob (A*B))  (H.ob A * H.ob B)) := by
    have hz := (l A B).on
    rw [e A, e B] at hz
    exact hz
  refine ⟨σ, ⟨on, i, ?_⟩, ?_⟩
  · intro A B C₀ D₀ f g hf hg
    exact natural_pair h (by rw [e,e]; exact hf) (by rw [e,e]; exact hg)
      (l A B) (l C₀ D₀)
  · intro X Y dx dy
    have hp := cmp_spec h dx dy
    have eq := natural_pair h (f := (j.ob X).id) (g := (j.ob Y).id)
      ⟨(e _).symm,rfl⟩ ⟨(e _).symm,rfl⟩ (l (j.ob X) (j.ob Y)) (lift_gen h dx dy)
    rw [H.arr_idT, H.arr_idT, ← Ob.id_mul, ← Ob.id_mul, H.arr_idT,
      id_comp (on _ _).tgt, comp_id hp.1.src] at eq
    rw [eq, hp.2.2]

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.ExtendSym
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr Slice

variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable {j : C.Map D} [j.PP] [j.Sym]
variable {F : C.Map E} [F.PP] [F.Sym]
variable {H : D.Map E} [H.Total] [H.PP]
variable (h : H.ExtendsAlong j F)

namespace Compatible
variable {h} {u σ} (k : Compatible h u σ)
include k

private lemma unit_over : Over (H.slice 1) 1 u u := by
  (focus (rewrite [← whole_one, H.slice_whole, ← whole_one]; rotate_left; (focus (rename_i auxH7 _ _ _ _ _ auxH1 _; exact Map.dom_all H 1))))
  exact over_whole k.unit_on

variable [j.Spans]

lemma left (A) :
    (Arr.comp (u * (H.ob A).id)  (σ 1 A)) = (H.ob A).id := by
  obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
  have v := P.valid.map H
  have t := k.overH valid_one P.valid (by rw [one_mul]; exact P.valid)
  have l := (k.unit_over.mul_of_valid v.over_id t.tgt (by rw [one_mul]; exact v)).comp t
  have eq : (Arr.comp (u * (H.ob P.host).id)  (σ 1 P.host)) = (H.ob P.host).id := by
    rw [P.host_eq]
    exact k.gen_left P.dom
  rw [one_mul, one_mul, host_one, H.host_slice, eq] at l
  exact l.unique v.over_id

lemma right (A) :
    (Arr.comp ((H.ob A).id * u)  (σ A 1)) = (H.ob A).id := by
  obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
  have v := P.valid.map H
  have t := k.overH P.valid valid_one (by rw [mul_one]; exact P.valid)
  have l := (v.over_id.mul_of_valid k.unit_over t.tgt (by rw [mul_one]; exact v)).comp t
  have eq : (Arr.comp ((H.ob P.host).id * u)  (σ P.host 1)) = (H.ob P.host).id := by
    rw [P.host_eq]
    exact k.gen_right P.dom
  rw [mul_one, mul_one, host_one, H.host_slice, eq] at l
  exact l.unique v.over_id

variable [D.RightExact] [j.FlatImage]

lemma swap_eq (A B) :
    (Arr.comp ((H.ob A).swap (H.ob B))  (σ A B)) = (Arr.comp (σ B A)  (H.arr (A.swap B))) := by
  obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
  obtain ⟨Q,rfl⟩ := Presentation.exists_obj j B
  have v := P.mul_valid Q
  have w := Q.mul_valid P
  have lr := k.overH P.valid Q.valid v
  have rl := k.overH Q.valid P.valid w
  have l := ((P.valid.map H).over_swap_of_valid (Q.valid.map H) lr.tgt rl.tgt).comp lr
  have r := rl.comp ((P.valid.over_swap_of_valid Q.valid v w).map H)
  rw [H.host_slice, H.host_slice, P.host_eq, Q.host_eq, k.gen_swap P.dom Q.dom] at l
  rw [P.host_eq, Q.host_eq] at r
  exact l.unique r

lemma assoc [E.RightExact] [F.FlatImage] (A B Z) :
    (Arr.comp (σ A B * (H.ob Z).id)  (σ (A*B) Z)) = (Arr.comp ((H.ob A).id * σ B Z)  (σ A (B*Z))) := by
  obtain ⟨P,rfl⟩ := Presentation.exists_obj j A
  obtain ⟨Q,rfl⟩ := Presentation.exists_obj j B
  obtain ⟨R,rfl⟩ := Presentation.exists_obj j Z
  have v := P.mul_valid Q
  have w := Q.mul_valid R
  have triple := v.mul_flat R.valid (P.host_flat.mul Q.host_flat) R.mid_flat
  have l1 := k.overH v R.valid triple
  have r1 := k.overH P.valid w (by rw [← mul_assoc]; exact triple)
  have l2 := k.overH P.valid Q.valid v
  have r2 := k.overH Q.valid R.valid w
  have valid := l2.tgt.mul_flat (R.valid.map H)
    ((image_host_flat h P).mul (image_host_flat h Q)) (image_mid_flat h R)
  have l := (l2.mul_of_valid (R.valid.map H).over_id l1.tgt valid).comp l1
  have r := ((P.valid.map H).over_id.mul_of_valid r2 r1.tgt
      (by rw [← mul_assoc]; exact valid)).comp r1
  rw [mul_assoc, mul_assoc, host_mul, H.host_slice, P.host_eq, Q.host_eq, R.host_eq,
    k.gen_assoc P.dom Q.dom R.dom] at l
  rw [host_mul, H.host_slice, P.host_eq, Q.host_eq, R.host_eq] at r
  exact l.unique r

end Compatible

include h in
lemma extend_sym [C.Rectangle] [D.Rectangle] [E.Rectangle]
    [D.Reg] [D.RightExact] [E.Reg] [E.RightExact]
    [j.CutSurj] [j.Spans] [j.FlatImage] [F.FlatImage] [j.Rect] [F.Rect] :
    ∃ (_ : H.Sym), H.ExtendsSymAlong j F := by
  obtain ⟨u,on,iso,r⟩ := unit_choice h
  obtain ⟨σ,s,t⟩ := build_split h
  have k : Compatible h u σ := ⟨s,on,iso,r,t⟩
  let sym : H.Sym := {
    dom_one := H.dom_all _
    dom_mul := fun _ _ => H.dom_all _
    unit := u
    split := σ
    unit_on := on
    split_on := s.on
    unit_iso := iso
    split_iso := fun A B _ _ => s.iso A B
    split_one_mul := fun A _ => k.left A
    split_mul_one := fun A _ => k.right A
    split_assoc := fun A B Z _ _ _ => k.assoc A B Z
    natural := fun a b _ _ _ _ => s.nat a.on_self b.on_self
    swap := fun A B _ _ => k.swap_eq A B }
  exact ⟨sym,r,t⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
