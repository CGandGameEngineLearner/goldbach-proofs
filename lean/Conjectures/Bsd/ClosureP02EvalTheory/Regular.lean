import Mathlib
import Conjectures.Bsd.ClosureP02EvalTheory.Layers

/- Evaluation of regular specialization rectangles by saturation and flatness.
   The inclusion of a subobject stays monic after tensoring by a bundle. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR ClosureP02DomChargeSpecAux
namespace EvalReduction.Core
variable {W : Coh} [W.Strict] {v : W.Place} {A B X Y : W.C.Ob}
  {R : W.G.Cut} {U V : W.C.Cut} {l : W.C.LocLen} {s : ℝ}

theorem map_reduce (v : W.Place) (s : ℝ) (u : U ≤ X.full) :
    (v.reduce s X).map U = (v.tape s).full * U := by
  have e : (1 : W.C.Ob).full ≤ (v.tapeProj s).src.full :=
    (congrArg Ob.full (tape_on v s).src.symm).le
  have a := Rectangle.map_mul (f := v.tapeProj s) (g := X.id) e
    (show U ≤ X.id.src.full from u)
  rw [Arr.map_full (tape_on v s).src,tape_epi,(tape_on v s).tgt,Ob.map_id,inf_eq_left.mpr u,
    Rectangle.full_one,one_mul] at a
  exact a

theorem tape_mul_cut (k : v.Killed s X) (u : U ≤ X.full) :
    (v.tape s).full * U = U := by
  rw [← map_reduce v s u,reduce_id k,Ob.map_id,inf_eq_left.mpr u]

theorem mono_val {f : W.C.Arr} (m : f.Mono) (u : U ≤ f.src.full)
    (h : l.Local f.src.full) : l (f.map U) = l U := by
  have e := l.map f (h.of_le u) u
  rw [m,inf_bot_eq,l.zero,add_zero] at e
  exact e

theorem sat_val (loc : ∀ X : W.C.Ob, l.Local X.full ↔ v.Local X)
    (h : IsState v l.obj) (ha : W.Reg A R) (hx : v.Local X) :
    l (W.sat A R * X.full) = len R * l.obj X := by
  obtain ⟨⟨u,b⟩,r⟩ := sat_spec ha
  have e := cut_quot_tensor l u ((loc _).mpr (localL hx A))
  have z := phi_quot (fun U => len (W.η.cut U)) (rho_map W.η) A (W.sat A R) u
  rw [rho_full,rho_full,r] at z
  rw [h.bundle b hx,h.bundle ha.bundle hx] at e
  linear_combination e - l.obj X * z

theorem sat_cut (loc : ∀ X : W.C.Ob, l.Local X.full ↔ v.Local X)
    (h : IsState v l.obj) (ha : W.Reg A R) (hx : v.Local X) (u : U ≤ X.full) :
    l (W.sat A R * U) = len R * l U := by
  have hl := local_mono (X.incl_on U) (X.mono_incl U) hx
  have k := (sat_spec ha).1.le
  have e := mono_val (l := l) (tensor_flat_left ha.bundle.flat (X.mono_incl U))
    (U := W.sat A R * (X.sub U).full)
    (by rw [Tensor.src_mul,Ob.src_id,Ob.src_incl];exact prod_le k le_rfl)
    (by rw [Tensor.src_mul,Ob.src_id,Ob.src_incl];exact (loc _).mpr (localL hl A))
  rw [Rectangle.map_mul (show W.sat A R ≤ A.id.src.full from k)
      (show (X.sub U).full ≤ (X.incl U).src.full from le_rfl),
    Ob.map_id,inf_eq_left.mpr k,Arr.map_full (X.incl_on U).src,Ob.im_incl u,
    sat_val loc h ha hl] at e
  have a := mono_val (l := l) (X.mono_incl U) le_rfl ((loc _).mpr hl)
  rw [Arr.map_full rfl,Ob.im_incl u] at a
  exact e.trans (congrArg (len R * ·) a.symm)

theorem regular_rect (loc : ∀ X : W.C.Ob, l.Local X.full ↔ v.Local X)
    (h : IsState v l.obj) (hs : 0 ≤ s) (ha : W.Reg A R) (u : U ≤ (v.red s B).full) :
    l (v.spec s A R * U) = l (v.spec s A R) * l U / s := by
  letI := layers v
  have ht := local_tape v hs
  have hb := killed_red v hs B
  have le := (sat_spec ha).1.le
  rw [v.spec_reg hs ha]
  change l ((v.tape s).full * W.sat A R * U) = l ((v.tape s).full * W.sat A R) * l U / s
  rw [mul_assoc,tape_mul_cut (killed_left hb A) (prod_le le u),
    sat_cut loc h ha (killedLocal hb) u,
    swap_val l le le_rfl ((loc _).mpr (localL ht A)),sat_val loc h ha ht,h.tape hs]
  rcases hs.eq_or_lt with z|p
  · subst s
    rw [red_zero v] at u
    rw [bot_unique u,l.zero,mul_zero,mul_zero,zero_div]
  · field_simp

end EvalReduction.Core
