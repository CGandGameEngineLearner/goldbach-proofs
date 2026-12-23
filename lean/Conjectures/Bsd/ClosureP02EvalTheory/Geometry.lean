import Mathlib
import Conjectures.Bsd.ClosureP02EvalTheory.Restriction
import Conjectures.Bsd.ClosureP02EvalTheory.Specialization

/- Regular specialization by the two quotient sequences and the braid.
   The charge product formula is recovered by integration. -/
noncomputable section
open MeasureTheory Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open ClosureP02DomChargeSpecAux
namespace EvalReduction.Core

variable {W : Coh} {v : W.Place} {A B : W.C.Ob} {R : W.G.Cut} {s : ℝ}

theorem regular_le (v : W.Place) (hs : 0 ≤ s) (ha : W.Reg A R) :
    v.spec s A R ≤ (v.red s A).full := by
  rw [v.spec_reg hs ha,Coh.Place.red,Rectangle.full_mul]
  exact mul_le_mul_cut le_rfl (sat_spec ha).1.le

theorem dom_le (hs : 0 ≤ s) (ha : v.Dom A R) : v.spec s A R ≤ (v.red s A).full :=
  ha.ok.elim (fun e => e.spec_le hs ha.toHost) (regular_le v hs)

theorem prod_le {U V : W.C.Cut} (u : U ≤ A.full) (w : V ≤ B.full) :
    U*V ≤ (A*B).full := by
  rw [Rectangle.full_mul]
  exact mul_le_mul_cut u w

theorem swap_val (l : W.C.LocLen) {U V : W.C.Cut} (u : U ≤ A.full) (w : V ≤ B.full)
    (h : l.Local (A*B).full) : l (V*U) = l (U*V) := by
  have src : (A.swap B).src = A*B := (Tensor.braid_on A B).src
  have b := l.map (A.swap B) (h.of_le (prod_le u w)) (by rw [src]; exact prod_le u w)
  rw [Rectangle.map_swap u w,swap_ker,inf_bot_eq,l.zero,add_zero] at b
  exact b

theorem cut_quot_tensor (l : W.C.LocLen) {U : W.C.Cut} (u : U ≤ A.full)
    (h : l.Local (A*B).full) : l (U * B.full) + l.obj (A.quot U * B) = l.obj (A*B) := by
  have z : Exact (A.incl U) (A.proj U) :=
    ⟨(A.tgt_incl _).trans (A.src_proj _).symm,(Ob.im_incl u).trans (Ob.ker_proj u).symm⟩
  have k := (RightExact.exact B z (A.epi_proj U)).eq.symm
  have src : (A.proj U * B.id).src = A*B := by rw [Tensor.src_mul,Ob.src_proj,Ob.src_id]
  have tgt : (A.proj U * B.id).tgt = A.quot U*B := by rw [Tensor.tgt_mul,Ob.tgt_proj,Ob.tgt_id]
  have m : (A.incl U * B.id).im = U * B.full := by
    rw [Arr.im,Tensor.src_mul,Rectangle.full_mul,Rectangle.map_mul le_rfl le_rfl]
    exact congrArg₂ (· * ·) (Ob.im_incl u) (id_im B)
  have a := l.map (A.proj U * B.id) (U := (A.proj U * B.id).src.full)
    (by rw [src];exact h) le_rfl
  rw [inf_eq_right.mpr (Arr.ker_le_full _),k,m,Arr.map_full rfl,RightExact.epi B (A.epi_proj U),
    tgt,src,add_comm] at a
  exact a

variable [Layers v]

theorem reg_value (M : Model v) (x : M.Ω) (hs : 0 ≤ s) (ha : W.Reg A R) :
    M.L x (v.spec s A R) = s * len R := by
  obtain ⟨⟨u,b⟩,r⟩ := sat_spec ha
  have t := local_tape v hs
  have h := (M.local_full x _).mpr (Basics.mulL t A)
  have e := cut_quot_tensor (M.L x) u h
  have z := phi_quot (fun U => len (W.η.cut U)) (rho_map W.η) A (W.sat A R) u
  rw [rho_full,rho_full,r] at z
  rw [M.bundle_mul x b t, M.bundle_mul x ha.bundle t, M.tape x hs] at e
  rw [v.spec_reg hs ha]
  change M.L x ((v.tape s).full * W.sat A R) = _
  rw [swap_val (M.L x) u le_rfl h]
  linear_combination e - s * z

theorem red_zero (v : W.Place) [Layers v] (B : W.C.Ob) : (v.red 0 B).full = ⊥ := by
  rw [(Layers.kZero (v := v)).mp (Layers.kRed le_rfl B), Ob.full_zero]

theorem red_local (v : W.Place) [Layers v] (hs : 0 ≤ s) (X : W.C.Ob) :
    v.Local (v.red s X) := killedLocal (Layers.kRed hs X)

theorem geometry (M : Model v) : Geometry v where
  redZero := red_zero v
  localRed hs _ := red_local v hs _
  localSquare hs _ := Basics.mulR (red_local v hs _) _
  leSq hs h := prod_le (dom_le hs h) (dom_le hs h)
  ordinary := by
    intro s A R hs ha
    have h : v.Dom A R := ⟨ha.toHost,Or.inr ha⟩
    refine ⟨regular_le v hs ha,main_reg v A R s hs ha,?_⟩
    intro B U b u
    have e (x : M.Ω) : M.L x (v.spec s A R * U) = len R * M.L x U := by
      rw [M.rect x hs h b u,reg_value M x hs ha]
      rcases hs.eq_or_lt with z|p
      · subst s
        rw [red_zero v] at u
        rw [bot_unique u,(M.L x).zero,mul_zero,mul_zero,zero_div]
      · field_simp
    have a := M.average (Basics.mulR (red_local v hs A) (v.red s B)) (prod_le (dom_le hs h) u)
    simp_rw [e] at a
    rw [integral_const_mul,M.average (red_local v hs B) u,← mul_div_assoc] at a
    exact (div_left_inj' v.pos.ne').mp a.symm

end EvalReduction.Core
