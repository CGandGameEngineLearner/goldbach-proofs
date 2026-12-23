import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04b

import Conjectures.Bsd.ClosureP02EvalTheory.Regular

/- Multiplicativity of specialization. Adapted from openai/math,
   Copyright OpenAI contributors, Apache License 2.0,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/BSD/RADCOM/C03/Loc/Spec/Basic.lean,
   C03/Coh/Tensor.lean and C03/Loc/Reduction.lean.
   Here saturation is detected by two kernels, and right reduction
   is handled by strict comparison on the already reduced object. -/
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open EvalReduction.Core Sheet.Map.Total
namespace P02Product
variable {W : Coh} [W.Strict] {A B : W.C.Ob} {U V Z : W.C.Cut}

theorem detected {f : W.C.Arr} (b : W.Bundle f.tgt) (z : Z ≤ f.src.full)
    (e : W.η.cut Z ≤ W.η.cut f.ker) : Z ≤ f.ker := by
  apply (Arr.map_eq_bot_iff z).mp
  apply (W.bundle_iff _).mp b (f.map_le_full _)
  rw [W.η.cut_map f Z (all _) (all _) z]
  apply bot_unique
  apply ((W.η.arr f).map_mono e).trans
  rw [← W.η.cut_map f f.ker (all _) (all _) f.ker_le_full, Arr.map_ker, W.η.cut_bot]

theorem exchange (u : U ≤ A.full) (b : W.Saturated B V) :
    U * B.full ⊓ A.full * V = U * V := by
  let i := A.incl U
  let q := B.proj V
  have p : (i * B.id).tgt = (A.id * q).src := by
    rw [Tensor.tgt_mul,Tensor.src_mul,Ob.tgt_id,Ob.src_id]
    exact congrArg₂ (· * ·) (Ob.tgt_incl A U) (Ob.src_proj B V).symm
  have c : (A.id * q).comp (i * B.id) = (i * q.tgt.id).comp (i.src.id * q) := by
    rw [← tensor_factor i q,tensor_factor' i q]
    simp only [i,q,Ob.tgt_incl,Ob.src_proj]
  have m : (i * q.tgt.id).Mono := tensor_flat b.bundle.flat (A.mono_incl U)
  have l : (i.src.id * q).tgt = (i * q.tgt.id).src := by
    rw [Tensor.tgt_mul,Tensor.src_mul,Ob.tgt_id,Ob.src_id]
  have d := (i * B.id).map_comap (A.id * q).ker
  have e : (i * B.id).im = U * B.full := by rw [tensor_im,Ob.im_id,show i.im = U from Ob.im_incl u]
  have k : q.ker = V := Ob.ker_proj b.le
  have ep : q.Epi := B.epi_proj V
  rw [← Arr.ker_comp p,c,m.ker_comp l,ker_tensor_l ep,k,
    Rectangle.map_mul (show i.src.full ≤ i.src.full from le_rfl)
      (show V ≤ B.id.src.full from b.le), Arr.map_full rfl,
    show i.im = U from Ob.im_incl u,Ob.map_id,inf_eq_left.mpr b.le,e,
    ker_tensor_l ep,k] at d
  exact d.symm

theorem product_sat {X Y : W.G.Cut} (r : W.Reg A X) (s : W.Reg B Y) :
    W.Reg (A * B) (X * Y) ∧ W.sat (A * B) (X * Y) = W.sat A X * W.sat B Y := by
  obtain ⟨a,ea⟩ := ClosureP02DomChargeSpecAux.sat_spec r
  obtain ⟨b,eb⟩ := ClosureP02DomChargeSpecAux.sat_spec s
  let U := W.sat A X
  let V := W.sat B Y
  have d : U * V ≤ (A * B).full := prod_le a.le b.le
  have e : W.η.cut (U * V) = X * Y := by
    rw [← ea,← eb]
    have t := W.η.cut_im (A.incl U * B.incl V) (all _) (all _)
    rw [tensor_im,eta_tensor,tensor_im,← W.η.cut_im _ (all _) (all _),
      ← W.η.cut_im _ (all _) (all _),Ob.im_incl a.le,Ob.im_incl b.le] at t
    exact t
  have h : W.Reg (A * B) (X * Y) :=
    ⟨⟨r.bundle.mul s.bundle, e ▸ W.η.cut_le_full (all _) _ d⟩, U * V,d,e⟩
  refine ⟨h,?_⟩
  obtain ⟨w,ew⟩ := ClosureP02DomChargeSpecAux.sat_spec h
  apply le_antisymm
  · have eq : U * V = (A.proj U * B.id).ker ⊓ (A.id * B.proj V).ker := by
      rw [ker_tensor_r (A.epi_proj U),ker_tensor_l (B.epi_proj V),
        Ob.ker_proj a.le,Ob.ker_proj b.le,exchange a.le b]
    rw [eq]
    apply le_inf
    · apply detected (W := W)
      · rw [Tensor.tgt_mul,Ob.tgt_proj,Ob.tgt_id]
        exact a.bundle.mul s.bundle
      · rw [Tensor.src_mul,Ob.src_proj,Ob.src_id]
        exact w.le
      · rw [ew,← e,eq]
        exact W.η.cut_mono inf_le_left
    · apply detected (W := W)
      · rw [Tensor.tgt_mul,Ob.tgt_proj,Ob.tgt_id]
        exact r.bundle.mul b.bundle
      · rw [Tensor.src_mul,Ob.src_proj,Ob.src_id]
        exact w.le
      · rw [ew,← e,eq]
        exact W.η.cut_mono inf_le_right
  · have m := detected (W := W) (f := (A * B).proj (W.sat (A * B) (X * Y)))
      w.bundle (Z := U * V) (by rw [Ob.src_proj]; exact d)
      (by rw [Ob.ker_proj w.le,ew,e])
    rwa [Ob.ker_proj w.le] at m

theorem right_unit {v : W.Place} {h : ℝ} (k : v.Killed h A) (u : U ≤ A.full) :
    U * (v.tape h).full = U := by
  let f := A.id * v.tapeProj h
  have a : f.On A (A * v.tape h) := by
    have e := pair_on (Arr.on_self A.id) (tape_on v h)
    rwa [Ob.src_id,Ob.tgt_id,mul_one] at e
  have i : f.Iso := by
    refine ⟨?_,tensor_epi A.epi_id (tape_epi v h)⟩
    change (A.id * v.tapeProj h).ker = ⊥
    rw [← swap_kernel,show v.tapeProj h * A.id = A.id from reduce_id k,Ob.ker_id,Arr.map_bot]
  have t := killed_left (killed_tape v k.nonneg) A
  have ef : f = A.id := by
    suffices f = f.src.id by rwa [a.src] at this
    apply Coh.Strict.compare (W := W) i (tor_iso_eta a (killedLocal k) (killedLocal t))
    rw [a.src,a.tgt]
    intro nb
    have pos : 0 < h := k.nonneg.lt_of_ne (by
      intro e
      subst h
      apply nb
      rw [(killed_zero v A).mp k,W.bundle_iff,Ob.full_zero]
      exact fun _ l _ => bot_unique l)
    have n : ¬ W.Bundle (A * v.tape h) := by
      intro b
      have q := bundle_tor_zero (killedLocal t) b
      have ep : f.im = f.tgt.full := i.2
      rw [a.tgt,q,Ob.full_zero] at ep
      have d := (Arr.map_eq_bot_iff (f := f) le_rfl).mp ep
      have z : A.full = ⊥ := by rw [← a.src]; exact bot_unique (d.trans i.1.le)
      exact nb ((W.bundle_iff A).mpr fun _ l _ => bot_unique (l.trans z.le))
    change f.comp (W.roof A) = W.roof (A * v.tape h)
    have roof : W.roof (A * v.tape h) = W.roof A * W.roof (v.tape h) :=
      Coh.Strict.roof_mul n
    rw [roof,roof_tape v pos,tensor_factor' (W.roof A) (v.tapeProj h),
      show (W.roof A).tgt = A from Coh.Strict.roof_tgt A,
      (tape_on v h).src,Tensor.id_one,mul_one]
  have d := Rectangle.map_mul (f := A.id) (g := v.tapeProj h)
    (show U ≤ A.id.src.full from u)
    (show (1 : W.C.Ob).full ≤ (v.tapeProj h).src.full by rw [(tape_on v h).src])
  rw [Arr.map_full (tape_on v h).src,tape_epi,(tape_on v h).tgt,Rectangle.full_one,mul_one,
    show A.id * v.tapeProj h = A.id from ef,Ob.map_id,inf_eq_left.mpr u] at d
  exact d.symm

end P02Product

theorem Conjectures.Bsd.ClosureP02DomSpecMul : (∀ (W : Conjectures.Bsd.SeedC03.Coh) [W.Strict] (v : W.Place) (A B : W.C.Ob) (X Y : W.G.Cut) (h : ℝ), v.Dom A X → v.Dom B Y → 0 ≤ h → v.spec h (A * B) (X * Y) = v.spec h A X * v.spec h B Y) := by
  intro W inst v A B X Y h a b p
  by_cases ext : v.Extended
  · exact ext.spec_mul p a.toHost b.toHost
  have r := a.ok.resolve_left ext
  have s := b.ok.resolve_left ext
  obtain ⟨t,e⟩ := P02Product.product_sat r s
  rw [v.spec_reg p t,v.spec_reg p r,v.spec_reg p s,e]
  change (v.tape h).full * (W.sat A X * W.sat B Y) =
    (v.tape h).full * W.sat A X * ((v.tape h).full * W.sat B Y)
  have u : (v.tape h).full * W.sat A X ≤ (v.red h A).full :=
    prod_le le_rfl (ClosureP02DomChargeSpecAux.sat_spec r).1.le
  rw [← mul_assoc,← mul_assoc,P02Product.right_unit (killed_red v p A) u]
