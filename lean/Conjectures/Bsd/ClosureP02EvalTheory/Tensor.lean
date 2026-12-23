import Mathlib
import Conjectures.Bsd.ClosureP02EvalTheory.Refinement

/- Tensor images, kernels and transport of short exact sequences.
   Derived directly from the verified sheet operations. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core
variable {C : Sheet} [C.Tensor] {A B X Y : C.Ob} {i p f g : C.Arr}

theorem pair_on (a : f.On A B) (b : g.On X Y) : (f*g).On (A*X) (B*Y) :=
  ⟨by rw [Tensor.src_mul,a.src,b.src],by rw [Tensor.tgt_mul,a.tgt,b.tgt]⟩

theorem braid_on (X Y : C.Ob) : (X.swap Y).On (X*Y) (Y*X) := Tensor.braid_on X Y

theorem braid_iso (X Y : C.Ob) : (X.swap Y).Iso := by
  have a : (Y.swap X).comp (X.swap Y) = (X*Y).id := Tensor.braid_braid Y X
  have b : (X.swap Y).comp (Y.swap X) = (Y*X).id := Tensor.braid_braid X Y
  exact ⟨Arr.mono_of_left_inv (g := Y.swap X) (by rw [a,(braid_on X Y).src]),
    Arr.epi_of_right_inv (g := Y.swap X) (by rw [b,(braid_on X Y).tgt])⟩

theorem mul_comp_right (e : f.tgt = g.src) (X : C.Ob) :
    (g.comp f)*X.id = (g*X.id).comp (f*X.id) := by
  have a := Tensor.comp_mul_comp (h := X.id) (k := X.id) e rfl
  rwa [Arr.comp_id (show X.id.src = X from rfl)] at a

theorem mul_comp_left (e : f.tgt = g.src) (X : C.Ob) :
    X.id*(g.comp f) = (X.id*g).comp (X.id*f) := by
  have a := Tensor.comp_mul_comp (f := X.id) (g := X.id) rfl e
  rwa [Arr.comp_id (show X.id.src = X from rfl)] at a

theorem tensor_factor (f g : C.Arr) :
    f*g = (f*g.tgt.id).comp (f.src.id*g) := by
  rw [← Tensor.comp_mul_comp (show f.src.id.tgt = f.src from rfl)
    (show g.tgt = g.tgt.id.src from rfl),Arr.comp_id rfl,Arr.id_comp rfl]

theorem tensor_factor' (f g : C.Arr) :
    f*g = (f.tgt.id*g).comp (f*g.src.id) := by
  rw [← Tensor.comp_mul_comp (show f.tgt = f.tgt.id.src from rfl)
    (show g.src.id.tgt = g.src from rfl),Arr.id_comp rfl,Arr.comp_id rfl]

theorem swap_kernel (f g : C.Arr) :
    (f.src.swap g.src).map (f*g).ker = (g*f).ker := by
  have n : (f.tgt.swap g.tgt).comp (f*g) = (g*f).comp (f.src.swap g.src) :=
    Tensor.braid_nat f g
  have k := (braid_iso f.tgt g.tgt).1.ker_comp
    ((Tensor.tgt_mul f g).trans (braid_on _ _).src.symm)
  rw [n,Arr.ker_comp ((braid_on _ _).tgt.trans (Tensor.src_mul g f).symm)] at k
  rw [← k]
  apply (braid_iso _ _).2.map_comap
  rw [(braid_on _ _).tgt,← Tensor.src_mul]
  exact Arr.ker_le_full _

variable [C.Rectangle]
theorem tensor_im (f g : C.Arr) : (f*g).im = f.im * g.im := by
  rw [Arr.im,Tensor.src_mul,Rectangle.full_mul,Rectangle.map_mul le_rfl le_rfl]
  rfl

theorem tensor_epi (a : f.Epi) (b : g.Epi) : (f*g).Epi := by
  rw [Arr.Epi,tensor_im,a,b,Tensor.tgt_mul,Rectangle.full_mul]

theorem tensor_iso_right [C.Ab] (a : f.Iso) (X : C.Ob) : (f*X.id).Iso := by
  obtain ⟨g,hg,e,_,_⟩ := factor_mono (f := f.tgt.id) a.1 rfl (by rw [Ob.im_id,a.2])
  have e' : g.comp f = f.src.id := by
    apply a.1.cancel (by rw [Arr.tgt_comp,hg.tgt]) rfl
    rw [← Arr.comp_assoc,e,Arr.id_comp rfl,Arr.comp_id rfl]
  refine ⟨Arr.mono_of_left_inv (g := g*X.id) ?_,tensor_epi a.2 X.epi_id⟩
  rw [← mul_comp_right hg.src.symm,e',Tensor.src_mul,Ob.src_id,Tensor.id_mul]

theorem tensor_iso_left [C.Ab] (a : f.Iso) (X : C.Ob) : (X.id*f).Iso := by
  refine ⟨?_,tensor_epi X.epi_id a.2⟩
  change (X.id*f).ker = ⊥
  rw [← swap_kernel,(tensor_iso_right a X).1,Arr.map_bot]

theorem tensor_flat (a : X.Flat) (m : i.Mono) : (i*X.id).Mono := by
  have e : Exact (i.src.zero i.src) i := ⟨rfl,by rw [Ob.im_zero,m]⟩
  exact (a e).eq.symm.trans (by rw [tensor_im, Ob.im_zero,Rectangle.bot_mul])

theorem tensor_flat_left (a : X.Flat) (m : i.Mono) : (X.id*i).Mono := by
  rw [Arr.Mono,← swap_kernel,tensor_flat a m,Arr.map_bot]

theorem tensor_seq_r [C.RightExact] (a : X.Flat) (s : ShortExact i p) :
    ShortExact (i*X.id) (p*X.id) :=
  ⟨a s.toExact,tensor_flat a s.mono,tensor_epi s.epi X.epi_id⟩

theorem tensor_seq_l [C.RightExact] (a : X.Flat) (s : ShortExact i p) :
    ShortExact (X.id*i) (X.id*p) := by
  refine ⟨⟨by rw [Tensor.tgt_mul,Tensor.src_mul,s.mid,Ob.tgt_id,Ob.src_id],?_⟩,
    tensor_flat_left a s.mono,tensor_epi X.epi_id s.epi⟩
  rw [← swap_kernel,← (a s.toExact).eq,tensor_im,tensor_im,Ob.im_id,Ob.src_id,
    Rectangle.map_swap (by rw [← s.mid];exact i.im_le_full) le_rfl]

variable [C.Ab] [C.RightExact]
theorem ker_tensor_r (e : p.Epi) (X : C.Ob) : (p*X.id).ker = p.ker * X.full := by
  have z : Exact (p.src.incl p.ker) p := ⟨p.src.tgt_incl _,Ob.im_incl p.ker_le_full⟩
  rw [← (RightExact.exact X z e).eq,tensor_im,Ob.im_incl p.ker_le_full,Ob.im_id]

theorem ker_tensor_l (e : p.Epi) (X : C.Ob) : (X.id*p).ker = X.full * p.ker := by
  rw [← swap_kernel,ker_tensor_r e,Ob.src_id,Rectangle.map_swap p.ker_le_full le_rfl]

end EvalReduction.Core
