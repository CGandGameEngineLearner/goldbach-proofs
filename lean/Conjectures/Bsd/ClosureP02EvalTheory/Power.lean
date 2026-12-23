import Mathlib
import Conjectures.Bsd.ClosureP02EvalTheory.Tensor

/- Algebra of transition images, proved using the rectangle on cuts. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet.Map.Total
open ClosureP02DomChargeSpecAux
namespace EvalReduction.Core
variable {W : Coh} {v : W.Place} {s t : ℝ} {A B X : W.C.Ob} {f : W.C.Arr}

def stepOne (v : W.Place) (s : ℝ) := W.incl (v.line (-s)) 1

theorem step_on (v : W.Place) (s : ℝ) : (stepOne v s).On (v.line (-s)) 1 := by
  unfold stepOne Coh.incl Coh.lift
  split
  · rename_i e
    exact e.lift.choose_spec.1
  · exact ⟨rfl,rfl⟩

theorem step_eta (v : W.Place) (hs : 0 ≤ s) : W.η.arr (stepOne v s) = 1 := by
  unfold stepOne
  rw [(incl_spec (below_tape v hs)).2,(v.isLine _).eta,Tensor.id_one]

theorem in_on (v : W.Place) (s : ℝ) (X : W.C.Ob) :
    (v.incoming s X).On (v.shift (-s) X) X := by
  have a := pair_on (step_on v s) (Arr.on_self X.id)
  rw [Ob.src_id,Ob.tgt_id,one_mul] at a
  exact a

theorem pow_le (v : W.Place) (s : ℝ) (X : W.C.Ob) : v.power s X ≤ X.full :=
  (v.incoming s X).im_le_full.trans (congrArg Ob.full (in_on v s X).tgt).le

theorem power_formula (v : W.Place) (s : ℝ) (X : W.C.Ob) :
    v.power s X = (stepOne v s).im * X.full := by
  change (stepOne v s * X.id).im = _
  rw [tensor_im,Ob.im_id]

theorem map_power (v : W.Place) (s : ℝ) (f : W.C.Arr) :
    f.map (v.power s f.src) = (stepOne v s).im * f.im := by
  rw [power_formula]
  have h := Rectangle.map_mul (f := (1 : W.C.Ob).id) (g := f)
    (U := (stepOne v s).im) (V := f.src.full)
    (show (stepOne v s).im ≤ (1 : W.C.Ob).full by
      exact (stepOne v s).im_le_full.trans (congrArg Ob.full (step_on v s).tgt).le) le_rfl
  rw [Ob.map_id,inf_eq_left.mpr ((stepOne v s).im_le_full.trans
    (congrArg Ob.full (step_on v s).tgt).le),Tensor.id_one,one_mul] at h
  exact h

theorem power_mono_arrow (v : W.Place) (s : ℝ) (f : W.C.Arr) :
    f.map (v.power s f.src) ≤ v.power s f.tgt := by
  rw [map_power,power_formula]
  exact mul_le_mul_cut le_rfl f.im_le_full

theorem killed_mono (a : f.On A B) (m : f.Mono) (k : v.Killed s B) : v.Killed s A := by
  have e := power_mono_arrow v s f
  rw [a.src,a.tgt,k.power] at e
  refine ⟨k.nonneg,bot_unique ?_⟩
  have l : v.power s A ≤ f.src.full := by rw [a.src]; exact pow_le .. 
  exact ((Arr.map_eq_bot_iff l).mp (bot_unique e)).trans m.le

theorem killed_epi (a : f.On A B) (ep : f.Epi) (k : v.Killed s A) : v.Killed s B := by
  have e := map_power v s f
  rw [ep,a.tgt,a.src,k.power,Arr.map_bot] at e
  exact ⟨k.nonneg,(power_formula v s B).trans e.symm⟩

theorem killed_right (k : v.Killed s X) (A : W.C.Ob) : v.Killed s (X*A) := by
  refine ⟨k.nonneg,?_⟩
  rw [power_formula,Rectangle.full_mul,← mul_assoc,← power_formula,k.power,Rectangle.bot_mul]

theorem killed_left (k : v.Killed s X) (A : W.C.Ob) : v.Killed s (A*X) :=
  killed_mono (braid_on A X) (braid_iso _ _).1 (killed_right k A)

theorem killed_tape (v : W.Place) (hs : 0 ≤ s) : v.Killed s (v.tape s) := by
  let p := (1 : W.C.Ob).proj (stepOne v s).im
  have a : p.On 1 (v.tape s) := Ob.proj_on ..
  have e : p.Epi := Ob.epi_proj ..
  have i : (stepOne v s).im ≤ (1 : W.C.Ob).full :=
    (stepOne v s).im_le_full.trans (congrArg Ob.full (step_on v s).tgt).le
  have eq : v.power s 1 = p.ker := by
    rw [power_formula,Rectangle.full_one,mul_one]
    exact (Ob.ker_proj i).symm
  have h := map_power v s p
  rw [e,a.src,a.tgt,eq,Arr.map_ker] at h
  exact ⟨hs,(power_formula ..).trans h.symm⟩

theorem killed_red (v : W.Place) (hs : 0 ≤ s) (X : W.C.Ob) : v.Killed s (v.red s X) :=
  killed_right (killed_tape v hs) X

variable [W.Strict]
theorem eta_mul (X Y : W.C.Ob) : W.η.ob (X*Y) = W.η.ob X * W.η.ob Y := by
  have h : (W.η.split X Y).src = W.η.ob (X*Y) := (W.η.splits.split_on X Y).src
  rw [Sheet.Map.StrictMul.split_id X Y (all _) (all _)] at h
  exact h.symm

theorem eta_tensor (i j : W.C.Arr) : W.η.arr (i*j) = W.η.arr i * W.η.arr j := by
  have e := Sheet.Map.Sym.natural (F := W.η) i j (all _) (all _) (all _) (all _)
  change (W.η.arr i * W.η.arr j).comp (W.η.split i.src j.src) =
    (W.η.split i.tgt j.tgt).comp (W.η.arr (i*j)) at e
  rw [Sheet.Map.StrictMul.split_id _ _ (all _) (all _),
    Sheet.Map.StrictMul.split_id _ _ (all _) (all _),
    Arr.comp_id (by rw [Tensor.src_mul,W.η.src_arr,W.η.src_arr]),
    Arr.id_comp (by rw [W.η.tgt_arr, Tensor.tgt_mul,eta_mul])] at e
  exact e.symm

theorem step_zero (v : W.Place) : stepOne v 0 = 1 := by
  have a := step_on v 0
  rw [neg_zero,v.zero] at a
  have u : W.η.ob 1 = 1 := by simpa only [v.zero] using (v.isLine 0).eta
  rw [← Tensor.id_one]
  exact lift_unique W.bundle_one a ⟨rfl,rfl⟩ (by rw [step_eta v le_rfl,W.η.arr_id (all _),u,Tensor.id_one])

theorem killed_zero (v : W.Place) (X : W.C.Ob) : v.Killed 0 X ↔ X = 0 := by
  have e : v.power 0 X = X.full := by
    rw [power_formula,step_zero,← Tensor.id_one,Ob.im_id,Rectangle.full_one,one_mul]
  exact ⟨fun k => StrictZero.eq_zero X (e.symm.trans k.power),
    fun q => ⟨le_rfl,by rw [e,q,Ob.full_zero]⟩⟩

theorem step_add (v : W.Place) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    stepOne v (s+t) = stepOne v s * stepOne v t := by
  have a := pair_on (step_on v s) (step_on v t)
  rw [← v.add,← neg_add,one_mul] at a
  apply lift_unique W.bundle_one (step_on v _) a
  rw [eta_tensor,step_eta v hs,step_eta v ht,step_eta v (add_nonneg hs ht),one_mul]

theorem pow_add (v : W.Place) (hs : 0 ≤ s) (ht : 0 ≤ t) (X : W.C.Ob) :
    v.power (s+t) X = (stepOne v s).im * v.power t X := by
  rw [power_formula,step_add v hs ht,tensor_im,mul_assoc,power_formula]

theorem killed_later (k : v.Killed s X) (le : s ≤ t) : v.Killed t X := by
  refine ⟨k.nonneg.trans le,?_⟩
  rw [← sub_add_cancel t s,pow_add v (sub_nonneg.mpr le) k.nonneg,k.power,Rectangle.mul_bot]

theorem killed_tail (hs : 0 ≤ s) (ht : 0 ≤ t) (k : v.Killed (t+s) X) :
    v.Killed t (tail v s X) := by
  let i := X.incl (v.power s X)
  have h := map_power v t i
  rw [show i.im = v.power s X from Ob.im_incl (pow_le ..),← pow_add v ht hs,k.power] at h
  have e := (Arr.map_eq_bot_iff (pow_le v t i.src)).mp h
  exact ⟨ht,bot_unique (e.trans (X.mono_incl _).le)⟩

theorem local_tor (h : v.Local X) : W.Tor X := by
  obtain ⟨s,k⟩ := h
  have a := W.η.cut_im (v.incoming s X) (all _) (all _)
  rw [show (v.incoming s X).im = ⊥ from k.power,W.η.cut_bot,Coh.Place.incoming,
    eta_tensor,show W.η.arr (W.incl (v.line (-s)) 1) = 1 from step_eta v k.nonneg,
    one_mul,W.η.arr_id (all _),Ob.im_id] at a
  rw [Coh.Tor,Coh.r,Ob.rk,← a,Cut.len_bot]

theorem killed_sum (a : v.Killed s A) (b : v.Killed s B) : v.Killed s (A.plus B) := by
  have m := map_power v s (A.inl B)
  have n := map_power v s (A.inr B)
  rw [Ob.src_inl,a.power,Arr.map_bot] at m
  rw [Ob.src_inr,b.power,Arr.map_bot] at n
  refine ⟨a.nonneg,?_⟩
  rw [power_formula,← Ob.sup_im_inl_inr,Rectangle.mul_sup,← m,← n,sup_bot_eq]

theorem local_sum (a : v.Local A) (b : v.Local B) : v.Local (A.plus B) := by
  obtain ⟨s,hs⟩ := a
  obtain ⟨t,ht⟩ := b
  exact ⟨max s t,killed_sum (killed_later hs (le_max_left ..)) (killed_later ht (le_max_right ..))⟩

end EvalReduction.Core
