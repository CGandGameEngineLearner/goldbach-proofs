import Mathlib.Algebra.Group.Ext
import Conjectures.Bsd.ClosureRadcomStrongBuildTheory.Step3

-- Adapted from OpenAI math RADCOM under Apache 2.0, revised for SeedC03 and version 4.36.
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
-- Cat.Tensor.Plus
section
namespace Conjectures.Bsd.SeedC03.Sheet.Ob
open Arr Cut

variable {C : Sheet} [C.Tensor]
  {X Y Z : C.Ob} {f g : C.Arr}
  {U V W : C.Cut}

section
variable (X Y Z : C.Ob)

@[simp] theorem src_plusMul : (plusMul X Y Z).src = ((HasPlus.plus (X)  (Y))) * Z := by simp [plusMul]
@[simp] theorem tgt_plusMul : (plusMul X Y Z).tgt = (HasPlus.plus (X * Z)  (Y * Z)) := by simp [plusMul]

theorem plusMul_on : (Arr.On (plusMul X Y Z)  (((HasPlus.plus (X)  (Y))) * Z)  ((HasPlus.plus (X * Z)  (Y * Z)))) := by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨src_plusMul X Y Z, tgt_plusMul X Y Z⟩))

@[simp] theorem fst_plusMul :
    (Arr.comp ((X * Z).fst (Y * Z))  (plusMul X Y Z)) = X.fst Y * Z.id := by
  (focus (rewrite [plusMul, fst_comp_pair]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (tgt_mul (fst X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_fst X Y)) (congrArg (fun x => X * x) (tgt_id Z))))); (focus (rename_i auxH0; exact Eq.trans (tgt_mul (snd X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_snd X Y)) (congrArg (fun x => Y * x) (tgt_id Z))))); with_reducible rfl))

@[simp] theorem snd_plusMul :
    (Arr.comp ((X * Z).snd (Y * Z))  (plusMul X Y Z)) = X.snd Y * Z.id := by
  (focus (rewrite [plusMul, snd_comp_pair]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (tgt_mul (fst X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_fst X Y)) (congrArg (fun x => X * x) (tgt_id Z))))); (focus (rename_i auxH0; exact Eq.trans (tgt_mul (snd X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_snd X Y)) (congrArg (fun x => Y * x) (tgt_id Z))))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (fst X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_fst X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (snd X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_snd X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))))); with_reducible rfl))

@[simp] theorem plusMul_inl :
    (Arr.comp (plusMul X Y Z)  (X.inl Y * Z.id)) = (X * Z).inl (Y * Z) := by
  (focus (rewrite [plusMul, pair_comp, ← comp_mul_id, ← comp_mul_id,
       fst_inl, snd_inl, zero_mul_arr, ← id_mul, pair_zero_right]; rotate_left; exact Eq.trans (tgt_inl X Y) (Eq.symm (src_snd X Y)); exact Eq.trans (tgt_inl X Y) (Eq.symm (src_fst X Y)); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (fst X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_fst X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (snd X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_snd X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))))))))
  simp; exact comp_id rfl

@[simp] theorem plusMul_inr :
    (Arr.comp (plusMul X Y Z)  (X.inr Y * Z.id)) = (X * Z).inr (Y * Z) := by
  (focus (rewrite [plusMul, pair_comp, ← comp_mul_id, ← comp_mul_id,
       fst_inr, snd_inr, zero_mul_arr, ← id_mul, pair_zero_left]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (src_id (Y * Z)) (Eq.symm (congrArg (fun x => Y * x) (src_id Z))))); exact Eq.trans (tgt_inr X Y) (Eq.symm (src_snd X Y)); exact Eq.trans (tgt_inr X Y) (Eq.symm (src_fst X Y)); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (fst X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_fst X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (snd X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_snd X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))))))))
  simp; exact comp_id rfl

end

section
variable (Z X Y : C.Ob)

@[simp] theorem src_mulPlus : (mulPlus Z X Y).src = Z * ((HasPlus.plus (X)  (Y))) := by simp [mulPlus]
@[simp] theorem tgt_mulPlus : (mulPlus Z X Y).tgt = (HasPlus.plus (Z * X)  (Z * Y)) := by simp [mulPlus]

theorem mulPlus_on : (Arr.On (mulPlus Z X Y)  (Z * ((HasPlus.plus (X)  (Y))))  ((HasPlus.plus (Z * X)  (Z * Y)))) := by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨src_mulPlus Z X Y, tgt_mulPlus Z X Y⟩))

@[simp] theorem fst_mulPlus :
    (Arr.comp ((Z * X).fst (Z * Y))  (mulPlus Z X Y)) = Z.id * X.fst Y := by
  (focus (rewrite [mulPlus, fst_comp_pair]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (tgt_mul (id Z) (fst X Y)) (Eq.trans (congrArg (fun x => x * tgt (fst X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_fst X Y))))); (focus (rename_i auxH0; exact Eq.trans (tgt_mul (id Z) (snd X Y)) (Eq.trans (congrArg (fun x => x * tgt (snd X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_snd X Y))))); with_reducible rfl))

@[simp] theorem snd_mulPlus :
    (Arr.comp ((Z * X).snd (Z * Y))  (mulPlus Z X Y)) = Z.id * X.snd Y := by
  (focus (rewrite [mulPlus, snd_comp_pair]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (tgt_mul (id Z) (fst X Y)) (Eq.trans (congrArg (fun x => x * tgt (fst X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_fst X Y))))); (focus (rename_i auxH0; exact Eq.trans (tgt_mul (id Z) (snd X Y)) (Eq.trans (congrArg (fun x => x * tgt (snd X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_snd X Y))))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (id Z) (fst X Y)) (Eq.trans (congrArg (fun x => x * src (fst X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_fst X Y)))) (Eq.symm (Eq.trans (src_mul (id Z) (snd X Y)) (Eq.trans (congrArg (fun x => x * src (snd X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_snd X Y))))))); with_reducible rfl))

@[simp] theorem mulPlus_inl :
    (Arr.comp (mulPlus Z X Y)  (Z.id * X.inl Y)) = (Z * X).inl (Z * Y) := by
  (focus (rewrite [mulPlus, pair_comp, ← id_mul_comp, ← id_mul_comp,
       fst_inl, snd_inl, mul_zero_arr, ← id_mul, pair_zero_right]; rotate_left; exact Eq.trans (tgt_inl X Y) (Eq.symm (src_snd X Y)); exact Eq.trans (tgt_inl X Y) (Eq.symm (src_fst X Y)); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (id Z) (fst X Y)) (Eq.trans (congrArg (fun x => x * src (fst X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_fst X Y)))) (Eq.symm (Eq.trans (src_mul (id Z) (snd X Y)) (Eq.trans (congrArg (fun x => x * src (snd X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_snd X Y)))))))))
  simp; exact comp_id rfl

@[simp] theorem mulPlus_inr :
    (Arr.comp (mulPlus Z X Y)  (Z.id * X.inr Y)) = (Z * X).inr (Z * Y) := by
  (focus (rewrite [mulPlus, pair_comp, ← id_mul_comp, ← id_mul_comp,
       fst_inr, snd_inr, mul_zero_arr, ← id_mul, pair_zero_left]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (src_id (Z * Y)) (Eq.symm (congrArg (fun x => x * Y) (src_id Z))))); exact Eq.trans (tgt_inr X Y) (Eq.symm (src_snd X Y)); exact Eq.trans (tgt_inr X Y) (Eq.symm (src_fst X Y)); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (id Z) (fst X Y)) (Eq.trans (congrArg (fun x => x * src (fst X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_fst X Y)))) (Eq.symm (Eq.trans (src_mul (id Z) (snd X Y)) (Eq.trans (congrArg (fun x => x * src (snd X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_snd X Y)))))))))
  simp; exact comp_id rfl

end

section
variable (X Y Z : C.Ob)

theorem plusMul_copair :
    (Arr.comp (plusMul X Y Z)  ((X.inl Y * Z.id).copair (X.inr Y * Z.id))) =
      ((HasPlus.plus (X * Z)  (Y * Z))).id := by
  (focus (rewrite [comp_copair, plusMul_inl, plusMul_inr, copair_inl_inr]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (inl X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_inl X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (tgt_id Z)))) (Eq.symm (Eq.trans (tgt_mul (inr X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_inr X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (tgt_id Z))))))); with_reducible rfl))

theorem copair_plusMul :
    (Arr.comp ((X.inl Y * Z.id).copair (X.inr Y * Z.id))  (plusMul X Y Z)) =
      (((HasPlus.plus (X)  (Y))) * Z).id := by
  (focus (rewrite [plusMul, copair_pair, ← comp_mul_id, ← comp_mul_id,
       ← add_mul_arr, inl_fst_add_inr_snd, ← id_mul]; rotate_left; exact Iff.mpr par_iff ⟨Eq.trans (Eq.trans (src_comp (inl X Y) (fst X Y)) (src_fst X Y)) (Eq.symm (Eq.trans (src_comp (inr X Y) (snd X Y)) (src_snd X Y))), Eq.trans (Eq.trans (tgt_comp (inl X Y) (fst X Y)) (tgt_inl X Y)) (Eq.symm (Eq.trans (tgt_comp (inr X Y) (snd X Y)) (tgt_inr X Y)))⟩; exact Eq.trans (tgt_snd X Y) (Eq.symm (src_inr X Y)); exact Eq.trans (tgt_fst X Y) (Eq.symm (src_inl X Y)); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (fst X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_fst X Y)) (congrArg (fun x => X * x) (tgt_id Z)))) (Eq.symm (Eq.trans (src_mul (inl X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_inl X Y)) (congrArg (fun x => X * x) (src_id Z))))))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (snd X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_snd X Y)) (congrArg (fun x => Y * x) (tgt_id Z)))) (Eq.symm (Eq.trans (src_mul (inr X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_inr X Y)) (congrArg (fun x => Y * x) (src_id Z))))))); with_reducible rfl))

@[simp] theorem mono_plusMul : (plusMul X Y Z).Mono :=
  mono_of_left_inv ((copair_plusMul ..).trans (by rw [src_plusMul]))

@[simp] theorem epi_plusMul : (plusMul X Y Z).Epi :=
  epi_of_right_inv ((plusMul_copair ..).trans (by rw [tgt_plusMul]))

@[simp] theorem iso_plusMul : (plusMul X Y Z).Iso :=
  ⟨mono_plusMul .., epi_plusMul ..⟩

theorem inv_plusMul :
    (plusMul X Y Z).inv = (X.inl Y * Z.id).copair (X.inr Y * Z.id) :=
  (iso_plusMul ..).inv_eq_of_right (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_copair (inl X Y * id Z) (inr X Y * id Z)) (Eq.trans (tgt_mul (inl X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_inl X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (tgt_id Z))))) (Eq.symm (src_plusMul X Y Z))))) (by rw [plusMul_copair, tgt_plusMul])

end

section
variable (Z X Y : C.Ob)

theorem mulPlus_copair :
    (Arr.comp (mulPlus Z X Y)  ((Z.id * X.inl Y).copair (Z.id * X.inr Y))) =
      ((HasPlus.plus (Z * X)  (Z * Y))).id := by
  (focus (rewrite [comp_copair, mulPlus_inl, mulPlus_inr, copair_inl_inr]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (id Z) (inl X Y)) (Eq.trans (congrArg (fun x => x * tgt (inl X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_inl X Y)))) (Eq.symm (Eq.trans (tgt_mul (id Z) (inr X Y)) (Eq.trans (congrArg (fun x => x * tgt (inr X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_inr X Y))))))); with_reducible rfl))

theorem copair_mulPlus :
    (Arr.comp ((Z.id * X.inl Y).copair (Z.id * X.inr Y))  (mulPlus Z X Y)) =
      (Z * ((HasPlus.plus (X)  (Y)))).id := by
  (focus (rewrite [mulPlus, copair_pair, ← id_mul_comp, ← id_mul_comp,
       ← mul_add_arr, inl_fst_add_inr_snd, ← id_mul]; rotate_left; exact Iff.mpr par_iff ⟨Eq.trans (Eq.trans (src_comp (inl X Y) (fst X Y)) (src_fst X Y)) (Eq.symm (Eq.trans (src_comp (inr X Y) (snd X Y)) (src_snd X Y))), Eq.trans (Eq.trans (tgt_comp (inl X Y) (fst X Y)) (tgt_inl X Y)) (Eq.symm (Eq.trans (tgt_comp (inr X Y) (snd X Y)) (tgt_inr X Y)))⟩; exact Eq.trans (tgt_snd X Y) (Eq.symm (src_inr X Y)); exact Eq.trans (tgt_fst X Y) (Eq.symm (src_inl X Y)); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (id Z) (fst X Y)) (Eq.trans (congrArg (fun x => x * tgt (fst X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_fst X Y)))) (Eq.symm (Eq.trans (src_mul (id Z) (inl X Y)) (Eq.trans (congrArg (fun x => x * src (inl X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_inl X Y))))))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (id Z) (snd X Y)) (Eq.trans (congrArg (fun x => x * tgt (snd X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_snd X Y)))) (Eq.symm (Eq.trans (src_mul (id Z) (inr X Y)) (Eq.trans (congrArg (fun x => x * src (inr X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_inr X Y))))))); with_reducible rfl))

@[simp] theorem mono_mulPlus : (mulPlus Z X Y).Mono :=
  mono_of_left_inv ((copair_mulPlus ..).trans (by rw [src_mulPlus]))

@[simp] theorem epi_mulPlus : (mulPlus Z X Y).Epi :=
  epi_of_right_inv ((mulPlus_copair ..).trans (by rw [tgt_mulPlus]))

@[simp] theorem iso_mulPlus : (mulPlus Z X Y).Iso :=
  ⟨mono_mulPlus .., epi_mulPlus ..⟩

theorem inv_mulPlus :
    (mulPlus Z X Y).inv = (Z.id * X.inl Y).copair (Z.id * X.inr Y) :=
  (iso_mulPlus ..).inv_eq_of_right (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_copair (id Z * inl X Y) (id Z * inr X Y)) (Eq.trans (tgt_mul (id Z) (inl X Y)) (Eq.trans (congrArg (fun x => x * tgt (inl X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_inl X Y))))) (Eq.symm (src_mulPlus Z X Y))))) (by rw [mulPlus_copair, tgt_mulPlus])

end

theorem plusMul_pair (nf : f.tgt = X) (ng : g.tgt = Y) {h : C.Arr}
    (nh : h.tgt = Z) (s : f.src = g.src) :
    (Arr.comp (plusMul X Y Z)  ((f.pair g) * h)) = (f * h).pair (g * h) := by
  (focus (rewrite [plusMul, pair_comp, ← comp_mul_comp, ← comp_mul_comp,
       fst_comp_pair, snd_comp_pair, id_comp]; rotate_left; exact nh; exact nf; exact ng; exact s; exact nf; exact ng; exact Eq.trans (Eq.trans (tgt_pair f g) (Eq.trans (congrArg (fun x => HasPlus.plus x (tgt g)) nf) (congrArg (fun x => HasPlus.plus X x) ng))) (Eq.symm (src_snd X Y)); exact Eq.trans nh (Eq.symm (src_id Z)); exact Eq.trans (Eq.trans (tgt_pair f g) (Eq.trans (congrArg (fun x => HasPlus.plus x (tgt g)) nf) (congrArg (fun x => HasPlus.plus X x) ng))) (Eq.symm (src_fst X Y)); exact Eq.trans nh (Eq.symm (src_id Z)); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (fst X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_fst X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (snd X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_snd X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))))); with_reducible rfl))

theorem copair_mul (nf : f.src = X) (ng : g.src = Y) {h : C.Arr}
    (nh : h.src = Z) (t : f.tgt = g.tgt) :
    (f.copair g) * h = (Arr.comp ((f * h).copair (g * h))  (plusMul X Y Z)) := by
  (focus (rewrite [plusMul, copair_pair, ← comp_mul_comp, ← comp_mul_comp, comp_id,
       ← add_mul_arr, ← nf, ← ng]; rotate_left; exact Iff.mpr par_iff ⟨Eq.trans (Eq.trans (src_comp f (fst X Y)) (src_fst X Y)) (Eq.symm (Eq.trans (src_comp g (snd X Y)) (src_snd X Y))), Eq.trans (Eq.trans (tgt_comp f (fst X Y)) t) (Eq.symm (tgt_comp g (snd X Y)))⟩; exact nh; exact Eq.trans (tgt_snd X Y) (Eq.symm ng); exact Eq.trans (tgt_id Z) (Eq.symm nh); exact Eq.trans (tgt_fst X Y) (Eq.symm nf); exact Eq.trans (tgt_id Z) (Eq.symm nh); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (fst X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_fst X Y)) (congrArg (fun x => X * x) (tgt_id Z)))) (Eq.symm (Eq.trans (src_mul f h) (Eq.trans (congrArg (fun x => x * src h) nf) (congrArg (fun x => X * x) nh)))))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (snd X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_snd X Y)) (congrArg (fun x => Y * x) (tgt_id Z)))) (Eq.symm (Eq.trans (src_mul g h) (Eq.trans (congrArg (fun x => x * src h) ng) (congrArg (fun x => Y * x) nh))))))))
  rfl

theorem plusMul_nat (f g h : C.Arr) :
    (Arr.comp (plusMul f.tgt g.tgt h.tgt)  (((HasPlus.plus (f)  (g))) * h)) =
      (Arr.comp (((HasPlus.plus (f * h)  (g * h))))  (plusMul f.src g.src h.src)) := by
  (focus (rewrite [plus_eq_pair f g, plusMul_pair, plusMul, plus_pair, ← comp_mul_comp,
       ← comp_mul_comp, comp_id]; rotate_left; exact Eq.refl (src h); exact tgt_snd (src f) (src g); exact tgt_id (src h); exact tgt_fst (src f) (src g); exact tgt_id (src h); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (fst (src f) (src g)) (id (src h))) (Eq.trans (congrArg (fun x => x * tgt (id (src h))) (tgt_fst (src f) (src g))) (congrArg (fun x => src f * x) (tgt_id (src h))))) (Eq.symm (src_mul f h)))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (snd (src f) (src g)) (id (src h))) (Eq.trans (congrArg (fun x => x * tgt (id (src h))) (tgt_snd (src f) (src g))) (congrArg (fun x => src g * x) (tgt_id (src h))))) (Eq.symm (src_mul g h)))); exact tgt_comp f (fst (src f) (src g)); exact tgt_comp g (snd (src f) (src g)); exact Eq.refl (tgt h); exact Eq.trans (Eq.trans (src_comp f (fst (src f) (src g))) (src_fst (src f) (src g))) (Eq.symm (Eq.trans (src_comp g (snd (src f) (src g))) (src_snd (src f) (src g)))); with_reducible rfl))

theorem mulPlus_pair (nf : f.tgt = X) (ng : g.tgt = Y) {h : C.Arr}
    (nh : h.tgt = Z) (s : f.src = g.src) :
    (Arr.comp (mulPlus Z X Y)  (h * (f.pair g))) = (h * f).pair (h * g) := by
  (focus (rewrite [mulPlus, pair_comp, ← comp_mul_comp, ← comp_mul_comp,
       fst_comp_pair, snd_comp_pair, id_comp]; rotate_left; exact nh; exact nf; exact ng; exact s; exact nf; exact ng; exact Eq.trans nh (Eq.symm (src_id Z)); exact Eq.trans (Eq.trans (tgt_pair f g) (Eq.trans (congrArg (fun x => HasPlus.plus x (tgt g)) nf) (congrArg (fun x => HasPlus.plus X x) ng))) (Eq.symm (src_snd X Y)); exact Eq.trans nh (Eq.symm (src_id Z)); exact Eq.trans (Eq.trans (tgt_pair f g) (Eq.trans (congrArg (fun x => HasPlus.plus x (tgt g)) nf) (congrArg (fun x => HasPlus.plus X x) ng))) (Eq.symm (src_fst X Y)); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (id Z) (fst X Y)) (Eq.trans (congrArg (fun x => x * src (fst X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_fst X Y)))) (Eq.symm (Eq.trans (src_mul (id Z) (snd X Y)) (Eq.trans (congrArg (fun x => x * src (snd X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_snd X Y))))))); with_reducible rfl))

theorem mul_copair (nf : f.src = X) (ng : g.src = Y) {h : C.Arr}
    (nh : h.src = Z) (t : f.tgt = g.tgt) :
    h * (f.copair g) = (Arr.comp ((h * f).copair (h * g))  (mulPlus Z X Y)) := by
  (focus (rewrite [mulPlus, copair_pair, ← comp_mul_comp, ← comp_mul_comp, comp_id,
       ← mul_add_arr, ← nf, ← ng]; rotate_left; exact Iff.mpr par_iff ⟨Eq.trans (Eq.trans (src_comp f (fst X Y)) (src_fst X Y)) (Eq.symm (Eq.trans (src_comp g (snd X Y)) (src_snd X Y))), Eq.trans (Eq.trans (tgt_comp f (fst X Y)) t) (Eq.symm (tgt_comp g (snd X Y)))⟩; exact nh; exact Eq.trans (tgt_id Z) (Eq.symm nh); exact Eq.trans (tgt_snd X Y) (Eq.symm ng); exact Eq.trans (tgt_id Z) (Eq.symm nh); exact Eq.trans (tgt_fst X Y) (Eq.symm nf); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (id Z) (fst X Y)) (Eq.trans (congrArg (fun x => x * tgt (fst X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_fst X Y)))) (Eq.symm (Eq.trans (src_mul h f) (Eq.trans (congrArg (fun x => x * src f) nh) (congrArg (fun x => Z * x) nf)))))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (id Z) (snd X Y)) (Eq.trans (congrArg (fun x => x * tgt (snd X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_snd X Y)))) (Eq.symm (Eq.trans (src_mul h g) (Eq.trans (congrArg (fun x => x * src g) nh) (congrArg (fun x => Z * x) ng))))))))
  rfl

theorem mulPlus_nat (h f g : C.Arr) :
    (Arr.comp (mulPlus h.tgt f.tgt g.tgt)  (h * ((HasPlus.plus (f)  (g))))) =
      (Arr.comp (((HasPlus.plus (h * f)  (h * g))))  (mulPlus h.src f.src g.src)) := by
  (focus (rewrite [plus_eq_pair f g, mulPlus_pair, mulPlus, plus_pair, ← comp_mul_comp,
       ← comp_mul_comp, comp_id]; rotate_left; exact Eq.refl (src h); exact tgt_id (src h); exact tgt_snd (src f) (src g); exact tgt_id (src h); exact tgt_fst (src f) (src g); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (id (src h)) (fst (src f) (src g))) (Eq.trans (congrArg (fun x => x * tgt (fst (src f) (src g))) (tgt_id (src h))) (congrArg (fun x => src h * x) (tgt_fst (src f) (src g))))) (Eq.symm (src_mul h f)))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (id (src h)) (snd (src f) (src g))) (Eq.trans (congrArg (fun x => x * tgt (snd (src f) (src g))) (tgt_id (src h))) (congrArg (fun x => src h * x) (tgt_snd (src f) (src g))))) (Eq.symm (src_mul h g)))); exact tgt_comp f (fst (src f) (src g)); exact tgt_comp g (snd (src f) (src g)); exact Eq.refl (tgt h); exact Eq.trans (Eq.trans (src_comp f (fst (src f) (src g))) (src_fst (src f) (src g))) (Eq.symm (Eq.trans (src_comp g (snd (src f) (src g))) (src_snd (src f) (src g)))); with_reducible rfl))

theorem plusMul_nat_on {X' Y' Z' : C.Ob} {h : C.Arr}
    (nf : (Arr.On (f)  (X)  (X'))) (ng : (Arr.On (g)  (Y)  (Y'))) (nh : (Arr.On (h)  (Z)  (Z'))) :
    (Arr.comp (plusMul X' Y' Z')  (((HasPlus.plus (f)  (g))) * h)) =
      (Arr.comp (((HasPlus.plus (f * h)  (g * h))))  (plusMul X Y Z)) := by
  rw [← nf.tgt, ← ng.tgt, ← nh.tgt, plusMul_nat, nf.src, ng.src, nh.src]

theorem tgt_plusMul_ext (nf : f.tgt = ((HasPlus.plus (X)  (Y))) * Z) (ng : g.tgt = ((HasPlus.plus (X)  (Y))) * Z)
    (hl : (Arr.comp (X.fst Y * Z.id)  (f)) = (Arr.comp (X.fst Y * Z.id)  (g)))
    (hr : (Arr.comp (X.snd Y * Z.id)  (f)) = (Arr.comp (X.snd Y * Z.id)  (g))) : f = g := by
  apply (mono_plusMul X Y Z).cancel (by (focus (rename_i auxH0; exact Eq.trans nf (Eq.symm (src_plusMul X Y Z))))) (by (focus (rename_i auxH0; exact Eq.trans ng (Eq.symm (src_plusMul X Y Z)))))
  (focus (rewrite [plusMul, pair_comp, pair_comp, hl, hr]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (fst X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_fst X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (snd X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_snd X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (fst X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_fst X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (snd X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_snd X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))))); with_reducible rfl))

theorem src_plusMul_ext (nf : f.src = ((HasPlus.plus (X)  (Y))) * Z) (ng : g.src = ((HasPlus.plus (X)  (Y))) * Z)
    (hl : (Arr.comp (f)  (X.inl Y * Z.id)) = (Arr.comp (g)  (X.inl Y * Z.id)))
    (hr : (Arr.comp (f)  (X.inr Y * Z.id)) = (Arr.comp (g)  (X.inr Y * Z.id))) : f = g := by
  apply (iso_plusMul X Y Z).inv.epi.cancel (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_inv (plusMul X Y Z)) (src_plusMul X Y Z)) (Eq.symm nf)))) (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_inv (plusMul X Y Z)) (src_plusMul X Y Z)) (Eq.symm ng))))
  (focus (rewrite [inv_plusMul, comp_copair, comp_copair, hl, hr]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (inl X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_inl X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (tgt_id Z)))) (Eq.symm (Eq.trans (tgt_mul (inr X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_inr X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (tgt_id Z))))))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (inl X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_inl X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (tgt_id Z)))) (Eq.symm (Eq.trans (tgt_mul (inr X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_inr X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (tgt_id Z))))))); with_reducible rfl))

theorem mulPlus_nat_on {X' Y' Z' : C.Ob} {h : C.Arr}
    (nf : (Arr.On (f)  (X)  (X'))) (ng : (Arr.On (g)  (Y)  (Y'))) (nh : (Arr.On (h)  (Z)  (Z'))) :
    (Arr.comp (mulPlus Z' X' Y')  (h * ((HasPlus.plus (f)  (g))))) =
      (Arr.comp (((HasPlus.plus (h * f)  (h * g))))  (mulPlus Z X Y)) := by
  rw [← nf.tgt, ← ng.tgt, ← nh.tgt, mulPlus_nat, nf.src, ng.src, nh.src]

theorem tgt_mulPlus_ext (nf : f.tgt = Z * ((HasPlus.plus (X)  (Y)))) (ng : g.tgt = Z * ((HasPlus.plus (X)  (Y))))
    (hl : (Arr.comp (Z.id * X.fst Y)  (f)) = (Arr.comp (Z.id * X.fst Y)  (g)))
    (hr : (Arr.comp (Z.id * X.snd Y)  (f)) = (Arr.comp (Z.id * X.snd Y)  (g))) : f = g := by
  apply (mono_mulPlus Z X Y).cancel (by (focus (rename_i auxH0; exact Eq.trans nf (Eq.symm (src_mulPlus Z X Y))))) (by (focus (rename_i auxH0; exact Eq.trans ng (Eq.symm (src_mulPlus Z X Y)))))
  (focus (rewrite [mulPlus, pair_comp, pair_comp, hl, hr]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (id Z) (fst X Y)) (Eq.trans (congrArg (fun x => x * src (fst X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_fst X Y)))) (Eq.symm (Eq.trans (src_mul (id Z) (snd X Y)) (Eq.trans (congrArg (fun x => x * src (snd X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_snd X Y))))))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (id Z) (fst X Y)) (Eq.trans (congrArg (fun x => x * src (fst X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_fst X Y)))) (Eq.symm (Eq.trans (src_mul (id Z) (snd X Y)) (Eq.trans (congrArg (fun x => x * src (snd X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_snd X Y))))))); with_reducible rfl))

theorem src_mulPlus_ext (nf : f.src = Z * ((HasPlus.plus (X)  (Y)))) (ng : g.src = Z * ((HasPlus.plus (X)  (Y))))
    (hl : (Arr.comp (f)  (Z.id * X.inl Y)) = (Arr.comp (g)  (Z.id * X.inl Y)))
    (hr : (Arr.comp (f)  (Z.id * X.inr Y)) = (Arr.comp (g)  (Z.id * X.inr Y))) : f = g := by
  apply (iso_mulPlus Z X Y).inv.epi.cancel (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_inv (mulPlus Z X Y)) (src_mulPlus Z X Y)) (Eq.symm nf)))) (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_inv (mulPlus Z X Y)) (src_mulPlus Z X Y)) (Eq.symm ng))))
  (focus (rewrite [inv_mulPlus, comp_copair, comp_copair, hl, hr]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (id Z) (inl X Y)) (Eq.trans (congrArg (fun x => x * tgt (inl X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_inl X Y)))) (Eq.symm (Eq.trans (tgt_mul (id Z) (inr X Y)) (Eq.trans (congrArg (fun x => x * tgt (inr X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_inr X Y))))))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (id Z) (inl X Y)) (Eq.trans (congrArg (fun x => x * tgt (inl X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_inl X Y)))) (Eq.symm (Eq.trans (tgt_mul (id Z) (inr X Y)) (Eq.trans (congrArg (fun x => x * tgt (inr X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_inr X Y))))))); with_reducible rfl))

theorem im_copair_mul (t : f.tgt = g.tgt) (h : C.Arr) :
    ((f.copair g) * h).im = (f * h).im ⊔ (g * h).im := by
  (focus (rewrite [copair_mul rfl rfl rfl t, (epi_plusMul ..).im_comp, im_copair]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul f h) (congrArg (fun x => x * tgt h) t)) (Eq.symm (tgt_mul g h)))); (focus (rename_i auxH0; exact Eq.trans (tgt_plusMul (src f) (src g) (src h)) (Eq.symm (Eq.trans (src_copair (f * h) (g * h)) (Eq.trans (congrArg (fun x => HasPlus.plus x (src (g * h))) (src_mul f h)) (congrArg (fun x => HasPlus.plus (src f * src h) x) (src_mul g h))))))); with_reducible rfl))

theorem ker_pair_mul (s : f.src = g.src) (h : C.Arr) :
    ((f.pair g) * h).ker = (f * h).ker ⊓ (g * h).ker := by
  (focus (rewrite [← (mono_plusMul f.tgt g.tgt h.tgt).ker_comp,
       plusMul_pair, ker_pair]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul f h) (congrArg (fun x => x * src h) s)) (Eq.symm (src_mul g h)))); exact Eq.refl (tgt f); exact Eq.refl (tgt g); exact Eq.refl (tgt h); exact s; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (pair f g) h) (congrArg (fun x => x * tgt h) (tgt_pair f g))) (Eq.symm (src_plusMul (tgt f) (tgt g) (tgt h))))); with_reducible rfl))

theorem map_plusMul_box [C.Rectangle] (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (hw : W ≤ Z.full) :
    (plusMul X Y Z).map ((X.box Y U V) * W) =
      (X * Z).box (Y * Z) (U * W) (V * W) := by
  rw [box, sup_mul_cut, map_sup,
      ← map_mul_id hu hw,
      ← map_mul_id hv hw,
      ← map_comp, ← map_comp, plusMul_inl, plusMul_inr]
  rfl

theorem im_mul_copair (t : f.tgt = g.tgt) (h : C.Arr) :
    (h * (f.copair g)).im = (h * f).im ⊔ (h * g).im := by
  (focus (rewrite [mul_copair rfl rfl rfl t, (epi_mulPlus ..).im_comp, im_copair]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul h f) (congrArg (fun x => tgt h * x) t)) (Eq.symm (tgt_mul h g)))); (focus (rename_i auxH0; exact Eq.trans (tgt_mulPlus (src h) (src f) (src g)) (Eq.symm (Eq.trans (src_copair (h * f) (h * g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (src (h * g))) (src_mul h f)) (congrArg (fun x => HasPlus.plus (src h * src f) x) (src_mul h g))))))); with_reducible rfl))

theorem ker_mul_pair (s : f.src = g.src) (h : C.Arr) :
    (h * (f.pair g)).ker = (h * f).ker ⊓ (h * g).ker := by
  (focus (rewrite [← (mono_mulPlus h.tgt f.tgt g.tgt).ker_comp,
       mulPlus_pair, ker_pair]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul h f) (congrArg (fun x => src h * x) s)) (Eq.symm (src_mul h g)))); exact Eq.refl (tgt f); exact Eq.refl (tgt g); exact Eq.refl (tgt h); exact s; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul h (pair f g)) (congrArg (fun x => tgt h * x) (tgt_pair f g))) (Eq.symm (src_mulPlus (tgt h) (tgt f) (tgt g))))); with_reducible rfl))

theorem map_mulPlus_box [C.Rectangle] (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (hw : W ≤ Z.full) :
    (mulPlus Z X Y).map (W * (X.box Y U V)) =
      (Z * X).box (Z * Y) (W * U) (W * V) := by
  rw [box, mul_sup_cut, map_sup,
      ← map_id_mul hw hu,
      ← map_id_mul hw hv,
      ← map_comp, ← map_comp, mulPlus_inl, mulPlus_inr]
  rfl

theorem mulPlus_swap (X Y Z : C.Ob) :
    (Arr.comp (mulPlus Z X Y)  (((HasPlus.plus (X)  (Y))).swap Z)) =
      (Arr.comp (((HasPlus.plus (X.swap Z)  (Y.swap Z))))  (plusMul X Y Z)) := by
  (focus (rewrite [mulPlus, pair_comp, plusMul, plus_pair,
       swap_nat_of_tgt, swap_nat_of_tgt, src_fst, src_id, src_snd]; rotate_left; exact tgt_snd X Y; exact tgt_id Z; exact tgt_fst X Y; exact tgt_id Z; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (fst X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_fst X Y)) (congrArg (fun x => X * x) (tgt_id Z)))) (Eq.symm (src_swap X Z)))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (snd X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_snd X Y)) (congrArg (fun x => Y * x) (tgt_id Z)))) (Eq.symm (src_swap Y Z)))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (id Z) (fst X Y)) (Eq.trans (congrArg (fun x => x * src (fst X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_fst X Y)))) (Eq.symm (Eq.trans (src_mul (id Z) (snd X Y)) (Eq.trans (congrArg (fun x => x * src (snd X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_snd X Y))))))); with_reducible rfl))

theorem plusMul_swap (Z X Y : C.Ob) :
    (Arr.comp (plusMul X Y Z)  (Z.swap ((HasPlus.plus (X)  (Y))))) =
      (Arr.comp (((HasPlus.plus (Z.swap X)  (Z.swap Y))))  (mulPlus Z X Y)) := by
  (focus (rewrite [plusMul, pair_comp, mulPlus, plus_pair,
       swap_nat_of_tgt, swap_nat_of_tgt, src_id, src_fst, src_snd]; rotate_left; exact tgt_id Z; exact tgt_snd X Y; exact tgt_id Z; exact tgt_fst X Y; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (id Z) (fst X Y)) (Eq.trans (congrArg (fun x => x * tgt (fst X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_fst X Y)))) (Eq.symm (src_swap Z X)))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (id Z) (snd X Y)) (Eq.trans (congrArg (fun x => x * tgt (snd X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_snd X Y)))) (Eq.symm (src_swap Z Y)))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (fst X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_fst X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (snd X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_snd X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))))); with_reducible rfl))

@[simp] theorem plusMul_one (X Y : C.Ob) :
    plusMul X Y 1 = ((HasPlus.plus (X)  (Y))).id := by simp [plusMul,id_one]

@[simp] theorem one_mulPlus (X Y : C.Ob) :
    mulPlus 1 X Y = ((HasPlus.plus (X)  (Y))).id := by simp [mulPlus,id_one]

theorem plusMul_mul (X Y Z T : C.Ob) :
    plusMul X Y (Z*T) =
      (Arr.comp (plusMul (X*Z) (Y*Z) T)  (plusMul X Y Z * T.id)) := by
  (focus (rewrite [plusMul.eq_def X Y Z, plusMul_pair, plusMul, id_mul,
       mul_assoc, mul_assoc]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (tgt_mul (fst X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_fst X Y)) (congrArg (fun x => X * x) (tgt_id Z))))); (focus (rename_i auxH0; exact Eq.trans (tgt_mul (snd X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_snd X Y)) (congrArg (fun x => Y * x) (tgt_id Z))))); exact tgt_id T; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (fst X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_fst X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (snd X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_snd X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))))); with_reducible rfl))

theorem mul_mulPlus (T Z X Y : C.Ob) :
    mulPlus (T*Z) X Y =
      (Arr.comp (mulPlus T (Z*X) (Z*Y))  (T.id * mulPlus Z X Y)) := by
  (focus (rewrite [mulPlus.eq_def Z X Y, mulPlus_pair, mulPlus, id_mul,
       mul_assoc, mul_assoc]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (tgt_mul (id Z) (fst X Y)) (Eq.trans (congrArg (fun x => x * tgt (fst X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_fst X Y))))); (focus (rename_i auxH0; exact Eq.trans (tgt_mul (id Z) (snd X Y)) (Eq.trans (congrArg (fun x => x * tgt (snd X Y)) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_snd X Y))))); exact tgt_id T; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (id Z) (fst X Y)) (Eq.trans (congrArg (fun x => x * src (fst X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_fst X Y)))) (Eq.symm (Eq.trans (src_mul (id Z) (snd X Y)) (Eq.trans (congrArg (fun x => x * src (snd X Y)) (src_id Z)) (congrArg (fun x => Z * x) (src_snd X Y))))))); with_reducible rfl))

theorem plusMul_mulPlus (T X Y Z : C.Ob) :
    (Arr.comp (plusMul (T*X) (T*Y) Z)  (mulPlus T X Y * Z.id)) =
      (Arr.comp (mulPlus T (X*Z) (Y*Z))  (T.id * plusMul X Y Z)) := by
  (focus (rewrite [mulPlus.eq_def T X Y, plusMul_pair, plusMul, mulPlus_pair,
       mul_assoc, mul_assoc]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (tgt_mul (fst X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_fst X Y)) (congrArg (fun x => X * x) (tgt_id Z))))); (focus (rename_i auxH0; exact Eq.trans (tgt_mul (snd X Y) (id Z)) (Eq.trans (congrArg (fun x => x * tgt (id Z)) (tgt_snd X Y)) (congrArg (fun x => Y * x) (tgt_id Z))))); exact tgt_id T; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (fst X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_fst X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (snd X Y) (id Z)) (Eq.trans (congrArg (fun x => x * src (id Z)) (src_snd X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))))); (focus (rename_i auxH0; exact Eq.trans (tgt_mul (id T) (fst X Y)) (Eq.trans (congrArg (fun x => x * tgt (fst X Y)) (tgt_id T)) (congrArg (fun x => T * x) (tgt_fst X Y))))); (focus (rename_i auxH0; exact Eq.trans (tgt_mul (id T) (snd X Y)) (Eq.trans (congrArg (fun x => x * tgt (snd X Y)) (tgt_id T)) (congrArg (fun x => T * x) (tgt_snd X Y))))); exact tgt_id Z; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (src_mul (id T) (fst X Y)) (Eq.trans (congrArg (fun x => x * src (fst X Y)) (src_id T)) (congrArg (fun x => T * x) (src_fst X Y)))) (Eq.symm (Eq.trans (src_mul (id T) (snd X Y)) (Eq.trans (congrArg (fun x => x * src (snd X Y)) (src_id T)) (congrArg (fun x => T * x) (src_snd X Y))))))); with_reducible rfl))

end Conjectures.Bsd.SeedC03.Sheet.Ob
end
-- Cat.Tensor.Exact
section
namespace Conjectures.Bsd.SeedC03.Sheet
open Arr Ob Cut

variable {C : Sheet}
  {f g f' g' u v w : C.Arr} {X Y Z : C.Ob}

theorem Exact.of_epi_epi_mono (p : Exact f g)
    (eu : u.Epi) (ev : v.Epi) (mw : w.Mono)
    (sf : (Arr.comp (v)  (f)) = (Arr.comp (f')  (u))) (sg : (Arr.comp (w)  (g)) = (Arr.comp (g')  (v)))
    (hu : u.tgt = f'.src)
    (hv : v.tgt = g'.src)
    (hw : g.tgt = w.src) :
    Exact f' g' := by
  refine ⟨?_, ?_⟩
  · simpa only [tgt_comp,hv] using congrArg Arr.tgt sf.symm
  rw [← eu.im_comp hu, ← sf, im_comp, p.eq, ← mw.ker_comp hw, sg,
      ker_comp hv, ev.map_comap (by exact le_trans (ker_le_full g') (Eq.mpr (congrArg (fun x => full (src g') ≤ full x) hv) (le_refl (full (src g')))))]

variable [C.Tensor]

namespace Arr

theorem Epi.mul_flip (e : (f*g).Epi) : (g*f).Epi := by
  rw [← swap_conj]
  exact (epi_swap ..).comp (e.comp (epi_swap ..) (by (focus (rename_i auxH0; exact Eq.trans (tgt_swap (src g) (src f)) (Eq.symm (src_mul f g)))))) (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_comp (f * g) (swap (src g) (src f))) (tgt_mul f g)) (Eq.symm (src_swap (tgt f) (tgt g))))))

theorem Mono.mul_flip (m : (f*g).Mono) : (g*f).Mono := by
  rw [← swap_conj]
  exact (mono_swap ..).comp (m.comp (mono_swap ..) (by (focus (rename_i auxH0; exact Eq.trans (tgt_swap (src g) (src f)) (Eq.symm (src_mul f g)))))) (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_comp (f * g) (swap (src g) (src f))) (tgt_mul f g)) (Eq.symm (src_swap (tgt f) (tgt g))))))

end Arr

theorem Exact.mul_flip (p : Exact (f*f') (g*g'))
    (e : f.tgt = g.src) (e' : f'.tgt = g'.src) :
    Exact (f'*f) (g'*g) :=
  p.of_epi_epi_mono (epi_swap ..) (epi_swap ..) (mono_swap ..)
    (swap_nat ..) (swap_nat_of_src e.symm e'.symm)
    (by (focus (rename_i auxH0; exact Eq.trans (tgt_swap (src f) (src f')) (Eq.symm (src_mul f' f))))) (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_swap (tgt f) (tgt f')) (Eq.trans (congrArg (fun x => x * tgt f) e') (congrArg (fun x => src g' * x) e))) (Eq.symm (src_mul g' g))))) (by (focus (rename_i auxH0; exact Eq.trans (tgt_mul g g') (Eq.symm (src_swap (tgt g) (tgt g'))))))

namespace Ob.Flat

theorem exact_mul_id (h : X.Flat) (p : Exact f g) :
    Exact (f * X.id) (g * X.id) :=
  h p

theorem exact_id_mul (h : X.Flat) (p : Exact f g) :
    Exact (X.id * f) (X.id * g) :=
  (h p).mul_flip p.mid rfl

theorem mono_mul_id (h : X.Flat) (m : f.Mono) : (f * X.id).Mono := by
  have p : Exact ((0 : C.Ob).zero f.src) f := ⟨rfl,by rw [im_zero,m.ker]⟩
  rw [Mono, ← (h p).eq, zero_mul_arr, im_zero]

theorem epi_mul_id (h : X.Flat) (e : f.Epi) : (f * X.id).Epi := by
  have p : Exact f (f.tgt.zero 0) := ⟨rfl,by rw [ker_zero,e.im]⟩
  rw [Epi, (h p).eq, zero_mul_arr, ker_zero, src_id, tgt_mul, tgt_id]

theorem mono_id_mul (h : X.Flat) (m : f.Mono) : (X.id * f).Mono :=
  (h.mono_mul_id m).mul_flip

theorem epi_id_mul (h : X.Flat) (e : f.Epi) : (X.id * f).Epi :=
  (h.epi_mul_id e).mul_flip

theorem shortExact_mul_id (h : X.Flat) (p : ShortExact f g) :
    ShortExact (f * X.id) (g * X.id) :=
  ⟨h p.toExact, h.mono_mul_id p.mono, h.epi_mul_id p.epi⟩

theorem shortExact_id_mul (h : X.Flat) (p : ShortExact f g) :
    ShortExact (X.id * f) (X.id * g) :=
  ⟨h.exact_id_mul p.toExact, h.mono_id_mul p.mono, h.epi_id_mul p.epi⟩

end Ob.Flat

section
variable [C.Biexact]

theorem Ob.flat (X : C.Ob) : X.Flat := Biexact.flat X

instance : C.RightExact where
  epi X _ e := X.flat.epi_mul_id e
  exact X _ _ p _ := X.flat p

theorem Exact.mul_id (p : Exact f g) (X : C.Ob) :
    Exact (f * X.id) (g * X.id) :=
  X.flat p

theorem Exact.id_mul (p : Exact f g) (X : C.Ob) :
    Exact (X.id * f) (X.id * g) :=
  X.flat.exact_id_mul p

theorem ShortExact.mul_id (p : ShortExact f g) (X : C.Ob) :
    ShortExact (f * X.id) (g * X.id) :=
  X.flat.shortExact_mul_id p

theorem ShortExact.id_mul (p : ShortExact f g) (X : C.Ob) :
    ShortExact (X.id * f) (X.id * g) :=
  X.flat.shortExact_id_mul p

theorem Arr.Mono.mul (mf : f.Mono) (mg : g.Mono) : (f*g).Mono := by
  rw [mul_eq_comp]
  exact (g.tgt.flat.mono_mul_id mf).comp (f.src.flat.mono_id_mul mg) (by (focus (rename_i auxH1 _; exact Eq.trans (Eq.trans (tgt_mul (Ob.id (src f)) g) (congrArg (fun x => x * tgt g) (tgt_id (src f)))) (Eq.symm (Eq.trans (src_mul f (Ob.id (tgt g))) (congrArg (fun x => src f * x) (src_id (tgt g))))))))

end

section
variable [C.RightExact]

theorem Arr.Epi.mul_id (e : f.Epi) (X : C.Ob) : (f * X.id).Epi :=
  RightExact.epi X e

theorem Arr.Epi.id_mul (e : f.Epi) (X : C.Ob) : (X.id * f).Epi :=
  (e.mul_id X).mul_flip

theorem Arr.Epi.mul (ef : f.Epi) (eg : g.Epi) : (f*g).Epi := by
  rw [mul_eq_comp]
  exact (ef.mul_id _).comp (eg.id_mul _) (by (focus (rename_i auxH1 _; exact Eq.trans (Eq.trans (tgt_mul (Ob.id (src f)) g) (congrArg (fun x => x * tgt g) (tgt_id (src f)))) (Eq.symm (Eq.trans (src_mul f (Ob.id (tgt g))) (congrArg (fun x => src f * x) (src_id (tgt g))))))))

theorem Exact.mul_id_of_epi (p : Exact f g) (e : g.Epi) (X : C.Ob) :
    Exact (f * X.id) (g * X.id) :=
  RightExact.exact X p e

theorem Exact.id_mul_of_epi (p : Exact f g) (e : g.Epi) (X : C.Ob) :
    Exact (X.id * f) (X.id * g) :=
  (p.mul_id_of_epi e X).mul_flip p.mid rfl

end


namespace Ob

@[simp] theorem flat_one : (1 : C.Ob).Flat := by
  intro f g p
  rw [id_one, mul_one, mul_one]
  exact p

theorem Flat.mul (h : X.Flat) (k : Y.Flat) : (X*Y).Flat := by
  intro f g p
  rw [id_mul, ← mul_assoc, ← mul_assoc]
  exact k (h p)

end Ob

theorem Exact.im_le_ker_mul_id (p : Exact f g) (X : C.Ob) :
    (f * X.id).im ≤ (g * X.id).ker := by
  have m : (f * X.id).tgt = (g * X.id).src := by simp [p.mid]
  rw [← comp_eq_zero_iff m, ← comp_mul_id p.mid, p.comp, zero_mul_arr]
  simp

theorem Arr.cylinder_comm (f u : C.Arr) :
    (Arr.comp (f * u.tgt.id)  (f.src.id * u)) = (Arr.comp (f.tgt.id * u)  (f * u.src.id)) :=
  (mul_eq_comp ..).symm.trans (mul_eq_comp' ..)

theorem Arr.cylinder_comm_on (hf : (Arr.On (f)  (X)  (Y))) {W : C.Ob} (hu : (Arr.On (u)  (Z)  (W))) :
    (Arr.comp (f * W.id)  (X.id * u)) = (Arr.comp (Y.id * u)  (f * Z.id)) := by
  rw [← hu.tgt, ← hu.src, ← hf.src, ← hf.tgt, cylinder_comm]

theorem Arr.map_cylinder_ker_le (f u : C.Arr) :
    (f.src.id * u).map (f * u.src.id).ker ≤ (f * u.tgt.id).ker := by
  (focus (rewrite [map_le_iff_le_comap, ← ker_comp, cylinder_comm]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (Ob.id (src f)) u) (congrArg (fun x => x * tgt u) (tgt_id (src f)))) (Eq.symm (Eq.trans (src_mul f (Ob.id (tgt u))) (congrArg (fun x => src f * x) (src_id (tgt u))))))); (focus (rename_i auxH0; exact le_trans (ker_le_full (f * Ob.id (src u))) (Eq.mpr (Eq.trans (congrArg (fun x => full x ≤ full (src (Ob.id (src f) * u))) (Eq.trans (src_mul f (Ob.id (src u))) (congrArg (fun x => src f * x) (src_id (src u))))) (congrArg (fun x => full (src f * src u) ≤ full x) (Eq.trans (src_mul (Ob.id (src f)) u) (congrArg (fun x => x * src u) (src_id (src f)))))) (le_refl (full (src f * src u))))))))
  exact ker_le_ker_comp ..

theorem Arr.map_cylinder_im_le (f u : C.Arr) :
    (f.tgt.id * u).map (f * u.src.id).im ≤ (f * u.tgt.id).im := by
  rw [← im_comp, ← cylinder_comm]
  exact im_comp_le_im ..

namespace Ob

theorem Flat.retract (h : Y.Flat)
    (hu : (Arr.On (u)  (X)  (Y))) (hv : (Arr.On (v)  (Y)  (X))) (e : (Arr.comp (v)  (u)) = X.id) :
    X.Flat := by
  intro f g p
  refine ⟨by simp [p.mid], le_antisymm (p.im_le_ker_mul_id X) ?_⟩
  have hk := map_cylinder_ker_le g u
  rw [hu.src, hu.tgt, ← (h p).eq] at hk
  have hi := map_cylinder_im_le f v
  rw [hv.src, hv.tgt, p.mid] at hi
  refine le_trans ?_ (((g.src.id * v).map_mono hk).trans hi)
  (focus (rewrite [← map_comp, ← id_mul_comp, e, ← id_mul, map_id]; rotate_left; exact Eq.trans (And.right (Iff.mp on_iff hu)) (Eq.symm (And.left (Iff.mp on_iff hv)))))
  exact le_inf le_rfl (by (focus (rename_i auxH0; exact le_trans (ker_le_full (g * id X)) (Eq.mpr (congrArg (fun x => full x ≤ full (src g * X)) (Eq.trans (src_mul g (id X)) (congrArg (fun x => src g * x) (src_id X)))) (le_refl (full (src g * X)))))))

theorem Flat.iso (h : X.Flat) (hf : (Arr.On (f)  (X)  (Y))) (i : f.Iso) : Y.Flat :=
  h.retract (u := f.inv) (by exact Iff.mpr on_iff ⟨Eq.trans (src_inv f) (And.right (Iff.mp on_iff hf)), Eq.trans (tgt_inv f) (And.left (Iff.mp on_iff hf))⟩) hf (by rw [i.comp_inv, hf.tgt])

theorem flat_iff_of_iso (hf : (Arr.On (f)  (X)  (Y))) (i : f.Iso) : X.Flat ↔ Y.Flat :=
  ⟨fun h => h.iso hf i, fun k => k.iso (by exact Iff.mpr on_iff ⟨Eq.trans (src_inv f) (And.right (Iff.mp on_iff hf)), Eq.trans (tgt_inv f) (And.left (Iff.mp on_iff hf))⟩) i.inv⟩

theorem Flat.mul_flip (h : (X*Y).Flat) : (Y*X).Flat :=
  h.iso (swap_on ..) (iso_swap ..)

theorem flat_of_full_bot (h : X.full = ⊥) : X.Flat := by
  refine flat_one.retract (u := X.zero 1) (v := (1 : C.Ob).zero X) (by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨src_zero X 1, tgt_zero X 1⟩))) (by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨src_zero 1 X, tgt_zero 1 X⟩))) ?_
  rw [zero_comp, src_zero]
  exact ((eq_zero_iff_im (by exact Iff.mpr on_iff ⟨src_id X, tgt_id X⟩)).mpr (by rw [im_id,h])).symm

@[simp] theorem flat_zero : (0 : C.Ob).Flat := flat_of_full_bot full_zero

@[simp] theorem flat_tag [C.Tag] (X : C.Ob) (r : ℝ) :
    (X.tag r).Flat ↔ X.Flat :=
  (flat_iff_of_iso (enter_on ..) (iso_enter ..)).symm

end Ob

omit [C.Tensor] in

theorem Exact.of_epi_mono_mono (p : Exact f' g')
    (eu : u.Epi) (mv : v.Mono) (mw : w.Mono)
    (sf : (Arr.comp (v)  (f)) = (Arr.comp (f')  (u))) (sg : (Arr.comp (w)  (g)) = (Arr.comp (g')  (v)))
    (hu : u.tgt = f'.src)
    (hv : f.tgt = v.src)
    (hw : g.tgt = w.src) :
    Exact f g := by
  have mid : v.tgt = g'.src := by
    simpa only [tgt_comp,p.mid] using congrArg Arr.tgt sf
  refine ⟨?_, ?_⟩
  · simpa only [src_comp, ← hv] using congrArg Arr.src sg.symm
  rw [← mw.ker_comp hw, sg, ker_comp mid, ← p.eq, ← eu.im_comp hu, ← sf,
      im_comp, mv.comap_map (by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => full x ≤ full (src v)) hv) (le_refl (full (src v)))))]

theorem Ob.mulPlus_nat_id (f : C.Arr) (X Y : C.Ob) :
    (Arr.comp (mulPlus f.tgt X Y)  (f * ((HasPlus.plus (X)  (Y))).id)) =
      (Arr.comp (((HasPlus.plus (f * X.id)  (f * Y.id))))  (mulPlus f.src X Y)) := by
  simpa only [src_id,tgt_id,id_plus_id] using mulPlus_nat f X.id Y.id

theorem Ob.plusMul_nat_id (X Y : C.Ob) (f : C.Arr) :
    (Arr.comp (plusMul X Y f.tgt)  (((HasPlus.plus (X)  (Y))).id * f)) =
      (Arr.comp (((HasPlus.plus (X.id * f)  (Y.id * f))))  (plusMul X Y f.src)) := by
  simpa only [src_id,tgt_id,id_plus_id] using plusMul_nat X.id Y.id f

theorem Ob.Flat.plus (h : X.Flat) (k : Y.Flat) : ((HasPlus.plus (X)  (Y))).Flat := by
  intro f g p
  apply ((h p).plus (k p)).of_epi_mono_mono
    (epi_mulPlus ..) (mono_mulPlus ..) (mono_mulPlus g.tgt X Y)
    (mulPlus_nat_id ..) _ (by (focus (rename_i auxH0; exact Eq.trans (tgt_mulPlus (src f) X Y) (Eq.symm (Eq.trans (src_plus (f * id X) (f * id Y)) (Eq.trans (congrArg (fun x => HasPlus.plus x (src (f * id Y))) (Eq.trans (src_mul f (id X)) (congrArg (fun x => src f * x) (src_id X)))) (congrArg (fun x => HasPlus.plus (src f * X) x) (Eq.trans (src_mul f (id Y)) (congrArg (fun x => src f * x) (src_id Y)))))))))) (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul f (id (HasPlus.plus X Y))) (congrArg (fun x => tgt f * x) (tgt_id (HasPlus.plus X Y)))) (Eq.symm (src_mulPlus (tgt f) X Y))))) (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul g (id (HasPlus.plus X Y))) (congrArg (fun x => tgt g * x) (tgt_id (HasPlus.plus X Y)))) (Eq.symm (src_mulPlus (tgt g) X Y)))))
  rw [p.mid, mulPlus_nat_id]

@[simp] theorem Ob.flat_plus :
    ((HasPlus.plus (X)  (Y))).Flat ↔ X.Flat ∧ Y.Flat := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => h.1.plus h.2⟩
  · exact h.retract (by exact Iff.mpr on_iff ⟨src_inl X Y, tgt_inl X Y⟩) (by exact Iff.mpr on_iff ⟨src_fst X Y, tgt_fst X Y⟩) (fst_inl X Y)
  · exact h.retract (by exact Iff.mpr on_iff ⟨src_inr X Y, tgt_inr X Y⟩) (by exact Iff.mpr on_iff ⟨src_snd X Y, tgt_snd X Y⟩) (snd_inr X Y)

class EnoughFlat (C : Sheet) [C.Tensor] : Prop where
  cover (X : C.Ob) : ∃ p : C.Arr, p.tgt = X ∧ p.Epi ∧ p.src.Flat

instance [C.Biexact] : C.EnoughFlat where
  cover X := ⟨X.id, rfl, epi_id _, X.flat⟩

omit [C.Tensor] in
theorem Arr.Mono.exists_epi_over (m : g.Mono) (t : f.tgt = g.tgt) (e : f.im = g.im) :
    ∃ u : C.Arr, u.tgt = g.src ∧ u.Epi ∧ (Arr.comp (g)  (u)) = f := by
  obtain ⟨u,h,rfl⟩ := (exists_comp_eq_iff m t).mpr e.le
  refine ⟨u,h.tgt,?_,rfl⟩
  rw [Epi,h.tgt]
  apply (m.map_inj (by exact le_trans (im_le_full u) (Eq.mpr (congrArg (fun x => full x ≤ full (src g)) (And.right (Iff.mp on_iff h))) (le_refl (full (src g))))) le_rfl).mp
  rw [map_full rfl, ← im_comp, e]

omit [C.Tensor] in
theorem Arr.exists_epi_mono_fact [C.Reg] (f : C.Arr) :
    ∃ u v : C.Arr, u.tgt = v.src ∧ u.Epi ∧ v.Mono ∧ (Arr.comp (v)  (u)) = f := by
  obtain ⟨u,tu,e,c⟩ := (mono_incl f.tgt f.im).exists_epi_over (f := f) (by (focus (rename_i auxH0; exact Eq.symm (tgt_incl (tgt f) (im f)))))
    (im_incl f.im_le_full).symm
  exact ⟨u, _, tu, e, mono_incl .., c⟩

theorem Ob.flat_iff_mono [C.Reg] [C.RightExact] :
    X.Flat ↔ ∀ f : C.Arr, f.Mono → (f * X.id).Mono := by
  refine ⟨fun h _ => h.mono_mul_id, ?_⟩
  intro h f g p
  obtain ⟨u,v,t,e,m,rfl⟩ := g.exists_epi_mono_fact
  have q : Exact f u := ⟨p.mid, p.eq.trans (m.ker_comp t)⟩
  rw [comp_mul_id t]
  exact (q.mul_id_of_epi e X).post (h v m) (by (focus (rename_i auxH2 _ _; exact Eq.trans (Eq.trans (tgt_mul u (id X)) (Eq.trans (congrArg (fun x => x * tgt (id X)) t) (congrArg (fun x => src v * x) (tgt_id X)))) (Eq.symm (Eq.trans (src_mul v (id X)) (congrArg (fun x => src v * x) (src_id X)))))))

theorem rightExact_of_kernels
    (epi : ∀ g : C.Arr, g.Epi → ∀ X : C.Ob, (g * X.id).Epi)
    (test : ∀ g : C.Arr, g.Epi → ∀ X : C.Ob, ∃ f : C.Arr, Exact f g ∧ f.Mono ∧
      Exact (f * X.id) (g * X.id)) :
    C.RightExact where
  epi X g e := epi g e X
  exact X f g p e := by
    obtain ⟨v,q,m,h⟩ := test g e X
    obtain ⟨u,t,d,rfl⟩ :=
      m.exists_epi_over (p.mid.trans q.mid.symm) (p.eq.trans q.eq.symm)
    rw [comp_mul_id t]
    exact h.pre (epi _ d _) (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul u (Ob.id X)) (Eq.trans (congrArg (fun x => x * tgt (Ob.id X)) t) (congrArg (fun x => src v * x) (tgt_id X)))) (Eq.symm (Eq.trans (src_mul v (Ob.id X)) (congrArg (fun x => src v * x) (src_id X)))))))

theorem Cut.wt_mul_rotation [C.Rectangle] {U V : C.Cut}
    (h : U*V ≤ (X*Y*Z).full) :
    U*V ≤ (X*(Y*Z)).full := by rwa [← mul_assoc]

end Conjectures.Bsd.SeedC03.Sheet
end
-- C03.Coh.Mul
section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Sheet.Ob Sheet.Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut}

@[simp] theorem r_one : W.r 1 = 1 := by
  simpa only [W.η.splits.unit_on.src,W.η.splits.unit_on.tgt,rk_eta,rk_one]
    using W.η.splits.unit_iso.rk_eq

@[simp] theorem r_mul (A B) : W.r (A * B) = W.r A * W.r B := by
  have t := W.η.splits.split_on A B
  simpa only [t.src,t.tgt,rk_mul,rk_eta] using
    (W.η.splits.split_iso A B (by exact Map.dom_all (η W) A) (by exact Map.dom_all (η W) B)).rk_eq

@[simp] theorem tor_mul : W.Tor (A * B) ↔ W.Tor A ∨ W.Tor B := by
  rw [Tor,r_mul,mul_eq_zero]
  rfl

theorem Tor.mul_right {W : Coh} {A} (a : W.Tor A) (B) : W.Tor (A * B) :=
  W.tor_mul.mpr (Or.inl a)

theorem Tor.mul_left {W : Coh} {B} (b : W.Tor B) (A) : W.Tor (A * B) :=
  W.tor_mul.mpr (Or.inr b)

@[simp] theorem d_one : W.d 1 = 0 := by
  have h := W.d_mul W.bundle_one 1
  rw [r_one,one_mul,one_mul,mul_one] at h
  exact (add_eq_left.mp h.symm)

theorem d_mul_comm (A B) : W.d (A * B) = W.d (B * A) :=
  W.d_iso (swap_on ..) (iso_swap ..)

theorem d_mul' (A) (b : W.Bundle B) :
    W.d (A * B) = W.r A * W.d B + W.d A * W.r B := by
  rw [d_mul_comm, W.d_mul b,add_comm,mul_comm (W.r B),mul_comm (W.d B)]

theorem charge_mul_full (hu : U ≤ A.full) (b : W.Bundle B) :
    W.charge (U * B.full) =
      len (W.η.cut U) * W.d B + W.charge U * W.r B := by
  have m := b.flat.mono_mul_id (mono_incl A U)
  have h := W.d_im (src_mul _ _) m
  rwa [im_mul, im_id, im_incl hu, src_incl, src_id,
    W.d_mul' _ b, W.r_sub hu, W.d_sub hu] at h

theorem charge_full_mul (a : W.Bundle A) (hu : U ≤ B.full) :
    W.charge (A.full * U) =
      W.r A * W.charge U + W.d A * len (W.η.cut U) := by
  have m := a.flat.mono_id_mul (mono_incl B U)
  have h := W.d_im (src_mul _ _) m
  rwa [im_mul, im_id, im_incl hu, src_id, src_incl,
    W.d_mul a, W.r_sub hu, W.d_sub hu] at h

private theorem refl_bundle (b : W.Bundle B) (p : 0 < W.r B)
    (h : (A * B).full = ⊥) : A.full = ⊥ := by
  have t : W.Tor (A * B) := W.tor_iff.mpr (by rw [← W.η.cut_fullT,h,W.η.cut_bot])
  have a := (W.tor_mul.mp t).resolve_right p.ne'
  have d : W.d (A * B) = 0 := by rw [d,h,W.charge.zero]
  rw [W.d_mul' _ b,a.r_eq,zero_mul,zero_add] at d
  exact a.full_eq_bot ((mul_eq_zero.mp d).resolve_right p.ne').le

private theorem refl_cut_bundle (hu : U ≤ A.full) (b : W.Bundle B) (p : 0 < W.r B)
    (h : U * B.full = ⊥) : U = ⊥ := by
  have m := b.flat.mono_mul_id (mono_incl A U)
  have e : ((A.sub U) * B).full = ⊥ := by
    apply (m.map_inj (by exact Eq.mpr (congrArg (fun x => full (sub A U * B) ≤ full x) (Eq.trans (src_mul (Ob.incl A U) (Ob.id B)) (Eq.trans (congrArg (fun x => x * src (Ob.id B)) (src_incl A U)) (congrArg (fun x => sub A U * x) (src_id B))))) (le_refl (full (sub A U * B)))) bot_le).mp
    (focus (rewrite [map_full, map_bot, im_mul, im_id, im_incl hu,h]; rotate_left; exact Eq.trans (src_mul (Ob.incl A U) (Ob.id B)) (Eq.trans (congrArg (fun x => x * src (Ob.id B)) (src_incl A U)) (congrArg (fun x => sub A U * x) (src_id B))); with_reducible rfl))
  rw [← im_incl hu, ← map_full (src_incl A U),
    W.refl_bundle b p e,map_bot]

theorem mul_full_eq_bot (hu : U ≤ A.full) (p : 0 < W.r B) :
    U * B.full = ⊥ ↔ U = ⊥ := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  obtain ⟨V,hv,t,b⟩ := W.exists_torsion B
  apply W.refl_cut_bundle hu b
  · simpa [W.r_quot hv,t]
  · (focus (rewrite [← Ob.tgt_proj B V, ← (Ob.epi_proj B V).im, ← map_full (Ob.src_proj B V),
      ← map_id_mul hu, h, map_bot]; rotate_left; exact Eq.mpr (congrArg (fun x => full B ≤ full x) (Ob.src_proj B V)) (le_refl (full B)); with_reducible rfl))

theorem mul_full_le_mul_full (hu : U ≤ A.full) (hv : V ≤ A.full) (p : 0 < W.r B) :
    U * B.full ≤ V * B.full ↔ U ≤ V := by
  constructor
  · intro h
    have e := (A.proj V * B.id).map_mono h
    (focus (rewrite [map_mul_id,map_mul_id,map_proj_self,Cut.bot_mul_cut,le_bot_iff,
      W.mul_full_eq_bot (A := A.quot V) _ p,map_eq_bot_iff,ker_proj hv] at e; rotate_left; exact le_trans hu (Eq.mpr (congrArg (fun x => full A ≤ full x) (Ob.src_proj A V)) (le_refl (full A))); exact le_trans (map_le_full (Ob.proj A V) U) (Eq.mpr (congrArg (fun x => full x ≤ full (quot A V)) (Ob.tgt_proj A V)) (le_refl (full (quot A V)))); exact le_trans hv (Eq.mpr (congrArg (fun x => full A ≤ full x) (Ob.src_proj A V)) (le_refl (full A))); exact le_refl (full B); exact le_trans hu (Eq.mpr (congrArg (fun x => full A ≤ full x) (Ob.src_proj A V)) (le_refl (full A))); exact le_refl (full B)))
    exact e
  · exact fun h => mul_le_mul_left h _

theorem full_mul_le_full_mul (hu : U ≤ A.full) (hv : V ≤ A.full) (p : 0 < W.r B) :
    B.full * U ≤ B.full * V ↔ U ≤ V := by
  (focus (rewrite [← (mono_swap B A).map_le_map_iff,map_swap_mul,map_swap_mul]; rotate_left; exact le_refl (full B); exact hv; exact le_refl (full B); exact hu; exact Eq.mpr (congrArg (fun x => full B * U ≤ full x) (src_swap B A)) (Cut.mul_le_full (le_refl (full B)) hu)))
  exact W.mul_full_le_mul_full hu hv p

theorem full_mul_eq_bot (hu : U ≤ A.full) (p : 0 < W.r B) :
    B.full * U = ⊥ ↔ U = ⊥ := by
  simpa using W.full_mul_le_full_mul hu bot_le p

namespace Bundle
variable {W}

theorem mul_flip (h : W.Bundle (A * B)) : W.Bundle (B * A) :=
  h.of_iso (swap_on ..) (iso_swap ..)

theorem of_mul_left (h : W.Bundle (A * B)) (p : 0 < W.r B) : W.Bundle A := by
  rw [W.bundle_iff]
  intro U hu e
  have t := (W.tor_sub hu).mpr e
  have z := h.eq_zero_of_tor (f := A.incl U * B.id) (by exact Iff.mpr on_iff ⟨Eq.trans (src_mul (Ob.incl A U) (Ob.id B)) (Eq.trans (congrArg (fun x => x * src (Ob.id B)) (src_incl A U)) (congrArg (fun x => Ob.sub A U * x) (src_id B))), Eq.trans (tgt_mul (Ob.incl A U) (Ob.id B)) (Eq.trans (congrArg (fun x => x * tgt (Ob.id B)) (tgt_incl A U)) (congrArg (fun x => A * x) (tgt_id B)))⟩) (t.mul_right B)
  apply (W.mul_full_eq_bot hu p).mp
  rw [← im_incl hu, ← im_id B, ← im_mul,z,im_zero]

theorem of_mul_right (h : W.Bundle (A * B)) (p : 0 < W.r A) : W.Bundle B :=
  h.mul_flip.of_mul_left p

theorem of_mul (h : W.Bundle (A * B)) (ne : (A * B).full ≠ ⊥) : W.Bundle A ∧ W.Bundle B := by
  have p := h.r_pos' ne
  rw [W.r_mul] at p
  exact ⟨h.of_mul_left (pos_of_mul_pos_right p (W.r_nonneg _)),
    h.of_mul_right (pos_of_mul_pos_left p (W.r_nonneg _))⟩

end Bundle

instance : W.C.EnoughFlat where
  cover X := by
    obtain ⟨p,t,b,e⟩ := W.exists_cover X
    exact ⟨p,t,e,b.flat⟩

end Conjectures.Bsd.SeedC03.Coh
end
-- Cat.Tensor.RectTemplate
section
namespace Conjectures.Bsd.SeedC03.Sheet

structure RectTemplate (C : Sheet) [C.Tensor] where
  op : C.Ob → C.Ob → C.Cut → C.Cut → C.Cut
  unit {X : C.Ob} {U : C.Cut} : U ≤ X.full → op X 1 U (1 : C.Ob).full = U
  assoc {X Y Z : C.Ob} {U V W : C.Cut} :
    U ≤ X.full → V ≤ Y.full → W ≤ Z.full →
    op (X*Y) Z (op X Y U V) W = op X (Y*Z) U (op Y Z V W)
  full (X Y) : op X Y X.full Y.full = (X*Y).full
  sup {X Y : C.Ob} {U V W : C.Cut} :
    U ≤ X.full → V ≤ X.full → W ≤ Y.full →
    op X Y (U ⊔ V) W = op X Y U W ⊔ op X Y V W
  map {f g : C.Arr} {U V : C.Cut} :
    U ≤ f.src.full → V ≤ g.src.full →
    (f*g).map (op f.src g.src U V) = op f.tgt g.tgt (f.map U) (g.map V)
  swap {X Y : C.Ob} {U V : C.Cut} :
    U ≤ X.full → V ≤ Y.full → (X.swap Y).map (op X Y U V) = op Y X V U

namespace RectTemplate
open Ob Arr Cut

variable {C : Sheet} [C.Tensor]
  (t : C.RectTemplate)
  {X Y : C.Ob} {U V W : C.Cut}

theorem le_full (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    t.op X Y U V ≤ (X*Y).full := by
  rw [← t.swap hv hu, ← tgt_swap Y X]
  exact map_le_full ..

theorem unit_left (hu : U ≤ X.full) : t.op 1 X (1 : C.Ob).full U = U := by
  rw [← t.swap hu le_rfl, t.unit hu, swap_one_right, map_id, inf_of_le_left hu]

theorem bot_left (X : C.Ob) (hv : V ≤ Y.full) : t.op X Y ⊥ V = ⊥ := by
  have h := t.map (f := X.zero X) (g := Y.id) bot_le hv
  rw [zero_mul_arr, map_zero_arr, map_zero_arr, map_id, inf_of_le_left hv] at h
  exact h.symm

theorem bot_right (hu : U ≤ X.full) (Y : C.Ob) : t.op X Y U ⊥ = ⊥ := by
  rw [← t.swap bot_le hu, t.bot_left _ hu, map_bot]

theorem sup_right (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    t.op X Y U (V ⊔ W) = t.op X Y U V ⊔ t.op X Y U W := by
  rw [← t.swap (sup_le hv hw) hu, t.sup hv hw hu, map_sup, t.swap hv hu, t.swap hw hu]

def product (U V : C.Cut) : C.Cut :=
  extend (fun X P => extend (fun Y Q => t.op X Y P Q) V) U

private theorem extend_bot_left (V : C.Cut) (X : C.Ob) :
    extend (fun Y Q => t.op X Y ⊥ Q) V = ⊥ := by
  apply bot_unique
  exact Finset.sup_le fun Y _ => (t.bot_left X (Y := Y) inf_le_right).le

theorem product_le :
    t.product U V ≤ W ↔
    ∀ X Y, t.op X Y (U ⊓ X.full) (V ⊓ Y.full) ≤ W := by
  rw [product, extend_le _ (t.extend_bot_left V)]
  apply forall_congr'
  intro X
  exact extend_le _ (t.bot_right inf_le_right)

theorem product_single (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    t.product U V = t.op X Y U V := by
  rw [product, extend_single _ (t.extend_bot_left V) hu]
  exact extend_single _ (t.bot_right hu) hv

theorem bot_product (V : C.Cut) : t.product ⊥ V = ⊥ := extend_bot _

theorem product_bot (U : C.Cut) : t.product U ⊥ = ⊥ := by
  apply bot_unique
  rw [product_le]
  intro X Y
  rw [bot_inf_eq, t.bot_right inf_le_right]

theorem sup_product (U V W : C.Cut) :
    t.product (U ⊔ V) W = t.product U W ⊔ t.product V W := by
  apply eq_of_forall_ge_iff
  intro T
  rw [sup_le_iff, product_le, product_le, product_le, ← forall_and]
  apply forall_congr'
  intro X
  rw [← forall_and]
  apply forall_congr'
  intro Y
  rw [sup_inf_full_distrib, t.sup inf_le_right inf_le_right inf_le_right, sup_le_iff]

theorem product_sup (U V W : C.Cut) :
    t.product U (V ⊔ W) = t.product U V ⊔ t.product U W := by
  apply eq_of_forall_ge_iff
  intro T
  rw [sup_le_iff, product_le, product_le, product_le, ← forall_and]
  apply forall_congr'
  intro X
  rw [← forall_and]
  apply forall_congr'
  intro Y
  rw [sup_inf_full_distrib, t.sup_right inf_le_right inf_le_right inf_le_right, sup_le_iff]

theorem product_assoc (U V W : C.Cut) :
    t.product (t.product U V) W = t.product U (t.product V W) := by
  induction U using induction_sup with
  | sup _ _ ih₁ ih₂ => rw [sup_product, sup_product, sup_product, ih₁, ih₂]
  | single X U hu =>
    induction V using induction_sup with
    | sup _ _ ih₁ ih₂ =>
      rw [product_sup, sup_product, sup_product, product_sup, ih₁, ih₂]
    | single Y V hv =>
      induction W using induction_sup with
      | sup _ _ ih₁ ih₂ => rw [product_sup, product_sup, product_sup, ih₁, ih₂]
      | single Z W hw =>
        rw [t.product_single hu hv, t.product_single hv hw,
            t.product_single (t.le_full hu hv) hw,
            t.product_single hu (t.le_full hv hw), t.assoc hu hv hw]

abbrev rectangle : C.Rectangle where
  cutMonoid := {
    mul := t.product
    one := (1 : C.Ob).full
    mul_assoc := t.product_assoc
    one_mul := by
      intro U
      change t.product (1 : C.Ob).full U = _
      induction U using induction_sup with
      | sup _ _ ih₁ ih₂ => rw [product_sup, ih₁, ih₂]
      | single _ _ hu => rw [t.product_single le_rfl hu, t.unit_left hu]
    mul_one := by
      intro U
      change t.product U (1 : C.Ob).full = _
      induction U using induction_sup with
      | sup _ _ ih₁ ih₂ => rw [sup_product, ih₁, ih₂]
      | single _ _ hu => rw [t.product_single hu le_rfl, t.unit hu]
  }
  full_one := rfl
  full_mul X Y := by
    change _ = t.product X.full Y.full
    rw [t.product_single le_rfl le_rfl, t.full]
  bot_mul := t.bot_product
  mul_bot := t.product_bot
  sup_mul := t.sup_product
  mul_sup := t.product_sup
  map_mul {f g U V} hu hv := by
    change (f*g).map (t.product U V) = t.product (f.map U) (g.map V)
    rw [t.product_single hu hv, t.product_single (map_le_full ..) (map_le_full ..), t.map hu hv]
  map_swap {X Y U V} hu hv := by
    change (X.swap Y).map (t.product U V) = t.product V U
    rw [t.product_single hu hv, t.product_single hv hu, t.swap hu hv]

theorem mul_eq (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    letI := t.rectangle
    U * V = t.op X Y U V :=
  t.product_single hu hv

end RectTemplate
end Conjectures.Bsd.SeedC03.Sheet
end
-- Cat.Tensor.Reg
section
namespace Conjectures.Bsd.SeedC03.Sheet
open Arr Ob Cut

variable {C : Sheet} [C.Tensor]
  {f g : C.Arr} {X Y : C.Ob} {U V W : C.Cut}

namespace Reg

variable [C.Reg]

def product (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  (X.incl U * Y.incl V).im

variable (e : ∀ f g : C.Arr, f.Epi → g.Epi → (f*g).Epi)
include e

theorem product_im (hf : f.tgt = X) (hg : g.tgt = Y) :
    product X Y f.im g.im = (f*g).im := by
  obtain ⟨u,t,a,c⟩ :=
    (mono_incl X f.im).exists_epi_over (f := f) (by (focus (rename_i auxH0; exact Eq.trans hf (Eq.symm (tgt_incl X (im f)))))) (im_incl (by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => full x ≤ full X) hf) (le_refl (full X))))).symm
  obtain ⟨v,s,b,d⟩ :=
    (mono_incl Y g.im).exists_epi_over (f := g) (by (focus (rename_i auxH0; exact Eq.trans hg (Eq.symm (tgt_incl Y (im g)))))) (im_incl (by exact le_trans (im_le_full g) (Eq.mpr (congrArg (fun x => full x ≤ full Y) hg) (le_refl (full Y))))).symm
  conv => rhs; rw [← c, ← d]
  (focus (rewrite [comp_mul_comp, (e _ _ a b).im_comp]; rotate_left; (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (tgt_mul u v) (Eq.trans (congrArg (fun x => x * tgt v) (Eq.trans t (src_incl X (im f)))) (congrArg (fun x => sub X (im f) * x) (Eq.trans s (src_incl Y (im g)))))) (Eq.symm (Eq.trans (src_mul (Ob.incl X (im f)) (Ob.incl Y (im g))) (Eq.trans (congrArg (fun x => x * src (Ob.incl Y (im g))) (src_incl X (im f))) (congrArg (fun x => sub X (im f) * x) (src_incl Y (im g)))))))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans t (src_incl X (im f))) (Eq.symm (src_incl X (im f))))); (focus (rename_i auxH0; exact Eq.trans (Eq.trans s (src_incl Y (im g))) (Eq.symm (src_incl Y (im g)))))))
  rfl

omit [C.Tensor] e in
theorem exists_im (hu : U ≤ X.full) :
    ∃ f : C.Arr, f.tgt = X ∧ f.im = U :=
  ⟨_,tgt_incl X U,im_incl hu⟩

def template : C.RectTemplate where
  op := product
  unit {X U} hu := by
    obtain ⟨f,tf,rfl⟩ := exists_im hu
    (focus (rewrite [← im_id, product_im e, id_one, mul_one]; rotate_left; exact tf; (focus (rename_i auxH3 _ _ _; exact tgt_id 1)); with_reducible rfl))
  assoc {X Y Z U V W} hu hv hw := by
    obtain ⟨f,tf,rfl⟩ := exists_im hu
    obtain ⟨g,tg,rfl⟩ := exists_im hv
    obtain ⟨h,th,rfl⟩ := exists_im hw
    (focus (rewrite [product_im e, product_im e, product_im e, product_im e, mul_assoc]; rotate_left; exact tf; (focus (rename_i auxH5 _ _ _ _ _; exact Eq.trans (tgt_mul g h) (Eq.trans (congrArg (fun x => x * tgt h) tg) (congrArg (fun x => Y * x) th)))); exact tg; exact th; (focus (rename_i auxH5 _ _ _ _ _; exact Eq.trans (tgt_mul f g) (Eq.trans (congrArg (fun x => x * tgt g) tf) (congrArg (fun x => X * x) tg)))); exact th; exact tf; exact tg; with_reducible rfl))
  full X Y := by
    (focus (rewrite [← im_id X, ← im_id Y, product_im e, ← id_mul, im_id]; rotate_left; exact tgt_id X; exact tgt_id Y; with_reducible rfl))
  sup {X Y U V W} hu hv hw := by
    obtain ⟨f,tf,rfl⟩ := exists_im hu
    obtain ⟨g,tg,rfl⟩ := exists_im hv
    obtain ⟨h,th,rfl⟩ := exists_im hw
    (focus (rewrite [← im_copair, product_im e, product_im e, product_im e, im_copair_mul]; rotate_left; exact Eq.trans tf (Eq.symm tg); exact tg; exact th; exact tf; exact th; exact Eq.trans (tgt_copair f g) tf; exact th; exact Eq.trans tf (Eq.symm tg); with_reducible rfl))

  map {f g U V} hu hv := by
    obtain ⟨u,tu,rfl⟩ := exists_im hu
    obtain ⟨v,tv,rfl⟩ := exists_im hv
    (focus (rewrite [product_im e, ← im_comp, ← im_comp, ← im_comp, product_im e, comp_mul_comp]; rotate_left; exact tu; exact tv; exact tgt_comp f u; exact tgt_comp g v; exact tu; exact tv; with_reducible rfl))
  swap {X Y U V} hu hv := by
    obtain ⟨f,tf,rfl⟩ := exists_im hu
    obtain ⟨g,tg,rfl⟩ := exists_im hv
    (focus (rewrite [product_im e, ← im_comp, swap_nat_of_tgt, product_im e, (epi_swap ..).im_comp]; rotate_left; (focus (rename_i auxH5 _ _ _ _ _; exact Eq.trans (tgt_swap (src f) (src g)) (Eq.symm (src_mul g f)))); exact tg; exact tf; exact tf; exact tg; exact tf; exact tg; with_reducible rfl))

end Reg


abbrev regRectangleOfEpi [C.Reg]
    (e : ∀ f g : C.Arr, f.Epi → g.Epi → (f*g).Epi) : C.Rectangle :=
  (Reg.template e).rectangle


abbrev regRectangle (C : Sheet) [C.Tensor] [C.RightExact] [C.Reg] : C.Rectangle :=
  regRectangleOfEpi fun _ _ => Epi.mul

namespace Rectangle

def mul (r : C.Rectangle) (U V : C.Cut) : C.Cut :=
  let := r
  U * V

theorem ext (r s : C.Rectangle)
    (h : ∀ (X Y : C.Ob) (U V : C.Cut), U ≤ X.full → V ≤ Y.full →
      r.mul U V = s.mul U V) : r = s := by
  suffices hc : @Rectangle.cutMonoid _ _ r = @Rectangle.cutMonoid _ _ s by
    cases r; cases s; cases hc; rfl
  apply Monoid.ext
  funext U V
  induction U using induction_sup with
  | sup A B ih ik =>
    exact (@Rectangle.sup_mul _ _ r A B V).trans ((congrArg₂ (· ⊔ ·) ih ik).trans
      (@Rectangle.sup_mul _ _ s A B V).symm)
  | single X U hu =>
    induction V using induction_sup with
    | sup A B ih ik =>
      exact (@Rectangle.mul_sup _ _ r U A B).trans ((congrArg₂ (· ⊔ ·) ih ik).trans
        (@Rectangle.mul_sup _ _ s U A B).symm)
    | single Y V hv => exact h _ _ _ _ hu hv

instance [C.Reg] : Subsingleton C.Rectangle where
  allEq r s := by
    apply ext
    intro X Y U V hu hv
    obtain ⟨f,_,rfl⟩ := Reg.exists_im hu
    obtain ⟨g,_,rfl⟩ := Reg.exists_im hv
    exact (@im_mul _ _ r f g).symm.trans (@im_mul _ _ s f g)

end Rectangle

omit [C.Tensor] in
theorem Arr.comap_im_via_ker (t : f.tgt = g.tgt) :
    f.comap g.im = (f.src.fst g.src).map (f.copair g).ker := by
  apply Cut.ext
  intro x
  rw [mem_comap, mem_map]
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨y,_,e⟩ := mem_im.mp hy
    refine ⟨f.src.zip g.src x (-y), mem_ker.mpr ⟨zip_mem .., ?_⟩, ?_⟩
    · rw [copair_zip rfl rfl t, map_neg, e, add_neg_cancel]
    · rw [fst_zip, id_apply hx]
  · rintro ⟨z,hz,rfl⟩
    refine ⟨fst_mem .., ?_⟩
    obtain ⟨_,e⟩ := mem_ker.mp hz
    rw [copair_apply t, add_eq_zero_iff_eq_neg] at e
    rw [e]
    exact neg_mem _ (apply_mem_im ..)

variable [C.Reg] [C.Rectangle]

theorem Ob.Flat.ker_mul_id (s : Y.Flat) (f : C.Arr) :
    (f * Y.id).ker = f.ker * Y.full := by
  have p : Exact (f.src.incl f.ker) f := ⟨tgt_incl .., im_incl (by exact ker_le_full f)⟩
  rw [← (s p).eq, im_mul, p.eq, im_id]

theorem Ob.Flat.ker_id_mul (s : Y.Flat) (f : C.Arr) :
    (Y.id * f).ker = Y.full * f.ker := by
  rw [← swap_map_ker_mul, s.ker_mul_id, src_id]
  (focus (rewrite [map_swap_mul]; rotate_left; exact ker_le_full f; exact le_refl (full Y); with_reducible rfl))

namespace Ob.Flat

theorem comap_mul_id (s : Y.Flat) (hu : U ≤ f.tgt.full) :
    (f * Y.id).comap (U * Y.full) = f.comap U * Y.full := by
  obtain ⟨g,t,rfl⟩ := Reg.exists_im hu
  have h : g.im * Y.full = (g * Y.id).im := by rw [im_mul, im_id]
  (focus (rewrite [h, comap_im_via_ker t.symm, ← map_mul_id _ le_rfl, ← s.ker_mul_id,
       copair_mul rfl rfl (src_id _) t.symm, ← fst_plusMul, map_comp,
       ker_comp, (epi_plusMul ..).map_comap, comap_im_via_ker]; rotate_left; (focus (rename_i auxH2 _ _; exact Eq.trans (Eq.trans (tgt_mul f (id Y)) (congrArg (fun x => tgt f * x) (tgt_id Y))) (Eq.symm (Eq.trans (tgt_mul g (id Y)) (Eq.trans (congrArg (fun x => x * tgt (id Y)) t) (congrArg (fun x => tgt f * x) (tgt_id Y))))))); (focus (rename_i auxH2 _ _; exact le_trans (ker_le_full (copair (f * id Y) (g * id Y))) (Eq.mpr (Eq.trans (congrArg (fun x => full x ≤ full (tgt (plusMul (src f) (src g) Y))) (Eq.trans (src_copair (f * id Y) (g * id Y)) (Eq.trans (congrArg (fun x => HasPlus.plus x (src (g * id Y))) (Eq.trans (src_mul f (id Y)) (congrArg (fun x => src f * x) (src_id Y)))) (congrArg (fun x => HasPlus.plus (src f * Y) x) (Eq.trans (src_mul g (id Y)) (congrArg (fun x => src g * x) (src_id Y))))))) (congrArg (fun x => full (HasPlus.plus (src f * Y) (src g * Y)) ≤ full x) (tgt_plusMul (src f) (src g) Y))) (le_refl (full (HasPlus.plus (src f * Y) (src g * Y))))))); (focus (rename_i auxH2 _ _; exact Eq.trans (tgt_plusMul (src f) (src g) Y) (Eq.symm (Eq.trans (src_copair (f * id Y) (g * id Y)) (Eq.trans (congrArg (fun x => HasPlus.plus x (src (g * id Y))) (Eq.trans (src_mul f (id Y)) (congrArg (fun x => src f * x) (src_id Y)))) (congrArg (fun x => HasPlus.plus (src f * Y) x) (Eq.trans (src_mul g (id Y)) (congrArg (fun x => src g * x) (src_id Y))))))))); exact le_trans (ker_le_full (copair f g)) (Eq.mpr (Eq.trans (congrArg (fun x => full x ≤ full (src (fst (src f) (src g)))) (src_copair f g)) (congrArg (fun x => full (HasPlus.plus (src f) (src g)) ≤ full x) (src_fst (src f) (src g)))) (le_refl (full (HasPlus.plus (src f) (src g)))))))
  rw [src_mul, src_mul, src_id]

theorem comap_id_mul (s : X.Flat) (hu : U ≤ f.tgt.full) :
    (X.id * f).comap (X.full * U) = X.full * f.comap U := by
  have h := swap_map_comap_mul f X.id (U * X.full)
  rw [s.comap_mul_id hu, src_id, tgt_id, map_swap_mul (by exact comap_le_full f U) le_rfl,
      map_swap_mul hu le_rfl] at h
  exact h.symm

theorem inf_mul_full (s : Y.Flat) (hu : U ≤ X.full) (hv : V ≤ X.full) :
    (U ⊓ V) * Y.full = U * Y.full ⊓ V * Y.full := by
  obtain ⟨f,t,rfl⟩ := Reg.exists_im hu
  (focus (rewrite [← map_comap, ← map_mul_id _ le_rfl, ← s.comap_mul_id, map_comap, im_mul, im_id]; rotate_left; exact le_trans hv (Eq.mpr (congrArg (fun x => full X ≤ full x) t) (le_refl (full X))); exact comap_le_full f V; with_reducible rfl))

theorem full_mul_inf (s : X.Flat) (hu : U ≤ Y.full) (hv : V ≤ Y.full) :
    X.full * (U ⊓ V) = X.full * U ⊓ X.full * V := by
  rw [← map_swap_mul (inf_le_left.trans hu) le_rfl, s.inf_mul_full hu hv,
      (mono_swap ..).map_inf, map_swap_mul hu le_rfl, map_swap_mul hv le_rfl]

end Ob.Flat

omit [C.Reg] in
theorem Arr.map_id_mul_full (g : C.Arr) (hu : U ≤ X.full) :
    (X.id * g).map (U * g.src.full) = U * g.im := by
  rw [map_id_mul hu le_rfl, map_full rfl]

omit [C.Reg] in
theorem Arr.map_mul_id_full (f : C.Arr) (hv : V ≤ Y.full) :
    (f * Y.id).map (f.src.full * V) = f.im * V := by
  rw [map_mul_id le_rfl hv, map_full rfl]

theorem Arr.inf_mul_im (s : g.src.Flat) (m : (X.id * g).Mono)
    (hu : U ≤ X.full) (hv : V ≤ X.full) :
    (U ⊓ V)*g.im = U*g.im ⊓ V*g.im := by
  rw [← map_id_mul_full g (inf_le_left.trans hu),
      s.inf_mul_full hu hv, m.map_inf, map_id_mul_full g hu, map_id_mul_full g hv]

theorem Arr.comap_mul_im (s : g.src.Flat) (m : (f.tgt.id * g).Mono)
    (hu : U ≤ f.tgt.full) :
    f.comap U * g.im =
      f.src.full * g.im ⊓ (f * g.tgt.id).comap (U * g.im) := by
  have h : f.src.full * g.im = (f.src.id * g).im := by rw [im_mul, im_id]
  (focus (rewrite [h, ← map_comap, ← comap_comp, cylinder_comm, comap_comp,
       ← map_id_mul_full g hu, m.comap_map, s.comap_mul_id, map_id_mul_full]; rotate_left; exact comap_le_full f U; exact hu; (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => U * full (src g) ≤ full x) (Eq.trans (src_mul (Ob.id (tgt f)) g) (congrArg (fun x => x * src g) (src_id (tgt f))))) (mul_le_full hu (le_refl (full (src g)))))); (focus (rename_i auxH2 _ _; exact Eq.trans (Eq.trans (tgt_mul f (Ob.id (src g))) (congrArg (fun x => tgt f * x) (tgt_id (src g)))) (Eq.symm (Eq.trans (src_mul (Ob.id (tgt f)) g) (congrArg (fun x => x * src g) (src_id (tgt f))))))); (focus (rename_i auxH2 _ _; exact Eq.trans (Eq.trans (tgt_mul (Ob.id (src f)) g) (congrArg (fun x => x * tgt g) (tgt_id (src f)))) (Eq.symm (Eq.trans (src_mul f (Ob.id (tgt g))) (congrArg (fun x => src f * x) (src_id (tgt g))))))); with_reducible rfl))

instance [C.Biexact] : C.FlatRects where
  inf_mul {X Y U V W} hu hv hw := by
    rw [← im_incl hw]
    exact inf_mul_im (by (focus (rename_i auxH8 _ _ _ _ _ auxH2 _ auxH0; exact flat (src (incl Y W))))) (by (focus (rename_i auxH8 _ _ _ _ _ auxH2 _ auxH0; exact Mono.mul (Iso.mono (iso_id X)) (mono_incl Y W)))) hu hv
  comap_mul {f Y U V} hu hv := by
    rw [← im_incl hv, comap_mul_im (by (focus (rename_i auxH7 _ _ _ _ auxH2 _ auxH0; exact flat (src (incl Y V))))) (by (focus (rename_i auxH7 _ _ _ _ auxH2 _ auxH0; exact Mono.mul (Iso.mono (iso_id (tgt f))) (mono_incl Y V)))) hu, tgt_incl]

omit [C.Reg] in
theorem pureRects_of_coker [C.Coker] [C.FlatRects] : C.PureRects where
  exchange {X Y U V} hu hv := by
    have h := comap_mul_cut (f := X.proj U) bot_le hv
    rw [comap_bot, bot_mul_cut, comap_bot, ker_mul_id, ker_proj hu, src_proj] at h
    exact (inf_comm ..).trans h.symm

instance [C.Biexact] [C.Coker] : C.PureRects := pureRects_of_coker

omit [C.Reg] in
theorem Arr.ker_mul_le (f g : C.Arr) :
    f.ker * g.src.full ≤ (f*g).ker := by
  have h := mul_le_comap_mul f g ⊥ g.tgt.full
  rwa [comap_full rfl, bot_mul_cut, comap_bot, comap_bot] at h

omit [C.Reg] in
theorem Arr.mul_ker_le (f g : C.Arr) :
    f.src.full * g.ker ≤ (f*g).ker := by
  have h := mul_le_comap_mul f g f.tgt.full ⊥
  rwa [comap_full rfl, mul_bot_cut, comap_bot, comap_bot] at h

omit [C.Reg] in
theorem rightExact_of_ker_mul_id
    (h : ∀ g : C.Arr, g.Epi → ∀ X : C.Ob, (g * X.id).ker ≤ g.ker * X.full) :
    C.RightExact where
  epi X _ e := e.mul_of_rectangle X.epi_id
  exact X f g p e := by
    refine ⟨by simp [p.mid], ?_⟩
    rw [im_mul, p.eq, im_id]
    exact le_antisymm (ker_mul_le g X.id) (h g e X)

omit [C.Reg] in
theorem Ob.flat_of_ker_mul_id
    (h : ∀ g : C.Arr, (g * X.id).ker ≤ g.ker * X.full) :
    X.Flat := by
  intro f g p
  refine ⟨by simp [p.mid], ?_⟩
  rw [im_mul, p.eq, im_id]
  exact le_antisymm (ker_mul_le g X.id) (h g)

theorem Arr.Epi.ker_mul_id [C.RightExact] (e : f.Epi) (X : C.Ob) :
    (f * X.id).ker = f.ker * X.full := by
  have p : Exact (f.src.incl f.ker) f := ⟨tgt_incl .., im_incl (by exact ker_le_full f)⟩
  rw [← (p.mul_id_of_epi e X).eq, im_mul, p.eq, im_id]

theorem Arr.Epi.ker_id_mul [C.RightExact] (e : f.Epi) (X : C.Ob) :
    (X.id * f).ker = X.full * f.ker := by
  rw [← swap_map_ker_mul, e.ker_mul_id, src_id]
  (focus (rewrite [map_swap_mul]; rotate_left; exact ker_le_full f; exact le_refl (full X); with_reducible rfl))

namespace Arr.Epi

variable [C.RightExact]

theorem comap_mul_id_mul (e : f.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (U*V) = f.ker * Y.full ⊔ f.comap U * V := by
  have h : U*V = (f * Y.id).map (f.comap U * V) := by
    (focus (rewrite [map_mul_id, e.map_comap]; rotate_left; exact hu; exact comap_le_full f U; exact hv; with_reducible rfl))
  (focus (rewrite [h, comap_map, e.ker_mul_id, inf_of_le_left]; rotate_left; (focus (rename_i auxH3 _ auxH1 _; exact Eq.mpr (congrArg (fun x => comap f U * V ≤ full x) (Eq.trans (src_mul f (Ob.id Y)) (congrArg (fun x => src f * x) (src_id Y)))) (mul_le_full (comap_le_full f U) hv))); with_reducible rfl))

theorem comap_id_mul_mul (e : g.Epi)
    (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (U*V) = X.full * g.ker ⊔ U * g.comap V := by
  have h : U*V = (X.id * g).map (U * g.comap V) := by
    (focus (rewrite [map_id_mul, e.map_comap]; rotate_left; exact hv; exact hu; exact comap_le_full g V; with_reducible rfl))
  (focus (rewrite [h, comap_map, e.ker_id_mul, inf_of_le_left]; rotate_left; (focus (rename_i auxH3 _ auxH1 _; exact Eq.mpr (congrArg (fun x => U * comap g V ≤ full x) (Eq.trans (src_mul (Ob.id X) g) (congrArg (fun x => x * src g) (src_id X)))) (mul_le_full hu (comap_le_full g V)))); with_reducible rfl))

theorem comap_mul_id (e : f.Epi) (hu : U ≤ f.tgt.full) (Y : C.Ob) :
    (f * Y.id).comap (U * Y.full) = f.comap U * Y.full := by
  rw [e.comap_mul_id_mul hu le_rfl,
      sup_of_le_right (mul_le_mul_left (ker_le_comap ..) _)]

theorem comap_id_mul (e : g.Epi) (X : C.Ob) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.full * V) = X.full * g.comap V := by
  rw [e.comap_id_mul_mul le_rfl hv,
      sup_of_le_right (mul_le_mul_right (ker_le_comap ..) _)]

end Arr.Epi

end Conjectures.Bsd.SeedC03.Sheet
end
-- C03.Coh.Gap
section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

variable {Z : W.C.Cut}

theorem gap_nonneg (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) : 0 ≤ W.charge.gap U V := by
  rw [Charge.gap, sub_nonneg]
  apply W.charge_le inf_le_left u
  rw [W.η.cut_infT u v, inf_eq_left.mpr e]

theorem gap_le_gap_right (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (l : V ≤ Z) :
    W.charge.gap U Z ≤ W.charge.gap U V := by
  have h : U ⊓ V ≤ U ⊓ Z := inf_le_inf le_rfl l
  have eq : W.η.cut (U ⊓ V) = W.η.cut U := by rw [W.η.cut_infT u v, inf_eq_left.mpr e]
  exact sub_le_sub_left (W.charge_le h (inf_le_left.trans u)
    (le_antisymm (W.η.cut_mono h) ((W.η.cut_mono inf_le_left).trans_eq eq.symm))) _

theorem gap_le_gap_left (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (l : Z ≤ U) :
    W.charge.gap Z V ≤ W.charge.gap U V := by
  rw [W.charge.gap_eq_sup, W.charge.gap_eq_sup]
  apply sub_le_sub_right
  apply W.charge_le (sup_le_sup_right l V) (sup_le u v)
  rw [W.η.cut_sup, W.η.cut_sup, sup_eq_right.mpr e,
    sup_eq_right.mpr ((W.η.cut_mono l).trans e)]

theorem gap_map_le (u : U ≤ f.src.full) (v : V ≤ f.src.full)
    (e : W.η.cut U ≤ W.η.cut V) :
    W.charge.gap (f.map U) (f.map V) ≤ W.charge.gap U V := by
  rw [W.charge.gap_map f u]
  exact W.gap_le_gap_right u v e ((Arr.map_le_iff_le_comap v).mp le_rfl)

theorem gap_triangle (u : U ≤ A.full) (v : V ≤ A.full) (z : Z ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (d : W.η.cut V ≤ W.η.cut Z) :
    W.charge.gap U Z ≤ W.charge.gap U V + W.charge.gap V Z := by
  calc
    _ ≤ W.charge.gap U (V ⊓ Z) :=
      W.gap_le_gap_right u (inf_le_left.trans v)
        (by rw [W.η.cut_infT v z, inf_eq_left.mpr d]; exact e) inf_le_right
    _ = W.charge.gap U V + W.charge.gap (U ⊓ V) Z := by
      unfold Charge.gap
      rw [sub_add_sub_cancel, inf_assoc]
    _ ≤ _ := add_le_add le_rfl (W.gap_le_gap_left v z d inf_le_right)

theorem gap_mul_full (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (b : W.Bundle B) :
    W.charge.gap (U * B.full) (V * B.full) = W.charge.gap U V * W.r B := by
  rw [W.charge.gap_eq_sup, W.charge.gap_eq_sup, ← Cut.sup_mul_cut,
    W.charge_mul_full (sup_le u v) b, W.charge_mul_full v b, W.η.cut_sup,
    sup_eq_right.mpr e, add_sub_add_left_eq_sub, sub_mul]

theorem gap_mul_swap (u : U ≤ A.full) (v : V ≤ A.full)
    {P Q : W.C.Cut} (p : P ≤ B.full) (q : Q ≤ B.full) :
    W.charge.gap (U * P) (V * Q) = W.charge.gap (P * U) (Q * V) := by
  rw [← Ob.map_swap_mul u p, ← Ob.map_swap_mul v q,
    W.charge.gap_map _ (by exact Eq.mpr (congrArg (fun x => U * P ≤ Ob.full x) (Ob.src_swap A B)) (Cut.mul_le_full u p)), (A.mono_swap B).comap_map (by exact Eq.mpr (congrArg (fun x => V * Q ≤ Ob.full x) (Ob.src_swap A B)) (Cut.mul_le_full v q))]

theorem gap_full_mul (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (b : W.Bundle B) :
    W.charge.gap (B.full * U) (B.full * V) = W.r B * W.charge.gap U V := by
  rw [W.gap_mul_swap le_rfl le_rfl u v, W.gap_mul_full u v e b, mul_comm]

theorem eta_mul_le {P Q : W.C.Cut} (u : U ≤ A.full) (v : V ≤ A.full)
    (p : P ≤ B.full) (q : Q ≤ B.full)
    (e : W.η.cut U ≤ W.η.cut V) (d : W.η.cut P ≤ W.η.cut Q) :
    W.η.cut (U * P) ≤ W.η.cut (V * Q) := by
  have bound := W.η.cut_le_fullT (Cut.mul_le_full u p)
  apply ((W.η.iso_splitT A B).mono.map_le_map_iff (by exact le_trans bound (Eq.mpr (congrArg (fun x => Ob.full (Map.ob (η W) (A * B)) ≤ Ob.full x) (Map.src_split (η W) A B)) (le_refl (Ob.full (Map.ob (η W) (A * B))))))).mp
  rw [W.η.split_cutT u p, W.η.split_cutT v q]
  exact mul_le_mul' e d

theorem gap_mul_im (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (b : W.Bundle f.src) :
    W.charge.gap (U * f.im) (V * f.im) ≤ W.charge.gap U V * W.r f.src := by
  have le := W.eta_mul_le u v (le_refl f.src.full) le_rfl e le_rfl
  rw [← W.gap_mul_full u v e b, ← Arr.map_id_mul_full f u, ← Arr.map_id_mul_full f v]
  exact W.gap_map_le (by exact Eq.mpr (congrArg (fun x => U * Ob.full (Arr.src f) ≤ Ob.full x) (Eq.trans (Arr.src_mul (Ob.id A) f) (congrArg (fun x => x * Arr.src f) (Ob.src_id A)))) (Cut.mul_le_full u (le_refl (Ob.full (Arr.src f))))) (by exact Eq.mpr (congrArg (fun x => V * Ob.full (Arr.src f) ≤ Ob.full x) (Eq.trans (Arr.src_mul (Ob.id A) f) (congrArg (fun x => x * Arr.src f) (Ob.src_id A)))) (Cut.mul_le_full v (le_refl (Ob.full (Arr.src f))))) le

variable {D : W.C.Ob} {p : W.C.Arr}
variable (hp : (Arr.On (p)  (D)  (B))) (d : W.Bundle D) (ep : p.Epi)
include hp d ep

theorem gap_mul_right (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (z : Z ≤ B.full) :
    W.charge.gap (U * Z) (V * Z) ≤ W.charge.gap U V * W.r D := by
  let f := (Arr.comp (p)  (D.incl (p.comap Z)))
  have s : f.src = D.sub (p.comap Z) := by simp [f]
  have b : W.Bundle f.src := by rw [s]; exact d.sub _
  have im : f.im = Z := by
    unfold f
    (focus (rewrite [ Arr.im_comp_incl hp.src, ep.map_comap]; rotate_left; exact le_trans z (Eq.mpr (congrArg (fun x => Ob.full B ≤ Ob.full x) (And.right (Iff.mp Arr.on_iff hp))) (le_refl (Ob.full B))); with_reducible rfl))
  rw [← im]
  apply (W.gap_mul_im u v e b).trans
  rw [s]
  exact mul_le_mul_of_nonneg_left (W.r_mono (D.incl_on _) (by exact Ob.mono_incl D (Arr.comap p Z))) (W.gap_nonneg u v e)

theorem gap_mul_left (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (z : Z ≤ B.full) :
    W.charge.gap (Z * U) (Z * V) ≤ W.r D * W.charge.gap U V := by
  rw [W.gap_mul_swap z z u v, mul_comm]
  exact W.gap_mul_right hp d ep u v e z

theorem d1_mul_right (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U = W.η.cut V) (z : Z ≤ B.full) :
    W.charge.d1 (U * Z) (V * Z) ≤ W.charge.d1 U V * W.r D := by
  rw [Charge.d1, Charge.d1, add_mul]
  exact add_le_add (W.gap_mul_right hp d ep u v e.le z) (W.gap_mul_right hp d ep v u e.ge z)

theorem d1_mul_left (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U = W.η.cut V) (z : Z ≤ B.full) :
    W.charge.d1 (Z * U) (Z * V) ≤ W.r D * W.charge.d1 U V := by
  rw [Charge.d1, Charge.d1, mul_add]
  exact add_le_add (W.gap_mul_left hp d ep u v e.le z) (W.gap_mul_left hp d ep v u e.ge z)

theorem charge_mul_right (u : U ≤ A.full) (e : W.η.cut U = ⊥) (z : Z ≤ B.full) :
    W.charge (U * Z) ≤ W.charge U * W.r D := by
  simpa only [Cut.bot_mul_cut, Charge.gap, inf_bot_eq, W.charge.zero, sub_zero] using
    W.gap_mul_right hp d ep u bot_le (le_of_eq (e.trans W.η.cut_bot.symm)) z

theorem charge_mul_left (u : U ≤ A.full) (e : W.η.cut U = ⊥) (z : Z ≤ B.full) :
    W.charge (Z * U) ≤ W.r D * W.charge U := by
  simpa only [Cut.mul_bot_cut, Charge.gap, inf_bot_eq, W.charge.zero, sub_zero] using
    W.gap_mul_left hp d ep u bot_le (le_of_eq (e.trans W.η.cut_bot.symm)) z

end Conjectures.Bsd.SeedC03.Coh
end
-- C03.Coh.Domain
section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {p q : W.G.Arr}
  {X Y : W.G.Cut} {f g : W.C.Arr}

theorem pair_im_le_graph {S : Sheet} {L M N : S.Ob} {p f g : S.Arr}
    (hp : (Arr.On (p)  (M)  (N))) (hf : (Arr.On (f)  (L)  (M))) (hg : (Arr.On (g)  (L)  (N))) :
    (f.pair g).im ≤ p.graph ↔ (Arr.comp (p)  (f)) = g := by
  constructor
  · intro h
    refine Arr.ext (by exact Eq.trans (Eq.trans (Arr.src_comp p f) (And.left (Iff.mp Arr.on_iff hf))) (Eq.symm (And.left (Iff.mp Arr.on_iff hg)))) (by exact Eq.trans (Eq.trans (Arr.tgt_comp p f) (And.right (Iff.mp Arr.on_iff hp))) (Eq.symm (And.right (Iff.mp Arr.on_iff hg)))) fun x => ?_
    have hx := h ((f.pair g).apply_mem_im x)
    rwa [hf.pair_apply hg, hp.zip_mem_graph (by exact Cut.wt_mem (Arr.apply_mem g x) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full N) (And.right (Iff.mp Arr.on_iff hg))) (le_refl (Ob.full N))))] at hx
  · rintro rfl
    (focus (rewrite [Arr.graph, hp.src]))
    have le := Arr.im_comp_le_im (M.id.pair p) f
    (focus (rewrite [Arr.pair_comp, Arr.id_comp] at le; rotate_left; exact And.right (Iff.mp Arr.on_iff hf); exact Eq.trans (Ob.src_id M) (Eq.symm (And.left (Iff.mp Arr.on_iff hp)))))
    exact le

namespace Below

variable (b : W.Below C A) (i : W.Integral C B p)
include b i

omit [W.Strict] in
theorem on_extension : (Arr.On (p)  (W.η.ob A)  (W.η.ob B)) := by
  rw [← b.eta]; exact i.on

theorem eta_im_pair :
    W.η.cut ((W.incl C A).pair (W.lift C B p)).im = p.graph := by
  (focus (rewrite [W.η.cut_imT, W.η.arr_pairT, b.eta_incl, i.eta_lift, Arr.graph, i.on.src]; rotate_left; exact Eq.trans (src_incl_bundle W C A) (Eq.symm (src_lift W C B p)); with_reducible rfl))

theorem rational : W.Rational A B p :=
  ⟨b.right, i.right, b.on_extension i,
    (b.right.plus i.right).reg_of_eq (by exact le_trans (Arr.im_le_full (Arr.pair (incl W C A) (lift W C B p))) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full (HasPlus.plus A B)) (Eq.trans (Arr.tgt_pair (incl W C A) (lift W C B p)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt (lift W C B p))) (tgt_incl_bundle W C A)) (congrArg (fun x => HasPlus.plus A x) (tgt_lift W C B p))))) (le_refl (Ob.full (HasPlus.plus A B))))) (b.eta_im_pair i)⟩

theorem im_pair_le :
    ((W.incl C A).pair (W.lift C B p)).im ≤ W.sat ((HasPlus.plus (A)  (B))) p.graph :=
  (b.rational i).graph.le_sat (by exact le_trans (Arr.im_le_full (Arr.pair (incl W C A) (lift W C B p))) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full (HasPlus.plus A B)) (Eq.trans (Arr.tgt_pair (incl W C A) (lift W C B p)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt (lift W C B p))) (tgt_incl_bundle W C A)) (congrArg (fun x => HasPlus.plus A x) (tgt_lift W C B p))))) (le_refl (Ob.full (HasPlus.plus A B))))) (b.eta_im_pair i).le

theorem pole_le : W.pole A B p ≤ W.d A - W.d C := by
  rw [pole]
  apply sub_le_sub_left
  have m := b.mono_incl.pair_left (W.lift C B p)
  rw [← W.d_im (by exact Eq.trans (Arr.src_pair (incl W C A) (lift W C B p)) (src_incl_bundle W C A)) m]
  exact W.charge_le_deg (by exact le_trans (Arr.im_le_full (Arr.pair (incl W C A) (lift W C B p))) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full (HasPlus.plus A B)) (Eq.trans (Arr.tgt_pair (incl W C A) (lift W C B p)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt (lift W C B p))) (tgt_incl_bundle W C A)) (congrArg (fun x => HasPlus.plus A x) (tgt_lift W C B p))))) (le_refl (Ob.full (HasPlus.plus A B))))) (b.eta_im_pair i)

end Below

theorem Integral.rational (h : W.Integral A B p) : W.Rational A B p :=
  h.left.below.rational h

namespace Rational
variable (h : W.Rational A B p)
include h

theorem fullCut_fst :
    W.FullCut A ((A.fst B).map (W.sat ((HasPlus.plus (A)  (B))) p.graph)) := by
  have on := h.on
  refine ⟨h.left, by exact le_trans (Arr.map_le_full (Ob.fst A B) (sat W (HasPlus.plus A B) (Arr.graph p))) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full A) (Ob.tgt_fst A B)) (le_refl (Ob.full A))), ?_⟩
  (focus (rewrite [h.graph.eta_map_sat, W.η.arr_fstT, Arr.graph, on.src, ← Arr.im_comp,
    Arr.fst_comp_pair, Ob.im_id]; rotate_left; exact Ob.tgt_id (Map.ob (η W) A); exact And.right (Iff.mp Arr.on_iff on); exact Ob.src_fst A B; with_reducible rfl))

theorem below : W.Below (W.domain A B p) A :=
  h.fullCut_fst.below

theorem im_domain :
    (W.incl (W.domain A B p) A).im = (A.fst B).map (W.sat ((HasPlus.plus (A)  (B))) p.graph) :=
  h.fullCut_fst.im_incl

theorem pair_le (hf : (Arr.On (f)  (C)  (A))) (hg : (Arr.On (g)  (C)  (B))) :
    (f.pair g).im ≤ W.sat ((HasPlus.plus (A)  (B))) p.graph ↔ (Arr.comp (p)  (W.η.arr f)) = W.η.arr g := by
  (focus (rewrite [h.graph.le_sat_iff, W.η.cut_imT, W.η.arr_pairT,
    pair_im_le_graph h.on (W.η.arr_on hf) (W.η.arr_on hg)]; rotate_left; exact Eq.trans (And.left (Iff.mp Arr.on_iff hf)) (Eq.symm (And.left (Iff.mp Arr.on_iff hg))); exact le_trans (Arr.im_le_full (Arr.pair f g)) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full (HasPlus.plus A B)) (Eq.trans (Arr.tgt_pair f g) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt g)) (And.right (Iff.mp Arr.on_iff hf))) (congrArg (fun x => HasPlus.plus A x) (And.right (Iff.mp Arr.on_iff hg)))))) (le_refl (Ob.full (HasPlus.plus A B)))); with_reducible rfl))

theorem im_fst_inc :
    ((Arr.comp (A.fst B)  (W.inc ((HasPlus.plus (A)  (B))) p.graph))).im = (W.incl (W.domain A B p) A).im := by
  rw [Arr.im_comp, h.graph.im_inc, h.im_domain]

theorem mono_fst_inc : ((Arr.comp (A.fst B)  (W.inc ((HasPlus.plus (A)  (B))) p.graph))).Mono := by
  apply h.graph.bundle_pre.mono (by exact Eq.trans (Arr.src_comp (Ob.fst A B) (inc W (HasPlus.plus A B) (Arr.graph p))) (src_inc W (HasPlus.plus A B) (Arr.graph p)))
  apply Arr.mono_of_le
  rw [← Arr.len_im, ← W.η.cut_imT, h.im_fst_inc, h.below.fullCut.eta, Ob.len_full,
    W.η.src_arr, Arr.src_comp, W.src_inc, W.rk_eta, h.graph.r_pre, Arr.len_graph, h.on.src]

theorem pole_eq : W.pole A B p = W.d A - W.d (W.domain A B p) := by
  rw [pole, ← h.graph.d_pre]
  apply congrArg (W.d A - ·)
  rw [← W.d_im (by exact Eq.trans (Arr.src_comp (Ob.fst A B) (inc W (HasPlus.plus A B) (Arr.graph p))) (src_inc W (HasPlus.plus A B) (Arr.graph p))) h.mono_fst_inc, h.im_fst_inc, h.below.charge_im]

theorem integral_comp_iff (i : W.Integral C A q) :
    W.Integral C B ((Arr.comp (p)  (q))) ↔ W.Integral C (W.domain A B p) q := by
  rw [h.below.integral_iff i]
  constructor
  · intro j
    have k := (h.pair_le (W.lift_on C A q) (W.lift_on C B ((Arr.comp (p)  (q))))).mpr
      (by rw [i.eta_lift, j.eta_lift])
    have le := (A.fst B).map_mono k
    (focus (rewrite [← Arr.im_comp, Arr.fst_comp_pair, ← h.im_domain] at le; rotate_left; exact tgt_lift W C A q; exact tgt_lift W C B (Arr.comp p q)))
    exact le
  · intro le
    rw [← h.im_fst_inc] at le
    obtain ⟨s,on,sq⟩ := (Arr.exists_comp_eq_iff h.mono_fst_inc (by exact Eq.trans (tgt_lift W C A q) (Eq.symm (Eq.trans (Arr.tgt_comp (Ob.fst A B) (inc W (HasPlus.plus A B) (Arr.graph p))) (Ob.tgt_fst A B))))).mpr le
    let y := (Arr.comp (W.inc ((HasPlus.plus (A)  (B))) p.graph)  (s))
    have hy : (Arr.On (y)  (C)  ((HasPlus.plus (A)  (B)))) := by unfold y; exact Iff.mpr Arr.on_iff ⟨Eq.trans (Arr.src_comp (inc W (HasPlus.plus A B) (Arr.graph p)) s) (Eq.trans (And.left (Iff.mp Arr.on_iff on)) (src_lift W C A q)), Eq.trans (Arr.tgt_comp (inc W (HasPlus.plus A B) (Arr.graph p)) s) (tgt_inc W (HasPlus.plus A B) (Arr.graph p))⟩
    have k : (Arr.comp (A.fst B)  (y)) = W.lift C A q := sq
    apply W.integral i.left h.right (i := (Arr.comp (A.snd B)  (y))) (by exact Iff.mpr Arr.on_iff ⟨Eq.trans (Arr.src_comp (Ob.snd A B) y) (Eq.trans (Arr.src_comp (inc W (HasPlus.plus A B) (Arr.graph p)) s) (Eq.trans (And.left (Iff.mp Arr.on_iff on)) (src_lift W C A q))), Eq.trans (Arr.tgt_comp (Ob.snd A B) y) (Ob.tgt_snd A B)⟩)
    symm
    rw [← i.eta_lift, ← k]
    apply (h.pair_le (C := C) (by exact Iff.mpr Arr.on_iff ⟨Eq.trans (Arr.src_comp (Ob.fst A B) y) (Eq.trans (Arr.src_comp (inc W (HasPlus.plus A B) (Arr.graph p)) s) (Eq.trans (And.left (Iff.mp Arr.on_iff on)) (src_lift W C A q))), Eq.trans (Arr.tgt_comp (Ob.fst A B) y) (Ob.tgt_fst A B)⟩) (by exact Iff.mpr Arr.on_iff ⟨Eq.trans (Arr.src_comp (Ob.snd A B) y) (Eq.trans (Arr.src_comp (inc W (HasPlus.plus A B) (Arr.graph p)) s) (Eq.trans (And.left (Iff.mp Arr.on_iff on)) (src_lift W C A q))), Eq.trans (Arr.tgt_comp (Ob.snd A B) y) (Ob.tgt_snd A B)⟩)).mp
    rw [Arr.pair_eta hy.tgt, ← h.graph.im_inc]
    exact Arr.im_comp_le_im ..

theorem integral : W.Integral (W.domain A B p) B p := by
  have on := h.on
  have := (h.integral_comp_iff h.below.toIntegral).mpr (W.integral_id h.below.left)
  rwa [h.below.eta, Arr.comp_id on.src] at this

theorem integral_iff (b : W.Below C A) :
    W.Integral C B p ↔ W.Below C (W.domain A B p) := by
  have on := h.on
  have k := h.integral_comp_iff b.toIntegral
  rw [Arr.comp_id (on.src.trans b.eta.symm)] at k
  exact k.trans ⟨Below.mk, Below.toIntegral⟩

theorem pole_nonneg : 0 ≤ W.pole A B p := by
  rw [h.pole_eq]
  exact sub_nonneg.mpr h.below.d_le

theorem pole_le_iff : W.pole A B p ≤ 0 ↔ W.Integral A B p := by
  rw [h.pole_eq, sub_nonpos, h.integral_iff h.left.below]
  refine ⟨fun le => ?_, Below.d_le⟩
  rw [h.below.eq_of_d le]
  exact h.left.below

theorem pole_zero_iff : W.pole A B p = 0 ↔ W.Integral A B p :=
  ⟨fun e => h.pole_le_iff.mp e.le,
    fun i => le_antisymm (h.pole_le_iff.mpr i) h.pole_nonneg⟩

theorem sat_graph :
    W.sat ((HasPlus.plus (A)  (B))) p.graph =
      ((W.incl (W.domain A B p) A).pair (W.lift (W.domain A B p) B p)).im := by
  apply W.sat_eq_of_le (by exact le_trans (Arr.im_le_full (Arr.pair (incl W (domain W A B p) A) (lift W (domain W A B p) B p))) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full (HasPlus.plus A B)) (Eq.trans (Arr.tgt_pair (incl W (domain W A B p) A) (lift W (domain W A B p) B p)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt (lift W (domain W A B p) B p))) (tgt_incl_bundle W (domain W A B p) A)) (congrArg (fun x => HasPlus.plus A x) (tgt_lift W (domain W A B p) B p))))) (le_refl (Ob.full (HasPlus.plus A B))))) (h.below.eta_im_pair h.integral)
  have eq := h.pole_eq
  rw [pole, sub_right_inj] at eq
  rw [eq]
  exact (W.d_im (by exact Eq.trans (Arr.src_pair (incl W (domain W A B p) A) (lift W (domain W A B p) B p)) (src_incl_bundle W (domain W A B p) A)) (h.below.mono_incl.pair_left _)).ge

end Rational

theorem Integral.pole_zero (i : W.Integral A B p) : W.pole A B p = 0 :=
  i.rational.pole_zero_iff.mpr i

theorem Integral.domain_eq (i : W.Integral A B p) : W.domain A B p = A :=
  i.rational.below.antisymm ((i.rational.integral_iff i.left.below).mp i)

namespace Below
variable (b : W.Below C A) (i : W.Integral C B p)
include b i

theorem below_domain : W.Below C (W.domain A B p) :=
  ((b.rational i).integral_iff b).mp i

theorem domain_eq_iff :
    W.domain A B p = C ↔ W.d A - W.d C ≤ W.pole A B p := by
  rw [(b.rational i).pole_eq, sub_le_sub_iff_left]
  exact ⟨fun e => (congrArg _ e).le, fun l => ((b.below_domain i).eq_of_d l).symm⟩

theorem domain_eq (s : W.Saturated ((HasPlus.plus (A)  (B))) ((W.incl C A).pair (W.lift C B p)).im) :
    W.domain A B p = C := by
  rw [b.domain_eq_iff i, pole, s.deg_eq (b.eta_im_pair i),
    W.d_im (show _ = C by exact Eq.trans (Arr.src_pair (incl W C A) (lift W C B p)) (src_incl_bundle W C A)) (b.mono_incl.pair_left _)]

end Below

theorem rational_iff :
    W.Rational A B p ↔ ∃ C, W.Below C A ∧ W.Integral C B p :=
  ⟨fun h => ⟨_, h.below, h.integral⟩, fun ⟨_, b, i⟩ => b.rational i⟩

namespace Rational
variable (h : W.Rational A B p)
include h

section
variable (i : W.Integral C A q)
include i

theorem integral_comap_iff (d : W.Below D C) :
    W.Integral D B ((Arr.comp (p)  (q))) ↔
      (W.incl D C).im ≤ (W.lift C A q).comap (W.incl (W.domain A B p) A).im := by
  (focus (rewrite [h.integral_comp_iff (i.shrink d), d.integral_between h.below i,
    Arr.map_le_iff_le_comap]; rotate_left; exact le_trans (Arr.im_le_full (incl W D C)) (Eq.mpr (Eq.trans (congrArg (fun x => Ob.full x ≤ Ob.full (Arr.src (lift W C A q))) (tgt_incl_bundle W D C)) (congrArg (fun x => Ob.full C ≤ Ob.full x) (src_lift W C A q))) (le_refl (Ob.full C))); with_reducible rfl))

theorem precomp : W.Rational C B ((Arr.comp (p)  (q))) := by
  have k := h.below.fullCut.comap i.left (W.lift_on _ _ q)
  apply k.below.rational
  rw [h.integral_comap_iff i k.below, k.im_incl]

theorem im_domain_precomp :
    (W.incl (W.domain C B ((Arr.comp (p)  (q)))) C).im =
      (W.lift C A q).comap (W.incl (W.domain A B p) A).im := by
  have k := h.below.fullCut.comap i.left (W.lift_on _ _ q)
  have g := h.precomp i
  apply le_antisymm ((h.integral_comap_iff i g.below).mp g.integral)
  rw [← k.im_incl, ← k.below.below_iff g.below, ← g.integral_iff k.below,
    h.integral_comap_iff i k.below, k.im_incl]

theorem pole_precomp :
    W.pole C B ((Arr.comp (p)  (q))) = W.charge.gap (W.lift C A q).im (W.incl (W.domain A B p) A).im := by
  have g := h.precomp i
  (focus (rewrite [g.pole_eq, ← Arr.map_full (W.src_lift C A q), W.charge.gap_map,
    ← h.im_domain_precomp i, Charge.gap, inf_eq_right.mpr (Below.im_le ..),
    W.charge_full, g.below.charge_im]; rotate_left; exact Eq.mpr (congrArg (fun x => Ob.full C ≤ Ob.full x) (src_lift W C A q)) (le_refl (Ob.full C)); with_reducible rfl))

theorem pole_precomp_le : W.pole C B ((Arr.comp (p)  (q))) ≤ W.pole A B p := by
  rw [h.pole_precomp i, h.pole_eq]
  have le := W.gap_le_gap_left (le_refl A.full) h.below.fullCut.le
    (by rw [h.below.fullCut.eta, W.η.cut_fullT])
    (show (W.lift C A q).im ≤ _ by exact le_trans (Arr.im_le_full (lift W C A q)) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full A) (tgt_lift W C A q)) (le_refl (Ob.full A))))
  apply le.trans
  rw [Charge.gap, inf_eq_right.mpr h.below.fullCut.le, W.charge_full, h.below.charge_im]

end

theorem extend (b : W.Below A C) : W.Rational C B p :=
  (h.below.trans b).rational h.integral

theorem pole_extend (b : W.Below A C) :
    W.pole C B p ≤ W.pole A B p + (W.d C - W.d A) := by
  rw [h.pole_eq, add_comm, sub_add_sub_cancel]
  exact (h.below.trans b).pole_le h.integral

theorem comp (k : W.Rational C A q) : W.Rational C B ((Arr.comp (p)  (q))) :=
  (h.precomp k.integral).extend k.below

theorem pole_comp (k : W.Rational C A q) :
    W.pole C B ((Arr.comp (p)  (q))) ≤ W.pole A B p + W.pole C A q := by
  rw [k.pole_eq]
  exact ((h.precomp k.integral).pole_extend k.below).trans
    (add_le_add (h.pole_precomp_le k.integral) le_rfl)

theorem shrink (b : W.Below C A) : W.Rational C B p := by
  have := h.precomp b.toIntegral
  rwa [Arr.comp_id (h.on.src.trans b.eta.symm)] at this

theorem pole_shrink (b : W.Below C A) :
    W.pole C B p ≤ W.pole A B p := by
  have := h.pole_precomp_le b.toIntegral
  rwa [Arr.comp_id (h.on.src.trans b.eta.symm)] at this

theorem neg : W.Rational A B (-p) :=
  h.below.rational h.integral.neg

private theorem pole_neg_le : W.pole A B (-p) ≤ W.pole A B p :=
  h.pole_eq.symm ▸ h.below.pole_le h.integral.neg

theorem pole_neg : W.pole A B (-p) = W.pole A B p := by
  have e : - -p = p := Arr.ext (by exact Eq.refl (Arr.src (- -p))) (by exact Eq.refl (Arr.tgt (- -p))) fun x => by simp
  exact le_antisymm h.pole_neg_le (by simpa only [e] using h.neg.pole_neg_le)

theorem add_integral (k : W.Integral A B q) : W.Rational A B (p + q) :=
  h.below.rational (h.integral.add (k.shrink h.below))

theorem add (k : W.Rational A B q) : W.Rational A B (p + q) :=
  ((h.shrink k.below).add_integral k.integral).extend k.below

theorem pole_add (k : W.Rational A B q) :
    W.pole A B (p + q) ≤ W.pole A B p + W.pole A B q := by
  have g := h.shrink k.below
  have step := (g.add_integral k.integral).pole_extend k.below
  rw [k.pole_eq]
  apply step.trans
  apply add_le_add _ le_rfl
  apply le_trans _ (h.pole_shrink k.below)
  rw [g.pole_eq]
  exact g.below.pole_le (g.integral.add (k.integral.shrink g.below))

theorem sub (k : W.Rational A B q) : W.Rational A B (p - q) :=
  h.add k.neg

theorem pole_sub (k : W.Rational A B q) :
    W.pole A B (p - q) ≤ W.pole A B p + W.pole A B q :=
  (h.pole_add k.neg).trans_eq (by rw [k.pole_neg])

end Rational
end Conjectures.Bsd.SeedC03.Coh
end
