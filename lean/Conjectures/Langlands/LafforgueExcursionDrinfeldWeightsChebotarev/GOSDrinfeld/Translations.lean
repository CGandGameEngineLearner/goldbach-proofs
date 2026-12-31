
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Synchronization
import Mathlib.Data.ZMod.Basic

/-! # Explicit Frobenius descent on finite fibres
For a product of copies of Spec F_q the Weil groups are copies of ℤ.
Each generator translates exactly one coordinate of the fibre.
-/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

namespace Translation
abbrev base : Weil Degrees := ⟨MonoidHom.id _, MonoidHom.id _, fun _ => rfl⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

def shift (ι : Type*) (n : ℕ) : (ι → Degrees) →* Equiv.Perm (ι → ZMod n) where
  toFun d := Equiv.addLeft (fun i => ((d i).toAdd : ZMod n))
  map_one' := by
    ext x i
    change ((0 : ℤ) : ZMod n) + x i = x i
    simp
  map_mul' d e := by
    ext x i
    change (((d i).toAdd + (e i).toAdd : ℤ) : ZMod n) + x i = _ + (_ + x i)
    rw [Int.cast_add, add_assoc]
    rfl

def fibre (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) [NeZero n] :
    Legs (fun _ : ι => base) (Equiv.Perm (ι → ZMod n)) :=
  Legs.restrict _ (shift ι n) (Set.toFinite _)

theorem partial_shift (i : ι) (x : ι → ZMod n) (j : ι) :
    (fibre ι n).phi i x j = if j = i then 1 + x j else x j := by
  rw [← Legs.partial_frob, fibre, Legs.action_restrict]
  change (((Pi.mulSingle (M := fun _ => Degrees) i base.frob j).toAdd : ℤ) : ZMod n) + x j = _
  rw [Pi.mulSingle_apply]
  split
  · change ((1 : ℤ) : ZMod n) + _ = _
    simp
  · change ((0 : ℤ) : ZMod n) + _ = _
    simp

theorem simultaneous (x : ι → ZMod n) (i : ι) :
    (fibre ι n).action (fun _ => step) x i = 1 + x i := by
  rw [fibre, Legs.action_restrict]
  change ((1 : ℤ) : ZMod n) + _ = _
  simp

theorem equivariant (s : Equiv.Perm ι) (i : ι) (x : ι → ZMod n) :
    (fibre ι n).phi (s i) (x ∘ s.symm) = ((fibre ι n).phi i x) ∘ s.symm := by
  funext j
  simp only [Function.comp_apply, partial_shift, Equiv.symm_apply_eq]

theorem two (x : Fin 2 → ZMod 5) :
    ((fibre (Fin 2) 5).phi 0 * (fibre (Fin 2) 5).phi 1) x = fun i => 1 + x i := by
  funext i
  rw [Equiv.Perm.mul_apply, partial_shift, partial_shift]
  split_ifs <;> first | rfl | omega

theorem three (x : Fin 3 → ZMod 5) :
    ((fibre (Fin 3) 5).phi 2 * (fibre (Fin 3) 5).phi 0 * (fibre (Fin 3) 5).phi 1) x =
      (fibre (Fin 3) 5).action (fun _ => step) x := by
  funext i
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, partial_shift, partial_shift,
    partial_shift, simultaneous]
  split_ifs <;> first | rfl | omega

end Translation
end LanglandsGaloisGeo.GOSDrinfeld
