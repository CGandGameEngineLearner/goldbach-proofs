import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Entropy2
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Alphabet
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows2

/- Finite-alphabet realization using openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
Adapted to the verified BSD exports under Apache-2.0. -/

noncomputable section FromColdRecode

section

noncomputable section

namespace Conjectures.Bsd.BookModel.Print

open Conjectures.Bsd.SeedC03.HeckeWeil Ent G

variable {I : Type 1}

abbrev traceRow (n : I → ℕ) (A : Reg .single) : Rows I where
  carrier i := Fin (n i ^ 2) → A ()
  fin i := Fintype.ofFinite (Fin (n i ^ 2) → A ())
  ne _ := ⟨fun _ => 0⟩

variable [Nonempty I]

abbrev traceRows (n : I → ℕ) :
    Recode (Ent.frame .single) (Rows.frame I) where
  obj := traceRow n
  map g := fun i => (Equiv.refl (Fin (n i ^ 2))).arrowCongr (g.down ())
  zip _ _ := fun _ => {
    toFun := fun p j => (p.1 j, p.2 j)
    invFun := fun q => (fun j => (q j).1, fun j => (q j).2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  start := fun _ => {
    toFun := fun _ _ => ()
    invFun := fun _ => ()
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  map_id _ := rfl
  map_seq _ _ := rfl
  zip_par _ _ := rfl
  zip_swap _ _ := rfl
  zip_assoc _ _ _ := rfl
  zip_unitor _ := rfl

variable (n : I → ℕ)

lemma traceRows_apply (A : Reg .single) (i : I) :
    traceRows n A i = (Fin (n i ^ 2) → A ()) := rfl

lemma traceRows_log_card (A : Reg .single) (i : I) :
    Real.log (Nat.card (traceRows n A i)) = (n i : ℝ) ^ 2 * A.rate := by
  rw [traceRows_apply, Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow,
    Nat.cast_pow, Reg.rate_single]

lemma traceRows_map {A B : Reg .single} (g : (Ent.frame .single).Gate A B) (i : I) :
    (traceRows n).map g i = (Equiv.refl (Fin (n i ^ 2))).arrowCongr (g.down ()) := rfl

lemma traceRows_map_apply {A B : Reg .single} (g : Gate A B) (i : I)
    (a : traceRows n A i) (j : Fin (n i ^ 2)) :
    (traceRows n).map g.up i a j = g () (a j) := rfl

lemma traceRows_zip (A B : Reg .single) (i : I)
    (a : traceRows n A i) (b : traceRows n B i) :
    (traceRows n).zip A B i (a, b) = fun j => (a j, b j) := rfl

lemma traceRows_zip_symm (A B : Reg .single) (i : I) (x : traceRows n ((Reg.prod A B)) i) :
    ((traceRows n).zip A B i).symm x = (fun j => (x j).1, fun j => (x j).2) := rfl

def traceCtrl (A B : Reg .single) (f : ∀ i, A i → (B i ≃ B i))
    (i : I) (a : traceRows n A i) : traceRows n B i ≃ traceRows n B i :=
  Equiv.piCongrRight (fun j => f () (a j))

lemma traceCtrl_apply (A B : Reg .single) (f : ∀ i, A i → (B i ≃ B i))
    (i : I) (a : traceRows n A i) (b : traceRows n B i) (j : Fin (n i ^ 2)) :
    traceCtrl n A B f i a b j = f () (a j) (b j) := rfl

lemma traceRows_zip_ctrl (A B : Reg .single) (f : ∀ i, A i → (B i ≃ B i)) :
    (Frame.seq _ ((traceRows n).zip A B) ((traceRows n).map (Gate.ctrl (A := A) (B := B) (C := B) f).up)) =
      (Frame.seq _ (ctrl (A := traceRows n A) (B := traceRows n B) (traceCtrl n A B f))
        ((traceRows n).zip A B)) := by
  funext i
  apply Equiv.ext
  rintro ⟨a, b⟩
  rfl

lemma traceRows_map_ctrl (A B : Reg .single) (f : ∀ i, A i → (B i ≃ B i)) :
    (traceRows n).map (Gate.ctrl (A := A) (B := B) (C := B) f).up =
      (Frame.seq _ (Frame.inv _ (((traceRows n).zip A B)))
        (Frame.seq _ (ctrl (A := traceRows n A) (B := traceRows n B) (traceCtrl n A B f))
        ((traceRows n).zip A B))) :=
  (Frame.seq_eq_iff_inv ..).mp (traceRows_zip_ctrl n A B f)

end Conjectures.Bsd.BookModel.Print

end
end
end FromColdRecode
