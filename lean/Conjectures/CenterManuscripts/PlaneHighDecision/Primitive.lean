import Conjectures.CenterManuscripts.PlaneHighDecision.Arithmetic

namespace Conjectures.CenterManuscripts.PlaneHighAux.Code

open Primrec
open SystemOps (L)

theorem scalarP : Primrec scalar :=
  ((scP.comp litP).pair (const [])).pair (const _)

theorem prodP : Primrec₂ prod := by
  have f : Primrec (fun x : T × T => x.1.1.1) := fst.comp (fst.comp fst)
  have g : Primrec (fun x : T × T => x.1.1.2) := snd.comp (fst.comp fst)
  have h : Primrec (fun x : T × T => x.2.1.1) := fst.comp (fst.comp snd)
  have k : Primrec (fun x : T × T => x.2.1.2) := snd.comp (fst.comp snd)
  exact (((list_append.comp (timesP.comp f h)
    (timesP.comp (const cubic) (timesP.comp g k))).pair
    (list_append.comp (timesP.comp f k) (timesP.comp g h))).pair
    (timesP.comp (snd.comp fst) (snd.comp snd))).to₂

theorem plusP : Primrec₂ plus := by
  have f : Primrec (fun x : T × T => x.1.2) := snd.comp fst
  have g : Primrec (fun x : T × T => x.2.2) := snd.comp snd
  exact (((list_append.comp (timesP.comp (fst.comp (fst.comp fst)) g)
    (timesP.comp (fst.comp (fst.comp snd)) f)).pair
    (list_append.comp (timesP.comp (snd.comp (fst.comp fst)) g)
      (timesP.comp (snd.comp (fst.comp snd)) f))).pair (timesP.comp f g)).to₂

theorem powerP : Primrec₂ power :=
  (list_foldr (list_range.comp snd) (const (scalar 1))
    (prodP.comp (fst.comp fst) (snd.comp snd)).to₂).to₂

variable {α : Type} [Primcodable α]

theorem totalP {f g : α → T} {l : α → Input} (hf : Primrec f) (hg : Primrec g)
    (hl : Primrec l) : Primrec (fun x => total (f x) (g x) (l x)) := by
  have t : Primrec (fun x : α × (ℤ × ℕ × ℕ) × T => x.2.1) := fst.comp snd
  have m : Primrec (fun x : α × (ℤ × ℕ × ℕ) × T => mono (f x.1) (g x.1) x.2.1) :=
    prodP.comp (prodP.comp (scalarP.comp (fst.comp t))
      (powerP.comp (hf.comp fst) (fst.comp (snd.comp t))))
      (powerP.comp (hg.comp fst) (snd.comp (snd.comp t)))
  exact list_foldr hl (const (scalar 0)) (plusP.comp m (snd.comp snd)).to₂

theorem zerosP : Primrec zeros :=
  list_append.comp (equationsP.comp (fst.comp fst)) (equationsP.comp (snd.comp fst))

theorem weightP : Primrec weight := by
  have h : Primrec (fun l : Input => l.foldr (fun t n => t.2.1 + t.2.2 + n) 0) :=
    list_foldr Primrec.id (const 0)
      (nat_add.comp (nat_add.comp (fst.comp (snd.comp (fst.comp snd)))
        (snd.comp (snd.comp (fst.comp snd)))) (snd.comp snd)).to₂
  apply h.of_eq
  intro l
  induction l with
  | nil => rfl
  | cons t l ih => simp [weight] at ih ⊢; rw [ih]

theorem boundP : Primrec bound :=
  nat_add.comp (nat_mul.comp (const 2) weightP) (const 3)

end Conjectures.CenterManuscripts.PlaneHighAux.Code
