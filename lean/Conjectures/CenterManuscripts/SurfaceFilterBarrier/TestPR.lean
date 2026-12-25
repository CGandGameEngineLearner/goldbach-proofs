import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.List
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Decision

namespace SFB
noncomputable section

namespace PR
open Primrec
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {x y : α → ℕ} {f g : α → ℤ}

variable {L : α → Tests} {v : α → QuadPt}
lemma project {u : α → Item} (hu : Primrec u) : Primrec fun a => itemSize (u a) := by
  have he := atFin (snd.comp hu)
  exact add (add (abs (fst.comp hu)) (mul (const 4) (add (add (add (he 0) (he 1)) (he 2)) (he 3)))) (const 20)
lemma weight {l : α → List Item} (hl : Primrec l) : Primrec fun a => wgt (l a) :=
  list_sum (list_map (g:=fun _ u => itemSize u) hl (to₂ (project snd)))
lemma measure (hL : Primrec L) : Primrec fun a => mass (L a) :=
  list_sum (list_map (g:=fun _ u => wgt u.2.2 + u.2.1) (list_flatten.comp hL)
    (to₂ (add (weight (snd.comp (snd.comp snd))) (fst.comp (snd.comp snd)))))
lemma mod (hL : Primrec L) : Primrec fun a => modulus (L a) := fact (add (measure hL) (const 1))

lemma sum {f : α → List ℤ} (h : Primrec f) : Primrec fun a => (f a).sum := by
  simp only [List.sum_eq_foldr]
  exact list_foldr (h:=fun _ z => z.1 + z.2) h (const 0) (to₂ (plus (fst.comp snd) (snd.comp snd)))

lemma valPR {l : α → List Item} (hv : Primrec v) (hl : Primrec l) :
    Primrec fun a => value (v a) (l a) := by
  have hi (i : Fin 4) : Primrec fun p : α × Item => v p.1 i ^ p.2.2 i :=
    ipow ((atFin hv i).comp fst) (atFin (snd.comp snd) i)
  simp only [value,Fin.prod_univ_four]
  apply sum
  exact list_map (g:=fun a (p : Item) => p.1 * (v a 0 ^ p.2 0 * v a 1 ^ p.2 1 *
    v a 2 ^ p.2 2 * v a 3 ^ p.2 3)) hl
      (to₂ (times (fst.comp snd) (times (times (times (hi 0) (hi 1)) (hi 2)) (hi 3))))

lemma atom (hx : Primrec x) (hf : Primrec f) :
    PrimrecPred fun a => if x a = 0 then 0 < f a else (x a:ℤ) ∣ f a := by
  have hz := Primrec.eq.comp hx (const 0)
  have hp : PrimrecPred (fun a => 0 < f a) :=
    (nat_lt.comp (const 0) (pos hf)).of_eq fun _ => by omega
  have hd : PrimrecPred (fun a => (x a:ℤ) ∣ f a) :=
    (Primrec.eq.comp (nat_mod.comp (abs hf) hx) (const 0)).of_eq fun _ => by
      rw [← Nat.dvd_iff_mod_eq_zero,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact ((hz.and hp).or (hz.not.and hd)).of_eq fun _ => by split <;> tauto

lemma filterPR (hL : Primrec L) (hv : Primrec v) : PrimrecPred fun a => test (L a) (v a) := by
  unfold test
  refine anyL (p:=fun a row => ∀ u ∈ row, u.1 = true ↔
    if u.2.1 = 0 then 0 < value (v a) u.2.2 else (u.2.1:ℤ) ∣ value (v a) u.2.2) hL ?_
  refine allL (p:=fun (p : α × List Atom) (u : Atom) => u.1 = true ↔
    if u.2.1 = 0 then 0 < value (v p.1) u.2.2 else (u.2.1:ℤ) ∣ value (v p.1) u.2.2) snd ?_
  exact iffP (Primrec.eq.comp (fst.comp snd) (const true))
    (atom (fst.comp (snd.comp snd)) (valPR (hv.comp (fst.comp fst)) (snd.comp (snd.comp snd))))

end PR

end
end SFB
