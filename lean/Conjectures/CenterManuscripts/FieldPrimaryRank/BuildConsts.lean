import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildFix

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

namespace Build

open Computable
open DoubleCoset (minus minusC)
variable (T : Ops)

def consts (s : Input) : List A :=
  let a₁ := s.2.1
  let a₂ := s.2.2.1
  let a₃ := s.2.2.2.1
  let a₄ := s.2.2.2.2.1
  let a₆ := s.2.2.2.2.2
  let b₂ := (addA (powA a₁ 2) (mulA [4] a₂))
  let b₄ := (addA (mulA [2] a₄) (mulA a₁ a₃))
  let b₆ := (addA (powA a₃ 2) (mulA [4] a₆))
  let b₈ := (minus (addA (minus (addA (mulA (powA a₁ 2) a₆) (mulA (mulA [4] a₂) a₆)) (mulA (mulA a₁ a₃) a₄)) (mulA a₂ (powA a₃ 2))) (powA a₄ 2))
  let disc := (addA (minus (minus (mulA (minus [] (powA b₂ 2)) b₈) (mulA [8] (powA b₄ 3))) (mulA [27] (powA b₆ 2))) (mulA (mulA (mulA [9] b₂) b₄) b₆))
  [b₂,b₄,b₆,b₈,T.inv s.1 disc]

lemma constsC {X : Type} [Primcodable X] {s : X → Input} (hs : Computable s) :
    Computable fun x => consts T (s x) := by
  have a₁ := (fst.comp (snd.comp hs))
  have a₂ := (fst.comp (snd.comp (snd.comp hs)))
  have a₃ := (fst.comp (snd.comp (snd.comp (snd.comp hs))))
  have a₄ := (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hs)))))
  have a₆ := (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hs)))))
  have b₂ := (addAC.comp (powAC.comp a₁ (const 2)) (mulAC.comp (const [4]) a₂))
  have b₄ := (addAC.comp (mulAC.comp (const [2]) a₄) (mulAC.comp a₁ a₃))
  have b₆ := (addAC.comp (powAC.comp a₃ (const 2)) (mulAC.comp (const [4]) a₆))
  have b₈ := (minusC.comp (addAC.comp (minusC.comp (addAC.comp (mulAC.comp (powAC.comp a₁ (const 2)) a₆) (mulAC.comp (mulAC.comp (const [4]) a₂) a₆)) (mulAC.comp (mulAC.comp a₁ a₃) a₄)) (mulAC.comp a₂ (powAC.comp a₃ (const 2)))) (powAC.comp a₄ (const 2)))
  have disc := (addAC.comp (minusC.comp (minusC.comp (mulAC.comp (minusC.comp (const []) (powAC.comp b₂ (const 2))) b₈) (mulAC.comp (const [8]) (powAC.comp b₄ (const 3)))) (mulAC.comp (const [27]) (powAC.comp b₆ (const 2)))) (mulAC.comp (mulAC.comp (mulAC.comp (const [9]) b₂) b₄) b₆))
  have h := list_cons.comp b₂ (list_cons.comp b₄ (list_cons.comp b₆ (list_cons.comp b₈
    (list_cons.comp (T.invC.comp (fst.comp hs) disc) (const [])))))
  refine h.of_eq ?_
  intro x; simp only [consts]

variable {T} {F : Type} [Field F] {v : A → F} {s : Input}

lemma consts_spec (h : T.Models s.1 v) {W : Affine F} (hw : curve v s = W) :
    (consts T s).map v = [W.b₂,W.b₄,W.b₆,W.b₈,W.Δ⁻¹] := by
  subst W
  simp only [consts,List.map_cons,List.map_nil,h.nil,h.add,h.mul,h.pow,h.sub,h.inv,h.lit]
  norm_num [b₂,b₄,b₆,b₈,Δ,curve]

section
variable (T)
def needed (s : Input) (r : PtCode) (ps : List PtCode) : List A :=
  consts T s ++ ps.map xcode ++ ps.map (fun P => xcode (T.plus s (T.plus s r r) P))

def denom (g : A) (xs : List A) (d : ℕ) : Bool :=
  !(d == 0) && xs.all (fun x => T.integral g (mulA (numA d) x))

lemma neededC {X : Type} [Primcodable X] {t : X → Input} {r : X → PtCode}
    {ps : X → List PtCode} (ht : Computable t) (hr : Computable r) (hps : Computable ps) :
    Computable fun x => needed T (t x) (r x) (ps x) := by
  have hx : Computable xcode := fst.comp (option_getD Computable.id (const ([],[])))
  have u := T.plusC.comp (ht.pair (hr.pair hr))
  exact list_append.comp (list_append.comp (constsC T ht) (mapC hps (hx.comp snd).to₂))
    (mapC hps (hx.comp (T.plusC.comp ((ht.comp fst).pair ((u.comp fst).pair snd)))).to₂)

lemma denomC {X : Type} [Primcodable X] {g : X → A} {xs : X → List A} {d : X → ℕ}
    (hg : Computable g) (hx : Computable xs) (hd : Computable d) :
    Computable fun x => denom T (g x) (xs x) (d x) := by
  exact Primrec.and.to_comp.comp (Primrec.not.to_comp.comp
    (Primrec.beq.to_comp.comp hd (const 0))) (allC hx (T.integralC.comp (hg.comp fst)
      (mulAC.comp (numAC.comp (hd.comp fst)) snd)).to₂)
end

lemma denom_iff [NumberField F] {a : F} {g : A} (ha : valid a g) {xs : List A} {d : ℕ} :
    denom T g xs d = true ↔ 0 < d ∧ ∀ x ∈ xs, IsIntegral ℤ ((d:F) * val a x) := by
  simp [denom,List.all_eq_true,T.integral_iff a ha,val_single,val_mulA,numA,Nat.pos_iff_ne_zero]

lemma denom_exists (T : Ops) [NumberField F] {a : F} {g : A} (ha : valid a g) (xs : List A) :
    ∃ d, denom T g xs d = true := by
  obtain ⟨d,hd,hx⟩ := RankPlane.clear (xs.map (val a)).toFinset
  exact ⟨d,(denom_iff ha).mpr ⟨hd,fun x h =>
    hx _ (List.mem_toFinset.mpr (List.mem_map_of_mem h))⟩⟩

end Build

end
end PRank
