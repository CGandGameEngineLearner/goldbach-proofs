import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Network

/- Sort pairs of destination and payload. Equality with the target checks both bijectivity and payload alignment. -/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire


namespace ByOrder
open Bitonic

variable {h w : ℕ}

abbrev Entry (h w : ℕ) := Pos h × Bits w
abbrev ListIn (h w : ℕ) := Pos h → Entry h w

def before (a b : Entry h w) : Prop := a.1 ≤ b.1

def input (a : Call (2 ^ h) w) : ListIn h w := fun i => (a.dst i, a.src i)
def output (a : Call (2 ^ h) w) : ListIn h w := fun i => (i, a.tgt i)

lemma correct (a : Call (2 ^ h) w) :
    act (network h) before (input a) = output a ↔ a.Valid := by
  obtain ⟨e,he⟩ := Bitonic.perm (network h) before (input a)
  have mono : Monotone (Prod.fst ∘ act (network h) before (input a)) :=
    Bitonic.sorted Prod.fst (input a)
  rw [he] at mono ⊢
  change Monotone (a.dst ∘ e) at mono
  constructor
  · intro eq
    have dst : a.dst ∘ e = id := congrArg (fun f : ListIn h w => Prod.fst ∘ f) eq
    have src : a.src ∘ e = a.tgt := congrArg (fun f : ListIn h w => Prod.snd ∘ f) eq
    constructor
    · exact (Function.Bijective.of_comp_iff _ e.bijective).mp (by rw [dst]; exact Function.bijective_id)
    · intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact (congrArg a.tgt (congrFun dst j)).trans (congrFun src j).symm
  · rintro ⟨bij,payload⟩
    let f := Equiv.ofBijective a.dst bij
    have h1 : a.dst ∘ f.symm = id := funext f.apply_symm_apply
    have h2 := Tuple.comp_sort_eq_comp_iff_monotone.mpr
      (show Monotone (a.dst ∘ f.symm) by rw [h1]; exact monotone_id)
    have h3 := Tuple.comp_sort_eq_comp_iff_monotone.mpr mono
    have dst := h3.trans (h2.symm.trans h1)
    funext i
    exact Prod.ext (congrFun dst i) ((payload (e i)).symm.trans (congrArg a.tgt (congrFun dst i)))

def compareCost (h w : ℕ) := 8 * h + 1 + 4 * (h + w)

lemma cell_width : width (Entry h w) = h + w := by
  change width (Fin (2 ^ h) × Bits w) = _
  rw [width_prod, width_fin, Nat.clog_pow _ _ (by decide : 1 < 2), width_bits]

lemma step_cost (p : Pass h) : Gates (p.step (@before h w)) (2 ^ h * compareCost h w) := by
  have hg : Nat.card (Pos h) = 2 ^ h := Nat.card_fin _
  rw [← show Nat.card (Pos h) * compareCost h w = 2 ^ h * compareCost h w by rw [hg]]
  apply Cost.piConst
  intro i
  have a := (Cost.own (ListIn h w)).eval i
  have b := (Cost.own (ListIn h w)).eval (p.peer i)
  have u := (a.fst.pair b.fst).map (RadixWire.Gates.fin_le (2 ^ h))
  have v := (b.fst.pair a.fst).map (RadixWire.Gates.fin_le (2 ^ h))
  have le : Cost (.own (ListIn h w))
      (fun x => if p.high i then before (x (p.peer i)) (x i) else before (x i) (x (p.peer i)))
      (8 * h + 1) := by
    have aux := Cost.iteStatic (p.high i = true) v u
    rw [ite_self, Nat.clog_pow _ _ (by decide : 1 < 2)] at aux
    exact aux.le (by omega)
  refine (le.itePin a b).le ?_
  rw [cell_width, compareCost]

lemma list_cost (ps : List (Pass h)) : Gates (act ps (@before h w))
    (ps.length * (2 ^ h * compareCost h w)) := by
  induction ps with
  | nil =>
    rw [List.length_nil,zero_mul]
    exact Cost.own (ListIn h w)
  | cons p ps ih =>
    refine ((step_cost p).map ih).le ?_
    rw [List.length_cons, add_mul, one_mul, add_comm]

lemma check_gates :
    Gates (fun a : Call (2 ^ h) w => a.Valid)
      (h ^ 2 * (2 ^ h * compareCost h w) + 2 * (2 ^ h * (h+w))) := by
  let D := Deck.own (Call (2 ^ h) w)
  have r : Cost D (callEquiv (2 ^ h) w) 0 := Cost.own _
  have a : Cost D (@input h w) 0 :=
    Cost.piZero (fun i => (r.fst.eval i).pair (r.snd.fst.eval i))
  have b : Cost D (@output h w) 0 :=
    Cost.piZero (fun i => (Cost.const _ i).pair (r.snd.snd.eval i))
  have test := ((a.map (list_cost (network h))).pair b).map (Gates.eq_pin (α := ListIn h w))
  refine (test.congr (fun q => propext (correct q))).le ?_
  have eq : width (ListIn h w) = 2 ^ h * (h+w) := by
    change width (Pos h → Entry h w) = _
    rw [width_fun, cell_width, show Nat.card (Pos h) = 2 ^ h from Nat.card_fin _]
  rw [eq, zero_add, add_zero]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ length_network) _

end ByOrder

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
