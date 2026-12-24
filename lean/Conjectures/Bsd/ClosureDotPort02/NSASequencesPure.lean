import Conjectures.Bsd.ClosureDotPort02.NSARuntimePure

/- [NEED-PC1] Ordinary representation rules for the actual bounded-history
   carriers. Adapted from OpenAI/math revision
   25d68c071b4859f800ddbe07a3d51f37830104d2,
   NSA/Sequences blob 031e8528ea4e7b6a61509b6d60ba096227fed59f,
   NSA/Internal blob 8cc7117c71433825b8fc3fb3207f935ea1fd8818,
   NSA/LegalRules blob 5b276fae5ac4dfa96379155e5d58f29d19478470.
   SPDX-License-Identifier: Apache-2.0 -/
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter ShelfModel Transfer GermKit

theorem exists_rep_hy {α : Type u} (x : Hy α) :
    ∃ j, ∃ y : Sample → α, Rep j x y :=
  let ⟨_,_,h⟩ := g_surj _ (germEquiv _ x)
  ⟨_,_,rep_hy.mpr h.symm⟩

theorem pair_rep_hy {α : Type u} {β : Type v} (x : Hy α) (y : Hy β) :
    ∃ j, ∃ a : Sample → α, ∃ b : Sample → β, Rep j x a ∧ Rep j y b :=
  let ⟨_,_,_,h,g⟩ := pair_surj (germEquiv _ x) (germEquiv _ y)
  ⟨_,_,_,rep_hy.mpr h.symm,rep_hy.mpr g.symm⟩

theorem Rep.unique {j : Stage} {I : Obj.{u}} {x z : I} {α : Sample → Type u} {y : ∀ i, α i}
    (hx : Rep j x y) (hz : Rep j z y) :
    x = z :=
  payload_inj (hx.trans hz.symm)

namespace Lift

variable {α : Type u} {β : Type v} {γ : Type w}

def map (f : α → β) (x : Hy α) : Hy β :=
  (germEquiv _).symm (G.map f (germEquiv _ x))

def map₂ (f : α → β → γ) (x : Hy α) (y : Hy β) : Hy γ :=
  (germEquiv _).symm (G.map₂ f (germEquiv _ x) (germEquiv _ y))

theorem rep_map {j : Stage} {x : Hy α} {a : Sample → α}
    (f : α → β) (hx : Rep j x a) :
    Rep j (map f x) (fun i => f (a i)) := by
  apply rep_hy.mpr
  rw [map, Equiv.apply_symm_apply, rep_hy.mp hx] <;> rfl

theorem rep_map₂ {j : Stage} {x : Hy α} {y : Hy β}
    {a : Sample → α} {b : Sample → β}
    (f : α → β → γ) (hx : Rep j x a) (hy : Rep j y b) :
    Rep j (map₂ f x y) (fun i => f (a i) (b i)) := by
  apply rep_hy.mpr
  rw [map₂, Equiv.apply_symm_apply, rep_hy.mp hx, rep_hy.mp hy] <;> rfl

end Lift

def Truth (p : Hy Prop) : Prop :=
  Germ.LiftPred id (germEquiv Prop p).1

theorem truth_rep {j : Stage} {p : Hy Prop} {a : Sample → Prop}
    (h : Rep j p a) : Tr j (Truth p) a := by
  unfold Truth Tr
  rw [rep_hy.mp h]
  exact Germ.liftPred_coe

@[simp] theorem truth_std (p : Prop) : Truth (std p) ↔ p :=
  (truth_rep (rep_std .first p)).trans eventually_const

theorem truth_ext {p q : Hy Prop} : (Truth p ↔ Truth q) → p = q := by
  intro h
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy p q
  apply (ha.eq_iff hb).mpr
  exact ((tr_iff _ _ _ _ (truth_rep ha) (truth_rep hb)).mp h).mono
    fun _ h => propext h

@[simp] theorem std_truth (p : Hy Prop) : std (Truth p) = p :=
  truth_ext (truth_std _)

namespace Lift

theorem liftPred_eq {α : Type u} (p : α → Prop) (x : Hy α) :
    Germ.LiftPred p (germEquiv _ x).1 = Truth (map p x) := by
  obtain ⟨j,a,h⟩ := exists_rep_hy x
  apply propext
  calc
    Germ.LiftPred p (germEquiv _ x).1 ↔ ∀ᶠ i in base j, p (a i) := by
      rw [rep_hy.mp h]
      exact Germ.liftPred_coe
    _ ↔ Truth (map p x) := (truth_rep (rep_map p h)).symm

end Lift

def idx : Hy ℕ := germ .first Sample.idx

def atIndex (p : ℕ → Prop) (n : Hy ℕ) : Prop := Truth (Lift.map p n)

theorem atIndex_rep {j : Stage} (p : ℕ → Prop) {n : Hy ℕ}
    {a : Sample → ℕ} (h : Rep j n a) :
    Tr j (atIndex p n) (fun i => p (a i)) :=
  truth_rep (Lift.rep_map p h)

theorem atIndex_idx (p : ℕ → Prop) :
    atIndex p idx ↔ ∀ᶠ i in full, p i.idx := by
  have h : Rep .first idx Sample.idx := rep_germ _ _
  change Tr .first _ (fun i => p i.idx)
  exact atIndex_rep p h

end OAI.NumberTheory.RankCircuits.NSA
