
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Uniqueness
import Mathlib.Data.Fin.Tuple.Basic

/-! # Iterated external products for arbitrary positive leg count -/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open Representation
universe u v
variable {k G H U V : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

def pull (e : H ≃* G) (ρ : Representation k G U) : Representation k H U :=
  ρ.comp e.toMonoidHom

def pullIso (e : H ≃* G) {ρ : Representation k G U} {σ : Representation k G V}
    (f : ρ.Equiv σ) : (pull e ρ).Equiv (pull e σ) :=
  Representation.Equiv.mk f.toLinearEquiv (fun h => f.toIntertwiningMap.isIntertwining' (e h))

theorem pull_irred (e : H ≃* G) (ρ : Representation k G U) [IsIrreducible ρ] :
    IsIrreducible (pull e ρ) := by
  let F : Subrepresentation (pull e ρ) ≃o Subrepresentation ρ :=
    { toFun := fun S => ⟨S.toSubmodule, fun g => by
        obtain ⟨h, rfl⟩ := e.surjective g
        exact S.apply_mem_toSubmodule h⟩
      invFun := fun S => ⟨S.toSubmodule, fun h => S.apply_mem_toSubmodule (e h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact F.isSimpleOrder_iff.mpr inferInstance

def transportIso (e : H ≃* G) {ρ : Representation k G U} {σ : Representation k H V}
    (f : (pull e ρ).Equiv σ) : ρ.Equiv (pull e.symm σ) :=
  Representation.Equiv.mk f.toLinearEquiv (fun g => by
    have h := f.toIntertwiningMap.isIntertwining' (e.symm g)
    change f.toLinearMap.comp (ρ (e (e.symm g))) = _ at h
    rw [e.apply_symm_apply] at h
    exact h)

def cancelPull (e : H ≃* G) {ρ : Representation k G U} {σ : Representation k G V}
    (f : (pull e ρ).Equiv (pull e σ)) : ρ.Equiv σ :=
  Representation.Equiv.mk f.toLinearEquiv (fun g => by
    obtain ⟨h, rfl⟩ := e.surjective g
    exact f.toIntertwiningMap.isIntertwining' h)

def splitLeg {n : ℕ} (A : Fin (n+1) → Type v) [∀ i, Group (A i)] :
    (∀ i, A i) ≃* (A 0 × ∀ i : Fin n, A i.succ) where
  toEquiv := (Fin.consEquiv A).symm
  map_mul' _ _ := rfl

def onlyLeg (A : Fin 1 → Type v) [∀ i, Group (A i)] : (∀ i, A i) ≃* A 0 where
  toFun a := a 0
  invFun a := Fin.cons a (fun i => Fin.elim0 i)
  left_inv a := by
    funext i
    have hi : i = 0 := by omega
    subst i
    simp
  right_inv a := by simp
  map_mul' _ _ := rfl

namespace SimpleRep
def changeGroup (e : H ≃* G) (a : SimpleRep.{u} k G) : SimpleRep.{u} k H :=
  have := a.simple
  ⟨a.space, pull e a.rep, pull_irred e a.rep⟩

variable [IsAlgClosed k]

def external (a : SimpleRep.{u} k G) (b : SimpleRep.{u} k H) : SimpleRep.{u} k (G × H) :=
  have := a.simple
  have := b.simple
  ⟨FGModuleCat.of k (TensorProduct k a.space b.space), box a.rep b.rep,
    box_irreducible a.rep b.rep⟩

def assemble : {n : ℕ} → {A : Fin (n+1) → Type v} → [∀ i, Group (A i)] →
    (∀ i, SimpleRep.{u} k (A i)) → SimpleRep.{u} k (∀ i, A i)
  | 0, A, _, a => (a 0).changeGroup (onlyLeg A)
  | n+1, A, _, a => ((a 0).external (assemble (n := n) (A := fun i => A i.succ)
      (fun i => a i.succ))).changeGroup (splitLeg A)

theorem decompose {n : ℕ} {A : Fin (n+1) → Type v} [∀ i, Group (A i)]
    (r : SimpleRep.{u} k (∀ i, A i)) :
    ∃ a : ∀ i, SimpleRep.{u} k (A i), Nonempty ((assemble a).rep.Equiv r.rep) := by
  induction n with
  | zero =>
    let a : ∀ i, SimpleRep.{u} k (A i) :=
      Fin.cons (r.changeGroup (onlyLeg A).symm) (fun i => Fin.elim0 i)
    refine ⟨a, ⟨?_⟩⟩
    rw [assemble]
    change (pull (onlyLeg A) (pull (onlyLeg A).symm r.rep)).Equiv r.rep
    exact (transportIso (onlyLeg A).symm (Representation.Equiv.refl _)).symm
  | succ n ih =>
    let e := splitLeg A
    have := r.simple
    have := pull_irred e.symm r.rep
    obtain ⟨l, s, ⟨f⟩⟩ := factor (pull e.symm r.rep)
    obtain ⟨b, ⟨g⟩⟩ := ih s
    let a : ∀ i, SimpleRep.{u} k (A i) := Fin.cons l b
    refine ⟨a, ⟨?_⟩⟩
    rw [assemble]
    have ha : (fun i : Fin (n+1) => a i.succ) = b := by funext i; simp [a]
    rw [ha]
    exact (transportIso e.symm (f.symm.trans
      (boxIso (Representation.Equiv.refl l.rep) g.symm))).symm

theorem unique {n : ℕ} {A : Fin (n+1) → Type v} [∀ i, Group (A i)]
    (a b : ∀ i, SimpleRep.{u} k (A i))
    (h : (assemble a).rep.Equiv (assemble b).rep) :
    ∀ i, Nonempty ((a i).rep.Equiv (b i).rep) := by
  induction n with
  | zero =>
    intro i
    have hi : i = 0 := by omega
    subst i
    rw [assemble, assemble] at h
    exact ⟨cancelPull (onlyLeg A) h⟩
  | succ n ih =>
    let a' : ∀ i : Fin (n+1), SimpleRep.{u} k (A i.succ) := fun i => a i.succ
    let b' : ∀ i : Fin (n+1), SimpleRep.{u} k (A i.succ) := fun i => b i.succ
    rw [assemble, assemble] at h
    have := (a 0).simple
    have := (b 0).simple
    have := (assemble a').simple
    have := (assemble b').simple
    have hf : (box (a 0).rep (assemble a').rep).Equiv
        (box (b 0).rep (assemble b').rep) := cancelPull (splitLeg A) h
    obtain ⟨hl, ⟨hr⟩⟩ := unique_factors hf
    intro i
    exact Fin.cases hl (ih a' b' hr) i

end SimpleRep
end LanglandsGaloisGeo.GOSDrinfeld
