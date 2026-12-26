import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Intertwine

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Family.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! One parameter, Gaussian factors, and independent pairs of relative variables. -/
noncomputable section
namespace OGP.Dw
open R40.PAdic Rows Polynomial Module Finset

structure Family where
  G : Type
  I : Type
  gf : Fintype G
  gi : DecidableEq G
  bf : Fintype I
  bi : DecidableEq I
  root : G
  R : ℤ[X]
  active : G → Bool
  initial : active root = true
  pair : I → Block R

namespace Family
instance (f : Family) : DecidableEq f.G := f.gi
instance (f : Family) : DecidableEq f.I := f.bi
instance (f : Family) : Fintype f.G := f.gf
instance (f : Family) : Fintype f.I := f.bf
abbrev V (f : Family) := Option (f.G ⊕ f.I × Bool)
abbrev Addr (f : Family) := f.V → ℕ
abbrev Store (f : Family) (p : ℕ) [Fact p.Prime] := f.Addr → ℂ_[p]

variable {f : Family} {p : ℕ} [Fact p.Prime]
def ga (g : f.G) : f.V := some (.inl g)
def ax (i : f.I) (t : Bool) : f.V := some (.inr (i,t))
def isOdd : f.V → Bool
  | none => false
  | some (.inl _) => true
  | some (.inr (i,t)) => t && (f.pair i).odd

def put (i : f.I) (j k : ℕ) (w : f.Addr) : f.Addr :=
  Function.update (Function.update w (ax i true) j) (ax i false) k

@[simp] theorem put_j (i : f.I) (j k : ℕ) (w : f.Addr) : put i j k w (ax i true) = j := by
  simp [put,ax]
@[simp] theorem put_k (i : f.I) (j k : ℕ) (w : f.Addr) : put i j k w (ax i false) = k := by
  simp [put]
theorem put_else {i : f.I} {v : f.V} (b : ∀ t, v ≠ ax i t) (j k : ℕ) (w : f.Addr) :
    put i j k w v = w v := by simp [put, Function.update_of_ne (b _)]
@[simp] theorem put_id (i : f.I) (w : f.Addr) :
    put i (w (ax i true)) (w (ax i false)) w = w := by
  simp [put]
@[simp] theorem put_put (i : f.I) (j k j' k' : ℕ) (w : f.Addr) :
    put i j k (put i j' k' w) = put i j k w := by
  funext v
  by_cases e : ∀ t, v ≠ ax i t
  · rw [put_else e,put_else e,put_else e]
  push Not at e
  obtain ⟨t,rfl⟩ := e
  cases t <;> simp

def bump (v : f.V) (w : f.Addr) : f.Addr := Function.update w v (w v+1)
@[simp] theorem bump_at (v : f.V) (w : f.Addr) : bump v w v = w v+1 := by simp [bump]
theorem bump_else {v v' : f.V} (e : v' ≠ v) (w : f.Addr) : bump v w v' = w v' :=
  Function.update_of_ne e _ _

theorem bump_bump (v v' : f.V) (w : f.Addr) :
    bump v (bump v' w) = bump v' (bump v w) := by
  by_cases e : v = v'
  · rw [e]
  funext z
  by_cases a : z = v
  · subst z
    rw [bump_at,bump_else e,bump_else e,bump_at]
  by_cases b : z = v'
  · subst z
    rw [bump_else (Ne.symm e),bump_at,bump_at,bump_else (Ne.symm e)]
  rw [bump_else a,bump_else b,bump_else b,bump_else a]

theorem bump_put {i : f.I} {v : f.V} (b : ∀ t, v ≠ ax i t) (j k : ℕ) (w : f.Addr) :
    bump v (put i j k w) = put i j k (bump v w) := by
  funext z
  by_cases a : z = v
  · subst z
    rw [bump_at,put_else b,put_else b,bump_at]
  by_cases e : ∀ t, z ≠ ax i t
  · rw [put_else e,bump_else a,bump_else a,put_else e]
  push Not at e
  obtain ⟨t,rfl⟩ := e
  rw [bump_else a]
  cases t <;> simp

theorem put_swap {i i' : f.I} (e : i ≠ i') (j k j' k' : ℕ) (w : f.Addr) :
    put i j k (put i' j' k' w) = put i' j' k' (put i j k w) := by
  funext v
  by_cases a : ∀ t, v ≠ ax i t
  · rw [put_else a]
    by_cases b : ∀ t, v ≠ ax i' t
    · rw [put_else b,put_else b,put_else a]
    push Not at b
    obtain ⟨t,rfl⟩ := b
    cases t <;> simp
  push Not at a
  obtain ⟨t,rfl⟩ := a
  have b : ∀ u, ax i t ≠ ax i' u := by simp [ax,e]
  rw [put_else b]
  cases t <;> simp

def mass (w : f.Addr) := ∑ i, w i
theorem mass_update (v : f.V) (n : ℕ) (w : f.Addr) :
    mass (Function.update w v n) + w v = mass w + n := by
  rw [mass,mass,← sum_erase_add _ _ (mem_univ v),← sum_erase_add _ w (mem_univ v)]
  have h : ∑ i ∈ univ.erase v, Function.update w v n i = ∑ i ∈ univ.erase v, w i :=
    sum_congr rfl (fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _)
  rw [h,Function.update_self]
  omega

theorem mass_bump (v : f.V) (w : f.Addr) : mass (bump v w) = mass w + 1 := by
  unfold bump
  have h := mass_update v (w v+1) w
  omega

theorem mass_put (i : f.I) (j k : ℕ) (w : f.Addr) :
    mass (put i j k w) + w (ax i true) + w (ax i false) = mass w + j + k := by
  have a := mass_update (ax i true) j w
  have b := mass_update (ax i false) k (Function.update w (ax i true) j)
  rw [Function.update_of_ne (show ax i false ≠ ax i true by simp [ax])] at b
  unfold put
  omega

def pull (p : ℕ) [Fact p.Prime] (φ : f.Addr → f.Addr) : End ℂ_[p] (f.Store p) where
  toFun x w := x (φ w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_at (φ : f.Addr → f.Addr) (x : f.Store p) (w : f.Addr) :
    pull p φ x w = x (φ w) := rfl

abbrev step (p : ℕ) [Fact p.Prime] (v : f.V) := pull p (bump v)
abbrev baseS (f : Family) (p : ℕ) [Fact p.Prime] := step p (f:=f) none

def slice (i : f.I) (x : f.Store p) : Array2 (f.Store p) := fun j k => pull p (put i j k) x
def assemble (i : f.I) (X : Array2 (f.Store p)) : f.Store p :=
  fun w => X (w (ax i true)) (w (ax i false)) w

theorem assembled (i : f.I) (x : f.Store p) : assemble i (slice i x) = x := by
  funext w
  exact congrArg x (put_id i w)
theorem slice_injective (i : f.I) : Function.Injective (slice (p:=p) i) :=
  Function.LeftInverse.injective (g:=assemble i) (assembled _)

theorem step_step (u v : f.V) (x : f.Store p) :
    step p u (step p v x) = step p v (step p u x) := by
  funext w
  exact congrArg x (bump_bump _ _ _)

theorem pull_step {v : f.V} {i : f.I} (b : ∀ t, v ≠ ax i t) (j k : ℕ) (x : f.Store p) :
    pull p (put i j k) (step p v x) = step p v (pull p (put i j k) x) := by
  funext w
  exact congrArg x (bump_put b j k w)

end Family
end OGP.Dw
