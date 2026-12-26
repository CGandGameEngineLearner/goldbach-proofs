import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.B03

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Base.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-!
SPDX-License-Identifier: Apache-2.0
The tensor amplification below generalizes Goldbach-Proofs, RedTeamAHeckeProgressionMoments
B01–B03, to a finite list of monomials of arbitrary bounded degree.
-/
noncomputable section
open R44 R45 R47 R40.PAdic Finset Filter Topology
namespace OGP.Dw

structure Spec where
  Axis : Type
  Seed : Type
  axF : Fintype Axis
  axD : DecidableEq Axis
  sdF : Fintype Seed
  sdD : DecidableEq Seed
  home : Seed → Axis → ℕ
  band : (Axis → ℤ) → Prop
  d : ℕ
  cost : ∀ j, @load Axis axF (fun _ => 48) (home j) ≤ 336*(d+1)
  stable : ∀ (u : Axis → ℤ) j, band u ↔ band (shove u (home j))
  close : ∀ (p : ℕ), p.Prime → 1344*(d+1) ≤ p → ∀ {a : Seed → ℕ} {u v : Axis → ℤ},
    @Step Axis Seed sdF home p a u v → (band u ↔ band v)
  anchor : Axis

instance (Ω : Spec) : Fintype Ω.Axis := Ω.axF
instance (Ω : Spec) : DecidableEq Ω.Axis := Ω.axD
instance (Ω : Spec) : Fintype Ω.Seed := Ω.sdF
instance (Ω : Spec) : DecidableEq Ω.Seed := Ω.sdD

def flat (Ω : Spec) : Region Ω.Axis := allowable (fun _ => false)
abbrev Small (Ω : Spec) := Key (flat Ω)
def core (Ω : Spec) : Region Ω.Axis := fun f u => flat Ω f u ∧ Ω.band u
abbrev Tile (Ω : Spec) := Key (core Ω)
abbrev Blocks (Ω : Spec) (k : ℕ) := Fin (k+1) × Ω.Axis
abbrev Big (Ω : Spec) (k : ℕ) := Option (Blocks Ω k)
abbrev Term (Ω : Spec) (k : ℕ) :=
  (Fin (k+1) × Ω.Seed) ⊕ Blocks Ω k ⊕ (Fin k × Ω.Axis) ⊕ Unit

variable {Ω : Spec} {k p : ℕ}
def forget (x : Tile Ω) : Small Ω := ⟨x.face,x.pos,x.valid.1⟩
theorem forget_inj : Function.Injective (@forget Ω) := fun _ _ h =>
  Key.ext (congrArg (Key.face (E:=flat Ω)) h) (congrArg (Key.pos (E:=flat Ω)) h)

def inside (i : Fin (k+1)) (v : Ω.Axis) : Big Ω k := some (i,v)
def torus : Big Ω k → Bool := Option.isNone
def gain : Big Ω k → ℕ
  | none => 192*(Ω.d+1)
  | some _ => 48
def tie (i : Fin k) (v : Ω.Axis) : Big Ω k → ℕ :=
  atom none 1 + atom (inside i.castSucc v) 1 + atom (inside i.succ v) 1

def amp : Term Ω k → Big Ω k → ℕ
  | .inl (i,j) => spread (inside i) (Ω.home j)
  | .inr (.inl v) => atom none 1+atom (some v) (18*(Ω.d+1))
  | .inr (.inr (.inl (i,v))) => tie i v
  | .inr (.inr (.inr _)) => atom none 7

theorem amp_cost (j : Term Ω k) : load gain (amp j) ≤ 1344*(Ω.d+1) := by
  rcases j with ⟨i,j⟩|(v|(⟨i,v⟩|_))
  · rw [amp,spread_load]
    exact (Ω.cost _).trans (by omega)
  · simp [amp,load_add,load_atom,gain] <;> omega
  · simp [amp,tie,inside,load_add,load_atom,gain] <;> omega
  simp [amp,load_atom,gain] <;> omega

def machine (k : ℕ) (h : 1344*(Ω.d+1) ≤ p) :
    Chart p (allowable (@torus Ω k)) (@amp Ω k) where
  r := gain
  positive := by intro i;cases i <;> simp [gain]
  step := allowed _ _ (by omega)
  price := fun j => (amp_cost j).trans h
  large := by omega

abbrev BigKey (Ω : Spec) (k : ℕ) := Key (allowable (@torus Ω k))

def plain (h : 1344*(Ω.d+1) ≤ p) : Chart p (flat Ω) Ω.home where
  r := fun _ => 1
  positive := fun _ => by decide
  step := allowed _ _ (by omega)
  price := by
    intro j
    have b : load (fun _ => 1) (Ω.home j) ≤ load (fun _ => 48) (Ω.home j) :=
      sum_le_sum fun v _ => Nat.mul_le_mul_right _ (show 1≤48 by decide)
    exact b.trans ((Ω.cost _).trans (by omega))
  large := by omega

theorem core_ready : Ready (core Ω) Ω.home := by
  have l := affine_ready (fun _ : Ω.Axis => false) Ω.home
  exact ⟨fun i h e => ⟨l.keep i h.1 e,h.2⟩,
    fun i j h e => ⟨l.grow i j h.1 e,(Ω.stable _ _).mp h.2⟩⟩

variable [hp : Fact p.Prime]
def curveChart (h : 1344*(Ω.d+1) ≤ p) : Chart p (core Ω) Ω.home where
  r := (plain h).r
  positive := (plain h).positive
  price := (plain h).price
  step := fun {_ _ _ _} x e =>
    ⟨allowed _ _ hp.out.pos x.1 e,(Ω.close p hp.out h e).mp x.2⟩
  large := by omega

end OGP.Dw
