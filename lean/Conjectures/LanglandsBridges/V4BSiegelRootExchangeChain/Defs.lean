import Mathlib
namespace BR
abbrev M (m : ℕ) (R : Type) := Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R
abbrev G (m : ℕ) (R : Type) [CommRing R] := (M m R)ˣ
abbrev Masks (m : ℕ) := Set (Fin m × Fin m) × Set (Fin m × Fin m)
variable {m : ℕ} {R : Type} [CommRing R]
def E (a b : Fin m) := Matrix.single a b (1 : R)
def A (a b : Fin m) : M m R := Matrix.fromBlocks (E a b) 0 0 (-(E b a))
def P (a b : Fin m) : M m R := Matrix.fromBlocks 0 (E a b - E b a) 0 0
def N (a b : Fin m) : M m R := Matrix.fromBlocks 0 0 (E b a - E a b) 0
def gen (S : Masks m) (g : G m R) := ∃ (a b : Fin m) (s : R),
  a < b ∧ (g.val = 1 + s • A a b ∨
    ((a,b) ∈ S.1 ∧ g.val = 1 + s • P a b) ∨
    ((a,b) ∈ S.2 ∧ g.val = 1 + s • N a b))
def H (S : Masks m) : Subgroup (G m R) := Subgroup.closure {g | gen S g}
def ψ (g : G m R) := ∑ a : Fin m, ∑ b : Fin m,
  if a.val + 1 = b.val then g.val (Sum.inl a) (Sum.inl b) else 0
def additive (R : Type) [CommRing R] (S : Masks m) :=
  ∀ g ∈ H (R:=R) S, ∀ h ∈ H S, ψ (g*h) = ψ g + ψ h
def rootFactor (B S : Masks m) (e : M m R) (x : R → G m R) :=
  (∀ s, (x s).val = 1 + s • e ∧ ψ (x s) = 0) ∧
  (∀ s t, x (s+t) = x s * x t) ∧
  (∀ s, ∀ h ∈ H B, x s * h * (x s)⁻¹ ∈ H B ∧
    ψ (x s * h * (x s)⁻¹) = ψ h) ∧
  (∀ g : G m R, g ∈ H S ↔ ∃! s : R, g * (x s)⁻¹ ∈ H B)
end BR