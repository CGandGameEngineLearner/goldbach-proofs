import Mathlib

open Matrix
namespace MG
abbrev Mat (A : Type) (n : ℕ) := Matrix (Fin n) (Fin n) A
abbrev G (A : Type) [CommRing A] (n : ℕ) := (Mat A n)ˣ
variable {A : Type} [CommRing A] {n : ℕ}
def N (g : G A n) := ∀ i h : Fin n, h ≤ i → g.val i h = (1 : Mat A n) i h
def R (r : ℕ) (g : G A n) := ∀ i h : Fin n,
    (r ≤ i.val ∨ h.val < r) → g.val i h = (1 : Mat A n) i h
def Rat (F : Type) [Field F] [Algebra F A] (g : G A n) :=
  ∀ i h, g.val i h ∈ Set.range (algebraMap F A)
def Layer (r s : ℕ) (g : G A n) := N g ∧ ∀ i j : Fin n,
    j.val < r ∨ (j.val = r ∧ s ≤ i.val) → g.val i j = (1 : Mat A n) i j
abbrev T (r : ℕ) (g : G A n) := Layer r 0 g
def Rows (r : ℕ) (g : G A n) := ∀ i j : Fin n, r ≤ i.val → g.val i j = (1 : Mat A n) i j
def tag (j : Fin n) (i : Fin j.val) : Fin n := ⟨i.val,by omega⟩
def pad (j : Fin n) (x : Fin j.val → A) (i : Fin n) : A :=
  if h : i.val < j.val then x ⟨i.val,h⟩ else 0
def Cmat (j : Fin n) (x : Fin j.val → A) : Mat A n :=
  1 + vecMulVec (pad j x) (Pi.single j 1)
def col (j : Fin n) (x : Fin j.val → A) : G A n :=
  ⟨Cmat j x, Cmat j (-x), by
    unfold Cmat
    rw [add_mul,one_mul,mul_add,mul_one,vecMulVec_mul_vecMulVec,
      single_dotProduct,show pad j (-x) j = 0 by simp [pad],mul_zero,zero_smul,
      vecMulVec_zero,show pad j (-x) = -pad j x by funext i; simp [pad];split <;> simp,
      Matrix.neg_vecMulVec]
    abel, by
    unfold Cmat
    rw [add_mul,one_mul,mul_add,mul_one,vecMulVec_mul_vecMulVec,
      single_dotProduct,show pad j x j = 0 by simp [pad],mul_zero,zero_smul,
      vecMulVec_zero,show pad j (-x) = -pad j x by funext i; simp [pad];split <;> simp,
      Matrix.neg_vecMulVec]
    abel⟩
def root (j : Fin n) (i : Fin j.val) (x : A) := col j (Pi.single i x)
def adj (r : ℕ) (x : G A n) := ∑ i : Fin n, ∑ h : Fin n,
    if i.val + 1 = h.val ∧ r ≤ h.val then x.val i h else 0
def avg {H : Type} [Group H] (S : H → Prop) (μ : (H → ℂ) →ₗ[ℂ] ℂ) :=
  μ (fun _ => 1) = 1 ∧ (∀ f, (∀ g, S g → f g = 0) → μ f = 0) ∧
    (∀ u, S u → ∀ f, μ (fun x => f (x*u)) = μ f)
end MG