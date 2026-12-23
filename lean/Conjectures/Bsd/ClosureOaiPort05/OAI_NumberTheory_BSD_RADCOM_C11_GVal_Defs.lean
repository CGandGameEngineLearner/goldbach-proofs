import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Symmetric

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/BSD/RADCOM/C11/GVal/Defs.lean
   Original module: OAI.NumberTheory.BSD.RADCOM.C11.GVal.Defs -/
section

noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD.RADCOM.C11

abbrev GBin := Matrix (Fin 2) (Fin 2) ℝ
abbrev TBin := Matrix (Fin 2) (Fin 2) ℤ

abbrev GVal := GBin × TBin

variable {ι κ α : Type*}

 
def blocks [DecidableEq ι] [Zero α] (f : ι → Matrix κ κ α) :
    Matrix (ι × κ) (ι × κ) α :=
  of fun i j => if i.1 = j.1 then f i.1 i.2 j.2 else 0

@[simp] lemma blocks_apply [DecidableEq ι] [Zero α]
    (f : ι → Matrix κ κ α) (i j) :
    blocks f i j = if i.1 = j.1 then f i.1 i.2 j.2 else 0 := rfl

def realM (A : Matrix ι κ ℤ) : Matrix ι κ ℝ := A.map (↑)

@[simp]
lemma realM_apply (A : Matrix ι κ ℤ) (i j) :
    realM A i j = (A i j : ℝ) := rfl

def quadM [Fintype ι] [Semiring α] (A : Matrix ι ι α) (u : ι → α) : α :=
  u ⬝ᵥ (A *ᵥ u)

namespace GVal

abbrev g (x : GVal) : GBin := x.1
abbrev t (x : GVal) : TBin := x.2

abbrev wordG [DecidableEq ι] (x : ι → GVal) := blocks (fun i => (x i).g)
abbrev wordT [DecidableEq ι] (x : ι → GVal) := blocks (fun i => (x i).t)

end GVal

structure LabelBounds {γ : ι → Type*} [∀ i, Fintype (γ i)]
    (β : ℝ) (l : Filter ι) (S : Finset TBin)
    (w : ∀ i, γ i → ℝ) (g : ∀ i, γ i → GBin) (t : ∀ i, γ i → TBin) : Prop where
  g_symm i a : (g i a).IsSymm
  t_symm i a : (t i a).IsSymm
  t_mem i a : t i a ∈ S
  fourth : IsBoundedUnder (· ≤ ·) l fun i => ∑ a, w i a * ‖g i a‖ ^ 4
  mean_g : Tendsto (fun i => ∑ a, w i a • g i a) l (𝓝 0)
  mean_t : Tendsto (fun i => ∑ a, w i a • realM (t i a)) l (𝓝 0)
  det : Tendsto (fun i => ∑ a, w i a * (realM (t i a)).det) l (𝓝 0)
  mixed u v : Tendsto (fun i => ∑ a, w i a * (quadM (g i a) u *
    quadM (realM (t i a)) v)) l (𝓝 (β⁻¹ * (u ⬝ᵥ v)^2))

end OAI.NumberTheory.BSD.RADCOM.C11
