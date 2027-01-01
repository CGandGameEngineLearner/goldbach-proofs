import Family180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section

variable {E K : Type} [Field E] [NormedField K]

attribute [local instance] Slice.field Slice.finite


namespace Family
variable [IsAlgClosed K] [IsUltrametricDist K] [CompleteSpace K] (F : Family E K)
open BoundedContinuousFunction

def Cuts {D : Type} (r : F.Space → D) : Prop :=
  ∀ d, ∃ f ∈ F.system.completed, ∀ x, (r x = d → f x = 1) ∧ (r x ≠ d → f x = 0)

theorem cut_equal {D : Type} {r : F.Space → D} (h : F.Cuts r) (x y : F.Space) :
    r x = r y := by
  obtain ⟨f,hf,hd⟩ := h (r x)
  have he : IsIdempotentElem f := by
    change f * f = f
    ext z
    rw [mul_apply]
    by_cases hz : r z = r x
    · rw [(hd z).1 hz,one_mul]
    rw [(hd z).2 hz,zero_mul]
  by_contra hne
  rcases F.no_split f hf he with h0|h1
  · have hx := (hd x).1 rfl
    rw [h0,zero_apply] at hx
    exact zero_ne_one hx
  have hy := (hd y).2 (Ne.symm hne)
  rw [h1,one_apply] at hy
  exact one_ne_zero hy

structure Section (s : F.Space → ℂ) where
  D : ℕ → Type
  [finite : ∀ n, Finite (D n)]
  reduction : ∀ n, F.Space → D n
  cuts : ∀ n, F.Cuts (reduction n)
  decode : (∀ n, D n) → ℂ
  recover : ∀ x, decode (fun n => reduction n x) = s x

theorem Section.constant {s : F.Space → ℂ} (a : F.Section s) (x y : F.Space) :
    s x = s y := by
  rw [← a.recover x,← a.recover y]
  congr 1
  funext n
  exact F.cut_equal (a.cuts n) x y
#print axioms Section.constant
