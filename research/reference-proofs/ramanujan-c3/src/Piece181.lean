import Commute181
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open BoundedContinuousFunction

structure PerfectPiece where
  E : Type
  K : Type
  C : Type
  [field : Field E]
  [normed : NormedField K]
  [complete : CompleteSpace K]
  [closed : IsAlgClosed K]
  [ultra : IsUltrametricDist K]
  [constField : Field C]
  [constClosed : IsAlgClosed C]
  c : C →+* E
  j : C →+* K
  p : ℕ
  [prime : Fact p.Prime]
  [char : CharP K p]
  family : AbsoluteFamily c j

namespace PerfectPiece
attribute [local instance] PerfectPiece.field PerfectPiece.normed PerfectPiece.complete
  PerfectPiece.closed PerfectPiece.ultra PerfectPiece.constField PerfectPiece.constClosed
  PerfectPiece.prime PerfectPiece.char
variable (P : PerfectPiece)
abbrev Space := P.family.Space
def ring : Subring (P.Space →ᵇ P.K) := perfectClosure P.p P.family.system.completed

theorem no_split (f : P.Space →ᵇ P.K) (hf : f ∈ P.ring) (he : IsIdempotentElem f) :
    f = 0 ∨ f = 1 := by
  have hc : IsClosed (P.family.system.completed : Set (P.Space →ᵇ P.K)) :=
    Subring.isClosed_topologicalClosure _
  exact P.family.no_split f (descends P.p _ hc f he hf) he

theorem perfect (f : P.Space →ᵇ P.K) (hf : f ∈ P.ring) :
    ∃ g ∈ P.ring, g ^ P.p = f :=
  ⟨_,root_mem P.p _ f hf,rootFunction_pow P.p f⟩
#print axioms perfect
def Cuts {D : Type} (r : P.Space → D) : Prop :=
  ∀ d, ∃ f ∈ P.ring, ∀ x, (r x = d → f x = 1) ∧ (r x ≠ d → f x = 0)

theorem cut_equal {D : Type} {r : P.Space → D} (h : P.Cuts r) (x y : P.Space) :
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
  rcases P.no_split f hf he with h0|h1
  · have hx := (hd x).1 rfl
    rw [h0,zero_apply] at hx
    exact zero_ne_one hx
  have hy := (hd y).2 (Ne.symm hne)
  rw [h1,one_apply] at hy
  exact one_ne_zero hy

structure Section (s : P.Space → ℂ) where
  D : ℕ → Type
  [finite : ∀ n, Finite (D n)]
  reduction : ∀ n, P.Space → D n
  cuts : ∀ n, P.Cuts (reduction n)
  decode : (∀ n, D n) → ℂ
  recover : ∀ x, decode (fun n => reduction n x) = s x

theorem Section.constant {s : P.Space → ℂ} (a : P.Section s) (x y : P.Space) :
    s x = s y := by
  rw [← a.recover x,← a.recover y]
  congr 1
  funext n
  exact P.cut_equal (a.cuts n) x y
#print axioms Section.constant
