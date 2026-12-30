import Overlap180
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration WordComparison
noncomputable section
variable {W Δ : Type} [Group W] [Group Δ] [TopologicalSpace W] {n : ℕ}
  {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
  (D : WeilFrame W) (φ : W →* Δ) (f : V →ₗ[ℂ] U)
  (S : LegMaps V W G J n) (T : LegMaps U Δ G J n)
local instance (L : LegMaps U Δ G J n) (C : Coefficient G J n) : AddCommGroup (L.M C) := L.add C
local instance (L : LegMaps U Δ G J n) (C : Coefficient G J n) : Module ℂ (L.M C) := L.linear C

variable {E K : Type} [Field E] [NormedField K] [IsAlgClosed K] [IsUltrametricDist K]
  [CompleteSpace K]

def GeometricComparison (E K : Type) [Field E] [NormedField K] [IsAlgClosed K]
    [IsUltrametricDist K] [CompleteSpace K] : Prop :=
  ∀ C : Coefficient G J n, ∃ c : GeometricWindow D φ (S.act C) (T.act C) E K,
    (∀ v, c.matrix c.diagonal (S.create C v) = T.create C (f v)) ∧
    ∀ y, T.annihilate C (c.matrix c.diagonal y) = f (S.annihilate C y)


theorem geometric_window (h : GeometricComparison D φ f S T E K) :
    WindowComparison D φ f S T := by
  intro C
  obtain ⟨c,hc,ha⟩ := h C
  exact ⟨c.window,hc,ha⟩

variable {F : Type} [Field F] {m : ℕ} {B : MatrixFrame F m}
    {v : Ramanujan.Place F} (p : PlaceLift v)
    (L : ∀ i, LegMaps V p.weil B.G B.J i)
    (R : ∀ i, LegMaps U (Field.absoluteGaloisGroup F) B.G B.J i)

theorem geometric_word (b : ExcursionWord p.weil B.G B.J)
    (h : GeometricComparison p.frame p.toGlobal f (L b.arity) (R b.arity) E K) (x : V) :
    wordOperator R (globalizeWord (B := B) p b) (f x) = f (wordOperator L b x) :=
  window_word f p L R b (geometric_window _ _ _ _ _ h) x
#print axioms geometric_word
