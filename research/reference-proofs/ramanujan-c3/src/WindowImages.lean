import WindowComparison
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration WordComparison
noncomputable section
attribute [local instance] SmoothModule.add SmoothModule.linear
variable {F : Type} [Field F] {m : ℕ} {B : MatrixFrame F m}
    {v : Ramanujan.Place F} (p : PlaceLift v)
    {H : Type} [Group H] [TopologicalSpace H] (M : SmoothModule H)
    (L : SmoothLegs H p.weil B.G B.J)
    (R : ∀ i, LegMaps M.V (Field.absoluteGaloisGroup F) B.G B.J i)

def WindowImages (n : ℕ) : Set M.V :=
  {x | ∃ (Y : SmoothModule H) (f : Y.V →ₗ[ℂ] M.V),
    (∀ a y, f (Y.π a y) = M.π a (f y)) ∧
    WindowComparison p.frame p.toGlobal f (L.legs Y n) (R n) ∧
    ∃ y, f y = x}

theorem on_window_span (b : ExcursionWord p.weil B.G B.J)
    (x : M.V) (hx : x ∈ Submodule.span ℂ (WindowImages p M L R b.arity)) :
    wordOperator R (globalizeWord (B := B) p b) x = (L.center b).op M x := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add u v _ _ hu hv => rw [map_add,map_add,hu,hv]
  | smul a u _ hu => rw [map_smul,map_smul,hu]
  | mem x hx =>
    obtain ⟨Y,f,hf,hw,y,rfl⟩ := hx
    exact (window_word f p (L.legs Y) R b hw y).trans
      ((L.center b).naturality Y M f hf y)

def SmoothImages (Y : SmoothModule H) : Set M.V :=
  {x | ∃ f : Y.V →ₗ[ℂ] M.V, (∀ a y, f (Y.π a y) = M.π a (f y)) ∧ ∃ y, f y = x}

theorem smooth_scalar (Y : SmoothModule H) (Z : BernsteinOperator H) (a : ℂ)
    (ha : ∀ y, Z.op Y y = a • y)
    (x : M.V) (hx : x ∈ Submodule.span ℂ (SmoothImages M Y)) : Z.op M x = a • x := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add u v _ _ hu hv => rw [map_add,hu,hv,smul_add]
  | smul b u _ hu => rw [map_smul,hu,smul_comm]
  | mem x hx =>
    obtain ⟨f,hf,y,rfl⟩ := hx
    rw [← Z.naturality Y M f hf y,ha,map_smul]
