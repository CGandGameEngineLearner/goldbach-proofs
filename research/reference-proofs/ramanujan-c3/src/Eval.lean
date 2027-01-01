import Delta
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Module
noncomputable section
variable {A : Type} [Group A] [TopologicalSpace A]
    (D : LeviDecomposition A)



variable [IsTopologicalGroup A]
    {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : A →* End ℂ V} {σ : D.L →* End ℂ W}
    {χ : D.L →* ℂˣ} {δ : D.P →* ℂˣ}

def wholeEval (σ : D.L →* End ℂ W) (χ : D.L →* ℂˣ) (δ : D.P →* ℂˣ) :
    D.inductionSpace (twistAction σ χ) δ →ₗ[ℂ] W where
  toFun f := f.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsTopologicalGroup A] in
theorem whole_eval_at (h : D.L = ⊤) (hd : D.HalfModulus δ) (hc : ∀ l, (χ l : ℂ) = 1)
    (f : D.inductionSpace (twistAction σ χ) δ) (a : D.L) :
    f.val a.val = σ a (wholeEval D σ χ δ f) := by
  have e := f.property.1 (Subgroup.inclusion D.le a) 1
  rw [whole_delta D h hd,D.retract,mul_one,one_smul] at e
  change f.val a.val = (χ a : ℂ) • σ a (f.val 1) at e
  rw [hc,one_smul] at e
  exact e

omit [IsTopologicalGroup A] in
theorem whole_eval_injective (h : D.L = ⊤) (hd : D.HalfModulus δ) (hc : ∀ l, (χ l : ℂ) = 1) :
    Function.Injective (wholeEval D σ χ δ) := by
  intro f g e
  apply Subtype.ext
  funext x
  let a := (wholeGroup D h).symm x
  exact (whole_eval_at D h hd hc f a).trans ((congrArg (σ a) e).trans
    (whole_eval_at D h hd hc g a).symm)

theorem whole_eval_action (h : D.L = ⊤) (hd : D.HalfModulus δ) (hc : ∀ l, (χ l : ℂ) = 1)
    (f : D.inductionSpace (twistAction σ χ) δ) (a : D.L) :
    wholeEval D σ χ δ (D.normalizedInduction (twistAction σ χ) δ a.val f) =
      σ a (wholeEval D σ χ δ f) := by
  change f.val (1 * a.val) = _
  rw [one_mul]
  exact whole_eval_at D h hd hc f a
