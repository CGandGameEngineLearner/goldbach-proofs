import BindPool

namespace GoldbachEnergy

def poolOK (p : Pool) (t : Nat → LookupEntry) := (Array.range p.size).all (p.test t)

theorem poolOK_at {p : Pool} {t : Nat → LookupEntry} (h : poolOK p t=true) (i : Nat) (hi : i < p.size) :
    p.test t i=true := by
  have f := (Array.all_eq_true.mp h) i (by simpa using hi)
  simpa using f

private theorem mapped_real (v : Nat → ℝ) (a : Array MathExpr) (j : Nat) :
    (a.map (MathExpr.real v)).getD j 0 = (a.getD j (.rational 0)).real v := by
  by_cases h : j < a.size <;> simp [Array.getD,h,MathExpr.real]

theorem bounded_root {p : Pool} {t : Nat → LookupEntry} (ht : ∀ j,(t j).Correct)
    (hp : poolOK p t=true) {f : Nat → ℚ} (ss : List (TemplateStep × Nat))
    (ts : List TemplateStep) (shape : ss.map Prod.fst=ts) (ok : checkBindings p f ss #[]=true)
    (j k : Nat) (e : MathExpr) (formula : (buildFormula ts #[]).getD j (.rational 0)=e)
    (loc : j < (bindingOutput ss #[]).size) (idx : (bindingOutput ss #[]).getD j 0=k) (hk : k < p.size) :
    (p.node k).bound.Contains (e.real (fun i => f i)) := by
  let v : Nat → ℝ := fun i => f i
  have h := bindings_sound p f ss #[] ok
  simp only [shape,Array.map_empty] at h
  have he := compiled_formula ts v #[]
  simp only [Array.map_empty] at he
  have atJ := congrArg (fun a : Array ℝ => a.getD j 0) (he.symm.trans h)
  rw [mapped_real,formula] at atJ
  simp only [Array.getD,loc,Array.size_map,dif_pos] at idx atJ
  change (bindingOutput ss #[])[j]'loc = k at idx
  have mappedLoc : j < ((bindingOutput ss #[]).map p.value).size := by simpa using loc
  change e.real v = ((bindingOutput ss #[]).map p.value)[j]'mappedLoc at atJ
  rw [Array.getElem_map,idx] at atJ
  rw [atJ]
  exact p.correct ht (poolOK_at hp) k hk

#print axioms bounded_root
end GoldbachEnergy
