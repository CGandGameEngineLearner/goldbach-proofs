import LookupOperation
import CalcLanguage

namespace GoldbachEnergy

structure LookupInstruction where
  op : LookupOp
  left : Nat
  right : Nat
  bound : RatBounds

def LookupInstruction.shape (i : LookupInstruction) : TemplateStep := ⟨i.op.code,i.left,i.right⟩

def lookupCheck (t : Nat → LookupEntry) (inputs : Nat → RatBounds) : List LookupInstruction → Array RatBounds → Bool
  | [],_ => true
  | i::is,b => i.op.test t inputs i.bound (b.getD i.left zeroBounds) (b.getD i.right zeroBounds) &&
      lookupCheck t inputs is (b.push i.bound)

def lookupBounds : List LookupInstruction → Array RatBounds → Array RatBounds
  | [],b => b
  | i::is,b => lookupBounds is (b.push i.bound)

private theorem step_consistent {b : Array RatBounds} {v : Array ℝ} (hc : Consistent b v)
    {s : RatBounds} {x : ℝ} (hx : s.Contains x) : Consistent (b.push s) (v.push x) := by
  obtain ⟨hs,h⟩ := hc
  constructor
  · simp [hs]
  intro j
  by_cases hj : j < b.size
  · have hv : j < v.size := hs ▸ hj
    simpa [Array.getD,hj,hv,hj.le,hv.le,Array.getElem_push] using h j
  by_cases he : j=b.size
  · subst j; simpa [Array.getD,hs,Array.getElem_push] using hx
  · have hb : ¬j < (b.push s).size := by simp; omega
    have hv : ¬j < (v.push x).size := by simp; omega
    have hnb : ¬j ≤ b.size := by omega
    have hnv : ¬j ≤ v.size := by omega
    simp [Array.getD,hnb,hnv,zeroBounds,RatBounds.Contains]


theorem lookup_sound {t : Nat → LookupEntry} (ht : ∀ j,(t j).Correct)
    {inputs : Nat → RatBounds} {input : Nat → ℝ} (hi : ∀ j,(inputs j).Contains (input j))
    (is : List LookupInstruction) {b : Array RatBounds} {v : Array ℝ}
    (hv : Consistent b v) (hc : lookupCheck t inputs is b=true) :
    Consistent (lookupBounds is b) (templateValues input (is.map LookupInstruction.shape) v) := by
  induction is generalizing b v with
  | nil => exact hv
  | cons i is ih =>
    obtain ⟨check,next⟩ := Bool.and_eq_true_iff.mp hc
    exact ih (step_consistent hv (i.op.correct ht hi (hv.2 _) (hv.2 _) check)) next

private theorem at_mapped_lookup (input : ℕ → ℝ) (a : Array MathExpr) (i : Nat) :
    (a.map (MathExpr.real input)).getD i 0 = (a.getD i (.rational 0)).real input := by
  by_cases h : i < a.size
  · simp [Array.getD,h]
  · simp [Array.getD,h,MathExpr.real]

theorem lookup_bound {t : Nat → LookupEntry} (ht : ∀ j,(t j).Correct)
    {inputs : Nat → RatBounds} {input : Nat → ℝ} (hi : ∀ j,(inputs j).Contains (input j))
    (is : List LookupInstruction) (ts : List TemplateStep) (hs : is.map LookupInstruction.shape=ts)
    (hc : lookupCheck t inputs is #[]=true) (j : Nat) (e : MathExpr)
    (he : (buildFormula ts #[]).getD j (.rational 0)=e) :
    ((lookupBounds is #[]).getD j zeroBounds).Contains (e.real input) := by
  have h := (lookup_sound ht hi is (v:=#[]) ⟨rfl,by simp [Array.getD,zeroBounds,RatBounds.Contains]⟩ hc).2 j
  rw [hs] at h
  have v := compiled_formula ts input #[]
  simp only [Array.map_empty] at v
  rwa [v,at_mapped_lookup,he] at h

#print axioms lookup_bound
end GoldbachEnergy
