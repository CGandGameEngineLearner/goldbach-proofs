import RankFromPair
namespace ResearchSupport.Defs.Ramanujan.C3.RootPair
open Matrix
noncomputable section
variable {K : Type} [Field K]

variable {n r : ℕ} {J : Subgroup (GLPoints n K)} {T : TorusChart r J} {a : Weight r}

abbrev Line (K : Type) [Field K] := SplitPoints 1 K

theorem coord_mem (K : Type) [Field K] (d : ℤ) :
    (fun t : Line K => ((t 0 ^ d : Kˣ) : K)) ∈ weightSpan K 1 := by
  apply Submodule.subset_span
  refine ⟨fun _ => d,?_⟩
  funext t
  simp [weightCharacter,wtEval]

theorem const_mem (c : K) : (fun _ : Line K => c) ∈ weightSpan K 1 := by
  rw [show (fun _ : Line K => c) = c • (1 : Line K → K) by ext; simp]
  exact Submodule.smul_mem (weightSpan K 1) c weightSpan.one

theorem polynomial_mem (q : Polynomial K) {f : Line K → K} (hf : f ∈ weightSpan K 1) :
    (fun t => q.eval (f t)) ∈ weightSpan K 1 := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    simp only [Polynomial.eval_add]
    exact Submodule.add_mem _ hq hr
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    apply weightSpan.mul (const_mem c)
    induction n with
    | zero => simp only [pow_zero]; exact const_mem 1
    | succ n ih =>
      simp only [pow_succ]
      exact weightSpan.mul ih hf

def Family (g : Line K → GLPoints n K) : Prop :=
  ∀ i j, (fun t => (g t).val i j) ∈ weightSpan K 1

theorem Family.mul {g h : Line K → GLPoints n K} (hg : Family g) (hh : Family h) :
    Family (fun t => g t * h t) := by
  intro i j
  have e : (fun t => (g t * h t).val i j) =
      ∑ l, fun t => (g t).val i l * (h t).val l j := by
    funext t
    rw [Finset.sum_apply]
    exact Matrix.mul_apply
  rw [e]
  exact Submodule.sum_mem _ fun l _ => weightSpan.mul (hg i l) (hh l j)
