-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField

open Filter Complex Topology

namespace GeneralLinearForms.LanglandsGroupStatements

theorem nz_prod {ι : Type} {U : Set ℂ} (e : Multiset ι) (g : ι → ℂ → ℂ) (h : ∀ x ∈ e, DifferentiableOn ℂ (g x) U) :
    DifferentiableOn ℂ (fun s => (e.map fun x => g x s).prod) U := by
  induction e using Multiset.induction_on with
  | empty => simp
  | cons x e ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h x (Multiset.mem_cons_self _ _)).mul (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))

end GeneralLinearForms.LanglandsGroupStatements
