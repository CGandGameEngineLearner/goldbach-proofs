import LabelConsequence160
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]

def powerFn (a : Lattice r) (x : SatTorus r) := monomial x a

def laurent (r : ℕ) := Submodule.span ℂ (Set.range (powerFn (r := r)))

theorem power_mem (a : Lattice r) : powerFn a ∈ laurent r :=
  Submodule.subset_span ⟨a,rfl⟩

theorem power_add (a b : Lattice r) : powerFn (a+b) = powerFn a * powerFn b := by
  funext x
  simp only [powerFn,monomial,Pi.add_apply,Pi.mul_apply,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (x i).ne_zero _ _

theorem laurent_one : (1 : SatTorus r → ℂ) ∈ laurent r := by
  have e : powerFn (0 : Lattice r) = 1 := by ext; simp [powerFn,monomial]
  exact e ▸ power_mem _

theorem laurent_mul {f g : SatTorus r → ℂ} (hf : f ∈ laurent r) (hg : g ∈ laurent r) :
    f*g ∈ laurent r := by
  induction hf using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨a,rfl⟩ := ha
    induction hg using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨b,rfl⟩ := hb
      rw [← power_add]; exact power_mem _
    | zero => rw [mul_zero]; exact (laurent r).zero_mem
    | add _ _ _ _ u v => rw [mul_add]; exact (laurent r).add_mem u v
    | smul c _ _ u => rw [mul_smul_comm]; exact (laurent r).smul_mem c u
  | zero => rw [zero_mul]; exact (laurent r).zero_mem
  | add _ _ _ _ u v => rw [add_mul]; exact (laurent r).add_mem u v
  | smul c _ _ u => rw [smul_mul_assoc]; exact (laurent r).smul_mem c u

#print axioms laurent_mul
#print axioms laurent_one
