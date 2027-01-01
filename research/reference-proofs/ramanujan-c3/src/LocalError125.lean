import RootPull125
namespace ResearchSupport.Defs.Ramanujan.C3.DegreeRoot
open Polynomial Topology Filter
noncomputable section
variable {K : Type} [NormedField K] [IsAlgClosed K]
variable {A : Type} [Group A] [TopologicalSpace A] (δ : A →* Kˣ) (hc : Continuous (fun x => (δ x : K)))
  {d : ℕ} {f : Kˣ →* Kˣ} (hf : LocalRoot d f)

include hc hf in
omit [IsAlgClosed K] in
theorem finite_error [CompactSpace A] : Set.Finite (Set.range fun x => δ x / f (δ x) ^ d) := by
  apply IsLocallyConstant.range_finite
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨r,hr,h⟩ := hf 1 zero_lt_one
  filter_upwards [diff_small δ hc x hr] with y hy
  have eq := (h _ hy).2
  rw [_root_.map_div,div_pow] at eq
  exact div_eq_div_iff_mul_eq_mul.mpr (by
    rw [mul_comm (δ x)]
    exact (div_eq_div_iff_mul_eq_mul.mp eq.symm))

#print axioms finite_error
