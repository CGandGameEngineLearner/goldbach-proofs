import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.UnitClasses
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.UnitWitness

namespace X13
open Polynomial NumberField

theorem square_element {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℚ (θ : K) = F) (hd : Module.finrank ℚ K = 6)
    {u : ℤ[X]} (hu : Form u)
    (hf : ∃ ε : (𝓞 K)ˣ, ∃ α : 𝓞 K, aeval θ u = (ε : 𝓞 K) * α^2) :
    IsSquare (aeval (θ : K) (rat u)) := by
  obtain ⟨i, hi, ht⟩ := hasIota hmin
  obtain ⟨e, z, he⟩ := hf
  have h7 := red2_form hmin hd hi ht hu he
  obtain ⟨b,hb⟩ := square_of_residue hmin hd hi ht (residue_lifts hi ht) e h7
  change IsSquare (aeval (θ : K) (u.map (algebraMap ℤ ℚ)))
  rw [aeval_map_algebraMap, LocalSquare.map_eval θ (algebraMap (𝓞 K) K),
    he, ← hb, Units.val_pow_eq_pow_val, ← mul_pow, map_pow]
  exact ⟨_,pow_two _⟩

end X13
