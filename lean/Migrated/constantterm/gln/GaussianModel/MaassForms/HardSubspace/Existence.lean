-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.HardSubspace.Charges.Defs
import GaussianModel.MaassForms.HardSubspace.Permutations.Main
import GaussianModel.MaassForms.TwoLegs.Patterns.Existence
import GaussianModel.Foundations.Motives.Readings.Main
import GaussianModel.Foundations.Integers.Main
import GaussianModel.Foundations.Limit.Main
import GaussianModel.Foundations.Places.Main
import GaussianModel.Foundations.Sheaves.Main

namespace Maass.HardSubspace₂
open GaussianFoundations GaussianFoundations.Integers Filter

theorem halves {τ : Scale} {L : Lin} [World L] (𝓦 : Wide τ ℚ L) (v : L.M) (h : v + v = 0) : v = 0 := by
  have a := Adic.Admissible.const (τ := τ) (2⁻¹ : ℚ)
  obtain ⟨f, e⟩ : ∃ f : L.Map Unit Unit, f + f = 1 :=
    ⟨_, (𝓦.act_add (.unit τ) a a).symm.trans (by rw [← 𝓦.act_unit]; congr; ext; norm_num [Adic.asMatrix])⟩
  have : f (fun _ => v) + f (fun _ => v) = fun _ => v := congr($e fun _ => v)
  rw [← map_add, show ((fun _ => v) + fun _ => v : Unit → L.M) = 0 from funext fun _ => h, map_zero] at this
  exact (congrFun this ()).symm

theorem Separating.stretch {L L' : Lin} [World L] [World L'] {𝒰 e} (Λ : ModelUltralimit 𝒰 (fun _ => L) e L') (h : Separating (Neutral : Class L)) :
    Separating (Neutral : Class L') := by
  obtain ⟨c, p, h⟩ := h
  refine ⟨c, p, fun J ε q => (h J ε q).mono fun n h k g => ?_⟩
  obtain ⟨X, x, h⟩ := h k g
  obtain ⟨Y, t⟩ := Λ.exists_lim (X := fun _ => X) (.of_ht_le (C := 0) (.of_forall fun _ => ⟨x.1, by simp [x.2]⟩))
  have (m : ℕ) (g : Mat ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool))) : moved Y g = moved X g := by
    rw [moved, moved, tendsto_nhds_unique ((Λ.to_map g (t.right _)).tendsto_excess₂ (t.right _)) tendsto_const_nhds]
  exact ⟨Y, t.neutral fun _ => x, by simpa only [this] using h⟩

end Maass.HardSubspace₂
