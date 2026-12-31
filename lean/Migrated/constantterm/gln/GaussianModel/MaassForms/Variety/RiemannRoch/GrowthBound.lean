-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Variety.RiemannRoch.Main

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [Nonempty ι] {X : ∀ n, Sys (Ω n)}

theorem hull_slow_box (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, ∀ V a (m : ℕ) Λ, (𝓕.scale k).Box V a → 0 ≤ Λ →
    letI L := (fun n => X n ^ k n) ^ m * V
    (𝓕.scale k).hull L Λ = min ((𝓕.scale k).vol ((𝓕.scale k).cls L)) Λ :=
  (Growth.coversLines x).mono fun _ h V a m _ v l => (h V a m v).hull_eq l

end
end Maass.Varieties
