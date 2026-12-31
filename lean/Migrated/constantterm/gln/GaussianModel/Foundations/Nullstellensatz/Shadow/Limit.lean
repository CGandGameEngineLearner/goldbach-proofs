-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import GaussianModel.Foundations.Nullstellensatz.Ultraproducts

namespace GaussianFoundations.Nullstellensatz.SitedUltraproduct
open _root_.GaussianFoundations.Flag Galois Shadow Filter Topology Set

variable {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Sited (K i)] [∀ i, Complete (K i)] {Ω : Lin} [Sited Ω]
  (Λ : SitedUltraproduct 𝒰 K Ω) [Λ.Termwise] {T U : Set Site} {a b a' b' : ℝ}

theorem exists_lim_on_sites {X : Ω.Sub ι} (o : On T X) : ∃ Y, Families.supported K Y ∧ (∀ i, On T (Y i)) ∧ Λ.lim Y = X := by
  obtain ⟨X, p, rfl⟩ := Λ.surjective X
  obtain ⟨S, l, c, o⟩ := On.exists_countable o
  obtain ⟨U, u, x⟩ := id p
  obtain ⟨g, f, d⟩ := Site.exists_move_off c u (u.mono sdiff_le) (disjoint_sdiff_right (s := S) (t := U))
  have q := supported_of_on c fun i => nearestOn_on S (X i)
  refine ⟨_, q, fun i => On.mono (nearestOn_on ..) l, .symm ((Λ.lim_eq_iff p q).2 (squeeze_zero (fun _ => dist_nonneg)
    (fun i => dist_nearestOn (x i) (On.image (x i) g) fun s m => ?_) ((Λ.lim_eq_iff p (Families.perm_mem _ g p)).1 ?_)))⟩
  · exact by_contra fun n => disjoint_left.1 d ⟨m.2, n⟩ m.1
  · rw [Λ.lim_perm g p, On.fixed o f]

variable [Complete Ω]

end GaussianFoundations.Nullstellensatz.SitedUltraproduct
