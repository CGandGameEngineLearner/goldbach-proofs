import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ScS06Capacity

private abbrev sgPgInst := Conjectures.Bsd.SgCapacityScreenV1.Bose.PgInst

private theorem sgCapScreen {S I ι : Type} [Fintype I] [Nonempty I] [Fintype ι]
    {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaStarGrowV1.SgRate W) {f : I → S} {t : S} {D ρ A : ℝ}
    [sgPgInst]
    (hρ : 1 < ρ)
    (hn : (Fintype.card I : ℝ) ≤ ρ ^ (Fintype.card ι + 1))
    (g : Conjectures.Bsd.ShaStarGrowV1.SgLoft ι → S)
    (he : ∀ x y, p.d (g x) (g y) = dist x y)
    (hA : 0 ≤ A)
    (hp : ∀ i, ∃ a ∈ Set.Ioc (0 : ℝ) A, Conjectures.Bsd.ShaStarGrowV1.SgPillar p.d g (f i) a)
    (far : D + ρ * A < p.d t (g 0))
    (N : ℕ) : Conjectures.Bsd.ShaStarGrowV1.SgHit p f t D N :=
  Conjectures.Bsd.SgCapacityScreenV1.Cap.Capacity.screen hρ hn g he hA hp far N

theorem Conjectures.Bsd.SgCapacityScreenV1 :
    Conjectures.Bsd.ShaStarGrowV1.SgCapacityScreenProp := by
  intro hpg S I ι _ _ _ W p f t D ρ A hρ hn g he hA hp far N
  have : sgPgInst := ⟨hpg⟩
  exact sgCapScreen p hρ hn g he hA hp far N
