import Conjectures.Bsd.ClosureExportTowerBridge.GeoA
namespace Dot3Private
open Conjectures.Bsd.SeedEcTower AG AG.Space
open CategoryTheory
theorem point_line_section_one_R532 {A : Type} [CommRing A] [IsLocalRing A]
    (L : Line (pt A)) : ∃ s : (pt A).Fn, s ∈ L.sects ∧ s (R := LR.self A) () = 1 := by
  let s : (pt A).Fn := fun R _ => (L.act ⟨Grid.one (R := LR.self A) (Algebra.ofId A R), fun _ => ()⟩ : R)
  refine ⟨s,?_,?_⟩
  · intro S t
    let f : ∀ i, Grid (fun _ : Unit => LR.self A) (t.R i) :=
      fun i => Grid.one (R := LR.self A) (Algebra.ofId A (t.R i))
    have hg : Grid.thenMap f t.grid = Grid.one (R := LR.self A) (Algebra.ofId A S) := by
      apply AlgHom.ext
      intro x
      change t.grid (fun i => algebraMap A (t.R i) (x ())) = algebraMap A S (x ())
      exact t.grid.commutes (x ())
    have hc := L.comp f t.grid (fun _ : Unit => ())
    rw [hg] at hc
    have hx : t.x = fun _ => () := funext fun i => Subsingleton.elim _ _
    change (L.act ⟨Grid.one (R := LR.self A) (Algebra.ofId A S),fun _ => ()⟩ : S) =
      (L.act ⟨t.grid,fun _ => ()⟩ : S) * t.grid (fun i =>
        (L.act ⟨Grid.one (R := LR.self A) (Algebra.ofId A (t.R i)),fun _ => ()⟩ : t.R i)) at hc
    change (L.act ⟨Grid.one (R := LR.self A) (Algebra.ofId A S),fun _ => ()⟩ : S) =
      (L.act ⟨t.grid,t.x⟩ : S) * t.grid (fun i =>
        (L.act ⟨Grid.one (R := LR.self A) (Algebra.ofId A (t.R i)),fun _ => ()⟩ : t.R i))
    rw [hx]
    exact hc
  · have he : Grid.one (R := LR.self A) (Algebra.ofId A (LR.self A)) = Grid.proj (fun _ : Unit => LR.self A) () := by
      apply AlgHom.ext
      intro x
      rfl
    change (L.act ⟨Grid.one (R := LR.self A) (Algebra.ofId A (LR.self A)),fun _ => ()⟩ : A) = 1
    rw [he]
    exact L.proj _ _ _
end Dot3Private
