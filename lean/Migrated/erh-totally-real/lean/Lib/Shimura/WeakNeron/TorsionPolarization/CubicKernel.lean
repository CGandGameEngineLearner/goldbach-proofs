import Lib.Shimura.WeakNeron.TorsionPolarization.GeneratorCancellation

/-! # The geometric meaning of cubic kernel equations -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace New.WeakNeron.TorsionPolarization.Reconstruction
open CubePerf

variable {Y : Scheme.{0}} {η ι ν I J : Type} {M : LineBundle Y η} {B : LineBundle Y ι}
    {N : LineBundle Y ν} {a : ℕ} {R : Type} [CommRing R] (f : Y ⟶ Spec (.of R))
    (d : I → Sec (M.inv.mul B)) (e : J → Sec (M.mul B)) (b : Fin a → Sec B)
    (A : J → I → Fin a → Sec N) (δ : ι → ν) (hδ : ∀ j, B.opens j ≤ N.opens (δ j))
    (hA : ∀ v k w i j (U : Y.Opens) (hi : U ≤ M.opens i) (hj : U ≤ B.opens j),
      coord (A v k w) (δ j) (hj.trans (hδ j)) =
        twistCoord (e v) i j hi hj * twistCoord (d k) i j hi hj * coord (b w) j hj)

include hA

theorem combine_cubic_coord (v : J) (k : I) (x : Fin a → R) (i : η) (j : ι) {U : Y.Opens}
    (hi : U ≤ M.opens i) (hj : U ≤ B.opens j) :
    coord (combine f (A v k) x) (δ j) (hj.trans (hδ j)) =
      twistCoord (e v) i j hi hj * twistCoord (d k) i j hi hj * coord (combine f b x) j hj := by
  rw [coord_combine,coord_combine,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [hA v k w i j U hi hj]
  ring

theorem combine_cubic_iff (x : I → Fin a → R) :
    (∀ k l v, combine f (A v l) (x k) = combine f (A v k) (x l)) ↔
      TestedCompatible d e (fun k ↦ combine f b (x k)) := by
  have hc := combine_cubic_coord f d e b A δ hδ hA
  constructor
  · intro h k l v i j U hi hj
    rw [← hc v l (x k) i j hi hj, ← hc v k (x l) i j hi hj, h k l v]
  · intro h k l v
    apply sec_ext (fun p : η × ι ↦ (M.mul B).opens p) (fun p ↦ δ p.2)
      (fun p ↦ inf_le_right.trans (hδ p.2)) (M.mul B).cover
    intro p
    let V := (M.mul B).opens p
    exact (hc v l (x k) p.1 p.2 (U := V) inf_le_left inf_le_right).trans <|
      (h k l v p.1 p.2 V inf_le_left inf_le_right).trans
        (hc v k (x l) p.1 p.2 (U := V) inf_le_left inf_le_right).symm

end New.WeakNeron.TorsionPolarization.Reconstruction
