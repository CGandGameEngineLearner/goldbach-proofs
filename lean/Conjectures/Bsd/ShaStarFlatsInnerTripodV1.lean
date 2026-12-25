import Mathlib
import Conjectures.Bsd.ClosureShaStarEuclidGoalV1

noncomputable section

open Conjectures.Bsd.ShaStarEuclidGoalV1
open Conjectures.Bsd.ShaAvInitialBaseV1

namespace TripodProofAux

private def duo {P Q : Type} (x : P) (y : Q) : WithLp 2 (P × Q) := WithLp.toLp 2 (x, y)

private lemma duo_dist {P Q : Type} [MetricSpace P] [MetricSpace Q] (x y : WithLp 2 (P × Q)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have h : dist x y = Real.sqrt (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
    rw [WithLp.prod_dist_eq_add (by simp), Real.sqrt_eq_rpow]
    norm_num
  rw [h, Real.sq_sqrt (by positivity)]

private lemma duo_sq {P Q : Type} [MetricSpace P] [MetricSpace Q]
    (x x' : P) (y y' : Q) :
    dist (duo x y) (duo x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 :=
  duo_dist (duo x y) (duo x' y')

end TripodProofAux

open TripodProofAux

theorem Conjectures.Bsd.ShaStarFlatsInnerTripodV1 :
    (Conjectures.Bsd.ShaStarEuclidGoalV1.StarFlatsInnerTripodProp) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    exact ⟨ℝ, inferInstance, inferInstance, id, fun _ _ => rfl, rfl, ⟨x, rfl⟩, ⟨y, rfl⟩⟩
  · intro x y
    obtain ⟨r, s, h, g, g'⟩ := OAI.NumberTheory.EllipticRank.Star.Hub.pair_line x y
    exact ⟨ℝ, inferInstance, inferInstance, OAI.NumberTheory.EllipticRank.Star.Hub.line r s,
      (OAI.NumberTheory.EllipticRank.Star.Hub.isometry_line h).dist_eq,
      OAI.NumberTheory.EllipticRank.Star.Hub.line_zero r s, g, g'⟩
  · intro P Q _ _ o q hP hQ x y
    obtain ⟨V, _, _, e, de, e0, ⟨u, eu⟩, v, ev⟩ := hP x.fst y.fst
    obtain ⟨V', _, _, e', de', e0', ⟨u', eu'⟩, v', ev'⟩ := hQ x.snd y.snd
    refine ⟨WithLp 2 (V × V'), inferInstance, inferInstance,
      fun z => duo (e z.fst) (e' z.snd), ?_, ?_,
      ⟨duo u u', congrArg₂ duo eu eu'⟩, duo v v', congrArg₂ duo ev ev'⟩
    · intro a b
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [duo_sq, de, de', duo_dist a])
    · exact congrArg₂ duo e0 e0'

end
