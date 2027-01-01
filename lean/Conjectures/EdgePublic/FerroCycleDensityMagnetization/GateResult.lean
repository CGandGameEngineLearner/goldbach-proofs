import Conjectures.EdgePublic.FerroCycleDensityMagnetization.GateLaw
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.GateMotion
noncomputable section
namespace FTOD.CD.Gate
open Finset Equiv Matrix NormedSpace Lee Press Press.Disc
open scoped Classical

open scoped Matrix.Norms.L2Operator

variable {l : ℕ} {I J : Type} [Fintype I] [Fintype J] (e : J → I → X l)


lemma law_exp (he : Function.Injective (Function.uncurry e)) {ρ : J → Perm (X l)}
    (hh : Outside e ρ) {p : J → Perm I} (hp : Fits e ρ p) (β t v : ℝ) :
    (∑ k, law e p β t k * Real.exp (v * ∑ j, score e p k j)) =
    Axis.mean l β t (exp (v • ∑ j, CD.sym (ρ j))) := by
  rw [Axis.mean,trace_mul_comm,trace]
  simp only [diag_apply,Matrix.mul_apply,law,raw,sum_div,sum_mul]
  rw [Press.Basis.sum_switch]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [exp_kernel e he hh hp,mul_sum,sum_div]
  exact sum_congr rfl fun k _ => by ring

theorem read_perm (he : Function.Injective (Function.uncurry e)) (hn : 2 ≤ Fintype.card I)
    {β t : ℝ} (hb : 0 < β) (ht : 0 < t) (ρ : J → Perm (X l))
    (hh : ∀ j x, x ∉ Set.range (e j) → ρ j x = x) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (y : Ω → J → I → Bool) (χ : Ω → J → ℝ),
    (∀ u, 0 ≤ w u) ∧ (∑ u, w u) = 1 ∧ (∀ u j, |χ u j| ≤ 1) ∧ Safe w y χ ∧
    (∀ f : (J → I → Bool) → ℝ, (∀ x y : J → I → Bool,
      (∀ j, (univ.filter fun i => x j i = true).card =
        (univ.filter fun i => y j i = true).card) → f x = f y) →
      (∑ u, w u * f (y u)) = ∑ u, diagLaw l β t u * f (fun j i => u (e j i))) ∧
    (∀ v : ℝ, (∑ u, w u * Real.exp (v * ∑ j, χ u j)) =
      Axis.mean l β t (exp (v • ∑ j, CD.sym (ρ j)))) := by
  obtain ⟨p,hp⟩ := choose_inside e he ρ hh
  refine ⟨Outcome e, inferInstance, law e p β t, marks e, score e p,
    law_nn e p hb t, law_sum e he p hb t, ?_, ?_, law_marks e he p β t,
    law_exp e he hh hp β t⟩
  · exact fun k j => abs_eig (shift (p j)) (k.2 j).2
  intro s b ha
  rw [law_read]
  exact collect_ne e he hn hb ht _ _ _ ha

end FTOD.CD.Gate
