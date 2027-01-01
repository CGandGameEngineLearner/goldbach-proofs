import Conjectures.EdgePublic.FerroCycleDensityMagnetization.GateProject
noncomputable section
namespace FTOD.CD.Gate
open Finset Equiv Matrix NormedSpace Lee Press Press.Disc
open scoped Classical

open scoped Matrix.Norms.L2Operator
variable {l : ℕ} {I J : Type} [Fintype I] [Fintype J] (e : J → I → X l)


def raw (p : J → Perm I) (β t : ℝ) (k : Outcome e) :=
  ∑ u : Col l, ∑ v : Col l, Axis.tilted l β t u v * wt e p k u v

def law (p : J → Perm I) (β t : ℝ) (k : Outcome e) := raw e p β t k / part l β t

lemma raw_nn (p : J → Perm I) (β t : ℝ) (k : Outcome e) :
    0 ≤ raw e p β t k := by
  have he : raw e p β t k = vec e p k ⬝ᵥ (Axis.tilted l β t *ᵥ vec e p k) := by
    simp only [raw,wt,mulVec,dotProduct,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he]
  exact FSM.psd_quad (Axis.tilted_pos _ _ _) _

lemma law_nn (p : J → Perm I) {β : ℝ} (hb : 0 < β) (t : ℝ) (k : Outcome e) :
    0 ≤ law e p β t k := div_nonneg (raw_nn _ _ _ _ _) (part_pos l hb t).le

lemma law_sum (he : Function.Injective (Function.uncurry e))
    (p : J → Perm I) {β : ℝ} (hb : 0 < β) (t : ℝ) :
    (∑ k, law e p β t k) = 1 := by
  simp only [law,raw,← sum_div]
  rw [Press.Basis.sum_switch]
  simp only [← mul_sum,outcome_one e he,mul_ite,mul_one,mul_zero]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]
  change trace (Axis.tilted l β t) / part l β t = 1
  rw [Axis.tilted_trace,div_self (part_pos _ hb _).ne']

lemma wt_mark (p : J → Perm I) (k : Outcome e) (u v : Col l)
    (h : wt e p k u v ≠ 0) (j : J) :
    num (marks e k j) = num (bits e u j) := by
  apply label_spec (p j)
  intro h0
  have hz : vec e p k u = 0 := by
    rw [vec,prod_eq_zero (mem_univ j) h0]
    simp
  exact h (by rw [wt,hz,zero_mul])

lemma law_marks (he : Function.Injective (Function.uncurry e))
    (p : J → Perm I) (β t : ℝ) (f : (J → I → Bool) → ℝ)
    (hf : ∀ x y : J → I → Bool, (∀ j, num (x j) = num (y j)) → f x = f y) :
    (∑ k, law e p β t k * f (marks e k)) = ∑ u, diagLaw l β t u * f (bits e u) := by
  have hp (x y : Col l) (k : Outcome e) :
      Axis.tilted l β t x y * wt e p k x y / part l β t * f (marks e k) =
      wt e p k x y * (Axis.tilted l β t x y / part l β t * f (bits e x)) := by
    by_cases h : wt e p k x y = 0
    · simp [h]
    rw [hf _ _ (wt_mark e p k x y h)]
    ring
  simp only [law,raw,sum_div,sum_mul]
  rw [Press.Basis.sum_switch]
  simp only [hp,← sum_mul,outcome_one e he,ite_mul,one_mul,zero_mul]
  simp [diagLaw]

lemma law_read (p : J → Perm I) (β t : ℝ) (s b : J → ℂ) :
    Read (law e p β t) (marks e) (score e p) s b =
      collect e β t (fun j => some (p j)) s b := by
  unfold Read collect
  simp only [law,raw,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,sum_div,sum_mul]
  rw [Press.Basis.sum_switch]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [outcome_gate,mul_sum,sum_div]
  exact sum_congr rfl fun k _ => by ring

end FTOD.CD.Gate
