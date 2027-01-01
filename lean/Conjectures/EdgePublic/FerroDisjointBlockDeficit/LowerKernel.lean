import Conjectures.EdgePublic.FerroDisjointBlockDeficit.LowerDefs

noncomputable section
namespace FTOD.EndWindow.Last
open Finset Equiv Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator

variable {U E : Type} [Fintype U]

def jump (f : U → U) : FSM.Mat U :=
  fun x y => if y = f x then 1 else 0

def gen (d : E → U → U) (A : Finset E) : FSM.Mat U :=
  ∑ i ∈ A, jump (d i)

def evolve (d : E → U → U) (A : Finset E) (t : ℝ) (F : U → ℝ) (x : U) :=
  (exp (t • gen d A) *ᵥ F) x

theorem jump_eval (f : U → U) (F : U → ℝ) (x : U) :
    (jump f *ᵥ F) x = F (f x) := by
  simp [jump, Matrix.mulVec, dotProduct, ite_mul]

theorem jump_comp (f g : U → U) : jump f * jump g = jump (g ∘ f) := by
  ext x y
  simp only [jump, Matrix.mul_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true, Function.comp_apply]

theorem gen_apply (d : E → U → U) (A : Finset E) (F : U → ℝ) (x : U) :
    (gen d A *ᵥ F) x = ∑ i ∈ A, F (d i x) := by
  simp only [gen, sum_mulVec, Finset.sum_apply, jump_eval]

theorem gen_succ (d : E → U → U) (A : Finset E) (F : U → ℝ) (x : U) (n : ℕ) :
    (gen d A ^ (n+1) *ᵥ F) x = ∑ i ∈ A, (gen d A ^ n *ᵥ F) (d i x) := by
  rw [pow_succ', ← mulVec_mulVec, gen_apply]

theorem evolve_series (d : E → U → U) (A : Finset E) (t : ℝ) (F : U → ℝ) (x : U) :
    evolve d A t F x =
      ∑' n : ℕ, t^n / (n.factorial:ℝ) * (gen d A ^ n *ᵥ F) x := by
  let M := t • gen d A
  have he : HasSum (fun n : ℕ => ((n.factorial:ℝ)⁻¹) • M^n) (exp M) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) M).hasSum
  have h := hasSum_sum (s := (univ : Finset U)) fun y _ =>
    (Pi.hasSum.mp (Pi.hasSum.mp he x) y).mul_right (F y)
  refine h.tsum_eq.symm.trans (tsum_congr fun n => ?_)
  simp only [M, smul_pow, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem evolve_nonneg (d : E → U → U) (A : Finset E) {t : ℝ} (ht : 0 ≤ t)
    (x y : U) : 0 ≤ exp (t • gen d A) x y := by
  let F : U → ℝ := fun z => if z = y then 1 else 0
  have ha : evolve d A t F x = exp (t • gen d A) x y := by
    simp [evolve, Matrix.mulVec, dotProduct, F]
  rw [← ha, evolve_series]
  have h (n : ℕ) (z : U) : 0 ≤ (gen d A ^ n *ᵥ F) z := by
    induction n generalizing z with
    | zero => simp only [pow_zero, one_mulVec, F]; split <;> norm_num
    | succ n ih =>
      rw [gen_succ]
      exact sum_nonneg fun _ _ => ih _
  exact tsum_nonneg fun n => mul_nonneg (by positivity) (h n x)

theorem evolve_restrict (d : E → U → U) {A B : Finset E} (hAB : B ⊆ A)
    (t : ℝ) (F : U → ℝ) (p : U → Prop) (hz : ∀ x, p x → F x = 0)
    (hinv : ∀ i ∈ A, ∀ x, p x → p (d i x))
    (hkill : ∀ i ∈ A, i ∉ B → ∀ x, p (d i x)) (x : U) :
    evolve d A t F x = evolve d B t F x := by
  have h0 (n : ℕ) (y : U) (hy : p y) : (gen d A ^ n *ᵥ F) y = 0 := by
    induction n generalizing y with
    | zero => simpa using hz y hy
    | succ n ih =>
      rw [gen_succ]
      exact sum_eq_zero fun i hi => ih _ (hinv i hi y hy)
  rw [evolve_series, evolve_series]
  refine tsum_congr fun n => congrArg (fun c : ℝ => t^n / (n.factorial:ℝ) * c) ?_
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [gen_succ, gen_succ, ← Finset.sum_subset hAB (fun i hi h => h0 n (d i x) (hkill i hi h x))]
    exact sum_congr rfl fun _ _ => ih _

theorem evolve_congr (d : E → U → U) (A : Finset E)
    (t : ℝ) (F G : U → ℝ) (p : U → Prop) (he : ∀ x, p x → F x = G x)
    (hinv : ∀ i ∈ A, ∀ x, p x → p (d i x)) (x : U) (hx : p x) :
    evolve d A t F x = evolve d A t G x := by
  rw [evolve_series, evolve_series]
  refine tsum_congr fun n => congrArg (fun c : ℝ => t^n / (n.factorial:ℝ) * c) ?_
  induction n generalizing x with
  | zero => simpa using he x hx
  | succ n ih =>
    rw [gen_succ, gen_succ]
    exact sum_congr rfl fun i hi => ih _ (hinv i hi x hx)

theorem evolve_split [DecidableEq E] (d : E → U → U) (A B : Finset E) (hd : Disjoint A B)
    (hc : ∀ i ∈ A, ∀ j ∈ B, Function.Commute (d i) (d j))
    (t : ℝ) (F : U → ℝ) (x : U) :
    evolve d (A ∪ B) t F x = evolve d A t (evolve d B t F) x := by
  have h : Commute (gen d A) (gen d B) := by
    change gen d A * gen d B = gen d B * gen d A
    unfold gen
    rw [Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [jump_comp, jump_comp]
    exact congrArg jump (funext fun y => (hc i hi j hj y).symm)
  have hu : gen d (A ∪ B) = gen d A + gen d B := sum_union hd
  change (exp (t • gen d (A ∪ B)) *ᵥ F) x =
    (exp (t • gen d A) *ᵥ (exp (t • gen d B) *ᵥ F)) x
  rw [hu, smul_add, Matrix.exp_add_of_commute _ _ ((h.smul_left t).smul_right t),
    mulVec_mulVec]

end FTOD.EndWindow.Last
