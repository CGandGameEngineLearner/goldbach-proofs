import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockBase

noncomputable section
namespace FTOD.FixedClock
open Finset Equiv Matrix NormedSpace EndWindow.Last
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {s : ℝ}

section
variable {U I : Type} [Fintype U] [DecidableEq U]
def runKer (d : I → U → U) (A : Finset I) (t : ℝ) (F : U → ℝ) (x : U) :=
  (exp (t • gen d A) *ᵥ F) x

theorem gen_next (d : I → U → U) (A : Finset I) (F : U → ℝ) (x : U) (n : ℕ) :
    (gen d A ^ (n+1) *ᵥ F) x = ∑ i ∈ A, (gen d A ^ n *ᵥ F) (d i x) := by
  rw [pow_succ', ← mulVec_mulVec, gen_apply]

theorem runKer_series (d : I → U → U) (A : Finset I) (t : ℝ) (F : U → ℝ) (x : U) :
    runKer d A t F x =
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

theorem runKer_nonneg (d : I → U → U) (A : Finset I) {t : ℝ} (ht : 0 ≤ t)
    (x y : U) : 0 ≤ exp (t • gen d A) x y := by
  let F : U → ℝ := fun z => if z = y then 1 else 0
  have ha : runKer d A t F x = exp (t • gen d A) x y := by
    simp [runKer, Matrix.mulVec, dotProduct, F]
  rw [← ha, runKer_series]
  have h (n : ℕ) (z : U) : 0 ≤ (gen d A ^ n *ᵥ F) z := by
    induction n generalizing z with
    | zero => simp only [pow_zero, one_mulVec, F]; split <;> norm_num
    | succ n ih =>
      rw [gen_next]
      exact sum_nonneg fun _ _ => ih _
  exact tsum_nonneg fun n => mul_nonneg (by positivity) (h n x)

end

theorem ker_nonneg (hs : 0 ≤ s) (w : W l) : 0 ≤ ker l s w :=
  runKer_nonneg _ _ hs _ _

def combine (u v : W l) : W l := (u.1 * v.1, u.2 ∪ v.2)

lemma combine_assoc (u v w : W l) :
    combine (combine u v) w = combine u (combine v w) := by
  simp only [combine,mul_assoc,union_assoc]

lemma combine_left (w : W l) : combine (zeroW l) w = w := by simp [combine,zeroW]

lemma combine_right (w : W l) : combine w (zeroW l) = w := by simp [combine,zeroW]

lemma combine_tick (u w : W l) (i : E l) :
    combine u (tick i w) = tick i (combine u w) := by
  simp only [combine,tick,mul_assoc,union_insert]

def readWord {n : ℕ} (a : Fin n → E l) : W l :=
  (FSM.net (tau l) a,univ.image a)

lemma read_snoc {n : ℕ} (a : Fin n → E l) (i : E l) :
    readWord (Fin.snocEquiv (fun _ : Fin (n+1) => E l) (i,a)) =
      combine (tick i (zeroW l)) (readWord a) := by
  refine Prod.ext ?_ ?_
  · simp only [readWord,FSM.snoc,combine,tick,zeroW,one_mul]
  · ext e
    simp only [readWord,combine,tick,zeroW,mem_union,mem_insert,notMem_empty,or_false,
      mem_image,mem_univ,true_and]
    rw [Fin.exists_fin_succ']
    simp [Fin.snocEquiv_apply,eq_comm,or_comm]

lemma gen_words (F : W l → ℝ) (n : ℕ) (u : W l) :
    (gen tick univ ^ n *ᵥ F) u = ∑ a : Fin n → E l, F (combine u (readWord a)) := by
  induction n generalizing u with
  | zero =>
    simp [readWord,combine,FSM.net]
  | succ n ih =>
    rw [gen_next,← (Fin.snocEquiv (fun _ : Fin (n+1) => E l)).sum_comp]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [ih,read_snoc,← combine_assoc,combine_tick,combine_right]

lemma row_ker (F : W l → ℝ) (s : ℝ) (u : W l) :
    runKer tick univ s F u = ∑ w, ker l s w * F (combine u w) := by
  have he : runKer tick univ s F u =
      runKer tick univ s (fun w => F (combine u w)) (zeroW l) := by
    rw [runKer_series,runKer_series]
    simp only [gen_words,combine_left]
  rw [he]
  rfl

lemma ker_add (F : W l → ℝ) (s t : ℝ) :
    ∑ w, ker l (s+t) w * F w = ∑ u, ker l s u * ∑ v, ker l t v * F (combine u v) := by
  have he : runKer tick univ (s+t) F (zeroW l) =
      runKer tick univ s (runKer tick univ t F) (zeroW l) := by
    rw [runKer,add_smul,Matrix.exp_add_of_commute _ _
      (((Commute.refl _).smul_left s).smul_right t),← mulVec_mulVec]
    rfl
  rw [row_ker,row_ker] at he
  simpa only [combine_left, row_ker F t] using he

theorem ker_series (F : W l → ℝ) (s : ℝ) :
    ∑ w, ker l s w * F w =
      ∑' n : ℕ, s^n/(n.factorial:ℝ) * ∑ a : Fin n → E l, F (readWord a) := by
  change runKer tick univ s F (zeroW l) = _
  rw [runKer_series]
  simp only [gen_words,combine_left]

theorem ker_perm (l : ℕ) (s : ℝ) (g : Perm (X l) → ℝ) :
    ∑ w : W l, ker l s w * g w.1 = ∑ σ, FSM.ww (tau l) s σ * g σ := by
  rw [ker_series (fun w => g w.1)]
  change FSM.totf (tau l) s g = _
  rw [FSM.tot_eq]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem ker_read (s : ℝ) (u v : Press.Col l) :
    ∑ w : W l, ker l s w * (if v = u ∘ w.1 then 1 else 0) = Clock.free l s u v := by
  rw [ker_perm l s (fun σ => if v = u ∘ σ then 1 else 0),Clock.free,FSM.exp_entry]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end FTOD.FixedClock
