import Conjectures.EdgePublic.FerroTrueOrbitDensity.ClockLocal
import Conjectures.EdgePublic.FerroTrueOrbitDensity.InsertDyadic

noncomputable section
namespace FTOD.Clock
open Finset
open scoped Classical

variable {l : ℕ} {t u c : ℝ} {M U : G l → ℝ}

def step (t : ℝ) (E : G l → Prop) (M : G l → ℝ) (x : G l) :=
  observe (tau l) t fun v => onEvent (E v) (M (x*v))

/-- Uniform bound on products of independently restricted segments.
The leftmost thermal segment stays free of tests. -/
def Rect (t b : ℝ) : ℕ → (G l → ℝ) → Prop
  | 0, M => |observe (tau l) t M| ≤ b
  | n+1, M => ∀ E : G l → Prop, Rect t b n (step t E M)

theorem obs_le (ht : 0 ≤ t) (h : ∀ x, M x ≤ U x) :
    observe (tau l) t M ≤ observe (tau l) t U :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (FSM.ww_nonneg _ ht x)

theorem obs_abs (ht : 0 ≤ t) (M : G l → ℝ) :
    |observe (tau l) t M| ≤ observe (tau l) t (fun x => |M x|) := by
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => ?_)
  rw [abs_mul,abs_of_nonneg (FSM.ww_nonneg _ ht x)]

theorem obs_scale (t c : ℝ) (M : G l → ℝ) :
    observe (tau l) t (fun x => c * M x) = c * observe (tau l) t M := by
  rw [observe,observe,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem obs_sub (t : ℝ) (M U : G l → ℝ) :
    observe (tau l) t (fun x => M x - U x) = observe (tau l) t M - observe (tau l) t U := by
  simp only [observe, mul_sub,sum_sub_distrib]

theorem Stable.step' (hu : Stable (tau l) U) (ht : 0 ≤ t) (E : G l → Prop) :
    Stable (tau l) (step t E U) := by
  constructor
  · intro x
    exact observe_nn ht fun v => by
      simp only [onEvent]; split; exact hu.pos _; exact le_rfl
  intro x y i
  unfold step
  rw [← obs_scale]
  refine obs_le ht fun v => ?_
  simp only [onEvent]
  split
  · simpa only [mul_assoc] using hu.cost x (y*v) i
  simp

theorem Stable.slide (hu : Stable (tau l) U) (ht : 0 ≤ t) :
    Stable (tau l) (fun v => observe (tau l) t (fun x => U (x*v))) := by
  constructor
  · exact fun v => observe_nn ht fun _ => hu.pos _
  intro x y i
  rw [← obs_scale]
  refine obs_le ht fun w => ?_
  simpa only [mul_assoc] using hu.cost (w*x) y i

theorem dom_step (ht : 0 ≤ t) (h : ∀ x, |M x| ≤ c * U x) (E : G l → Prop) (x : G l) :
    |step t E M x| ≤ c * step t E U x := by
  unfold step
  rw [← obs_scale]
  refine (obs_abs ht _).trans (obs_le ht fun v => ?_)
  simp only [onEvent]
  split
  · exact h _
  simp

variable {ι : Type} [Fintype ι]

def probe (t : ℝ) (M : G l → ℝ) (y : ι → X l) (F : (ι → X l) → ℝ) :=
  observe (tau l) t fun x => M x * F (x ∘ y)

def fibre (y z : ι → X l) (v : G l) := v ∘ y = z

private theorem probe_step (t u : ℝ) (M : G l → ℝ) (y z : ι → X l) (F : (ι → X l) → ℝ) :
    probe t (step u (fibre y z) M) z F =
      observe (tau l) u (fun v => onEvent (v ∘ y = z)
        (observe (tau l) t (fun x => M (x*v) * F ((x*v) ∘ y)))) := by
  unfold probe step
  simp only [observe,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  by_cases he : v ∘ y = z
  · subst z
    simp only [onEvent, fibre,ite_true,mul_sum]
    exact sum_congr rfl fun x _ => by
      rw [show (x*v) ∘ y = x ∘ (v ∘ y) from rfl]
      ring
  simp [fibre,onEvent,he]

private theorem probe_partition (t u : ℝ) (M : G l → ℝ)
    (y : ι → X l) (F : (ι → X l) → ℝ) (S : Finset (ι → X l)) :
    probe (t+u) M y F =
      (∑ z ∈ S, probe t (step u (fibre y z) M) z F) +
      observe (tau l) u (fun v => onEvent (v ∘ y ∉ S)
        (observe (tau l) t (fun x => M (x*v) * F ((x*v) ∘ y)))) := by
  rw [show probe (t+u) M y F = observe (tau l) u
      (fun v => observe (tau l) t (fun x => M (x*v) * F ((x*v) ∘ y)))
      from sum_add _ t u (fun v => M v * F (v ∘ y))]
  simp_rw [probe_step]
  unfold observe
  rw [sum_comm (s:=S),← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_sum, ← mul_add]
  by_cases h : v ∘ y ∈ S
  · rw [sum_eq_single_of_mem (v ∘ y) h]
    · simp [onEvent,h]
    intro z _ hz
    exact ite_eq_right (Ne.symm hz)
  rw [sum_eq_zero (fun z hz => ?_)]
  · simp [onEvent,h]
  exact ite_eq_right (fun he : v ∘ y = z => h (he.symm ▸ hz))

theorem split_mass (ht : 0 ≤ t) (hu : 0 ≤ u) (hU : Stable (tau l) U)
    (y : ι → X l) (S : Finset (ι → X l)) :
    (∑ z ∈ S, observe (tau l) t (step u (fibre y z) U)) ≤ observe (tau l) (t+u) U := by
  have he := probe_partition t u U y (fun _ => 1) S
  simp only [probe,mul_one] at he
  rw [he]
  apply le_add_of_nonneg_right
  refine observe_nn hu fun v => ?_
  unfold onEvent
  split
  · exact observe_nn ht fun _ => hU.pos _
  exact le_rfl

private theorem probe_start (ht : 0 ≤ t) (hu : Stable (tau l) U)
    (hc : 0 ≤ c) (hm : ∀ x, |M x| ≤ c * U x)
    (y : ι → X l) (F : (ι → X l) → ℝ) (hf : ∀ z, |F z| ≤ 1) :
    |probe t M y F| ≤ |observe (tau l) t M| +
      2*c * (jump (Fintype.card ι) t * observe (tau l) t U) := by
  have he : probe t M y F = F y * observe (tau l) t M +
      observe (tau l) t (fun x => M x * (F (x ∘ y) - F y)) := by
    rw [probe,← obs_scale]
    unfold observe
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf y)
  refine (obs_abs ht _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (changed ht hu y) (by positivity : (0:ℝ) ≤ 2*c)))
  rw [← obs_scale]
  refine obs_le ht fun x => ?_
  by_cases h : x ∘ y = y
  · simp [onEvent,h]
  rw [onEvent,ite_eq_left h,abs_mul]
  have hf' := (abs_sub _ _).trans (add_le_add (hf (x ∘ y)) (hf y))
  exact (mul_le_mul (hm x) hf' (abs_nonneg _) (mul_nonneg hc (hu.pos x))).trans_eq (by ring)

private theorem probe_loss (ht : 0 ≤ t) (hu : 0 ≤ u) (hU : Stable (tau l) U)
    (hc : 0 ≤ c) (hm : ∀ x, |M x| ≤ c * U x)
    (y : ι → X l) (F : (ι → X l) → ℝ) (hf : ∀ z, |F z| ≤ 1) :
    |observe (tau l) u (fun v => onEvent (v ∘ y ∉ nearby y)
        (observe (tau l) t (fun x => M (x*v) * F ((x*v) ∘ y))))| ≤
        c * (jump (Fintype.card ι) u ^ 2 * observe (tau l) (t+u) U) := by
  have he : observe (tau l) (t+u) U =
      observe (tau l) u (fun v => observe (tau l) t (fun x => U (x*v))) :=
    sum_add _ _ _ _
  rw [he]
  refine (obs_abs hu _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (far hu (Stable.slide hU ht) y) hc))
  rw [← obs_scale]
  refine obs_le hu fun v => ?_
  simp only [onEvent]
  split
  · rw [← obs_scale]
    refine (obs_abs ht _).trans (obs_le ht fun x => ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans (hm _)
  simp

/-- Approximation of a bounded observation of finitely many endpoints by
rectangular tests. The error decreases with the segment length. -/
theorem probe_bound {b : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hU : Stable (tau l) U) (hm : ∀ x, |M x| ≤ c * U x)
    (n : ℕ) (hr : Rect t b n M) (y : ι → X l)
    (F : (ι → X l) → ℝ) (hf : ∀ z, |F z| ≤ 1) :
    |probe (((n:ℝ)+1)*t) M y F| ≤
      ((7:ℝ)^Fintype.card ι)^n * b + c * (2*jump (Fintype.card ι) t +
        n * jump (Fintype.card ι) t ^ 2) * observe (tau l) (((n:ℝ)+1)*t) U := by
  induction n generalizing U M y with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul,pow_zero,zero_mul,add_zero]
    refine (probe_start ht hU hc hm y F hf).trans ?_
    rw [Rect] at hr
    exact add_le_add hr (le_of_eq (by ring))
  | succ n ih =>
    let r := Fintype.card ι
    let L := c * (2*jump r t + n * jump r t ^ 2)
    let t' := ((n:ℝ)+1)*t
    have ht' : 0 ≤ t' := by unfold t'; positivity
    have hl : 0 ≤ L := by unfold L jump; positivity
    have hs (z : ι → X l) :
        |probe t' (step t (fibre y z) M) z F| ≤
          ((7:ℝ)^r)^n * b + L * observe (tau l) t' (step t (fibre y z) U) :=
      ih (hU.step' ht _) (dom_step ht hm _) (hr _) z
    have hsum : |∑ z ∈ nearby y, probe t' (step t (fibre y z) M) z F| ≤
        ((7:ℝ)^r)^(n+1) * b + L * observe (tau l) (t'+t) U := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun z _ => hs z)).trans ?_)
      rw [sum_add_distrib, sum_const,nsmul_eq_mul,← mul_sum]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (split_mass ht' ht hU y _) hl)
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast nearby_card y) (by positivity)
    rw [show ((n.succ:ℝ)+1)*t = t'+t by unfold t'; push_cast; ring,
      probe_partition t' t M y F (nearby y)]
    refine (abs_add_le _ _).trans
      ((add_le_add hsum (probe_loss ht' ht hU hc hm y F hf)).trans_eq ?_)
    unfold L r
    push_cast
    ring

end FTOD.Clock

end

noncomputable section
namespace FTOD.Clock
open Matrix NormedSpace Finset
open scoped Classical

variable {l : ℕ} {t b : ℝ}

def slice (t : ℝ) (E : G l → Prop) : SpinOp (X l) :=
  ∑ v, onEvent (E v) (FSM.ww (tau l) t v) • FSM.T v

def free (l : ℕ) (t : ℝ) := exp (t • ∑ i, FSM.T (tau l i))

def test (D A : SpinOp (X l)) (x : G l) := trace (D * FSM.T x * A)

theorem free_eq (l : ℕ) (t : ℝ) : free l t = slice t (fun _ => True) := by
  ext i j
  rw [free,FSM.exp_entry,slice,Matrix.sum_apply]
  refine sum_congr rfl fun v _ => ?_
  simp only [Matrix.smul_apply,onEvent,ite_true,smul_eq_mul,mul_comm]

theorem free_symm (l : ℕ) (t : ℝ) : (free l t)ᵀ = free l t := by
  have he : free l t = exp (spinH l (2*t)) := by
    rw [spinH,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rfl
  rw [he,← Matrix.exp_transpose,heat_symmetric]

theorem free_pow (l d : ℕ) (β t : ℝ) (ht : (d:ℝ)*t = β/2) :
    free l t ^ d = exp (spinH l β) := by
  rw [free,← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,ht,spinH]

theorem slice_bound (ht : 0 ≤ t) (E : G l → Prop) :
    ∀ i j, |slice t E i j| ≤ free l t i j := by
  intro i j
  rw [free_eq,slice,slice,Matrix.sum_apply,Matrix.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  have h₁ := FSM.ww_nonneg (tau l) ht v
  have h₂ : 0 ≤ FSM.T v i j := by unfold FSM.T; split <;> norm_num
  simp only [Matrix.smul_apply,smul_eq_mul,onEvent,ite_true]
  split
  · exact (abs_of_nonneg (mul_nonneg h₁ h₂)).le
  simp only [zero_mul,abs_zero]
  exact mul_nonneg h₁ h₂

theorem test_step (D A : SpinOp (X l)) (t : ℝ) (E : G l → Prop) :
    step t E (test D A) = test D (slice t E * A) := by
  funext x
  rw [step,observe,test,slice,sum_mul,mul_sum,trace_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,
    test,← FSM.T_mul,Matrix.mul_assoc,onEvent]
  split <;> simp

theorem test_free (D A : SpinOp (X l)) (t : ℝ) :
    observe (tau l) t (test D A) = trace (D * free l t * A) := by
  rw [observe,free_eq,slice,mul_sum,sum_mul,trace_sum]
  exact sum_congr rfl fun v _ => by
    simp only [test,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,onEvent,ite_true]

private theorem rect_aux (ht : 0 ≤ t) (D A : SpinOp (X l)) (n : ℕ)
    (h : ∀ F : ℕ → SpinOp (X l), F 0 = D*free l t →
      (∀ r < n, ∀ i j, |F (r+1) i j| ≤ free l t i j) →
      |trace (FSM.sprod F (n+1) * A)| ≤ b) : Rect t b n (test D A) := by
  induction n generalizing A with
  | zero =>
    rw [Rect,test_free]
    simpa [FSM.sprod] using h (fun _ => D*free l t) rfl (fun r hr => by omega)
  | succ n ih =>
    rw [Rect]
    intro E
    rw [test_step]
    apply ih
    intro F hF hF'
    let V := fun i => if i < n+1 then F i else slice t E
    have hv : V 0 = D*free l t := by simpa [V] using hF
    have hs (r : ℕ) (hr : r < n+1) : ∀ i j, |V (r+1) i j| ≤ free l t i j := by
      by_cases he : r < n
      · simpa [V,he] using hF' r he
      simpa [V,he] using slice_bound ht E
    have hp : FSM.sprod V (n+1) = FSM.sprod F (n+1) := by
      unfold FSM.sprod
      rw [List.map_congr_left (g:=F) (fun i hi => ite_eq_left (List.mem_range.mp hi))]
    have hj := h V hv hs
    rw [FSM.sprod_succ,hp,show V (n+1) = slice t E by simp [V],Matrix.mul_assoc] at hj
    exact hj

theorem rect_matrix {β c δ : ℝ} (hb : 0 < β) (hc : 0 ≤ c) (hd : 0 ≤ δ)
    (ht : 0 ≤ t) (k : ℕ) (hs : ((2^(k+1):ℕ):ℝ)*t = β/2)
    (D : SpinOp (X l)) (hdT : Dᵀ = D)
    (hB : (c • (1 : SpinOp (X l)) - D^2).PosSemidef)
    (hsmall : c^(2^k-1) * thermal l β (D^2) ≤ δ^(2^(k+1))) :
    Rect t (δ*part l β 0) (2^(k+1)-1) (fun x => trace (D * FSM.T x)) := by
  have he : (fun x => trace (D * FSM.T x)) = test D 1 := by
    funext x
    simp [test]
  rw [he]
  apply rect_aux ht
  intro F hf he
  let d := 2^(k+1)
  have hd' : 0 < d := by unfold d; positivity
  have ep := part_zero l hb
  have hlast : 2^(k+1)-1+1 = 2^(k+1) := Nat.sub_add_cancel hd'
  rw [mul_one,hlast]
  apply le_of_pow_le_pow_left₀ hd'.ne' (mul_nonneg hd ep.le)
  have hmain := insert_holder hc hdT (free_symm l t) hB k F hf he
  rw [free_pow l _ β _ hs,← part_zero_trace] at hmain
  rw [thermal,← mul_div_assoc,div_le_iff₀ ep] at hsmall
  refine hmain.trans ((mul_le_mul_of_nonneg_right hsmall (pow_nonneg ep.le _)).trans_eq ?_)
  rw [mul_assoc, ← pow_succ',hlast, mul_pow]

end FTOD.Clock

end
