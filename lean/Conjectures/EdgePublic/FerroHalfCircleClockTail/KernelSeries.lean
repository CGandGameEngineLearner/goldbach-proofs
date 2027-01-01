import Conjectures.EdgePublic.FerroHalfCircleClockTail.KernelSplit

noncomputable section
namespace FTOD.HC
open Finset Equiv
open scoped Classical

variable {l : ℕ}

def doubleTerm (s : ℝ) (F : W l → W l → ℝ) (k : ℕ × ℕ) :=
  s^(k.1+k.2)/((k.1.factorial:ℝ)*k.2.factorial) *
    (∑ e : Fin k.1 → E l, ∑ f : Fin k.2 → E l, F (readWord e) (readWord f))

theorem double_summable (s : ℝ) (F : W l → W l → ℝ) :
    Summable (doubleTerm s F) := by
  let R := (Fintype.card (E l):ℝ)
  let C := ∑ a, ∑ b, |F a b|
  let g := fun k : ℕ => (|s| * R)^k / (k.factorial:ℝ)
  have hg : Summable g := Real.summable_pow_div_factorial _
  have hgg : Summable (fun k : ℕ × ℕ => g k.1 * g k.2 * C) :=
    (hg.mul_of_nonneg hg (fun i => by unfold g R;positivity)
      (fun i => by unfold g R;positivity)).mul_right _
  have hu (a b : W l) : |F a b| ≤ C :=
    (single_le_sum (s:=univ) (f:=fun u => |F a u|) (fun _ _ => abs_nonneg _)
      (mem_univ b)).trans (single_le_sum (s:=univ) (f:=fun u => ∑ v, |F u v|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a))
  refine Summable.of_norm_bounded hgg ?_
  rintro ⟨i,j⟩
  have h : |∑ e : Fin i → E l, ∑ f : Fin j → E l, F (readWord e) (readWord f)| ≤
      R^i * (R^j * C) := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_sum (g:=fun _ => ∑ _f : Fin j → E l, C) fun e _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f _ => hu _ _)).trans_eq ?_
    simp [R]
  simp only [doubleTerm,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  simp only [g,pow_add,mul_pow]
  ring

theorem ker_pair_hasSum (F : W l → ℝ) (s : ℝ) :
    HasSum (fun n : ℕ => s^n/(n.factorial:ℝ) * ∑ a : Fin n → E l, F (readWord a))
      (∑ w, ker l s w * F w) := by
  rw [ker_series]
  apply Summable.hasSum
  refine Summable.of_norm_bounded
    (g:=fun n : ℕ => (|s| * Fintype.card (E l))^n / (n.factorial:ℝ) * ∑ w, |F w|)
    ((Real.summable_pow_div_factorial _).mul_right _) fun n => ?_
  rw [norm_mul,norm_div,norm_pow,Real.norm_eq_abs,Real.norm_natCast,mul_pow]
  have h : ‖∑ a : Fin n → E l, F (readWord a)‖ ≤ (Fintype.card (E l):ℝ)^n * ∑ w, |F w| := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (g:=fun _ => ∑ w, |F w|) fun a _ => ?_).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    exact single_le_sum (f:=fun w => |F w|) (fun _ _ => abs_nonneg _) (mem_univ _)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  ring

theorem double_total (s : ℝ) (F : W l → W l → ℝ) :
    ∑' k : ℕ × ℕ, doubleTerm s F k =
      ∑ u : W l, ker l s u * ∑ v : W l, ker l s v * F u v := by
  rw [(double_summable s F).tsum_prod,
    ker_series (fun u => ∑ v, ker l s v * F u v)]
  refine tsum_congr fun n => ?_
  have hh := (hasSum_sum (s:=univ) fun e : Fin n → E l => fun _ =>
    ker_pair_hasSum (F (readWord e)) s).mul_left (s^n/(n.factorial:ℝ))
  refine Eq.trans ?_ hh.tsum_eq
  refine tsum_congr fun k => ?_
  simp only [doubleTerm,pow_add,← Finset.mul_sum]
  ring

theorem ker_rotate (h : ℝ) (a b : Perm (X l)) : weight h (a*b) = weight h (b*a) := by
  have he : a*b = a.permCongr (b*a) := by
    change a*b = a * (b*a) * a⁻¹
    group
  rw [he,weight_permCongr]

theorem slab_summable (l : ℕ) (β h : ℝ) (F : Finset (E l) → ℝ) :
    Summable fun k : ℕ × ℕ => (β/4)^(k.1+k.2)/((k.1.factorial:ℝ)*k.2.factorial) *
      (∑ e : Fin k.1 → E l, ∑ f : Fin k.2 → E l,
       weight h ((FSM.net (tau l) e).trans (FSM.net (tau l) f))*F (univ.image e)) :=
  double_summable (β/4) (fun u v : W l => weight h (v.1*u.1)*F u.2)

theorem sum_slab {D : ℕ} (hD : 0 < D) (β h : ℝ) (F : Finset (E l) → ℝ) :
    ∑ p : Path l D, law β p * weight h (net p) * F (seen p) = slab l β h F := by
  have hu := sum_halves hD β (fun a B => weight h a * F B)
  simp only [mul_assoc] at hu ⊢
  rw [hu]
  refine Eq.trans ?_ (double_total (β/4) (fun u v : W l => weight h (v.1*u.1) * F u.2)).symm
  refine sum_congr rfl fun u _ => congrArg (_ * ·) (sum_congr rfl fun v _ => ?_)
  rw [ker_rotate]

end FTOD.HC
