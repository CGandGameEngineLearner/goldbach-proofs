import Mathlib
import Conjectures.Bsd.ClosureUpperAirBudgetV1

noncomputable section

open Filter Real MeasureTheory
open scoped Topology
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly

namespace OAI.NumberTheory.RankCircuits.Assembly

namespace Vane

variable {θ : ℝ} (R : Vane θ)

lemma intable_combo_port (m n : ℤ) (ζ : ℝ) :
    Integrable (fun z => (axis θ n z + ζ * axis θ m z)^2) R.μ := by
  apply (((R.intable_sq n).add ((R.intable_sq m).const_mul (ζ^2))).const_mul (2:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    have h1 : Measurable (fun z => axis θ n z) := axis_measurable θ n
    have h2 : Measurable (fun z => axis θ m z) := axis_measurable θ m
    have h3 : Measurable (fun z => ζ * axis θ m z) := h2.const_mul ζ
    have h4 : Measurable (fun z => axis θ n z + ζ * axis θ m z) := h1.add h3
    have hmul := h4.mul h4
    convert hmul using 1
    ext z
    simp [pow_two, Pi.mul_apply]
  · apply Eventually.of_forall
    intro z
    rw [Pi.add_apply,norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (axis θ n z - ζ * axis θ m z)]

theorem even_sq_port (n : ℤ) (k : ℕ) {ζ : ℝ} (hζ : ζ = 1 ∨ ζ = -1) :
    ∫ z, (axis θ n z + ζ * axis θ (n-2*k) z)^2 ∂R.μ =
      4*(1 + ζ * cos (2*k*θ)) := by
  have ek (z : ℝ × ℝ) :
      axis θ n z + axis θ (n-2*k) z = 2*cos (k*θ)*axis θ (n-k) z := by
    have a : axis θ n z = axis θ ((n-k)+k) z := by simp
    have b : (n-2*k : ℤ) = (n-k)-k := by ring
    rw [a,b]
    generalize n-(k:ℤ) = m
    simp only [axis,rot,Int.cast_add,Int.cast_sub,Int.cast_natCast,add_mul,sub_mul,
      cos_add,cos_sub,sin_add,sin_sub]
    ring
  have e (z : ℝ × ℝ) :
      (axis θ n z + ζ * axis θ (n-2*k) z)^2 =
      ((1-ζ)*axis θ n z ^2 + (1-ζ)*axis θ (n-2*k) z ^2) +
      (ζ*(2*cos (k*θ))^2)*axis θ (n-k) z ^2 := by
    rw [mul_assoc ζ,← mul_pow,← ek]
    rcases hζ with rfl|rfl <;> ring
  simp_rw [e]
  rw [integral_add, integral_add]
  · rw [integral_const_mul, integral_const_mul, integral_const_mul,
      R.int_sq, R.int_sq, R.int_sq,mul_assoc (2:ℝ), cos_two_mul]
    ring
  all_goals first | apply Integrable.add | skip
  all_goals exact (R.intable_sq _).const_mul _

end Vane

namespace Return

variable (e : Return) {q r : Strip}

private theorem blem_port {a v w : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (c : ℝ) :
    |clip c (a*v) + e.ζ*clip c (a*w)| ≤ |v+e.ζ*w| := by
  have eq : -(e.ζ*clip c (a*w)) = clip c (-(e.ζ*(a*w))) := by
    rcases e.sign with h|h
    · rw [h]; simp [clip_neg]
    · rw [h]; simp
  rw [← sub_neg_eq_add,eq]
  calc
    _ ≤ |a*v - -(e.ζ*(a*w))| := clip_sub_le ..
    _ = a* |v+e.ζ*w| := by
      rw [show a*v - -(e.ζ*(a*w))=a*(v+e.ζ*w) by ring,abs_mul, abs_of_nonneg ha]
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) ha'

private theorem twin_port (h : e.Pair q r) (d : Recipe) (x : ℝ) (hx : q.x ≤ x)
    {i u : ℝ} (hi : |i| ≤ 1) (hu : |u| ≤ 1) (v w : ℝ) :
    |q.paint d i u x v/q.δ d + r.paint d i u (x-e.gap) w/r.δ d| ≤
      2* |v+e.ζ*w| + ((1-e.ζ)*d.η)*|w| := by
  let a := exp ((q.x-x)/2)
  have ha := (exp_pos ((q.x-x)/2)).le
  have ha' := exp_le_one_iff.mpr (show (q.x-x)/2 ≤ 0 by linarith)
  let c t := clip q.C (a*t)
  let c' t := clip (q.C/d.η) (a*t)
  have eq : q.paint d i u x v/q.δ d + r.paint d i u (x-e.gap) w/r.δ d =
      -(q.σ*i) * (c v + e.ζ*c w) - d.η*u * (c' v + e.ζ*c' w)
        - (1-e.ζ)*d.η*u * c' w := by
    dsimp only [Strip.paint,c,c',a]
    rw [mul_div_cancel_left₀ _ (q.δ_pos d).ne',mul_div_cancel_left₀ _ (r.δ_pos d).ne',
      h.x,h.σ,h.C,show q.x-e.gap-(x-e.gap) = q.x-x by ring]
    ring
  rw [eq]
  have hz : 0 ≤ 1-e.ζ := by
    rcases e.sign with h|h <;> rw [h] <;> norm_num
  have hA : 0 ≤ (1-e.ζ)*d.η := by
    rcases e.sign with h|h <;> rw [h] <;> nlinarith [d.jitter]
  rw [two_mul |v+e.ζ*w|]
  apply (abs_sub ..).trans
  refine add_le_add ((abs_sub ..).trans (add_le_add ?_ ?_)) ?_
  · rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (e.blem_port ha ha' _)
    rw [abs_neg,abs_mul]
    rcases q.sign with h|h <;> rw [h] <;> simpa using hi
  · rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (e.blem_port ha ha' _)
    rw [abs_mul]
    rw [abs_of_pos d.jitter]
    nlinarith [d.jitter, d.small, abs_nonneg u, hu]
  · rw [abs_mul,abs_mul,abs_of_nonneg hA]
    refine mul_le_mul ?_ ((clip_le ..).trans ?_) (abs_nonneg _) hA
    · nlinarith [hA, abs_nonneg u, hu]
    · rw [abs_mul, abs_of_nonneg (show 0 ≤ a from ha)]
      exact mul_le_of_le_one_left (abs_nonneg _) ha'

theorem echo_paint_port (h : e.Pair q r)
    (d : Recipe) (θ : Nat.Primes → ℝ) (R : Vane (θ e.p))
    (x : ℝ) (hx : q.x ≤ x) (n : ℤ)
    {i u : ℝ} (hi : |i| ≤ 1) (hu : |u| ≤ 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hw : (1-t)*q.D d = t*r.D d) :
    ∫ z, ((1-t) * q.paint d i u x (axis (θ e.p) n z) +
          t * r.paint d i u (x-e.gap) (axis (θ e.p) (n-2*e.k) z))^2 ∂R.μ
      ≤ (8 * min (q.D d) (r.D d) * e.error d θ)^2 := by
  have eq : (1-t)*q.δ d = t*r.δ d := by
    rw [Strip.D,Strip.D,h.b] at hw
    apply mul_left_cancel₀ (show q.b ≠ 0 by linarith [q.bank_one])
    linear_combination hw
  let m := min (q.D d) (r.D d)
  have w : |(1-t)*q.δ d| ≤ m := by
    unfold m
    refine le_min ?_ ?_
    · have hδ := q.δ_pos d
      have hb := q.bank_one
      have h1t : 0 ≤ 1-t := by linarith
      rw [abs_of_nonneg (mul_nonneg h1t hδ.le)]
      unfold Strip.D
      nlinarith [hδ, hb, h1t, ht₁]
    · have hδ := r.δ_pos d
      have hb := r.bank_one
      rw [eq]
      rw [abs_of_nonneg (mul_nonneg ht₀ hδ.le)]
      unfold Strip.D
      nlinarith [hδ, hb, ht₀, ht₁]
  let a := (1-e.ζ)*d.η
  have ha : 0 ≤ a := by
    unfold a
    rcases e.sign with h|h <;> rw [h] <;> nlinarith [d.jitter]
  have qd := q.δ_pos d
  have rd := r.δ_pos d
  let g (v w : ℝ) := m^2 * (8*(v+e.ζ*w)^2 + (2*a^2)*w^2)
  have b (v y : ℝ) :
      ((1-t) * q.paint d i u x v + t * r.paint d i u (x-e.gap) y)^2 ≤ g v y := by
    have f := e.twin_port h d x hx hi hu v y
    have f' : |(1-t)*q.paint d i u x v + t*r.paint d i u (x-e.gap) y| ≤
        m * (2* |v+e.ζ*y| + a*|y|) := by
      apply le_of_eq_of_le _ (mul_le_mul w f (abs_nonneg _) ((abs_nonneg _).trans w))
      rw [← abs_mul,mul_add]
      congr 2
      · field_simp
      · rw [eq]; field_simp
    apply (sq_le_sq' (abs_le.mp f').1 (abs_le.mp f').2).trans
    unfold g
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← sq_abs y, ← sq_abs (v+e.ζ*y)]
    nlinarith only [sq_nonneg (2* |v+e.ζ*y| - a*|y|)]
  apply (integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _)) ?_
    (Eventually.of_forall fun _ => b _ _)).trans
  · unfold g
    rw [integral_const_mul,integral_add ((R.intable_combo_port ..).const_mul _) ((R.intable_sq _).const_mul _),
      integral_const_mul,integral_const_mul,R.even_sq_port n e.k e.sign,R.int_sq]
    let c := 1 + e.ζ * cos (2*e.k*θ e.p)
    have hc : 0 ≤ c := by
      unfold c
      rcases e.sign with h|h <;> rw [h]
      · have h1 := (abs_le.mp (abs_cos_le_one (2*e.k*θ e.p))).1; linarith
      · have h2 := (abs_le.mp (abs_cos_le_one (2*e.k*θ e.p))).2; linarith
    rw [show 8 * min (q.D d) (r.D d) * e.error d θ = m * (8 * (√c+a/2)) by
      unfold m c a error; ring,mul_pow m]
    change m^2 * (8*(4*c)+2*a^2*2) ≤ _
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [ha, hc, sq_sqrt hc, Real.sqrt_nonneg c, mul_nonneg ha (Real.sqrt_nonneg c)]
  · exact (((R.intable_combo_port ..).const_mul _).add ((R.intable_sq _).const_mul _)).const_mul _

end Return

end OAI.NumberTheory.RankCircuits.Assembly

theorem Conjectures.Bsd.UpperAbVaneEchoPaint : Conjectures.Bsd.UpperAirBudgetV1.RailLift.AbVaneEchoPaint := by
  refine ⟨?_,?_,?_⟩
  · intro θ R m n ζ
    exact OAI.NumberTheory.RankCircuits.Assembly.Vane.intable_combo_port R m n ζ
  · intro θ R n k ζ hζ
    exact OAI.NumberTheory.RankCircuits.Assembly.Vane.even_sq_port R n k hζ
  · intro e q r h d θ R x hx n i u hi hu t ht0 ht1 hw
    exact OAI.NumberTheory.RankCircuits.Assembly.Return.echo_paint_port e h d θ R x hx n hi hu ht0 ht1 hw
