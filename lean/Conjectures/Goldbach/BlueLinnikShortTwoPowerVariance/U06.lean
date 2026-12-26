import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U05
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger006 for the common LinnikFiveUnconditional environment.

/- FlatConcrete -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap
open scoped ContDiff
noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.SievePair. -/
/-- Mixed Selberg estimate at exponents 1999/5000 and 1/5 for shifts up to X^(1/10000). -/
theorem short_shifted (u v : ℝ → ℝ) (hs : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (hv : ∀ x : ℝ, 1 ≤ x → v x = 0)
    (hu' : ∀ x : ℝ, |u x| ≤ 1) (hv' : ∀ x : ℝ, |v x| ≤ 1)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R S T : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0001:ℝ) →
      (R:ℝ) ≤ (X:ℝ)^(0.3998:ℝ) → (S:ℝ) ≤ (X:ℝ)^(0.2:ℝ) → S ≤ R → 2 ≤ S →
      1 ≤ T → (∀ d ∈ Icc 1 (R*S), d ∣ T) →
      ‖(∑' n : ℤ, w ((n:ℝ)/X) * (mixed u v R S n.natAbs:ℂ) *
        (mixed u v R S (n+h).natAbs:ℂ)) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
        mixed u v R S j * mixed u v R S ((j:ℤ)+h).natAbs:ℝ) / T : ℝ)‖ ≤
        C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨C,hC,hc'⟩ := raw_shifted u v hs hc hu hv hu' hv' w hw
  refine ⟨C,hC,?_⟩
  filter_upwards [hc',eventually_ge_atTop 1] with X h hX
  intro a R S T ha hab hR hS hsr hs' ht' hm
  exact h (short hX ha hsr hR hS hab) hs' ht' hm


end
end Linnik2.Skew.UnitHeight

end

/- FlatModulate -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

theorem chirp_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (A s : ℕ) (t : ℝ) : right A s t (a*b) = right A s t a * right A s t b := by
  have he : ee (t * (log (↑(a*b:ℕ)) / log A)) =
      ee (t * (log a / log A)) * ee (t * (log b / log A)) := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),add_div,mul_add]
    unfold ee
    rw [Complex.ofReal_add,mul_add,Complex.exp_add]
  unfold right
  simp only [divwt_mul hc,Complex.ofReal_mul,he,Nat.coprime_mul_iff_right]
  split_ifs <;> first | ring1 | tauto

/-- The extra gcd sum in a smooth radial cutoff respects coprime splitting. -/
theorem phase_mul {a b : ℕ} (hc : a.Coprime b) (A s : ℕ) (t : ℝ) :
    (∑ g ∈ (a*b).divisors, right A s t g) =
    (∑ g ∈ a.divisors, right A s t g) * (∑ g ∈ b.divisors, right A s t g) := by
  have hf : ∀ G : ℕ → ℂ, ∑ d ∈ (a*b).divisors, G d =
      ∑ p ∈ a.divisors ×ˢ b.divisors, G (p.1*p.2) := by
    intro G
    have h1 : ∑ d ∈ (a*b).divisors, G d =
        ∑ p ∈ (a.divisors ×ˢ b.divisors).attach, G (p.val.1*p.val.2) := by
      rw [Nat.Coprime.divisors_mul hc]
      exact sum_map _ _ _
    exact h1.trans (sum_attach (a.divisors ×ˢ b.divisors) (fun p => G (p.1*p.2)))
  rw [hf,sum_product,sum_mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  exact chirp_mul (Nat.pos_of_mem_divisors hi) (Nat.pos_of_mem_divisors hj)
    ((hc.coprime_dvd_left (Nat.dvd_of_mem_divisors hi)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors hj)) A s t


end
end Linnik2.Skew.UnitHeight

end

/- FlatConvolve -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

/-- Finite coprime convolution. Both size restrictions matter. -/
def sep {K : Type} [Semiring K] (R S : ℕ) (f g : ℕ → K) (q : ℕ) : K :=
  ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 S,
    if a.Coprime b ∧ a*b = q then f a * g b else 0

theorem sep_pair {K : Type} [Semiring K] (R S : ℕ) (f g P : ℕ → K) :
    (∑ q ∈ Icc 1 (R*S), sep R S f g q * P q) =
      ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 S,
        if a.Coprime b then f a * g b * P (a*b) else 0 := by
  unfold sep
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨ha, ha'⟩ := mem_Icc.mp ha
  obtain ⟨hb, hb'⟩ := mem_Icc.mp hb
  have hm : a*b ∈ Icc 1 (R*S) := mem_Icc.mpr
    ⟨Nat.mul_pos ha hb, Nat.mul_le_mul ha' hb'⟩
  by_cases hc : a.Coprime b
  · simp only [ite_and,ite_eq_left hc]
    rw [sum_ite_eq,ite_eq_left hm]
  · simp [hc]

theorem masked_left (P : ℕ → ℕ → ℂ) (L R S A : ℕ) (α f g k : ℕ → ℂ) :
    masked P L (R*S) A α (sep R S f g) k =
      masked P L R (S*A) α f (sep S A g k) := by
  unfold masked
  refine sum_congr rfl fun q _ => ?_
  let T (j : ℕ) := ∑ l ∈ Icc 1 A, if j.Coprime l then α q * k l * P q (j*l) else 0
  have step (j : ℕ) :
      (∑ l ∈ Icc 1 A, if j.Coprime l then α q * sep R S f g j * k l * P q (j*l) else 0) =
      sep R S f g j * T j := by
    unfold T
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    split <;> ring
  simp_rw [step]
  rw [sep_pair]
  refine sum_congr rfl fun a _ => ?_
  let H (l : ℕ) := if a.Coprime l then α q * f a * P q (a*l) else 0
  have hr (l : ℕ) :
      (if a.Coprime l then α q * f a * sep S A g k l * P q (a*l) else 0) =
      sep S A g k l * H l := by
    unfold H
    split <;> ring
  simp_rw [hr]
  rw [sep_pair]
  refine sum_congr rfl fun b _ => ?_
  unfold T H
  rw [mul_sum,ite_sum_zero]
  refine sum_congr rfl fun l _ => ?_
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.mul_assoc]
  split_ifs <;> first | ring1 | tauto


end
end Linnik2.Skew.UnitHeight

end

/- FlatTwist -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

theorem lhs_sep (R S A s : ℕ) (f g : ℕ → ℝ) (t : ℝ) :
    lhs (sep R S f g) A s t = sep R S (lhs f A s t) (lhs g A s t) := by
  funext q
  unfold lhs sep
  simp only [Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_mul,
    Complex.ofReal_zero,sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split
  next h =>
    rw [← h.2,phase_mul h.1]
    ring
  next => rw [zero_mul]

theorem twist (P : ℕ → ℕ → ℂ) (L R S A s : ℕ) (α : ℕ → ℂ)
    (f g : ℕ → ℝ) (t : ℝ) :
    masked P L (R*S) A α (lhs (sep R S f g) A s t) (right A s t) =
      masked P L R (S*A) α (lhs f A s t)
        (sep S A (lhs g A s t) (right A s t)) := by
  rw [lhs_sep,masked_left]


end
end Linnik2.Skew.UnitHeight

end

/- FlatBudget -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

variable {X R S : ℕ} {B : ℝ}

theorem sparse_cost {K : Type} [NormedAddCommGroup K] {q : ℕ} (hq : 0 < q)
    (hd : (q.divisors.card : ℝ) ≤ B)
    (P : ℕ → ℕ → K) (C : ℝ) (hC : 0 ≤ C)
    (hp : ∀ a ∈ Icc 1 R, ∀ b ∈ Icc 1 S, P a b ≠ 0 →
      a ∣ q ∧ b ∣ q ∧ ‖P a b‖ ≤ C) :
    ‖∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 S, P a b‖ ≤ B^2*C := by
  let e (n : ℕ) : ℝ := if n ∣ q then 1 else 0
  have he (n) : 0 ≤ e n := by unfold e; split <;> norm_num
  have hs (Z : ℕ) : (∑ a ∈ Icc 1 Z, e a) ≤ B := by
    have hsub : (Icc 1 Z).filter (· ∣ q) ⊆ q.divisors :=
      fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hq.ne'⟩
    unfold e
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans hd
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 S, e a*e b*C := by
      refine sum_le_sum fun a ha => (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
      by_cases h : P a b = 0
      · rw [h,norm_zero]
        exact mul_nonneg (mul_nonneg (he _) (he _)) hC
      obtain ⟨hx,hy,hc⟩ := hp a ha b hb h
      simpa only [e,hx,hy,ite_true,one_mul] using hc
    _ ≤ _ := by
      rw [sq]
      simp_rw [← sum_mul,← mul_sum]
      rw [← sum_mul]
      have hb : 0 ≤ B := (Nat.cast_nonneg _).trans hd
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hs R) (hs S) (sum_nonneg (fun b _ => he b)) hb) hC

theorem sep_cost {K : Type} [NormedRing K] {q : ℕ} {j k : ℕ}
    (H : Budget X B) (hq : q ∈ Icc 1 X)
    {f g : ℕ → K} (hf : ∀ a ∈ Icc 1 R, ‖f a‖ ≤ B^j) (hg : ∀ b ∈ Icc 1 S, ‖g b‖ ≤ B^k) :
    ‖sep R S f g q‖ ≤ B^(2+(j+k)) := by
  have hb := zero_le_one.trans H.one
  rw [pow_add,pow_add]
  unfold sep
  refine sparse_cost (mem_Icc.mp hq).1 (H.short hq) _ _ (by positivity) ?_
  intro a ha b hb' h
  split
  next he =>
    exact ⟨he.2 ▸ dvd_mul_right a b,he.2 ▸ dvd_mul_left b a,
      (norm_mul_le _ _).trans (mul_le_mul (hf a ha) (hg b hb') (norm_nonneg _) (by positivity))⟩
  next he => simp [he] at h

theorem prod_cost {q : ℕ} {j k : ℕ}
    (H : Budget X B) (hq : q ∈ Icc 1 X)
    {f g : ℕ → ℝ} (hf : ∀ a ∈ Icc 1 R, |f a| ≤ B^j) (hg : ∀ b ∈ Icc 1 S, |g b| ≤ B^k) :
    |prodCoef R S f g q| ≤ B^(2+(j+k)) := by
  have hb := zero_le_one.trans H.one
  rw [pow_add,pow_add,← Real.norm_eq_abs]
  unfold prodCoef
  refine sparse_cost (mem_Icc.mp hq).1 (H.short hq) _ _ (by positivity) ?_
  intro a ha b hb' h
  split
  next he =>
    rw [Real.norm_eq_abs,abs_mul]
    exact ⟨he ▸ Nat.dvd_lcm_left a b, he ▸ Nat.dvd_lcm_right a b,
      mul_le_mul (hf a ha) (hg b hb') (abs_nonneg _) (by positivity)⟩
  next he => simp [he] at h


end
end Linnik2.Skew.UnitHeight

end

/- FlatTagCost -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

theorem lhs_cost {R : ℕ} {B : ℝ} (H : Budget R B)
    {f : ℕ → ℝ} (hu : ∀ x ∈ Icc 1 R, |f x| ≤ B^3) (S s : ℕ) (t : ℝ) {a : ℕ} (ha : a ∈ Icc 1 R) :
    ‖lhs f S s t a‖ ≤ B^5 := by
  have hB := zero_le_one.trans H.one
  have he : (∑ g ∈ a.divisors, ‖right S s t g‖) ≤ B^2 := calc
    _ ≤ ∑ _g ∈ a.divisors, B := by
      apply sum_le_sum
      intro g hg
      have hd := Nat.dvd_of_mem_divisors hg
      have hp := (mem_Icc.mp ha).1
      have hg' := Nat.pos_of_dvd_of_pos hd hp
      exact (cost_phase _ _ _ hg').trans
        (H.short (mem_Icc.mpr ⟨hg', (Nat.le_of_dvd hp hd).trans (mem_Icc.mp ha).2⟩))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, sq]
      exact mul_le_mul_of_nonneg_right (H.short ha) hB
  change ‖(f a : ℂ) * ∑ g ∈ a.divisors, right S s t g‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show (5:ℕ) = 3+2 from rfl, pow_add]
  exact mul_le_mul (hu _ ha) ((norm_sum_le _ _).trans he)
    (norm_nonneg _) (by positivity)


def triple (R S A : ℕ) (f g : ℕ → ℝ) (u : ℝ → ℝ) : ℕ → ℝ :=
  prodCoef (R*S) A (sep R S f g) (coef u A)

variable {X R S A : ℕ} {B : ℝ} {u : ℝ → ℝ} {f g : ℕ → ℝ}

theorem tag_cost (H : Budget X B) (hL : R*S*A ≤ X)
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hA : 2 ≤ A)
    (hu : ∀ x, |u x| ≤ 1) (hf : ∀ a ∈ Icc 1 R, |f a| ≤ B^3)
    (hg : ∀ b ∈ Icc 1 S, |g b| ≤ B^3) :
    (∀ q ∈ Icc 1 (R*S*A), |triple R S A f g u q| ≤ B^13) ∧
    (∀ (s : ℕ) (t : ℝ), ∀ a ∈ Icc 1 R, ‖lhs f A s t a‖ ≤ B^13) ∧
    (∀ (s : ℕ) (t : ℝ), ∀ l ∈ Icc 1 (S*A),
      ‖sep S A (lhs g A s t) (right A s t) l‖ ≤ B^13) ∧
    (∑ s ∈ Icc 1 A, |factor s|) ≤ B^13 := by
  have hRS := (Nat.le_mul_of_pos_right (R*S) (by omega : 0 < A)).trans hL
  have hSA : S*A ≤ X := (Nat.le_mul_of_pos_left (S*A) hR).trans (by rwa [← mul_assoc])
  have hr := H.smaller ((Nat.le_mul_of_pos_right _ hS).trans hRS)
  have hs := H.smaller ((Nat.le_mul_of_pos_left _ hR).trans hRS)
  have ha := H.smaller ((Nat.le_mul_of_pos_left _ hS).trans hSA)
  refine ⟨?_,?_,?_,ha.mass.trans (pow_le_pow_right₀ H.one (by decide))⟩
  · intro q hq
    refine prod_cost (j:=8) (k:=3) H (Icc_subset_Icc le_rfl hL hq) ?_ (fun b hb => ha.coefficient hu hb)
    intro a he
    rw [← Real.norm_eq_abs]
    exact sep_cost (j:=3) (k:=3) H (Icc_subset_Icc le_rfl hRS he)
      (fun i hi => by rw [Real.norm_eq_abs]; exact hf i hi)
      (fun i hi => by rw [Real.norm_eq_abs]; exact hg i hi)
  · intro s t a he
    exact (lhs_cost hr hf A s t he).trans (pow_le_pow_right₀ H.one (by decide))
  · intro s t l hl
    refine le_trans (sep_cost (j:=5) (k:=1) H (Icc_subset_Icc le_rfl hSA hl)
      (fun i hi => lhs_cost hs hg A s t hi) ?_) (pow_le_pow_right₀ H.one (by decide))
    intro b hb
    rw [pow_one]
    exact (cost_phase _ _ _ (mem_Icc.mp hb).1).trans (ha.short hb)


end
end Linnik2.Skew.UnitHeight

end

/- FlatTransfer -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.SievePair. -/
theorem transfer (f g : ℕ → ℝ) {u : ℝ → ℝ} {R S A : ℕ} (hR : 2 ≤ A)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0)
    {ψ : ℝ → ℂ} (hp : Integrable ψ)
    (hi : ∀ x : ℝ, (u x : ℂ) = ∫ t : ℝ, ψ t * ee (t*x))
    {α : ℕ → ℝ} {P : ℕ → ℕ → ℂ} {D Y : ℝ} (hd : 0 ≤ D) (hy : 0 ≤ Y)
    (hα : ∀ q ∈ Icc 1 (R*S*A), |α q| ≤ D)
    (hl : ∀ (s : ℕ) (t : ℝ), ∀ a ∈ Icc 1 R, ‖lhs f A s t a‖ ≤ D)
    (hr : ∀ (s : ℕ) (t : ℝ), ∀ l ∈ Icc 1 (S*A),
      ‖sep S A (lhs g A s t) (right A s t) l‖ ≤ D)
    (hf : (∑ s ∈ Icc 1 A, |factor s|) ≤ D)
    (hs : ∀ α β γ : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      ‖masked P (R*S*A) R (S*A) α β γ‖ ≤ Y) :
    ‖bilinear (R*S*A) α (prodCoef (R*S) A (sep R S f g) (coef u A)) P‖ ≤ (∫ t, ‖ψ t‖) * D^4 * Y := by
  have hα' (q : ℕ) (hq : q ∈ Icc 1 (R*S*A)) : ‖(α q:ℂ)‖ ≤ D := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hα q hq
  have step (s : ℕ) : ‖∫ t, partForm (sep R S f g) (R*S) A s ψ α P t‖ ≤
      (∫ t, ‖ψ t‖) * (D*D*D*Y) := by
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (hp.norm.mul_const _)
    refine Eventually.of_forall fun t => ?_
    rw [partForm, twist,norm_mul,norm_mul,ee_norm,mul_one]
    exact mul_le_mul_of_nonneg_left
      (rescale hs hd hd hd _ _ _ hα' (hl s t) (hr s t)) (norm_nonneg _)
  rw [split_test (sep R S f g) hR hu hp hi]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ Icc 1 A, |factor s| * ((∫ t, ‖ψ t‖) * (D*D*D*Y)) := by
      refine sum_le_sum fun s _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (step s) (abs_nonneg _)
    _ ≤ D * ((∫ t, ‖ψ t‖) * (D*D*D*Y)) := by
      rw [← sum_mul]
      have h : 0 ≤ ∫ t, ‖ψ t‖ := integral_nonneg (fun _ => norm_nonneg _)
      exact mul_le_mul_of_nonneg_right hf (by positivity)
    _ = _ := by ring

end
end Linnik2.Skew.UnitHeight

end

/- FlatAdmit -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

def Admits (X : ℕ) (h : ℤ) (L R S : ℕ) : Prop :=
  Range X h L R S ∨ Range X h L S R

theorem masked_swap (F : ℕ → ℕ → ℂ) (L R S : ℕ) (α β γ : ℕ → ℂ) :
    masked F L R S α β γ = masked F L S R α γ β := by
  unfold masked
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  simp only [Nat.coprime_comm (m:=a) (n:=b),mul_comm a b]
  split <;> ring

theorem uniform_both (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R S : ℕ},
      Admits X h L R S → ∀ α β γ : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      ‖masked (ShiftSum.err w X h) L R S α β γ‖ ≤ K * (X:ℝ)^(0.999997:ℝ) := by
  obtain ⟨K,hK,hk⟩ := uniform_masked w hw
  refine ⟨K,hK,?_⟩
  filter_upwards [hk] with X h
  rintro b L R S (r|r) α β γ hα hβ hγ
  · exact h r α β γ hα hβ hγ
  · rw [masked_swap]
    exact h r α γ β hα hγ hβ

theorem admissible_lengths {X R S : ℕ} {h : ℤ} {r s η : ℝ}
    (hX : 1 ≤ X) (hh : h ≠ 0)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (he : 0 ≤ η) (he' : η ≤ 1)
    (hR : (R:ℝ) ≤ (X:ℝ)^r) (hT : (S:ℝ) ≤ (X:ℝ)^s)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^η)
    (hp : r+s ≤ 0.5999) (hu : r ≤ 0.9998-(r+s)-η) (hv : s ≤ 0.9998-(r+s)-η)
    (hq : 3*(r+s)+min r s ≤ 1.9998) (hd : 2*(r+s)+3*min r s ≤ 1.9998) :
    Admits X h (R*S) R S := by
  rcases le_total S R with hsr|hrs
  · left
    rcases le_total s r with hle|hle
    · rw [min_eq_right hle] at hq hd
      exact lengths hX hh hsr hs he he' hR hT ha hp (by linarith) (by linarith) (by linarith)
    · rw [min_eq_left hle] at hq hd
      exact lengths hX hh hsr hr he he' (hR.trans
        (rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hle))
        ((Nat.cast_le.mpr hsr).trans hR) ha (by linarith) (by linarith) (by linarith) (by linarith)
  · right
    rw [mul_comm]
    rcases le_total s r with hle|hle
    · rw [min_eq_right hle] at hq hd
      exact lengths hX hh hrs hs he he'
        (hT.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hle))
        ((Nat.cast_le.mpr hrs).trans hT) ha hp (by linarith) (by linarith) (by linarith)
    · rw [min_eq_left hle] at hq hd
      exact lengths hX hh hrs hr he he' hT hR ha (by linarith) (by linarith) (by linarith) (by linarith)


end
end Linnik2.Skew.UnitHeight

end

/- FlatTagShift -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff Topology

noncomputable section

/-- An admissible coefficient is bounded by the stated divisor and
harmonic sum budget. This includes arbitrary truncations of the divisor
coefficients of a bounded Ramanujan sum profile. -/
def Tame (X R : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ B : ℝ, Budget X B → ∀ a ∈ Icc 1 R, |f a| ≤ B^3

theorem tagged_bilinear (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (hu' : ∀ x : ℝ, |u x| ≤ 1)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R S A : ℕ} {f g : ℕ → ℝ},
      Admits X h (R*S*A) R (S*A) → 1 ≤ R → 1 ≤ S → 2 ≤ A → Tame X R f → Tame X S g →
      ‖bilinear (R*S*A) (triple R S A f g u) (triple R S A f g u) (ShiftSum.err w X h)‖ ≤
        C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨ψ,hψ,hp,hi⟩ := pieceC u hs hc
  have hint : Integrable ψ := (integrable_norm_iff hψ.aestronglyMeasurable).mp
    (by simpa using hp 0)
  let ε : ℝ := 0.000001 / 52
  obtain ⟨D,hD,hd⟩ := budget_exists ε (by norm_num [ε])
  obtain ⟨K,hK,hk⟩ := uniform_both w hw
  let M := ∫ t, ‖ψ t‖
  have hD' := zero_lt_one.trans_le hD
  have hm : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨(M+1)*D^52*K,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 2] with X hb hX
  intro h R S A f g r hR hS hA hf hg
  have hL : R*S*A ≤ X := r.elim (fun a => a.left) (fun a => a.left)
  let B := D * (X:ℝ)^ε
  have H : Budget X B := hd X hX
  obtain ⟨hα,hl,hr,hf'⟩ := tag_cost H hL hR hS hA hu' (hf _ H) (hg _ H)
  have hn : 0 ≤ B := zero_le_one.trans H.one
  refine (transfer f g hA hu hint hi (by positivity) (by positivity) hα hl hr hf' (hb r)).trans ?_
  have he : ((X:ℝ)^ε)^52*(X:ℝ)^(0.999997:ℝ) = (X:ℝ)^(0.999998:ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_add (by positivity)]
    norm_num [ε]
  calc
    _ = M*D^52*K*(((X:ℝ)^ε)^52*(X:ℝ)^(0.999997:ℝ)) := by unfold B M; ring
    _ ≤ _ := by rw [he]; gcongr; linarith


end
end Linnik2.Skew.UnitHeight

end

/- JadeMinor -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

def minor (a : ℤ) (q d : ℕ) : ℤ := ((a:ZMod q) * d).valMinAbs
def partner (a : ℤ) (q d : ℕ) : ℤ := ((a:ZMod q) * (d:ZMod q)⁻¹).valMinAbs
def packet (a : ℤ) (q d : ℕ) : ℤ := minor a q d * partner a q d
def band (a : ℤ) (q d : ℕ) : ℤ := (packet a q d - a^2) / q

lemma packet_eq (a : ℤ) (hd : d.Coprime q) :
    packet a q d = a^2 + (q:ℤ) * band a q d := by
  have hv : ((a^2:ℤ):ZMod q) = (packet a q d:ZMod q) := by
    rw [packet,minor,partner,Int.cast_mul,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs,
      Int.cast_pow,mul_mul_mul_comm,ZMod.coe_mul_inv_eq_one _ hd,mul_one,pow_two]
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp hv
  rw [band,Int.mul_ediv_cancel' h]
  ring

lemma packet_le [NeZero q] (a : ℤ) (d : ℕ) : (packet a q d).natAbs ≤ q^2 := by
  rw [packet,Int.natAbs_mul,pow_two]
  exact Nat.mul_le_mul ((ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self q _))
    ((ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self q _))

lemma packet_active (ha : a ≠ 0) (hs : 2*a.natAbs^2 < q) (hd : d.Coprime q) :
    packet a q d ≠ 0 := by
  intro hz
  have ht : (q:ℤ) ∣ (a^2:ℤ) :=
    ⟨-band a q d,by rw [mul_neg]; linarith only [packet_eq a hd,hz]⟩
  have hk : q ∣ a.natAbs^2 := by simpa using Int.natAbs_dvd_natAbs.mpr ht
  exact (Nat.not_lt.mpr (Nat.le_of_dvd (pow_pos (Int.natAbs_pos.mpr ha) _) hk)) (by omega)


end
end Linnik2.Skew.Prefix

end

/- JadeEncode -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

def stamp (a : ℤ) (q d : ℕ) : ℕ × Bool × ℕ :=
  ((minor a q d).natAbs,decide (0 ≤ minor a q d),a.natAbs * d / q)

lemma minor_cast (a : ℤ) (q d : ℕ) :
    ((minor a q d:ℤ):ZMod q) = (a:ZMod q)*d := ZMod.coe_valMinAbs _

lemma minor_mod (h : minor a q d = minor a q n) :
    a.natAbs*d % q = a.natAbs*n % q := by
  have hv : (a:ZMod q)*d = (a:ZMod q)*n := by rw [←minor_cast,←minor_cast,h]
  change a.natAbs*d ≡ a.natAbs*n [MOD q]
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_mul,Nat.cast_mul,←Int.cast_natCast (Int.natAbs a),Int.natCast_natAbs]
  rcases le_total 0 a with h₁|h₁
  · rwa [abs_of_nonneg h₁]
  rwa [abs_of_nonpos h₁,Int.cast_neg,neg_mul,neg_mul,neg_inj]

lemma injective_stamp (ha : a ≠ 0) : Function.Injective (stamp a q) := by
  intro d n hd
  simp only [stamp,Prod.mk.injEq,decide_eq_decide] at hd
  have hr : minor a q d = minor a q n := by omega
  have ht := Nat.mod_add_div (a.natAbs*d) q
  rw [minor_mod hr,hd.2.2,Nat.mod_add_div] at ht
  exact (mul_left_cancel₀ (Int.natAbs_ne_zero.mpr ha) ht).symm

lemma stamp_mem (hd : d < q) (ha : a ≠ 0) (hz : packet a q d ≠ 0) :
    stamp a q d ∈ (packet a q d).natAbs.divisors ×ˢ (univ ×ˢ range a.natAbs) := by
  refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,Int.natAbs_ne_zero.mpr hz⟩,
    mem_product.mpr ⟨mem_univ _,mem_range.mpr ?_⟩⟩
  · simp only [stamp,packet,Int.natAbs_mul]
    exact dvd_mul_right _ _
  exact (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hd)).mpr
    (Nat.mul_lt_mul_of_pos_left hd (Int.natAbs_pos.mpr ha))


end
end Linnik2.Skew.Prefix

end

/- JadeCount -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

def Price (D : ℝ) (q : ℕ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s ≤ q^2 → (s.divisors.card:ℝ) ≤ D

lemma parcel_card [NeZero q] (hD : 0 ≤ D) (ht : Price D q) (ha : a ≠ 0)
    (hs : 2*a.natAbs^2 < q) (z : ℤ) :
    (((units q).filter (fun d => band a q d = z)).card : ℝ) ≤ 2 * a.natAbs * D := by
  let S := (units q).filter fun d => band a q d = z
  change (S.card:ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with he|⟨p,hp⟩
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  have hp' := (mem_filter.mp hp).1
  have hp'' := (mem_filter.mp hp').2
  have hv := packet_active ha hs hp''
  have hct := ht _ (Int.natAbs_pos.mpr hv) (packet_le a p)
  have hc : S.card ≤ ((packet a q p).natAbs.divisors ×ˢ
      (univ ×ˢ range a.natAbs) : Finset (ℕ × Bool × ℕ)).card := by
    refine card_le_card_of_injOn (stamp a q) ?_ (injective_stamp ha).injOn
    intro d hd
    have h₀ := (mem_filter.mp hd).1
    have h₁ := (mem_filter.mp h₀).2
    have heq : packet a q p = packet a q d := by
      rw [packet_eq a hp'',packet_eq a h₁,(mem_filter.mp hp).2,(mem_filter.mp hd).2]
    rw [heq]
    exact stamp_mem (mem_range.mp (mem_filter.mp h₀).1) ha (packet_active ha hs h₁)
  simp only [card_product,card_univ,Fintype.card_bool,card_range] at hc
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at hh
  exact hh.trans (by rw [mul_comm]; gcongr)

lemma parcel_size (hs : 2*a.natAbs^2 < q) (hd : d.Coprime q)
    (hz : band a q d ≠ 0) : q * (band a q d).natAbs ≤ 2 * (packet a q d).natAbs := by
  have hh := Int.natAbs_sub_le (packet a q d) (a^2)
  have eq : packet a q d - a^2 = (q:ℤ)*band a q d := by
    linarith only [packet_eq a hd]
  rw [eq,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow] at hh
  have hu := Nat.le_mul_of_pos_right q (Int.natAbs_pos.mpr hz)
  omega


end
end Linnik2.Skew.Prefix

end

/- JadeInvoice -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

variable [NeZero q]

lemma parcel_bound (hs : 2*a.natAbs^2 < q) (hd : d.Coprime q) :
    (band a q d).natAbs ≤ 2*q := by
  by_cases hz : band a q d = 0
  · simp [hz]
  refine le_of_mul_le_mul_left ?_ (NeZero.pos q)
  refine (parcel_size hs hd hz).trans ?_
  exact (Nat.mul_le_mul_left _ (packet_le _ _)).trans_eq (by ring)

lemma parcel_weight (hD : 0 ≤ D) (ht : Price D q) (ha : a ≠ 0)
    (hs : 2*a.natAbs^2 < q) (z : ℤ) (hc : 0 ≤ C) :
    ∑ d ∈ units q, (if band a q d = z then C else 0) ≤ (2*a.natAbs*D)*C := by
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (parcel_card hD ht ha hs _) hc

def fare (B : ℝ) (q n : ℕ) := B^2 * (2*q) * (n:ℝ)⁻¹

lemma cost_piece (hs : 2*a.natAbs^2 < q) (hd : d.Coprime q)
    (hz : band a q d ≠ 0) (hC : 0 ≤ C)
    (h : C * (packet a q d).natAbs ≤ B^2*q^2) :
    C ≤ fare B q (band a q d).natAbs := by
  have ht := parcel_size hs hd hz
  have hu : (q:ℝ) * (band a q d).natAbs ≤ 2 * (packet a q d).natAbs :=
    by exact_mod_cast ht
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos _
  have he : (0:ℝ) < (band a q d).natAbs := by exact_mod_cast Int.natAbs_pos.mpr hz
  rw [fare,←div_eq_mul_inv,le_div_iff₀ he]
  apply le_of_mul_le_mul_left _ hq
  linarith only [h,mul_le_mul_of_nonneg_left hu hC]


end
end Linnik2.Skew.Prefix

end

/- JadeSeries -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

def route (a : ℤ) (q d n : ℕ) (B : ℝ) :=
  (if band a q d = (n:ℤ) then fare B q n else 0) +
  (if band a q d = -(n:ℤ) then fare B q n else 0)

lemma fare_nn (B : ℝ) (q n : ℕ) : 0 ≤ fare B q n := by unfold fare; positivity

lemma route_nn (a : ℤ) (q d n : ℕ) (B : ℝ) : 0 ≤ route a q d n B := by
  unfold route
  apply add_nonneg <;> split <;> first | exact fare_nn .. | exact le_rfl

lemma cell_tag [NeZero q] (hs : 2*a.natAbs^2 < q) (hd : d.Coprime q) (hC : 0 ≤ C)
    (h₀ : C ≤ B^2*H^2)
    (h : C * (packet a q d).natAbs ≤ B^2*q^2) :
    C ≤ (if band a q d = 0 then B^2*H^2 else 0) +
      ∑ n ∈ Icc 1 (2*q), route a q d n B := by
  by_cases hz : band a q d = 0
  · rw [ite_eq_left hz]
    exact h₀.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => route_nn ..))
  rw [ite_eq_right hz,zero_add]
  have he := mem_Icc.mpr (And.intro (Int.natAbs_pos.mpr hz) (parcel_bound hs hd))
  refine le_trans (cost_piece hs hd hz hC h) (le_trans ?_
    (single_le_sum (f:=fun n => route a q d n B) (fun _ _ => route_nn ..) he))
  rw [route,Int.natCast_natAbs]
  rcases lt_or_gt_of_ne hz with hv|hv
  · rw [abs_of_neg hv,neg_neg,ite_eq_left rfl]
    exact le_add_of_nonneg_left (by split <;> first | exact fare_nn .. | exact le_rfl)
  rw [abs_of_pos hv,ite_eq_left rfl]
  exact le_add_of_nonneg_right (by split <;> first | exact fare_nn .. | exact le_rfl)

lemma total_fare (B : ℝ) (q : ℕ) :
    ∑ n ∈ Icc 1 (2*q), fare B q n ≤ B^2*(2*q)*(1+log (2*(q:ℝ))) := by
  have hh := harmonic_le_one_add_log (2*q)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hh
  simp only [Rat.cast_inv,Rat.cast_natCast,Nat.cast_mul,Nat.cast_ofNat] at hh
  unfold fare
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left hh (by positivity)


end
end Linnik2.Skew.Prefix

end

/- JadeMass -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

variable [NeZero q]

def charge (B : ℝ) (H q : ℕ) := B^2*H^2 + 2*(B^2*(2*q)*(1+log (2*(q:ℝ))))

lemma route_sum (hD : 0 ≤ D) (ht : Price D q) (ha : a ≠ 0)
    (hs : 2*a.natAbs^2 < q) (B : ℝ) (n : ℕ) :
    ∑ d ∈ units q, route a q d n B ≤ 2*(2*a.natAbs*D) * fare B q n := by
  unfold route
  rw [sum_add_distrib,mul_assoc,two_mul]
  exact add_le_add (parcel_weight hD ht ha hs _ (fare_nn ..))
    (parcel_weight hD ht ha hs _ (fare_nn ..))

theorem sparse_mass (hD : 0 ≤ D) (ht : Price D q) (ha : a ≠ 0)
    (hs : 2*a.natAbs^2 < q) (h₀ : ∀ d ∈ units q, ‖f d‖ ≤ B^2*H^2)
    (h : ∀ d ∈ units q, ‖f d‖ * (packet a q d).natAbs ≤ B^2*q^2) :
    (∑ d ∈ units q, ‖f d‖) ≤ (2*a.natAbs*D) * charge B H q := by
  refine le_trans (sum_le_sum fun d hd => cell_tag hs (mem_filter.mp hd).2
    (norm_nonneg _) (h₀ _ hd) (h _ hd)) ?_
  rw [sum_add_distrib,sum_comm (s:=units q) (t:=Icc 1 (2*q))]
  refine (add_le_add (parcel_weight hD ht ha hs 0 (by positivity : 0 ≤ B^2*(H:ℝ)^2))
    (sum_le_sum fun n _ => route_sum hD ht ha hs B n)).trans ?_
  rw [←mul_sum,charge,mul_add (2*(a.natAbs:ℝ)*D)]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left (total_fare B q) (by positivity : 0 ≤ 2*(2*(a.natAbs:ℝ)*D))).trans_eq (by ring)


end
end Linnik2.Skew.Prefix

end

/- JadeTotal -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

lemma cost_charge (B : ℝ) (H q : ℕ) [NeZero q] :
    B^2*H^2 ≤ charge B H q := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.one_le
  have hl := Real.log_nonneg (by linarith : 1 ≤ 2*(q:ℝ))
  unfold charge
  exact le_add_of_nonneg_right (by positivity)

lemma all_mass [NeZero q] (hD : 1 ≤ D) (ht : Price D q) (ha : a ≠ 0)
    (h₀ : ∀ d ∈ units q, ‖f d‖ ≤ B^2*H^2)
    (h : ∀ d ∈ units q, ‖f d‖ * (packet a q d).natAbs ≤ B^2*q^2) :
    (∑ d ∈ units q, ‖f d‖) ≤ (2*(a.natAbs:ℝ)^2*D) * charge B H q := by
  have hp : 0 ≤ D := zero_le_one.trans hD
  have hz : 0 ≤ charge B H q := le_trans (by positivity) (cost_charge ..)
  rcases lt_or_ge (2*a.natAbs^2) q with hs|hs
  · refine (sparse_mass hp ht ha hs h₀ h).trans ?_
    have h2 : (a.natAbs:ℝ) ≤ (a.natAbs:ℝ)^2 := by
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) a.natAbs
    gcongr
  refine (sum_le_sum h₀).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : ((units q).card:ℝ) ≤ 2*(a.natAbs:ℝ)^2 := by
    exact_mod_cast (card_filter_le _ _).trans ((card_range q).le.trans hs)
  have hc' := hc.trans (le_mul_of_one_le_right (by positivity) hD)
  exact mul_le_mul hc' (cost_charge ..) (by positivity) (by positivity)


end
end Linnik2.Skew.Prefix

end

/- JadeChord -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

lemma arc_chord {x : ℝ} (hx : |x| ≤ 1/2) :
    4*|x| ≤ ‖Complex.exp (Complex.I*(2*Real.pi*x:ℝ)) - 1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2*Real.pi*x/2 = Real.pi*x by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ht : |Real.pi*x| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos,div_eq_mul_one_div]
    gcongr
  have hl := Real.mul_abs_le_abs_sin ht
  rw [abs_mul,abs_of_pos Real.pi_pos,←mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero] at hl
  linarith

lemma chord [NeZero q] (w : ZMod q) :
    4*(w.valMinAbs.natAbs:ℝ) ≤ ‖phase w - 1‖ * q := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have h : (w.valMinAbs.natAbs:ℝ)*2 ≤ q := by
    exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (ZMod.natAbs_valMinAbs_le w)
  have he : phase w = Complex.exp (Complex.I*(2*Real.pi*((w.valMinAbs:ℝ)/q):ℝ)) := by
    rw [phase,←ZMod.coe_valMinAbs w,ZMod.stdAddChar_coe,ZMod.coe_valMinAbs]
    congr 1
    push_cast
    ring
  have ha : (w.valMinAbs.natAbs:ℝ) = |(w.valMinAbs:ℝ)| := by
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  rw [he,←div_le_iff₀ hq,mul_div_assoc,ha,
    show |(w.valMinAbs:ℝ)| / q = |(w.valMinAbs:ℝ)/q| by rw [abs_div,abs_of_pos hq] ]
  apply arc_chord
  rw [abs_div,abs_of_pos hq,div_le_iff₀ hq]
  rw [ha] at h
  linarith


end
end Linnik2.Skew.Prefix

end

/- JadeRun -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

variable [NeZero q]

def signal (H : ℕ) (f : ℕ → ℂ) (w : ZMod q) :=
  ∑ k ∈ Icc 1 H, f k * phase ((k:ZMod q) * w)

lemma signal_norm {w : ZMod q} (hf : ∀ k, ‖f k‖ ≤ 1) :
    ‖signal H f w‖ ≤ H := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans_eq ?_)
  · intro k _
    rw [norm_mul,norm_phase,mul_one]
    exact hf _
  simp [Nat.card_Icc]

lemma run (H : ℕ) (f : ℕ → ℂ) (w : ZMod q) :
    signal H f w * (phase w - 1) =
      (∑ k ∈ Icc 1 H, (f (k-1) - f k) * phase ((k:ZMod q) * w)) +
      (f H * phase (((H:ZMod q)+1)*w) - f 0 * phase w) := by
  induction H with
  | zero => simp [signal]
  | succ H ih =>
    have he : Icc 1 (H+1) = insert (H+1) (Icc 1 H) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    have hs : H+1 ∉ Icc 1 H := by simp
    unfold signal at *
    rw [he,sum_insert hs,sum_insert hs,add_mul,ih,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one, add_mul ((H:ZMod q) + 1),one_mul,phase_add]
    ring


end
end Linnik2.Skew.Prefix

end

/- JadeMild -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

def Mild (H : ℕ) (C : ℝ) (f : ℕ → ℂ) :=
  ∀ k < H, ‖f (k+1) - f k‖ * H ≤ C

def Gentle (H U : ℕ) (C : ℝ) (α : ℕ → ℕ → ℂ) :=
  ∀ l, U/2 < l → Mild H C (fun k => α k l)

lemma Mild.total (hc : 0 ≤ C) (hf : Mild H C f) :
    ∑ k ∈ Icc 1 H, ‖f (k-1) - f k‖ ≤ C := by
  by_cases hh : H = 0
  · simpa [hh] using hc
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < H)
  rw [sum_mul]
  refine (sum_le_sum (g:=fun _ => C) ?_).trans_eq ?_
  · intro k hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    rw [norm_sub_rev]
    simpa only [Nat.sub_add_cancel h1] using hf (k-1) (by omega)
  simp [Nat.card_Icc,mul_comm]

lemma mild_bound [NeZero q] (w : ZMod q) (hc : 0 ≤ C)
    (hf : ∀ k, ‖f k‖ ≤ 1) (hm : Mild H C f) :
    ‖signal H f w‖ * w.valMinAbs.natAbs ≤ (C+2)*q := by
  have h₁ : ‖signal H f w * (phase w - 1)‖ ≤ C+2 := by
    rw [run]
    refine (norm_add_le ..).trans (add_le_add ((norm_sum_le ..).trans ?_) ((norm_sub_le ..).trans ?_))
    · simp only [norm_mul,norm_phase,mul_one]
      exact hm.total hc
    · simp only [norm_mul,norm_phase,mul_one]
      linarith [hf H,hf 0]
  have h₂ : (w.valMinAbs.natAbs:ℝ) ≤ ‖phase w - 1‖ * q := by linarith [chord w]
  rw [norm_mul] at h₁
  exact (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans
    (by rw [←mul_assoc]; gcongr)


end
end Linnik2.Skew.Prefix

end

/- JadeTwist -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

def spin (f : ℕ → ℂ) (t : ℝ) (k : ℕ) := f k * expo (k*t)

lemma one_distance (x : ℝ) : ‖1 - expo x‖ ≤ 8 * |x| := by
  have he : expo x = Complex.exp (Complex.I * (↑(2 * Real.pi * x) : ℂ)) := by
    unfold expo
    push_cast
    ring_nf
  rw [norm_sub_rev, he]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  gcongr
  linarith [Real.pi_lt_four]

lemma spin_norm (f : ℕ → ℂ) (t : ℝ) (k : ℕ) : ‖spin f t k‖ = ‖f k‖ := by
  rw [spin,norm_mul,norm_expo,mul_one]

lemma spin_diff (f : ℕ → ℂ) (hf : ∀ k, ‖f k‖ ≤ 1) (t : ℝ) (k : ℕ) :
    ‖spin f t (k+1) - spin f t k‖ ≤ ‖f (k+1) - f k‖ + 8 * |t| := by
  have h : spin f t (k+1) - spin f t k =
      (f (k+1) - f k) * expo ((k+1:ℕ)*t) - f k * expo (k*t) * (1 - expo t) := by
    simp only [spin,Nat.cast_add,Nat.cast_one,add_mul,one_mul,expo_add]
    ring
  rw [h]
  refine (norm_sub_le ..).trans ?_
  simp only [norm_mul,norm_expo,mul_one]
  have hn := mul_le_mul (hf k) (one_distance t) (norm_nonneg _) zero_le_one
  simpa only [one_mul] using add_le_add_right hn ‖f (k+1)-f k‖

lemma Mild.spin_twist (hm : Mild H C f) (hf : ∀ k, ‖f k‖ ≤ 1)
    (ht : |t| * H ≤ D) : Mild H (C+8*D) (spin f t) := by
  intro k hk
  refine (mul_le_mul_of_nonneg_right (spin_diff f hf t k) (by positivity : (0:ℝ) ≤ H)).trans ?_
  rw [add_mul,mul_assoc 8]
  exact add_le_add (hm k hk) (by gcongr)

lemma Mild.bar (hm : Mild H C f) : Mild H C (fun k => conj (f k)) := by
  intro k hk
  simpa only [← map_sub,RCLike.norm_conj] using
    (show ‖conj (f (k+1) - f k)‖ * (H:ℝ) ≤ C by rw [RCLike.norm_conj]; exact hm _ hk)


end
end Linnik2.Skew.Prefix

end

/- JadeFactor -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

variable [NeZero q]

def grid (f g : ℕ → ℂ) (k h : ℕ) := f k * g h

lemma cell_grid (a : ℤ) (hd : d.Coprime q) :
    cell a H (grid f g) q d =
    signal H f ((a:ZMod q)*(d:ZMod q)) * signal H g ((a:ZMod q)*(d:ZMod q)⁻¹) := by
  rw [cell,dite_eq_right (NeZero.ne q)]
  dsimp only
  rw [ite_eq_left hd,signal,signal,sum_mul_sum]
  unfold grid
  refine sum_congr rfl fun k _ => sum_congr rfl fun h _ => ?_
  rw [mul_mul_mul_comm (f k) (phase _),←phase_add]
  congr 2
  ring

lemma cell_cheap (a : ℤ) (hd : d.Coprime q) (hB : 1 ≤ B)
    (hf : ∀ k, ‖f k‖ ≤ 1) (hg : ∀ k, ‖g k‖ ≤ 1) :
    ‖cell a H (grid f g) q d‖ ≤ B^2*H^2 := by
  rw [cell_grid a hd,norm_mul]
  refine (mul_le_mul (signal_norm hf) (signal_norm hg) (norm_nonneg _) (by positivity)).trans ?_
  rw [←sq]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hB)

lemma cell_priced (a : ℤ) (hd : d.Coprime q) (hC : 0 ≤ C)
    (hf : ∀ k, ‖f k‖ ≤ 1) (hg : ∀ k, ‖g k‖ ≤ 1) (hm : Mild H C f) (hn : Mild H C g) :
    ‖cell a H (grid f g) q d‖ * (packet a q d).natAbs ≤ (C+2)^2*q^2 := by
  rw [cell_grid a hd,norm_mul,packet,minor,partner,Int.natAbs_mul,Nat.cast_mul,
    mul_mul_mul_comm,←mul_pow,sq]
  exact mul_le_mul (mild_bound ((a:ZMod q)*(d:ZMod q)) hC hf hm) (mild_bound ((a:ZMod q)*(d:ZMod q)⁻¹) hC hg hn) (by positivity)
    (by positivity)


end
end Linnik2.Skew.Prefix

end

/- JadeLift -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

lemma lift_l1 (a : ℤ) (H m n : ℕ) (w : ℕ → ℕ → ℂ) :
    liftNorm a H m n w ≤ ∑ d ∈ units (m*n), ‖cell a H w (m*n) d‖ := by
  have he : ∑ d ∈ units (m*n), ‖cell a H w (m*n) d‖ =
      ∑ d ∈ range (m*n), ‖cell a H w (m*n) d‖ := by
    refine sum_subset (filter_subset _ _) ?_
    intro d hd hn
    rw [cell_zero a H w (show ¬d.Coprime (m*n) from
      fun hc => hn (mem_filter.mpr ⟨hd,hc⟩)),norm_zero]
  rw [he,sum_rect]
  refine le_trans (b:=∑ x ∈ range m, ‖liftSum a H m n w x‖) ?_
    (sum_le_sum fun x _ => norm_sum_le ..)
  unfold liftNorm
  exact (Real.sqrt_le_iff.mpr ⟨by positivity,sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩)


end
end Linnik2.Skew.Prefix

end

/- JadeCost -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

def rate (A : ℕ) : ℝ := 9 + 8*(128*(A:ℝ))

def Cost (D : ℝ) (A H q : ℕ) := (2*(A:ℝ)^2*D) * charge (rate A+2) H q

lemma cost_pos (hD : 1 ≤ D) (A H q : ℕ) [NeZero q] :
    0 ≤ Cost D A H q := by
  have hd : 0 < D := by linarith
  exact mul_nonneg (by positivity) (le_trans (by positivity) (cost_charge ..))

lemma grid_bound [NeZero q] (hD : 1 ≤ D) (ht : Price D q) (ha : a ≠ 0)
    (hf : ∀ k, ‖f k‖ ≤ 1) (hg : ∀ k, ‖g k‖ ≤ 1)
    (hm : Mild H (rate a.natAbs) f) (hn : Mild H (rate a.natAbs) g) :
    ∑ d ∈ units q, ‖cell a H (grid f g) q d‖ ≤ Cost D a.natAbs H q := by
  have hc : 0 ≤ rate a.natAbs := by unfold rate; positivity
  apply all_mass hD ht ha
  · intro d hd
    exact cell_cheap a (mem_filter.mp hd).2 (by linarith) hf hg
  · intro d hd
    exact cell_priced a (mem_filter.mp hd).2 hc hf hg hm hn


end
end Linnik2.Skew.Prefix

end

/- JadeCeil -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

lemma Price.mono (h : Price D m) (hq : q ≤ m) : Price D q := by
  intro n hn hh
  exact h _ hn (hh.trans (Nat.pow_le_pow_left hq 2))

lemma Cost.mono (hD : 1 ≤ D) (A H : ℕ) (h₀ : 1 ≤ q) (hq : q ≤ m) :
    Cost D A H q ≤ Cost D A H m := by
  have hr : (1:ℝ) ≤ q := by exact_mod_cast h₀
  have hl := Real.log_nonneg (by linarith : 1 ≤ 2*(q:ℝ))
  have h : 0 ≤ D := by linarith
  unfold Cost charge
  gcongr

def top (H U : ℕ) := 200000*H*U

lemma top_pos (hH : 1 ≤ H) (hU : 1 ≤ U) : 0 < top H U := by
  unfold top
  exact Nat.mul_pos (Nat.mul_pos (by decide) hH) hU

lemma top_bound (hj : j ≤ ⌊200000*(H:ℝ)⌋₊) (hl : l ≤ U) :
    j*l ≤ top H U := by
  have he : ⌊200000*(H:ℝ)⌋₊ = 200000*H := by
    rw [show (200000:ℝ)*(H:ℝ) = ((200000*H:ℕ):ℝ) by push_cast; rfl,Nat.floor_natCast]
  rw [he] at hj
  exact Nat.mul_le_mul hj hl

lemma grid_lift (ha : a ≠ 0) (hD : 1 ≤ D) (ht : Price D (top H U))
    (hq : 1 ≤ m*n) (he : m*n ≤ top H U)
    (hf : ∀ k, ‖f k‖ ≤ 1) (hg : ∀ k, ‖g k‖ ≤ 1)
    (hm : Mild H (rate a.natAbs) f) (hn : Mild H (rate a.natAbs) g) :
    liftNorm a H m n (grid f g) ≤ Cost D a.natAbs H (top H U) := by
  have : NeZero (m*n) := ⟨Nat.ne_of_gt hq⟩
  exact (lift_l1 ..).trans ((grid_bound hD (ht.mono he) ha hf hg hm hn).trans
    (Cost.mono hD _ _ hq he))


end
end Linnik2.Skew.Prefix

end

/- JadeShift -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Weight convention from BlueLinnikSubpowerTripleVariance/EnergyRows.
def shiftedWt (a : ℤ) (l l' : ℕ) (α : ℕ → ℕ → ℂ) (u v : ℝ) (k h : ℕ) : ℂ :=
  α k l * conj (α h l) * expo (-(a : ℝ)*k*l'*u - (-(a : ℝ)*h*l'*v))

def tilt (a : ℤ) (l' : ℕ) (u : ℝ) := -(a:ℝ)*(l'*u)

lemma tilt_le (a : ℤ) (hu : |l'*u| * H ≤ 128) :
    |tilt a l' u| * H ≤ 128*(a.natAbs:ℝ) := by
  rw [tilt,abs_mul,abs_neg,← Int.cast_natCast (R:=ℝ) a.natAbs,Int.natCast_natAbs,
    Int.cast_abs,mul_assoc,mul_comm 128]
  exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)

lemma shifted_grid (a : ℤ) (l l' : ℕ) (α : ℕ → ℕ → ℂ) (u v : ℝ) :
    shiftedWt a l l' α u v = grid (spin (fun k => α k l) (tilt a l' u))
      (fun h => conj (spin (fun h => α h l) (tilt a l' v) h)) := by
  funext k h
  simp only [grid,spin,tilt,map_mul,shiftedWt,expo_sub]
  have he (i : ℕ) (x : ℝ) : -(a:ℝ)*i*l'*x = (i:ℝ)*(-(a:ℝ)*(l'*x)) := by ring
  rw [he,he]
  ring

lemma tilt_lift {b : ℤ} (ha : a ≠ 0) (hb : b.natAbs = a.natAbs) (hD : 1 ≤ D)
    (ht : Price D (top H U)) (hq : 1 ≤ m*n) (he : m*n ≤ top H U)
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hα' : Gentle H U 9 α)
    (hl : U/2 < l) (hu : |l'*u| * H ≤ 128) (hv : |l'*v| * H ≤ 128) :
    liftNorm b H m n (shiftedWt a l l' α u v) ≤ Cost D a.natAbs H (top H U) := by
  have hb' : b ≠ 0 := Int.natAbs_pos.mp (hb.symm ▸ Int.natAbs_pos.mpr ha)
  rw [shifted_grid,←hb]
  refine grid_lift hb' hD ht hq he ?_ ?_ ?_ ?_
  · intro k
    rw [spin_norm]
    exact hα _ _
  · intro k
    rw [RCLike.norm_conj,spin_norm]
    exact hα _ _
  · rw [hb]
    exact (hα' l hl).spin_twist (fun k => hα k l) (tilt_le a hu)
  · rw [hb]
    exact ((hα' l hl).spin_twist (fun k => hα k l) (tilt_le a hv)).bar


end
end Linnik2.Skew.Prefix

end

/- JadeFull -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

def loss (D : ℝ) (A H U l l' : ℕ) := (l.gcd l':ℝ) * (Cost D A H (top H U))^2

lemma loss_nn (D : ℝ) (A H U l l' : ℕ) : 0 ≤ loss D A H U l l' := by
  unfold loss
  positivity

def Crop (H l l' : ℕ) (u : ℝ) : Prop := |l*u| * H ≤ 128 ∧ |l'*u| * H ≤ 128

theorem full_bound {b : ℤ} (ha : a ≠ 0) (hb : b.natAbs = a.natAbs)
    (hj : 1 ≤ j) (hj' : j ≤ ⌊200000*(H:ℝ)⌋₊)
    (hl : l ∈ Ioc (U/2) U) (hl' : l' ∈ Ioc (U/2) U)
    (hD : 1 ≤ D) (ht : Price D (top H U))
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hα' : Gentle H U 9 α)
    (hu : Crop H l l' u) (hv : Crop H l l' v) :
    ‖complete b H j l l' (shiftedWt a l l' α u v) (shiftedWt a l' l α u v)‖ ≤
      loss D a.natAbs H U l l' := by
  obtain ⟨hl,hlU⟩ := mem_Ioc.mp hl
  obtain ⟨hl',hl'U⟩ := mem_Ioc.mp hl'
  have h₁ : 1 ≤ l := by omega
  have h₂ : 1 ≤ l' := by omega
  have eq₁ : j*l.gcd l'*(l/l.gcd l') = j*l := by
    rw [mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  have eq₂ : j*l.gcd l'*(l'/l.gcd l') = j*l' := by
    rw [mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  have hp := Nat.mul_pos hj h₁
  have hp' := Nat.mul_pos hj h₂
  have he := top_bound hj' hlU
  have he' := top_bound hj' hl'U
  have : NeZero (top H U) := ⟨(hp.trans_le he).ne'⟩
  refine (norm_complete_le b H hj h₁ h₂ ..).trans ?_
  rw [loss,sq]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_
    (by unfold liftNorm; positivity) (cost_pos hD ..)) (by positivity)
  · exact tilt_lift ha hb hD ht (eq₁.symm ▸ hp) (eq₁.le.trans he) hα hα' hl hu.2 hv.2
  · exact tilt_lift ha hb hD ht (eq₂.symm ▸ hp') (eq₂.le.trans he') hα hα' hl' hu.1 hv.1


end
end Linnik2.Skew.Prefix

end

/- JadeCrop -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

lemma fraction (hc : 0 < |(c:ℝ)|) (hh : (l:ℝ)*H ≤ 2*|(c:ℝ)|) (ht : 0 < t)
    (hu : 1/8 ≤ u) (hv : 1/8 ≤ v) (hv' : v ≤ 8) :
    |l * (t*v/(t*c*u))| * H ≤ 128 := by
  have h₀ : 0 < u := by linarith
  have h₁ : 0 < v := by linarith
  rw [abs_mul,abs_div,abs_mul,abs_mul,abs_mul,abs_of_pos ht,abs_of_pos h₁,
    abs_of_pos h₀,abs_of_nonneg (Nat.cast_nonneg l),←mul_div_assoc,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  calc
    _ = ((l:ℝ)*H)*(t*v) := by ring
    _ ≤ (2*|(c:ℝ)|)*(t*8) := by gcongr
    _ = 128*(t*|(c:ℝ)| *(1/8)) := by ring
    _ ≤ _ := by gcongr

lemma cropped (hc : |(c:ℝ)| = j*(l:ℝ)*l') (hj : 1 ≤ j)
    (hl : U/2 < l) (hl' : U/2 < l') (hH : H ≤ U) (ht : 0 < t)
    (hu : 1/8 ≤ u) (hv : 1/8 ≤ v) (hv' : v ≤ 8) :
    Crop H l l' (t*v/(t*c*u)) := by
  have hp : 0 < l := by omega
  have hp' : 0 < l' := by omega
  have h : 0 < |(c:ℝ)| := by rw [hc]; positivity
  have he : (l:ℝ)*l' ≤ |(c:ℝ)| := by
    rw [hc,mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hj)
  refine ⟨fraction h ?_ ht hu hv hv',fraction h ?_ ht hu hv hv'⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    exact_mod_cast (show l*H ≤ 2*(l*l') by
      rw [mul_left_comm 2]
      exact Nat.mul_le_mul_left _ (by omega))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    exact_mod_cast (show l'*H ≤ 2*(l*l') by
      rw [mul_comm l l',mul_left_comm 2]
      exact Nat.mul_le_mul_left _ (by omega))

lemma Crop.neg (hu : Crop H l l' u) : Crop H l l' (-u) := by simpa [Crop] using hu


end
end Linnik2.Skew.Prefix

end

/- EmeraldHoriz -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRows in the Goldbach library.
private def strip (a : ℤ) (H l l' : ℕ) (α : ℕ → ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 H, α k l * expo (-(a : ℝ) * k * l' * x)

private theorem pair_sep (a : ℤ) (H l l' : ℕ) (α : ℕ → ℕ → ℂ) (x : ℝ) :
    pairTrig a H l l' α x = strip a H l l' α x * conj (strip a H l' l α x) := by
  simp only [strip, pairTrig, map_sum, map_mul, sum_mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun h _ => ?_
  have hn : -(freq a (k,l) (h,l') : ℝ) * x =
      -(a : ℝ) * k * l' * x - (-(a : ℝ) * h * l * x) := by
    simp only [freq, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    ring
  rw [hn, expo_sub]
  ring

private theorem strip_slot {a b c : ℤ} {H j l l' : ℕ} (α : ℕ → ℕ → ℂ) (u v : ℝ)
    (hc : (a : ℝ) * l' / c = (b : ℝ) / (j * (l : ℝ))) (d : ℕ) (i : ℤ) :
    strip a H l l' α (-(d : ℝ) / c + u) * conj (strip a H l l' α ((i : ℝ) / c + v)) =
      slot b H j l (shiftedWt a l l' α u v) d i := by
  simp only [strip, slot, shiftedWt, map_sum, map_mul, sum_mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun h _ => ?_
  have hn : -(a : ℝ) * k * l' * (-(d : ℝ) / c + u) -
      (-(a : ℝ) * h * l' * ((i : ℝ) / c + v)) =
      (-(a : ℝ)*k*l'*u - (-(a : ℝ)*h*l'*v)) +
       (b : ℝ) * ((k : ℝ) * d + (h : ℝ) * i) / (j * (l : ℝ)) := by
    rw [show (b : ℝ) * ((k : ℝ) * d + (h : ℝ) * i) / (j * (l : ℝ)) =
        ((b : ℝ) / (j * (l : ℝ))) * ((k : ℝ) * d + (h : ℝ) * i) by ring, ← hc]
    ring
  rw [mul_mul_mul_comm, ← expo_sub, hn, expo_add, ← mul_assoc]

theorem horiz_le {b : ℤ}
    (ha : a ≠ 0) (hj : 0 < j) (hj' : j ≤ ⌊200000*(H:ℝ)⌋₊)
    (hl : l ∈ Ioc (U/2) U) (hl' : l' ∈ Ioc (U/2) U)
    (hD : 1 ≤ D) (ht : Price D (top H U))
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hα' : Gentle H U 9 α)
    (hc : c.natAbs = j*l*l') (hb : b.natAbs = a.natAbs)
    (h1 : (a : ℝ) * l' / c = (b : ℝ) / (j * (l : ℝ)))
    (h2 : (a : ℝ) * l / c = (b : ℝ) / (j * (l' : ℝ)))
    (hu : Crop H l l' u) (hv : Crop H l l' v) :
    ‖∑ d ∈ units c.natAbs,
        pairTrig a H l l' α (-(d : ℝ) / c + u) *
          conj (pairTrig a H l l' α ((d.gcdA c.natAbs : ℝ) / c + v))‖ ≤ loss D a.natAbs H U l l' := by
  refine le_trans (le_of_eq (congrArg norm ?_))
    (full_bound ha hb hj hj' hl hl' hD ht hα hα' hu hv)
  rw [hc, complete]
  refine sum_congr rfl fun d _ => ?_
  rw [pair_sep, pair_sep, ← strip_slot α u v h1, ← strip_slot α u v h2]
  simp only [map_mul, starRingEnd_self_apply]
  ring


end
end Linnik2.Skew.Prefix

end

/- EmeraldBlock -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRows in the Goldbach library.
theorem block_contribution
    (ha : a ≠ 0) (hj : 0 < j) (hj' : j ≤ ⌊200000*(H:ℝ)⌋₊)
    (hl : l ∈ Ioc (U/2) U) (hl' : l' ∈ Ioc (U/2) U)
    (hD : 1 ≤ D) (ht : Price D (top H U))
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hα' : Gentle H U 9 α)
    (hH : H ≤ U) (hc : c.natAbs = j*l*l') {T : ℝ} (hT : 0 < T) :
    ‖plainBlock T T T β₀ β₀ (pairTrig a H l l' α) (pairTrig a H l l' α) c‖ ≤
      200000 * loss D a.natAbs H U l l' := by
  have hl0 := Nat.zero_lt_of_lt (mem_Ioc.mp hl).1
  have hl0' := Nat.zero_lt_of_lt (mem_Ioc.mp hl').1
  have hx : |(c : ℝ)| = (j : ℝ) * l * l' := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, hc]
    push_cast
    rfl
  obtain ⟨b, hb, h1, h2⟩ : ∃ b : ℤ, b.natAbs = a.natAbs ∧
      (a : ℝ) * l' / c = (b : ℝ) / (j * (l : ℝ)) ∧
      (a : ℝ) * l / c = (b : ℝ) / (j * (l' : ℝ)) := by
    rcases le_total 0 (c : ℝ) with hn|hn
    · rw [abs_of_nonneg hn] at hx
      exact ⟨a, rfl, by rw [hx]; field_simp, by rw [hx]; field_simp⟩
    · rw [abs_of_nonpos hn, neg_eq_iff_eq_neg] at hx
      exact ⟨-a, Int.natAbs_neg _, by rw [hx, Int.cast_neg]; field_simp,
        by rw [hx, Int.cast_neg]; field_simp⟩
  have hm := (pairTrig_continuous a H l l' α).measurable
  obtain ⟨K, hK⟩ := pairTrig_bdd a H l l' α
  have hh := norm_mixed_sum_sub_le β₀_good β₀_good (units c.natAbs) hm hm
    ⟨K, fun x => ⟨hK x, hK x⟩⟩ ((c : ℝ) / T) (plainX T T c) (plainY T T c)
    (by intro; unfold Function.uncurry plainX; fun_prop)
    (by intro; unfold Function.uncurry plainY; fun_prop) 0 (loss_nn D a.natAbs H U l l')
    (by
      intro u v hu hu' hv hv'
      rw [sub_zero]
      unfold plainX plainY
      simp only [sub_eq_add_neg]
      exact horiz_le ha hj hj' hl hl' hD ht hα hα' hc hb h1 h2
        (cropped hx hj (mem_Ioc.mp hl).1 (mem_Ioc.mp hl').1 hH (Real.sqrt_pos.mpr hT) hu hv hv')
        (cropped hx hj (mem_Ioc.mp hl).1 (mem_Ioc.mp hl').1 hH (Real.sqrt_pos.mpr hT) hv hu hu').neg)
  rwa [zero_mul, sub_zero] at hh


end
end Linnik2.Skew.Prefix

end

/- EmeraldOrbit -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRows in the Goldbach library.
private theorem signed_pairs {r : ℕ} (hr : 0 < r) {B : ℝ} (hB : 0 ≤ B)
    (F : ℤ → ℂ) (W : ℕ → ℝ) (hW : ∀ j, 0 ≤ W j)
    (hF : ∀ (c : ℤ) (j : ℕ), 0 < j → j ≤ ⌊200000*B⌋₊ → c.natAbs = j*r → ‖F c‖ ≤ 200000 * W j) :
    ‖∑ c ∈ Geom.mods (r*B) r, ((((r:ℝ)*B / |(c:ℝ)|):ℝ):ℂ) * F c‖ ≤
      10^9 * B * ∑ j ∈ Icc 1 ⌊200000*B⌋₊, W j / j := by
  let S := Geom.mods (r*B) r
  let f := fun c : ℤ => c.natAbs / r
  have hmul (c : ℤ) (hc : c ∈ S) : f c * r = c.natAbs := by
    exact Nat.div_mul_cancel (by simpa using Int.natAbs_dvd_natAbs.mpr (mem_filter.mp hc).2.2)
  have hmap (c : ℤ) (hc : c ∈ S) : f c ∈ Icc 1 ⌊200000*B⌋₊ := by
    obtain ⟨hI, hc0, _⟩ := mem_filter.mp hc
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hI
    apply mem_Icc.mpr
    constructor
    · exact Nat.pos_of_ne_zero (fun he => by
        have ht := hmul c hc
        rw [he, zero_mul] at ht
        exact hc0 (Int.natAbs_eq_zero.mp ht.symm))
    · have ha : c.natAbs ≤ ⌊200000 * ((r:ℝ)*B)⌋₊ := by omega
      apply Nat.le_floor
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < r by positivity)
      rw [← Nat.cast_mul, hmul c hc]
      exact (Nat.floor_le (show (0:ℝ) ≤ 200000 * ((r:ℝ)*B) by positivity) |>.trans_eq
        (show 200000 * ((r:ℝ)*B) = 200000 * B * r by ring)) |>.trans'
          (Nat.cast_le.mpr ha)
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj0 : 0 < j := (mem_Icc.mp hj).1
  let A := S.filter (fun c => f c = j)
  have he (c : ℤ) (hc : c ∈ A) : c.natAbs = j*r := by
    obtain ⟨hc',ht⟩ := mem_filter.mp hc
    rw [← ht, hmul c hc']
  have hn : A.card ≤ 2 := by
    refine (card_le_card (t := ({↑(j*r), -↑(j*r)} : Finset ℤ)) ?_).trans card_le_two
    intro c hc
    simp only [mem_insert, mem_singleton, ← he c hc]
    exact Int.natAbs_eq c
  calc
    _ ≤ ∑ _c ∈ A, B / (j : ℝ) * (200000 * W j) := by
        refine sum_le_sum fun c hc => ?_
        have hx : |(c : ℝ)| = (j : ℝ)*r := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, he c hc, Nat.cast_mul]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hx,
          show (r:ℝ)*B / ((j:ℝ)*r) = B / j by field_simp, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hF c j hj0 (mem_Icc.mp hj).2 (he c hc)) (by positivity)
    _ ≤ (2:ℝ) * (B / (j : ℝ) * (200000 * W j)) := by
        rw [sum_const, nsmul_eq_mul]
        have := hW j
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _ = 400000 * (B * (W j / j)) := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      have := hW j
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem orbit_step (ha : a ≠ 0) (hH : H ≤ U) (hB : 1 ≤ B) (hBH : B = (H:ℝ))
    (hl : l ∈ Ioc (U/2) U) (hl' : l' ∈ Ioc (U/2) U)
    (hD : 1 ≤ D) (ht : Price D (top H U))
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hα' : Gentle H U 9 α) :
    let T := ((l*l' : ℕ) : ℝ)*B
    let F := seed T (pairTrig a H l l' α) β₀
    (dot (l*l') F F).re ≤ (∫ w, ‖F w‖^2 ∂μ) +
      10^9 * B * ∑ j ∈ Icc 1 ⌊200000*B⌋₊, loss D a.natAbs H U l l' / j := by
  intro T F
  have hB0 : 0 < B := by linarith
  have hl0 := Nat.zero_lt_of_lt (mem_Ioc.mp hl).1
  have hl0' := Nat.zero_lt_of_lt (mem_Ioc.mp hl').1
  have hT : 0 < T := by unfold T; positivity
  have hm := (pairTrig_continuous a H l l' α).measurable
  have hp := pairTrig_periodic a H l l' α
  obtain ⟨K, hK⟩ := pairTrig_bdd a H l l' α
  have hf : ChartTest F := chartTest_seed hT β₀_good hm ⟨K,hK⟩
  rw [dot_eq_tsum _ hf hf]
  unfold F
  rw [plain_tsum _ hT hT (Real.mul_self_sqrt hT.le).symm β₀_good β₀_good hm hm
    ⟨K, fun x => ⟨hK x,hK x⟩⟩ hp hp
    (summable_of_hasFiniteSupport (dot_integral_finite _ hf hf)), Complex.add_re]
  refine add_le_add (le_of_eq ?_) ((Complex.re_le_norm _).trans ?_)
  · simp only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_re]
  · exact signed_pairs (Nat.mul_pos hl0 hl0') hB0.le _ (fun _ => loss D a.natAbs H U l l')
      (fun _ => loss_nn ..) (fun c j hj hj' hc =>
        block_contribution ha hj (by rwa [←hBH]) hl hl' hD ht hα hα' hH (by rw [hc,mul_assoc]) hT)


end
end Linnik2.Skew.Prefix

end

/- EmeraldRows -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRows in the Goldbach library.
open Dwork.Tau.Mean.Geom.Collisions

def pairCost (a : ℤ) (U H : ℕ) (B D : ℝ) (p : ℕ × ℕ) : ℝ :=
  128000 * ((U:ℝ)^2 * B) * (2 * (p.1.gcd p.2:ℝ) * (H:ℝ)^2) +
    10^9 * B * ∑ j ∈ Icc 1 ⌊200000*B⌋₊, loss D a.natAbs H U p.1 p.2 / j

variable {r : ℕ}

lemma cost_nonneg (hB : 1 ≤ B) (p : ℕ × ℕ) :
    0 ≤ pairCost a U H B D p := by
  have hb := zero_le_one.trans hB
  unfold pairCost
  exact add_nonneg (by positivity) (mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
    div_nonneg (loss_nn ..) (by positivity)))

lemma one_pair (ha : a ≠ 0) (hH : H ≤ U) (hB : 1 ≤ B) (hBH : B = (H:ℝ))
    (hD : 1 ≤ D) (htop : Price D (top H U)) (hα' : Gentle H U 9 α)
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hr : r ∈ rows U) {p : ℕ × ℕ}
    (hp : p ∈ divisors U r) :
    let G := seed (r * B) (pairTrig a H p.1 p.2 α) β₀
    (dot r G G).re ≤ pairCost a U H B D p := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hr₀,hrU⟩ := mem_Icc.mp (mem_filter.mp hr).1
  have hb : 0 < B := zero_lt_one.trans_le hB
  have ht : 0 < (r:ℝ)*B := by positivity
  have hr' : (r:ℝ) ≤ (U:ℝ)^2 := by exact_mod_cast hrU
  have h := orbit_step ha hH hB hBH (mem_product.mp hp).1 (mem_product.mp hp).2 hD htop hα hα'
  rw [he] at h
  refine h.trans (add_le_add_left ?_ _)
  refine (pair_diagonal ha hp hH hα ht).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr' hb.le) (by positivity))
    (by positivity)

lemma one_row (ha : a ≠ 0) (hH : H ≤ U) (hB : 1 ≤ B) (hBH : B = (H:ℝ))
    (hD : 1 ≤ D) (htop : Price D (top H U)) (hα' : Gentle H U 9 α)
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hr : r ∈ rows U)
    (hd : (r.divisors.card:ℝ) ≤ D) :
    let F := seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀
    (dot r F F).re ≤ D * ∑ p ∈ divisors U r, pairCost a U H B D p := by
  intro F
  let G := fun p : ℕ × ℕ => seed (r * B) (pairTrig a H p.1 p.2 α) β₀
  have hr₀ := (mem_Icc.mp (mem_filter.mp hr).1).1
  have hb : 0 < B := zero_lt_one.trans_le hB
  have ht : 0 < (r:ℝ)*B := by positivity
  have hF : ChartTest F :=
    chartTest_seed ht β₀_good (trig_continuous _ _).measurable ⟨_,trig_bound _ _⟩
  have hG : ∀ p ∈ divisors U r, ChartTest (G p) :=
    fun _ hp => pair_chart a (mem_filter.mp hp).1 α ht
  have hc : ((divisors U r).card : ℝ) ≤ D :=
    (Nat.cast_le.mpr (card_divisors hr)).trans hd
  exact (sum_dot_le r hF hG (row_seed a U H r α _)).trans
    (mul_le_mul hc (sum_le_sum fun p hp => one_pair ha hH hB hBH hD htop hα' hα hr hp)
      (sum_nonneg (fun p hp => dot_nonneg r (hG p hp)))
      (le_trans (by positivity) hd))


end
end Linnik2.Skew.Prefix

end

/- EmeraldSize -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRows in the Goldbach library.
lemma charge_size (hHU : H ≤ U) (hD : 1 ≤ D)
    (hlog : 1+log (2*(top H U:ℝ)) ≤ D) :
    charge B H (top H U) ≤ 1000000*B^2*H*U*D := by
  have hp : (H:ℝ)^2 ≤ (H:ℝ)*U*D :=
    le_trans (by rw [sq]; gcongr : (H:ℝ)^2 ≤ (H:ℝ)*U)
      (le_mul_of_one_le_right (by positivity) hD)
  have hd := zero_le_one.trans hD
  unfold charge
  refine (add_le_add (mul_le_mul_of_nonneg_left hp (sq_nonneg B))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity))
      (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  unfold top
  push_cast
  linarith only [show 0 ≤ B^2*H*U*D by positivity]

lemma cost_size (hHU : H ≤ U) (hD : 1 ≤ D)
    (hlog : 1+log (2*(top H U:ℝ)) ≤ D) (ha : a ≠ 0) :
    Cost D a.natAbs H (top H U) ≤ 10^14*(a.natAbs:ℝ)^4*D^2*H*U := by
  have h₁ : 1 ≤ (a.natAbs:ℝ) := by exact_mod_cast (Int.natAbs_pos.mpr ha : 1 ≤ a.natAbs)
  have he : rate a.natAbs+2 ≤ 2048*(a.natAbs:ℝ) := by unfold rate; linarith
  have hd := zero_le_one.trans hD
  unfold Cost
  refine (mul_le_mul_of_nonneg_left (charge_size hHU hD hlog) (by positivity)).trans ?_
  calc
    _ ≤ 2*(a.natAbs:ℝ)^2*D * (1000000*(2048*(a.natAbs:ℝ))^2*H*U*D) := by
      have : 0 ≤ rate a.natAbs+2 := by unfold rate; positivity
      gcongr
    _ ≤ _ := by linarith only [show 0 ≤ (a.natAbs:ℝ)^4*D^2*H*U by positivity]


end
end Linnik2.Skew.Prefix

end

/- EmeraldSpend -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRows in the Goldbach library.
open Dwork.Tau.Mean.Geom.Collisions

lemma series_cap (hH : 1 ≤ H) (hU : 1 ≤ U)
    (hlog : 1+log (2*(top H U:ℝ)) ≤ D) :
    (∑ j ∈ Icc 1 ⌊200000*(H:ℝ)⌋₊, (j:ℝ)⁻¹) ≤ D := by
  have he : ⌊200000*(H:ℝ)⌋₊ = 200000*H := by
    rw [show (200000:ℝ)*(H:ℝ) = ((200000*H:ℕ):ℝ) by push_cast; rfl,Nat.floor_natCast]
  have hh := harmonic_le_one_add_log (200000*H)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hh
  simp only [Rat.cast_inv,Rat.cast_natCast] at hh
  rw [he]
  refine hh.trans (le_trans ?_ hlog)
  have hc : (200000*H:ℕ) ≤ top H U := Nat.le_mul_of_pos_right _ hU
  exact add_le_add le_rfl (Real.log_le_log (by positivity)
    ((Nat.cast_le.mpr hc).trans (le_mul_of_one_le_left (by positivity) (by norm_num))))

lemma spend (ha : a ≠ 0) (hH : 1 ≤ H) (hHU : H ≤ U) (hD : 1 ≤ D)
    (hlog : 1+log (2*(top H U:ℝ)) ≤ D) (hdiv : Price D U) :
    (∑ p ∈ denoms U, ∑ j ∈ Icc 1 ⌊200000*(H:ℝ)⌋₊, loss D a.natAbs H U p.1 p.2 / j)
      ≤ 10^28*(a.natAbs:ℝ)^8*D^6 * (U:ℝ)^4 * (H:ℝ)^2 := by
  have hu := hH.trans hHU
  have : NeZero (top H U) := ⟨(top_pos hH hu).ne'⟩
  have hc := cost_pos hD a.natAbs H (top H U)
  have hd := zero_le_one.trans hD
  simp only [loss,div_eq_mul_inv,←mul_sum]
  rw [←sum_mul,←sum_mul]
  refine (mul_le_mul (mul_le_mul (sum_gcd hd hdiv)
    (pow_le_pow_left₀ hc (cost_size hHU hD hlog ha) 2) (by positivity) (by positivity))
    (series_cap hH hu hlog) (by positivity) (by positivity)).trans_eq ?_
  ring


end
end Linnik2.Skew.Prefix

end

/- EmeraldFirst -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRows in the Goldbach library.
open Dwork.Tau.Mean.Geom.Collisions

private lemma total_cost {Z : ℝ} (hD : 0 ≤ D)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ U^2 → (n.divisors.card : ℝ) ≤ D)
    (hB : 1 ≤ B) (hZ : (∑ p ∈ denoms U, ∑ j ∈ Icc 1 ⌊200000*B⌋₊, loss D a.natAbs H U p.1 p.2 / j)
      ≤ Z * (U:ℝ)^4 * (H:ℝ)^2) :
    (∑ p ∈ denoms U, pairCost a U H B D p) ≤
      (256000*D + 10^9*Z) * B * (U:ℝ)^4 * (H:ℝ)^2 := by
  have hb := zero_le_one.trans hB
  unfold pairCost
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, ← mul_sum]
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_gcd hD hdiv)
        (by positivity)) (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left hZ (by positivity))) ?_
  exact le_of_eq (by ring)


lemma first (ha : a ≠ 0) (hH : 1 ≤ H) (hHU : H ≤ U) (hD : 1 ≤ D)
    (htop : Price D (top H U)) (hlog : 1+log (2*(top H U:ℝ)) ≤ D)
    (hB : 1 ≤ B) (hBH : B = (H:ℝ)) (hα : ∀ k l, ‖α k l‖ ≤ 1)
    (hα' : Gentle H U 9 α) :
    (∑ r ∈ rows U, (dot r
      (seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀)
      (seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀)).re)
      ≤ 10^38 * (a.natAbs:ℝ)^8 * D^7 * B * (U:ℝ)^4 * (H:ℝ)^2 := by
  have hdiv := htop.mono (show U ≤ top H U from
    Nat.le_mul_of_pos_left U (Nat.mul_pos (by decide) hH))
  have hr := spend ha hH hHU hD hlog hdiv
  have hr' : (∑ p ∈ denoms U, ∑ j ∈ Icc 1 ⌊200000*B⌋₊, loss D a.natAbs H U p.1 p.2 / j)
      ≤ 10^28*(a.natAbs:ℝ)^8*D^6 * (U:ℝ)^4 * (H:ℝ)^2 := by rwa [hBH]
  have hn := zero_le_one.trans hD
  have hd (r : ℕ) (hr : r ∈ rows U) : (r.divisors.card:ℝ) ≤ D :=
    (mem_Icc.mp (mem_filter.mp hr).1).elim (hdiv r)
  refine (sum_le_sum fun r h => one_row ha hHU hB hBH hD htop hα' hα h (hd r h)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left
    ((sum_divisors U _ (cost_nonneg hB)).trans (total_cost hn hdiv hB hr')) hn).trans ?_
  have h₁ : 1 ≤ (a.natAbs:ℝ) := by exact_mod_cast (Int.natAbs_pos.mpr ha : 1 ≤ a.natAbs)
  have h₂ : D ≤ (a.natAbs:ℝ)^8*D^6 := (le_self_pow₀ hD (by decide : (6:ℕ) ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h₁))
  rw [←mul_assoc D,←mul_assoc D,←mul_assoc D]
  have hb := zero_le_one.trans hB
  gcongr ?_ * B * (U:ℝ)^4 * (H:ℝ)^2
  linarith only [mul_le_mul_of_nonneg_left h₂ hn, sq_nonneg D]


end
end Linnik2.Skew.Prefix

end

/- EmeraldPrice -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRows in the Goldbach library.
lemma top_size (hX : 3 ≤ X) (hUX : U ≤ X) (hHU : H ≤ U) :
    2*top H U ≤ X^14 := by
  have h : 2*200000 ≤ X^12 := (show 2*200000 ≤ 3^12 by decide).trans
    (Nat.pow_le_pow_left hX _)
  unfold top
  rw [←mul_assoc,←mul_assoc,show X^14 = X^12*X*X by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul h (hHU.trans hUX)) hUX

lemma top_price (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X U H : ℕ}, 3 ≤ X → U ≤ X → H ≤ U →
      let D := C*(X:ℝ)^(ε/7)
      1 ≤ D ∧ Price D (top H U) ∧ 1+log (2*(top H U:ℝ)) ≤ D := by
  let η := ε/196
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨M,hM,hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow η hη
  have hm : 0 < M := by linarith
  refine ⟨M+1+1/η,by linarith [show 0 < 1/η by positivity],?_⟩
  intro X U H hX hUX hHU D
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have he := top_size hX hUX hHU
  have hq : top H U ^ 2 ≤ X ^ 28 := by
    rw [show X^28=(X^14)^2 by ring]
    exact Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans he) _
  have ht (n : ℕ) (hn : n ≤ X^28) : (n:ℝ)^η ≤ (X:ℝ)^(ε/7) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn : (n:ℝ) ≤ (X:ℝ)^28)
      hη.le).trans_eq ?_
    rw [←Real.rpow_natCast_mul (by positivity)]
    congr 1
    unfold η
    push_cast
    ring
  have hh : 1 ≤ (X:ℝ)^(ε/7) := Real.one_le_rpow hx (by positivity)
  refine ⟨one_le_mul_of_one_le_of_one_le (by linarith [show 0 < 1/η by positivity]) hh,?_,?_⟩
  · intro n hn hn'
    exact (hτ n hn).trans (mul_le_mul (by linarith [show 0 < 1/η by positivity])
      (ht n (hn'.trans hq)) (by positivity) (by positivity))
  · have he' : 2*top H U ≤ X^28 := he.trans (Nat.pow_le_pow_right (by omega) (by decide))
    have hl := ht (2*top H U) he'
    rw [Nat.cast_mul,Nat.cast_ofNat] at hl
    refine (add_le_add hh ((Real.log_le_rpow_div (by positivity) hη).trans
      (div_le_div_of_nonneg_right hl hη.le))).trans ?_
    unfold D
    rw [add_mul,add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl


end
end Linnik2.Skew.Prefix

end

/- EmeraldResult -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRows in the Goldbach library.
open Dwork.Tau.Mean.Geom.Collisions

/-- Smooth first-cusp energy at height H. -/
theorem first_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X U H : ℕ} {B : ℝ} {a : ℤ},
    3 ≤ X → U ≤ X → 1 ≤ H → H ≤ U → 1 ≤ B → B = (H:ℝ) →
    a ≠ 0 → ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) → Gentle H U 9 α →
    (∑ r ∈ rows U, (dot r
      (seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀)
      (seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀)).re)
      ≤ C * (X : ℝ)^ε * (a.natAbs:ℝ)^8 * B * (U : ℝ)^4 * (H : ℝ)^2 := by
  obtain ⟨M,hM,hm⟩ := top_price ε hε
  refine ⟨10^38 * M^7, by positivity, ?_⟩
  intro X U H B a hX hUX hH hHU hB hBH ha α hα hα'
  obtain ⟨hD,htop,hl⟩ := hm hX hUX hHU
  refine (first ha hH hHU hD htop hl hB hBH hα hα').trans_eq ?_
  have he : ((X:ℝ)^(ε/7))^7 = (X:ℝ)^ε := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  rw [mul_pow M,he]
  ring


end
end Linnik2.Skew.Prefix

end

/- OnyxRegular -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open Linnik2.Skew.UnitHeight
variable {r : ℕ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRange. Retain √T in the output.
private lemma mem_level {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hl : R ≤ (r:ℝ))
    (hu : (r:ℝ) < 2*R) : r ∈ levels R := by
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr, Nat.le_floor hu.le⟩,hl,hu⟩

private lemma rows_subset (U : ℕ) :
    rows U ⊆ (levels ((U:ℝ)^2 / 4) ∪ levels ((U:ℝ)^2 / 2)) ∪ levels ((U:ℝ)^2) := by
  intro r hr
  obtain ⟨hi,hl⟩ := mem_filter.mp hr
  obtain ⟨hr₁,hu⟩ := mem_Icc.mp hi
  have h₁ : 1 ≤ (r:ℝ) := by exact_mod_cast hr₁
  have h₂ : (r:ℝ) ≤ (U:ℝ)^2 := by exact_mod_cast hu
  have h₃ : (U:ℝ)^2 ≤ 4*(r:ℝ) := by exact_mod_cast hl
  rcases lt_or_ge (r:ℝ) ((U:ℝ)^2/2) with h | h
  · exact mem_union_left _ (mem_union_left _ (mem_level hr₁ (by linarith) (by linarith)))
  rcases lt_or_ge (r:ℝ) ((U:ℝ)^2) with h' | h'
  · exact mem_union_left _ (mem_union_right _ (mem_level hr₁ h (by linarith)))
  · exact mem_union_right _ (mem_level hr₁ h' (by linarith))

private lemma union_cost (s t : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r) :
    ∑ r ∈ s ∪ t, w r ≤ (∑ r ∈ s, w r) + ∑ r ∈ t, w r := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hw i)

private lemma rows_cost (U : ℕ) (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r)
    {B : ℝ} (h : ∀ R : ℝ, (U:ℝ)^2/4 ≤ R → R ≤ (U:ℝ)^2 →
      ∑ r ∈ levels R, w r ≤ B) :
    ∑ r ∈ rows U, w r ≤ 3*B := by
  have hsum := sum_le_sum_of_subset_of_nonneg (rows_subset U)
    (fun r _ _ => hw r)
  refine hsum.trans ((union_cost _ _ w hw).trans ?_)
  rw [show (3:ℝ) * B = B+B+B by ring]
  refine add_le_add ((union_cost _ _ w hw).trans (add_le_add ?_ ?_)) ?_
  all_goals exact h _ (by nlinarith [sq_nonneg (U:ℝ)]) (by nlinarith [sq_nonneg (U:ℝ)])

private lemma price_band {Q V U : ℕ} (hV : 1 ≤ V) (hQV : 256 * V ≤ Q) (hUV : U ≤ Q)
    (hQU : Q ≤ U ^ 2 * V) :
    32 ≤ (Q:ℝ)/(4*V) ∧ (Q:ℝ)/(4*V) ≤ (U:ℝ)^2/4 ∧ (Q:ℝ)/(4*V) ≤ (Q:ℝ) ∧
      1 ≤ (Q:ℝ) ∧ (U:ℝ) ≤ (Q:ℝ) := by
  have hv : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  have hq : 256*(V:ℝ) ≤ Q := by exact_mod_cast hQV
  have hu : (Q:ℝ) ≤ (U:ℝ)^2*V := by exact_mod_cast hQU
  refine ⟨?_,?_,?_,by linarith,by exact_mod_cast (show U ≤ Q by omega)⟩
  · rw [le_div_iff₀ (by positivity : 0 < (4:ℝ)*V)]
    linarith
  · rw [div_le_iff₀ (by positivity : 0 < (4:ℝ)*V)]
    linarith
  · exact div_le_self (by positivity) (by linarith)

private lemma estimate_short_power {ε q m R u : ℝ} (hε : 0 < ε)
    (hq : 1 ≤ q) (hm : 32 ≤ m) (hmq : m ≤ q) (hr : m ≤ R)
    (hu : 0 ≤ u) (huq : u ≤ q) (hR : R ≤ u^2) :
    (m * R * q^2) ^ (ε/5) ≤ q ^ ε := by
  have hre : 0 ≤ R := by linarith
  have hbase : m * R * q^2 ≤ q^5 := by
    calc
      _ ≤ q * q^2 * q^2 := by
        gcongr
        exact hR.trans (by gcongr)
      _ = _ := by ring
  calc
    _ ≤ (q^5)^ (ε/5) := Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ q)]
      norm_num
      ring_nf

theorem regular_energy (ε : ℝ) (hε : 0 < ε) :
  ∃ K : ℝ, 0 < K ∧ ∀ {Q V U : ℕ} {B:ℝ},
    1 ≤ V → 256 * V ≤ Q → 1 ≤ U → U ≤ Q → Q ≤ U^2 * V →
    1 ≤ B → B ≤ Q →
    (∑ r ∈ rows U, (dot r (seed ((Q:ℝ)^2/B) (fc ((Q:ℝ)/(4*V))) β₀)
      (seed ((Q:ℝ)^2/B) (fc ((Q:ℝ)/(4*V))) β₀)).re) ≤
    K * (Q:ℝ)^ε * ((Q:ℝ)*V/B) * ((U:ℝ)^2 + (Q:ℝ)/Real.sqrt B) := by
  have ha : ApproxSelf := @has_approx
  obtain ⟨A,hA,hs⟩ := ha.large_sieve (ε/5) (by positivity)
  refine ⟨3*(4*A), by positivity, ?_⟩
  intro Q V U B hV hQV _ hUV hQU hB hBQ
  obtain ⟨hm,hmu,hmq,hq,huq⟩ := price_band hV hQV hUV hQU
  have hv : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  have hq₀ : 0 < (Q:ℝ) := by linarith
  have hB₀ : 0 < B := by linarith
  have ht : 1 ≤ (Q:ℝ)^2/B := by
    rw [le_div_iff₀ hB₀]
    nlinarith
  have hu : (Q:ℝ)^2/B ≤ (Q:ℝ)^2 := div_le_self (by positivity) hB
  have hct := chart_fc hm ht β₀_good
  let M : ℝ := Q/(4*(V:ℝ))
  let T : ℝ := (Q:ℝ)^2/B
  have hb (R : ℝ) (hr : (U:ℝ)^2/4 ≤ R) (hR : R ≤ (U:ℝ)^2) :
      (∑ r ∈ levels R, (dot r (seed T (fc M) β₀)
        (seed T (fc M) β₀)).re) ≤
        4 * A * (Q:ℝ)^ε * ((Q:ℝ)*V/B) * ((U:ℝ)^2 + (Q:ℝ)/Real.sqrt B) := by
    have hmR := hmu.trans hr
    have hR₁ : 1 ≤ R := by linarith
    have hp : (M*R*T)^(ε/5) ≤ (Q:ℝ)^ε := by
      refine le_trans ?_ (estimate_short_power hε hq hm hmq hmR (Nat.cast_nonneg U) huq hR)
      exact Real.rpow_le_rpow (by unfold M T; positivity)
        (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)
    have hl : selfMass M R T β₀ ≤ profile M R T :=
      (le_add_of_nonneg_left (by unfold M; positivity : 0 ≤ R+M)).trans (ha.mass_le hm hR₁ ht β₀_good)
    have hh := hl.trans (hs _ R _ hm hmR ht)
    have hsqrt : Real.sqrt T ≤ (Q:ℝ)/Real.sqrt B := by
      rw [show T = (Q:ℝ)^2/B from rfl,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
    calc
      _ = 4*((Q:ℝ)*V/B) * selfMass M R T β₀ := by
        unfold selfMass
        rw [Finset.mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [mass_eq, ← mul_assoc,
            show 4*((Q:ℝ)*V/B)*(M/T)=1 by unfold M T; field_simp, one_mul]
      _ ≤ 4*((Q:ℝ)*V/B)*(A * (Q:ℝ)^ε * ((U:ℝ)^2 + (Q:ℝ)/Real.sqrt B)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine hh.trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp hA.le) (add_le_add hR hsqrt)
          (by positivity) (by positivity)
      _ = _ := by ring
  refine (rows_cost U _ (fun r => dot_nonneg r hct) hb).trans_eq ?_
  ring


end
end Linnik2.Skew.Prefix

end

/- OnyxColumns -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open Linnik2.Skew.UnitHeight
variable {r : ℕ}

def col (m : ℕ) (g : Γ r) : ZMod m × ZMod m :=
  (g.val 0 0, (g.val 1 0 / (r:ℤ) : ℤ))

def scaled (g : Γ r) (u : (ZMod m)ˣ) : ZMod m × ZMod m :=
  ((u:ZMod m) * (col m g).1,(u:ZMod m) * (col m g).2)

lemma col_linear (g : Γ r) (m : ℕ) :
    (col m g).1 * (g.val 1 1 : ZMod m) -
      (col m g).2 * ((r:ZMod m) * (g.val 0 1:ZMod m)) = 1 := by
  have h := (Matrix.det_fin_two _).symm.trans g.val.property
  change g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = (1:ℤ) at h
  have h' : g.val 0 0 * g.val 1 1 - (g.val 1 0 / (r:ℤ)) * (r * g.val 0 1) = (1:ℤ) := by
    rw [←mul_assoc,Int.ediv_mul_cancel (mem_Γ.mp g.property),mul_comm (g.val 1 0)]
    exact h
  have he := congrArg (fun z : ℤ => (z:ZMod m)) h'
  push_cast at he
  exact he

lemma scale_unique {u v : (ZMod m)ˣ} (g : Γ r)
    (he : scaled g u = scaled g v) : u = v := by
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  apply Units.ext
  calc
    _ = (u:ZMod m) * 1 := (mul_one _).symm
    _ = (v:ZMod m) * 1 := by
      rw [←col_linear g m,mul_sub,mul_sub,←mul_assoc,←mul_assoc _ (col m g).2,hx,hy]
      ring
    _ = _ := mul_one _


end
end Linnik2.Skew.Prefix

end

/- OnyxSheets -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open Linnik2.Skew.UnitHeight
variable {r : ℕ}

lemma det_zero {g h : Γ r} {u v : (ZMod m)ˣ}
    (he : scaled g u = scaled h v) :
    (col m g).1 * (col m h).2 - (col m g).2 * (col m h).1 = 0 := by
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  apply (Units.isUnit u).mul_right_inj.mp
  rw [mul_sub,←mul_assoc,←mul_assoc _ (col m g).2,hx,hy]
  ring

lemma same_sheet {g h : Γ r} {u v : (ZMod m)ˣ} (hr : 0 < r)
    (he : scaled g u = scaled h v) :
    (g : Sheets r m) = (h : Sheets r m) := by
  have hz := det_zero he
  obtain ⟨c,hc⟩ := mem_Γ.mp g.property
  obtain ⟨d,hd⟩ := mem_Γ.mp h.property
  simp only [col,hc,hd,Int.mul_ediv_cancel_left _ (by positivity : (r:ℤ) ≠ 0)] at hz
  have hv : ((g.val 0 0 * d - c * h.val 0 0 : ℤ):ZMod m) = 0 := by
    push_cast
    exact hz
  obtain ⟨z,hz'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hv
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_Γ]
  change ((↑(r*m):ℤ)) ∣ ((g.val⁻¹ : SLZ).val * h.val.val) 1 0
  rw [(Matrix.two_mul_expl _ _).2.2.1, Matrix.SpecialLinearGroup.SL2_inv_expl]
  change (↑(r*m):ℤ) ∣ -g.val 1 0 * h.val 0 0 + g.val 0 0 * h.val 1 0
  refine ⟨z,?_⟩
  rw [hc,hd,Nat.cast_mul,mul_assoc (r:ℤ) (m:ℤ) z,←hz']
  ring


end
end Linnik2.Skew.Prefix

end

/- OnyxCount -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open Linnik2.Skew.UnitHeight
variable {r : ℕ}

lemma totient_cost (hm : 0 < m) : m ≤ m.divisors.card * m.totient := by
  calc
    _ = ∑ d ∈ m.divisors, d.totient := (Nat.sum_totient _).symm
    _ ≤ ∑ _ ∈ m.divisors, m.totient := sum_le_sum fun d hd =>
      Nat.le_of_dvd (Nat.totient_pos.mpr hm) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem projective_count (hr : 0 < r) (hm : 0 < m) :
    ∃ _ : Fintype (Sheets r m), Fintype.card (Sheets r m) ≤ m * m.divisors.card := by
  obtain ⟨inst,_⟩ := sheet_count hr hm
  have : NeZero m := ⟨hm.ne'⟩
  let f : Sheets r m × (ZMod m)ˣ → ZMod m × ZMod m := fun x => scaled x.1.out x.2
  have hf : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,v⟩ he
    change scaled x.out u = scaled y.out v at he
    have h : (x.out : Sheets r m) = (y.out : Sheets r m) := same_sheet hr he
    obtain rfl : x = y := (Quotient.out_eq' x).symm.trans (h.trans (Quotient.out_eq' y))
    exact Prod.ext rfl (scale_unique x.out he)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_prod,ZMod.card,ZMod.card_units_eq_totient] at hc
  refine ⟨inst,le_of_mul_le_mul_right (hc.trans ?_) (Nat.totient_pos.mpr hm)⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (totient_cost hm)


end
end Linnik2.Skew.Prefix

end

/- OnyxLift -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open Linnik2.Skew.UnitHeight
variable {r : ℕ}

variable {F : Point → ℂ}

private theorem dot_trans (hF : MatTest F) (x : Γ r) :
    dot r (F ∘ act (realSL x.val)) F = dot r F F := by
  unfold dot
  rw [← integral_act (hF.integrable_dot r hF) (realSL x.val)]
  apply integral_congr_ae
  filter_upwards [orbit_act_ae r F x] with w hw
  rw [hw]
  rfl

private theorem dot_sum [Fintype (Sheets r m)] (hF : MatTest F) :
    dot r (liftTest r m F) F = Fintype.card (Sheets r m) * dot r F F := by
  unfold dot liftTest
  simp_rw [sum_mul]
  rw [integral_finsetSum _ fun i _ => (hF.translate (realSL i.out.val)).integrable_dot r hF]
  change (∑ i : Sheets r m, dot r (F ∘ act (realSL i.out.val)) F) = _
  simp_rw [dot_trans hF]
  rw [sum_const,card_univ,nsmul_eq_mul]
  rfl

theorem lift_projective (hr : 0 < r) (hm : 0 < m) (hF : MatTest F) :
    (dot r F F).re ≤ ((m * m.divisors.card:ℕ):ℝ) * (dot (r*m) F F).re := by
  obtain ⟨inst,hc⟩ := projective_count hr hm
  have hL := lift_test (r:=r) (m:=m) hF
  have h := hF.norm_dot_sq_le (r*m) hL
  rw [dot_lift hF hF,dot_lift hF hL, dot_sum hF,Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero] at h
  have h1 := hF.dot_nonneg r
  have h2 := hF.dot_nonneg (r*m)
  rcases h1.eq_or_lt with he|hp
  · rw [← he]
    exact mul_nonneg (by positivity) h2
  refine le_of_mul_le_mul_right ?_ hp
  calc
    _ = (dot r F F).re ^ 2 := (sq _).symm
    _ ≤ ‖dot r F F‖ ^ 2 := pow_le_pow_left₀ h1 (Complex.re_le_norm _) _
    _ ≤ _ := h
    _ = (Fintype.card (Sheets r m) : ℝ) * (dot (r*m) F F).re * (dot r F F).re := by ring
    _ ≤ _ := by gcongr

theorem rows_projective {F : Point → ℂ} (hF : ChartTest F) {w : ℕ} (hw : 0 < w) :
    (∑ r ∈ rows U, (dot r F F).re) ≤ ((w^2 * (w^2).divisors.card:ℕ):ℝ) * ∑ r ∈ rows (U*w), (dot r F F).re := by
  have hin : Set.InjOn (fun r : ℕ => r*w^2) ↑(rows U) := by
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < w^2) h
  have hsub : (rows U).image (fun r => r*w^2) ⊆ rows (U*w) := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨ht,hs⟩ := mem_filter.mp hr
    obtain ⟨ha,hb⟩ := mem_Icc.mp ht
    rw [rows,mem_filter,mem_Icc,mul_pow,← mul_assoc]
    exact ⟨⟨by exact Nat.mul_pos ha (pow_pos hw _),Nat.mul_le_mul_right _ hb⟩,Nat.mul_le_mul_right _ hs⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => dot_nonneg r hF))
      (by positivity : 0 ≤ ((w^2 * (w^2).divisors.card:ℕ):ℝ)))
  rw [sum_image hin,mul_sum]
  refine sum_le_sum fun r hr => ?_
  have h := lift_projective (mem_Icc.mp (mem_filter.mp hr).1).1 (by positivity : 0 < w^2) hF.mat
  exact h


end
end Linnik2.Skew.Prefix

end

/- OnyxTall -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open Linnik2.Skew.UnitHeight
variable {r : ℕ}

theorem raise_level (hU : 0 < U) (hV : 0 < V) (hQ : U^2*V < Q)
    (hQV : 4 ≤ Q) :
    ∃ w : ℕ, 0 < w ∧ U*w ≤ Q ∧ Q ≤ (U*w)^2*V ∧ (U*w)^2*V ≤ 4*Q := by
  have hp : 0 < Q := by omega
  have hex : ∃ w, Q ≤ (U*w)^2*V := by
    refine ⟨Q,?_⟩
    have ht : Q ≤ U*Q := Nat.le_mul_of_pos_left _ hU
    exact (ht.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans (Nat.le_mul_of_pos_right _ hV)
  let w := Nat.find hex
  have hw : Q ≤ (U*w)^2*V := Nat.find_spec hex
  have hw0 : 0 < w := Nat.pos_of_ne_zero (by intro h; simp [h,hp.ne'] at hw)
  have hw1 : 1 < w := lt_of_le_of_ne hw0 (by intro h; rw [← h,mul_one] at hw; omega)
  have hb : (U*w)^2*V ≤ 4*Q := by
    have hx : (U*(w-1))^2*V < Q :=
      lt_of_not_ge (Nat.find_min hex (show w-1 < w by omega))
    calc
      _ ≤ (U*(2*(w-1)))^2*V := by gcongr; omega
      _ = 4*((U*(w-1))^2*V) := by ring
      _ ≤ _ := by gcongr
  refine ⟨w,hw0,?_,hw,hb⟩
  have hl : (U*w)^2 ≤ Q^2 := by
    refine (Nat.le_mul_of_pos_right _ hV).trans (hb.trans ?_)
    rw [sq]
    exact Nat.mul_le_mul_right _ hQV
  nlinarith

theorem tall_energy (ε : ℝ) (hε : 0 < ε) :
  ∃ K : ℝ, 0 < K ∧ ∀ {Q V U : ℕ} {B:ℝ},
    1 ≤ V → 256 * V ≤ Q → 256 ≤ U → 1 ≤ B → B ≤ Q →
    U^2 * V < Q →
    (∑ r ∈ rows U, (dot r (seed ((Q:ℝ)^2/B) (fc ((Q:ℝ)/(4*V))) β₀)
      (seed ((Q:ℝ)^2/B) (fc ((Q:ℝ)/(4*V))) β₀)).re) ≤
    K * (Q:ℝ)^ε * ((Q:ℝ)*V/B) * (Q * ((Q:ℝ)/((U:ℝ)^2*V))) := by
  obtain ⟨C,hC,hc⟩ := regular_energy (ε/2) (by positivity)
  obtain ⟨M,hM,hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow (ε/4) (by positivity)
  refine ⟨20*M*C,by positivity,?_⟩
  intro Q V U B hV hQV hU hB hBQ hx
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hQ : 0 < (Q:ℝ) := hb.trans_le hBQ
  obtain ⟨w,hw,hwv,hqw,hwp⟩ := raise_level (by omega : 0 < U) hV hx (by omega)
  have hv : (1:ℝ) ≤ V := by exact_mod_cast hV
  have hm : 32 ≤ (Q:ℝ)/(4*V) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 4*V)).mpr
    linarith only [show (256:ℝ)*V ≤ Q by exact_mod_cast hQV,hv]
  have ht : 1 ≤ (Q:ℝ)^2/B := by
    rw [le_div_iff₀ hb]
    nlinarith only [hB,hBQ]
  have hh := chart_fc hm ht β₀_good
  have hs := hc hV hQV (Nat.mul_pos (by omega : 0 < U) hw) hwv hqw hB hBQ
  refine (rows_projective hh hw).trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
  have hi : ((U:ℝ)*w)^2*V ≤ 4*Q := by exact_mod_cast hwp
  have hr : (w:ℝ)^2 ≤ 4*((Q:ℝ)/((U:ℝ)^2*V)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (U:ℝ)^2*V)]
    linarith only [hi]
  have hl : ((U:ℝ)*w)^2 + Q ≤ 5*Q := by
    linarith only [hi,le_mul_of_one_le_right (sq_nonneg ((U:ℝ)*w)) hv]
  have hl' : ((U:ℝ)*w)^2 + (Q:ℝ)/Real.sqrt B ≤ 5*Q :=
    (add_le_add le_rfl (div_le_self (by positivity) (Real.one_le_sqrt.mpr hB))).trans hl
  have hwq : w ≤ Q := (Nat.le_mul_of_pos_left w (show 0 < U by omega)).trans
    hwv
  have htau : ((w^2).divisors.card:ℝ) ≤ M*(Q:ℝ)^(ε/2) := by
    refine (hτ (w^2) (pow_pos hw _)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Nat.cast_pow,←Real.rpow_natCast_mul (by positivity),show ((2:ℕ):ℝ)*(ε/4) = ε/2 by
      push_cast; ring]
    gcongr
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul]
  calc
    _ ≤ (4*((Q:ℝ)/((U:ℝ)^2*V)) * (M*(Q:ℝ)^(ε/2))) *
        (C * (Q:ℝ)^(ε/2) * ((Q:ℝ)*V/B) * (5*Q)) := by gcongr
    _ = _ := by
      have he : (Q:ℝ)^ε = ((Q:ℝ)^(ε/2))^2 := by
        rw [sq,←Real.rpow_add hQ,add_halves]
      rw [he]
      ring


end
end Linnik2.Skew.Prefix

end

/- OnyxSecond -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open Linnik2.Skew.UnitHeight
variable {r : ℕ}

def reach (Q U V B : ℝ) := max (Q/Real.sqrt B) (Q * (Q/(U^2*V)))

theorem second_cost (ε : ℝ) (hε : 0 < ε) :
  ∃ K : ℝ, 0 < K ∧ ∀ {Q V U : ℕ} {B:ℝ},
    1 ≤ V → 256 * V ≤ Q → 256 ≤ U → U ≤ V → 1 ≤ B → B ≤ Q →
    (∑ r ∈ rows U, (dot r (seed ((Q:ℝ)^2/B) (fc ((Q:ℝ)/(4*V))) β₀)
      (seed ((Q:ℝ)^2/B) (fc ((Q:ℝ)/(4*V))) β₀)).re) ≤
    K * (Q:ℝ)^ε * ((Q:ℝ)*V/B) * ((U:ℝ)^2 + reach Q U V B) := by
  obtain ⟨C,hC,hc⟩ := regular_energy ε hε
  obtain ⟨D,hD,hd⟩ := tall_energy ε hε
  refine ⟨max C D,lt_max_of_lt_left hC,?_⟩
  intro Q V U B hV hQV hU hUV hB hBQ
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hQ : 0 < (Q:ℝ) := hb.trans_le hBQ
  unfold reach
  rcases le_or_gt Q (U^2*V) with h|h
  · refine (hc hV hQV (by omega : 1 ≤ U) (by omega) h hB hBQ).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity)) (by positivity))
      (add_le_add le_rfl (le_max_left ..)) (by positivity) (by positivity)
  · refine (hd hV hQV hU hB hBQ h).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity)) (by positivity))
      ((le_max_right ..).trans (le_add_of_nonneg_left (by positivity))) (by positivity)
      (by positivity)


end
end Linnik2.Skew.Prefix

end

/- OnyxMean -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open Linnik2.Skew.UnitHeight
variable {r : ℕ}

-- Adapted from BlueLinnikSubpowerTripleVariance/EnergyRange. Keep the factor V at the pole.
private def region : Set ((ℝ × ℝ) × ℝ) :=
  (Set.Icc (1 / 8 : ℝ) 8 ×ˢ Set.Icc (1 / 8 : ℝ) 8) ×ˢ Set.Icc (-1000 : ℝ) 1000

private def frame (v : ℝ) (t : (ℝ × ℝ) × ℝ) : ℂ :=
  β₀ (t.1.1, t.2) * conj (β₀ (t.1.2, t.2 - v / (t.1.1 * t.1.2)))

private theorem frame_support {v : ℝ} {t : (ℝ × ℝ) × ℝ} (h : frame v t ≠ 0) : t ∈ region := by
  have h1 := β₀_good.support (t.1.1,t.2) (left_ne_zero_of_mul h)
  have h2 := β₀_good.support (t.1.2,t.2-v/(t.1.1*t.1.2)) (fun he => h (by
    unfold frame
    rw [he, map_zero, mul_zero]))
  exact ⟨⟨⟨h1.1, h1.2.1⟩, h2.1, h2.2.1⟩, abs_le.mp h1.2.2⟩

private theorem frame_bound (v : ℝ) (t : (ℝ × ℝ) × ℝ) : ‖frame v t‖ ≤ 1 := by
  rw [frame, norm_mul, RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (β₀_good.bound _)).trans (β₀_good.bound _)

private theorem mixed_mean {r : ℕ} {M : ℝ} (hM : 16 ≤ M)
    {c : ℤ} (hc : c ≠ 0) (hr : r.Coprime c.natAbs) (v D : ℝ)
    (s : Finset ℤ) (b : ℤ → ℂ) :
    ‖∑ d ∈ units c.natAbs,
      (Dwork.Tau.Mean.Geom.mixed β₀ β₀ (trig s b) (gc M) v (crossX r D c d) (crossY D c d) -
       Dwork.Tau.Mean.Geom.mixed β₀ β₀ (trig s b) (fc M) v (crossX r D c d) (crossY D c d))‖ ≤
      ((∑ n ∈ s, ‖b n‖ * (c.natAbs.gcd n.natAbs : ℝ)) * (8/M)) * volume.real region := by
  let Φ (d : ℕ) (ξ : ℝ → ℂ) :=
    mixedFn β₀ β₀ (trig s b) ξ v (crossX r D c d) (crossY D c d)
  have hi (d : ℕ) (ξ : ℝ → ℂ) (hξ : Measurable ξ) (h : ∀ x, ‖ξ x‖ ≤ 2) :
      Integrable (Φ d ξ) := by
    apply mixed_integrable β₀_good β₀_good (trig_continuous s b).measurable hξ
    · exact ⟨max (∑ n ∈ s, ‖b n‖) 2, fun x =>
        ⟨(trig_bound s b x).trans (le_max_left _ _), (h x).trans (le_max_right _ _)⟩⟩
    · unfold Function.uncurry crossX
      fun_prop
    · unfold Function.uncurry crossY
      fun_prop
  have hf (d : ℕ) : Integrable (Φ d (fc M)) := by
    refine hi d _ (Complex.continuous_ofReal.measurable.comp (f_measurable M)) (fun x => ?_)
    rw [fc, Complex.norm_real, Real.norm_eq_abs]
    exact f_bound hM x
  have hg (d : ℕ) : Integrable (Φ d (gc M)) := by
    refine hi d _ (Complex.continuous_ofReal.measurable.comp
      ((f_measurable M).add measurable_const)) (fun x => ?_)
    rw [gc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (g_nonneg _ _)]
    exact (g_le_one _ _).trans (by norm_num)
  let W (t : (ℝ × ℝ) × ℝ) := ∑ d ∈ units c.natAbs, (Φ d (gc M) t - Φ d (fc M) t)
  have he : (∑ d ∈ units c.natAbs,
      (Dwork.Tau.Mean.Geom.mixed β₀ β₀ (trig s b) (gc M) v (crossX r D c d) (crossY D c d) -
       Dwork.Tau.Mean.Geom.mixed β₀ β₀ (trig s b) (fc M) v (crossX r D c d) (crossY D c d))) = ∫ t, W t := by
    dsimp only [W]
    rw [integral_finsetSum (f := fun d t => Φ d (gc M) t - Φ d (fc M) t) _
      (fun d _ => (hg d).sub (hf d))]
    refine sum_congr rfl fun d _ => ?_
    exact (congrArg₂ (· - ·) (mixed_eq_integral (hg d)) (mixed_eq_integral (hf d))).trans
      (integral_sub (hg d) (hf d)).symm
  have hw (t : (ℝ × ℝ) × ℝ) :
      W t = frame v t * ((∑ d ∈ units c.natAbs,
        trig s b (crossX r D c d t.1.1 t.1.2)) * ((8 / M : ℝ) : ℂ)) := by
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    dsimp only [Φ, mixedFn, frame, gc, fc, g]
    rw [Complex.ofReal_add, map_add, Complex.conj_ofReal, ← mul_sub, ← mul_sub, add_sub_cancel_left,
      Complex.conj_ofReal]
  have hs : ∀ t ∉ region, W t = 0 := by
    intro t ht
    rw [hw, not_ne_iff.mp (mt frame_support ht), zero_mul]
  have hcp : IsCompact region := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hp : 0 < M := by linarith
  rw [he, ← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  refine norm_setIntegral_le_of_norm_le_const hcp.measure_lt_top (fun t _ => ?_)
  rw [hw, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (frame_bound _ _)).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (CrossRam.trig_sum hc hr s b D _ _) (by positivity)

private def ramWeight (r : ℕ) (Q : ℝ) (n : ℤ) : ℝ :=
  ∑ c ∈ crossMods r Q, (c.natAbs.gcd n.natAbs : ℝ) / |(c:ℝ)|

private theorem mean_row {r : ℕ} {Q V : ℝ} (hV : 1 ≤ V) (hQ : 256 * V ≤ Q)
    (B : ℝ) (s : Finset ℤ) (b : ℤ → ℂ) :
    ‖scaledCross r Q B (trig s b) (gc (Q/(4*V))) -
      scaledCross r Q B (trig s b) (fc (Q/(4*V)))‖ ≤
      32 * V * volume.real region * ∑ n ∈ s, ‖b n‖ * ramWeight r Q n := by
  have hv : 0 < V := by linarith
  have hq : 0 < Q := by linarith
  have hm : 16 ≤ Q/(4*V) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [scaledCross, scaledCross, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  unfold ramWeight
  simp_rw [mul_sum]
  rw [sum_comm (s := s)]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨hc₀,hr⟩ := (mem_filter.mp hc).2
  rw [← mul_sum, ← mul_sum, ← mul_sub, ← sum_sub_distrib, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mixed_mean hm hc₀ hr _ _ s b) (by positivity)).trans_eq ?_
  rw [sum_mul, sum_mul, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have hc' : 0 < |(c:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hc₀)
  field_simp
  ring

private theorem ramWeight_zero (r : ℕ) {Q : ℝ} (hq : 1 ≤ Q) :
    ramWeight r Q 0 ≤ 400001 * Q := by
  calc
    _ ≤ ∑ _ ∈ crossMods r Q, (1:ℝ) := by
      refine sum_le_sum fun c hc => ?_
      rw [Int.natAbs_zero, Nat.gcd_zero_right, ← Int.cast_natCast (R := ℝ) c.natAbs,
        Int.natCast_natAbs, Int.cast_abs]
      exact div_self_le_one _
    _ ≤ ((Icc (-⌊200000*Q⌋₊ : ℤ) ⌊200000*Q⌋₊).card : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_filter_le _ _
    _ ≤ _ := by
      rw [Int.card_Icc, show ((⌊200000*Q⌋₊ : ℤ) + 1 - -⌊200000*Q⌋₊).toNat =
        2 * ⌊200000*Q⌋₊ + 1 by omega]
      push_cast
      linarith [Nat.floor_le (by linarith : 0 ≤ 200000*Q)]

private theorem row_weights (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {X Q U H : ℕ} {a : ℤ}, 1 ≤ Q → Q ≤ X →
      H ≤ U → U ≤ X → a.natAbs ≤ X → ∀ (r : ℕ) (b : ℤ → ℂ),
        (∑ n ∈ insert 0 (ns a U H), ‖b n‖ * ramWeight r Q n) ≤
          K * ((X:ℝ)^δ)^4 * ((Q:ℝ)*‖b 0‖ + ∑ n ∈ ns a U H, ‖b n‖) := by
  obtain ⟨D,hD,hd⟩ := CrossRam.sum_bound δ hδ
  let K := max 400001 D
  have hK : (400001:ℝ) ≤ K := le_max_left _ _
  have hK' : 0 < K := by linarith
  refine ⟨K, hK', ?_⟩
  intro X Q U H a hQ hQX hHU hUX haX r b
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hQ.trans hQX
  have hcost : 400001 ≤ K * ((X:ℝ)^δ)^4 :=
    hK.trans (le_mul_of_one_le_right hK'.le (one_le_pow₀ (Real.one_le_rpow hx hδ.le)))
  rw [sum_insert (by exact notMem_erase _ _ : (0:ℤ) ∉ ns a U H), mul_add, mul_sum]
  refine add_le_add ?_ (sum_le_sum fun n hn => ?_)
  · refine (mul_le_mul_of_nonneg_left (ramWeight_zero r hq) (norm_nonneg _)).trans ?_
    rw [mul_comm ‖b 0‖, mul_assoc]
    exact mul_le_mul_of_nonneg_right hcost (by positivity)
  · have h : |n| ≤ ((a.natAbs * U * H : ℕ) : ℤ) :=
      abs_le.mpr (mem_Icc.mp (mem_erase.mp hn).2)
    have h' : |(n:ℝ)| ≤ (X:ℝ)^3 := by
      have hi : |(n:ℝ)| ≤ (a.natAbs:ℝ) * U * H := by
        simpa using (Int.cast_le (R := ℝ)).mpr h
      rw [show (X:ℝ)^3 = (X:ℝ)*X*X by ring]
      exact hi.trans (by gcongr; exact hHU.trans hUX)
    rw [mul_comm ‖b n‖]
    refine mul_le_mul_of_nonneg_right ((hd r hq n (mem_erase.mp hn).1).trans ?_) (norm_nonneg _)
    calc
      _ ≤ K * (X:ℝ)^δ * ((X:ℝ)^3)^δ := by
        have hD' : D ≤ K := le_max_right _ _
        gcongr
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by positivity), mul_comm ((3:ℕ):ℝ) δ,
          Real.rpow_mul_natCast (by positivity)]
        ring

private theorem cost_total {V Q H U E Z K A : ℝ}
    (hv : 0 ≤ V) (hq : V ≤ Q) (hh : 0 ≤ H) (hu : 0 ≤ U) (_he : 0 ≤ E) (hk : 0 ≤ K) :
    32 * V * E * (K * Z^4) *
      (Q * (2 * (A * Z^2)^2 * H * U) + 2 * (A * Z^2)^2 * H^2 * U^2) ≤
        64 * (E + 1) * K * A^2 * Z^8 * (V * H^2 * U^2 + Q * V * H * U) := by
  have hq' := hv.trans hq
  calc
    _ = 64 * E * K * A^2 * Z^8 * (V * H^2 * U^2 + Q * V * H * U) := by ring
    _ ≤ _ := by
      gcongr
      · linarith

theorem mean_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {X Q V H U : ℕ} {B : ℝ} {a : ℤ},
      3 ≤ X → Q ≤ X → 1 ≤ V → 256*V ≤ Q → 1 ≤ H → H ≤ U → U ≤ V →
      1 ≤ B → B ≤ Q → a ≠ 0 → a.natAbs ≤ X →
      ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) →
      (∑ r ∈ rows U,
        ‖scaledCross r Q B (fullTrig a U H α r) (gc ((Q:ℝ)/(4*V))) -
          scaledCross r Q B (fullTrig a U H α r) (fc ((Q:ℝ)/(4*V)))‖) ≤
        K * (X:ℝ)^ε * ((V:ℝ)*(H:ℝ)^2*(U:ℝ)^2 + (Q:ℝ)*V*H*U) := by
  let δ := ε / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K,hK,hk⟩ := row_weights δ hδ
  obtain ⟨A,hA,ha⟩ := InverseCompletion.farey_divisors_card_le_rpow δ hδ
  let E := volume.real region
  have hE : 0 ≤ E := measureReal_nonneg
  refine ⟨64 * (E + 1) * K * A^2, by positivity, ?_⟩
  intro X Q V H U B a hX hQX hV hQV hH hHU hUV _ _ ha₀ haX α hα
  have hQ : 1 ≤ Q := by omega
  have hU := hH.trans hHU
  have hUX : U ≤ X := by omega
  have hq : (V:ℝ) ≤ Q := by exact_mod_cast (show V ≤ Q by omega)
  have hv : (1:ℝ) ≤ V := by exact_mod_cast hV
  have hvq : 256 * (V:ℝ) ≤ Q := by exact_mod_cast hQV
  let Z := (X:ℝ)^δ
  have hz : 1 ≤ Z := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) hδ.le
  have hz8 : (X:ℝ)^ε = Z^8 := by
    unfold Z
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    dsimp only [δ]
    push_cast
    ring
  have hdiv (n : ℕ) (hn : 1 ≤ n) (hnu : n ≤ U^2) : (n.divisors.card:ℝ) ≤ A * Z^2 := by
    have hn' : (n:ℝ) ≤ (X:ℝ)^2 := by exact_mod_cast hnu.trans (Nat.pow_le_pow_left hUX _)
    refine (ha n hn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (Real.rpow_le_rpow (by positivity) hn' hδ.le).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm ((2:ℕ):ℝ) δ,
      Real.rpow_mul_natCast (by positivity)]
  have hD := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (n := 2) hz)
  obtain ⟨hzero,_,hall⟩ := Collisions.moments ha₀ hU hHU hα hD hdiv (ns a U H)
  rw [hz8]
  refine le_trans ?_ (cost_total (H := (H:ℝ)) (U := (U:ℝ)) (Z := Z) (A := A)
    (by positivity) hq (by positivity) (by positivity) hE hK.le)
  let L := 32 * (V:ℝ) * E
  calc
    _ ≤ ∑ r ∈ rows U, L * (K * Z^4) *
        ((Q:ℝ) * ‖cSum a U H α r 0‖ + ∑ n ∈ ns a U H, ‖cSum a U H α r n‖) := by
      refine sum_le_sum fun r _ => ?_
      rw [mul_assoc L]
      exact (mean_row (r := r) hv hvq B (insert 0 (ns a U H)) (cSum a U H α r)).trans
        (mul_le_mul_of_nonneg_left (hk hQ hQX hHU hUX haX r (cSum a U H α r))
          (show 0 ≤ L by unfold L; positivity))
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hzero
        (by positivity)) hall) (by unfold L; positivity)


end
end Linnik2.Skew.Prefix

end

/- OnyxPair -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open Linnik2.Skew.UnitHeight
variable {r : ℕ}

/- The Fricke pairing and pole term are from
BlueLinnikSubpowerTripleVariance.EnergyRange. Both self-energies have changed. -/
theorem pair_sq {Q B M : ℝ} {U : ℕ} (hQ : 0 < Q) (hB : 0 < B)
    (hM : 32 ≤ M) (hU : 256 ≤ U^2) (s : Finset ℤ) (b : ℕ → ℤ → ℂ) :
    let F := fun r : ℕ => seed (r * B) (trig s (b r)) β₀
    let G := seed (Q^2/B) (fc M) β₀
    0 ≤ (∑ r ∈ rows U, (dot r G G).re) ∧
    (∑ r ∈ rows U, ‖scaledCross r Q B (trig s (b r)) (fc M)‖)^2 ≤
      (∑ r ∈ rows U, (dot r (F r) (F r)).re) * ∑ r ∈ rows U, (dot r G G).re := by
  have hf : Measurable (fc M) := Complex.measurable_ofReal.comp (f_measurable M)
  have hb (x : ℝ) : ‖fc M x‖ ≤ 2 := by
    rw [fc, Complex.norm_real, Real.norm_eq_abs]
    exact f_bound (by linarith) x
  have hp : Function.Periodic (fc M) 1 := fun x => congrArg Complex.ofReal (f_periodic M x)
  have hG := chartTest_seed (T := Q^2/B) (by positivity) β₀_good hf ⟨2,hb⟩
  have hF (r : ℕ) (hr : r ∈ rows U) :
      ChartTest (seed (r*B) (trig s (b r)) β₀) := by
    have hr₀ := (mem_Icc.mp (mem_filter.mp hr).1).1
    exact chartTest_seed (by positivity) β₀_good (trig_continuous _ _).measurable ⟨_,trig_bound _ _⟩
  refine ⟨sum_nonneg fun r _ => dot_nonneg r hG,
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun r hr => dot_nonneg r (hF r hr))
      (fun r _ => dot_nonneg r hG) ?_⟩
  intro r hr
  have h₂ : 2 ≤ r := by have := (mem_filter.mp hr).2; omega
  have hI : ∃ K : ℝ, ∀ x, ‖trig s (b r) x‖ ≤ K ∧ ‖fc M x‖ ≤ K :=
    ⟨max (∑ n ∈ s, ‖b r n‖) 2, fun x => ⟨(trig_bound s (b r) x).trans (le_max_left _ _),
      (hb x).trans (le_max_right _ _)⟩⟩
  rw [← scaled_fricke h₂ hQ hB (trig_continuous _ _).measurable hf hI (trig_periodic _ _) hp]
  exact fricke_norm_dot_sq_le r (hF r hr) hG

theorem pole_cost {E A Q U V H z : ℝ}
    (hE : 0 < E) (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hU : 0 ≤ U)
    (hV : 0 ≤ V) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (h₁ : H^2 ≤ z^2 * Q) (h₂ : H ≤ z*U) :
    E*A*(V*H^2*U^2 + Q*V*H*U) ≤ 2*E*A*z*Q*V*U^2 := by
  have ht := h₁.trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one hz hz' (by decide : 2 ≠ 0)) hQ)
  calc
    _ ≤ E*A*(V*(z*Q)*U^2 + Q*V*(z*U)*U) := by gcongr
    _ = _ := by ring


end
end Linnik2.Skew.Prefix

end

/- OnyxBlock -/
section
namespace Linnik2.Skew.Prefix
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

open Linnik2.Skew.UnitHeight
variable {r : ℕ}

theorem block_smooth (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Q V H U : ℕ} {B z : ℝ} {a : ℤ},
      3 ≤ X → Q ≤ X → 1 ≤ V → 256*V ≤ Q → 1 ≤ H → H ≤ U → U ≤ V →
      256 ≤ U → B = (H:ℝ) → a ≠ 0 → a.natAbs ≤ X →
      0 ≤ z → z ≤ 1 → (H:ℝ)^2 ≤ z^2*Q →
      (a.natAbs:ℝ)^8*(H:ℝ)^2*(U:ℝ)^2 ≤ z^2*Q*V →
      (a.natAbs:ℝ)^8*(H:ℝ)^2 * reach Q U V B ≤ z^2*Q*V →
      (H:ℝ) ≤ z*U →
      ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) → Gentle H U 9 α →
        blockIntegral a Q V H U B α ≤ C * (X:ℝ)^ε * z * Q * V * (U:ℝ)^2 := by
  obtain ⟨C,hC,hf⟩ := first_energy ε hε
  obtain ⟨D,hD,hg⟩ := second_cost ε hε
  obtain ⟨E,hE,he⟩ := mean_energy ε hε
  refine ⟨2*E + Real.sqrt (2*C*D), by positivity, ?_⟩
  intro X Q V H U B z a hX hQX hV hQV hH hHU hUV hQU hBH ha haX hz hz' hz₁ hz₂ hz₄ hz₃ α hα hα'
  have hB : 1 ≤ B := by rw [hBH]; exact_mod_cast hH
  have hHU' : H ≤ U := hHU
  have hU := hH.trans hHU'
  have hUQ : U ≤ Q := by omega
  have hQ : 0 < Q := by omega
  have hQ' : 0 < (Q:ℝ) := by positivity
  have hB' : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hBQ : B ≤ (Q:ℝ) := by rw [hBH]; exact_mod_cast hHU.trans hUQ
  have hU₂ : 256 ≤ U^2 := hQU.trans (Nat.le_self_pow (by decide : 2 ≠ 0) U)
  let M := (Q:ℝ)/(4*V)
  have hM : 32 ≤ M := by
    apply (le_div_iff₀ (by positivity : 0 < (4:ℝ)*V)).mpr
    linarith only [show (256:ℝ)*V ≤ Q by exact_mod_cast hQV, Nat.cast_nonneg (α := ℝ) V]
  let P := fun r => scaledCross r Q B (fullTrig a U H α r) (gc M)
  let R := fun r => scaledCross r Q B (fullTrig a U H α r) (fc M)
  have h₁ := hf hX (hUQ.trans hQX) hH hHU hB hBH ha α hα hα'
  have h₂ := hg hV hQV hQU hUV hB hBQ
  have h₃ := he hX hQX hV hQV hH hHU' hUV hB hBQ ha haX α hα
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg Q) (by exact_mod_cast hQX : (Q:ℝ) ≤ X) hε.le
  obtain ⟨hpos,hcross⟩ := pair_sq hQ' hB' hM hU₂ (insert 0 (ns a U H)) (cSum a U H α)
  have hc : (∑ r ∈ rows U, ‖R r‖) ≤
      Real.sqrt (2*C*D)*(X:ℝ)^ε*z*Q*V*(U:ℝ)^2 := by
    have hP : 0 ≤ (a.natAbs:ℝ)^8*(H:ℝ)^2 := by positivity
    have hW : 0 ≤ reach Q U V B := le_max_of_le_left (by positivity)
    exact cross_cost (A:=(X:ℝ)^ε) hC hD (by positivity) hB' hQ'.le (by positivity)
      hz hP hz₄ hz₂ (h₁.trans_eq (by ring)) (h₂.trans (by gcongr)) hpos hcross
  have hd : (∑ r ∈ rows U, ‖P r - R r‖) ≤
      2*E*(X:ℝ)^ε*z*Q*V*(U:ℝ)^2 :=
    h₃.trans (pole_cost hE (by positivity) hQ'.le (by positivity)
      (by positivity) hz hz' hz₁ hz₃)
  calc
    _ ≤ ∑ r ∈ rows U, (P r).re := mixed_lower a hV hQV hU hB hBQ α
    _ ≤ ∑ r ∈ rows U, (‖P r - R r‖ + ‖R r‖) := by
      refine sum_le_sum fun r _ => (Complex.re_le_norm _).trans ?_
      exact norm_le_norm_sub_add _ _
    _ ≤ _ := by rw [sum_add_distrib]; exact (add_le_add hd hc).trans_eq (by ring)


end
end Linnik2.Skew.Prefix

end

/- PearlMax -/
section
namespace Linnik2.Skew.Prefix.Shift
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- Restricted compactness argument for BlueLinnikSubpowerTripleVariance/EnergyRange.
lemma closed_gentle (H U : ℕ) (C : ℝ) :
    IsClosed {α | Gentle H U C α} := by
  unfold Gentle Mild
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_iInter fun k =>
    isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

theorem exists_maximal (a : ℤ) (Q V H U : ℕ) :
    ∃ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) ∧ Gentle H U 1 α ∧
      ∀ β : ℕ → ℕ → ℂ, (∀ k l, ‖β k l‖ ≤ 1) → Gentle H U 1 β →
        energy a Q V H U β ≤ energy a Q V H U α := by
  let s := {α : ℕ → ℕ → ℂ | ∀ k l, ‖α k l‖ ≤ 1}
  have hc : IsCompact s := by
    have h : IsCompact {z : ℂ | ‖z‖ ≤ 1} := by
      simpa [Metric.closedBall] using isCompact_closedBall (0:ℂ) 1
    exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => h
  have hs : (s ∩ {α | Gentle H U 1 α}).Nonempty :=
    ⟨fun _ _ => 0,by intro k l; simp,by intro l _ k _; simp⟩
  have he : Continuous (energy a Q V H U) := by unfold energy; fun_prop
  obtain ⟨α,⟨hα,hα'⟩,ha⟩ :=
    (hc.inter_right (closed_gentle H U 1)).exists_isMaxOn hs he.continuousOn
  exact ⟨α,hα,hα',fun _ h h' => ha ⟨h,h'⟩⟩


end
end Linnik2.Skew.Prefix.Shift

end

/- PearlAngle -/
section
namespace Linnik2.Skew.Prefix.Shift
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

-- The compensating turn and the residue are from EnergyRange.
def turn (a : ℤ) (B : ℝ) (α : ℕ → ℕ → ℂ) (k l : ℕ) : ℂ :=
  α k l * expo ((a:ℝ)*k*(1/B)/l)

def residue (a : ℤ) (H U : ℕ) (B : ℝ) (α : ℕ → ℕ → ℂ) (t : ℝ)
    (k l : ℕ) : ℂ :=
  if k ≤ H ∧ U/2 < l then
    4 * (α k l * (1 - expo ((a:ℝ)*k*((1-t)/B)/l)))
  else 0


def slope (a : ℤ) (l : ℕ) (B t : ℝ) := (a:ℝ)*(t/B)/l

lemma slope_le (hB : 0 < B) (ha : 2*(a.natAbs:ℝ)*H ≤ B*U) (hl : U/2 < l) (t : ℝ) :
    |slope a l B t| * H ≤ |t| := by
  have h₀ : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hu : (U:ℝ) ≤ 2*l := by exact_mod_cast (show U ≤ 2*l by omega)
  have he : (a.natAbs:ℝ)*H ≤ B*l := by
    linarith only [ha,mul_le_mul_of_nonneg_left hu hB.le]
  have habs : |(a:ℝ)| = (a.natAbs:ℝ) := by
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  rw [slope,abs_div,abs_mul,abs_div,abs_of_pos hB,abs_of_pos h₀,habs,←mul_div_assoc,
    div_right_comm,div_mul_eq_mul_div,div_mul_eq_mul_div]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he (abs_nonneg t)]

lemma turn_gentle (hB : 0 < B) (ha : 2*(a.natAbs:ℝ)*H ≤ B*U)
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hm : Gentle H U 1 α) :
    Gentle H U 9 (turn a B α) := by
  intro l hl
  have ht := slope_le hB ha hl 1
  rw [abs_one] at ht
  have e : (fun k => turn a B α k l) = spin (fun k => α k l) (slope a l B 1) := by
    funext k
    dsimp only [turn,spin,slope]
    congr 2
    ring
  rw [e]
  convert (hm l hl).spin_twist (fun k => hα k l) ht using 1
  norm_num


end
end Linnik2.Skew.Prefix.Shift

end

/- PearlDefect -/
section
namespace Linnik2.Skew.Prefix.Shift
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

def defect (f : ℕ → ℂ) (t : ℝ) (k : ℕ) := 4*(f k*(1-expo (k*t)))

lemma tilt_tiny (ht : |t| * H ≤ 1/100) (hk : k ≤ H) :
    ‖1-expo (k*t)‖ ≤ 8*(1/100) := by
  refine (one_distance _).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k),mul_comm (k:ℝ)]
  exact mul_le_mul_of_nonneg_left (le_trans (by gcongr) ht) (by norm_num)

lemma defect_norm (hf : ∀ k, ‖f k‖ ≤ 1) (ht : |t| * H ≤ 1/100) (hk : k ≤ H) :
    ‖defect f t k‖ ≤ 1 := by
  rw [defect,norm_mul,norm_mul,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (hf k) (tilt_tiny ht hk)
    (norm_nonneg _) zero_le_one) (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)

lemma defect_mild (hf : ∀ k, ‖f k‖ ≤ 1) (hm : Mild H 1 f) (ht : |t| * H ≤ 1/100) :
    Mild H 1 (defect f t) := by
  intro k hk
  have he : defect f t (k+1) - defect f t k =
      4*((f (k+1)-f k)*(1-expo ((k+1:ℕ)*t))+f k*expo (k*t)*(1-expo t)) := by
    simp only [defect,Nat.cast_add,Nat.cast_one,add_mul,one_mul,expo_add]
    ring
  rw [he,norm_mul,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_add_le ..)
    (by norm_num : (0:ℝ) ≤ 4)) (Nat.cast_nonneg H)).trans ?_
  simp only [norm_mul,norm_expo,mul_one]
  rw [mul_assoc 4,add_mul,mul_right_comm ‖f (k+1)-f k‖,mul_assoc ‖f k‖]
  have hs := (mul_le_mul_of_nonneg_right (one_distance t) (Nat.cast_nonneg H)).trans
    (show 8*|t| * H ≤ 8*(1/100) by rw [mul_assoc]; gcongr)
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (hm k hk) (tilt_tiny ht hk) (norm_nonneg _) zero_le_one)
    (mul_le_mul (hf k) hs (by positivity) zero_le_one)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  norm_num


end
end Linnik2.Skew.Prefix.Shift

end

/- PearlResidual -/
section
namespace Linnik2.Skew.Prefix.Shift
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
variable {X m q d s n j l l' Q U V H k p b : ℕ} {a c i y z : ℤ} {B D C t u v δ ε : ℝ}
variable {α : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}

lemma residual (hB : 0 < B) (ha : 2*(a.natAbs:ℝ)*H ≤ B*U)
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hm : Gentle H U 1 α) (ht : t ∈ Set.Icc (1:ℝ) (101/100)) :
    (∀ k l, ‖residue a H U B α t k l‖ ≤ 1) ∧ Gentle H U 1 (residue a H U B α t) := by
  have ht' : |1-t| ≤ 1/100 := by
    rw [abs_le]
    constructor <;> linarith only [ht.1,ht.2]
  have hs (l : ℕ) (hl : U/2 < l) : |slope a l B (1-t)| * H ≤ 1/100 :=
    (slope_le hB ha hl (1-t)).trans ht'
  have he (k l : ℕ) (hk : k ≤ H) (hl : U/2 < l) :
      residue a H U B α t k l = defect (fun k => α k l) (slope a l B (1-t)) k := by
    rw [residue,ite_eq_left ⟨hk,hl⟩,defect,slope]
    rw [show (a:ℝ)*k*((1-t)/B)/l = k*((a:ℝ)*((1-t)/B)/l) by ring]
  constructor
  · intro k l
    by_cases h : k ≤ H ∧ U/2 < l
    · rw [he _ _ h.1 h.2]
      exact defect_norm (fun k => hα k l) (hs _ h.2) h.1
    rw [residue,ite_eq_right h,norm_zero]
    exact zero_le_one
  · intro l hl k hk
    dsimp only
    rw [he (k+1) _ hk hl,he k _ hk.le hl]
    exact defect_mild (fun k => hα k l) (hm l hl) (hs _ hl) k hk


end
end Linnik2.Skew.Prefix.Shift

end
