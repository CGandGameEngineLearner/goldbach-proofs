import Conjectures.TriangleLogSaving.Eg05.Spectrum

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M W k j L K : ℕ} [NeZero L] {U : Box} {a : Core} {x y : Seed}
  {J : Finset ℕ} {f g : Mark} {C : ℝ}

def Link (L k j : ℕ) (p : Seed × Seed) :=
  (((labelX k p.1 - labelX j p.2:ℤ) : ZMod L) = 0 ∧
   ((labelY k p.1 - labelY j p.2:ℤ) : ZMod L) = 0)

def stack (U : Box) (J : Finset ℕ) (L : ℕ) (f g : Mark) :=
  ∑ k ∈ J, ∑ j ∈ J, ∑ p ∈ clash (U.eligible k) (U.eligible j),
    if Link L k j p then f k p.1 * g j p.2 * shared p else 0

lemma kernel_all (x : ℤ) :
    kernel (univ : Finset (ZMod L)) x = if (x:ZMod L) = 0 then 1 else 0 := by
  simpa only [kernel,Fintype.expect_eq_sum_div_card,ZMod.card] using (avg_wave (L:=L) x)

lemma dot_all (U : Box) (J : Finset ℕ) (L : ℕ) [NeZero L] (f g : Mark) :
    dot U J (univ : Finset (Tone L)) f g = (stack U J L f g : ℂ) := by
  have hu : (univ : Finset (Tone L)) = (univ : Finset (ZMod L)) ×ˢ univ := by simp
  rw [hu,dot_expand]
  simp only [stack,Complex.ofReal_sum,entry,kernel_all,Link]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_congr rfl fun p _ => ?_
  by_cases hx : ((labelX k p.1 - labelX j p.2:ℤ) : ZMod L) = 0 <;>
    by_cases hy : ((labelY k p.1 - labelY j p.2:ℤ) : ZMod L) = 0 <;>
    simp only [hx,hy,and_false,and_true,ite_true,ite_false,mul_one,mul_zero,
      Complex.ofReal_zero,Complex.ofReal_mul]

structure Bounded (U : Box) (J : Finset ℕ) (f : Mark) (C : ℝ) : Prop where
  pos : 0 ≤ C
  nonneg : ∀ k ∈ J, ∀ x ∈ U.eligible k, 0 ≤ f k x
  upper : ∀ k ∈ J, ∀ x ∈ U.eligible k, f k x ≤ C

lemma Bounded.stack_le (h : Bounded U J f C) (L : ℕ) :
    stack U J L f f ≤ C^2 * stack U J L plain plain := by
  simp only [stack,mul_sum,plain,one_mul]
  refine sum_le_sum fun k hk => sum_le_sum fun j hj => sum_le_sum fun p hp => ?_
  obtain ⟨⟨hx,hy⟩,_⟩ := mem_clash.mp hp
  split
  · rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (h.upper k hk _ hx) (h.upper j hj _ hy)
      (h.nonneg j hj _ hy) h.pos) (shared_nonneg _)
  · rw [mul_zero]

lemma Bounded.power_le (h : Bounded U J f C) (L : ℕ) [NeZero L] :
    power U J (univ : Finset (Tone L)) f ≤ C^2 * power U J (univ : Finset (Tone L)) plain := by
  have he (g : Mark) : power U J (univ : Finset (Tone L)) g = stack U J L g g :=
    Complex.ofReal_injective ((dot_eq _ _ _ _).symm.trans (dot_all _ _ _ _ _))
  rw [he,he]
  exact h.stack_le _

lemma Bounded.balance (h : Bounded U J f C) (D : Finset (Tone L)) {R : ℝ} (hr : 0 < R) :
    R * stack U J L f plain ≤
      (1 + C^2) * power U J D plain + R^2 * power U J D f +
      (C^2 + R^2) * power U J (univ \ D) plain := by
  have ha := dot_young U J D f plain hr
  have hb := dot_young U J (univ \ D) f plain (inv_pos.mpr hr)
  have hc := h.power_le L
  have hh : stack U J L f plain ≤ ‖dot U J D f plain‖ + ‖dot U J (univ \ D) f plain‖ := by
    have he : dot U J D f plain + dot U J (univ \ D) f plain =
        (stack U J L f plain : ℂ) := by rw [dot_diff,add_sub_cancel,dot_all]
    refine le_trans ?_ (norm_add_le _ _)
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  have hd := mul_le_mul_of_nonneg_left (hh.trans (add_le_add ha hb)) hr.le
  have he : R*(R*power U J D f + power U J D plain/R +
      (R⁻¹*power U J (univ \ D) f + power U J (univ \ D) plain / R⁻¹)) =
      R^2*power U J D f + power U J D plain +
      (power U J (univ \ D) f + R^2*power U J (univ \ D) plain) := by
    field_simp
  rw [he] at hd
  have hf : power U J (univ \ D) f ≤ C^2 * (power U J D plain + power U J (univ \ D) plain) := by
    rw [power_diff,power_diff,add_sub_cancel]
    exact (sub_le_self _ (power_nonneg _ _ _ _)).trans hc
  linarith only [hd,hf]

theorem Ready.overlap (h : Ready U M W) (s : Scale M W) (r : Room M L)
    (m : Moduli J K W) (bf : Bounded U J f C) :
    height M^2 * stack U J L f plain ≤
      (1 + C^2) * power U J (mainTones M W L) plain +
      height M^4 * power U J (mainTones M W L) f +
      (C^2 + height M^4) * (36*(M:ℝ)^8*height M^14/K) := by
  have hb := bf.balance (mainTones M W L) (pow_pos (pos_height M) 2)
  rw [← pow_mul,show 2*2 = 4 by decide] at hb
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.off_power s r m) (by positivity)))

end EG05
end
