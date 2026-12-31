import Conjectures.TriangleLogSaving.Eg05.CutSum

open Finset OGPLongProof.High
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform

def deviation (M W : ℕ) := 18*(M:ℝ)^8*((W:ℝ)^100)⁻¹

variable {M W : ℕ} {V : Box} {f g j k : ℤ → ℝ}

lemma normFac_bound (h : Span M W) : normFac M ≤ 9*(M:ℝ)^3 := by
  have he : ((sym M).card:ℝ) ≤ 3*(M:ℝ) := by
    rw [sym_card]
    have := h.mpos
    exact_mod_cast (show 2*M+1 ≤ 3*M by omega)
  rw [normFac,segment_card]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity)) he
    (by positivity) (by positivity)).trans_eq (by ring)

lemma small_sum (h : Span M W) (hv : Fits V M)
    (hg : ∀ z, |g z| ≤ 1) (hj : ∀ z, |j z| ≤ 1) (hk : ∀ z, |k z| ≤ 1)
    (hf : (∑ u ∈ sym (M^3), oct M f u) ≤ (↑(8*M^3:ℕ):ℝ) * ((W:ℝ)^1000)⁻¹) :
    |quadSum V W f g j k| ≤ deviation M W := by
  rw [by_slices hv,abs_mul,abs_of_nonneg (show 0 ≤ normFac M by unfold normFac; positivity)]
  have hh : |∑ a ∈ Icc 1 M, ∑ c ∈ Icc 1 M, ∑ p ∈ shifts M, slice V M W f g j k a c p| ≤
      ∑ _a ∈ Icc 1 M, ∑ _c ∈ Icc 1 M, 2*(M:ℝ)^3*((W:ℝ)^100)⁻¹ :=
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ =>
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun c _ =>
        (abs_sum_le_sum_abs ..).trans (by_one_side h V hg hj hk hf a c)))
  simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at hh
  exact (mul_le_mul (normFac_bound h) hh (abs_nonneg _) (by positivity)).trans_eq
    (by unfold deviation; ring)

lemma cycle (V : Box) (W : ℕ) (f g j k : ℤ → ℝ) :
    quadSum V W f g j k = quadSum (twist V) W g j k f := by
  have he : V.points.image twist = (twist V).points := by
    ext y
    refine ⟨fun hy => ?_,fun hy => ?_⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact twist_mem.mpr hx
    · exact mem_image.mpr ⟨y.col.tr,twist_mem.mp hy,rfl⟩
  have hi : Function.Injective (twist (R:=ℕ)) :=
    Function.LeftInverse.injective (g:=fun y => y.col.tr) (fun _ => rfl)
  erw [quadSum,quadSum,←he,sum_image hi.injOn]
  refine sum_congr rfl fun x _ => ?_
  rw [twist_wt,show lift (twist x) = twist (lift x) from rfl]
  simp only [four,twist_P,twist_Q,twist_R,twist_S]
  ring

def Tame (f : ℤ → ℝ) := ∀ z, |f z| ≤ 1
def GoodPair (M W : ℕ) (f f' : ℤ → ℝ) :=
  Tame f ∧ Tame f' ∧ (∑ u ∈ sym (M^3), oct M (f-f') u) ≤
    (↑(8*M^3:ℕ):ℝ) * ((W:ℝ)^1000)⁻¹

variable {f' g' j' k' : ℤ → ℝ}

lemma GoodPair.next (a : GoodPair M W f f') (h : Span M W) (hv : Fits V M)
    (hg : Tame g) (hj : Tame j) (hk : Tame k) :
    quadSum (twist V) W g j k f' ≤ quadSum V W f g j k + deviation M W := by
  rw [← cycle]
  have h₁ := small_sum h hv hg hj hk a.2.2
  have h₂ : quadSum V W (f-f') g j k = quadSum V W f g j k - quadSum V W f' g j k := by
    rw [quadSum,quadSum,quadSum,←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by simp only [four,Pi.sub_apply]; ring
  rw [h₂] at h₁
  linarith only [(abs_le.mp h₁).1]

theorem replace_four (h : Span M W) (hv : Fits V M)
    (a : GoodPair M W f f') (b : GoodPair M W g g')
    (c : GoodPair M W j j') (d : GoodPair M W k k') :
    quadSum V W f' g' j' k' ≤ quadSum V W f g j k + 4*deviation M W := by
  have h₀ := a.next h hv b.1 c.1 d.1
  have h₁ := b.next h hv.next c.1 d.1 a.2.1
  have h₂ := c.next h hv.next.next d.1 a.2.1 b.2.1
  have h₃ := d.next h hv.next.next.next a.2.1 b.2.1 c.2.1
  rw [twist4] at h₃
  linarith only [h₀,h₁,h₂,h₃]

def rawSum (V : Box) (f g j k : ℤ → ℝ) :=
  ∑ x ∈ V.points, weight x * four f g j k (lift x)
def shrink (W : ℕ) (f : ℤ → ℝ) (z : ℤ) := f z / (W:ℝ)^5

lemma unshrink (W : ℕ) : quadSum V W (shrink W f) (shrink W g)
    (shrink W j) (shrink W k) = rawSum V f g j k/(W:ℝ)^28 := by
  rw [rawSum,sum_div,quadSum]
  exact sum_congr rfl fun _ _ => by unfold shrink four; ring

theorem replace_raw (h : Span M W) (hv : Fits V M)
    (a : GoodPair M W (shrink W f) (shrink W f'))
    (b : GoodPair M W (shrink W g) (shrink W g'))
    (c : GoodPair M W (shrink W j) (shrink W j'))
    (d : GoodPair M W (shrink W k) (shrink W k')) :
    rawSum V f' g' j' k' ≤ rawSum V f g j k + (M:ℝ)^8 / (W:ℝ)^70 := by
  have he := replace_four h hv a b c d
  have hw : 100 ≤ (W:ℝ) := by exact_mod_cast h.wide
  have hp : 0 < (W:ℝ) := by linarith
  rw [unshrink,unshrink,div_le_iff₀ (by positivity),add_mul,
    div_mul_cancel₀ _ (by positivity)] at he
  apply he.trans
  apply add_le_add_right
  rw [deviation]
  field_simp
  rw [mul_comm ((M:ℝ)^8)]
  exact mul_le_mul_of_nonneg_right (by nlinarith : 4*(18:ℝ) ≤ W^2) (by positivity)

end EG05.Uniform
end
