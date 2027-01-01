import Conjectures.EdgePublic.FerroDisjointBlockDeficit.CutFloor

noncomputable section
namespace FTOD.EndWindow

open Finset Equiv Filter
open scoped Classical

variable {r l : ℕ} {β : ℝ}

variable {a b t p : ℝ} {k : ℕ}

/-- Biased mean with the cycle multiplicity included. -/
def tmean (β a : ℝ) (k : ℕ) (f : Perm (X l) → ℝ) : ℝ :=
  ∑ σ, law l β a k σ * (weight 0 σ * f σ)

lemma tmean_const (l : ℕ) (hb : 0 < β) (a : ℝ) (k : ℕ) (x : ℝ) :
    tmean β a k (fun _ : Perm (X l) => x) = x := by
  rw [tmean]
  simp only [← mul_assoc,← sum_mul, law_sum l hb, one_mul]

lemma tmean_add (β a : ℝ) (k : ℕ) (f g : Perm (X l) → ℝ) :
    tmean β a k (fun σ => f σ + g σ) = tmean β a k f + tmean β a k g := by
  simp only [tmean,mul_add,sum_add_distrib]

lemma tmean_sub (β a : ℝ) (k : ℕ) (f g : Perm (X l) → ℝ) :
    tmean β a k (fun σ => f σ - g σ) = tmean β a k f - tmean β a k g := by
  simp only [tmean,mul_sub,sum_sub_distrib]

lemma tmean_mul (β a : ℝ) (k : ℕ) (x : ℝ) (f : Perm (X l) → ℝ) :
    tmean β a k (fun σ => x * f σ) = x * tmean β a k f := by
  rw [tmean,tmean,mul_sum]
  exact sum_congr rfl fun σ _ => by ring

lemma tmean_div (β a : ℝ) (k : ℕ) (f : Perm (X l) → ℝ) (x : ℝ) :
    tmean β a k (fun σ => f σ / x) = tmean β a k f / x := by
  simp only [tmean,← mul_div_assoc,← sum_div]

lemma tmean_sum {ι : Type} (β a : ℝ) (k : ℕ) (s : Finset ι)
    (f : ι → Perm (X l) → ℝ) :
    tmean β a k (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, tmean β a k (f i) := by
  simp only [tmean,mul_sum]
  rw [sum_comm]

lemma tmean_mono (hb : 0 < β) (a : ℝ) (k : ℕ) {f g : Perm (X l) → ℝ}
    (h : ∀ σ, f σ ≤ g σ) : tmean β a k f ≤ tmean β a k g :=
  sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h σ) (weight_pos _ _).le) (law_nonneg _ hb _ _ _)

lemma tmean_av (hb : 0 < β) (a : ℝ) (k : ℕ) (f : Perm (X l) → ℝ) :
    tmean β a k f = av l β (fun σ => bias a k σ * f σ) / lap l β a k := by
  rw [tmean,law_total,av,lap_eq,div_div_div_cancel_right₀ (part_zero _ hb).ne']
  exact congrArg (fun q => total l β q / base l β a k)
    (funext fun σ => mul_left_comm _ _ _)

lemma tmean_total (hb : 0 < β) (ha : 0 < a)
    (he : Real.exp (-a * t * (V l:ℝ)) ≤ lap l β a k) :
    tmean β a k (cnt (univ : Finset (X l)) k) ≤ t * (V l : ℝ) := by
  have hh : tmean β a k (fun σ : Perm (X l) => a * (cnt univ k σ - t * V l) + 1) ≤
      tmean β a k (fun σ : Perm (X l) => Real.exp (a * (cnt univ k σ - t * V l))) :=
    tmean_mono hb _ _ fun _ => Real.add_one_le_exp _
  have hv : (fun σ : Perm (X l) => bias a k σ *
      Real.exp (a * (cnt univ k σ - t * V l))) = fun _ => Real.exp (-a * t * V l) := by
    funext σ
    rw [bias,← Real.exp_add]
    exact congrArg Real.exp (by ring)
  rw [tmean_add, tmean_mul, tmean_sub, tmean_const l hb,tmean_const l hb,
    tmean_av hb a k (fun σ : Perm (X l) => Real.exp (a * (cnt univ k σ - t * V l))),
    hv, av_const l hb] at hh
  have hx := hh.trans ((div_le_one (lap_pos _ hb _ _)).mpr he)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith only [hx]) ha)

lemma tmean_box_sum (β a : ℝ) (k : ℕ) (hr : r+3 ∣ l+3) :
    tmean β a k (cnt (univ : Finset (X l)) k) =
      (Axis.grid r l).card * tmean β a k (cnt (boxSites r l) k) := by
  have h := Axis.grid_tiling hr
  have hu : cnt (univ : Finset (X l)) k = fun σ =>
      ∑ x ∈ Axis.grid r l, cnt (Axis.slide (boxSites r l) x) k σ := by
    funext σ
    unfold cnt
    conv_lhs => rw [← h.cover,sum_biUnion h.separate]
  rw [hu,tmean_sum]
  have he (x : X l) : tmean β a k (cnt (Axis.slide (boxSites r l) x) k) =
      tmean β a k (cnt (boxSites r l) k) := law_slide β a k x _ id
  simp only [he,sum_const,nsmul_eq_mul]

lemma tmean_box (hb : 0 < β) (ha : 0 < a) (hr : r+3 ∣ l+3)
    (he : Real.exp (-a * t * (V l:ℝ)) ≤ lap l β a k) :
    tmean β a k (fun σ => cnt (boxSites r l) k σ / (V r:ℝ)) ≤ t := by
  rw [tmean_div, div_le_iff₀ (volume_pos r)]
  have h := tmean_total hb ha he
  rw [tmean_box_sum β a k hr,← grid_volume hr, mul_left_comm t] at h
  have hp : 0 < ((Axis.grid r l).card:ℝ) :=
    pos_of_mul_pos_left ((grid_volume hr).symm ▸ volume_pos l) (volume_pos _).le
  exact le_of_mul_le_mul_left h hp

end FTOD.EndWindow
end
