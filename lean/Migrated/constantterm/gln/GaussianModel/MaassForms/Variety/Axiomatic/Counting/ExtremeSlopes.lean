-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Variety.Degree.Family

namespace Maass.Varieties.Printed.Counting
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules Lin.Sub Filter Topology
noncomputable section

section World
variable {L : Lin} [World L] {κ : Type} [Finite κ] {A A' B N : L.Sub κ} {t : ℝ} {S : Set Site}

def move (t : ℝ) (A : L.Sub κ) : L.Sub κ := smoothing (2 * t) A t

theorem bdl_move_slope (t : ℝ) (A : L.Sub κ) : Bdl (move t A) := subbundle_smoothing ..
theorem on_move (o : On S A) (t : ℝ) : On S (move t A) := on_smoothing o ..
theorem move_eq (l : 0 ≤ t) (A : L.Sub κ) : ht (move t A) + t * dist (move t A) A = tiltHt t A := by
  refine le_antisymm (le_tiltHt fun X x => ?_) (tiltHt_le l (bdl_move_slope ..) A)
  have h := le_hp x (2 * t) A t
  rw [hp_eq, abs_of_nonneg (by positivity)] at h
  rw [dist_eq_two_mul_excess X, dist_eq_two_mul_excess (move ..), move]
  linarith

theorem le_move (l : 0 ≤ t) (b : Bdl B) (h : ht B + t * dist B A ≤ tiltHt t A) : B ≤ move t A := by
  refine le_smoothing b ?_
  rw [← move_eq l, dist_eq_two_mul_excess B, dist_eq_two_mul_excess (move ..), move] at h
  rw [hp_eq, abs_of_nonneg (by positivity)]
  linarith

theorem move_mono (l : 0 ≤ t) (h : A ≤ A') : move t A ≤ move t A' := by
  have b := bdl_move_slope t A
  have b' := bdl_move_slope t A'
  refine le_sup_left.trans (le_move l (Bdl.sup b b') ?_)
  have d (X Y : L.Sub κ) : dist (X ⊔ Y) A' + dist (X ⊓ Y) A ≤ dist X A + dist Y A' := by
    have p : rk (X ⊔ Y ⊔ A') ≤ rk (X ⊔ A ⊔ (Y ⊔ A')) := rk_mono (by order)
    have q : rk (X ⊓ Y ⊔ A) ≤ rk ((X ⊔ A) ⊓ (Y ⊔ A')) := rk_mono (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup inf_le_right h))
    simp only [dist_eq_two_mul_excess, exc]
    linarith [rk_sup_add_inf X Y, rk_sup_add_inf (X ⊔ A) (Y ⊔ A')]
  linarith [mul_le_mul_of_nonneg_left (d (move t A) (move t A')) l, ht_sup_add_inf b b', move_eq l A, move_eq l A', tiltHt_le l (Bdl.inf b b') A]

theorem slopesGe_move (l : 0 ≤ t) (A : L.Sub κ) : SlopesGe 0 ⊥ (move t A) (-t) := slopesGe_of_tiltHt l (move_eq l A)

theorem slopesLe_move (l : 0 ≤ t) (A N : L.Sub κ) : SlopesLe 0 (move t A) N t := slopesLe_of_tiltHt l (move_eq l A) N

end World

theorem eventually_short {I : Type} {l : Filter I} {h d : ℝ → I → ℝ} {f : ℝ → ℝ} {s ε : ℝ} (pos : ∀ᶠ n in l, ∀ t, 0 ≤ h t n ∧ 0 ≤ d t n)
    (min : ∀ᶠ n in l, ∀ t, ∀ u ≥ 0, h u n + u * d u n ≤ h t n + u * d t n)
    (lim : ∀ t ≥ 0, Tendsto (fun n => h t n + t * d t n) l (𝓝 (f t))) (deg : Tendsto f atTop (𝓝 s)) (e : 0 < ε) :
    ∀ᶠ t in atTop, ∀ᶠ n in l, t * d t n ≤ ε ∧ |h t n - s| ≤ ε := by
  obtain ⟨u, u0, lo⟩ := ((eventually_ge_atTop 0).and (deg.eventually_const_lt (show s - ε / 3 < s by linarith))).exists
  filter_upwards [eventually_gt_atTop 0, deg.eventually_lt_const (show s < s + ε / 3 by linarith),
    eventually_ge_atTop (u * (s + ε / 3) / (ε / 3))] with t t0 hi big
  filter_upwards [pos, min, (lim u u0).eventually_const_lt lo, (lim t t0.le).eventually_lt_const hi] with n pos min lo hi
  rw [div_le_iff₀ (by positivity)] at big
  have a : u * d t n ≤ ε / 3 := le_of_mul_le_mul_left (by nlinarith [(pos t).1]) t0
  have b := min t u u0
  have c := mul_nonneg t0.le (pos t).2
  exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {N A N' A' : ∀ n, (Ω n).Sub Unit} {i : ι} {t ε : ℝ}

variable (𝓕) in
def moved (i : ι) (t : ℝ) (N A : ∀ n, (Ω n).Sub Unit) (n : I) : ((𝓕.term n).height i).L.Sub Unit :=
  move (t * 𝓕.unit n) (((𝓕.term n).height i).emb (N n) ⊓ ((𝓕.term n).height i).emb (A n))

end
end Maass.Varieties.Printed.Counting
