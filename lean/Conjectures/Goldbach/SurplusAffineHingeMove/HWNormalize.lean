import Conjectures.Goldbach.SurplusAffineHingeMove.HWEntry
import Conjectures.Goldbach.SurplusAffineHingeMove.HOuterLaw
namespace NianAffineMove.Wrap
noncomputable section
open Finset Filter
open scoped Classical
variable {N g : ℕ} {δ V W a h K : ℝ}

def LawAt (N : ℕ) (δ K : ℝ) : Prop :=
  ∀ (g : ℕ) (b : Bool) (h a : ℝ), 1 ≤ g → (g:ℝ) ≤ (N:ℝ)^(1/2-δ) →
    |h| ≤ 1 → δ/2 ≤ a → δ/2 ≤ a+h → a ≤ 501/1000 - u N g → a+h ≤ 501/1000 - u N g →
    (∑ m ∈ support N g, swing b h (H N m) a) ≤
      oddEuler N * oddEuler g * ((N:ℝ)/g) / (Real.log N)^2 * K * (gain b h + 1/Real.log N)

lemma raw_sum (b : Bool) (hn : 2 ≤ N) (hL : 1 ≤ Real.log N)
    (hpow : (Real.log N)^900 ≤ N) (hV : 0 < V) (hW : 0 < W) (hg : 1 ≤ g)
    (ha : mark N g V = a) (hh : mark N g W = a+h) :
    (∑ x ∈ central N, (P + B N δ) x * diffValue N g b V W (N-x)) ≤
      2 * ∑ m ∈ support N g, swing b h (H N m) a := by
  rw [mul_sum]
  refine Peel.projected_sum _ _ _ _ (fun m => N-g*m)
    (fun _ _ => mul_nonneg (by norm_num) (swing_nonneg _ _ _ _)) ?_
  intro x hx hpos
  have hwt : (P+B N δ) x ≠ 0 := by
    intro he
    rw [he,zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hd : g ∣ N-x := by
    by_contra he
    cases b <;> simp [diffValue,hinge,he] at hpos
  obtain ⟨hxe,hxN,hr⟩ := central_of_dvd hx hg hd
  have hm : (N-x)/g ∈ support N g := by
    refine mem_filter.mpr ⟨hr,hxN,?_,?_⟩
    · rw [Nat.mul_div_cancel' hd]
      exact (mem_filter.mp hx).2.2.2
    · rw [hxe]
      exact rough_weight hn hL hpow hx hwt
  refine ⟨_,hm,hxe,?_⟩
  rw [diff_eq b hV hW hg ha hh hd]
  exact mul_le_mul_of_nonneg_right (weight_le _ _ _) (swing_nonneg _ _ _ _)

lemma normalize (hg : 1 ≤ g)
    {D : ℝ} (hD : 0 ≤ D) :
    (g.totient:ℝ) * (2*(oddEuler N * oddEuler g * ((N:ℝ)/g) / (Real.log N)^2 * D)) ≤
      (4*D) * scale N := by
  have hg0 : (0:ℝ) < g := by exact_mod_cast (show 0 < g from hg)
  have hfloor : (g.totient:ℝ)*oddEuler g/g ≤ 2 :=
    (div_le_iff₀ hg0).mpr (oddEuler_totient g)
  have he : (g.totient:ℝ)*oddEuler g/g * oddEuler N ≤ 2*series N :=
    mul_le_mul hfloor (series_floor N) (oddEuler_pos _).le (by norm_num)
  calc
    _ = ((g.totient:ℝ)*oddEuler g/g * oddEuler N) * (2*D*N/(Real.log N)^2) := by ring
    _ ≤ 2*series N * (2*D*N/(Real.log N)^2) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by unfold scale; ring

lemma payment (law : LawAt N δ K) (hK : 0 < K) (b : Bool)
    (hn : 2 ≤ N) (hL : 1 ≤ Real.log N) (hpow : (Real.log N)^900 ≤ N)
    (hV : 0 < V) (hW : 0 < W) (hg : 1 ≤ g) (hg' : (g:ℝ) ≤ (N:ℝ)^(1/2-δ))
    (ha : mark N g V = a) (hh : mark N g W = a+h)
    (h1 : |h| ≤ 1) (h2 : δ/2 ≤ a) (h3 : δ/2 ≤ a+h)
    (h4 : a ≤ 501/1000 - u N g) (h5 : a+h ≤ 501/1000 - u N g) :
    (g.totient:ℝ) * br N δ (diffValue N g b V W) ≤ 4*K*(gain b h + 1/Real.log N) := by
  have hL' : 0 < Real.log N := by linarith
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hscale : 0 < scale N := div_pos (mul_pos (series_pos N) hn') (pow_pos hL' _)
  have hraw := (raw_sum (δ:=δ) b hn hL hpow hV hW hg ha hh).trans
    (mul_le_mul_of_nonneg_left (law g b h a hg hg' h1 h2 h3 h4 h5) (by norm_num))
  unfold br
  rw [← mul_div_assoc,div_le_iff₀ hscale]
  refine (mul_le_mul_of_nonneg_left hraw (Nat.cast_nonneg g.totient)).trans ?_
  have hD := Peel.gain_nn b h
  rw [mul_assoc (oddEuler N * oddEuler g * ((N:ℝ)/g) / (Real.log N)^2),
    mul_assoc (4:ℝ)]
  exact normalize hg (by positivity)

end
end NianAffineMove.Wrap
