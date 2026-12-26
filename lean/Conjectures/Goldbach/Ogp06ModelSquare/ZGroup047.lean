import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup046
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup034

-- Profile
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound

structure Profile (W : ℕ → ℝ) : Prop extends PosMul W where
  mass : primeMass W
  exp : ∀ p : ℕ, p.Prime → Exponential p W
  ram : ∃ j : ℕ, ∀ p : ℕ, j < p → p.Prime → ∀ n : ℕ, W (p^n) ≤ (n+1:ℝ)^2

lemma rough_market (W : ℕ → ℝ) (J H : ℕ) (hj : J ≤ H) :
    pop (small H) W = pop (small H) (onRough W J) + pop (small J) W := by
  have hs : small J ⊆ small H := fun _ h => mem_small.mpr
    ⟨(mem_small.mp h).1,(mem_small.mp h).2.trans hj⟩
  have hz : pop (small J) (onRough W J) = 0 := by
    apply sum_eq_zero
    intro p hp
    rw [onRough,Sift.strip,ite_eq_right (fun h => h p hp (dvd_refl _)),zero_div]
  have he : pop (small H \ small J) W = pop (small H \ small J) (onRough W J) := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hp,hh⟩ := mem_sdiff.mp hp
    have ht := small_primes _ _ hp
    rw [show onRough W J p = W p from by
      simpa using onRough_pow W ht (lt_of_not_ge (fun h => hh (mem_small.mpr ⟨ht,h⟩))) 1]
  unfold pop at *
  rw [← sum_sdiff hs,← sum_sdiff (f:=fun p => onRough W J p / p) hs,hz,add_zero,he]

lemma form_profile {N k : ℕ} {χ : DirichletCharacter ℂ N} {α : ℕ → ℂ} (f : Form N k χ α) :
    Profile (wt k α) := by
  obtain ⟨j,hj⟩ := f.ramanujan
  refine ⟨weight f.weights,?_,fun _ => f.exponential,j,fun p h => hj p h.le⟩
  let J := max 96 j
  let q := J.factorial
  have hp : 0 < q := Nat.factorial_pos _
  let : NeZero q := ⟨hp.ne'⟩
  have hf := Exclude.form (q:=q) f
  let W := wt k α
  have hu : onRough W J = wt k (Exclude.remove q α) := by
    funext n
    unfold W
    rcases Nat.eq_zero_or_pos n with h|h
    · rw [h,hf.weights.zero,onRough,Sift.strip,f.weights.zero,ite_self]
    simp only [q,onRough_val _ _ h,Exclude.wt_remove,rough_factorial h]
  have hg : Mark.Field J J (onRough W J) := by
    refine ⟨onRough_mul (weight f.weights) _,onRough_supp _ _,le_max_left _ _,le_rfl,?_⟩
    intro p ht h k'
    rw [onRough_pow _ ht h]
    exact square_geom (hj p (le_trans (le_max_right _ _) h.le) ht) _
  obtain ⟨C,hc,h⟩ := prime_mass (hu.symm ▸ hf.weights : Weight (onRough W J)) hg.gentle
  have hm : 0 ≤ pop (small J) W := pop_nn (weight f.weights) _
  refine ⟨C+pop (small J) W,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop J] with H hh he
  change |pop _ W - _| ≤ _
  rw [rough_market W J H he]
  rw [abs_le] at hh ⊢
  constructor <;> linarith
end Twin

end DM
end
