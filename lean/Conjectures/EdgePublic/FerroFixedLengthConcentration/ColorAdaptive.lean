import Conjectures.EdgePublic.FerroFixedLengthConcentration.ColorLaw

noncomputable section
namespace FTOD.FLC
open Finset FixedClock Equiv
open scoped Classical Topology

variable {l D : ℕ} {β t : ℝ}

namespace Color
open Filter FixedClock.Spin CD
variable {Ω J I : Type} [Fintype Ω] [Fintype J] [Fintype I] {ε d : ℝ}

def delta (a b : I → Bool) : ℝ := if a = b then 1 else 0

def family (A : Finset (I → Bool)) (f : J → (I → Bool) → ℝ) (y : Ω → J → I → Bool)
    (u : Ω) (j : J) := ∑ b ∈ A, f j b * delta b (y u j)

def Uniform (A : Finset (I → Bool)) (ε d : ℝ) :=
  ∀ {Ω J : Type} [Fintype Ω] [Fintype J] {w : Ω → ℝ} {y : Ω → J → I → Bool}
    {t : ℝ}, Window w y t → ∀ f : J → (I → Bool) → ℝ, (∀ j b, |f j b| ≤ 1) →
      Calm w (family A f y) ε (d*t)

lemma Uniform.below {A : Finset (I → Bool)} (h : Uniform A ε d) (hd : 0 < d) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Uniform A ε δ := by
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hd)] with δ hδ hv
  intro Ω J hΩ hJ w y t H f hf
  unfold Window at H
  exact shrink H.nn H.sum (h H f hf) (mul_nonneg (le_of_lt hδ) H.ht.le)
    (mul_le_mul_of_nonneg_right (le_of_lt hv) H.ht.le)

lemma elem_control {w : Ω → ℝ} {y : Ω → J → I → Bool} {b : I → Bool}
    (h : Window w y t) (f : J → (I → Bool) → ℝ) (hf : ∀ j b, |f j b| ≤ 1)
    (hp : Price I (delta b) ε d) :
    Calm w (fun u j => f j b * delta b (y u j)) ε (d*t) := by
  intro c hc
  have hu := hp h (fun j => c j * f j b) (fun j => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf j b)).trans (hc j))
  refine le_trans (le_of_eq ?_) hu
  refine sum_congr rfl fun u _ => ?_
  congr 3
  refine sum_congr rfl fun j _ => ?_
  simp only [mu,mul_left_comm (w _) (f j b),← Finset.mul_sum]
  ring

theorem uniform_price (A : Finset (I → Bool)) (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Uniform A ε d := by
  induction A using Finset.induction_on generalizing ε with
  | empty =>
    refine Uniform.below ?_ one_pos
    intro Ω J io ij w y t h f hf c hc
    unfold Window at h
    simp only [family,sum_empty,mu,mul_zero,sum_const_zero,sub_zero,Real.exp_zero,mul_one,h.sum]
    have := h.ht
    apply Real.one_le_exp_iff.mpr
    positivity
  | @insert b A hb ih =>
    have hc := cheap_any (delta b) (fun v => by unfold delta;split <;> norm_num) _ (half_pos he)
    obtain ⟨δ,hd,hd1,hd2⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
      (hc.and (ih (half_pos he)))).exists
    refine Uniform.below ?_ (half_pos hd)
    intro Ω J io ij w y t h f hf
    have h0 : family (insert b A) f y =
        fun u j => f j b * delta b (y u j) + family A f y u j := by
      funext u j
      simp only [family,sum_insert hb]
    rw [h0]
    unfold Window at h
    apply calm_add h.nn
    · rw [show 2*(δ/2*t)=δ*t by ring]
      exact elem_control h f hf hd1
    rw [show 2*(δ/2*t)=δ*t by ring]
    exact hd2 h f hf

lemma uniform_all {w : Ω → ℝ} {y : Ω → J → I → Bool} (h : Window w y t)
    (hf : Uniform (univ : Finset (I → Bool)) ε d) (f : J → (I → Bool) → ℝ)
    (hb : ∀ j b, |f j b| ≤ 1) :
    Calm w (fun u j => f j (y u j)) ε (d*t) := by
  have h0 : family univ f y = fun u j => f j (y u j) := by
    funext u j
    simp only [family,delta,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [← h0]
  exact hf h f hb

def Ready (I : Type) [Fintype I] (ε d : ℝ) :=
  ∀ {Ω J : Type} [Fintype Ω] [Fintype J] {w : Ω → ℝ} {y : Ω → J → I → Bool}
    {t : ℝ}, Window w y t → ∀ f : J → (I → Bool) → ℝ, (∀ j b, |f j b| ≤ 1) →
      Calm w (fun u j => f j (y u j)) ε (d*t)

lemma ready_eventually (I : Type) [Fintype I] (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Ready I ε d := by
  refine (uniform_price (univ : Finset (I → Bool)) he).mono ?_
  intro d hd Ω J io ij w y t h f hf
  exact uniform_all h hd f hf

end Color

end FTOD.FLC
