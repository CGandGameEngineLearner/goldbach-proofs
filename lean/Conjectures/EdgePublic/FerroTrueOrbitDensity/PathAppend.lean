import Conjectures.EdgePublic.FerroTrueOrbitDensity.PathAPI

noncomputable section
namespace FTOD.Patch
open Filter Pack NormedSpace
open scoped Topology Classical Matrix.Norms.L2Operator

variable {l : ℕ}

namespace Playback

theorem zero (H : M l) (Z : ℝ → M l) :
    Playback H 0 Z (fun _ => 1) (fun _ => 1) := by
  refine ⟨⟨continuousOn_const,continuousOn_const,?_,?_,fun _ _ => one_mul _⟩,rfl⟩
  · intro t h
    exact (h.2.not_ge h.1).elim
  · intro t h
    exact (h.2.not_ge h.1).elim

def forward (s : ℝ) (A : M l) (Q : ℝ → M l) (t : ℝ) :=
  exp ((t - min t s) • A) * Q (min t s)

def backward (s : ℝ) (A : M l) (R : ℝ → M l) (t : ℝ) :=
  R (min t s) * exp ((min t s - t) • A)

variable {s T t : ℝ} {A H W : M l} {Z Y Q R : ℝ → M l}

lemma left_f (h : t ≤ s) : forward s A Q t = Q t := by
  rw [forward,min_eq_left h,sub_self,zero_smul,exp_zero,one_mul]

lemma left_b (h : t ≤ s) : backward s A R t = R t := by
  rw [backward,min_eq_left h,sub_self,zero_smul,exp_zero,mul_one]

lemma end_f (h : s ≤ t) : forward s A Q t = exp ((t-s) • A) * Q s := by
  rw [forward,min_eq_right h]

lemma end_b (h : s ≤ t) : backward s A R t = R s * exp ((s-t) • A) := by
  rw [backward,min_eq_right h]

private lemma front {f g : ℝ → M l} {D : M l}
    (h : HasDerivWithinAt f D (Set.Ici t) t) (ht : t < s)
    (he : ∀ v, v ≤ s → g v = f v) :
    HasDerivWithinAt g D (Set.Ici t) t := by
  apply h.congr_of_eventuallyEq_of_mem _ (Set.mem_Ici.mpr le_rfl)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with u hu
  exact he u (le_of_lt hu)

private lemma back {f g : ℝ → M l} {D : M l}
    (h : HasDerivAt f D t) (ht : s ≤ t)
    (he : ∀ v, s ≤ v → g v = f v) :
    HasDerivWithinAt g D (Set.Ici t) t := by
  apply h.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (Set.mem_Ici.mpr le_rfl)
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact he v (ht.trans hv)

lemma forward_deriv (ht : s ≤ t) :
    HasDerivWithinAt (forward s A Q) (A * forward s A Q t) (Set.Ici t) t := by
  have he := (hasDerivAt_exp_smul_const' A (t-s)).scomp t ((hasDerivAt_id' t).sub_const s)
  rw [end_f ht,← mul_assoc]
  rw [one_smul] at he
  exact back (he.mul_const (Q s)) ht (fun _ h => end_f h)

lemma backward_deriv (ht : s ≤ t) :
    HasDerivWithinAt (backward s A R) (-(backward s A R t * A)) (Set.Ici t) t := by
  have he := (hasDerivAt_exp_smul_const A (s-t)).scomp t ((hasDerivAt_id' t).const_sub s)
  rw [end_b ht,mul_assoc,← mul_neg]
  rw [neg_one_smul] at he
  exact back (he.const_mul (R s)) ht (fun _ h => end_b h)

private lemma continuous_minimum (hs : 0 ≤ s) (hQ : ContinuousOn Q (Set.Icc 0 s)) :
    ContinuousOn (fun t => Q (min t s)) (Set.Icc 0 T) :=
  hQ.comp (continuous_id.min continuous_const).continuousOn fun _ h =>
    ⟨le_min h.1 hs,min_le_right _ _⟩

private lemma continuous_scalar (A : M l) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun t => exp (f t • A)) :=
  (continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_exp_smul_const A t).continuousAt)).comp hf

theorem extend (h : Playback H s Z Q R) (hs : 0 ≤ s)
    (head : ∀ t ∈ Set.Ico 0 s, Y t = Z t) (last : ∀ t ∈ Set.Ico s T, Y t = W) :
    Playback H T Y (forward s (H+W) Q) (backward s (H+W) R) := by
  let d : ℝ → ℝ := fun x => min x s
  have hd : Continuous d := continuous_id.min continuous_const
  refine ⟨⟨?_,?_,?_,?_,?_⟩,(left_f hs).trans h.2⟩
  · exact (continuous_scalar (H+W) _ (continuous_id.sub hd)).continuousOn.mul
      (continuous_minimum hs h.1.fc)
  · exact (continuous_minimum hs h.1.bc).mul
      (continuous_scalar (H+W) _ (hd.sub continuous_id)).continuousOn
  · intro x hx
    by_cases hu : x < s
    · rw [head x ⟨hx.1,hu⟩,left_f hu.le]
      exact front (h.1.fd x ⟨hx.1,hu⟩) hu (fun _ h => left_f h)
    rw [last x ⟨not_lt.mp hu,hx.2⟩]
    exact forward_deriv (not_lt.mp hu)
  · intro x hx
    by_cases hu : x < s
    · rw [head x ⟨hx.1,hu⟩,left_b hu.le]
      exact front (h.1.bd x ⟨hx.1,hu⟩) hu (fun _ h => left_b h)
    rw [last x ⟨not_lt.mp hu,hx.2⟩]
    exact backward_deriv (not_lt.mp hu)
  · intro x hx
    have hi := h.1.inv (min x s) ⟨le_min hx.1 hs,min_le_right _ _⟩
    rw [forward,backward,← mul_assoc,mul_assoc _ (Q _),hi,mul_one,
      ← Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _),
      ← add_smul,sub_add_sub_cancel,sub_self,zero_smul,exp_zero]

lemma extend_support {E : Finset (X l)} (hs : 0 ≤ s)
    (hp : ∀ t ∈ Set.Icc 0 s, Supported E (Q t) ∧ Supported E (R t)) (ha : Supported E A)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    Supported E (forward s A Q t) ∧ Supported E (backward s A R t) := by
  obtain ⟨h1,h2⟩ := hp (min t s) ⟨le_min ht.1 hs,min_le_right _ _⟩
  exact ⟨((ha.scale _).exp).mul h1,h2.mul (ha.scale _).exp⟩

end Playback
end FTOD.Patch
