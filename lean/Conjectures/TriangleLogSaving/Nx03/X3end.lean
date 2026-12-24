import Mathlib
import Conjectures.TriangleLogSaving.Nx04.Tape
import Conjectures.TriangleLogSaving.Nx03.X3chain
import Conjectures.TriangleLogSaving.Nx03.X3repr

namespace X3
open XFour Finset

set_option maxRecDepth 8192 in
lemma jsub : exceptions ⊆ I := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
lemma synth (t : ℝ) (f d : ℕ → ℝ) :
    (∑ x ∈ D, (t + ∑ j ∈ exceptions, if x ∈ r j then -f j else f j) * d x) =
      t * (∑ x ∈ D, d x) + ∑ j ∈ exceptions, f j * sc d (r j) := by
  simp only [add_mul, sum_add_distrib, sum_mul, sc, mul_sum]
  refine congrArg ((∑ x ∈ D, t * d x) + ·) ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
  split <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem bridge
    (rigid : ∀ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x) → (∀ x ∈ D, 0 < v x) →
      (∀ i ∈ I, sc w (r i)^2 = sc v (r i)^2) →
      (∑ i ∈ range 28, sc (w-v) (r i)) = 0 ∧ ∀ i ∈ exceptions, sc (w-v) (r i) = 0)
    (spread : ∀ f : ℕ → ℝ, stable f → (∀ i ∈ bases, f i = 0) →
      ∀ i ∈ I, i ∉ exceptions → f i = 0)
    (a : ℕ → ℝ) :
    ((∀ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x) → (∀ x ∈ D, 0 < v x) →
      (∀ i ∈ I, sc w (r i)^2 = sc v (r i)^2) →
      (∑ x ∈ D, a x * w x) = ∑ x ∈ D, a x * v x) ↔
    ∃ t : ℝ, ∃ c : ℕ → ℝ, ∀ x ∈ D,
      a x = t + ∑ j ∈ exceptions, if x ∈ r j then -c j else c j) := by
  have mass (d : ℕ → ℝ) (h : (∑ i ∈ range 28, sc d (r i)) = 0) :
      ∑ x ∈ D, d x = 0 := by
    rw [parents] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  constructor
  · intro ha
    obtain ⟨t,f,hs,hr⟩ := X3.repr a
    have hf : stable f := by
      intro d m hm h
      obtain ⟨w,v,hw,hv,eq,hsub⟩ := twoSignals d m hm h
      have hz : (∑ x ∈ D, a x * (w-v) x) = 0 := by
        simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
        exact sub_eq_zero.mpr (ha w v hw hv eq)
      rw [hr, mass _ (rigid w v hw hv eq).1, mul_zero, zero_add] at hz
      have hx (i : ℕ) : sc (w-v) (r i) = 2 * sc d (r i) := by
        unfold sc
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro x _
        simp only [Pi.sub_apply, hsub]
        split <;> ring
      have hh : 2 * (∑ i ∈ I, f i * sc d (r i)) = 0 := by
        rw [mul_sum]
        refine Eq.trans ?_ hz
        refine sum_congr rfl fun i _ => ?_
        rw [hx]
        ring
      exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
    have z := spread f hf hs
    have he (d : ℕ → ℝ) : (∑ x ∈ D, a x * d x) =
        ∑ x ∈ D, (t + ∑ j ∈ exceptions, if x ∈ r j then -f j else f j) * d x := by
      rw [hr, synth]
      refine congrArg (t * (∑ x ∈ D, d x) + ·) ?_
      exact (sum_subset jsub (fun i hi hn => by rw [z i hi hn, zero_mul])).symm
    refine ⟨t,f,?_⟩
    intro x hx
    simpa [mul_ite, hx] using he (fun y => if y = x then 1 else 0)
  · rintro ⟨t,c,hc⟩ w v hw hv eq
    obtain ⟨h₁,h₂⟩ := rigid w v hw hv eq
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub]
    change (∑ x ∈ D, a x * (w-v) x) = 0
    refine Eq.trans (sum_congr rfl fun x hx => congrArg (· * (w-v) x) (hc x hx)) ?_
    rw [synth, mass _ h₁, mul_zero, zero_add]
    exact sum_eq_zero fun j hj => by rw [h₂ j hj, mul_zero]

end X3
