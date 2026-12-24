import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Alternating

namespace X13.Cover

open Polynomial NumberField

noncomputable section

def lin (a : V) : ℚ[X] := C (a 1) + C (a 2)*X

def pencil (u v : ℚ[X]) (a : V) : ℚ[X] := C (a 0)*v + u*lin a

theorem lin_deg (a : V) : (lin a).natDegree ≤ 1 := by unfold lin; compute_degree!

theorem pencil_deg {u v : ℚ[X]} (a : V) (hu : u.natDegree ≤ 2) (hv : v.natDegree ≤ 3) :
    (pencil u v a).natDegree ≤ 3 := by
  unfold pencil lin
  compute_degree!; omega

private def fiber (u v : ℚ[X]) (r : K) : V →ₗ[ℚ] K :=
  AddMonoidHom.toRatLinearMap {
    toFun := fun a => aeval z (pencil u v a) / r
    map_zero' := by simp [pencil, lin]
    map_add' := by
      intro a b
      have h : pencil u v (a+b) = pencil u v a + pencil u v b := by
        simp [pencil, lin]
        ring
      rw [h, map_add, add_div]
  }

private theorem top_fiber {u v w : ℚ[X]} {r : K}
    (hu : u.natDegree ≤ 2) (hv : v.natDegree ≤ 3) (hw : w.natDegree ≤ 4)
    (he : F - v^2 = u*w) (hr : aeval z u = r^2) (hr0 : r ≠ 0) (a : V) :
    top ((fiber u v r a)^2) = 0 := by
  let d : ℚ[X] := -(C (a 0))^2*w + 2*C (a 0)*v*lin a + u*(lin a)^2
  have hdeg : d.natDegree ≤ 4 := by
    unfold d lin
    compute_degree!; omega
  have hid : (pencil u v a)^2 = (C (a 0))^2*F + u*d := by
    unfold pencil d
    linear_combination -(C (a 0))^2 * he
  have hf : (fiber u v r a)^2 = aeval z d := by
    change (aeval z (pencil u v a) / r)^2 = _
    rw [div_pow, div_eq_iff (pow_ne_zero _ hr0), ← map_pow, hid, map_add, map_mul,
      z_zero, mul_zero, zero_add, map_mul, hr, mul_comm]
  rw [hf]
  exact top_low hdeg

theorem conic {u v w : ℚ[X]} {r : K}
    (hu : u.natDegree ≤ 2) (hv : v.natDegree ≤ 3) (hw : w.natDegree ≤ 4)
    (he : F - v^2 = u*w) (hr : aeval z u = r^2) (hr0 : r ≠ 0) :
    ∃ (a : V) (q : ℚ[X]) (σ : ℚ), a ≠ 0 ∧ q.natDegree ≤ 2 ∧ σ ≠ 0 ∧
      F ∣ (pencil u v a)^2 - C σ*u*q^2 := by
  let D := splitEquiv.symm.toLinearMap.comp (fiber u v r)
  have hD (a : V) : splitEquiv (D a) = fiber u v r a :=
    splitEquiv.apply_symm_apply _
  obtain ⟨a, ha, hzero⟩ := either_axis D
    (fun a => by rw [hD]; exact top_fiber hu hv hw he hr hr0 a)
  have hs := hD a
  change Q (D a).1 + iota * Q (D a).2 = aeval z (pencil u v a) / r at hs
  rw [eq_div_iff hr0] at hs
  have lift (p : ℚ[X]) (hp : aeval z p = 0) : F ∣ p := by
    rwa [eval_mk, AdjoinRoot.mk_eq_zero] at hp
  rcases hzero with hx | hx
  · refine ⟨a, quad (D a).2, -1, ha, quad_deg _, by norm_num, lift _ ?_⟩
    rw [hx, map_zero, zero_add] at hs
    rw [map_sub, map_pow, map_mul, map_mul, map_neg, map_one, map_neg, map_one, hr,
      map_pow, ← Q_def, ← hs, mul_pow, mul_pow, iota_sq]
    ring
  · refine ⟨a, quad (D a).1, 1, ha, quad_deg _, one_ne_zero, lift _ ?_⟩
    rw [hx, map_zero, mul_zero, add_zero] at hs
    rw [map_sub, map_pow, map_mul, map_mul, map_one, map_one, hr,
      map_pow, ← Q_def, ← hs]
    ring

end
end X13.Cover
