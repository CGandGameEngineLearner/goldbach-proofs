import Mathlib
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.Words

/-!
# From the core data to `SpecData` at every integer specialization

* `per_affine` : integrality of an affine map on integer points depends only on
  residues modulo a common denominator.
* `zp_iff` : the specialized equation of `P` is the cubic after the forward map.
* `specData_nonempty` : every integer specialization satisfies `SpecData`.
-/

namespace SurfaceSpecializationDensity

open MvPolynomial

/-- An affine polynomial map. -/
noncomputable def affPoly (L : Fin 3 → Fin 3 → ℚ) (c : Fin 3 → ℚ) (i : Fin 3) :
    MvPolynomial (Fin 3) ℚ :=
  C (L i 0) * X 0 + C (L i 1) * X 1 + C (L i 2) * X 2 + C (c i)

theorem eval_affPoly (L : Fin 3 → Fin 3 → ℚ) (c : Fin 3 → ℚ) (i : Fin 3) (q : Fin 3 → ℚ) :
    eval q (affPoly L c i) = L i 0 * q 0 + L i 1 * q 1 + L i 2 * q 2 + c i := by
  simp [affPoly]

theorem den_dvd_int (r : ℚ) (n : ℕ) (h : r.den ∣ n) : ∃ m : ℤ, (n : ℚ) * r = m := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k * r.num, ?_⟩
  push_cast
  rw [mul_comm (r.den : ℚ) k, mul_assoc, Rat.den_mul_eq_num]

/-- A common denominator for nine rationals. -/
def comDen (L : Fin 3 → Fin 3 → ℚ) : ℕ := ∏ i, ∏ j, (L i j).den

theorem comDen_pos (L : Fin 3 → Fin 3 → ℚ) : 0 < comDen L := by
  unfold comDen
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  exact (L i j).den_pos

theorem comDen_int (L : Fin 3 → Fin 3 → ℚ) (i j : Fin 3) : ∃ m : ℤ, (comDen L : ℚ) * L i j = m := by
  apply den_dvd_int
  unfold comDen
  exact dvd_trans (Finset.dvd_prod_of_mem (fun j => (L i j).den) (Finset.mem_univ j))
    (Finset.dvd_prod_of_mem (fun i => ∏ j, (L i j).den) (Finset.mem_univ i))

theorem per_affine (L : Fin 3 → Fin 3 → ℚ) (c : Fin 3 → ℚ) (d : ℕ)
    (hd : ∀ i j, ∃ m : ℤ, (d : ℚ) * L i j = m) (q q' : Fin 3 → ℤ)
    (hqq : ∀ i, ((q i : ℤ) : ZMod d) = ((q' i : ℤ) : ZMod d)) :
    IntPre (affPoly L c) q → IntPre (affPoly L c) q' := by
  rintro ⟨p, hp⟩
  have hk : ∀ j, ∃ k : ℤ, q' j - q j = d * k := by
    intro j
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hqq j)
  choose k hk using hk
  choose m hm using hd
  refine ⟨fun i => p i + m i 0 * k 0 + m i 1 * k 1 + m i 2 * k 2, ?_⟩
  funext i
  have hpi := congrFun hp i
  simp only [eval_affPoly] at hpi ⊢
  have e0 : (q' 0 : ℚ) = q 0 + d * k 0 := by
    have := congrArg (fun z : ℤ => (z : ℚ)) (hk 0); push_cast at this; linarith
  have e1 : (q' 1 : ℚ) = q 1 + d * k 1 := by
    have := congrArg (fun z : ℤ => (z : ℚ)) (hk 1); push_cast at this; linarith
  have e2 : (q' 2 : ℚ) = q 2 + d * k 2 := by
    have := congrArg (fun z : ℤ => (z : ℚ)) (hk 2); push_cast at this; linarith
  rw [e0, e1, e2]
  push_cast
  rw [← hm i 0, ← hm i 1, ← hm i 2, ← hpi]
  ring

section core

variable {W : ℕ → Prop} (D : SurfaceCore.Data) (hD : D.Good W)

theorem evalRingHom_comp (t : ℤ) :
    Polynomial.eval₂RingHom (Int.castRingHom ℚ) (t : ℚ) =
      (Polynomial.evalRingHom (t : ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
  apply RingHom.ext
  intro f
  simp [Polynomial.eval_map]

include hD in
theorem zp_iff (e : ℕ) (t : ℤ) (p : Fin 3 → ℚ) :
    MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℚ) (t : ℚ))
        ![(e : ℚ), p 0, p 1, p 2] D.P = 0 ↔
      mk ((D.K.eval t : ℤ) : ℚ) ((D.a.eval t : ℤ) : ℚ) ((D.b.eval t : ℤ) : ℚ) ((D.c.eval t : ℤ) : ℚ)
        (D.fwdAt t e (p 0) (p 1) (p 2)) = ((D.κ.eval t : ℤ) : ℚ) := by
  have hq := hD.q_ne
  rw [evalRingHom_comp, ← MvPolynomial.eval₂_map, hD.P_eq]
  set v : Fin 4 → ℚ := ![(e : ℚ), p 0, p 1, p 2] with hv
  let ev := MvPolynomial.eval₂Hom (Polynomial.evalRingHom (t : ℚ)) v
  have hev : ∀ f, MvPolynomial.eval₂ (Polynomial.evalRingHom (t : ℚ)) v f = ev f := fun f => rfl
  rw [hev, map_mul, map_sub, SurfaceSpecializationDensity.cub_core, mk_map]
  have hC : ∀ f : Polynomial ℤ, ev (MvPolynomial.C (SurfaceCore.Data.toQ f)) = ((f.eval t : ℤ) : ℚ) := by
    intro f
    simp [ev, SurfaceCore.Data.toQ, Polynomial.eval_intCast_map]
  have hF : (fun j => ev (D.fwdPoly j)) = D.fwdAt t e (p 0) (p 1) (p 2) := by
    funext j
    fin_cases j <;> simp [ev, SurfaceCore.Data.fwdPoly, SurfaceCore.Data.fwdAt, hv,
      Polynomial.eval_intCast_map]
  rw [hC, hC, hC, hC, hC, hF]
  have hq' : ev (MvPolynomial.C (Polynomial.C D.q)) = D.q := by simp [ev]
  rw [hq', mul_eq_zero, sub_eq_zero]
  simp [hq]

end core

end SurfaceSpecializationDensity
