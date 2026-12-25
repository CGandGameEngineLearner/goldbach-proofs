import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LinesForms
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.CircFin

/-!
The test list of Lemma lines24 for a circuit, and its elementary properties.
-/

namespace SurfaceCore

open MvPolynomial

noncomputable section

/-- A test `f(p(P)/Kp) - lam q(P)/Kq = 0`, normalized. -/
def mkT (r b : ℤ) (f : Quad) (Kp lam Kq : ℚ) : Test :=
  if f.a = 0 then ⟨r, b, false, f.b / Kp, -lam / Kq, f.c, 0⟩
  else ⟨r, b, true, f.b * Kp / f.a, -lam * Kp ^ 2 / (f.a * Kq), f.c * Kp ^ 2 / f.a, 0⟩

theorem mkT_pt (r b : ℤ) (f : Quad) (Kp lam Kq : ℚ) : (mkT r b f Kp lam Kq).pt = ![r, b ^ 2, 1] := by
  unfold mkT; split_ifs <;> rfl

theorem mkT_val (r b : ℤ) (f : Quad) (Kp lam Kq : ℚ) (hKp : Kp ≠ 0) (p q : P3) (e : ℕ) :
    (mkT r b f Kp lam Kq).val p q e = 0 ↔
      f.ev (((eval ![r, b ^ 2, 1] p : ℤ) : ℚ) / Kp) - lam * (((eval ![r, b ^ 2, 1] q : ℤ) : ℚ) / Kq) = 0 := by
  set pv : ℚ := ((eval ![r, b ^ 2, 1] p : ℤ) : ℚ)
  set qv : ℚ := ((eval ![r, b ^ 2, 1] q : ℤ) : ℚ)
  by_cases ha : f.a = 0
  · have hm : mkT r b f Kp lam Kq = ⟨r, b, false, f.b / Kp, -lam / Kq, f.c, 0⟩ := by
      simp [mkT, ha]
    have key : (mkT r b f Kp lam Kq).val p q e = f.ev (pv / Kp) - lam * (qv / Kq) := by
      rw [hm]; simp only [Test.val, Test.pt, Quad.ev, ha]
      simp only [Bool.false_eq_true, if_false]
      push_cast; ring
    rw [key]
  · have ha' : (f.a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hm : mkT r b f Kp lam Kq = ⟨r, b, true, f.b * Kp / f.a, -lam * Kp ^ 2 / (f.a * Kq),
        f.c * Kp ^ 2 / f.a, 0⟩ := by simp [mkT, ha]
    have key : (mkT r b f Kp lam Kq).val p q e =
        (Kp ^ 2 / f.a) * (f.ev (pv / Kp) - lam * (qv / Kq)) := by
      rw [hm]; simp only [Test.val, Test.pt, Quad.ev]
      simp only [if_true]
      field_simp
      ring
    rw [key]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · exfalso; exact div_ne_zero (pow_ne_zero 2 hKp) ha' h
      · exact h
    · intro h; rw [h, mul_zero]

theorem not_square_mod3 (r : ℤ) (h : r % 3 = 2) : ¬ IsSquare r := by
  rintro ⟨x, rfl⟩
  have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with h0 | h0 | h0 <;> simp [Int.mul_emod, h0] at h

theorem mh_mod3 (h : ℕ) : mh h % 3 = 1 := by
  unfold mh
  induction h with
  | zero => norm_num
  | succ n ih => rw [pow_succ, Int.mul_emod, ih]; norm_num

theorem ipt_r_mod3 (i j : ℕ) : (mh i + mh j) % 3 = 2 := by
  rw [Int.add_emod, mh_mod3, mh_mod3]; norm_num

theorem prod_mh_ne (a : ℕ) (S : Finset ℕ) (hS : a ∉ S) (c : ℤ) (hc : c = mh a) :
    ∏ h ∈ S, (c - mh h) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro h hh e
  rw [hc] at e
  have : a = h := mh_inj (by linarith)
  exact hS (this ▸ hh)

end

end SurfaceCore
