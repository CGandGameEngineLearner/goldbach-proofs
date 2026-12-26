import Mathlib

namespace InertTor

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) (PadicInt 2)

abbrev Residue (d : ℕ) := Matrix (Fin d) (Fin d) (ZMod 2)

variable {d : ℕ}

noncomputable def red : Mat d →+* Residue d := PadicInt.toZMod.mapMatrix

lemma two_zero : (2 : Residue d) = 0 := by
  rw [← one_add_one_eq_two]
  ext i j
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.zero_apply]
  split <;> decide

lemma lift_unit {B : Mat d} (hb : red B = 1) : IsUnit B := by
  have hdet : PadicInt.toZMod B.det = 1 := by
    rw [RingHom.map_det]
    change (red B).det = 1
    rw [hb, Matrix.det_one]
  rw [Matrix.isUnit_iff_isUnit_det, ← IsLocalRing.notMem_maximalIdeal,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, hdet]
  exact one_ne_zero

lemma cancel_scalar {B : Mat d} (n : ℕ) (hn : n ≠ 0) (e : (n : Mat d) * B = 0) :
    B = 0 := by
  have h : (n : PadicInt 2) • B = 0 := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    exact e
  apply Matrix.ext
  intro i j
  have hz := congrArg (fun C : Mat d => C i j) h
  change (n : PadicInt 2) * B i j = 0 at hz
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn)

lemma odd_order (A : Mat d) (n : ℕ) (ho : n % 2 = 1)
    (e : (1 + 4 * A) ^ n = 1) : A = 0 := by
  let B := 1 + 4 * A
  have h4 : (4 : Residue d) = 0 := by
    rw [show (4 : Residue d) = 2 + 2 by norm_num, two_zero, add_zero]
  have hb : red B = 1 := by
    unfold B
    rw [map_add, map_one, map_mul, map_ofNat, h4, zero_mul, add_zero]
  let S := ∑ i ∈ Finset.range n, B ^ i
  have hu : IsUnit S := by
    apply lift_unit
    unfold S
    rw [map_sum]
    simp only [map_pow, hb, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    rw [show n = n / 2 * 2 + 1 by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      two_zero, mul_zero, zero_add, Nat.cast_one]
  have hs : S * (B - 1) = 0 := (geom_sum_mul B n).trans (sub_eq_zero.mpr e)
  have h := hu.mul_left_cancel (hs.trans (mul_zero S).symm)
  unfold B at h
  rw [add_sub_cancel_left] at h
  exact cancel_scalar 4 (by decide) h

lemma torsion (A : Mat d) (n : ℕ) (hn : 1 ≤ n) (e : (1 + 4 * A) ^ n = 1) :
    A = 0 := by
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases ho : n % 2 = 1
    · exact odd_order A n ho e
    let B := 2 * ((1 + 2 * A) * A)
    have sq : (1 + 4 * A) ^ 2 = 1 + 4 * B := by
      unfold B
      noncomm_ring
    rw [show n = 2 * (n / 2) by omega, pow_mul, sq] at e
    have zero : B = 0 := ih (n / 2) (by omega) B (by omega) e
    have hu : IsUnit (1 + 2 * A) := by
      apply lift_unit
      rw [map_add, map_one, map_mul, map_ofNat, two_zero, zero_mul, add_zero]
    have prod : (1 + 2 * A) * A = 0 := cancel_scalar 2 (by decide) zero
    exact hu.mul_left_cancel (prod.trans (mul_zero _).symm)

theorem claim : (letI := Classical.propDecidable;
(∀ (d : ℕ), 1 ≤ d →
  ∀ (A : Matrix (Fin d) (Fin d) (PadicInt 2)) (n : ℕ), 1 ≤ n →
    (1 + (4 : PadicInt 2) • A) ^ n = 1 → A = 0)) := by
  intro d _ A n hn e
  rw [ofNat_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_ofNat] at e
  have dec : (fun a b : Fin d => Classical.propDecidable (a = b)) = instDecidableEqFin d :=
    Subsingleton.elim _ _
  rw [dec] at e
  exact torsion A n hn e

end InertTor


namespace InertStar

abbrev R := PadicInt 2

lemma unit {a : R} (h : PadicInt.toZMod a = 1) : IsUnit a := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, h]
  exact one_ne_zero

lemma expands {d : ℕ} {v : Fin d → Fin d → R}
    (hv : ∀ i j, PadicInt.toZMod (v i j) = if j = i then 1 else 0)
    (x : Fin d → R) : ∃ a : Fin d → R, x = ∑ i, a i • v i := by
  let A : InertTor.Mat d := Matrix.of fun i j => v j i
  have red : InertTor.red A = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hv j i
  obtain ⟨a,ha⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (InertTor.lift_unit red) x
  refine ⟨a,ha.symm.trans ?_⟩
  funext i
  rw [Finset.sum_apply]
  change ∑ j, v j i * a j = ∑ j, a j * v j i
  exact Finset.sum_congr rfl fun j _ => mul_comm (v j i) (a j)

/-- A positive power of a square-zero transvection has the same centralizer action. -/
lemma intertwine {V : Type} [AddCommGroup V] [Module R V] [Module.IsTorsionFree R V]
    (w : V →ₗ[R] R) (u : V) (hw : w u = 0) (c : R) (hc : c ≠ 0)
    (T : Module.End R V) (n : ℕ) (hn : 1 ≤ n)
    (he : T.comp ((1 + c • w.smulRight u : Module.End R V)^n) =
      ((1 + c • w.smulRight u : Module.End R V)^n).comp T) (y : V) :
    w y • T u = w (T y) • u := by
  let f : Module.End R V := 1 + c • w.smulRight u
  have pow (k : ℕ) (x : V) : (f^k) x = x + ((k:R)*c) • (w x • u) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      change _ + c • (w (x + ((k:R)*c) • (w x • u)) • u) = _
      simp [map_add,map_smul,hw,add_mul,add_smul,add_assoc]
  have e : T ((f^n) y) = (f^n) (T y) := DFunLike.congr_fun he y
  rw [pow,pow,map_add,map_smul,map_smul] at e
  have nonzero : (n:R)*c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hc
  exact smul_right_injective V nonzero (add_left_cancel e)

theorem claim : (letI := Classical.propDecidable;
(∀ (g : ℕ), 1 ≤ g →
  let V := Fin (2 * g) → PadicInt 2
  ∀ (ω : V →ₗ[PadicInt 2] V →ₗ[PadicInt 2] PadicInt 2),
    (∀ x : V, ω x x = 0) →
    (∀ u v : V,
      PadicInt.toZMod (ω u v) =
        (Finset.univ.sum (fun i : Fin (2 * g) => PadicInt.toZMod (u i) * PadicInt.toZMod (v i))) +
        (Finset.univ.sum (fun i : Fin (2 * g) => PadicInt.toZMod (u i))) *
        (Finset.univ.sum (fun i : Fin (2 * g) => PadicInt.toZMod (v i)))) →
    ∀ (v : Fin (2 * g) → V) (c : Fin (2 * g) → PadicInt 2),
      (∀ i j : Fin (2 * g), PadicInt.toZMod (v i j) = if j = i then (1 : ZMod 2) else 0) →
      (∀ i : Fin (2 * g), c i ≠ 0) →
      let M : Fin (2 * g) → Module.End (PadicInt 2) V := fun i =>
        c i • (ω (v i)).smulRight (v i)
      ∀ (T : Module.End (PadicInt 2) V),
        (∀ i : Fin (2 * g), ∃ n : ℕ, 1 ≤ n ∧
          T.comp (((1 : Module.End (PadicInt 2) V) + M i) ^ n) =
            (((1 : Module.End (PadicInt 2) V) + M i) ^ n).comp T) →
        ∃ r : PadicInt 2, T = r • (1 : Module.End (PadicInt 2) V))) := by
  intro g hg V ω ha hw v c hv hc M T comm
  have hdim : 1 < 2*g := by omega
  have rep (i j) : PadicInt.toZMod (v i j) = if j = i then 1 else 0 := by
    rw [hv]
    by_cases he : j = i <;> simp [he]
  let _ : Nontrivial (Fin (2*g)) := Fin.nontrivial_iff_two_le.mpr hdim
  have odd (i j) (e : i ≠ j) : IsUnit (ω (v i) (v j)) := by
    apply unit
    rw [hw]
    simp [rep,e.symm]
  have nz (i) : v i ≠ 0 := by
    intro eq
    have p := rep i i
    rw [eq, ite_eq_left rfl] at p
    change PadicInt.toZMod (0 : R) = 1 at p
    simp at p
  have act (i) (x : V) : ω (v i) x • T (v i) = ω (v i) (T x) • v i := by
    obtain ⟨n,hn,e⟩ := comm i
    exact intertwine _ _ (ha _) _ (hc _) _ n hn e x
  have point (i) : ∃ r : R, T (v i) = r • v i := by
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨r,e⟩ := (show ω (v i) (v j) ∣ ω (v i) (T (v j)) from (odd i j hj.symm).dvd)
    refine ⟨r,smul_right_injective V (odd i j hj.symm).ne_zero ?_⟩
    simpa only [e, mul_smul] using act i (v j)
  choose r hr using point
  let j : Fin (2*g) := ⟨0,by omega⟩
  have same (i) : r i = r j := by
    by_cases e : i = j
    · rw [e]
    have eq := act i (v j)
    rw [hr i,hr j,map_smul,smul_eq_mul,← mul_smul,mul_comm (r j)] at eq
    exact mul_left_cancel₀ (odd i j e).ne_zero (smul_left_injective R (nz i) eq)
  refine ⟨r j,LinearMap.ext fun x => ?_⟩
  obtain ⟨a,ha'⟩ := expands (v := v) rep x
  rw [ha']
  change T (∑ i, a i • v i) = (r j) • (∑ i, a i • v i)
  rw [map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,hr,same i,smul_comm]

end InertStar



namespace InertForm

/-- Every positive integral binary Gram matrix of determinant two represents one.
Reduce the off-diagonal entry to the centered residue and exchange the two axes. -/
lemma represents (a b c : ℤ) (ha : 0 < a) (det : a*c-b^2=2) :
    ∃ u v : ℤ, a*u^2+2*b*u*v+c*v^2=1 := by
  by_cases h : a = 1
  · exact ⟨1,0,by simp [h]⟩
  let k := (2*b+a) / (2*a)
  let r := b-k*a
  let d := c-2*b*k+a*k^2
  have hp : 0 < 2*a := by omega
  have small : -a ≤ 2*r ∧ 2*r ≤ a := by
    have q := Int.emod_add_mul_ediv (2*b+a) (2*a)
    have he := Int.emod_nonneg (2*b+a) hp.ne'
    have hl := Int.emod_lt_of_pos (2*b+a) hp
    unfold r k
    constructor <;> linarith
  have eq : a*d-r^2=2 := by
    unfold d r
    linear_combination det
  have hd : 0 < d := pos_of_mul_pos_right (by nlinarith [sq_nonneg r] : 0 < a*d) ha.le
  have lt : d < a := by
    have big : 2 ≤ a := by omega
    by_contra! e
    nlinarith [mul_le_mul_of_nonneg_left e ha.le,
      mul_nonneg (sub_nonneg.mpr small.2) (sub_nonneg.mpr small.1)]
  obtain ⟨u,v,hq⟩ := represents d r a hd (by linarith)
  refine ⟨v-k*u,u,?_⟩
  unfold r d at hq
  linear_combination hq
termination_by a.toNat
decreasing_by exact (Int.toNat_lt_toNat ha).2 lt

theorem claim : (letI := Classical.propDecidable;
(∀ (x y z : ℤ), 0 < x → 0 < z → x * z - 2 * y ^ 2 = 1 →
  (∃ u v : ℤ, x * u ^ 2 + 4 * y * u * v + 2 * z * v ^ 2 = 1) ∧
  (∃ P : Matrix (Fin 2) (Fin 2) ℤ,
    (Matrix.det P = 1 ∨ Matrix.det P = -1) ∧
    Matrix.transpose P * Matrix.of ![![x, 2 * y], ![2 * y, 2 * z]] * P =
      Matrix.of ![![1, 0], ![0, 2]]))) := by
  intro x y z hx _ h
  obtain ⟨u,v,hu⟩ := represents x (2*y) (2*z) hx (by linear_combination 2*h)
  have e : x*u^2 + 4*y*u*v + 2*z*v^2 = 1 := by linear_combination hu
  refine ⟨⟨u,v,e⟩, Matrix.of ![![u,-(2*y*u+2*z*v)], ![v,x*u+2*y*v]], Or.inl ?_, ?_⟩
  · let P := Matrix.of ![![u,-(2*y*u+2*z*v)], ![v,x*u+2*y*v]]
    have e' : P.det = 1 := by rw [Matrix.det_fin_two]; simp [P]; linear_combination e
    convert e' using 2
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination e
    · ring
    · ring
    · linear_combination 2 * (x*u^2+4*y*u*v+2*z*v^2) * h + 2 * e

end InertForm



theorem Conjectures.Erdos.Ms24AllgenusStarInertiaSimplicityAndG2Polarization : (letI := Classical.propDecidable;
(∀ (g : ℕ), 1 ≤ g →
  let V := Fin (2 * g) → PadicInt 2
  ∀ (ω : V →ₗ[PadicInt 2] V →ₗ[PadicInt 2] PadicInt 2),
    (∀ x : V, ω x x = 0) →
    (∀ u v : V,
      PadicInt.toZMod (ω u v) =
        (Finset.univ.sum (fun i : Fin (2 * g) => PadicInt.toZMod (u i) * PadicInt.toZMod (v i))) +
        (Finset.univ.sum (fun i : Fin (2 * g) => PadicInt.toZMod (u i))) *
        (Finset.univ.sum (fun i : Fin (2 * g) => PadicInt.toZMod (v i)))) →
    ∀ (v : Fin (2 * g) → V) (c : Fin (2 * g) → PadicInt 2),
      (∀ i j : Fin (2 * g), PadicInt.toZMod (v i j) = if j = i then (1 : ZMod 2) else 0) →
      (∀ i : Fin (2 * g), c i ≠ 0) →
      let M : Fin (2 * g) → Module.End (PadicInt 2) V := fun i =>
        c i • (ω (v i)).smulRight (v i)
      ∀ (T : Module.End (PadicInt 2) V),
        (∀ i : Fin (2 * g), ∃ n : ℕ, 1 ≤ n ∧
          T.comp (((1 : Module.End (PadicInt 2) V) + M i) ^ n) =
            (((1 : Module.End (PadicInt 2) V) + M i) ^ n).comp T) →
        ∃ r : PadicInt 2, T = r • (1 : Module.End (PadicInt 2) V)) ∧
(∀ (d : ℕ), 1 ≤ d →
  ∀ (A : Matrix (Fin d) (Fin d) (PadicInt 2)) (n : ℕ), 1 ≤ n →
    (1 + (4 : PadicInt 2) • A) ^ n = 1 → A = 0) ∧
(∀ (x y z : ℤ), 0 < x → 0 < z → x * z - 2 * y ^ 2 = 1 →
  (∃ u v : ℤ, x * u ^ 2 + 4 * y * u * v + 2 * z * v ^ 2 = 1) ∧
  (∃ P : Matrix (Fin 2) (Fin 2) ℤ,
    (Matrix.det P = 1 ∨ Matrix.det P = -1) ∧
    Matrix.transpose P * Matrix.of ![![x, 2 * y], ![2 * y, 2 * z]] * P =
      Matrix.of ![![1, 0], ![0, 2]]))) := by
  exact ⟨InertStar.claim,InertTor.claim,InertForm.claim⟩
