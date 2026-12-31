import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB1d

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroSpinGap hiding R X tip V card_X R_pos

/-!
Window lower bound Case B2 (`η * V ≤ p ≤ V / 2`, `R^{3/5} ≤ β ≤ C' * R^{4/5}`), Part 1:
site-dependent `SU(2)` tensor action `actSiteAll`, conjugated local matrix `hMat`,
Schur-test block amplitude bounds with `rot_u` vs `rot_B` perturbation,
good-slab counting, and uniform Gaussian decay + main-ball lower bound for the
smooth site-by-site spiral `ω_u = exp(2π i u_0 / R)`.
-/

namespace FerroHelix

section LowerB2a

/-! ### 1. Site-dependent tensor action `actSiteAll` and operator norm bounds -/

/-- Site-dependent tensor product action `⨂_u U_u` on `Finset B → ℂ`. -/
noncomputable def actSiteAll {B : Type*} [Fintype B] [DecidableEq B]
    (U : B → Matrix (Fin 2) (Fin 2) ℂ) (v : Finset B → ℂ) : Finset B → ℂ :=
  fun A => ∑ C : Finset B, (∏ u : B, U u (indB A u) (indB C u)) * v C

lemma actSiteAll_const {B : Type*} [Fintype B] [DecidableEq B]
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : Finset B → ℂ) :
    actSiteAll (fun _ => U) v = actAllB U v := rfl

lemma actSiteAll_mul {B : Type*} [Fintype B] [DecidableEq B]
    (U W : B → Matrix (Fin 2) (Fin 2) ℂ) (v : Finset B → ℂ) :
    actSiteAll U (actSiteAll W v) = actSiteAll (fun u => U u * W u) v := by
  let eA : (B → Fin 2) ≃ Finset B :=
    { toFun := fun f => Finset.univ.filter fun x => f x = 1
      invFun := fun A x => indB A x
      left_inv := fun f => funext fun x => by unfold indB; cases h : f x with | mk n hn => interval_cases n <;> simp [h]
      right_inv := fun A => by ext x; simp [indB] }
  funext A; unfold actSiteAll
  calc ∑ D, (∏ u, U u (indB A u) (indB D u)) * ∑ C, (∏ u, W u (indB D u) (indB C u)) * v C
      = ∑ C, (∑ D, ∏ u, U u (indB A u) (indB D u) * W u (indB D u) (indB C u)) * v C := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun C _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun D _ => ?_
          rw [Finset.prod_mul_distrib]; ring
    _ = ∑ C, (∏ u, (U u * W u) (indB A u) (indB C u)) * v C := by
          refine Finset.sum_congr rfl fun C _ => congrArg (· * v C) ?_
          rw [← Equiv.sum_comp eA]
          have h1 : ∀ f : B → Fin 2, (∏ u, U u (indB A u) (indB (eA f) u) * W u (indB (eA f) u) (indB C u)) =
              ∏ u, U u (indB A u) (f u) * W u (f u) (indB C u) := fun f =>
            Finset.prod_congr rfl fun u _ => by
              have hl : indB (eA f) u = f u := congrFun (eA.left_inv f) u
              exact congrArg (fun r => U u (indB A u) r * W u r (indB C u)) hl
          refine (Finset.sum_congr rfl fun f _ => h1 f).trans ?_
          exact (Fintype.prod_sum (fun u r => U u (indB A u) r * W u r (indB C u))).symm

lemma actSiteAll_cinnerB {B : Type*} [Fintype B] [DecidableEq B]
    (U : B → Matrix (Fin 2) (Fin 2) ℂ) (hU : ∀ u, (U u)ᴴ * U u = 1)
    (v w : Finset B → ℂ) :
    cinnerB (actSiteAll U v) (actSiteAll U w) = cinnerB v w := by
  let eA : (B → Fin 2) ≃ Finset B :=
    { toFun := fun f => Finset.univ.filter fun x => f x = 1
      invFun := fun A x => indB A x
      left_inv := fun f => funext fun x => by unfold indB; cases h : f x with | mk n hn => interval_cases n <;> simp [h]
      right_inv := fun A => by ext x; simp [indB] }
  have hmat : ∀ (C D : Finset B),
      (∑ A : Finset B, ∏ u : B, star (U u (indB A u) (indB C u)) * U u (indB A u) (indB D u)) =
      if C = D then 1 else 0 := fun C D => by
    have hprod : (∑ A : Finset B, ∏ u : B, star (U u (indB A u) (indB C u)) * U u (indB A u) (indB D u)) =
        ∏ u : B, ∑ r : Fin 2, star (U u r (indB C u)) * U u r (indB D u) := by
      rw [← Equiv.sum_comp eA]
      refine (Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun u _ => ?_).trans
        (Fintype.prod_sum (fun u r => star (U u r (indB C u)) * U u r (indB D u))).symm
      have hl : indB (eA f) u = f u := congrFun (eA.left_inv f) u
      exact congrArg (fun r => star (U u r (indB C u)) * U u r (indB D u)) hl
    rw [hprod]
    have hcol : ∀ u : B, (∑ r : Fin 2, star (U u r (indB C u)) * U u r (indB D u)) =
        if indB C u = indB D u then 1 else 0 := fun u => by
      have h1 := congrFun (congrFun (hU u) (indB C u)) (indB D u)
      rw [Matrix.mul_apply] at h1
      simpa only [Matrix.conjTranspose_apply, Matrix.one_apply] using h1
    simp_rw [hcol]
    by_cases hCD : C = D
    · subst hCD; simp
    · rw [ite_eq_right hCD]
      have ⟨u, hu⟩ : ∃ u : B, indB C u ≠ indB D u := by
        by_contra hall; push Not at hall
        exact hCD (by ext u; have := hall u; unfold indB at this; by_cases h1 : u ∈ C <;> by_cases h2 : u ∈ D <;> simp_all)
      exact Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)
  unfold cinnerB actSiteAll
  calc ∑ A, star (∑ C, (∏ u, U u (indB A u) (indB C u)) * v C) *
          (∑ D, (∏ u, U u (indB A u) (indB D u)) * w D)
      = ∑ C, ∑ D, star (v C) * w D *
          (∑ A, ∏ u, star (U u (indB A u) (indB C u)) * U u (indB A u) (indB D u)) := by
          simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun C _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun D _ => ?_
          let g : B → Fin 2 → Fin 2 → ℂ := fun u r c => U u r c
          refine Finset.sum_congr rfl fun A _ => ?_
          change star ((∏ u, g u (indB A u) (indB C u)) * v C) *
              ((∏ u, g u (indB A u) (indB D u)) * w D) =
            star (v C) * w D * ∏ u, star (g u (indB A u) (indB C u)) * g u (indB A u) (indB D u)
          calc star ((∏ u, g u (indB A u) (indB C u)) * v C) *
                  ((∏ u, g u (indB A u) (indB D u)) * w D)
              = star (v C) * w D * ((∏ u, star (g u (indB A u) (indB C u))) *
                  (∏ u, g u (indB A u) (indB D u))) := by rw [star_mul', star_prod]; ring
            _ = _ := by rw [← Finset.prod_mul_distrib]
    _ = ∑ C, star (v C) * w C := by
          refine Finset.sum_congr rfl fun C _ => ?_
          simp_rw [hmat]; simp

lemma actSiteAll_conjTranspose_mul {B : Type*} [Fintype B] [DecidableEq B]
    (U : B → Matrix (Fin 2) (Fin 2) ℂ) (v w : Finset B → ℂ) :
    cinnerB v (actSiteAll U w) = cinnerB (actSiteAll (fun u => (U u)ᴴ) v) w := by
  let g : B → Fin 2 → Fin 2 → ℂ := fun u r c => U u r c
  change ∑ A, star (v A) * ∑ D, (∏ u, g u (indB A u) (indB D u)) * w D =
    ∑ D, star (∑ A, (∏ u, star (g u (indB A u) (indB D u))) * v A) * w D
  have h1 : ∑ A, star (v A) * ∑ D, (∏ u, g u (indB A u) (indB D u)) * w D =
      ∑ D, (∑ A, star (v A) * ((∏ u, g u (indB A u) (indB D u)) * w D)) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [h1]; refine Finset.sum_congr rfl fun D _ => ?_
  rw [star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [star_mul', star_prod]
  have hst : ∏ u, star (star (g u (indB A u) (indB D u))) = ∏ u, g u (indB A u) (indB D u) :=
    Finset.prod_congr rfl fun u _ => star_star _
  rw [hst]; ring

lemma bessel_real_to_complex_site {B : Type*} [Fintype B] [DecidableEq B]
    {J : Type*} [Fintype J]
    (U : B → Matrix (Fin 2) (Fin 2) ℂ) (hU : ∀ u, (U u)ᴴ * U u = 1)
    (f : J → Finset B → ℝ)
    (hb : ∀ w : Finset B → ℝ, ∑ j : J, (∑ S, w S * f j S) ^ 2 ≤ ∑ S, w S * w S)
    (v : Finset B → ℂ) :
    ∑ j : J, ‖cinnerB v (actSiteAll U (fun S => (f j S : ℂ)))‖ ^ 2 ≤ (cinnerB v v).re := by
  let u : Finset B → ℂ := actSiteAll (fun x => (U x)ᴴ) v
  have h1 : ∀ j, cinnerB v (actSiteAll U (fun S => (f j S : ℂ))) = cinnerB u (fun S => (f j S : ℂ)) :=
    fun j => actSiteAll_conjTranspose_mul U v _
  have h2 : (cinnerB u u).re = (cinnerB v v).re := by
    have := actSiteAll_cinnerB (fun x => (U x)ᴴ)
      (fun x => by simpa [Matrix.conjTranspose_conjTranspose] using mul_eq_one_comm.mpr (hU x)) v v
    exact congrArg Complex.re this
  simp_rw [h1]; rw [← h2]
  have hsq : ∀ j, ‖cinnerB u (fun S => (f j S : ℂ))‖ ^ 2 =
      (∑ S, (u S).re * f j S) ^ 2 + (∑ S, (u S).im * f j S) ^ 2 := fun j => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (cinnerB u (fun S => (f j S : ℂ))).re = ∑ S, (u S).re * f j S := by
      unfold cinnerB; rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun S _ => by simp [Complex.mul_re]
    have him : (cinnerB u (fun S => (f j S : ℂ))).im = -∑ S, (u S).im * f j S := by
      unfold cinnerB; rw [Complex.im_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun S _ => by simp [Complex.mul_im]
    rw [hre, him]; ring
  simp_rw [hsq, Finset.sum_add_distrib]
  have hnorm : (cinnerB u u).re = (∑ S, (u S).re * (u S).re) + (∑ S, (u S).im * (u S).im) := by
    unfold cinnerB; rw [Complex.re_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by simp [Complex.mul_re]
  rw [hnorm]
  have hr := hb (fun S => (u S).re)
  have hi := hb (fun S => (u S).im)
  linarith only [hr, hi]

/-- Single-site operator action `M_u` on `Finset B → ℂ`. -/
noncomputable def actOneSite {B : Type*} [Fintype B] [DecidableEq B]
    (u : B) (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Finset B → ℂ) : Finset B → ℂ :=
  fun A => ∑ r : Fin 2, M (indB A u) r * v (if r = 1 then insert u A else A.erase u)

lemma actOneSite_norm_sq_le {B : Type*} [Fintype B] [DecidableEq B]
    (u : B) (M : Matrix (Fin 2) (Fin 2) ℂ) {C : ℝ} (_hC : 0 ≤ C)
    (hM : ∀ z0 z1 : ℂ, ‖M 0 0 * z0 + M 0 1 * z1‖ ^ 2 + ‖M 1 0 * z0 + M 1 1 * z1‖ ^ 2 ≤
      C ^ 2 * (‖z0‖ ^ 2 + ‖z1‖ ^ 2))
    (v : Finset B → ℂ) :
    (cinnerB (actOneSite u M v) (actOneSite u M v)).re ≤ C ^ 2 * (cinnerB v v).re := by
  have hpair : ∀ (f : Finset B → ℂ),
      (cinnerB f f).re = ∑ S ∈ Finset.univ.filter (fun S : Finset B => u ∉ S),
        (‖f S‖ ^ 2 + ‖f (insert u S)‖ ^ 2) := fun f => by
    have hre : (cinnerB f f).re = ∑ A : Finset B, ‖f A‖ ^ 2 := by
      unfold cinnerB; rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun A _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hre, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun A : Finset B => u ∉ A)]
    have hbij : ∑ A ∈ Finset.univ.filter (fun A : Finset B => ¬ u ∉ A), ‖f A‖ ^ 2 =
        ∑ S ∈ Finset.univ.filter (fun S : Finset B => u ∉ S), ‖f (insert u S)‖ ^ 2 :=
      Finset.sum_bij (fun A _ => A.erase u)
        (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase u A⟩)
        (fun A1 h1 A2 h2 he => by
          have hm1 : u ∈ A1 := not_not.mp (Finset.mem_filter.mp h1).2
          have hm2 : u ∈ A2 := not_not.mp (Finset.mem_filter.mp h2).2
          rw [← Finset.insert_erase hm1, ← Finset.insert_erase hm2, he])
        (fun S hS => ⟨insert u S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
          Finset.erase_insert (Finset.mem_filter.mp hS).2⟩)
        (fun A hA => by rw [Finset.insert_erase (not_not.mp (Finset.mem_filter.mp hA).2)])
    rw [hbij, ← Finset.sum_add_distrib]
  rw [hpair, hpair, Finset.mul_sum]; refine Finset.sum_le_sum fun S hS => ?_
  have hnu : u ∉ S := (Finset.mem_filter.mp hS).2
  have h0 : actOneSite u M v S = M 0 0 * v S + M 0 1 * v (insert u S) := by
    unfold actOneSite; rw [Fin.sum_univ_two]
    simp [indB, hnu]
  have h1 : actOneSite u M v (insert u S) = M 1 0 * v S + M 1 1 * v (insert u S) := by
    unfold actOneSite; rw [Fin.sum_univ_two]
    simp [indB, Finset.erase_insert hnu]
  rw [h0, h1]; exact hM (v S) (v (insert u S))

/-- Operator norm bound for `actSiteAll U - actSiteAll W` when `U_u, W_u` are contractions! -/
lemma actSiteAll_diff_norm_le {B : Type*} [Fintype B] [DecidableEq B]
    (U W : B → Matrix (Fin 2) (Fin 2) ℂ) {d : ℝ} (hd : 0 ≤ d)
    (hU : ∀ u z0 z1, ‖U u 0 0 * z0 + U u 0 1 * z1‖ ^ 2 + ‖U u 1 0 * z0 + U u 1 1 * z1‖ ^ 2 ≤ ‖z0‖ ^ 2 + ‖z1‖ ^ 2)
    (hW : ∀ u z0 z1, ‖W u 0 0 * z0 + W u 0 1 * z1‖ ^ 2 + ‖W u 1 0 * z0 + W u 1 1 * z1‖ ^ 2 ≤ ‖z0‖ ^ 2 + ‖z1‖ ^ 2)
    (hD : ∀ u z0 z1, ‖(U u - W u) 0 0 * z0 + (U u - W u) 0 1 * z1‖ ^ 2 +
        ‖(U u - W u) 1 0 * z0 + (U u - W u) 1 1 * z1‖ ^ 2 ≤ d ^ 2 * (‖z0‖ ^ 2 + ‖z1‖ ^ 2))
    (v : Finset B → ℂ) :
    Real.sqrt (cinnerB (actSiteAll U v - actSiteAll W v) (actSiteAll U v - actSiteAll W v)).re ≤
      (Fintype.card B : ℝ) * d * Real.sqrt (cinnerB v v).re := by
  have hnorm_eq : ∀ f : Finset B → ℂ, ‖(WithLp.equiv 2 (Finset B → ℂ)).symm f‖ = Real.sqrt (cinnerB f f).re := fun f => by
    have hre : (cinnerB f f).re = ∑ A, ‖f A‖ ^ 2 := by
      unfold cinnerB; rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun A _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hre, EuclideanSpace.norm_eq]; rfl
  let E := EuclideanSpace ℂ (Finset B)
  let toE : (Finset B → ℂ) → E := (WithLp.equiv 2 _).symm
  let one (u : B) (M : Matrix (Fin 2) (Fin 2) ℂ) : (Finset B → ℂ) → (Finset B → ℂ) :=
    fun f => actSiteAll (fun x => if x = u then M else 1) f
  have hone_eq : ∀ (u : B) (M : Matrix (Fin 2) (Fin 2) ℂ) (f : Finset B → ℂ),
      one u M f = actOneSite u M f := fun u M f => by
    funext A; unfold one actSiteAll actOneSite
    let g : Fin 2 → Finset B := fun r => if r = 1 then insert u A else A.erase u
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)) fun C _ hnc => by
      have ⟨x, hxu, hxne⟩ : ∃ x : B, x ≠ u ∧ indB A x ≠ indB C x := by
        by_contra hall; push Not at hall
        have hm : C = g (indB C u) := by
          ext x; by_cases hxu : x = u
          · subst hxu; unfold g indB; by_cases hc : x ∈ C <;> simp [hc]
          · have hx := hall x hxu; unfold g indB at hx ⊢
            by_cases hu : u ∈ C <;> by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ C <;> simp [hu, h1, h2, hxu] at hx ⊢
        exact hnc (Finset.mem_image.mpr ⟨indB C u, Finset.mem_univ _, hm.symm⟩)
      rw [Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hxu, Matrix.one_apply_ne hxne]), zero_mul]]
    have hinj : ∀ r1 ∈ Finset.univ, ∀ r2 ∈ Finset.univ, g r1 = g r2 → r1 = r2 := fun r1 _ r2 _ he => by
      have hm := congrArg (u ∈ ·) he; dsimp [g] at hm; fin_cases r1 <;> fin_cases r2 <;> simp_all
    rw [Finset.sum_image hinj]; refine Finset.sum_congr rfl fun r _ => congrArg (· * f (g r)) ?_
    rw [Finset.prod_eq_single u]
    · have : indB (g r) u = r := by dsimp [g, indB]; fin_cases r <;> simp
      simp [this]
    · intro x _ hxu
      have hidx : indB A x = indB (g r) x := by dsimp [g, indB]; fin_cases r <;> simp [hxu]
      simp only [hxu, ite_false, hidx, Matrix.one_apply_eq]
    · intro h; exact absurd (Finset.mem_univ u) h
  have hsub : ∀ (s : Finset B),
      Real.sqrt (cinnerB (actSiteAll (fun x => if x ∈ s then U x else 1) v -
          actSiteAll (fun x => if x ∈ s then W x else 1) v)
        (actSiteAll (fun x => if x ∈ s then U x else 1) v -
          actSiteAll (fun x => if x ∈ s then W x else 1) v)).re ≤
      (s.card : ℝ) * d * Real.sqrt (cinnerB v v).re := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ite_false, sub_self, Finset.card_empty, Nat.cast_zero, zero_mul]
      unfold cinnerB; simp
    | @insert a t ha ih =>
      rw [Finset.card_insert_of_notMem ha]; push_cast
      let Us := fun x => if x ∈ t then U x else 1
      let Ws := fun x => if x ∈ t then W x else 1
      have heU : actSiteAll (fun x => if x ∈ insert a t then U x else 1) v = one a (U a) (actSiteAll Us v) := by
        dsimp [one, Us]; rw [actSiteAll_mul]; congr 1; funext x
        by_cases hx : x = a
        · subst hx; simp [ha]
        · simp [hx]
      have heW : actSiteAll (fun x => if x ∈ insert a t then W x else 1) v = one a (W a) (actSiteAll Ws v) := by
        dsimp [one, Ws]; rw [actSiteAll_mul]; congr 1; funext x
        by_cases hx : x = a
        · subst hx; simp [ha]
        · simp [hx]
      rw [heU, heW]
      have hlin : one a (U a) (actSiteAll Us v) - one a (W a) (actSiteAll Ws v) =
          one a (U a) (actSiteAll Us v - actSiteAll Ws v) + one a (U a - W a) (actSiteAll Ws v) := by
        rw [hone_eq, hone_eq, hone_eq, hone_eq]; funext A; unfold actOneSite
        simp only [Pi.sub_apply, Pi.add_apply, Matrix.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
      rw [hlin, ← hnorm_eq]
      have htri : ‖toE (one a (U a) (actSiteAll Us v - actSiteAll Ws v) + one a (U a - W a) (actSiteAll Ws v))‖ ≤
          ‖toE (one a (U a) (actSiteAll Us v - actSiteAll Ws v))‖ +
          ‖toE (one a (U a - W a) (actSiteAll Ws v))‖ :=
        norm_add_le (toE (one a (U a) (actSiteAll Us v - actSiteAll Ws v))) (toE (one a (U a - W a) (actSiteAll Ws v)))
      have ht1 : ‖toE (one a (U a) (actSiteAll Us v - actSiteAll Ws v))‖ ≤
          (t.card : ℝ) * d * Real.sqrt (cinnerB v v).re := by
        rw [hnorm_eq, hone_eq]
        have h1 := actOneSite_norm_sq_le a (U a) zero_le_one (by simpa using hU a) (actSiteAll Us v - actSiteAll Ws v)
        rw [one_pow, one_mul] at h1
        exact (Real.sqrt_le_sqrt h1).trans ih
      have ht2 : ‖toE (one a (U a - W a) (actSiteAll Ws v))‖ ≤ d * Real.sqrt (cinnerB v v).re := by
        rw [hnorm_eq, hone_eq]
        have h1 := actOneSite_norm_sq_le a (U a - W a) hd (hD a) (actSiteAll Ws v)
        have h2 : (cinnerB (actSiteAll Ws v) (actSiteAll Ws v)).re ≤ (cinnerB v v).re := by
          have : ∀ (r : Finset B), (cinnerB (actSiteAll (fun x => if x ∈ r then W x else 1) v)
              (actSiteAll (fun x => if x ∈ r then W x else 1) v)).re ≤ (cinnerB v v).re := fun r => by
            induction r using Finset.induction_on with
            | empty =>
              have he : actSiteAll (fun _ : B => (1 : Matrix (Fin 2) (Fin 2) ℂ)) v = v := by
                funext A; unfold actSiteAll; rw [Finset.sum_eq_single A]
                · simp [Matrix.one_apply_eq]
                · intro C _ hne
                  have ⟨x, hx⟩ : ∃ x, indB A x ≠ indB C x := by
                    by_contra hall; push Not at hall
                    exact hne (by ext x; have := hall x; unfold indB at this; by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ C <;> simp_all)
                  have h0 : (1 : Matrix (Fin 2) (Fin 2) ℂ) (indB A x) (indB C x) = 0 := Matrix.one_apply_ne hx
                  rw [Finset.prod_eq_zero (Finset.mem_univ x) h0, zero_mul]
                · intro h; exact absurd (Finset.mem_univ A) h
              simp only [Finset.notMem_empty, ite_false]; rw [he]
            | @insert b q hb ihq =>
              have heb : actSiteAll (fun x => if x ∈ insert b q then W x else 1) v =
                  actOneSite b (W b) (actSiteAll (fun x => if x ∈ q then W x else 1) v) := by
                rw [← hone_eq]; dsimp [one]; rw [actSiteAll_mul]; congr 1; funext x
                by_cases hx : x = b
                · subst hx; simp [hb]
                · simp [hx]
              rw [heb]
              exact (actOneSite_norm_sq_le b (W b) zero_le_one (by simpa using hW b) _).trans (by simpa using ihq)
          exact this t
        exact (Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg d)))).trans_eq
          (by rw [Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd])
      linarith only [htri, ht1, ht2]
  have h := hsub Finset.univ
  simp only [Finset.mem_univ, ite_true, Finset.card_univ] at h
  exact h

/-! ### 2. Conjugated matrix `hMat` and `vNorm` bounds -/

/-- Conjugated local `SU(2)` matrix `R(x, ω)ᴴ * su2(α, β, γ) * R(x, ω)`. -/
noncomputable def hMat (x : ℝ) (ω : ℂ) (α β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (rotMat x ω)ᴴ * su2 α β γ * rotMat x ω

/-- Norm of the off-identity part of `su2(α, β, γ)`: `√(1 - cos² α cos² β)`. -/
noncomputable def vNorm (α β : ℝ) : ℝ :=
  Real.sqrt (Real.sin α ^ 2 + (Real.cos α * Real.sin β) ^ 2)

lemma vNorm_nonneg (α β : ℝ) : 0 ≤ vNorm α β := Real.sqrt_nonneg _

lemma vNorm_sq (α β : ℝ) : vNorm α β ^ 2 = Real.sin α ^ 2 + (Real.cos α * Real.sin β) ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma vNorm_sq_eq (α β : ℝ) : vNorm α β ^ 2 = 1 - (Real.cos α * Real.cos β) ^ 2 := by
  rw [vNorm_sq]
  linear_combination (Real.cos α ^ 2) * Real.cos_sq_add_sin_sq β + Real.cos_sq_add_sin_sq α

lemma vNorm_le_one (α β : ℝ) : vNorm α β ≤ 1 := by
  have : vNorm α β ^ 2 ≤ 1 := by rw [vNorm_sq_eq]; linarith [sq_nonneg (Real.cos α * Real.cos β)]
  nlinarith [vNorm_nonneg α β]

lemma hMat_00 (x : ℝ) (ω : ℂ) (α β γ : ℝ) : hMat x ω α β γ 0 0 = polyF x ω α β γ := by
  rw [← rotMat_quad_eq_polyF]
  unfold hMat
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring

lemma su2_unitary (α β γ : ℝ) : (su2 α β γ)ᴴ * su2 α β γ = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : ∀ t : ℝ, star (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-Complex.I * (t : ℂ)) := fun t => by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have h2 : ∀ t : ℝ, star (Complex.exp (-Complex.I * (t : ℂ))) = Complex.exp (Complex.I * (t : ℂ)) := fun t => by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
  have he : ∀ t : ℝ, Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) = 1 := fun t => by
    rw [← Complex.exp_add, show -Complex.I * (t : ℂ) + Complex.I * (t : ℂ) = 0 by ring, Complex.exp_zero]
  have he' : ∀ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (t : ℂ)) = 1 := fun t => by
    rw [mul_comm]; exact he t
  have h00 : su2 α β γ 0 0 = (Real.cos α : ℂ) * Complex.exp (Complex.I * ↑β) := rfl
  have h01 : su2 α β γ 0 1 = -(Real.sin α : ℂ) * Complex.exp (-Complex.I * ↑γ) := rfl
  have h10 : su2 α β γ 1 0 = (Real.sin α : ℂ) * Complex.exp (Complex.I * ↑γ) := rfl
  have h11 : su2 α β γ 1 1 = (Real.cos α : ℂ) * Complex.exp (-Complex.I * ↑β) := rfl
  have hcr : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => Complex.conj_ofReal r
  have hc00 : star (su2 α β γ 0 0) = (Real.cos α : ℂ) * Complex.exp (-Complex.I * ↑β) := by
    rw [h00, star_mul', hcr, h1, mul_comm]
  have hc01 : star (su2 α β γ 0 1) = -(Real.sin α : ℂ) * Complex.exp (Complex.I * ↑γ) := by
    rw [h01, star_mul', star_neg, hcr, h2, mul_comm]
  have hc10 : star (su2 α β γ 1 0) = (Real.sin α : ℂ) * Complex.exp (-Complex.I * ↑γ) := by
    rw [h10, star_mul', hcr, h1, mul_comm]
  have hc11 : star (su2 α β γ 1 1) = (Real.cos α : ℂ) * Complex.exp (Complex.I * ↑β) := by
    rw [h11, star_mul', hcr, h2, mul_comm]
  change star (su2 α β γ 0 i) * su2 α β γ 0 j + star (su2 α β γ 1 i) * su2 α β γ 1 j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
  cases i with | mk a ha => cases j with | mk b hb =>
  interval_cases a <;> interval_cases b
  · change star (su2 α β γ 0 0) * su2 α β γ 0 0 + star (su2 α β γ 1 0) * su2 α β γ 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    rw [hc00, h00, hc10, h10, Matrix.one_apply_eq]
    calc _ = (Real.cos α : ℂ) ^ 2 * (Complex.exp (-Complex.I * ↑β) * Complex.exp (Complex.I * ↑β)) +
              (Real.sin α : ℂ) ^ 2 * (Complex.exp (-Complex.I * ↑γ) * Complex.exp (Complex.I * ↑γ)) := by ring
      _ = (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 := by rw [he, he]; ring
      _ = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq α
  · change star (su2 α β γ 0 0) * su2 α β γ 0 1 + star (su2 α β γ 1 0) * su2 α β γ 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    rw [hc00, h01, hc10, h11, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]; ring
  · change star (su2 α β γ 0 1) * su2 α β γ 0 0 + star (su2 α β γ 1 1) * su2 α β γ 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    rw [hc01, h00, hc11, h10, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]; ring
  · change star (su2 α β γ 0 1) * su2 α β γ 0 1 + star (su2 α β γ 1 1) * su2 α β γ 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    rw [hc01, h01, hc11, h11, Matrix.one_apply_eq]
    calc _ = (Real.sin α : ℂ) ^ 2 * (Complex.exp (Complex.I * ↑γ) * Complex.exp (-Complex.I * ↑γ)) +
              (Real.cos α : ℂ) ^ 2 * (Complex.exp (Complex.I * ↑β) * Complex.exp (-Complex.I * ↑β)) := by ring
      _ = (Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2 := by rw [he', he']; ring
      _ = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq α

lemma hMat_unitary {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {ω : ℂ} (hω : ‖ω‖ = 1) (α β γ : ℝ) :
    (hMat x ω α β γ)ᴴ * hMat x ω α β γ = 1 := by
  have hR := rotMat_unitary hx0 hx1 hω
  have hRR : rotMat x ω * (rotMat x ω)ᴴ = 1 := mul_eq_one_comm.mpr hR
  have hg := su2_unitary α β γ
  unfold hMat
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rotMat x ω) (rotMat x ω)ᴴ, hRR, Matrix.one_mul,
    ← Matrix.mul_assoc (su2 α β γ)ᴴ (su2 α β γ), hg, Matrix.one_mul, hR]

lemma hMat_11 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {ω : ℂ} (hω : ‖ω‖ = 1) (α β γ : ℝ) :
    hMat x ω α β γ 1 1 = star (polyF x ω α β γ) := by
  have hR := rotMat_unitary hx0 hx1 hω
  have hRR : rotMat x ω * (rotMat x ω)ᴴ = 1 := mul_eq_one_comm.mpr hR
  have hdetR : (rotMat x ω).det = 1 := by
    rw [Matrix.det_fin_two]; exact rotMat_det hx0 hx1 hω
  have hdetG : (su2 α β γ).det = 1 := by
    rw [Matrix.det_fin_two]; exact su2_det α β γ
  have hdetH : (hMat x ω α β γ).det = 1 := by
    unfold hMat; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hdetR, hdetG]; simp
  have hu := hMat_unitary hx0 hx1 hω α β γ
  have h00 := congrFun (congrFun hu 0) 0
  have h10 := congrFun (congrFun hu 1) 0
  have h01 := congrFun (congrFun hu 0) 1
  have h11 := congrFun (congrFun hu 1) 1
  rw [Matrix.det_fin_two] at hdetH
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h00 h10 h01 h11
  rw [← hMat_00]
  set a := hMat x ω α β γ 0 0; set b := hMat x ω α β γ 0 1
  set c := hMat x ω α β γ 1 0; set d := hMat x ω α β γ 1 1
  have hinv : d = star a := by
    have := congrArg (fun z => star a * z) hdetH
    have heq : star a * (a * d - b * c) = (star a * a + star c * c) * d - c * (star a * b + star c * d) := by ring
    rw [heq, h00, h01] at this; simpa using this
  exact hinv

lemma hMat_10 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {ω : ℂ} (hω : ‖ω‖ = 1) (α β γ : ℝ) :
    hMat x ω α β γ 1 0 = -star (hMat x ω α β γ 0 1) := by
  have hu := hMat_unitary hx0 hx1 hω α β γ
  have hdetR : (rotMat x ω).det = 1 := by rw [Matrix.det_fin_two]; exact rotMat_det hx0 hx1 hω
  have hdetG : (su2 α β γ).det = 1 := by rw [Matrix.det_fin_two]; exact su2_det α β γ
  have hdetH : (hMat x ω α β γ).det = 1 := by
    unfold hMat; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hdetR, hdetG]; simp
  rw [Matrix.det_fin_two] at hdetH
  have h01 := congrFun (congrFun hu 0) 1
  have h11 := congrFun (congrFun hu 1) 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01 h11
  set a := hMat x ω α β γ 0 0; set b := hMat x ω α β γ 0 1
  set c := hMat x ω α β γ 1 0; set d := hMat x ω α β γ 1 1
  have h10 := congrFun (congrFun hu 1) 0
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h10
  have hsb := congrArg (fun z => star b * z) hdetH
  change star b * (a * d - b * c) = star b * 1 at hsb
  rw [mul_one] at hsb
  linear_combination d * h10 - c * h11 - hsb

lemma hMat_01_norm_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {ω : ℂ} (hω : ‖ω‖ = 1) (α β γ : ℝ) :
    ‖hMat x ω α β γ 0 1‖ ≤ vNorm α β := by
  have hu := hMat_unitary hx0 hx1 hω α β γ
  have h01 := congrFun (congrFun hu 1) 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h01
  have hsq : ‖hMat x ω α β γ 0 1‖ ^ 2 + ‖hMat x ω α β γ 1 1‖ ^ 2 = 1 := by
    have := congrArg Complex.re h01
    simp only [Complex.add_re, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq] at this
    exact this
  rw [hMat_11 hx0 hx1 hω, norm_star, polyF_norm_sq x hx0 hx1 ω hω] at hsq
  have hle : ‖hMat x ω α β γ 0 1‖ ^ 2 ≤ vNorm α β ^ 2 := by
    rw [vNorm_sq_eq]; linarith [sq_nonneg ((1 - 2 * x) * Real.cos α * Real.sin β -
      2 * Real.sqrt (x * (1 - x)) * Real.sin α * (ω.im * Real.cos γ - ω.re * Real.sin γ))]
  nlinarith [norm_nonneg (hMat x ω α β γ 0 1), vNorm_nonneg α β]

private lemma hMat_M_norm (α β γ : ℝ) (z : Fin 2 → ℂ) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := su2 α β γ - (Real.cos α * Real.cos β : ℂ) • 1
    ∑ a : Fin 2, ‖(M *ᵥ z) a‖ ^ 2 = vNorm α β ^ 2 * ∑ a : Fin 2, ‖z a‖ ^ 2 := by
  intro M
  have hM00 : M 0 0 = Complex.I * (Real.cos α * Real.sin β : ℂ) := by
    change (Real.cos α : ℂ) * Complex.exp (Complex.I * ↑β) - (Real.cos α * Real.cos β : ℂ) * 1 = _
    rw [mul_one, show Complex.I * (β : ℂ) = (β : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hM11 : M 1 1 = -Complex.I * (Real.cos α * Real.sin β : ℂ) := by
    change (Real.cos α : ℂ) * Complex.exp (-Complex.I * ↑β) - (Real.cos α * Real.cos β : ℂ) * 1 = _
    rw [mul_one, show -Complex.I * (β : ℂ) = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hM01 : M 0 1 = -(Real.sin α : ℂ) * Complex.exp (-Complex.I * ↑γ) := by
    change -(Real.sin α : ℂ) * Complex.exp (-Complex.I * ↑γ) - (Real.cos α * Real.cos β : ℂ) * 0 = _
    ring
  have hM10 : M 1 0 = (Real.sin α : ℂ) * Complex.exp (Complex.I * ↑γ) := by
    change (Real.sin α : ℂ) * Complex.exp (Complex.I * ↑γ) - (Real.cos α * Real.cos β : ℂ) * 0 = _
    ring
  have hMM : Mᴴ * M = ((vNorm α β ^ 2 : ℝ) : ℂ) • 1 := by
    have hs1 : star (Complex.exp (Complex.I * ↑γ)) = Complex.exp (-Complex.I * ↑γ) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hs2 : star (Complex.exp (-Complex.I * ↑γ)) = Complex.exp (Complex.I * ↑γ) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
    have he : Complex.exp (-Complex.I * ↑γ) * Complex.exp (Complex.I * ↑γ) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (γ : ℂ) + Complex.I * ↑γ = 0 by ring, Complex.exp_zero]
    have hcr : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => Complex.conj_ofReal r
    have hc00 : star (M 0 0) = -Complex.I * (Real.cos α * Real.sin β : ℂ) := by
      rw [hM00, star_mul', star_mul', Complex.star_def, Complex.conj_I, ← Complex.star_def, hcr, hcr]
    have hc11 : star (M 1 1) = Complex.I * (Real.cos α * Real.sin β : ℂ) := by
      rw [hM11, star_mul', star_mul', star_neg, Complex.star_def, Complex.conj_I, ← Complex.star_def, hcr, hcr]; ring
    have hc01 : star (M 0 1) = -(Real.sin α : ℂ) * Complex.exp (Complex.I * ↑γ) := by
      rw [hM01, star_mul', star_neg, hcr, hs2, mul_comm]
    have hc10 : star (M 1 0) = (Real.sin α : ℂ) * Complex.exp (-Complex.I * ↑γ) := by
      rw [hM10, star_mul', hcr, hs1, mul_comm]
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    cases a with | mk a ha => cases b with | mk b hb =>
    interval_cases a <;> interval_cases b
    · change star (M 0 0) * M 0 0 + star (M 1 0) * M 1 0 = ((vNorm α β ^ 2 : ℝ) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0
      rw [hc00, hM00, hc10, hM10, Matrix.one_apply_eq, mul_one, vNorm_sq, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_mul]
      calc _ = (-(Complex.I ^ 2)) * ((Real.cos α : ℂ) * (Real.sin β : ℂ)) ^ 2 +
                (Real.sin α : ℂ) ^ 2 * (Complex.exp (-Complex.I * ↑γ) * Complex.exp (Complex.I * ↑γ)) := by ring
        _ = _ := by rw [Complex.I_sq, he]; ring
    · change star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1 = ((vNorm α β ^ 2 : ℝ) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1
      rw [hc00, hM01, hc10, hM11, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero]; ring
    · change star (M 0 1) * M 0 0 + star (M 1 1) * M 1 0 = ((vNorm α β ^ 2 : ℝ) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0
      rw [hc01, hM00, hc11, hM10, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero]; ring
    · change star (M 0 1) * M 0 1 + star (M 1 1) * M 1 1 = ((vNorm α β ^ 2 : ℝ) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1
      rw [hc01, hM01, hc11, hM11, Matrix.one_apply_eq, mul_one, vNorm_sq, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_mul]
      calc _ = (Real.sin α : ℂ) ^ 2 * (Complex.exp (-Complex.I * ↑γ) * Complex.exp (Complex.I * ↑γ)) +
                (-(Complex.I ^ 2)) * ((Real.cos α : ℂ) * (Real.sin β : ℂ)) ^ 2 := by ring
        _ = _ := by rw [Complex.I_sq, he]; ring
  have hre := congrArg Complex.re (show ∑ a : Fin 2, star ((M *ᵥ z) a) * (M *ᵥ z) a =
      ((vNorm α β ^ 2 : ℝ) : ℂ) * ∑ a : Fin 2, star (z a) * z a by
    calc ∑ a : Fin 2, star ((M *ᵥ z) a) * (M *ᵥ z) a = dotProduct (star (M *ᵥ z)) (M *ᵥ z) := rfl
      _ = dotProduct (star z) ((Mᴴ * M) *ᵥ z) := by
            simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Fin.sum_univ_two, Pi.star_apply, star_add, star_mul']; ring
      _ = _ := by rw [hMM, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]; rfl)
  simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.star_def, mul_comm (starRingEnd ℂ _),
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre
  exact hre

private lemma mat2_unit_norm_eq (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) (z : Fin 2 → ℂ) :
    ∑ a, ‖(U *ᵥ z) a‖ ^ 2 = ∑ a, ‖z a‖ ^ 2 := by
  have hre := congrArg Complex.re (show ∑ a : Fin 2, star ((U *ᵥ z) a) * (U *ᵥ z) a =
      ∑ a : Fin 2, star (z a) * z a by
    calc ∑ a : Fin 2, star ((U *ᵥ z) a) * (U *ᵥ z) a = dotProduct (star (U *ᵥ z)) (U *ᵥ z) := rfl
      _ = dotProduct (star z) ((Uᴴ * U) *ᵥ z) := by
            simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Fin.sum_univ_two, Pi.star_apply, star_add, star_mul']; ring
      _ = _ := by rw [hU, Matrix.one_mulVec]; rfl)
  simp only [Complex.re_sum, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre
  exact hre

private lemma rotMat_diff_norm_le {x : ℝ} (hx1 : x ≤ 1) {ω1 ω2 : ℂ} (z : Fin 2 → ℂ) :
    let D : Matrix (Fin 2) (Fin 2) ℂ := rotMat x ω1 - rotMat x ω2
    ∑ a, ‖(D *ᵥ z) a‖ ^ 2 ≤ ‖ω1 - ω2‖ ^ 2 * ∑ a, ‖z a‖ ^ 2 ∧
    ∑ a, ‖(Dᴴ *ᵥ z) a‖ ^ 2 ≤ ‖ω1 - ω2‖ ^ 2 * ∑ a, ‖z a‖ ^ 2 := by
  intro D
  have h00 : D 0 0 = 0 := by simp [D, rotMat]
  have h11 : D 1 1 = 0 := by simp [D, rotMat]
  have h01 : ‖D 0 1‖ ≤ ‖ω1 - ω2‖ := by
    change ‖-(Real.sqrt x : ℂ) * star ω1 - -(Real.sqrt x : ℂ) * star ω2‖ ≤ ‖ω1 - ω2‖
    rw [show -(Real.sqrt x : ℂ) * star ω1 - -(Real.sqrt x : ℂ) * star ω2 =
        (Real.sqrt x : ℂ) * star (ω2 - ω1) by rw [star_sub]; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_star, norm_sub_rev]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hx1)
  have h10 : ‖D 1 0‖ ≤ ‖ω1 - ω2‖ := by
    change ‖(Real.sqrt x : ℂ) * ω1 - (Real.sqrt x : ℂ) * ω2‖ ≤ ‖ω1 - ω2‖
    rw [show (Real.sqrt x : ℂ) * ω1 - (Real.sqrt x : ℂ) * ω2 = (Real.sqrt x : ℂ) * (ω1 - ω2) by ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hx1)
  constructor
  · simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, h00, h11, zero_mul, zero_add, add_zero, norm_mul, mul_pow]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h01 2, pow_le_pow_left₀ (norm_nonneg _) h10 2, sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖]
  · simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, h00, h11, star_zero, zero_mul, zero_add, add_zero, norm_mul, norm_star, mul_pow]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h01 2, pow_le_pow_left₀ (norm_nonneg _) h10 2, sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖]

private lemma mat2_entry_le_op (A : Matrix (Fin 2) (Fin 2) ℂ) (i0 j0 : Fin 2) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ z : Fin 2 → ℂ, ∑ a, ‖(A *ᵥ z) a‖ ^ 2 ≤ C ^ 2 * ∑ a, ‖z a‖ ^ 2) : ‖A i0 j0‖ ≤ C := by
  let ej : Fin 2 → ℂ := Pi.single j0 1
  have h1 : ‖A i0 j0‖ ^ 2 ≤ ∑ a : Fin 2, ‖(A *ᵥ ej) a‖ ^ 2 := by
    have hi : (A *ᵥ ej) i0 = A i0 j0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ej]
      rcases Fin.eq_zero_or_eq_succ j0 with rfl | ⟨j', rfl⟩
      · simp
      · rw [Fin.eq_zero j']; simp
    calc ‖A i0 j0‖ ^ 2 = ‖(A *ᵥ ej) i0‖ ^ 2 := by rw [hi]
      _ ≤ _ := Finset.single_le_sum (f := fun a : Fin 2 => ‖(A *ᵥ ej) a‖ ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ i0)
  have h2 : ∑ a : Fin 2, ‖ej a‖ ^ 2 = 1 := by
    simp only [Fin.sum_univ_two, ej]
    rcases Fin.eq_zero_or_eq_succ j0 with rfl | ⟨j', rfl⟩
    · simp
    · rw [Fin.eq_zero j']; simp
  have h3 := hA ej; rw [h2, mul_one] at h3
  nlinarith [h1, h3, norm_nonneg (A i0 j0), hC]

private lemma hMat_diff_u12 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {ω1 ω2 : ℂ}
    (hω1 : ‖ω1‖ = 1) (hω2 : ‖ω2‖ = 1) (α β γ : ℝ) (z : Fin 2 → ℂ) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := su2 α β γ - (Real.cos α * Real.cos β : ℂ) • 1
    let D : Matrix (Fin 2) (Fin 2) ℂ := rotMat x ω1 - rotMat x ω2
    ∑ a, ‖((Dᴴ * M * rotMat x ω1) *ᵥ z) a‖ ^ 2 ≤ (‖ω1 - ω2‖ * vNorm α β) ^ 2 * ∑ a, ‖z a‖ ^ 2 ∧
    ∑ a, ‖(((rotMat x ω2)ᴴ * M * D) *ᵥ z) a‖ ^ 2 ≤ (‖ω1 - ω2‖ * vNorm α β) ^ 2 * ∑ a, ‖z a‖ ^ 2 := by
  intro M D
  constructor
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    calc _ ≤ ‖ω1 - ω2‖ ^ 2 * ∑ a, ‖((M *ᵥ (rotMat x ω1 *ᵥ z)) a)‖ ^ 2 := (rotMat_diff_norm_le hx1 _).2
      _ = ‖ω1 - ω2‖ ^ 2 * (vNorm α β ^ 2 * ∑ a, ‖(rotMat x ω1 *ᵥ z) a‖ ^ 2) := by rw [hMat_M_norm α β γ]
      _ = ‖ω1 - ω2‖ ^ 2 * (vNorm α β ^ 2 * ∑ a, ‖z a‖ ^ 2) := by rw [mat2_unit_norm_eq _ (rotMat_unitary hx0 hx1 hω1)]
      _ = _ := by ring
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hR2 : ((rotMat x ω2)ᴴ)ᴴ * (rotMat x ω2)ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mpr (rotMat_unitary hx0 hx1 hω2)
    calc _ = ∑ a, ‖(M *ᵥ (D *ᵥ z)) a‖ ^ 2 := mat2_unit_norm_eq _ hR2 _
      _ = vNorm α β ^ 2 * ∑ a, ‖(D *ᵥ z) a‖ ^ 2 := hMat_M_norm α β γ _
      _ ≤ vNorm α β ^ 2 * (‖ω1 - ω2‖ ^ 2 * ∑ a, ‖z a‖ ^ 2) := mul_le_mul_of_nonneg_left (rotMat_diff_norm_le hx1 z).1 (sq_nonneg _)
      _ = _ := by ring

lemma hMat_entry_diff_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {ω1 ω2 : ℂ}
    (hω1 : ‖ω1‖ = 1) (hω2 : ‖ω2‖ = 1) (α β γ : ℝ) (i j : Fin 2) :
    ‖hMat x ω1 α β γ i j - hMat x ω2 α β γ i j‖ ≤ 2 * ‖ω1 - ω2‖ * vNorm α β := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := su2 α β γ - (Real.cos α * Real.cos β : ℂ) • 1
  have hMR : ∀ ω, ‖ω‖ = 1 → hMat x ω α β γ = (Real.cos α * Real.cos β : ℂ) • 1 + (rotMat x ω)ᴴ * M * rotMat x ω := by
    intro ω hω; unfold hMat; dsimp [M]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      rotMat_unitary hx0 hx1 hω]; abel
  have hdiff : hMat x ω1 α β γ - hMat x ω2 α β γ =
      (rotMat x ω1 - rotMat x ω2)ᴴ * M * rotMat x ω1 + (rotMat x ω2)ᴴ * M * (rotMat x ω1 - rotMat x ω2) := by
    rw [hMR ω1 hω1, hMR ω2 hω2, add_sub_add_left_eq_sub]
    generalize rotMat x ω1 = R1; generalize rotMat x ω2 = R2; generalize M = M0
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
    abel
  let D : Matrix (Fin 2) (Fin 2) ℂ := rotMat x ω1 - rotMat x ω2
  rw [show hMat x ω1 α β γ i j - hMat x ω2 α β γ i j = (hMat x ω1 α β γ - hMat x ω2 α β γ) i j from rfl, hdiff]
  refine mat2_entry_le_op _ i j (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (vNorm_nonneg α β)) fun z => ?_
  obtain ⟨hu1, hu2⟩ := hMat_diff_u12 hx0 hx1 hω1 hω2 α β γ z
  let u1 : Fin 2 → ℂ := (Dᴴ * M * rotMat x ω1) *ᵥ z
  let u2 : Fin 2 → ℂ := ((rotMat x ω2)ᴴ * M * D) *ᵥ z
  have hpara : ∀ a, ‖u1 a + u2 a‖ ^ 2 ≤ 2 * (‖u1 a‖ ^ 2 + ‖u2 a‖ ^ 2) := fun a => by
    have h1 := norm_add_le (u1 a) (u2 a)
    nlinarith [sq_nonneg (‖u1 a‖ - ‖u2 a‖), norm_nonneg (u1 a + u2 a)]
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpara a
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have h1 : ∑ a, ‖((Dᴴ * M * rotMat x ω1 + (rotMat x ω2)ᴴ * M * D) *ᵥ z) a‖ ^ 2 = ∑ a, ‖u1 a + u2 a‖ ^ 2 := by
    rw [Matrix.add_mulVec]; rfl
  rw [h1]
  linarith only [hsum, hu1, hu2, show (2 * ‖ω1 - ω2‖ * vNorm α β) ^ 2 * ∑ a, ‖z a‖ ^ 2 =
    2 * ((‖ω1 - ω2‖ * vNorm α β) ^ 2 * ∑ a, ‖z a‖ ^ 2 + (‖ω1 - ω2‖ * vNorm α β) ^ 2 * ∑ a, ‖z a‖ ^ 2) by ring]

/-! ### 3. Block amplitude Schur bounds (`block_F_bounds`) -/

private lemma schur_card_sum {B : Type*} [Fintype B] [DecidableEq B]
    {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (A : Finset B) (hA : A.card = k) :
    ∑ A' ∈ Finset.univ.filter (fun S : Finset B => S.card = k), t ^ (A' \ A).card ≤
      (1 + (Fintype.card B : ℝ) * t) ^ k := by
  have hfib : ∑ A' ∈ Finset.univ.filter (fun S : Finset B => S.card = k), t ^ (A' \ A).card =
      ∑ r ∈ Finset.range (k + 1), ((Finset.univ.filter (fun S : Finset B => S.card = k ∧ (S \ A).card = r)).card : ℝ) * t ^ r := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset B => (S \ A).card)
      (fun S hS => Finset.mem_range.mpr (by
        have h1 : (S \ A).card ≤ S.card := Finset.card_le_card Finset.sdiff_subset
        have h2 : S.card = k := (Finset.mem_filter.mp hS).2
        exact Nat.lt_succ_of_le (h1.trans_eq h2)))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2], Finset.sum_const, nsmul_eq_mul]
    refine congrArg (· * t ^ r) (congrArg (Nat.cast ∘ Finset.card) (by ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]))
  rw [hfib, add_comm 1, add_pow]
  refine Finset.sum_le_sum fun r _ => ?_
  simp only [one_pow, mul_one, mul_pow]
  suffices hcard : (Finset.univ.filter (fun S : Finset B => S.card = k ∧ (S \ A).card = r)).card ≤
      Fintype.card B ^ r * k.choose r by
    have hr : ((Finset.univ.filter (fun S : Finset B => S.card = k ∧ (S \ A).card = r)).card : ℝ) ≤
        (Fintype.card B : ℝ) ^ r * (k.choose r : ℝ) := by exact_mod_cast hcard
    nlinarith [pow_nonneg ht r]
  -- Map `S ↦ (A \ S, S \ A)` where `|A \ S| = r` (`choose k r` choices) and `|S \ A| = r` (`≤ |B|^r` choices).
  let P1 := A.powersetCard r
  let P2 := Finset.univ.filter fun T : Finset B => T.card = r
  have h1 : (Finset.univ.filter (fun S : Finset B => S.card = k ∧ (S \ A).card = r)).card ≤ (P1 ×ˢ P2).card :=
    Finset.card_le_card_of_injOn (fun S => (A \ S, S \ A))
      (fun S hS => by
        obtain ⟨hSc, hSr⟩ := (Finset.mem_filter.mp hS).2
        have hAS : (A \ S).card = r := by
          have := Finset.card_sdiff_add_card_inter A S
          have h2 := Finset.card_sdiff_add_card_inter S A
          rw [Finset.inter_comm] at h2; omega
        exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hAS⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSr⟩⟩)
      (fun S1 _ S2 _ he => by
        have h1' : A \ S1 = A \ S2 := congrArg Prod.fst he
        have h2' : S1 \ A = S2 \ A := congrArg Prod.snd he
        ext x; by_cases hx : x ∈ A
        · have hh := Finset.ext_iff.mp h1' x; simpa [hx] using hh.not
        · have hh := Finset.ext_iff.mp h2' x; simpa [hx] using hh)
  have hP1 : P1.card = k.choose r := by dsimp [P1]; rw [Finset.card_powersetCard, hA]
  have hP2 : P2.card ≤ Fintype.card B ^ r := by
    have hsub : P2 ⊆ (Finset.univ : Finset (Fin r → B)).image (fun f => Finset.univ.image f) := by
      intro T hT
      have hTc : T.card = r := (Finset.mem_filter.mp hT).2
      let eq : Fin r ≃ T := (Fintype.equivFinOfCardEq (show Fintype.card T = r by rw [Fintype.card_coe, hTc])).symm
      exact Finset.mem_image.mpr ⟨fun i => (eq i).1, Finset.mem_univ _, by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (eq i).2, fun hx => ⟨eq.symm ⟨x, hx⟩, by simp⟩⟩⟩
    have hle : P2.card ≤ Fintype.card (Fin r → B) :=
      ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq (by rw [Finset.card_univ])
    simpa [Fintype.card_fun, Fintype.card_fin] using hle
  rw [Finset.card_product, hP1, mul_comm] at h1
  exact h1.trans (Nat.mul_le_mul_right _ hP2)

/-- Elementary `|a_u| ≥ 1/2` when `vNorm ≤ 1/2`. -/
lemma polyF_norm_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {ω : ℂ} (hω : ‖ω‖ = 1)
    {α β γ : ℝ} (hv : vNorm α β ≤ 1 / 2) :
    1 / 2 ≤ ‖polyF x ω α β γ‖ := by
  have h1 : (Real.cos α * Real.cos β) ^ 2 ≤ ‖polyF x ω α β γ‖ ^ 2 := by
    rw [polyF_norm_sq x hx0 hx1 ω hω]; linarith [sq_nonneg ((1 - 2 * x) * Real.cos α * Real.sin β -
      2 * Real.sqrt (x * (1 - x)) * Real.sin α * (ω.im * Real.cos γ - ω.re * Real.sin γ))]
  have h2 : 3 / 4 ≤ (Real.cos α * Real.cos β) ^ 2 := by
    have := vNorm_sq_eq α β; nlinarith [vNorm_nonneg α β, hv]
  nlinarith [norm_nonneg (polyF x ω α β γ)]

private lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hfx : 0 ≤ f x := hf x (Finset.mem_insert_self _ _)
    have hft : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg x (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hft (hfx.trans (hfg x (Finset.mem_insert_self _ _)))

private lemma htel_prod_sub {ι : Type*} (s : Finset ι) (f g : ι → ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ a) (hg : ∀ i ∈ s, ‖g i‖ ≤ a) (hfg : ∀ i ∈ s, ‖f i - g i‖ ≤ b) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ (s.card : ℝ) * b * a ^ (s.card - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have hsplit : f x * ∏ i ∈ t, f i - g x * ∏ i ∈ t, g i =
        (f x - g x) * ∏ i ∈ t, f i + g x * ((∏ i ∈ t, f i) - ∏ i ∈ t, g i) := by ring
    rw [hsplit]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖f x - g x‖ * ‖∏ i ∈ t, f i‖ ≤ b * a ^ t.card := by
      rw [norm_prod]
      have hpr : ∏ i ∈ t, ‖f i‖ ≤ a ^ t.card :=
        (prod_le_prod_nn t (fun i => ‖f i‖) (fun _ => a)
          (fun _ _ => norm_nonneg _) fun i hi => hf i (Finset.mem_insert_of_mem hi)).trans_eq
          (Finset.prod_const a)
      exact mul_le_mul (hfg x (Finset.mem_insert_self _ _)) hpr (Finset.prod_nonneg fun _ _ => norm_nonneg _) hb
    have h2 : ‖g x‖ * ‖(∏ i ∈ t, f i) - ∏ i ∈ t, g i‖ ≤ (t.card : ℝ) * b * a ^ t.card := by
      have iht := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      cases hc : t.card with
      | zero =>
        have ht0 : t = ∅ := Finset.card_eq_zero.mp hc
        subst ht0; simp
      | succ n =>
        rw [hc] at iht
        change ‖(∏ i ∈ t, f i) - ∏ i ∈ t, g i‖ ≤ ((n + 1 : ℕ) : ℝ) * b * a ^ n at iht
        calc ‖g x‖ * ‖(∏ i ∈ t, f i) - ∏ i ∈ t, g i‖
            ≤ a * (((n + 1 : ℕ) : ℝ) * b * a ^ n) :=
                mul_le_mul (hg x (Finset.mem_insert_self _ _)) iht (norm_nonneg _) ha
          _ = ((n + 1 : ℕ) : ℝ) * b * a ^ (n + 1) := by rw [pow_succ]; ring
    rw [Nat.add_sub_cancel]; push_cast; linarith only [h1, h2]

private lemma block_F_schur {B : Type*} [Fintype B] [DecidableEq B]
    {k : ℕ} (φ : Finset B → ℝ) (K : Finset B → Finset B → ℂ) (w : ℕ → ℝ)
    (hw : ∀ r, 0 ≤ w r)
    (hK : ∀ A' A, A'.card = k → A.card = k → ‖K A' A‖ ≤ w (A' \ A).card) :
    ‖∑ A' ∈ Finset.univ.filter (fun S : Finset B => S.card = k),
      ∑ A ∈ Finset.univ.filter (fun S : Finset B => S.card = k), (φ A' : ℂ) * (φ A : ℂ) * K A' A‖ ≤
    (∑ r ∈ Finset.range (k + 1), w r * (Fintype.card B : ℝ) ^ r * (k.choose r : ℝ)) *
      ∑ S : Finset B, φ S ^ 2 := by
  let S_k := Finset.univ.filter (fun S : Finset B => S.card = k)
  let mφ := ∑ S : Finset B, φ S ^ 2
  have h1 : ‖∑ A' ∈ S_k, ∑ A ∈ S_k, (φ A' : ℂ) * (φ A : ℂ) * K A' A‖ ≤
      ∑ A' ∈ S_k, ∑ A ∈ S_k, ((φ A' ^ 2 + φ A ^ 2) / 2) * w (A' \ A).card := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A' hA' =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun A hA => ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have ham : |φ A'| * |φ A| ≤ (φ A' ^ 2 + φ A ^ 2) / 2 := by
      nlinarith [sq_nonneg (|φ A'| - |φ A|), sq_abs (φ A'), sq_abs (φ A)]
    exact mul_le_mul ham (hK A' A (Finset.mem_filter.mp hA').2 (Finset.mem_filter.mp hA).2)
      (norm_nonneg _) (by positivity)
  have hcard_eq : ∀ A' A : Finset B, A'.card = k → A.card = k → (A' \ A).card = (A \ A').card := fun A' A h1' h2' => by
    have ha1 := Finset.card_sdiff_add_card_inter A' A
    have ha2 := Finset.card_sdiff_add_card_inter A A'
    rw [Finset.inter_comm] at ha2; omega
  have hsym : ∑ A' ∈ S_k, ∑ A ∈ S_k, ((φ A' ^ 2 + φ A ^ 2) / 2) * w (A' \ A).card =
      ∑ A' ∈ S_k, φ A' ^ 2 * ∑ A ∈ S_k, w (A' \ A).card := by
    simp_rw [add_div, add_mul, Finset.sum_add_distrib]
    have hswap : ∑ A' ∈ S_k, ∑ A ∈ S_k, (φ A ^ 2 / 2) * w (A' \ A).card =
        ∑ A' ∈ S_k, ∑ A ∈ S_k, (φ A' ^ 2 / 2) * w (A' \ A).card := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun A' hA' => by
        rw [hcard_eq A' A (Finset.mem_filter.mp hA').2 (Finset.mem_filter.mp hA).2]
    rw [hswap, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A' _ => by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hrow : ∀ A' ∈ S_k, ∑ A ∈ S_k, w (A' \ A).card ≤
      ∑ r ∈ Finset.range (k + 1), w r * (Fintype.card B : ℝ) ^ r * (k.choose r : ℝ) := fun A' hA' => by
    have hfib : ∑ A ∈ S_k, w (A' \ A).card = ∑ r ∈ Finset.range (k + 1),
        ((S_k.filter fun A => (A' \ A).card = r).card : ℝ) * w r := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun A => (A' \ A).card)
        (fun A _ => Finset.mem_range.mpr (by
          have h1 := Finset.card_le_card (Finset.sdiff_subset (s := A') (t := A))
          have h2 : A'.card = k := (Finset.mem_filter.mp hA').2
          exact Nat.lt_succ_of_le (h1.trans_eq h2)))]
      refine Finset.sum_congr rfl fun r _ => by
        rw [Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2], Finset.sum_const, nsmul_eq_mul]
    rw [hfib]; refine Finset.sum_le_sum fun r _ => ?_
    have hcb : (S_k.filter fun A => (A' \ A).card = r).card ≤ Fintype.card B ^ r * k.choose r := by
      let P1 := A'.powersetCard r
      let P2 := Finset.univ.filter fun T : Finset B => T.card = r
      have h1' : (S_k.filter fun A => (A' \ A).card = r).card ≤ (P1 ×ˢ P2).card :=
        Finset.card_le_card_of_injOn (fun A => (A' \ A, A \ A'))
          (fun A hA => by
            have hAc := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
            have hAr := (Finset.mem_filter.mp hA).2
            have hA'c := (Finset.mem_filter.mp hA').2
            exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hAr⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcard_eq A' A hA'c hAc).symm.trans hAr⟩⟩)
          (fun A1 _ A2 _ he => by
            have e1 := congrArg Prod.fst he; have e2 := congrArg Prod.snd he
            ext x; by_cases hx : x ∈ A'
            · have hh := Finset.ext_iff.mp e1 x; simpa [hx] using hh.not
            · have hh := Finset.ext_iff.mp e2 x; simpa [hx] using hh)
      have hP1 : P1.card = k.choose r := by dsimp [P1]; rw [Finset.card_powersetCard, (Finset.mem_filter.mp hA').2]
      have hP2 : P2.card ≤ Fintype.card B ^ r := by
        have hsub : P2 ⊆ (Finset.univ : Finset (Fin r → B)).image (fun f => Finset.univ.image f) := by
          intro T hT
          let eq : Fin r ≃ T := (Fintype.equivFinOfCardEq (show Fintype.card T = r by rw [Fintype.card_coe, (Finset.mem_filter.mp hT).2])).symm
          exact Finset.mem_image.mpr ⟨fun i => (eq i).1, Finset.mem_univ _, by
            ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi⟩ => hi ▸ (eq i).2, fun hx => ⟨eq.symm ⟨x, hx⟩, by simp⟩⟩⟩
        exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq (by simp)
      rw [Finset.card_product, hP1, mul_comm] at h1'
      exact h1'.trans (Nat.mul_le_mul_right _ hP2)
    have hcr : ((S_k.filter fun A => (A' \ A).card = r).card : ℝ) ≤ (Fintype.card B : ℝ) ^ r * (k.choose r : ℝ) := by
      exact_mod_cast hcb
    nlinarith [hw r]
  refine h1.trans ((le_of_eq hsym).trans ?_)
  calc _ ≤ ∑ A' ∈ S_k, φ A' ^ 2 * ∑ r ∈ Finset.range (k + 1), w r * (Fintype.card B : ℝ) ^ r * (k.choose r : ℝ) :=
          Finset.sum_le_sum fun A' hA' => mul_le_mul_of_nonneg_left (hrow A' hA') (sq_nonneg _)
    _ = (∑ r ∈ Finset.range (k + 1), w r * (Fintype.card B : ℝ) ^ r * (k.choose r : ℝ)) * ∑ A' ∈ S_k, φ A' ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun r _ => by have := hw r; positivity)

private lemma hrat_diff_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {ωu ωB : ℂ} (hωu : ‖ωu‖ = 1) (hωB : ‖ωB‖ = 1)
    {δB : ℝ} (hδB : ‖ωu - ωB‖ ≤ δB) (hδB_nn : 0 ≤ δB)
    {α β γ : ℝ} (hv : vNorm α β ≤ 1 / 2) (i j : Fin 2) :
    ‖hMat x ωu α β γ i j / polyF x ωu α β γ - hMat x ωB α β γ i j / polyF x ωB α β γ‖ ≤
    8 * δB * vNorm α β := by
  have hau := polyF_norm_ge_half hx0 hx1 hωu (γ := γ) hv
  have haB := polyF_norm_ge_half hx0 hx1 hωB (γ := γ) hv
  have hau_ne : polyF x ωu α β γ ≠ 0 := fun h => by rw [h, norm_zero] at hau; linarith
  have haB_ne : polyF x ωB α β γ ≠ 0 := fun h => by rw [h, norm_zero] at haB; linarith
  have hd_ij := hMat_entry_diff_le hx0 hx1 hωu hωB α β γ i j
  have hb_n : ‖hMat x ωB α β γ i j‖ ≤ 1 := by
    have hu := hMat_unitary hx0 hx1 hωB α β γ
    have h1 := congrFun (congrFun hu j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq] at hre
    cases i with | mk a ha =>
    interval_cases a
    · change ‖hMat x ωB α β γ 0 j‖ ≤ 1
      nlinarith [hre, sq_nonneg ‖hMat x ωB α β γ 0 j‖, sq_nonneg ‖hMat x ωB α β γ 1 j‖, norm_nonneg (hMat x ωB α β γ 0 j)]
    · change ‖hMat x ωB α β γ 1 j‖ ≤ 1
      nlinarith [hre, sq_nonneg ‖hMat x ωB α β γ 0 j‖, sq_nonneg ‖hMat x ωB α β γ 1 j‖, norm_nonneg (hMat x ωB α β γ 1 j)]
  have hrew : hMat x ωu α β γ i j / polyF x ωu α β γ - hMat x ωB α β γ i j / polyF x ωB α β γ =
      (hMat x ωu α β γ i j - hMat x ωB α β γ i j) / polyF x ωu α β γ +
      hMat x ωB α β γ i j * (polyF x ωB α β γ - polyF x ωu α β γ) /
        (polyF x ωu α β γ * polyF x ωB α β γ) := by
    field_simp [hau_ne, haB_ne]; ring
  rw [hrew]; refine (norm_add_le _ _).trans ?_
  have h1 : ‖(hMat x ωu α β γ i j - hMat x ωB α β γ i j) / polyF x ωu α β γ‖ ≤ 4 * δB * vNorm α β := by
    rw [norm_div]
    exact (div_le_iff₀ (by linarith)).mpr (by
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδB (by norm_num : (0 : ℝ) ≤ 2)) (vNorm_nonneg α β)
      linarith [hd_ij, h2, mul_le_mul_of_nonneg_right hau (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hδB_nn) (vNorm_nonneg α β))])
  have h00_t : ‖polyF x ωu α β γ - polyF x ωB α β γ‖ ≤ δB * vNorm α β := by
    rw [polyF_eq x hx0 hx1 ωu hωu, polyF_eq x hx0 hx1 ωB hωB]
    rw [show (Real.cos α * Real.cos β : ℂ) + Complex.I * _ - ((Real.cos α * Real.cos β : ℂ) + Complex.I * _) =
        Complex.I * (((-2 * Real.sqrt (x * (1 - x)) * Real.sin α *
          ((ωu.im - ωB.im) * Real.cos γ - (ωu.re - ωB.re) * Real.sin γ)) : ℝ) : ℂ) by push_cast; ring,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      show -2 * Real.sqrt (x * (1 - x)) = -(2 * Real.sqrt (x * (1 - x))) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
    have hs1 : 2 * Real.sqrt (x * (1 - x)) ≤ 1 := by nlinarith [Real.sq_sqrt (by nlinarith : 0 ≤ x * (1 - x)), sq_nonneg (x - 1 / 2)]
    have hs2 : |Real.sin α| ≤ vNorm α β := by
      have : Real.sin α ^ 2 ≤ vNorm α β ^ 2 := by rw [vNorm_sq]; linarith [sq_nonneg (Real.cos α * Real.sin β)]
      nlinarith [sq_abs (Real.sin α), abs_nonneg (Real.sin α), vNorm_nonneg α β]
    have hcs : |(ωu.im - ωB.im) * Real.cos γ - (ωu.re - ωB.re) * Real.sin γ| ≤ ‖ωu - ωB‖ := by
      have hsq : ((ωu.im - ωB.im) * Real.cos γ - (ωu.re - ωB.re) * Real.sin γ) ^ 2 ≤ ‖ωu - ωB‖ ^ 2 := by
        have hn : ‖ωu - ωB‖ ^ 2 = (ωu.re - ωB.re) ^ 2 + (ωu.im - ωB.im) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
        have := sq_nonneg ((ωu.re - ωB.re) * Real.cos γ + (ωu.im - ωB.im) * Real.sin γ)
        nlinarith [Real.sin_sq_add_cos_sq γ, hn]
      nlinarith [sq_abs ((ωu.im - ωB.im) * Real.cos γ - (ωu.re - ωB.re) * Real.sin γ),
        abs_nonneg ((ωu.im - ωB.im) * Real.cos γ - (ωu.re - ωB.re) * Real.sin γ), norm_nonneg (ωu - ωB)]
    calc _ ≤ (1 * vNorm α β) * δB := mul_le_mul (mul_le_mul hs1 hs2 (abs_nonneg _) zero_le_one)
            (hcs.trans hδB) (abs_nonneg _) (mul_nonneg zero_le_one (vNorm_nonneg α β))
      _ = δB * vNorm α β := by ring
  have h2 : ‖hMat x ωB α β γ i j * (polyF x ωB α β γ - polyF x ωu α β γ) /
        (polyF x ωu α β γ * polyF x ωB α β γ)‖ ≤ 4 * δB * vNorm α β := by
    rw [norm_div, norm_mul, norm_mul, norm_sub_rev]
    have hden : 1 / 4 ≤ ‖polyF x ωu α β γ‖ * ‖polyF x ωB α β γ‖ := by nlinarith [hau, haB]
    exact (div_le_iff₀ (by linarith)).mpr (by
      have hm2 : ‖hMat x ωB α β γ i j‖ * ‖polyF x ωu α β γ - polyF x ωB α β γ‖ ≤ δB * vNorm α β :=
        (mul_le_mul hb_n h00_t (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hd2 := mul_le_mul_of_nonneg_right hden (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hδB_nn) (vNorm_nonneg α β))
      linarith [hm2, hd2])
  linarith only [h1, h2]

private lemma hsum_w_bd (k cardB : ℕ) {δB v : ℝ} (hδB_nn : 0 ≤ δB) (hv_nn : 0 ≤ v) :
    let w : ℕ → ℝ := fun r => if r = 0 then 8 * (k : ℝ) * δB * v else 8 * (k : ℝ) * δB * (4 * v ^ 2) ^ r
    ∑ r ∈ Finset.range (k + 1), w r * (cardB : ℝ) ^ r * (k.choose r : ℝ) ≤
      8 * (k : ℝ) * δB * (v + (k : ℝ) * (4 * (cardB : ℝ) * v ^ 2) *
        (1 + 4 * (cardB : ℝ) * v ^ 2) ^ k) := by
  intro w
  set t : ℝ := 4 * (cardB : ℝ) * v ^ 2
  have hpos_t : 0 ≤ t := by positivity
  have hr_split : ∑ r ∈ Finset.range (k + 1), w r * (cardB : ℝ) ^ r * (k.choose r : ℝ) =
      8 * (k : ℝ) * δB * (v + ∑ r ∈ Finset.Ico 1 (k + 1), t ^ r * (k.choose r : ℝ)) := by
    rw [show Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    simp only [w, ite_true, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [mul_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : r ≠ 0 := by have := (Finset.mem_Ico.mp hr).1; omega
    rw [ite_eq_right hr1]; dsimp [t]; rw [mul_pow]; ring
  rw [hr_split]; refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg k)) hδB_nn)
  have hsub : ∑ r ∈ Finset.Ico 1 (k + 1), t ^ r * (k.choose r : ℝ) ≤ (k : ℝ) * t * (1 + t) ^ k := by
    cases k with
    | zero => simp
    | succ k' =>
      have hch : ∀ r ∈ Finset.Ico 1 (k' + 2),
          (r : ℝ) * ((k' + 1).choose r : ℝ) = ((k' + 1 : ℕ) : ℝ) * (k'.choose (r - 1) : ℝ) :=
        fun r hr => by
          have h1 := (Finset.mem_Ico.mp hr).1
          have := Nat.add_one_mul_choose_eq k' (r - 1)
          rw [show r - 1 + 1 = r by omega] at this
          have hmul_eq : r * (k' + 1).choose r = (k' + 1) * k'.choose (r - 1) := by
            rw [mul_comm r, ← this]
          exact_mod_cast hmul_eq
      calc ∑ r ∈ Finset.Ico 1 (k' + 2), t ^ r * ((k' + 1).choose r : ℝ)
          ≤ ∑ r ∈ Finset.Ico 1 (k' + 2), (r : ℝ) * ((k' + 1).choose r : ℝ) * t ^ r :=
              Finset.sum_le_sum fun r hr => by
                have h1 : (1 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Ico.mp hr).1
                have hnn : 0 ≤ ((k' + 1).choose r : ℝ) * t ^ r := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpos_t r)
                calc t ^ r * ((k' + 1).choose r : ℝ) = 1 * (((k' + 1).choose r : ℝ) * t ^ r) := by ring
                  _ ≤ (r : ℝ) * (((k' + 1).choose r : ℝ) * t ^ r) := mul_le_mul_of_nonneg_right h1 hnn
                  _ = (r : ℝ) * ((k' + 1).choose r : ℝ) * t ^ r := by ring
        _ = ((k' + 1 : ℕ) : ℝ) * t * ∑ r ∈ Finset.Ico 1 (k' + 2), t ^ (r - 1) * (k'.choose (r - 1) : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr => ?_
              rw [hch r hr, show t ^ r = t * t ^ (r - 1) by
                conv_lhs => rw [show r = (r - 1) + 1 by have := (Finset.mem_Ico.mp hr).1; omega, pow_succ]; ring]; ring
        _ = ((k' + 1 : ℕ) : ℝ) * t * (1 + t) ^ k' := by
              congr 1; rw [add_comm 1, add_pow]
              exact Finset.sum_bij (fun r _ => r - 1)
                (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega))
                (fun r1 h1 r2 h2 he => by have := (Finset.mem_Ico.mp h1).1; have := (Finset.mem_Ico.mp h2).1; omega)
                (fun j hj => ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
                (fun r _ => by simp only [one_pow, mul_one])
        _ ≤ ((k' + 1 : ℕ) : ℝ) * t * (1 + t) ^ (k' + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.le_succ k')) (by positivity)
  linarith only [hsub]

/-- Combined block amplitude bound (trivial, large-`vNorm`, Schur, and `rot_B` perturbation). -/
lemma block_F_bounds {B : Type*} [Fintype B] [DecidableEq B]
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ω : B → ℂ) (hω : ∀ u, ‖ω u‖ = 1) (ωB : ℂ) (hωB : ‖ωB‖ = 1)
    {δB : ℝ} (hδB : ∀ u, ‖ω u - ωB‖ ≤ δB) (hδB_nn : 0 ≤ δB)
    {k : ℕ} (hk : 2 * k + 1 ≤ Fintype.card B)
    (φ : Finset B → ℝ) (hsupp : ∀ S, S.card ≠ k → φ S = 0)
    (htop : LpB (fun S => (φ S : ℂ)) = 0)
    (α β γ : ℝ) :
    let φR : Finset B → ℂ := actSiteAll (fun u => rotMat x (ω u)) (fun S => (φ S : ℂ))
    let F : ℂ := cinnerB φR (actAllB (su2 α β γ) φR)
    let mφ : ℝ := ∑ S : Finset B, φ S ^ 2
    let v : ℝ := vNorm α β
    (‖F‖ ≤ mφ) ∧
    (∀ Ma : ℝ, 0 ≤ Ma → (∀ u, ‖polyF x (ω u) α β γ‖ ≤ Ma) →
      ‖F‖ ≤ (Fintype.card B : ℝ) ^ k * Ma ^ (Fintype.card B - 2 * k) * mφ) ∧
    (v ≤ 1 / 2 →
      ‖F‖ ≤ (∏ u : B, ‖polyF x (ω u) α β γ‖) * (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ k * mφ ∧
      ‖F - (∏ u : B, polyF x (ω u) α β γ) *
          (((polyF x ωB α β γ) ^ 2)⁻¹) ^ k * (mφ : ℂ)‖ ≤
        (∏ u : B, ‖polyF x (ω u) α β γ‖) *
          (8 * (k : ℝ) * δB * (v + (k : ℝ) * (4 * (Fintype.card B : ℝ) * v ^ 2) *
            (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ k)) * mφ) := by
  intro φR F mφ v
  have hm_nn : 0 ≤ mφ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hF_eq : F = cinnerB (fun S => (φ S : ℂ)) (actSiteAll (fun u => hMat x (ω u) α β γ) (fun S => (φ S : ℂ))) := by
    dsimp [F, φR]
    rw [show actAllB (su2 α β γ) (actSiteAll (fun u => rotMat x (ω u)) (fun S => (φ S : ℂ))) =
        actSiteAll (fun u => su2 α β γ * rotMat x (ω u)) (fun S => (φ S : ℂ)) from
      actSiteAll_mul (fun _ => su2 α β γ) _ _]
    have hswap : cinnerB (actSiteAll (fun u => rotMat x (ω u)) (fun S => (φ S : ℂ)))
          (actSiteAll (fun u => su2 α β γ * rotMat x (ω u)) (fun S => (φ S : ℂ))) =
        cinnerB (fun S => (φ S : ℂ))
          (actSiteAll (fun u => (rotMat x (ω u))ᴴ)
            (actSiteAll (fun u => su2 α β γ * rotMat x (ω u)) (fun S => (φ S : ℂ)))) := by
      have h0 := actSiteAll_conjTranspose_mul (fun u => (rotMat x (ω u))ᴴ) (fun S => (φ S : ℂ))
        (actSiteAll (fun u => su2 α β γ * rotMat x (ω u)) (fun S => (φ S : ℂ)))
      simp only [Matrix.conjTranspose_conjTranspose] at h0
      exact h0.symm
    rw [hswap, actSiteAll_mul]
    exact congrArg (fun W => cinnerB _ (actSiteAll W _))
      (funext fun u => (Matrix.mul_assoc (rotMat x (ω u))ᴴ (su2 α β γ) (rotMat x (ω u))).symm)
  have hF_exp : F = ∑ A' ∈ Finset.univ.filter (fun S : Finset B => S.card = k),
      ∑ A ∈ Finset.univ.filter (fun S : Finset B => S.card = k),
        (φ A' : ℂ) * (φ A : ℂ) * ∏ u : B, hMat x (ω u) α β γ (indB A' u) (indB A u) := by
    rw [hF_eq]; unfold cinnerB actSiteAll
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun S : Finset B => S.card = k))
      (fun A' _ hn => by simp [hsupp A' (fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))])]
    refine Finset.sum_congr rfl fun A' _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun S : Finset B => S.card = k))
      (fun A _ hn => by simp [hsupp A (fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))])]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Complex.star_def, Complex.conj_ofReal]; ring
  have htriv : ‖F‖ ≤ mφ := by
    have hself : (cinnerB φR φR).re = mφ := by
      have := actSiteAll_cinnerB (fun u => rotMat x (ω u)) (fun u => rotMat_unitary hx0 hx1 (hω u))
        (fun S => (φ S : ℂ)) (fun S => (φ S : ℂ))
      have hcm : (cinnerB (fun S => (φ S : ℂ)) (fun S => (φ S : ℂ))).re = mφ := by
        unfold cinnerB; dsimp [mφ]; rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun S _ => by rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, Complex.ofReal_re]
      exact (congrArg Complex.re this).trans hcm
    have hcs : ∀ (a b : Finset B → ℂ), ‖cinnerB a b‖ ≤ Real.sqrt (cinnerB a a).re * Real.sqrt (cinnerB b b).re := by
      intro a b; unfold cinnerB
      have h1 : ‖∑ S, star (a S) * b S‖ ≤ ∑ S, ‖a S‖ * ‖b S‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => by rw [norm_mul, norm_star])
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun S => ‖a S‖) (fun S => ‖b S‖)
      have hre : ∀ f : Finset B → ℂ, (∑ S, star (f S) * f S).re = ∑ S, ‖f S‖ ^ 2 := fun f => by
        rw [Complex.re_sum]; exact Finset.sum_congr rfl fun S _ => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hre a, hre b]
      have h3 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h3
      exact h1.trans h3
    have hunit : (cinnerB (actAllB (su2 α β γ) φR) (actAllB (su2 α β γ) φR)).re = mφ := by
      have := actSiteAll_cinnerB (fun _ => su2 α β γ) (fun _ => su2_unitary α β γ) φR φR
      exact (congrArg Complex.re this).trans hself
    dsimp [F]; refine (hcs _ _).trans_eq ?_
    rw [hself, hunit, Real.mul_self_sqrt hm_nn]
  refine ⟨htriv, fun Ma hMa hMa_bd => ?_, fun hv => ?_⟩
  · -- Large `vNorm` bound via trivial triangle inequality + `(min Ma 1)^(|B| - 2k)`.
    let Ma' : ℝ := min Ma 1
    have hMa'_nn : 0 ≤ Ma' := le_min hMa zero_le_one
    have hMa'_1 : Ma' ≤ 1 := min_le_right _ _
    have hMa'_bd : ∀ u, ‖polyF x (ω u) α β γ‖ ≤ Ma' := fun u =>
      le_min (hMa_bd u) (polyF_norm_le_one x hx0 hx1 (ω u) (hω u) α β γ)
    rw [hF_exp]
    have hpt : ∀ A' ∈ Finset.univ.filter (fun S : Finset B => S.card = k),
        ∀ A ∈ Finset.univ.filter (fun S : Finset B => S.card = k),
        ‖(φ A' : ℂ) * (φ A : ℂ) * ∏ u : B, hMat x (ω u) α β γ (indB A' u) (indB A u)‖ ≤
        |φ A'| * |φ A| * Ma ^ (Fintype.card B - 2 * k) := fun A' hA' A hA => by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_prod]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      let out := (A' ∪ A)ᶜ
      have hsplit : ∏ u : B, ‖hMat x (ω u) α β γ (indB A' u) (indB A u)‖ =
          (∏ u ∈ out, ‖hMat x (ω u) α β γ (indB A' u) (indB A u)‖) *
          (∏ u ∈ A' ∪ A, ‖hMat x (ω u) α β γ (indB A' u) (indB A u)‖) := by
        rw [← Finset.prod_compl_mul_prod (A' ∪ A)]
      rw [hsplit]
      have hout : ∏ u ∈ out, ‖hMat x (ω u) α β γ (indB A' u) (indB A u)‖ ≤ Ma' ^ out.card := by
        calc ∏ u ∈ out, ‖hMat x (ω u) α β γ (indB A' u) (indB A u)‖
            ≤ ∏ _u ∈ out, Ma' := prod_le_prod_nn out (fun u => ‖hMat x (ω u) α β γ (indB A' u) (indB A u)‖) (fun _ => Ma')
              (fun _ _ => norm_nonneg _) fun u hu => by
                have hna : u ∉ A' ∧ u ∉ A := by simpa [out] using Finset.mem_compl.mp hu
                simp only [indB, hna.1, hna.2, ite_false, hMat_00]; exact hMa'_bd u
          _ = Ma' ^ out.card := Finset.prod_const Ma'
      have hin : ∏ u ∈ A' ∪ A, ‖hMat x (ω u) α β γ (indB A' u) (indB A u)‖ ≤ 1 :=
        (prod_le_prod_nn (A' ∪ A) (fun u => ‖hMat x (ω u) α β γ (indB A' u) (indB A u)‖) (fun _ => (1 : ℝ))
          (fun _ _ => norm_nonneg _) fun u _ => by
          have hu := hMat_unitary hx0 hx1 (hω u) α β γ
          have h1 := congrFun (congrFun hu (indB A u)) (indB A u)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h1
          have hre := congrArg Complex.re h1
          simp only [Complex.add_re, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
            Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq] at hre
          have hsq : ‖hMat x (ω u) α β γ (indB A' u) (indB A u)‖ ^ 2 ≤ 1 := by
            cases hi : indB A' u with | mk n hn =>
            interval_cases n
            · change ‖hMat x (ω u) α β γ 0 (indB A u)‖ ^ 2 ≤ 1
              nlinarith [hre, sq_nonneg ‖hMat x (ω u) α β γ 0 (indB A u)‖, sq_nonneg ‖hMat x (ω u) α β γ 1 (indB A u)‖]
            · change ‖hMat x (ω u) α β γ 1 (indB A u)‖ ^ 2 ≤ 1
              nlinarith [hre, sq_nonneg ‖hMat x (ω u) α β γ 0 (indB A u)‖, sq_nonneg ‖hMat x (ω u) α β γ 1 (indB A u)‖]
          nlinarith [norm_nonneg (hMat x (ω u) α β γ (indB A' u) (indB A u))]
        ).trans_eq Finset.prod_const_one
      have hcard_out : Fintype.card B - 2 * k ≤ out.card := by
        have h1 : (A' ∪ A).card ≤ A'.card + A.card := Finset.card_union_le A' A
        have h2 := (Finset.mem_filter.mp hA').2; have h3 := (Finset.mem_filter.mp hA).2
        have h4 : out.card = Fintype.card B - (A' ∪ A).card := Finset.card_compl _
        omega
      calc _ ≤ Ma' ^ out.card * 1 := mul_le_mul hout hin (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hMa'_nn _)
        _ = Ma' ^ out.card := mul_one _
        _ ≤ Ma' ^ (Fintype.card B - 2 * k) := pow_le_pow_of_le_one hMa'_nn hMa'_1 hcard_out
        _ ≤ Ma ^ (Fintype.card B - 2 * k) := pow_le_pow_left₀ hMa'_nn (min_le_left _ _) _
    have hcs_s : (∑ A ∈ Finset.univ.filter (fun S : Finset B => S.card = k), |φ A|) ^ 2 ≤
        (Fintype.card B : ℝ) ^ k * mφ := by
      let S_k := Finset.univ.filter (fun S : Finset B => S.card = k)
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq S_k (fun _ => (1 : ℝ)) (fun A => |φ A|)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h1
      have hcard_le : S_k.card ≤ Fintype.card B ^ k := by
        have : S_k.card = (Fintype.card B).choose k := by
          rw [show S_k = Finset.univ.powersetCard k by ext S; simp [S_k], Finset.card_powersetCard, Finset.card_univ]
        rw [this]
        have h1 : (Fintype.card B).choose k ≤ (Fintype.card B).choose k * k.factorial :=
          Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
        have h2 : (Fintype.card B).choose k * k.factorial = (Fintype.card B).descFactorial k := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact h1.trans (h2.trans_le (Nat.descFactorial_le_pow _ _))
      have hcr : (S_k.card : ℝ) ≤ (Fintype.card B : ℝ) ^ k := by exact_mod_cast hcard_le
      have hm_sub : ∑ A ∈ S_k, φ A ^ 2 ≤ mφ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      exact h1.trans (mul_le_mul hcr hm_sub (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    calc ‖∑ A' ∈ _, ∑ A ∈ _, _‖
        ≤ ∑ A' ∈ _, ∑ A ∈ _, |φ A'| * |φ A| * Ma ^ (Fintype.card B - 2 * k) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun A' hA' =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun A hA => hpt A' hA' A hA))
      _ = (∑ A ∈ Finset.univ.filter (fun S : Finset B => S.card = k), |φ A|) ^ 2 * Ma ^ (Fintype.card B - 2 * k) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul, sq]
      _ ≤ ((Fintype.card B : ℝ) ^ k * mφ) * Ma ^ (Fintype.card B - 2 * k) :=
            mul_le_mul_of_nonneg_right hcs_s (pow_nonneg hMa _)
      _ = _ := by ring
  · -- Small `vNorm ≤ 1/2`: pull out `∏ a_u` and apply Schur's test!
    have ha_ge : ∀ u : B, 1 / 2 ≤ ‖polyF x (ω u) α β γ‖ :=
      fun u => polyF_norm_ge_half hx0 hx1 (hω u) hv
    have haB_ge : 1 / 2 ≤ ‖polyF x ωB α β γ‖ :=
      polyF_norm_ge_half hx0 hx1 hωB hv
    have ha_ne : ∀ u : B, polyF x (ω u) α β γ ≠ 0 := fun u h => by have := ha_ge u; rw [h, norm_zero] at this; linarith
    have haB_ne : polyF x ωB α β γ ≠ 0 := fun h => by rw [h, norm_zero] at haB_ge; linarith
    let pa : ℂ := ∏ u : B, polyF x (ω u) α β γ
    let pa_n : ℝ := ∏ u : B, ‖polyF x (ω u) α β γ‖
    have hpa_n : ‖pa‖ = pa_n := norm_prod _ _
    have hrel : ∀ (ω' : B → ℂ) (hω' : ∀ u, ‖ω' u‖ = 1) (A' A : Finset B),
        (∏ u : B, hMat x (ω' u) α β γ (indB A' u) (indB A u)) =
        (∏ u : B, polyF x (ω' u) α β γ) *
        (∏ u ∈ A' ∩ A, (star (polyF x (ω' u) α β γ) / polyF x (ω' u) α β γ)) *
        (∏ u ∈ A' \ A, (hMat x (ω' u) α β γ 1 0 / polyF x (ω' u) α β γ)) *
        (∏ u ∈ A \ A', (hMat x (ω' u) α β γ 0 1 / polyF x (ω' u) α β γ)) := fun ω' hω' A' A => by
      have hne' : ∀ u, polyF x (ω' u) α β γ ≠ 0 := fun u h => by
        have hge := polyF_norm_ge_half hx0 hx1 (hω' u) (γ := γ) hv; rw [h, norm_zero] at hge; norm_num at hge
      have h1 : ∀ u : B, hMat x (ω' u) α β γ (indB A' u) (indB A u) =
          polyF x (ω' u) α β γ *
          (if u ∈ A' ∩ A then star (polyF x (ω' u) α β γ) / polyF x (ω' u) α β γ
           else if u ∈ A' \ A then hMat x (ω' u) α β γ 1 0 / polyF x (ω' u) α β γ
           else if u ∈ A \ A' then hMat x (ω' u) α β γ 0 1 / polyF x (ω' u) α β γ
           else 1) := fun u => by
        by_cases h1 : u ∈ A' <;> by_cases h2 : u ∈ A
        · simp [indB, h1, h2, hMat_11 hx0 hx1 (hω' u), mul_div_cancel₀ _ (hne' u)]
        · simp [indB, h1, h2, mul_div_cancel₀ _ (hne' u)]
        · simp [indB, h1, h2, mul_div_cancel₀ _ (hne' u)]
        · simp [indB, h1, h2, hMat_00]
      simp_rw [h1, Finset.prod_mul_distrib]
      have hd1 : Disjoint (A' ∩ A) (A' \ A) := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hd2 : Disjoint (A' ∩ A ∪ A' \ A) (A \ A') := Finset.disjoint_left.mpr fun _ h1 h2 => by
        rcases Finset.mem_union.mp h1 with h | h
        · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h).1
        · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h).1
      let g : B → ℂ := fun u =>
        if u ∈ A' ∩ A then star (polyF x (ω' u) α β γ) / polyF x (ω' u) α β γ
        else if u ∈ A' \ A then hMat x (ω' u) α β γ 1 0 / polyF x (ω' u) α β γ
        else if u ∈ A \ A' then hMat x (ω' u) α β γ 0 1 / polyF x (ω' u) α β γ
        else 1
      change (∏ u : B, polyF x (ω' u) α β γ) * ∏ u : B, g u = _
      have hg_split : ∏ u : B, g u =
          (∏ u ∈ A' ∩ A, (star (polyF x (ω' u) α β γ) / polyF x (ω' u) α β γ)) *
          (∏ u ∈ A' \ A, (hMat x (ω' u) α β γ 1 0 / polyF x (ω' u) α β γ)) *
          (∏ u ∈ A \ A', (hMat x (ω' u) α β γ 0 1 / polyF x (ω' u) α β γ)) := by
        rw [← Finset.prod_compl_mul_prod (A' ∩ A ∪ A' \ A ∪ A \ A') g]
        have hout : ∏ u ∈ (A' ∩ A ∪ A' \ A ∪ A \ A')ᶜ, g u = 1 :=
          Finset.prod_eq_one fun u hu => by
            simp only [Finset.mem_compl, Finset.mem_union, not_or] at hu
            dsimp [g]; rw [ite_eq_right hu.1.1, ite_eq_right hu.1.2, ite_eq_right hu.2]
        rw [hout, one_mul, Finset.prod_union hd2, Finset.prod_union hd1]
        congr 1; congr 1
        · exact Finset.prod_congr rfl fun u hu => by dsimp [g]; simp [hu]
        · exact Finset.prod_congr rfl fun u hu => by
            have hna : u ∉ A' ∩ A := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mp h).2
            dsimp [g]; simp [hna, hu]
        · exact Finset.prod_congr rfl fun u hu => by
            have hn1 : u ∉ A' ∩ A := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mp h).1
            have hn2 : u ∉ A' \ A := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp h).1
            dsimp [g]; simp [hn1, hn2, hu]
      rw [hg_split]; ring
    let M : Finset B → Finset B → ℂ := fun A' A =>
      (∏ u ∈ A' ∩ A, (star (polyF x (ω u) α β γ) / polyF x (ω u) α β γ)) *
      (∏ u ∈ A' \ A, (hMat x (ω u) α β γ 1 0 / polyF x (ω u) α β γ)) *
      (∏ u ∈ A \ A', (hMat x (ω u) α β γ 0 1 / polyF x (ω u) α β γ))
    let MB : Finset B → Finset B → ℂ := fun A' A =>
      (∏ u ∈ A' ∩ A, (star (polyF x ωB α β γ) / polyF x ωB α β γ)) *
      (∏ u ∈ A' \ A, (hMat x ωB α β γ 1 0 / polyF x ωB α β γ)) *
      (∏ u ∈ A \ A', (hMat x ωB α β γ 0 1 / polyF x ωB α β γ))
    have hFB_eq : pa * (∑ A' ∈ Finset.univ.filter (fun S : Finset B => S.card = k),
        ∑ A ∈ Finset.univ.filter (fun S : Finset B => S.card = k), (φ A' : ℂ) * (φ A : ℂ) * MB A' A) =
        pa * (((polyF x ωB α β γ) ^ 2)⁻¹) ^ k * (mφ : ℂ) := by
      have hne : Nonempty B := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨a0⟩ := hne
      have hsw := actAllB_rot_swap (rotMat x ωB) (su2 α β γ) (rotMat_unitary hx0 hx1 hωB)
        (rotMat_det hx0 hx1 hωB) (su2_det α β γ) (by omega : 2 * k ≤ Fintype.card B)
        (fun S hS => by rw [hsupp S hS, Complex.ofReal_zero]) htop a0 a0
      have hsw0 : swapStateB a0 a0 (fun S : Finset B => (φ S : ℂ)) = fun S => (φ S : ℂ) := by
        funext S; unfold swapStateB; simp [Equiv.swap_self]
      have hswR : swapStateB a0 a0 (actAllB (rotMat x ωB) (fun S => (φ S : ℂ))) =
          actAllB (rotMat x ωB) (fun S => (φ S : ℂ)) := by funext S; unfold swapStateB; simp [Equiv.swap_self]
      rw [hsw0, hswR, rotMat_quad_eq_polyF] at hsw
      have hci : cinnerB (fun S => (φ S : ℂ)) (fun S => (φ S : ℂ)) = (mφ : ℂ) := by
        unfold cinnerB; dsimp [mφ]; rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun S _ => by rw [Complex.conj_ofReal, Complex.ofReal_pow, sq]
      rw [hci] at hsw
      have hleft : cinnerB (actAllB (rotMat x ωB) (fun S => (φ S : ℂ)))
            (actAllB (su2 α β γ) (actAllB (rotMat x ωB) (fun S => (φ S : ℂ)))) =
          (polyF x ωB α β γ) ^ (Fintype.card B) *
            ∑ A' ∈ Finset.univ.filter (fun S : Finset B => S.card = k),
              ∑ A ∈ Finset.univ.filter (fun S : Finset B => S.card = k), (φ A' : ℂ) * (φ A : ℂ) * MB A' A := by
        have hswap : cinnerB (actAllB (rotMat x ωB) (fun S => (φ S : ℂ)))
              (actAllB (su2 α β γ) (actAllB (rotMat x ωB) (fun S => (φ S : ℂ)))) =
            cinnerB (fun S => (φ S : ℂ))
              (actSiteAll (fun _ : B => hMat x ωB α β γ) (fun S => (φ S : ℂ))) := by
          change cinnerB (actSiteAll (fun _ => rotMat x ωB) (fun S => (φ S : ℂ)))
            (actSiteAll (fun _ => su2 α β γ) (actSiteAll (fun _ => rotMat x ωB) (fun S => (φ S : ℂ)))) = _
          rw [actSiteAll_mul (fun _ => su2 α β γ) (fun _ => rotMat x ωB) _]
          have h0 := actSiteAll_conjTranspose_mul (fun _ : B => (rotMat x ωB)ᴴ) (fun S => (φ S : ℂ))
            (actSiteAll (fun _ => su2 α β γ * rotMat x ωB) (fun S => (φ S : ℂ)))
          simp only [Matrix.conjTranspose_conjTranspose] at h0
          rw [← h0, actSiteAll_mul]
          exact congrArg (fun W => cinnerB _ (actSiteAll W _))
            (funext fun _ => (Matrix.mul_assoc (rotMat x ωB)ᴴ (su2 α β γ) (rotMat x ωB)).symm)
        rw [hswap]
        unfold cinnerB actSiteAll
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun S : Finset B => S.card = k))
          (fun A' _ hn => by simp [hsupp A' (fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))])]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A' _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun S : Finset B => S.card = k))
          (fun A _ hn => by simp [hsupp A (fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))])]
        refine Finset.sum_congr rfl fun A _ => ?_
        have hr := hrel (fun _ => ωB) (fun _ => hωB) A' A
        have hpc : (∏ _u : B, polyF x ωB α β γ) = (polyF x ωB α β γ) ^ (Fintype.card B) := by
          rw [Finset.prod_const, Finset.card_univ]
        rw [hpc] at hr
        rw [Complex.star_def, Complex.conj_ofReal]
        change (φ A' : ℂ) * ((∏ u, hMat x ωB α β γ (indB A' u) (indB A u)) * (φ A : ℂ)) = _
        rw [hr]; dsimp [MB]; ring
      rw [hleft] at hsw
      have hpow_ne : (polyF x ωB α β γ) ^ (Fintype.card B) ≠ 0 := pow_ne_zero _ haB_ne
      have hsum_eq : (∑ A' ∈ Finset.univ.filter (fun S : Finset B => S.card = k),
            ∑ A ∈ Finset.univ.filter (fun S : Finset B => S.card = k), (φ A' : ℂ) * (φ A : ℂ) * MB A' A) =
          (((polyF x ωB α β γ) ^ 2)⁻¹) ^ k * (mφ : ℂ) := by
        refine mul_left_cancel₀ hpow_ne ?_
        rw [hsw]
        rw [show (polyF x ωB α β γ) ^ (Fintype.card B) =
            (polyF x ωB α β γ) ^ (Fintype.card B - 2 * k) * ((polyF x ωB α β γ) ^ 2) ^ k by
          rw [← pow_mul, ← pow_add]; congr 1; omega]
        rw [mul_assoc _ (((polyF x ωB α β γ) ^ 2) ^ k), ← mul_assoc (((polyF x ωB α β γ) ^ 2) ^ k),
          ← mul_pow, mul_inv_cancel₀ (pow_ne_zero 2 haB_ne), one_pow, one_mul]
      rw [hsum_eq]; ring
    have hF_M : F = pa * ∑ A' ∈ Finset.univ.filter (fun S : Finset B => S.card = k),
        ∑ A ∈ Finset.univ.filter (fun S : Finset B => S.card = k), (φ A' : ℂ) * (φ A : ℂ) * M A' A := by
      rw [hF_exp, Finset.mul_sum]; refine Finset.sum_congr rfl fun A' _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => ?_
      rw [hrel ω hω A' A]; dsimp [pa, M]; ring
    have hschur := block_F_schur (k := k) φ
    have hM_bd : ∀ A' A, A'.card = k → A.card = k → ‖M A' A‖ ≤ (4 * v ^ 2) ^ (A' \ A).card := fun A' A h1' h2' => by
      have hcr : (A \ A').card = (A' \ A).card := by
        have ha1 := Finset.card_sdiff_add_card_inter A' A
        have ha2 := Finset.card_sdiff_add_card_inter A A'
        rw [Finset.inter_comm] at ha2; omega
      dsimp [M]; rw [norm_mul, norm_mul, norm_prod, norm_prod, norm_prod]
      have hp1 : ∏ u ∈ A' ∩ A, ‖star (polyF x (ω u) α β γ) / polyF x (ω u) α β γ‖ = 1 :=
        Finset.prod_eq_one fun u _ => by rw [norm_div, norm_star, div_self (norm_pos_iff.mpr (ha_ne u)).ne']
      have hp2 : ∏ u ∈ A' \ A, ‖hMat x (ω u) α β γ 1 0 / polyF x (ω u) α β γ‖ ≤ (2 * v) ^ (A' \ A).card := by
        calc ∏ u ∈ A' \ A, ‖hMat x (ω u) α β γ 1 0 / polyF x (ω u) α β γ‖
            ≤ ∏ _u ∈ A' \ A, (2 * v) := prod_le_prod_nn (A' \ A) _ _ (fun _ _ => norm_nonneg _) fun u _ => by
              rw [norm_div, hMat_10 hx0 hx1 (hω u), norm_neg, norm_star]
              exact (div_le_iff₀ (lt_of_lt_of_le (by norm_num) (ha_ge u))).mpr
                (by nlinarith [hMat_01_norm_le hx0 hx1 (hω u) α β γ, ha_ge u, vNorm_nonneg α β])
          _ = (2 * v) ^ (A' \ A).card := Finset.prod_const _
      have hp3 : ∏ u ∈ A \ A', ‖hMat x (ω u) α β γ 0 1 / polyF x (ω u) α β γ‖ ≤ (2 * v) ^ (A' \ A).card := by
        rw [← hcr]
        calc ∏ u ∈ A \ A', ‖hMat x (ω u) α β γ 0 1 / polyF x (ω u) α β γ‖
            ≤ ∏ _u ∈ A \ A', (2 * v) := prod_le_prod_nn (A \ A') _ _ (fun _ _ => norm_nonneg _) fun u _ => by
              rw [norm_div]
              exact (div_le_iff₀ (lt_of_lt_of_le (by norm_num) (ha_ge u))).mpr
                (by nlinarith [hMat_01_norm_le hx0 hx1 (hω u) α β γ, ha_ge u, vNorm_nonneg α β])
          _ = (2 * v) ^ (A \ A').card := Finset.prod_const _
      rw [show (∏ u ∈ A' ∩ A, ‖(starRingEnd ℂ) (polyF x (ω u) α β γ) / polyF x (ω u) α β γ‖) = 1 from hp1, one_mul]
      exact (mul_le_mul hp2 hp3 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (pow_nonneg (mul_nonneg (by norm_num) (vNorm_nonneg α β)) _)).trans_eq
        (by rw [← mul_pow]; congr 1; ring)
    constructor
    · rw [hF_M, norm_mul, hpa_n]
      have hs := hschur M (fun r => (4 * v ^ 2) ^ r) (fun _ => by positivity) hM_bd
      have hbin : ∑ r ∈ Finset.range (k + 1), (4 * v ^ 2) ^ r * (Fintype.card B : ℝ) ^ r * (k.choose r : ℝ) =
          (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ k := by
        rw [add_comm 1, add_pow]; exact Finset.sum_congr rfl fun r _ => by simp only [one_pow, mul_one, mul_pow]; ring
      rw [hbin] at hs
      calc pa_n * ‖_‖ ≤ pa_n * ((1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ k * mφ) :=
            mul_le_mul_of_nonneg_left hs (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ = _ := by ring
    · -- Perturbation bound `‖M A' A - MB A' A‖`!
      rw [hF_M, ← hFB_eq, ← mul_sub, ← Finset.sum_sub_distrib]
      have hsub_eq : ∀ A' ∈ Finset.univ.filter (fun S : Finset B => S.card = k),
          (∑ A ∈ Finset.univ.filter (fun S : Finset B => S.card = k), (φ A' : ℂ) * (φ A : ℂ) * M A' A) -
          (∑ A ∈ Finset.univ.filter (fun S : Finset B => S.card = k), (φ A' : ℂ) * (φ A : ℂ) * MB A' A) =
          ∑ A ∈ Finset.univ.filter (fun S : Finset B => S.card = k), (φ A' : ℂ) * (φ A : ℂ) * (M A' A - MB A' A) :=
        fun _ _ => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [Finset.sum_congr rfl hsub_eq, norm_mul, hpa_n]
      have hrat_diff : ∀ (u : B) (i j : Fin 2),
          ‖hMat x (ω u) α β γ i j / polyF x (ω u) α β γ - hMat x ωB α β γ i j / polyF x ωB α β γ‖ ≤ 8 * δB * v :=
        fun u i j => hrat_diff_le hx0 hx1 (hω u) hωB (hδB u) hδB_nn hv i j
      have hd_bd : ∀ A' A, A'.card = k → A.card = k →
          ‖M A' A - MB A' A‖ ≤ (if (A' \ A).card = 0 then 8 * (k : ℝ) * δB * v
            else 8 * (k : ℝ) * δB * (4 * v ^ 2) ^ (A' \ A).card) := fun A' A h1' h2' => by
        set r := (A' \ A).card
        have hcr : (A \ A').card = r := by
          have ha1 := Finset.card_sdiff_add_card_inter A' A; have ha2 := Finset.card_sdiff_add_card_inter A A'
          rw [Finset.inter_comm] at ha2; omega
        have hcI : (A' ∩ A).card = k - r := by
          have ha1 := Finset.card_sdiff_add_card_inter A' A; omega
        have h1_u : ∀ (u : B), ‖star (polyF x (ω u) α β γ) / polyF x (ω u) α β γ‖ ≤ 1 := fun u => by
          rw [norm_div, norm_star, div_self (norm_pos_iff.mpr (ha_ne u)).ne']
        have h1_B : ∀ (u : B), ‖star (polyF x ωB α β γ) / polyF x ωB α β γ‖ ≤ 1 := fun u => by
          rw [norm_div, norm_star, div_self (norm_pos_iff.mpr haB_ne).ne']
        have h1_d : ∀ (u : B), ‖star (polyF x (ω u) α β γ) / polyF x (ω u) α β γ -
            star (polyF x ωB α β γ) / polyF x ωB α β γ‖ ≤ 8 * δB * v := fun u => by
          have := hrat_diff u 1 1; rwa [hMat_11 hx0 hx1 (hω u), hMat_11 hx0 hx1 hωB] at this
        have h8_nn : 0 ≤ 8 * δB * v := mul_nonneg (mul_nonneg (by norm_num) hδB_nn) (vNorm_nonneg α β)
        have h2v_nn : 0 ≤ 2 * v := mul_nonneg (by norm_num) (vNorm_nonneg α β)
        by_cases hr0 : r = 0
        · rw [ite_eq_left hr0]
          have hs1 : A' \ A = ∅ := Finset.card_eq_zero.mp hr0
          have hs2 : A \ A' = ∅ := Finset.card_eq_zero.mp (hcr.trans hr0)
          dsimp [M, MB]; simp only [hs1, hs2, Finset.prod_empty, mul_one]
          have ht := htel_prod_sub (A' ∩ A) _ _ zero_le_one h8_nn (fun u _ => h1_u u) (fun u _ => h1_B u) (fun u _ => h1_d u)
          simp only [one_pow, mul_one, hcI, hr0, Nat.sub_zero] at ht; exact ht.trans_eq (by ring)
        · rw [ite_eq_right hr0]
          have hb_u : ∀ u i j, (i ≠ j) → ‖hMat x (ω u) α β γ i j / polyF x (ω u) α β γ‖ ≤ 2 * v := fun u i j hij => by
            rw [norm_div]
            have hn : ‖hMat x (ω u) α β γ i j‖ ≤ v := by
              cases i with | mk a ha => cases j with | mk b hb =>
              interval_cases a <;> interval_cases b
              · exact absurd rfl hij
              · exact hMat_01_norm_le hx0 hx1 (hω u) α β γ
              · change ‖hMat x (ω u) α β γ 1 0‖ ≤ v
                rw [hMat_10 hx0 hx1 (hω u), norm_neg, norm_star]; exact hMat_01_norm_le hx0 hx1 (hω u) α β γ
              · exact absurd rfl hij
            exact (div_le_iff₀ (lt_of_lt_of_le (by norm_num) (ha_ge u))).mpr (by nlinarith [hn, ha_ge u, vNorm_nonneg α β])
          have hb_B : ∀ i j, (i ≠ j) → ‖hMat x ωB α β γ i j / polyF x ωB α β γ‖ ≤ 2 * v := fun i j hij => by
            rw [norm_div]
            have hn : ‖hMat x ωB α β γ i j‖ ≤ v := by
              cases i with | mk a ha => cases j with | mk b hb =>
              interval_cases a <;> interval_cases b
              · exact absurd rfl hij
              · exact hMat_01_norm_le hx0 hx1 hωB α β γ
              · change ‖hMat x ωB α β γ 1 0‖ ≤ v
                rw [hMat_10 hx0 hx1 hωB, norm_neg, norm_star]; exact hMat_01_norm_le hx0 hx1 hωB α β γ
              · exact absurd rfl hij
            exact (div_le_iff₀ (lt_of_lt_of_le (by norm_num) haB_ge)).mpr (by nlinarith [hn, haB_ge, vNorm_nonneg α β])
          set p1 := ∏ u ∈ A' ∩ A, (star (polyF x (ω u) α β γ) / polyF x (ω u) α β γ)
          set q1 := ∏ u ∈ A' ∩ A, (star (polyF x ωB α β γ) / polyF x ωB α β γ)
          set p2 := ∏ u ∈ A' \ A, (hMat x (ω u) α β γ 1 0 / polyF x (ω u) α β γ)
          set q2 := ∏ u ∈ A' \ A, (hMat x ωB α β γ 1 0 / polyF x ωB α β γ)
          set p3 := ∏ u ∈ A \ A', (hMat x (ω u) α β γ 0 1 / polyF x (ω u) α β γ)
          set q3 := ∏ u ∈ A \ A', (hMat x ωB α β γ 0 1 / polyF x ωB α β γ)
          have hsp : p1 * p2 * p3 - q1 * q2 * q3 =
              (p1 - q1) * p2 * p3 + q1 * (p2 - q2) * p3 + q1 * q2 * (p3 - q3) := by ring
          have hd1 : ‖p1 - q1‖ ≤ ((k - r : ℕ) : ℝ) * (8 * δB * v) := by
            have := htel_prod_sub (A' ∩ A) _ _ zero_le_one h8_nn (fun u _ => h1_u u) (fun u _ => h1_B u) (fun u _ => h1_d u)
            simpa only [one_pow, mul_one, hcI] using this
          have hd2 : ‖p2 - q2‖ ≤ (r : ℝ) * (8 * δB * v) * (2 * v) ^ (r - 1) :=
            htel_prod_sub (A' \ A) _ _ h2v_nn h8_nn (fun u _ => hb_u u 1 0 (by decide))
              (fun _ _ => hb_B 1 0 (by decide)) (fun u _ => hrat_diff u 1 0)
          have hd3 : ‖p3 - q3‖ ≤ (r : ℝ) * (8 * δB * v) * (2 * v) ^ (r - 1) := by
            have := htel_prod_sub (A \ A') _ _ h2v_nn h8_nn (fun u _ => hb_u u 0 1 (by decide))
              (fun _ _ => hb_B 0 1 (by decide)) (fun u _ => hrat_diff u 0 1)
            rwa [hcr] at this
          have hp2_le : ‖p2‖ ≤ (2 * v) ^ r := by
            rw [norm_prod]; exact (prod_le_prod_nn (A' \ A) _ _ (fun _ _ => norm_nonneg _) fun u _ => hb_u u 1 0 (by decide)).trans_eq (Finset.prod_const _)
          have hq2_le : ‖q2‖ ≤ (2 * v) ^ r := by
            rw [norm_prod]; exact (prod_le_prod_nn (A' \ A) _ _ (fun _ _ => norm_nonneg _) fun _ _ => hb_B 1 0 (by decide)).trans_eq (Finset.prod_const _)
          have hp3_le : ‖p3‖ ≤ (2 * v) ^ r := by
            rw [norm_prod]; exact (prod_le_prod_nn (A \ A') _ _ (fun _ _ => norm_nonneg _) fun u _ => hb_u u 0 1 (by decide)).trans_eq (by rw [Finset.prod_const, hcr])
          have hq1_le : ‖q1‖ ≤ 1 := by
            rw [norm_prod]; exact (prod_le_prod_nn (A' ∩ A) _ (fun _ => (1 : ℝ)) (fun _ _ => norm_nonneg _) fun u _ => h1_B u).trans_eq Finset.prod_const_one
          have hr_pow : (2 * v) ^ (r - 1) * (2 * v) ^ r * (2 * v) = (4 * v ^ 2) ^ r := by
            have : (2 * v) ^ (r - 1) * (2 * v) = (2 * v) ^ r := by
              conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
            calc _ = ((2 * v) ^ (r - 1) * (2 * v)) * (2 * v) ^ r := by ring
              _ = (2 * v) ^ r * (2 * v) ^ r := by rw [this]
              _ = _ := by rw [← mul_pow]; congr 1; ring
          have hv2_eq : (2 * v) ^ r * (2 * v) ^ r = (4 * v ^ 2) ^ r := by rw [← mul_pow]; congr 1; ring
          have ht1 : ‖(p1 - q1) * p2 * p3‖ ≤ ((k - r : ℕ) : ℝ) * (4 * δB) * (4 * v ^ 2) ^ r := by
            rw [norm_mul, norm_mul]
            calc _ ≤ (((k - r : ℕ) : ℝ) * (8 * δB * v)) * (2 * v) ^ r * (2 * v) ^ r :=
                    mul_le_mul (mul_le_mul hd1 hp2_le (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) h8_nn)) hp3_le (norm_nonneg _)
                      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h8_nn) (pow_nonneg h2v_nn _))
              _ = ((k - r : ℕ) : ℝ) * (8 * δB * v) * (4 * v ^ 2) ^ r := by rw [mul_assoc, hv2_eq]
              _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith [hv, hδB_nn]) (Nat.cast_nonneg _))
                    (pow_nonneg (mul_nonneg (by norm_num) (sq_nonneg v)) _)
          have ht2 : ‖q1 * (p2 - q2) * p3‖ ≤ (r : ℝ) * (4 * δB) * (4 * v ^ 2) ^ r := by
            rw [norm_mul, norm_mul]
            calc _ ≤ 1 * ((r : ℝ) * (8 * δB * v) * (2 * v) ^ (r - 1)) * (2 * v) ^ r :=
                    mul_le_mul (mul_le_mul hq1_le hd2 (norm_nonneg _) zero_le_one) hp3_le (norm_nonneg _)
                      (mul_nonneg zero_le_one (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h8_nn) (pow_nonneg h2v_nn _)))
              _ = (r : ℝ) * (4 * δB) * ((2 * v) ^ (r - 1) * (2 * v) ^ r * (2 * v)) := by ring
              _ = _ := by rw [hr_pow]
          have ht3 : ‖q1 * q2 * (p3 - q3)‖ ≤ (r : ℝ) * (4 * δB) * (4 * v ^ 2) ^ r := by
            rw [norm_mul, norm_mul]
            calc _ ≤ 1 * (2 * v) ^ r * ((r : ℝ) * (8 * δB * v) * (2 * v) ^ (r - 1)) :=
                    mul_le_mul (mul_le_mul hq1_le hq2_le (norm_nonneg _) zero_le_one) hd3 (norm_nonneg _)
                      (mul_nonneg zero_le_one (pow_nonneg h2v_nn _))
              _ = (r : ℝ) * (4 * δB) * ((2 * v) ^ (r - 1) * (2 * v) ^ r * (2 * v)) := by ring
              _ = _ := by rw [hr_pow]
          have hr_le : r ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans_eq h1'
          have hsum_c : ((k - r : ℕ) : ℝ) + (r : ℝ) + (r : ℝ) ≤ 2 * (k : ℝ) := by
            have : (k - r) + r + r ≤ 2 * k := by omega
            exact_mod_cast this
          change ‖p1 * p2 * p3 - q1 * q2 * q3‖ ≤ _; rw [hsp]
          refine (norm_add_le _ _).trans ((by linarith only [norm_add_le ((p1 - q1) * p2 * p3) (q1 * (p2 - q2) * p3), ht1, ht2, ht3] :
            _ ≤ (((k - r : ℕ) : ℝ) + (r : ℝ) + (r : ℝ)) * (4 * δB) * (4 * v ^ 2) ^ r).trans ?_)
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_c (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hδB_nn))
            (pow_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg v)) r)
          linarith only [this]
      let w : ℕ → ℝ := fun r => if r = 0 then 8 * (k : ℝ) * δB * v else 8 * (k : ℝ) * δB * (4 * v ^ 2) ^ r
      have hs := hschur (fun A' A => M A' A - MB A' A) w (fun r => by
        dsimp [w]; split_ifs
        · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hδB_nn) (vNorm_nonneg α β)
        · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hδB_nn) (pow_nonneg (mul_nonneg (by norm_num) (sq_nonneg v)) r)) hd_bd
      have hsum_w := hsum_w_bd k (Fintype.card B) hδB_nn (vNorm_nonneg α β)
      calc pa_n * ‖_‖ ≤ pa_n * ((∑ r ∈ Finset.range (k + 1), w r * (Fintype.card B : ℝ) ^ r * (k.choose r : ℝ)) * mφ) :=
            mul_le_mul_of_nonneg_left hs (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ ≤ pa_n * ((8 * (k : ℝ) * δB * (v + (k : ℝ) * (4 * (Fintype.card B : ℝ) * v ^ 2) *
              (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ k)) * mφ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_w hm_nn)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ = _ := by ring

end LowerB2a

end FerroHelix
