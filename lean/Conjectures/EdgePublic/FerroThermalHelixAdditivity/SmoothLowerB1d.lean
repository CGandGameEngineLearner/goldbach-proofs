import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB1c2

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroSpinGap hiding R X tip V card_X R_pos V_eq_R_pow

/-!
Window lower bound Case B1 (`η * V ≤ p ≤ V / 2`, `β ≤ R^{3/5}`):
slab `BlockPart` built from `{m × m × m}` thermal cubes (with identical
`a`/`b` cube counts per slab) plus width-1 singleton remainder slabs,
closed-polygon phases, `poly_hopf_bounds`, `block_proj_energy_bound`, and
`projS_W_lower`, following Chapter 31 of
LUOLINGc325/EDGE-Public papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

namespace FerroHelix

section LowerB1d

/-! ### 1. Helper lemmas: `actAllB` unitarity, complex Bessel, `Top → LpB`, cube energy -/

private lemma actAllB_cinnerB {B : Type*} [Fintype B] [DecidableEq B]
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1)
    (v w : Finset B → ℂ) :
    cinnerB (actAllB U v) (actAllB U w) = cinnerB v w := by
  let g : Fin 2 → Fin 2 → ℂ := fun r c => U r c
  let eA : (B → Fin 2) ≃ Finset B :=
    { toFun := fun f => Finset.univ.filter fun x => f x = 1
      invFun := fun A x => indB A x
      left_inv := fun f => funext fun x => by
        unfold indB
        cases h : f x with
        | mk n hn => interval_cases n <;> simp [h]
      right_inv := fun A => by ext x; simp [indB] }
  have hmat : ∀ (C D : Finset B),
      (∑ A : Finset B, ∏ x : B, star (g (indB A x) (indB C x)) * g (indB A x) (indB D x)) =
      if C = D then 1 else 0 := fun C D => by
    have hprod : (∑ A : Finset B, ∏ x : B, star (g (indB A x) (indB C x)) * g (indB A x) (indB D x)) =
        ∏ x : B, ∑ r : Fin 2, star (g r (indB C x)) * g r (indB D x) := by
      rw [← Equiv.sum_comp eA]
      have hrew : ∀ f : B → Fin 2,
          (∏ x : B, star (g (indB (eA f) x) (indB C x)) * g (indB (eA f) x) (indB D x)) =
          ∏ x : B, star (g (f x) (indB C x)) * g (f x) (indB D x) := fun f =>
        Finset.prod_congr rfl fun x _ => by
          rw [show indB (eA f) x = f x from congrFun (eA.left_inv f) x]
      simp_rw [hrew]
      exact (Fintype.prod_sum fun x r => star (g r (indB C x)) * g r (indB D x)).symm
    rw [hprod]
    have hcol : ∀ x : B, (∑ r : Fin 2, star (g r (indB C x)) * g r (indB D x)) =
        if indB C x = indB D x then 1 else 0 := fun x => by
      have h1 := congrFun (congrFun hU (indB C x)) (indB D x)
      rw [Matrix.mul_apply] at h1
      simpa only [g, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
    simp_rw [hcol]
    by_cases hCD : C = D
    · subst hCD; simp
    · rw [ite_eq_right hCD]
      have ⟨x, hx⟩ : ∃ x : B, indB C x ≠ indB D x := by
        by_contra hall; push Not at hall
        exact hCD (by ext x; have := hall x; unfold indB at this; by_cases h1 : x ∈ C <;> by_cases h2 : x ∈ D <;> simp_all)
      exact Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)
  change (∑ A : Finset B, star (∑ C : Finset B, (∏ x, g (indB A x) (indB C x)) * v C) *
      (∑ D : Finset B, (∏ x, g (indB A x) (indB D x)) * w D)) =
    ∑ C : Finset B, star (v C) * w C
  calc ∑ A, star (∑ C, (∏ x, g (indB A x) (indB C x)) * v C) *
          (∑ D, (∏ x, g (indB A x) (indB D x)) * w D)
      = ∑ C, ∑ D, star (v C) * w D *
          (∑ A, ∏ x, star (g (indB A x) (indB C x)) * g (indB A x) (indB D x)) := by
          simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun C _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun D _ => ?_
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [star_mul', star_prod]
          calc (∏ x : B, star (g (indB A x) (indB C x))) * star (v C) *
                ((∏ x : B, g (indB A x) (indB D x)) * w D)
              = star (v C) * w D * ((∏ x : B, star (g (indB A x) (indB C x))) *
                  ∏ x : B, g (indB A x) (indB D x)) := by ring
            _ = star (v C) * w D * ∏ x : B, star (g (indB A x) (indB C x)) * g (indB A x) (indB D x) := by
                  rw [← Finset.prod_mul_distrib]
    _ = ∑ C, star (v C) * w C := by
          refine Finset.sum_congr rfl fun C _ => ?_
          simp_rw [hmat]; simp

private lemma actAllB_conjTranspose_mul {B : Type*} [Fintype B] [DecidableEq B]
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v w : Finset B → ℂ) :
    cinnerB v (actAllB U w) = cinnerB (actAllB Uᴴ v) w := by
  let g : Fin 2 → Fin 2 → ℂ := fun r c => U r c
  have h1 : cinnerB v (actAllB U w) =
      ∑ A : Finset B, ∑ D : Finset B, star (v A) * ((∏ x : B, g (indB A x) (indB D x)) * w D) := by
    unfold cinnerB actAllB; exact Finset.sum_congr rfl fun A _ => Finset.mul_sum _ _ _
  have h2 : cinnerB (actAllB Uᴴ v) w =
      ∑ D : Finset B, ∑ A : Finset B, star (v A) * ((∏ x : B, g (indB A x) (indB D x)) * w D) := by
    unfold cinnerB actAllB; refine Finset.sum_congr rfl fun D _ => ?_
    rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun A _ => ?_
    rw [star_mul', star_prod]
    have hp : (∏ x : B, star (Uᴴ (indB D x) (indB A x))) = ∏ x : B, g (indB A x) (indB D x) :=
      Finset.prod_congr rfl fun x _ => by simp only [Matrix.conjTranspose_apply, g, star_star]
    rw [hp]; ring
  rw [h1, h2, Finset.sum_comm]

lemma bessel_real_to_complex_unitary {B : Type*} [Fintype B] [DecidableEq B]
    {J : Type*} [Fintype J]
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1)
    (f : J → Finset B → ℝ)
    (hb : ∀ w : Finset B → ℝ, ∑ j : J, (∑ S, w S * f j S) ^ 2 ≤ ∑ S, w S * w S)
    (v : Finset B → ℂ) :
    ∑ j : J, ‖cinnerB v (actAllB U (fun S => (f j S : ℂ)))‖ ^ 2 ≤ (cinnerB v v).re := by
  let u : Finset B → ℂ := actAllB Uᴴ v
  have h1 : ∀ j, cinnerB v (actAllB U (fun S => (f j S : ℂ))) = cinnerB u (fun S => (f j S : ℂ)) :=
    fun j => actAllB_conjTranspose_mul U v _
  have h2 : (cinnerB u u).re = (cinnerB v v).re := by
    have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mpr hU
    have := actAllB_cinnerB Uᴴ (by simpa [Matrix.conjTranspose_conjTranspose] using hUU) v v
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

lemma top_to_LpB {G : Board} {k : ℕ} {f : Config G → ℝ} (h : Top k f) :
    LpB (fun S : Finset (X G) => (f S : ℂ)) = 0 := by
  funext A; unfold LpB
  have h0 : ∑ x : X G, (if x ∈ A then (0 : ℝ) else f (insert x A)) = 0 := h.2 A
  have hc : (∑ x : X G, (if x ∈ A then (0 : ℂ) else (f (insert x A) : ℂ))) =
      ((∑ x : X G, (if x ∈ A then (0 : ℝ) else f (insert x A)) : ℝ) : ℂ) := by
    push_cast; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
  rw [hc, h0, Complex.ofReal_zero]; rfl

lemma cube_eInt_dB_eq_form {l m z' : ℕ} (P : BlockPart l z')
    (i : P.Idx) (eBox : X (rectBox (fun _ => m)) ≃ P.site i)
    (hmap : ∀ (a : X (rectBox (fun _ => m))) (d : Fin 3),
      (h : (a d).val + 1 < m) →
      P.equiv ⟨i, eBox (Function.update a d ⟨(a d).val + 1, h⟩)⟩ = tip (P.equiv ⟨i, eBox a⟩, d))
    (hbdry : ∀ (a : X (rectBox (fun _ => m))) (d : Fin 3),
      (a d).val + 1 = m →
      (P.equiv.symm (tip (P.equiv ⟨i, eBox a⟩, d))).1 ≠ i)
    (hbdry_in : ∀ (a : X (rectBox (fun _ => m))) (d : Fin 3),
      (a d).val = 0 →
      (P.equiv.symm (fun t : Fin 3 => P.equiv ⟨i, eBox a⟩ t - if t = d then 1 else 0)).1 ≠ i)
    (φ : ∀ j : P.Idx, Finset (P.site j) → ℝ) :
    let φ0 : Config (rectBox (fun _ => m)) → ℝ := fun A => φ i (A.image eBox)
    let eInt : ℝ := (1 / 4 : ℝ) * ∑ e : E (torus l), P.edgeIntEnergy φ i e
    let dB : ℝ := (1 / 2 : ℝ) * ∑ e ∈ Finset.univ.filter (fun e : E (torus l) =>
        (P.equiv.symm e.1).1 ≠ (P.equiv.symm (tip e)).1),
      ∑ S ∈ Finset.univ.filter (fun S : Finset (P.site i) =>
        (∃ a, P.equiv ⟨i, a⟩ = e.1 ∧ a ∈ S) ∨ (∃ a, P.equiv ⟨i, a⟩ = tip e ∧ a ∈ S)), φ i S ^ 2
    (1 / 4 : ℝ) * ∑ e : E (rectBox (fun _ => m)), ∑ A : Config (rectBox (fun _ => m)),
      (φ0 (exchange e A) - φ0 A) ^ 2 +
    ∑ A : Config (rectBox (fun _ => m)), deficitWall (rectBox (fun _ => m)) A * φ0 A ^ 2 =
    eInt + dB := by
  intro φ0 eInt dB
  let eSet : Config (rectBox (fun _ => m)) ≃ Finset (P.site i) :=
    { toFun := fun A => A.image eBox
      invFun := fun S => S.image eBox.symm
      left_inv := fun A => by ext x; simp
      right_inv := fun S => by ext y; simp }
  let Ebox : Finset (E (rectBox (fun _ => m))) := Finset.univ.filter fun e => (e.1 e.2).val + 1 < m
  let Eint : Finset (E (torus l)) := Finset.univ.filter fun e =>
    (P.equiv.symm e.1).1 = i ∧ (P.equiv.symm (tip e)).1 = i
  have he_eq : eInt = (1 / 4 : ℝ) * ∑ e : E (rectBox (fun _ => m)), ∑ A : Config (rectBox (fun _ => m)),
      (φ0 (exchange e A) - φ0 A) ^ 2 := by
    dsimp [eInt]; congr 1
    have hsub1 : ∑ e : E (torus l), P.edgeIntEnergy φ i e = ∑ e ∈ Eint, P.edgeIntEnergy φ i e :=
      (Finset.sum_subset (Finset.subset_univ _) fun e _ he =>
        P.edgeIntEnergy_ne φ i e (by simpa [Eint] using he)).symm
    have hsub2 : ∑ e : E (rectBox (fun _ => m)), ∑ A, (φ0 (exchange e A) - φ0 A) ^ 2 =
        ∑ e ∈ Ebox, ∑ A, (φ0 (exchange e A) - φ0 A) ^ 2 :=
      (Finset.sum_subset (Finset.subset_univ _) fun e _ he => by
        have hge : m ≤ (e.1 e.2).val + 1 := not_lt.mp (by simpa [Ebox] using he)
        have heq_m : (e.1 e.2).val + 1 = m := by have hlt_m : (e.1 e.2).val < m := (e.1 e.2).isLt; omega
        have htip_eq : tip e = e.1 := by
          change Function.update (β := fun _ => Fin m) e.1 e.2 (nextSite (e.1 e.2)) = e.1
          have hns : nextSite (e.1 e.2) = e.1 e.2 := by unfold nextSite; simp [heq_m]
          rw [hns]; funext t; by_cases ht : t = e.2
          · subst ht; exact Function.update_self _ _ _
          · exact Function.update_of_ne ht _ _
        exact Finset.sum_eq_zero fun A _ => by unfold exchange; rw [htip_eq, Equiv.swap_self]; simp).symm
    rw [hsub1, hsub2]; symm
    refine Finset.sum_bij (fun e _ => (P.equiv ⟨i, eBox e.1⟩, e.2)) ?_ ?_ ?_ ?_
    · intro e he
      have hlt : (e.1 e.2).val + 1 < m := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [Equiv.symm_apply_apply]
      · rw [← hmap e.1 e.2 hlt, Equiv.symm_apply_apply]
    · intro e1 _ e2 _ he
      have h1 : e1.1 = e2.1 := eBox.injective (eq_of_heq (Sigma.mk.inj (P.equiv.injective (Prod.mk.inj he).1)).2)
      have h2 : e1.2 = e2.2 := (Prod.mk.inj he).2
      exact Prod.ext h1 h2
    · intro e he
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp he).2
      cases hs1 : P.equiv.symm e.1 with | mk i1 s1 =>
      have hi1 : i1 = i := by simpa [hs1] using h1
      subst hi1
      let a : X (rectBox (fun _ => m)) := eBox.symm s1
      have he1 : P.equiv ⟨i1, eBox a⟩ = e.1 := by
        dsimp [a]; rw [Equiv.apply_symm_apply, ← hs1, Equiv.apply_symm_apply]
      have hlt : (a e.2).val + 1 < m := by
        by_contra hge; push Not at hge
        have heq_m : (a e.2).val + 1 = m := by have hlt_m : (a e.2).val < m := (a e.2).isLt; omega
        have hne := hbdry a e.2 heq_m
        rw [he1] at hne; exact hne h2
      exact ⟨(a, e.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Prod.ext he1 rfl⟩
    · intro e he
      have hlt : (e.1 e.2).val + 1 < m := (Finset.mem_filter.mp he).2
      have hns : nextSite (e.1 e.2) = ⟨(e.1 e.2).val + 1, hlt⟩ := by unfold nextSite; simp [hlt]
      have he1 : P.equiv.symm (P.equiv ⟨i, eBox e.1⟩) = ⟨i, eBox e.1⟩ := Equiv.symm_apply_apply _ _
      have he2 : P.equiv.symm (tip (P.equiv ⟨i, eBox e.1⟩, e.2)) =
          ⟨i, eBox (Function.update e.1 e.2 ⟨(e.1 e.2).val + 1, hlt⟩)⟩ := by
        rw [← hmap e.1 e.2 hlt, Equiv.symm_apply_apply]
      rw [P.edgeIntEnergy_eq φ i _ (eBox e.1) (eBox (Function.update e.1 e.2 ⟨(e.1 e.2).val + 1, hlt⟩)) he1 he2]
      rw [← Equiv.sum_comp eSet]; refine Finset.sum_congr rfl fun A _ => ?_
      dsimp [eSet, φ0]
      have hswap : (exchange e A).image eBox =
          (A.image eBox).image (Equiv.swap (eBox e.1) (eBox (Function.update e.1 e.2 ⟨(e.1 e.2).val + 1, hlt⟩))) := by
        have ht : tip e = Function.update e.1 e.2 ⟨(e.1 e.2).val + 1, hlt⟩ := by
          change Function.update e.1 e.2 (nextSite (e.1 e.2)) = _; rw [hns]
        unfold exchange; rw [ht, Finset.image_image, Finset.image_image]
        ext y; simp only [Finset.mem_image, Function.comp_apply]
        refine exists_congr fun x => and_congr_right fun _ => ?_
        by_cases hx1 : x = e.1
        · subst hx1
          have h1 : Equiv.swap e.1 (Function.update e.1 e.2 ⟨(e.1 e.2).val + 1, hlt⟩) e.1 =
              Function.update e.1 e.2 ⟨(e.1 e.2).val + 1, hlt⟩ := Equiv.swap_apply_left _ _
          have h2 : Equiv.swap (eBox e.1) (eBox (Function.update e.1 e.2 ⟨(e.1 e.2).val + 1, hlt⟩)) (eBox e.1) =
              eBox (Function.update e.1 e.2 ⟨(e.1 e.2).val + 1, hlt⟩) := Equiv.swap_apply_left _ _
          exact iff_of_eq (congrArg (· = y) (by rw [h1, h2]))
        · by_cases hx2 : x = Function.update e.1 e.2 ⟨(e.1 e.2).val + 1, hlt⟩
          · subst hx2
            have h1 : Equiv.swap e.1 (Function.update e.1 e.2 ⟨(e.1 e.2).val + 1, hlt⟩)
                (Function.update e.1 e.2 ⟨(e.1 e.2).val + 1, hlt⟩) = e.1 := Equiv.swap_apply_right _ _
            have h2 : Equiv.swap (eBox e.1) (eBox (Function.update e.1 e.2 ⟨(e.1 e.2).val + 1, hlt⟩))
                (eBox (Function.update e.1 e.2 ⟨(e.1 e.2).val + 1, hlt⟩)) = eBox e.1 := Equiv.swap_apply_right _ _
            exact iff_of_eq (congrArg (· = y) (by rw [h1, h2]))
          · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2,
              Equiv.swap_apply_of_ne_of_ne (eBox.injective.ne hx1) (eBox.injective.ne hx2)]
      rw [hswap]
  have hd_eq : dB = ∑ A : Config (rectBox (fun _ => m)), deficitWall (rectBox (fun _ => m)) A * φ0 A ^ 2 := by
    let Eout : Finset (E (rectBox (fun _ => m))) := Finset.univ.filter fun e => (e.1 e.2).val + 1 = m
    let Ein : Finset (E (rectBox (fun _ => m))) := Finset.univ.filter fun e => (e.1 e.2).val = 0
    have hdef : ∀ A : Config (rectBox (fun _ => m)),
        deficitWall (rectBox (fun _ => m)) A =
        (1 / 2 : ℝ) * ((∑ e ∈ Eout, occupation A e.1) + (∑ e ∈ Ein, occupation A e.1)) := fun A => by
      have hcard_eq : (3 : ℝ) * (A.card : ℝ) = ∑ e : E (rectBox (fun _ => m)), occupation A e.1 := by
        rw [Fintype.sum_prod_type]
        calc (3 : ℝ) * (A.card : ℝ) = ∑ a : X (rectBox (fun _ => m)), 3 * occupation A a := by
              rw [← Finset.mul_sum]; congr 1
              unfold occupation; simp
          _ = _ := Finset.sum_congr rfl fun a _ => by simp [Finset.sum_const, nsmul_eq_mul]
      have hsum_ends : ∑ e : E (rectBox (fun _ => m)), ends e A =
          (1 / 2 : ℝ) * ((∑ e ∈ Ebox, occupation A e.1) + (∑ e ∈ Ebox, occupation A (tip e))) := by
        have h1 : ∑ e : E (rectBox (fun _ => m)), ends e A = ∑ e ∈ Ebox, ends e A :=
          (Finset.sum_subset (Finset.subset_univ _) fun e _ he => by
            have hge : m ≤ (e.1 e.2).val + 1 := not_lt.mp (by simpa [Ebox] using he)
            have heq_m : (e.1 e.2).val + 1 = m := by have hlt_m : (e.1 e.2).val < m := (e.1 e.2).isLt; omega
            have ht : tip e = e.1 := by
              change Function.update (β := fun _ => Fin m) e.1 e.2 (nextSite (e.1 e.2)) = e.1
              have hns : nextSite (e.1 e.2) = e.1 e.2 := by unfold nextSite; simp [heq_m]
              rw [hns]; funext t; by_cases ht : t = e.2
              · subst ht; exact Function.update_self _ _ _
              · exact Function.update_of_ne ht _ _
            unfold ends; rw [ht, ite_eq_left rfl]).symm
        rw [h1]
        have h2 : ∀ e ∈ Ebox, ends e A = (1 / 2 : ℝ) * (occupation A e.1 + occupation A (tip e)) := fun e he => by
          have hlt : (e.1 e.2).val + 1 < m := (Finset.mem_filter.mp he).2
          have hne : e.1 ≠ tip e := fun eq => by
            have hv := congrArg (fun x : X (rectBox (fun _ => m)) => (x e.2).val) eq
            have htp : tip e e.2 = nextSite (e.1 e.2) := by
              change Function.update (β := fun _ => Fin m) e.1 e.2 (nextSite (e.1 e.2)) e.2 = _
              exact Function.update_self _ _ _
            have hns : nextSite (e.1 e.2) = ⟨(e.1 e.2).val + 1, hlt⟩ := by unfold nextSite; simp [hlt]
            rw [htp, hns] at hv; dsimp only at hv; omega
          unfold ends; rw [ite_eq_right hne]; ring
        rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hout_split : (∑ e ∈ Ebox, occupation A e.1) + (∑ e ∈ Eout, occupation A e.1) =
          ∑ e : E (rectBox (fun _ => m)), occupation A e.1 := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun e _ h1 h2 => by omega)]
        congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt_m : (e.1 e.2).val < m := (e.1 e.2).isLt
        exact iff_of_true (by change (e.1 e.2).val + 1 < m ∨ (e.1 e.2).val + 1 = m; omega) trivial
      have htip_eq : ∑ e ∈ Ebox, occupation A (tip e) =
          ∑ e ∈ Finset.univ.filter (fun e : E (rectBox (fun _ => m)) => 0 < (e.1 e.2).val), occupation A e.1 :=
        Finset.sum_bij (fun e _ => (tip e, e.2))
          (fun e he => by
            have hlt : (e.1 e.2).val + 1 < m := (Finset.mem_filter.mp he).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have htp : tip e e.2 = nextSite (e.1 e.2) := by
              change Function.update (β := fun _ => Fin m) e.1 e.2 (nextSite (e.1 e.2)) e.2 = _
              exact Function.update_self _ _ _
            have hns : nextSite (e.1 e.2) = ⟨(e.1 e.2).val + 1, hlt⟩ := by unfold nextSite; simp [hlt]
            change 0 < (tip e e.2).val; rw [htp, hns]; dsimp only; omega)
          (fun e1 h1 e2 h2 he => by
            have hd : e1.2 = e2.2 := (Prod.mk.inj he).2
            have hlt1 : (e1.1 e1.2).val + 1 < m := (Finset.mem_filter.mp h1).2
            have hlt2 : (e2.1 e2.2).val + 1 < m := (Finset.mem_filter.mp h2).2
            have hf : tip e1 = tip e2 := (Prod.mk.inj he).1
            have hx : e1.1 = e2.1 := funext fun t => by
              by_cases ht : t = e1.2
              · subst ht
                have hv := congrArg (fun x : X (rectBox (fun _ => m)) => (x e1.2).val) hf
                have htp1 : tip e1 e1.2 = nextSite (e1.1 e1.2) := by
                  change Function.update (β := fun _ => Fin m) e1.1 e1.2 (nextSite (e1.1 e1.2)) e1.2 = _
                  exact Function.update_self _ _ _
                have htp2 : tip e2 e1.2 = nextSite (e2.1 e2.2) := by
                  rw [hd]; change Function.update (β := fun _ => Fin m) e2.1 e2.2 (nextSite (e2.1 e2.2)) e2.2 = _
                  exact Function.update_self _ _ _
                rw [htp1, htp2] at hv
                have hns1 : nextSite (e1.1 e1.2) = ⟨(e1.1 e1.2).val + 1, hlt1⟩ := by unfold nextSite; simp [hlt1]
                have hns2 : nextSite (e2.1 e2.2) = ⟨(e2.1 e2.2).val + 1, hlt2⟩ := by unfold nextSite; simp [hlt2]
                rw [hns1, hns2] at hv; dsimp only at hv
                have hval : (e1.1 e1.2).val = (e2.1 e2.2).val := Nat.succ.inj hv
                exact Fin.ext (by have := hval; rwa [← hd] at this)
              · have hv := congrArg (fun x : X (rectBox (fun _ => m)) => x t) hf
                have htp1 : tip e1 t = e1.1 t := by
                  change Function.update (β := fun _ => Fin m) e1.1 e1.2 (nextSite (e1.1 e1.2)) t = _
                  exact Function.update_of_ne ht _ _
                have htp2 : tip e2 t = e2.1 t := by
                  change Function.update (β := fun _ => Fin m) e2.1 e2.2 (nextSite (e2.1 e2.2)) t = _
                  exact Function.update_of_ne (hd ▸ ht) _ _
                rw [htp1, htp2] at hv; exact hv
            exact Prod.ext hx hd)
          (fun e he => by
            have hpos : 0 < (e.1 e.2).val := (Finset.mem_filter.mp he).2
            have hlt_m : (e.1 e.2).val < m := (e.1 e.2).isLt
            let vprev : Fin m := ⟨(e.1 e.2).val - 1, by omega⟩
            let a : X (rectBox (fun _ => m)) := Function.update (β := fun _ => Fin m) e.1 e.2 vprev
            have ha_self : (a e.2).val = (e.1 e.2).val - 1 := by
              exact congrArg Fin.val (Function.update_self e.2 vprev e.1)
            have hlt : (a e.2).val + 1 < m := by omega
            have htp : tip (a, e.2) = e.1 := funext fun t => by
              change Function.update (β := fun _ => Fin m) a e.2 (nextSite (a e.2)) t = e.1 t
              by_cases ht : t = e.2
              · subst ht
                rw [Function.update_self]
                have hns : nextSite (a e.2) = ⟨(a e.2).val + 1, hlt⟩ := by unfold nextSite; simp [hlt]
                rw [hns]; apply Fin.ext; dsimp only; omega
              · rw [Function.update_of_ne ht]; exact Function.update_of_ne ht _ _
            exact ⟨(a, e.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Prod.ext htp rfl⟩)
          (fun _ _ => rfl)
      have hin_split : (∑ e ∈ Ebox, occupation A (tip e)) + (∑ e ∈ Ein, occupation A e.1) =
          ∑ e : E (rectBox (fun _ => m)), occupation A e.1 := by
        rw [htip_eq, ← Finset.sum_union (Finset.disjoint_filter.mpr fun e _ h1 h2 => by omega)]
        congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt_m : (e.1 e.2).val < m := (e.1 e.2).isLt
        exact iff_of_true (by change 0 < (e.1 e.2).val ∨ (e.1 e.2).val = 0; omega) trivial
      unfold deficitWall; linarith only [hcard_eq, hsum_ends, hout_split, hin_split]
    let Ecr := Finset.univ.filter fun e : E (torus l) => (P.equiv.symm e.1).1 ≠ (P.equiv.symm (tip e)).1
    let Ecr_out := Ecr.filter fun e => (P.equiv.symm e.1).1 = i
    let Ecr_in := Ecr.filter fun e => (P.equiv.symm (tip e)).1 = i
    have hdisj : Disjoint Ecr_out Ecr_in := Finset.disjoint_filter.mpr fun e he h1 h2 =>
      (Finset.mem_filter.mp he).2 (h1.trans h2.symm)
    let g_e : E (torus l) → ℝ := fun e =>
      ∑ S ∈ Finset.univ.filter (fun S : Finset (P.site i) =>
        (∃ a, P.equiv ⟨i, a⟩ = e.1 ∧ a ∈ S) ∨ (∃ a, P.equiv ⟨i, a⟩ = tip e ∧ a ∈ S)), φ i S ^ 2
    have hcr_split : ∑ e ∈ Ecr, g_e e = (∑ e ∈ Ecr_out, g_e e) + (∑ e ∈ Ecr_in, g_e e) := by
      rw [← Finset.sum_union hdisj]
      refine (Finset.sum_subset (fun e he => by rcases Finset.mem_union.mp he with h | h <;> exact (Finset.mem_filter.mp h).1)
        fun e he hne => ?_).symm
      have h1 : (P.equiv.symm e.1).1 ≠ i := fun h => hne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h⟩))
      have h2 : (P.equiv.symm (tip e)).1 ≠ i := fun h => hne (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h⟩))
      dsimp [g_e]; refine Finset.sum_eq_zero fun S hS => ?_
      exfalso; rcases (Finset.mem_filter.mp hS).2 with ⟨a, ha, _⟩ | ⟨a, ha, _⟩
      · exact h1 (by rw [← ha, Equiv.symm_apply_apply])
      · exact h2 (by rw [← ha, Equiv.symm_apply_apply])
    have hin_eq : ∑ e ∈ Ecr_in, g_e e = ∑ e ∈ Ein, ∑ A, occupation A e.1 * φ0 A ^ 2 := by
      let mkIn : E (rectBox (fun _ => m)) → E (torus l) :=
        fun e => (fun t : Fin 3 => P.equiv ⟨i, eBox e.1⟩ t - if t = e.2 then 1 else 0, e.2)
      have htip_in : ∀ e, tip (mkIn e) = P.equiv ⟨i, eBox e.1⟩ := fun e => funext fun t => by
        dsimp only [mkIn]; change (P.equiv ⟨i, eBox e.1⟩ t - if t = e.2 then 1 else 0) + (if t = e.2 then 1 else 0) = _
        ring
      symm; refine Finset.sum_bij (fun e _ => mkIn e) ?_ ?_ ?_ ?_
      · intro e he
        have h0 := (Finset.mem_filter.mp he).2
        have hne := hbdry_in e.1 e.2 h0
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [htip_in e, Equiv.symm_apply_apply]; exact hne⟩, by rw [htip_in e, Equiv.symm_apply_apply]⟩
      · intro e1 _ e2 _ he
        have hd : e1.2 = e2.2 := (Prod.mk.inj he).2
        have htp : tip (mkIn e1) = tip (mkIn e2) := by
          change (fun t => (mkIn e1).1 t + if t = (mkIn e1).2 then 1 else 0) =
            (fun t => (mkIn e2).1 t + if t = (mkIn e2).2 then 1 else 0)
          rw [he]
        rw [htip_in e1, htip_in e2] at htp
        exact Prod.ext (eBox.injective (eq_of_heq (Sigma.mk.inj (P.equiv.injective htp)).2)) hd
      · intro e he
        obtain ⟨hcr, hi2⟩ := Finset.mem_filter.mp he
        have hne := (Finset.mem_filter.mp hcr).2
        cases hs2 : P.equiv.symm (tip e) with | mk i2 s2 =>
        have hi2' : i2 = i := by simpa [hs2] using hi2
        subst hi2'
        let a : X (rectBox (fun _ => m)) := eBox.symm s2
        have he2 : P.equiv ⟨i2, eBox a⟩ = tip e := by
          dsimp [a]; rw [Equiv.apply_symm_apply, ← hs2, Equiv.apply_symm_apply]
        have hmk : mkIn (a, e.2) = e := Prod.ext (funext fun t => by
          dsimp [mkIn]; rw [he2]; change (e.1 t + if t = e.2 then 1 else 0) - (if t = e.2 then 1 else 0) = e.1 t; ring) rfl
        have h0 : (a e.2).val = 0 := by
          by_contra hnz; have hpos : 0 < (a e.2).val := Nat.pos_of_ne_zero hnz
          have hlt_a : (a e.2).val < m := (a e.2).isLt
          let vp : Fin m := ⟨(a e.2).val - 1, by omega⟩
          let a' : X (rectBox (fun _ => m)) := Function.update (β := fun _ => Fin m) a e.2 vp
          have ha'_self : (a' e.2).val = (a e.2).val - 1 := by
            exact congrArg Fin.val (Function.update_self e.2 vp a)
          have hlt : (a' e.2).val + 1 < m := by omega
          have hup : Function.update a' e.2 ⟨(a' e.2).val + 1, hlt⟩ = a := funext fun t => by
            by_cases ht : t = e.2
            · subst ht; rw [Function.update_self]; apply Fin.ext; dsimp only; omega
            · rw [Function.update_of_ne ht]; exact Function.update_of_ne ht _ _
          have hm := hmap a' e.2 hlt; rw [hup, he2] at hm
          have he1_eq : P.equiv ⟨i2, eBox a'⟩ = e.1 := funext fun t => by
            have := congrFun hm t
            change e.1 t + (if t = e.2 then 1 else 0) = P.equiv ⟨i2, eBox a'⟩ t + (if t = e.2 then 1 else 0) at this
            exact add_right_cancel this.symm
          apply hne; rw [hi2, ← he1_eq, Equiv.symm_apply_apply]
        exact ⟨(a, e.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, hmk⟩
      · intro e he
        have hne := hbdry_in e.1 e.2 (Finset.mem_filter.mp he).2
        dsimp [g_e]
        have hf : Finset.univ.filter (fun S : Finset (P.site i) =>
            (∃ a, P.equiv ⟨i, a⟩ = (mkIn e).1 ∧ a ∈ S) ∨ (∃ a, P.equiv ⟨i, a⟩ = tip (mkIn e) ∧ a ∈ S)) =
            (Finset.univ.filter fun A : Config (rectBox (fun _ => m)) => e.1 ∈ A).image eSet := by
          ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, htip_in e]
          constructor
          · rintro (⟨a, ha, _⟩ | ⟨a, ha, hS⟩)
            · exfalso; exact hne (by have h' := congrArg (fun p => (P.equiv.symm p).1) ha; rw [Equiv.symm_apply_apply] at h'; exact h'.symm)
            · have hae : a = eBox e.1 := eq_of_heq (Sigma.mk.inj (P.equiv.injective ha)).2
              exact ⟨eSet.symm S, by
                change e.1 ∈ S.image eBox.symm
                exact Finset.mem_image.mpr ⟨a, hS, by rw [hae, eBox.symm_apply_apply]⟩, eSet.apply_symm_apply S⟩
          · rintro ⟨A, hA, rfl⟩; exact Or.inr ⟨eBox e.1, rfl, Finset.mem_image_of_mem eBox hA⟩
        rw [hf, Finset.sum_image (fun A1 _ A2 _ h => eSet.injective h)]
        rw [show (∑ A : Config (rectBox (fun _ => m)), occupation A e.1 * φ0 A ^ 2) =
            ∑ A ∈ Finset.univ.filter (fun A => e.1 ∈ A), φ0 A ^ 2 by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun A _ => ?_
          unfold occupation; by_cases hA : e.1 ∈ A <;> simp [hA]]
        rfl
    have hout_eq' : ∑ e ∈ Ecr_out, g_e e = ∑ e ∈ Eout, ∑ A, occupation A e.1 * φ0 A ^ 2 := by
      symm; refine Finset.sum_bij (fun e _ => (P.equiv ⟨i, eBox e.1⟩, e.2)) ?_ ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp only; rw [Equiv.symm_apply_apply]; exact (hbdry e.1 e.2 (Finset.mem_filter.mp he).2).symm⟩,
          by dsimp only; rw [Equiv.symm_apply_apply]⟩
      · intro e1 _ e2 _ he
        exact Prod.ext (eBox.injective (eq_of_heq (Sigma.mk.inj (P.equiv.injective (Prod.mk.inj he).1)).2))
          (Prod.mk.inj he).2
      · intro e he
        obtain ⟨hcr, hi1⟩ := Finset.mem_filter.mp he
        have hne := (Finset.mem_filter.mp hcr).2
        cases hs1 : P.equiv.symm e.1 with | mk i1 s1 =>
        have hi1' : i1 = i := by simpa [hs1] using hi1
        subst hi1'
        let a : X (rectBox (fun _ => m)) := eBox.symm s1
        have he1 : P.equiv ⟨i1, eBox a⟩ = e.1 := by dsimp [a]; rw [Equiv.apply_symm_apply, ← hs1, Equiv.apply_symm_apply]
        have heq : (a e.2).val + 1 = m := by
          by_contra hnm; have hlt_a : (a e.2).val < m := (a e.2).isLt
          have hlt : (a e.2).val + 1 < m := by omega
          have hm := hmap a e.2 hlt; rw [he1] at hm
          apply hne; rw [hi1, ← hm, Equiv.symm_apply_apply]
        exact ⟨(a, e.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, Prod.ext he1 rfl⟩
      · intro e he
        have hne := hbdry e.1 e.2 (Finset.mem_filter.mp he).2
        dsimp [g_e]
        have hf : Finset.univ.filter (fun S : Finset (P.site i) =>
            (∃ a, P.equiv ⟨i, a⟩ = P.equiv ⟨i, eBox e.1⟩ ∧ a ∈ S) ∨
            (∃ a, P.equiv ⟨i, a⟩ = tip (P.equiv ⟨i, eBox e.1⟩, e.2) ∧ a ∈ S)) =
            (Finset.univ.filter fun A : Config (rectBox (fun _ => m)) => e.1 ∈ A).image eSet := by
          ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro (⟨a, ha, hS⟩ | ⟨a, ha, _⟩)
            · have hae : a = eBox e.1 := eq_of_heq (Sigma.mk.inj (P.equiv.injective ha)).2
              exact ⟨eSet.symm S, by
                change e.1 ∈ S.image eBox.symm
                exact Finset.mem_image.mpr ⟨a, hS, by rw [hae, eBox.symm_apply_apply]⟩, eSet.apply_symm_apply S⟩
            · exfalso; exact hne (by rw [← ha, Equiv.symm_apply_apply])
          · rintro ⟨A, hA, rfl⟩; exact Or.inl ⟨eBox e.1, rfl, Finset.mem_image_of_mem eBox hA⟩
        rw [hf, Finset.sum_image (fun A1 _ A2 _ h => eSet.injective h)]
        rw [show (∑ A : Config (rectBox (fun _ => m)), occupation A e.1 * φ0 A ^ 2) =
            ∑ A ∈ Finset.univ.filter (fun A => e.1 ∈ A), φ0 A ^ 2 by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun A _ => ?_
          unfold occupation; by_cases hA : e.1 ∈ A <;> simp [hA]]
        rfl
    dsimp [dB]; rw [show (∑ e ∈ Ecr, g_e e) = _ from hcr_split, hout_eq', hin_eq]
    have hsum_eq : (∑ e ∈ Eout, ∑ A, occupation A e.1 * φ0 A ^ 2) + (∑ e ∈ Ein, ∑ A, occupation A e.1 * φ0 A ^ 2) =
        ∑ A, ((∑ e ∈ Eout, occupation A e.1) + (∑ e ∈ Ein, occupation A e.1)) * φ0 A ^ 2 := by
      rw [Finset.sum_comm (s := Eout), Finset.sum_comm (s := Ein), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, add_mul]
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [hdef A]; ring
  linarith only [he_eq, hd_eq]

/-! ### 2. Slab `BlockPart` with identical `{a, b}` cube counts per slab and width-1 remainder slabs -/

lemma slabIdx_cube {m z : ℕ} (hm : 0 < m) (j0 : Fin z) (a0 : Fin m) :
    (j0.val * m + a0.val) < z * m ∧ (j0.val * m + a0.val) / m = j0.val := by
  have hlt : j0.val * m + a0.val < z * m := by
    calc j0.val * m + a0.val < j0.val * m + m := Nat.add_lt_add_left a0.isLt _
      _ = (j0.val + 1) * m := by ring
      _ ≤ z * m := Nat.mul_le_mul_right m j0.isLt
  have h1 : j0.val * m + a0.val = a0.val + j0.val * m := by ring
  exact ⟨hlt, by rw [h1, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt a0.isLt, zero_add]⟩

lemma card_pair_lt_sq (z q : ℕ) (hq : q ≤ z ^ 2) :
    (Finset.univ.filter fun p : Fin z × Fin z => p.1.val * z + p.2.val < q).card = q := by
  by_cases hz : z = 0
  · subst hz; simp at hq; subst hq; simp
  · have hzp : 0 < z := Nat.pos_of_ne_zero hz
    let eP : Fin z × Fin z ≃ Fin (z ^ 2) :=
      { toFun := fun ⟨i, j⟩ => ⟨i.val * z + j.val, by nlinarith [i.isLt, j.isLt]⟩
        invFun := fun k => (⟨k.val / z, Nat.div_lt_of_lt_mul (by nlinarith [k.isLt])⟩,
          ⟨k.val % z, Nat.mod_lt _ hzp⟩)
        left_inv := fun ⟨i, j⟩ => Prod.ext
          (Fin.ext (by
            have h1 : i.val * z + j.val = j.val + i.val * z := Nat.add_comm _ _
            change (i.val * z + j.val) / z = i.val
            rw [h1, Nat.add_mul_div_right _ _ hzp, Nat.div_eq_of_lt j.isLt, Nat.zero_add]))
          (Fin.ext (by
            have h1 : i.val * z + j.val = j.val + i.val * z := Nat.add_comm _ _
            change (i.val * z + j.val) % z = j.val
            rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]))
        right_inv := fun k => Fin.ext (by
          change (k.val / z) * z + k.val % z = k.val
          rw [Nat.mul_comm]; exact Nat.div_add_mod k.val z) }
    calc (Finset.univ.filter fun p : Fin z × Fin z => p.1.val * z + p.2.val < q).card
        = (Finset.univ.filter fun k : Fin (z ^ 2) => k.val < q).card :=
          Finset.card_bij (fun p _ => eP p)
            (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
            (fun _ _ _ _ he => eP.injective he)
            (fun k hk => ⟨eP.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hval : (eP (eP.symm k)).val = k.val := congrArg Fin.val (eP.apply_symm_apply k)
              change (eP (eP.symm k)).val < q
              rw [hval]; exact (Finset.mem_filter.mp hk).2⟩, eP.apply_symm_apply k⟩)
      _ = (Finset.range q).card :=
          Finset.card_bij (fun k _ => k.val)
            (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
            (fun _ _ _ _ he => Fin.ext he)
            (fun n hn => ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hq⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
      _ = q := Finset.card_range q

noncomputable def mkSlabPart (l m z r q_b a b : ℕ)
    (hm : 1 ≤ m) (hz : 2 ≤ z) (hzm : z * m + r = l + 3)
    (hka : 2 * a + 1 ≤ m ^ 3) (hkb : 2 * b + 1 ≤ m ^ 3) :
    BlockPart l (z + r) :=
  let Rem := {x : X (torus l) // ∃ t : Fin 3, z * m ≤ (x t).val}
  let Cube := Fin z × Fin z × Fin z
  let toX : Cube → X (rectBox (fun _ => m)) → X (torus l) := fun ⟨j0, j1, j2⟩ u t =>
    (((if t = 0 then j0.val else if t = 1 then j1.val else j2.val) * m + (u t).val : ℕ) : ZMod (l + 3))
  let htoX_val : ∀ (j : Cube) (u : X (rectBox (fun _ => m))) (t : Fin 3),
      (toX j u t).val = (if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) * m + (u t).val := fun j u t => by
    dsimp [toX]
    have hj : (if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) < z := by
      fin_cases t <;> simp [j.1.isLt, j.2.1.isLt, j.2.2.isLt]
    have hlt : (if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) * m + (u t).val < l + 3 := by
      have h1 := (slabIdx_cube hm ⟨_, hj⟩ (u t)).1; dsimp only at h1; omega
    exact ZMod.val_natCast_of_lt hlt
  let e : (Σ i : Cube ⊕ Rem, Sum.elim (fun _ => X (rectBox (fun _ => m))) (fun _ => Unit) i) ≃ X (torus l) :=
    { toFun := fun ⟨i, s⟩ => match i, s with
        | Sum.inl j, u => toX j u
        | Sum.inr x, _ => x.1
      invFun := fun x =>
        if h : ∃ t : Fin 3, z * m ≤ (x t).val then
          ⟨Sum.inr ⟨x, h⟩, ()⟩
        else
          ⟨Sum.inl (⟨(x 0).val / m, Nat.div_lt_of_lt_mul (by push Not at h; linarith [h 0])⟩,
                    ⟨(x 1).val / m, Nat.div_lt_of_lt_mul (by push Not at h; linarith [h 1])⟩,
                    ⟨(x 2).val / m, Nat.div_lt_of_lt_mul (by push Not at h; linarith [h 2])⟩),
           fun t => ⟨(x t).val % m, Nat.mod_lt _ hm⟩⟩
      left_inv := fun ⟨i, s⟩ => match i, s with
        | Sum.inl j, u => by
          have hno : ¬ ∃ t : Fin 3, z * m ≤ (toX j u t).val := by
            rintro ⟨t, ht⟩; rw [htoX_val j u t] at ht
            have hj : (if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) < z := by
              fin_cases t <;> simp [j.1.isLt, j.2.1.isLt, j.2.2.isLt]
            have h1 := (slabIdx_cube hm ⟨_, hj⟩ (u t)).1; dsimp only at h1; omega
          simp only [dite_eq_right hno]
          have hd0 : (toX j u 0).val / m = j.1.val := by
            rw [htoX_val j u 0]; have := (slabIdx_cube hm j.1 (u 0)).2; simpa using this
          have hd1 : (toX j u 1).val / m = j.2.1.val := by
            rw [htoX_val j u 1]; have := (slabIdx_cube hm j.2.1 (u 1)).2; simpa using this
          have hd2 : (toX j u 2).val / m = j.2.2.val := by
            rw [htoX_val j u 2]; have := (slabIdx_cube hm j.2.2 (u 2)).2; simpa using this
          have hj_eq : (⟨(toX j u 0).val / m, Nat.div_lt_of_lt_mul (by push Not at hno; linarith [hno 0])⟩,
              ⟨(toX j u 1).val / m, Nat.div_lt_of_lt_mul (by push Not at hno; linarith [hno 1])⟩,
              ⟨(toX j u 2).val / m, Nat.div_lt_of_lt_mul (by push Not at hno; linarith [hno 2])⟩) = j := by
            cases j with | mk j0 j12 => cases j12 with | mk j1 j2 =>
            exact Prod.ext (Fin.ext hd0) (Prod.ext (Fin.ext hd1) (Fin.ext hd2))
          have hm_eq : (fun t : Fin 3 => (⟨(toX j u t).val % m, Nat.mod_lt _ hm⟩ : Fin m)) = u := funext fun t => by
            apply Fin.ext; change (toX j u t).val % m = (u t).val; rw [htoX_val j u t]
            rw [Nat.add_comm, Nat.mul_comm _ m, Nat.add_mul_mod_self_left]
            exact Nat.mod_eq_of_lt (u t).isLt
          have hsig : ∀ {j' j : Cube} (h : j' = j) (u' u : X (rectBox (fun _ => m))),
              u' = u → (⟨Sum.inl j', u'⟩ : Σ i : Cube ⊕ Rem, Sum.elim (fun _ => X (rectBox (fun _ => m))) (fun _ => Unit) i) =
                ⟨Sum.inl j, u⟩ := by
            rintro _ _ rfl _ _ rfl; rfl
          exact hsig hj_eq _ _ hm_eq
        | Sum.inr x, () => by change (if h : ∃ t : Fin 3, z * m ≤ (x.1 t).val then _ else _) = _; rw [dite_eq_left x.2]
      right_inv := fun x => by
        by_cases h : ∃ t : Fin 3, z * m ≤ (x t).val
        · dsimp only; rw [dite_eq_left h]
        · dsimp only; rw [dite_eq_right h]; funext t
          apply ZMod.val_injective
          exact (htoX_val (⟨(x 0).val / m, Nat.div_lt_of_lt_mul (by push Not at h; linarith [h 0])⟩,
              ⟨(x 1).val / m, Nat.div_lt_of_lt_mul (by push Not at h; linarith [h 1])⟩,
              ⟨(x 2).val / m, Nat.div_lt_of_lt_mul (by push Not at h; linarith [h 2])⟩)
            (fun t => ⟨(x t).val % m, Nat.mod_lt _ hm⟩) t).trans (by
              have hq : (if t = 0 then (x 0).val / m else if t = 1 then (x 1).val / m else (x 2).val / m) = (x t).val / m := by
                fin_cases t <;> rfl
              change (if t = 0 then (x 0).val / m else if t = 1 then (x 1).val / m else (x 2).val / m) * m + (x t).val % m = (x t).val
              rw [hq, Nat.mul_comm, Nat.div_add_mod]) }
  { Idx := Cube ⊕ Rem
    fintypeIdx := inferInstance
    decEqIdx := inferInstance
    site := Sum.elim (fun _ => X (rectBox (fun _ => m))) (fun _ => Unit)
    fintypeSite := fun i => match i with
      | Sum.inl _ => (inferInstance : Fintype (X (rectBox (fun _ => m))))
      | Sum.inr _ => (inferInstance : Fintype Unit)
    decEqSite := fun i => match i with
      | Sum.inl _ => (inferInstance : DecidableEq (X (rectBox (fun _ => m))))
      | Sum.inr _ => (inferInstance : DecidableEq Unit)
    equiv := e
    slab := fun i => match i with
      | Sum.inl j => ⟨j.1.val, by omega⟩
      | Sum.inr x =>
        if h : (x.1 0).val < z * m then
          ⟨(x.1 0).val / m, by have := Nat.div_lt_of_lt_mul (show (x.1 0).val < m * z by linarith); omega⟩
        else
          ⟨z + ((x.1 0).val - z * m), by have := (x.1 0).val_lt; omega⟩
    deg := fun i => match i with
      | Sum.inl j => if j.2.1.val * z + j.2.2.val < q_b then b else a
      | Sum.inr _ => 0
    hk := fun i => match i with
      | Sum.inl j => by
        change 2 * (if j.2.1.val * z + j.2.2.val < q_b then b else a) + 1 ≤ Fintype.card (X (rectBox (fun _ => m)))
        have hc : Fintype.card (X (rectBox (fun _ => m))) = m ^ 3 := by
          rw [Conjectures.EdgePublic.FerroSingleDeficitEntropy.card_X]; simp [V, rectBox]
        rw [hc]; split_ifs <;> assumption
      | Sum.inr _ => by simp }

lemma mkSlabPart_slabM_lo {l m z r q_b a b : ℕ}
    (hm : 1 ≤ m) (hz : 2 ≤ z) (hzm : z * m + r = l + 3)
    (hka : 2 * a + 1 ≤ m ^ 3) (hkb : 2 * b + 1 ≤ m ^ 3)
    (hR10 : 10 ≤ l + 3) (hblk4 : 4 ≤ m ^ 3 - 2 * max a b)
    (s : Fin (z + r)) :
    4 ≤ (mkSlabPart l m z r q_b a b hm hz hzm hka hkb).slabM s := by
  let P := mkSlabPart l m z r q_b a b hm hz hzm hka hkb
  have hslab_eq : ∀ i, P.slab i = s ↔ (P.slab i).val = s.val := fun _ => Fin.ext_iff
  have hsum_eq : P.slabM s = ∑ i ∈ Finset.univ.filter (fun i : P.Idx => (P.slab i).val = s.val), P.blkSize i := by
    unfold BlockPart.slabM; congr 1
  rw [hsum_eq]
  by_cases hs : s.val < z
  · let j0 : Fin (z + r) := s
    let c0 : P.Idx := Sum.inl (⟨s.val, hs⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
    have hmem : c0 ∈ Finset.univ.filter (fun i : P.Idx => (P.slab i).val = s.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hge := Finset.single_le_sum (f := P.blkSize) (fun _ _ => Nat.zero_le _) hmem
    have hbs : 4 ≤ P.blkSize c0 := by
      unfold BlockPart.blkSize
      have hc : Fintype.card (P.site c0) = m ^ 3 := by
        change Fintype.card (X (rectBox (fun _ => m))) = m ^ 3
        rw [Conjectures.EdgePublic.FerroSingleDeficitEntropy.card_X]; simp [V, rectBox]
      rw [hc]
      have hd : P.deg c0 ≤ max a b := by
        change (if (0 : ℕ) * z + 0 < q_b then b else a) ≤ max a b
        split_ifs
        · exact le_max_right _ _
        · exact le_max_left _ _
      omega
    exact hbs.trans hge
  · have hx0_lt : z * m + (s.val - z) < l + 3 := by have := s.isLt; omega
    let f0 : Fin 4 → X (torus l) := fun t d =>
      if d = 0 then ((z * m + (s.val - z) : ℕ) : ZMod (l + 3))
      else if d = 1 then (t.val : ZMod (l + 3)) else 0
    have hinj : Function.Injective f0 := fun t1 t2 he => Fin.ext (by
      have h1 := congrArg ZMod.val (congrFun he 1)
      change ((t1.val : ZMod (l + 3)).val) = ((t2.val : ZMod (l + 3)).val) at h1
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
      exact h1)
    let mkR : Fin 4 → P.Idx := fun t =>
      Sum.inr ⟨f0 t, ⟨0, by
        have h0 : (f0 t 0).val = z * m + (s.val - z) := ZMod.val_natCast_of_lt hx0_lt
        omega⟩⟩
    let S4 : Finset P.Idx := Finset.univ.image mkR
    have hsub : S4 ⊆ Finset.univ.filter (fun i : P.Idx => (P.slab i).val = s.val) := fun i hi => by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h0 : (f0 t 0).val = z * m + (s.val - z) := ZMod.val_natCast_of_lt hx0_lt
      change (if h : (f0 t 0).val < z * m then (⟨(f0 t 0).val / m, _⟩ : Fin (z + r))
        else ⟨z + ((f0 t 0).val - z * m), _⟩).val = s.val
      split_ifs with hlt
      · omega
      · dsimp only; omega
    have hle : ∑ i ∈ S4, P.blkSize i ≤ ∑ i ∈ Finset.univ.filter (fun i : P.Idx => (P.slab i).val = s.val), P.blkSize i :=
      Finset.sum_le_sum_of_subset hsub
    have hS4_sum : ∑ i ∈ S4, P.blkSize i = 4 := by
      have hmk_inj : Function.Injective mkR := fun t1 t2 he =>
        hinj (congrArg Subtype.val (Sum.inr.inj he))
      dsimp only [S4]
      rw [Finset.sum_image fun t1 _ t2 _ he => hmk_inj he]
      have hone : ∀ t : Fin 4, P.blkSize (mkR t) = 1 := fun _ => by
        unfold BlockPart.blkSize; change Fintype.card Unit - 2 * 0 = 1; simp
      simp_rw [hone]; simp
    omega

lemma mkSlabPart_slabM_hi {l m z r q_b a b : ℕ}
    (hm : 1 ≤ m) (hz : 2 ≤ z) (hzm : z * m + r = l + 3)
    (hka : 2 * a + 1 ≤ m ^ 3) (hkb : 2 * b + 1 ≤ m ^ 3)
    (s : Fin (z + r)) :
    (mkSlabPart l m z r q_b a b hm hz hzm hka hkb).slabM s ≤ m * (l + 3) ^ 2 := by
  let P := mkSlabPart l m z r q_b a b hm hz hzm hka hkb
  have h1 : P.slabM s ≤ (Finset.univ.filter fun x : X (torus l) => (P.slab (P.equiv.symm x).1).val = s.val).card := by
    calc P.slabM s = ∑ i ∈ Finset.univ.filter (fun i : P.Idx => P.slab i = s), P.blkSize i := rfl
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : P.Idx => P.slab i = s), Fintype.card (P.site i) :=
            Finset.sum_le_sum fun i _ => Nat.sub_le _ _
      _ = ∑ i ∈ Finset.univ.filter (fun i : P.Idx => P.slab i = s), (Finset.univ : Finset (P.site i)).card := rfl
      _ = ((Finset.univ.filter (fun i : P.Idx => P.slab i = s)).sigma fun i => (Finset.univ : Finset (P.site i))).card :=
            (Finset.card_sigma _ _).symm
      _ = (Finset.univ.filter fun x : X (torus l) => (P.slab (P.equiv.symm x).1).val = s.val).card :=
            Finset.card_bij (fun ⟨i, a⟩ _ => P.equiv ⟨i, a⟩)
              (fun ⟨i, a⟩ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [Equiv.symm_apply_apply]; exact congrArg Fin.val (Finset.mem_filter.mp (Finset.mem_sigma.mp h).1).2⟩)
              (fun _ _ _ _ he => P.equiv.injective he)
              (fun x hx => ⟨P.equiv.symm x, Finset.mem_sigma.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _⟩,
                Equiv.apply_symm_apply _ _⟩)
  refine h1.trans ?_
  have hslab_val : ∀ x : X (torus l),
      (P.slab (P.equiv.symm x).1).val =
        if (x 0).val < z * m then (x 0).val / m else z + ((x 0).val - z * m) := fun x => by
    by_cases hrem : ∃ t : Fin 3, z * m ≤ (x t).val
    · have hx1 : (P.equiv.symm x).1 = Sum.inr ⟨x, hrem⟩ := by
        have h0 : P.equiv.symm x = ⟨Sum.inr ⟨x, hrem⟩, ()⟩ := by
          change (if h : ∃ t : Fin 3, z * m ≤ (x t).val then _ else _) = _
          exact dite_eq_left hrem
        exact congrArg Sigma.fst h0
      rw [hx1]
      change (if h : (x 0).val < z * m then (⟨(x 0).val / m, _⟩ : Fin (z + r))
        else ⟨z + ((x 0).val - z * m), _⟩).val = _
      split_ifs <;> rfl
    · push Not at hrem
      have hno : ¬ ∃ t : Fin 3, z * m ≤ (x t).val := not_exists.mpr fun t ht => not_lt.mpr ht (hrem t)
      have hx1 : (P.equiv.symm x).1 =
          Sum.inl (⟨(x 0).val / m, Nat.div_lt_of_lt_mul (by linarith [hrem 0])⟩,
                   ⟨(x 1).val / m, Nat.div_lt_of_lt_mul (by linarith [hrem 1])⟩,
                   ⟨(x 2).val / m, Nat.div_lt_of_lt_mul (by linarith [hrem 2])⟩) := by
        have h0 : P.equiv.symm x = ⟨Sum.inl (⟨(x 0).val / m, Nat.div_lt_of_lt_mul (by linarith [hrem 0])⟩,
            ⟨(x 1).val / m, Nat.div_lt_of_lt_mul (by linarith [hrem 1])⟩,
            ⟨(x 2).val / m, Nat.div_lt_of_lt_mul (by linarith [hrem 2])⟩),
            fun t => ⟨(x t).val % m, Nat.mod_lt _ hm⟩⟩ := by
          change (if h : ∃ t : Fin 3, z * m ≤ (x t).val then _ else _) = _
          exact dite_eq_right hno
        exact congrArg Sigma.fst h0
      rw [hx1, ite_eq_left (hrem 0)]; rfl
  by_cases hs : s.val < z
  · let T := Finset.univ.filter fun x : X (torus l) => (x 0).val / m = s.val ∧ (x 0).val < z * m
    have hsub : (Finset.univ.filter fun x : X (torus l) => (P.slab (P.equiv.symm x).1).val = s.val) ⊆ T := fun x hx => by
      have hsx := (Finset.mem_filter.mp hx).2; rw [hslab_val x] at hsx
      by_cases h0 : (x 0).val < z * m
      · rw [ite_eq_left h0] at hsx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsx, h0⟩
      · rw [ite_eq_right h0] at hsx; omega
    refine (Finset.card_le_card hsub).trans ?_
    have he : T.card ≤ Fintype.card (Fin m × ZMod (l + 3) × ZMod (l + 3)) := by
      refine Finset.card_le_card_of_injOn (fun x => (⟨(x 0).val % m, Nat.mod_lt _ hm⟩, x 1, x 2))
        (fun _ _ => Finset.mem_univ _) (fun x1 h1 x2 h2 he => by
          have hq1 := (Finset.mem_filter.mp h1).2.1
          have hq2 := (Finset.mem_filter.mp h2).2.1
          have hm12 := congrArg (fun p => p.1.val) he
          have h0 : x1 0 = x2 0 := ZMod.val_injective _ (by
            have d1 := Nat.div_add_mod (x1 0).val m
            have d2 := Nat.div_add_mod (x2 0).val m
            have h1' : m * s.val + (x1 0).val % m = (x1 0).val := by rwa [hq1] at d1
            have h2' : m * s.val + (x2 0).val % m = (x2 0).val := by rwa [hq2] at d2
            have hm' : (x1 0).val % m = (x2 0).val % m := hm12
            omega)
          funext t; fin_cases t
          · exact h0
          · exact congrArg (fun p => p.2.1) he
          · exact congrArg (fun p => p.2.2) he)
    simpa [Fintype.card_prod, ZMod.card, sq, mul_assoc] using he
  · let T := Finset.univ.filter fun x : X (torus l) => (x 0).val = z * m + (s.val - z)
    have hsub : (Finset.univ.filter fun x : X (torus l) => (P.slab (P.equiv.symm x).1).val = s.val) ⊆ T := fun x hx => by
      have hsx := (Finset.mem_filter.mp hx).2; rw [hslab_val x] at hsx
      by_cases h0 : (x 0).val < z * m
      · rw [ite_eq_left h0] at hsx
        have : (x 0).val / m < z := Nat.div_lt_of_lt_mul (by linarith)
        omega
      · rw [ite_eq_right h0] at hsx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hcard_T : T.card ≤ (l + 3) ^ 2 := by
      have he : T.card ≤ Fintype.card (ZMod (l + 3) × ZMod (l + 3)) := by
        refine Finset.card_le_card_of_injOn (fun x => (x 1, x 2))
          (fun _ _ => Finset.mem_univ _) (fun x1 h1 x2 h2 he => funext fun t => by
            fin_cases t
            · exact ZMod.val_injective _ ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
            · exact congrArg Prod.fst he
            · exact congrArg Prod.snd he)
      simpa [Fintype.card_prod, ZMod.card, sq] using he
    exact ((Finset.card_le_card hsub).trans hcard_T).trans (Nat.le_mul_of_pos_left _ hm)


end LowerB1d

end FerroHelix
