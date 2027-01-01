import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB2e2

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroSpinGap hiding R X tip V card_X R_pos V_eq_R_pow

/-!
Window lower bound Case B2, Part 6:
`site_block_proj_W_lower` combining `site_hopf_bounds`, `intra_edge_kernel_le`,
`cross_edge_kernel_le`, and `cinner_cross_swap_eq` to bound the Rayleigh quotient
of the spin-`p`-projected smoothly twisted `mkSlabPartGen` product state.
-/

namespace FerroHelix

section LowerB2f

/-- On a 1-site block `Unit`, `cinnerB` against `actAllB g` of the rotated vacuum ket equals `polyF`. -/
lemma rem_site_quad_eq_polyF {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {ω : ℂ} (hω : ‖ω‖ = 1) (α β γ : ℝ) :
    let φ0 : Finset Unit → ℂ := fun S => if S = ∅ then 1 else 0
    let φR : Finset Unit → ℂ := actSiteAll (fun _ => rotMat x ω) φ0
    cinnerB φR (actAllB (su2 α β γ) φR) = polyF x ω α β γ := by
  intro φ0 φR
  have hmove := actSiteAll_conjTranspose_mul (fun _ : Unit => (rotMat x ω)ᴴ) φ0 (actAllB (su2 α β γ) φR)
  rw [show cinnerB φR (actAllB (su2 α β γ) φR) =
      cinnerB φ0 (actSiteAll (fun _ : Unit => (rotMat x ω)ᴴ) (actAllB (su2 α β γ) φR)) by
    simpa only [Matrix.conjTranspose_conjTranspose] using hmove.symm]
  change cinnerB φ0 (actSiteAll _ (actSiteAll (fun _ : Unit => su2 α β γ) (actSiteAll _ φ0))) = _
  rw [actSiteAll_mul, actSiteAll_mul]
  change cinnerB φ0 (actSiteAll (fun _ => hMat x ω α β γ) φ0) = _
  unfold cinnerB actSiteAll
  rw [Finset.sum_eq_single (∅ : Finset Unit)]
  · rw [Finset.sum_eq_single (∅ : Finset Unit)]
    · have hp : (∏ u : Unit, hMat x ω α β γ (indB ∅ u) (indB ∅ u)) = hMat x ω α β γ 0 0 := by
        rw [Finset.univ_unique, Finset.prod_singleton]; rfl
      rw [hp]; simp only [φ0, ite_true, star_one, one_mul, mul_one]
      rw [← rotMat_quad_eq_polyF]
      simp only [hMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
    · intro S _ hS; simp [φ0, hS]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro S _ hS; simp [φ0, hS]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Factor `cinner (P.prodState φR) (actAll g (P.prodState φR))` over blocks. -/
lemma cinner_prodState_actAll_eq {l z : ℕ} (P : BlockPart l z)
    (g : Matrix (Fin 2) (Fin 2) ℂ) (φR : ∀ i : P.Idx, Finset (P.site i) → ℂ) :
    cinner (P.prodState φR) (actAll g (P.prodState φR)) =
      ∏ i : P.Idx, cinnerB (φR i) (actAllB g (φR i)) := by
  have hact : ∀ A : Config (torus l),
      actAll g (P.prodState φR) A =
      ∏ i : P.Idx, actAllB g (φR i) (P.cfgEquiv.symm A i) := fun A => by
    let fB : Config (torus l) → ℂ := fun B =>
      (∏ y : X (torus l), g (indB A y) (indB B y)) * P.prodState φR B
    change ∑ B : Config (torus l), fB B = _
    refine (Equiv.sum_comp P.cfgEquiv fB).symm.trans ?_
    have hpr : ∀ C : (∀ i : P.Idx, Finset (P.site i)),
        fB (P.cfgEquiv C) =
        ∏ i : P.Idx, ((∏ u : P.site i, g (indB (P.cfgEquiv.symm A i) u) (indB (C i) u)) * φR i (C i)) := by
      intro C; dsimp only [fB]; rw [Finset.prod_mul_distrib]; congr 1
      · rw [← Equiv.prod_comp P.equiv, Fintype.prod_sigma]
        exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun u _ => by
          have h1 : indB (P.cfgEquiv C) (P.equiv ⟨i, u⟩) = indB (C i) u := P.ind_cfgEquiv C i u
          have h2 : indB A (P.equiv ⟨i, u⟩) = indB (P.cfgEquiv.symm A i) u := by
            rw [← P.ind_cfgEquiv (P.cfgEquiv.symm A) i u, P.cfgEquiv.apply_symm_apply]
          rw [h1, h2]
      · dsimp [BlockPart.prodState]; rw [P.cfgEquiv.symm_apply_apply]
    refine (Finset.sum_congr rfl fun C _ => hpr C).trans ?_
    exact (Fintype.prod_sum fun i S =>
      (∏ u : P.site i, g (indB (P.cfgEquiv.symm A i) u) (indB S u)) * φR i S).symm
  let fA : Config (torus l) → ℂ := fun A => star (P.prodState φR A) * actAll g (P.prodState φR) A
  change ∑ A : Config (torus l), fA A = _
  refine (Equiv.sum_comp P.cfgEquiv fA).symm.trans ?_
  have hpr2 : ∀ C : (∀ i : P.Idx, Finset (P.site i)),
      fA (P.cfgEquiv C) = ∏ i : P.Idx, (star (φR i (C i)) * actAllB g (φR i) (C i)) := by
    intro C; dsimp only [fA]; rw [hact]; dsimp [BlockPart.prodState]
    rw [P.cfgEquiv.symm_apply_apply]; simp only [← Complex.star_def, star_prod, ← Finset.prod_mul_distrib]
  refine (Finset.sum_congr rfl fun C _ => hpr2 C).trans ?_
  exact (Fintype.prod_sum fun i S => star (φR i S) * actAllB g (φR i) S).symm

/-- Factor the intra-block swap term `cinner ψ (actAll g ψ) - cinner ψ (actAll g (swapState x1 x2 ψ))` over blocks. -/
lemma cinner_intra_swap_eq {l z : ℕ} (P : BlockPart l z)
    (i0 : P.Idx) (u1 u2 : P.site i0)
    (g : Matrix (Fin 2) (Fin 2) ℂ) (φR : ∀ i : P.Idx, Finset (P.site i) → ℂ) :
    let ψ := P.prodState φR
    (1 / 2 : ℂ) * (cinner ψ (actAll g ψ) - cinner ψ (actAll g (swapState (P.equiv ⟨i0, u1⟩) (P.equiv ⟨i0, u2⟩) ψ))) =
      (∏ i ∈ Finset.univ.erase i0, cinnerB (φR i) (actAllB g (φR i))) *
        ((1 / 2 : ℂ) * (cinnerB (φR i0) (actAllB g (φR i0)) -
          cinnerB (φR i0) (actAllB g (swapStateB u1 u2 (φR i0))))) := by
  intro ψ
  have hsw : swapState (P.equiv ⟨i0, u1⟩) (P.equiv ⟨i0, u2⟩) ψ =
      P.prodState (fun i => if h : i = i0 then h ▸ swapStateB u1 u2 (φR i0) else φR i) := by
    funext (A : Config (torus l)); unfold swapState BlockPart.prodState
    have hmem_cfg : ∀ (B : Config (torus l)) (j : P.Idx) (v : P.site j),
        v ∈ P.cfgEquiv.symm B j ↔ P.equiv ⟨j, v⟩ ∈ B := fun B j v => by
      have h := P.mem_cfgEquiv_iff (P.cfgEquiv.symm B) j v
      rw [P.cfgEquiv.apply_symm_apply] at h; exact h.symm
    let A0 : Config (torus l) := A.image (Equiv.swap (P.equiv ⟨i0, u1⟩) (P.equiv ⟨i0, u2⟩))
    have hpt : ∀ i : P.Idx, P.cfgEquiv.symm A0 i =
        if h : i = i0 then h ▸ (P.cfgEquiv.symm A i0).image (Equiv.swap u1 u2) else P.cfgEquiv.symm A i := fun i => by
      ext u
      have hmem : ∀ (v : X (torus l)), v ∈ A0 ↔
          Equiv.swap (P.equiv ⟨i0, u1⟩) (P.equiv ⟨i0, u2⟩) v ∈ A := fun v =>
        ⟨fun h => by obtain ⟨w, hw, he⟩ := Finset.mem_image.mp h; rw [← he, Equiv.swap_apply_self]; exact hw,
          fun h => Finset.mem_image.mpr ⟨_, h, Equiv.swap_apply_self _ _ _⟩⟩
      rw [hmem_cfg, hmem]
      by_cases hi : i = i0
      · subst hi; simp only [dite_true]
        have hmemB : u ∈ (P.cfgEquiv.symm A i).image (Equiv.swap u1 u2) ↔ Equiv.swap u1 u2 u ∈ P.cfgEquiv.symm A i :=
          ⟨fun h => by obtain ⟨w, hw, he⟩ := Finset.mem_image.mp h; rw [← he, Equiv.swap_apply_self]; exact hw,
            fun h => Finset.mem_image.mpr ⟨_, h, Equiv.swap_apply_self _ _ _⟩⟩
        rw [hmemB, hmem_cfg]
        by_cases h1 : u = u1
        · subst h1; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases h2 : u = u2
          · subst h2; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
          · have hne1 : P.equiv ⟨i, u⟩ ≠ P.equiv ⟨i, u1⟩ := fun h => h1 (eq_of_heq (Sigma.mk.inj (P.equiv.injective h)).2)
            have hne2 : P.equiv ⟨i, u⟩ ≠ P.equiv ⟨i, u2⟩ := fun h => h2 (eq_of_heq (Sigma.mk.inj (P.equiv.injective h)).2)
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne h1 h2]
      · simp only [dite_eq_right hi, hmem_cfg]
        have hne1 : P.equiv ⟨i, u⟩ ≠ P.equiv ⟨i0, u1⟩ := fun h => hi (Sigma.mk.inj (P.equiv.injective h)).1
        have hne2 : P.equiv ⟨i, u⟩ ≠ P.equiv ⟨i0, u2⟩ := fun h => hi (Sigma.mk.inj (P.equiv.injective h)).1
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    change ∏ i : P.Idx, φR i (P.cfgEquiv.symm A0 i) = _
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hpt i]; by_cases hi : i = i0
    · subst hi; simp only [dite_true, swapStateB]
    · simp only [dite_eq_right hi]
  have hc_sw : cinner ψ (actAll g (swapState (P.equiv ⟨i0, u1⟩) (P.equiv ⟨i0, u2⟩) ψ)) =
      (∏ i ∈ Finset.univ.erase i0, cinnerB (φR i) (actAllB g (φR i))) *
        cinnerB (φR i0) (actAllB g (swapStateB u1 u2 (φR i0))) := by
    rw [hsw]
    let φR' : ∀ i : P.Idx, Finset (P.site i) → ℂ := fun i => if h : i = i0 then h ▸ swapStateB u1 u2 (φR i0) else φR i
    have hact : ∀ A : Config (torus l),
        actAll g (P.prodState φR') A = ∏ i : P.Idx, actAllB g (φR' i) (P.cfgEquiv.symm A i) := fun A => by
      let fB : Config (torus l) → ℂ := fun B =>
        (∏ y : X (torus l), g (indB A y) (indB B y)) * P.prodState φR' B
      change ∑ B : Config (torus l), fB B = _
      refine (Equiv.sum_comp P.cfgEquiv fB).symm.trans ?_
      have hpr : ∀ C : (∀ i : P.Idx, Finset (P.site i)),
          fB (P.cfgEquiv C) =
          ∏ i : P.Idx, ((∏ u : P.site i, g (indB (P.cfgEquiv.symm A i) u) (indB (C i) u)) * φR' i (C i)) := fun C => by
        dsimp only [fB]; rw [Finset.prod_mul_distrib]; congr 1
        · rw [← Equiv.prod_comp P.equiv, Fintype.prod_sigma]
          exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun u _ => by
            have h1 : indB (P.cfgEquiv C) (P.equiv ⟨i, u⟩) = indB (C i) u := P.ind_cfgEquiv C i u
            have h2 : indB A (P.equiv ⟨i, u⟩) = indB (P.cfgEquiv.symm A i) u := by
              rw [← P.ind_cfgEquiv (P.cfgEquiv.symm A) i u, P.cfgEquiv.apply_symm_apply]
            rw [h1, h2]
        · dsimp [BlockPart.prodState]; rw [P.cfgEquiv.symm_apply_apply]
      refine (Finset.sum_congr rfl fun C _ => hpr C).trans ?_
      exact (Fintype.prod_sum fun i S =>
        (∏ u : P.site i, g (indB (P.cfgEquiv.symm A i) u) (indB S u)) * φR' i S).symm
    let fA : Config (torus l) → ℂ := fun A => star (ψ A) * actAll g (P.prodState φR') A
    change ∑ A : Config (torus l), fA A = _
    refine (Equiv.sum_comp P.cfgEquiv fA).symm.trans ?_
    have hpr2 : ∀ C : (∀ i : P.Idx, Finset (P.site i)),
        fA (P.cfgEquiv C) = ∏ i : P.Idx, (star (φR i (C i)) * actAllB g (φR' i) (C i)) := fun C => by
      dsimp only [fA]; rw [hact]; dsimp [ψ, BlockPart.prodState]
      rw [P.cfgEquiv.symm_apply_apply]; simp only [← Complex.star_def, star_prod, ← Finset.prod_mul_distrib]
    refine (Finset.sum_congr rfl fun C _ => hpr2 C).trans ?_
    trans ∏ i : P.Idx, cinnerB (φR i) (actAllB g (φR' i))
    · exact (Fintype.prod_sum fun i S => star (φR i S) * actAllB g (φR' i) S).symm
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0), mul_comm]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun i hi => by
        dsimp only [φR']; rw [dite_eq_right (Finset.mem_erase.mp hi).1]
    · dsimp only [φR']; rw [dite_eq_left rfl]
  rw [cinner_prodState_actAll_eq, hc_sw, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]; ring

private lemma b2f_cinnerB_re {B : Type*} [Fintype B] (v : Finset B → ℂ) :
    (cinnerB v v).re = ∑ A, ‖v A‖ ^ 2 := by
  unfold cinnerB; rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun A _ => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma b2f_pull_rest {T1 T2 Tr : Type*} [Fintype T1] [Fintype T2] [Fintype Tr]
    (a : T1 → T2 → ℂ) (r : Tr → ℂ) (b : T1 → T2 → T1 → T2 → ℂ) (s : Tr → Tr → ℂ) :
    (∑ A1, ∑ A2, ∑ Ar, (a A1 A2 * r Ar) * ∑ B1, ∑ B2, ∑ Br, b A1 A2 B1 B2 * s Ar Br) =
    (∑ Ar, ∑ Br, r Ar * s Ar Br) * ∑ A1, ∑ A2, a A1 A2 * ∑ B1, ∑ B2, b A1 A2 B1 B2 := by
  calc _ = ∑ A1, ∑ A2, ∑ Ar, ∑ B1, ∑ B2, ∑ Br, (a A1 A2 * b A1 A2 B1 B2) * (r Ar * s Ar Br) :=
        Finset.sum_congr rfl fun A1 _ => Finset.sum_congr rfl fun A2 _ => Finset.sum_congr rfl fun Ar _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B1 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B2 _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun Br _ => by ring
    _ = ∑ A1, ∑ A2, (∑ B1, ∑ B2, a A1 A2 * b A1 A2 B1 B2) * (∑ Ar, ∑ Br, r Ar * s Ar Br) :=
        Finset.sum_congr rfl fun A1 _ => Finset.sum_congr rfl fun A2 _ => by
          trans ∑ Ar, ∑ B1, ∑ B2, (a A1 A2 * b A1 A2 B1 B2) * ∑ Br, r Ar * s Ar Br
          · exact Finset.sum_congr rfl fun Ar _ => Finset.sum_congr rfl fun B1 _ =>
              Finset.sum_congr rfl fun B2 _ => (Finset.mul_sum _ _ _).symm
          rw [Finset.sum_comm]
          trans ∑ B1, ∑ B2, ∑ Ar, (a A1 A2 * b A1 A2 B1 B2) * ∑ Br, r Ar * s Ar Br
          · exact Finset.sum_congr rfl fun B1 _ => Finset.sum_comm
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun B1 _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun B2 _ => ?_
          rw [Finset.mul_sum]
    _ = _ := by
        rw [mul_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun A1 _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun A2 _ => ?_
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B1 _ => (Finset.mul_sum _ _ _).symm

private lemma b2f_cross_sw_val {l z : ℕ} (P : BlockPart l z)
    (i1 i2 : P.Idx) (heq : i1 ≠ i2) (u1 : P.site i1) (u2 : P.site i2)
    (φR : ∀ i : P.Idx, Finset (P.site i) → ℂ) (C : ∀ i : P.Idx, Finset (P.site i)) :
    let ψ := P.prodState φR
    let S : Finset P.Idx := {i1, i2}
    let swF : Finset (P.site i1) → Finset (P.site i2) → Finset (P.site i1) × Finset (P.site i2) := fun B1 B2 =>
      (if u2 ∈ B2 then insert u1 (B1.erase u1) else B1.erase u1,
       if u1 ∈ B1 then insert u2 (B2.erase u2) else B2.erase u2)
    swapState (P.equiv ⟨i1, u1⟩) (P.equiv ⟨i2, u2⟩) ψ (P.cfgEquiv C) =
      (∏ i ∈ Finset.univ \ S, φR i (C i)) * φR i1 (swF (C i1) (C i2)).1 * φR i2 (swF (C i1) (C i2)).2 := by
  intro ψ S swF; dsimp only [ψ]; unfold swapState BlockPart.prodState
  have hmem_cfg : ∀ (B : Config (torus l)) (j : P.Idx) (v : P.site j),
      v ∈ P.cfgEquiv.symm B j ↔ P.equiv ⟨j, v⟩ ∈ B := fun B j v => by
    have h := P.mem_cfgEquiv_iff (P.cfgEquiv.symm B) j v
    rw [P.cfgEquiv.apply_symm_apply] at h; exact h.symm
  let A0 : Config (torus l) := (P.cfgEquiv C).image (Equiv.swap (P.equiv ⟨i1, u1⟩) (P.equiv ⟨i2, u2⟩))
  have hpt : ∀ i : P.Idx, P.cfgEquiv.symm A0 i =
      if h1 : i = i1 then h1 ▸ (swF (C i1) (C i2)).1
      else if h2 : i = i2 then h2 ▸ (swF (C i1) (C i2)).2
      else C i := fun i => by
    ext u
    have hmem : ∀ (v : X (torus l)), v ∈ A0 ↔
        Equiv.swap (P.equiv ⟨i1, u1⟩) (P.equiv ⟨i2, u2⟩) v ∈ P.cfgEquiv C := fun v =>
      ⟨fun h => by obtain ⟨w, hw, he⟩ := Finset.mem_image.mp h; rw [← he, Equiv.swap_apply_self]; exact hw,
        fun h => Finset.mem_image.mpr ⟨_, h, Equiv.swap_apply_self _ _ _⟩⟩
    rw [hmem_cfg, hmem]
    by_cases h1 : i = i1
    · subst h1; simp only [dite_true]
      by_cases hu : u = u1
      · subst hu; rw [Equiv.swap_apply_left, P.mem_cfgEquiv_iff]; dsimp [swF]
        by_cases h2 : u2 ∈ C i2 <;> simp [h2]
      · have hn1 : P.equiv ⟨i, u⟩ ≠ P.equiv ⟨i, u1⟩ := fun h => hu (eq_of_heq (Sigma.mk.inj (P.equiv.injective h)).2)
        have hn2 : P.equiv ⟨i, u⟩ ≠ P.equiv ⟨i2, u2⟩ := fun h => heq (Sigma.mk.inj (P.equiv.injective h)).1
        rw [Equiv.swap_apply_of_ne_of_ne hn1 hn2, P.mem_cfgEquiv_iff]; dsimp [swF]
        by_cases h2 : u2 ∈ C i2 <;> simp [h2, hu]
    · simp only [dite_eq_right h1]
      by_cases h2 : i = i2
      · subst h2; simp only [dite_true]
        by_cases hu : u = u2
        · subst hu; rw [Equiv.swap_apply_right, P.mem_cfgEquiv_iff]; dsimp [swF]
          by_cases hb1 : u1 ∈ C i1 <;> simp [hb1]
        · have hn1 : P.equiv ⟨i, u⟩ ≠ P.equiv ⟨i1, u1⟩ := fun h => h1 (Sigma.mk.inj (P.equiv.injective h)).1
          have hn2 : P.equiv ⟨i, u⟩ ≠ P.equiv ⟨i, u2⟩ := fun h => hu (eq_of_heq (Sigma.mk.inj (P.equiv.injective h)).2)
          rw [Equiv.swap_apply_of_ne_of_ne hn1 hn2, P.mem_cfgEquiv_iff]; dsimp [swF]
          by_cases hb1 : u1 ∈ C i1 <;> simp [hb1, hu]
      · simp only [dite_eq_right h2]
        have hn1 : P.equiv ⟨i, u⟩ ≠ P.equiv ⟨i1, u1⟩ := fun h => h1 (Sigma.mk.inj (P.equiv.injective h)).1
        have hn2 : P.equiv ⟨i, u⟩ ≠ P.equiv ⟨i2, u2⟩ := fun h => h2 (Sigma.mk.inj (P.equiv.injective h)).1
        rw [Equiv.swap_apply_of_ne_of_ne hn1 hn2, P.mem_cfgEquiv_iff]
  have hS_eq : Finset.univ \ S = (Finset.univ.erase i1).erase i2 := by ext i; simp [S, and_comm]
  change ∏ i : P.Idx, φR i (P.cfgEquiv.symm A0 i) = _
  rw [hS_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1),
    ← Finset.mul_prod_erase (Finset.univ.erase i1) _ (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ _⟩)]
  rw [hpt i1, hpt i2]; simp only [dite_true, dite_eq_right (Ne.symm heq)]
  have hr : ∏ i ∈ (Finset.univ.erase i1).erase i2, φR i (P.cfgEquiv.symm A0 i) =
      ∏ i ∈ (Finset.univ.erase i1).erase i2, φR i (C i) :=
    Finset.prod_congr rfl fun i hi => by
      rw [hpt i, dite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
        dite_eq_right (Finset.mem_erase.mp hi).1]
  rw [hr]; ring

private def b2f_eqS {l z : ℕ} (P : BlockPart l z) (i1 i2 : P.Idx) (heq : i1 ≠ i2) :
    (Finset (P.site i1) × Finset (P.site i2) × (∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1))) ≃
      (∀ i : P.Idx, Finset (P.site i)) :=
  { toFun := fun ⟨c1, c2, Cr⟩ i => if h1 : i = i1 then h1 ▸ c1 else if h2 : i = i2 then h2 ▸ c2 else Cr ⟨i, h1, h2⟩
    invFun := fun C => (C i1, C i2, fun i => C i.1)
    left_inv := fun ⟨_, _, _⟩ => Prod.ext (by simp) (Prod.ext (by simp [Ne.symm heq])
      (funext fun i => by simp [i.2.1, i.2.2]))
    right_inv := fun _ => funext fun i => by
      by_cases h1 : i = i1
      · subst h1; simp
      · by_cases h2 : i = i2
        · subst h2; simp [h1]
        · simp [h1, h2] }

private lemma b2f_cross_mid {l z : ℕ} (P : BlockPart l z)
    (i1 i2 : P.Idx) (heq : i1 ≠ i2) (u1 : P.site i1) (u2 : P.site i2)
    (g : Matrix (Fin 2) (Fin 2) ℂ) (φR : ∀ i : P.Idx, Finset (P.site i) → ℂ)
    (A1 : Finset (P.site i1)) (A2 : Finset (P.site i2))
    (Ar : ∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1)) :
    let S : Finset P.Idx := {i1, i2}
    let eqS := b2f_eqS P i1 i2 heq
    let swF : Finset (P.site i1) → Finset (P.site i2) → Finset (P.site i1) × Finset (P.site i2) := fun B1 B2 =>
      (if u2 ∈ B2 then insert u1 (B1.erase u1) else B1.erase u1,
       if u1 ∈ B1 then insert u2 (B2.erase u2) else B2.erase u2)
    (∑ B : (∀ i : P.Idx, Finset (P.site i)),
      (∏ y : X (torus l), g (indB (P.cfgEquiv (eqS (A1, A2, Ar))) y) (indB (P.cfgEquiv B) y)) *
        ((∏ i ∈ Finset.univ \ S, φR i (B i)) * φR i1 (swF (B i1) (B i2)).1 * φR i2 (swF (B i1) (B i2)).2)) =
    ∑ B1, ∑ B2, ∑ Br : (∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1)),
      ((∏ u, g (indB A1 u) (indB B1 u)) * (∏ u, g (indB A2 u) (indB B2 u)) *
        φR i1 (swF B1 B2).1 * φR i2 (swF B1 B2).2) *
      ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, ((∏ u, g (indB (Ar i) u) (indB (Br i) u)) * φR i.1 (Br i)) := by
  intro S eqS swF; rw [← Equiv.sum_comp eqS, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun B1 _ => ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun B2 _ => Finset.sum_congr rfl fun Br _ => ?_
  have hg_sp : (∏ y : X (torus l), g (indB (P.cfgEquiv (eqS (A1, A2, Ar))) y) (indB (P.cfgEquiv (eqS (B1, B2, Br))) y)) =
      (∏ u, g (indB A1 u) (indB B1 u)) * (∏ u, g (indB A2 u) (indB B2 u)) *
      ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, ∏ u, g (indB (Ar i) u) (indB (Br i) u) := by
    rw [← Equiv.prod_comp P.equiv, Fintype.prod_sigma]
    have hfg : (∏ i : P.Idx, ∏ u : P.site i, g (indB (P.cfgEquiv (eqS (A1, A2, Ar))) (P.equiv ⟨i, u⟩))
        (indB (P.cfgEquiv (eqS (B1, B2, Br))) (P.equiv ⟨i, u⟩))) =
        ∏ i : P.Idx, ∏ u : P.site i, g (indB (eqS (A1, A2, Ar) i) u) (indB (eqS (B1, B2, Br) i) u) :=
      Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun u _ => by rw [P.ind_cfgEquiv, P.ind_cfgEquiv]
    rw [hfg, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1),
      ← Finset.mul_prod_erase (Finset.univ.erase i1) _ (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ _⟩)]
    have h1 : eqS (A1, A2, Ar) i1 = A1 := by simp [eqS, b2f_eqS]
    have h2 : eqS (A1, A2, Ar) i2 = A2 := by simp [eqS, b2f_eqS, Ne.symm heq]
    have h1' : eqS (B1, B2, Br) i1 = B1 := by simp [eqS, b2f_eqS]
    have h2' : eqS (B1, B2, Br) i2 = B2 := by simp [eqS, b2f_eqS, Ne.symm heq]
    rw [h1, h2, h1', h2']
    have hr : ∏ i ∈ (Finset.univ.erase i1).erase i2, ∏ u, g (indB (eqS (A1, A2, Ar) i) u) (indB (eqS (B1, B2, Br) i) u) =
        ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, ∏ u, g (indB (Ar i) u) (indB (Br i) u) := by
      symm; refine Finset.prod_bij (fun i _ => i.1)
        (fun i _ => Finset.mem_erase.mpr ⟨i.2.2, Finset.mem_erase.mpr ⟨i.2.1, Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by simp [eqS, b2f_eqS, i.2.1, i.2.2])
    rw [hr]; ring
  have hB_sp : ∏ i ∈ Finset.univ \ S, φR i (eqS (B1, B2, Br) i) =
      ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, φR i.1 (Br i) := by
    symm; refine Finset.prod_bij (fun i _ => i.1)
      (fun i _ => by simp [S, i.2.1, i.2.2])
      (fun _ _ _ _ h => Subtype.ext h)
      (fun i hi => by
        have ⟨h1, h2⟩ : i ≠ i1 ∧ i ≠ i2 := by simpa [S] using hi
        exact ⟨⟨i, h1, h2⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => by simp [eqS, b2f_eqS, i.2.1, i.2.2])
  rw [hg_sp, hB_sp, show eqS (B1, B2, Br) i1 = B1 by simp [eqS, b2f_eqS],
    show eqS (B1, B2, Br) i2 = B2 by simp [eqS, b2f_eqS, Ne.symm heq], Finset.prod_mul_distrib]; ring

private lemma b2f_cross_rest_val {l z : ℕ} (P : BlockPart l z)
    (i1 i2 : P.Idx) (g : Matrix (Fin 2) (Fin 2) ℂ) (φR : ∀ i : P.Idx, Finset (P.site i) → ℂ) :
    (∑ Ar : (∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1)),
      ∑ Br : (∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1)),
        ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2},
          (star (φR i.1 (Ar i)) * ((∏ u, g (indB (Ar i) u) (indB (Br i) u)) * φR i.1 (Br i)))) =
      ∏ i ∈ Finset.univ \ ({i1, i2} : Finset P.Idx), cinnerB (φR i) (actAllB g (φR i)) := by
  calc _ = ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2},
            ∑ A, ∑ B, star (φR i.1 A) * ((∏ u, g (indB A u) (indB B u)) * φR i.1 B) := by
          refine (Finset.sum_congr rfl fun Ar _ => (Fintype.prod_sum (fun (i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}) (B : Finset (P.site i.1)) =>
            star (φR i.1 (Ar i)) * ((∏ u, g (indB (Ar i) u) (indB B u)) * φR i.1 B))).symm).trans ?_
          exact (Fintype.prod_sum (fun (i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}) (A : Finset (P.site i.1)) =>
            ∑ B : Finset (P.site i.1), star (φR i.1 A) * ((∏ u, g (indB A u) (indB B u)) * φR i.1 B))).symm
    _ = ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, cinnerB (φR i.1) (actAllB g (φR i.1)) :=
          Finset.prod_congr rfl fun _ _ => by unfold cinnerB actAllB; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ = _ := Finset.prod_bij (fun i _ => i.1)
          (fun i _ => by simp [i.2.1, i.2.2])
          (fun _ _ _ _ h => Subtype.ext h)
          (fun i hi => by
            have ⟨h1, h2⟩ : i ≠ i1 ∧ i ≠ i2 := by simpa using hi
            exact ⟨⟨i, h1, h2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)

private lemma b2f_cross_pair_eq {l z : ℕ} (P : BlockPart l z)
    (i1 i2 : P.Idx) (heq : i1 ≠ i2) (u1 : P.site i1) (u2 : P.site i2)
    (g : Matrix (Fin 2) (Fin 2) ℂ) (φR : ∀ i : P.Idx, Finset (P.site i) → ℂ) :
    let ψ := P.prodState φR
    let S : Finset P.Idx := {i1, i2}
    cinner ψ (actAll g (swapState (P.equiv ⟨i1, u1⟩) (P.equiv ⟨i2, u2⟩) ψ)) =
      (∏ i ∈ Finset.univ \ S, cinnerB (φR i) (actAllB g (φR i))) *
      ∑ A1 : Finset (P.site i1), ∑ A2 : Finset (P.site i2),
        star (φR i1 A1 * φR i2 A2) *
        ∑ B1 : Finset (P.site i1), ∑ B2 : Finset (P.site i2),
          (∏ u, g (indB A1 u) (indB B1 u)) * (∏ u, g (indB A2 u) (indB B2 u)) *
          (φR i1 (if u2 ∈ B2 then insert u1 (B1.erase u1) else B1.erase u1) *
           φR i2 (if u1 ∈ B1 then insert u2 (B2.erase u2) else B2.erase u2)) := by
  intro ψ S
  let eqS := b2f_eqS P i1 i2 heq
  let swF : Finset (P.site i1) → Finset (P.site i2) → Finset (P.site i1) × Finset (P.site i2) := fun B1 B2 =>
    (if u2 ∈ B2 then insert u1 (B1.erase u1) else B1.erase u1,
     if u1 ∈ B1 then insert u2 (B2.erase u2) else B2.erase u2)
  have hsw_val := b2f_cross_sw_val P i1 i2 heq u1 u2 φR
  let fA : Config (torus l) → ℂ := fun A =>
    star (ψ A) * actAll g (swapState (P.equiv ⟨i1, u1⟩) (P.equiv ⟨i2, u2⟩) ψ) A
  change ∑ A : Config (torus l), fA A = _
  refine (Equiv.sum_comp P.cfgEquiv fA).symm.trans ?_
  have hact_sw : ∀ CA : (∀ i : P.Idx, Finset (P.site i)),
      actAll g (swapState (P.equiv ⟨i1, u1⟩) (P.equiv ⟨i2, u2⟩) ψ) (P.cfgEquiv CA) =
      ∑ CB : (∀ i : P.Idx, Finset (P.site i)),
        (∏ y : X (torus l), g (indB (P.cfgEquiv CA) y) (indB (P.cfgEquiv CB) y)) *
          ((∏ i ∈ Finset.univ \ S, φR i (CB i)) * φR i1 (swF (CB i1) (CB i2)).1 * φR i2 (swF (CB i1) (CB i2)).2) := fun CA => by
    let fB : Config (torus l) → ℂ := fun B =>
      (∏ y : X (torus l), g (indB (P.cfgEquiv CA) y) (indB B y)) *
        swapState (P.equiv ⟨i1, u1⟩) (P.equiv ⟨i2, u2⟩) ψ B
    change ∑ B : Config (torus l), fB B = _
    refine (Equiv.sum_comp P.cfgEquiv fB).symm.trans (Finset.sum_congr rfl fun CB _ => ?_)
    dsimp only [fB]; rw [hsw_val CB]
  trans ∑ CA : (∀ i : P.Idx, Finset (P.site i)),
      star (ψ (P.cfgEquiv CA)) *
        ∑ CB : (∀ i : P.Idx, Finset (P.site i)),
          (∏ y : X (torus l), g (indB (P.cfgEquiv CA) y) (indB (P.cfgEquiv CB) y)) *
            ((∏ i ∈ Finset.univ \ S, φR i (CB i)) * φR i1 (swF (CB i1) (CB i2)).1 * φR i2 (swF (CB i1) (CB i2)).2)
  · exact Finset.sum_congr rfl fun CA _ => by dsimp only [fA]; rw [hact_sw CA]
  rw [← Equiv.sum_comp eqS, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hψA : ∀ A1 A2 Ar,
      star (ψ (P.cfgEquiv (eqS (A1, A2, Ar)))) =
      star (φR i1 A1 * φR i2 A2) * ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, star (φR i.1 (Ar i)) := by
    intro A1 A2 Ar; dsimp [ψ, BlockPart.prodState]; rw [P.cfgEquiv.symm_apply_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1),
      ← Finset.mul_prod_erase (Finset.univ.erase i1) _ (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ _⟩)]
    simp only [← Complex.star_def, star_mul', star_prod]
    have hr : ∏ i ∈ (Finset.univ.erase i1).erase i2, star (φR i (eqS (A1, A2, Ar) i)) =
        ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, star (φR i.1 (Ar i)) := by
      symm; refine Finset.prod_bij (fun i _ => i.1)
        (fun i _ => Finset.mem_erase.mpr ⟨i.2.2, Finset.mem_erase.mpr ⟨i.2.1, Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by simp [eqS, b2f_eqS, i.2.1, i.2.2])
    rw [hr, show eqS (A1, A2, Ar) i1 = A1 by simp [eqS, b2f_eqS], show eqS (A1, A2, Ar) i2 = A2 by simp [eqS, b2f_eqS, Ne.symm heq]]; ring
  trans ∑ A1 : Finset (P.site i1), ∑ A2 : Finset (P.site i2),
      ∑ Ar : (∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1)),
      (star (φR i1 A1 * φR i2 A2) * ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, star (φR i.1 (Ar i))) *
      ∑ B1 : Finset (P.site i1), ∑ B2 : Finset (P.site i2),
      ∑ Br : (∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1)),
        ((∏ u, g (indB A1 u) (indB B1 u)) * (∏ u, g (indB A2 u) (indB B2 u)) *
          φR i1 (swF B1 B2).1 * φR i2 (swF B1 B2).2) *
        ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, ((∏ u, g (indB (Ar i) u) (indB (Br i) u)) * φR i.1 (Br i))
  · exact Finset.sum_congr rfl fun A1 _ => Finset.sum_congr rfl fun A2 _ =>
      Finset.sum_congr rfl fun Ar _ => by rw [b2f_cross_mid P i1 i2 heq u1 u2 g φR A1 A2 Ar, hψA A1 A2 Ar]
  trans (∑ Ar : (∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1)),
      ∑ Br : (∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1)),
        (∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, star (φR i.1 (Ar i))) *
        ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, ((∏ u, g (indB (Ar i) u) (indB (Br i) u)) * φR i.1 (Br i))) *
      ∑ A1 : Finset (P.site i1), ∑ A2 : Finset (P.site i2), star (φR i1 A1 * φR i2 A2) *
        ∑ B1 : Finset (P.site i1), ∑ B2 : Finset (P.site i2),
          (∏ u, g (indB A1 u) (indB B1 u)) * (∏ u, g (indB A2 u) (indB B2 u)) *
            φR i1 (swF B1 B2).1 * φR i2 (swF B1 B2).2
  · let aFn : Finset (P.site i1) → Finset (P.site i2) → ℂ := fun A1 A2 => star (φR i1 A1 * φR i2 A2)
    let rFn : (∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1)) → ℂ := fun Ar =>
      ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, star (φR i.1 (Ar i))
    let bFn : Finset (P.site i1) → Finset (P.site i2) → Finset (P.site i1) → Finset (P.site i2) → ℂ :=
      fun A1 A2 B1 B2 => (∏ u, g (indB A1 u) (indB B1 u)) * (∏ u, g (indB A2 u) (indB B2 u)) *
        φR i1 (swF B1 B2).1 * φR i2 (swF B1 B2).2
    let sFn : (∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1)) →
        (∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1)) → ℂ := fun Ar Br =>
      ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, ((∏ u, g (indB (Ar i) u) (indB (Br i) u)) * φR i.1 (Br i))
    exact b2f_pull_rest aFn rFn bFn sFn
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← b2f_cross_rest_val P i1 i2 g φR]
    exact Finset.sum_congr rfl fun Ar _ => Finset.sum_congr rfl fun Br _ => Finset.prod_mul_distrib.symm
  · exact Finset.sum_congr rfl fun A1 _ => Finset.sum_congr rfl fun A2 _ => congrArg _
      (Finset.sum_congr rfl fun B1 _ => Finset.sum_congr rfl fun B2 _ => mul_assoc _ _ _)

private lemma b2f_sw_inv {U1 U2 : Type*} [DecidableEq U1] [DecidableEq U2]
    (u1 : U1) (u2 : U2) :
    Function.Involutive (fun p : Finset U1 × Finset U2 =>
      (if u2 ∈ p.2 then insert u1 (p.1.erase u1) else p.1.erase u1,
       if u1 ∈ p.1 then insert u2 (p.2.erase u2) else p.2.erase u2)) := fun ⟨B1, B2⟩ => by
  have h1_iff : (u1 ∈ if u2 ∈ B2 then insert u1 (B1.erase u1) else B1.erase u1) ↔ u2 ∈ B2 := by
    by_cases h2 : u2 ∈ B2 <;> simp [h2]
  have h2_iff : (u2 ∈ if u1 ∈ B1 then insert u2 (B2.erase u2) else B2.erase u2) ↔ u1 ∈ B1 := by
    by_cases h1 : u1 ∈ B1 <;> simp [h1]
  dsimp only
  refine Prod.ext ?_ ?_
  · simp only [h2_iff]; ext u
    by_cases h1 : u1 ∈ B1 <;> by_cases h2 : u2 ∈ B2 <;> by_cases hu : u = u1 <;> simp [h1, h2, hu]
  · simp only [h1_iff]; ext u
    by_cases h1 : u1 ∈ B1 <;> by_cases h2 : u2 ∈ B2 <;> by_cases hv : u = u2 <;> simp [h1, h2, hv]

/-- Cauchy-Schwarz tail bound for `cinner ψ (actAll g (swapState x1 x2 ψ))` on a product state,
keeping all untouched blocks `i ∉ {i1, i2}` explicitly! -/
lemma cinner_swap_tail_le {l z : ℕ} (P : BlockPart l z)
    (i1 i2 : P.Idx) (u1 : P.site i1) (u2 : P.site i2)
    (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : gᴴ * g = 1)
    (φR : ∀ i : P.Idx, Finset (P.site i) → ℂ) :
    let ψ := P.prodState φR
    let S : Finset P.Idx := {i1, i2}
    ‖cinner ψ (actAll g (swapState (P.equiv ⟨i1, u1⟩) (P.equiv ⟨i2, u2⟩) ψ))‖ ≤
      (∏ i ∈ Finset.univ \ S, ‖cinnerB (φR i) (actAllB g (φR i))‖) *
        ∏ i ∈ S, (cinnerB (φR i) (φR i)).re := by
  intro ψ S
  by_cases heq : i1 = i2
  · subst heq
    have hS : S = {i1} := by simp [S]
    have h1 := cinner_intra_swap_eq P i1 u1 u2 g φR
    have h2 : cinner ψ (actAll g (swapState (P.equiv ⟨i1, u1⟩) (P.equiv ⟨i1, u2⟩) ψ)) =
        (∏ i ∈ Finset.univ.erase i1, cinnerB (φR i) (actAllB g (φR i))) *
          cinnerB (φR i1) (actAllB g (swapStateB u1 u2 (φR i1))) := by
      have h0 := cinner_prodState_actAll_eq P g φR
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1)] at h0
      linear_combination -2 * h1 + h0
    rw [h2, norm_mul, norm_prod, hS, Finset.prod_singleton,
      show Finset.univ \ {i1} = Finset.univ.erase i1 by ext i; simp]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hcs : ‖cinnerB (φR i1) (actAllB g (swapStateB u1 u2 (φR i1)))‖ ^ 2 ≤
        (cinnerB (φR i1) (φR i1)).re * (cinnerB (actAllB g (swapStateB u1 u2 (φR i1))) (actAllB g (swapStateB u1 u2 (φR i1)))).re := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun A => ‖φR i1 A‖) (fun A => ‖actAllB g (swapStateB u1 u2 (φR i1)) A‖)
      have hnorm : ∀ v : Finset (P.site i1) → ℂ, (cinnerB v v).re = ∑ A, ‖v A‖ ^ 2 := fun v => by
        unfold cinnerB; rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun A _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hnorm, hnorm]
      have htri : ‖cinnerB (φR i1) (actAllB g (swapStateB u1 u2 (φR i1)))‖ ≤
          ∑ A, ‖φR i1 A‖ * ‖actAllB g (swapStateB u1 u2 (φR i1)) A‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun A _ => by rw [norm_mul, norm_star])
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans h
    have hunit : (cinnerB (actAllB g (swapStateB u1 u2 (φR i1))) (actAllB g (swapStateB u1 u2 (φR i1)))).re =
        (cinnerB (φR i1) (φR i1)).re := by
      have h1u : cinnerB (actAllB g (swapStateB u1 u2 (φR i1))) (actAllB g (swapStateB u1 u2 (φR i1))) =
          cinnerB (swapStateB u1 u2 (φR i1)) (swapStateB u1 u2 (φR i1)) := by
        let g' := actSiteAll (fun _ : P.site i1 => g)
        exact actSiteAll_cinnerB (fun _ => g) (fun _ => hg) _ _
      have hsw_u : cinnerB (swapStateB u1 u2 (φR i1)) (swapStateB u1 u2 (φR i1)) = cinnerB (φR i1) (φR i1) := by
        unfold cinnerB swapStateB
        have hcg : ∀ S : Finset (P.site i1), Equiv.finsetCongr (Equiv.swap u1 u2) S = S.image (Equiv.swap u1 u2) := fun S => by
          ext u; simp only [Equiv.finsetCongr_apply, Finset.mem_map_equiv, Finset.mem_image]
          exact ⟨fun h => ⟨(Equiv.swap u1 u2).symm u, h, (Equiv.swap u1 u2).apply_symm_apply u⟩,
            fun ⟨a, ha, he⟩ => by rw [← he, Equiv.symm_apply_apply]; exact ha⟩
        have heq := Equiv.sum_comp (Equiv.finsetCongr (Equiv.swap u1 u2)) (fun S => star (φR i1 S) * φR i1 S)
        simpa only [hcg] using heq
      rw [h1u, hsw_u]
    rw [hunit] at hcs
    have hnn : 0 ≤ (cinnerB (φR i1) (φR i1)).re := by
      unfold cinnerB; rw [Complex.re_sum]
      exact Finset.sum_nonneg fun A _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]; positivity
    nlinarith [norm_nonneg (cinnerB (φR i1) (actAllB g (swapStateB u1 u2 (φR i1)))), hnn]
  · -- Cross-block case `i1 ≠ i2`: factor out `∏ i ∈ univ \ {i1, i2}` via `b2f_cross_pair_eq`.
    have hpair_eq := b2f_cross_pair_eq P i1 i2 heq u1 u2 g φR
    rw [hpair_eq, norm_mul, norm_prod, Finset.prod_pair heq]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    -- Cauchy-Schwarz on the pair Hilbert space `Finset (P.site i1) × Finset (P.site i2)`!
    let α : Finset (P.site i1) × Finset (P.site i2) → ℂ := fun p => φR i1 p.1 * φR i2 p.2
    let swA : Finset (P.site i1) × Finset (P.site i2) → Finset (P.site i1) × Finset (P.site i2) := fun p =>
      (if u2 ∈ p.2 then insert u1 (p.1.erase u1) else p.1.erase u1,
       if u1 ∈ p.1 then insert u2 (p.2.erase u2) else p.2.erase u2)
    have hsw_inv : Function.Involutive swA := b2f_sw_inv u1 u2
    let βp : Finset (P.site i1) × Finset (P.site i2) → ℂ := fun q =>
      ∑ p : Finset (P.site i1) × Finset (P.site i2),
        (∏ u, g (indB q.1 u) (indB p.1 u)) * (∏ u, g (indB q.2 u) (indB p.2 u)) * α (swA p)
    have hsum_eq : (∑ A1, ∑ A2, star (φR i1 A1 * φR i2 A2) *
        ∑ B1, ∑ B2, (∏ u, g (indB A1 u) (indB B1 u)) * (∏ u, g (indB A2 u) (indB B2 u)) *
          (φR i1 (if u2 ∈ B2 then insert u1 (B1.erase u1) else B1.erase u1) *
           φR i2 (if u1 ∈ B1 then insert u2 (B2.erase u2) else B2.erase u2))) =
        ∑ q, star (α q) * βp q := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun A1 _ => Finset.sum_congr rfl fun A2 _ => by
        dsimp only [α, βp, swA]; congr 1
        exact (Fintype.sum_prod_type (fun p : Finset (P.site i1) × Finset (P.site i2) =>
          (∏ u, g (indB A1 u) (indB p.1 u)) * (∏ u, g (indB A2 u) (indB p.2 u)) *
            (φR i1 (if u2 ∈ p.2 then insert u1 (p.1.erase u1) else p.1.erase u1) *
             φR i2 (if u1 ∈ p.1 then insert u2 (p.2.erase u2) else p.2.erase u2)))).symm
    have hβ_norm : ∑ q, ‖βp q‖ ^ 2 = ∑ q, ‖α q‖ ^ 2 := by
      let eα : Finset (P.site i1 ⊕ P.site i2) ≃ Finset (P.site i1) × Finset (P.site i2) :=
        { toFun := fun T => (Finset.univ.filter fun u => Sum.inl u ∈ T, Finset.univ.filter fun u => Sum.inr u ∈ T)
          invFun := fun ⟨A1, A2⟩ => A1.image Sum.inl ∪ A2.image Sum.inr
          left_inv := fun T => by ext x; cases x <;> simp
          right_inv := fun ⟨A1, A2⟩ => Prod.ext (by ext u; simp) (by ext u; simp) }
      let v0 : Finset (P.site i1 ⊕ P.site i2) → ℂ := fun T => α (swA (eα T))
      have hact_eq : ∀ T, actAllB g v0 T = βp (eα T) := fun T => by
        unfold actAllB; rw [← Equiv.sum_comp eα.symm]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1
        · rw [Fintype.prod_sum_type]; congr 1
          · exact Finset.prod_congr rfl fun u _ => by
              have h1 : indB T (Sum.inl u) = indB (eα T).1 u := by unfold indB; simp [eα]
              have h2 : indB (eα.symm p) (Sum.inl u) = indB p.1 u := by unfold indB; simp [eα]
              rw [h1, h2]
          · exact Finset.prod_congr rfl fun u _ => by
              have h1 : indB T (Sum.inr u) = indB (eα T).2 u := by unfold indB; simp [eα]
              have h2 : indB (eα.symm p) (Sum.inr u) = indB p.2 u := by unfold indB; simp [eα]
              rw [h1, h2]
        · dsimp [v0]; rw [eα.apply_symm_apply]
      have hunit : cinnerB (actAllB g v0) (actAllB g v0) = cinnerB v0 v0 :=
        actSiteAll_cinnerB (fun _ => g) (fun _ => hg) v0 v0
      have hre : ∀ v : Finset (P.site i1 ⊕ P.site i2) → ℂ, (cinnerB v v).re = ∑ T, ‖v T‖ ^ 2 := fun v => by
        unfold cinnerB; rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun T _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      calc ∑ q, ‖βp q‖ ^ 2 = ∑ T, ‖actAllB g v0 T‖ ^ 2 := by
            rw [← Equiv.sum_comp eα]; exact Finset.sum_congr rfl fun T _ => by rw [hact_eq T]
        _ = ∑ T, ‖v0 T‖ ^ 2 := by rw [← hre, ← hre, hunit]
        _ = ∑ q, ‖α (swA q)‖ ^ 2 := by rw [← Equiv.sum_comp eα.symm]; exact Finset.sum_congr rfl fun q _ => by simp [v0]
        _ = ∑ q, ‖α q‖ ^ 2 := Equiv.sum_comp hsw_inv.toPerm (fun q => ‖α q‖ ^ 2)
    have hα_norm : ∑ q, ‖α q‖ ^ 2 = (cinnerB (φR i1) (φR i1)).re * (cinnerB (φR i2) (φR i2)).re := by
      rw [b2f_cinnerB_re (φR i1), b2f_cinnerB_re (φR i2), Fintype.sum_prod_type]
      simp_rw [α, norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum_eq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q => ‖α q‖) (fun q => ‖βp q‖)
    rw [hβ_norm, hα_norm] at hcs
    have htri : ‖∑ q, star (α q) * βp q‖ ≤ ∑ q, ‖α q‖ * ‖βp q‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun q _ => by rw [norm_mul, norm_star])
    have hnn1 : 0 ≤ (cinnerB (φR i1) (φR i1)).re := by
      unfold cinnerB; rw [Complex.re_sum]
      exact Finset.sum_nonneg fun A _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]; positivity
    have hnn2 : 0 ≤ (cinnerB (φR i2) (φR i2)).re := by
      unfold cinnerB; rw [Complex.re_sum]
      exact Finset.sum_nonneg fun A _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]; positivity
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    nlinarith [norm_nonneg (∑ q, star (α q) * βp q), mul_nonneg hnn1 hnn2]

/-- Twist distance `‖ωSite l e.1 - ωSite l (tip e)‖ ^ 2 = 2 * gap l` for `d = 0`, and `0` for `d = 1, 2`. -/
lemma ωSite_edge_tw_sq {l : ℕ} (e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l)) :
    ‖ωSite l e.1 - ωSite l (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)‖ ^ 2 =
      if e.2 = 0 then 2 * FerroSpinGap.gap l else 0 := by
  by_cases hd : e.2 = 0
  · rw [ite_eq_left hd]
    have hv0 : ((Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) 0).val =
        ((e.1 0).val + 1) % (l + 3) := by
      change (e.1 0 + if (0 : Fin 3) = e.2 then 1 else 0).val = _
      rw [ite_eq_left hd.symm]
      have h1 : (1 : ZMod (l + 3)).val = 1 := ZMod.val_one_eq_one_mod _ |>.trans (Nat.mod_eq_of_lt (by omega))
      rw [ZMod.val_add, h1]
    have hrel : ωSite l (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) =
        ωSite l e.1 * Complex.exp (Complex.I * (2 * Real.pi / R l : ℝ)) := by
      unfold ωSite; rw [hv0, ← Complex.exp_add]
      have hR : R l = ((l + 3 : ℕ) : ℝ) := by unfold R; push_cast; ring
      have heq_mod : ∃ q : ℕ, (e.1 0).val + 1 = q * (l + 3) + ((e.1 0).val + 1) % (l + 3) :=
        ⟨((e.1 0).val + 1) / (l + 3), (by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm)⟩
      obtain ⟨q, hq⟩ := heq_mod
      have hdiff : 2 * Real.pi * Complex.I * (((e.1 0).val + 1) % (l + 3) : ℕ) / (l + 3 : ℂ) =
          (2 * Real.pi * Complex.I * ((e.1 0).val : ℂ) / (l + 3 : ℂ) + Complex.I * (2 * Real.pi / R l : ℝ)) -
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        have hnz : (l : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : l + 3 ≠ 0)
        have hqC : (((e.1 0).val : ℂ) + 1) = (q : ℂ) * ((l : ℂ) + 3) + ((((e.1 0).val + 1) % (l + 3) : ℕ) : ℂ) := by
          have h := congrArg (Nat.cast (R := ℂ)) hq; push_cast at h; exact h
        rw [hR]; push_cast
        rw [show ((((e.1 0).val + 1) % (l + 3) : ℕ) : ℂ) = ((e.1 0).val : ℂ) + 1 - (q : ℂ) * ((l : ℂ) + 3) by
          linear_combination -hqC]
        field_simp [hnz]
      trans Complex.exp (2 * Real.pi * Complex.I * (((e.1 0).val + 1) % (l + 3) : ℕ) / ((l : ℂ) + 3))
      · congr 1; push_cast; ring
      rw [hdiff, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, div_one]
      congr 1; push_cast; ring
    rw [hrel, show ωSite l e.1 - ωSite l e.1 * Complex.exp (Complex.I * (2 * Real.pi / R l : ℝ)) =
        ωSite l e.1 * (1 - Complex.exp (Complex.I * (2 * Real.pi / R l : ℝ))) by ring,
      norm_mul, ωSite_norm, one_mul]
    set θ := 2 * Real.pi / R l
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (1 : ℂ) - ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) =
        ((1 - Real.cos θ : ℝ) : ℂ) + ((-Real.sin θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    change (1 - Real.cos θ) ^ 2 + (-Real.sin θ) ^ 2 = 2 * (1 - Real.cos θ)
    linear_combination Real.cos_sq_add_sin_sq θ
  · rw [ite_eq_right hd]
    have hv0 : (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) 0 = e.1 0 := by
      change e.1 0 + (if (0 : Fin 3) = e.2 then 1 else 0) = e.1 0
      simp [Ne.symm hd]
    have heq : ωSite l (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) = ωSite l e.1 := by
      unfold ωSite; rw [hv0]
    rw [heq, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]

end LowerB2f

end FerroHelix
