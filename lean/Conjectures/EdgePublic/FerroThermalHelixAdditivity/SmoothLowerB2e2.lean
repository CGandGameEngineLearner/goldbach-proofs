import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB2e

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroSpinGap hiding R X tip card_X

/-!
Window lower bound Case B2, Part 5b:
`su2_shift_sym`, `actAll_neg`, and `cinner_cross_swap_eq`.
-/

namespace FerroHelix

section LowerB2e2

lemma su2_shift_sym (α β γ : ℝ) :
    su2 α (β + Real.pi) (γ + Real.pi) = -su2 α β γ ∧
    su2 α (β + 2 * Real.pi) γ = su2 α β γ ∧
    su2 α β (γ + 2 * Real.pi) = su2 α β γ := by
  have he : ∀ (s : ℂ) (x : ℝ), s = Complex.I ∨ s = -Complex.I →
      Complex.exp (s * ((x + Real.pi : ℝ) : ℂ)) = -Complex.exp (s * (x : ℂ)) ∧
      Complex.exp (s * ((x + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (s * (x : ℂ)) := by
    intro s x hs
    rcases hs with rfl | rfl
    · constructor
      · rw [show Complex.I * ((x + Real.pi : ℝ) : ℂ) = Complex.I * (x : ℂ) + Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I]; ring
      · rw [show Complex.I * ((x + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (x : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · constructor
      · rw [show -Complex.I * ((x + Real.pi : ℝ) : ℂ) = -Complex.I * (x : ℂ) - Real.pi * Complex.I by push_cast; ring,
          sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; simp
      · rw [show -Complex.I * ((x + 2 * Real.pi : ℝ) : ℂ) = -Complex.I * (x : ℂ) - 2 * Real.pi * Complex.I by push_cast; ring,
          sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I]; simp
  refine ⟨?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp only [su2, Matrix.neg_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← neg_mul,
      (he Complex.I β (Or.inl rfl)).1, (he (-Complex.I) β (Or.inr rfl)).1,
      (he Complex.I γ (Or.inl rfl)).1, (he (-Complex.I) γ (Or.inr rfl)).1,
      (he Complex.I β (Or.inl rfl)).2, (he (-Complex.I) β (Or.inr rfl)).2,
      (he Complex.I γ (Or.inl rfl)).2, (he (-Complex.I) γ (Or.inr rfl)).2] <;> ring)

lemma actAll_neg {l : ℕ} (g : Matrix (Fin 2) (Fin 2) ℂ) (u : CState l) :
    actAll (-g) u = ((-1 : ℂ) ^ (V (torus l))) • actAll g u := by
  funext A; unfold actAll; change _ = ((-1 : ℂ) ^ (V (torus l))) * _
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => ?_
  have hpr : ∏ x : FerroSpinGap.X l, (-g) (ind A x) (ind B x) =
      (-1 : ℂ) ^ (V (torus l)) * ∏ x : FerroSpinGap.X l, g (ind A x) (ind B x) := by
    have h1 : ∀ x : FerroSpinGap.X l, (-g) (ind A x) (ind B x) = (-1 : ℂ) * g (ind A x) (ind B x) :=
      fun _ => by simp
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have hc : Fintype.card (FerroSpinGap.X l) = V (torus l) := FerroSpinGap.card_X l
    rw [hc]
  rw [hpr]; ring

private lemma b2e_reord8 {T1 T2 : Type*} [Fintype T1] [Fintype T2]
    (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → T1 → T2 → T1 → T2 → ℂ) :
    (∑ SA1, ∑ a1, ∑ SA2, ∑ a2, ∑ SB1, ∑ c1, ∑ SB2, ∑ c2, f a1 a2 c1 c2 SA1 SA2 SB1 SB2) =
    ∑ a1, ∑ a2, ∑ c1, ∑ c2, ∑ SA1, ∑ SB1, ∑ SA2, ∑ SB2, f a1 a2 c1 c2 SA1 SA2 SB1 SB2 := by
  calc _ = ∑ a1, ∑ SA1, ∑ a2, ∑ SA2, ∑ c1, ∑ SB1, ∑ c2, ∑ SB2, f a1 a2 c1 c2 SA1 SA2 SB1 SB2 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun SA1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun SA2 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun SB1 _ => ?_
        exact Finset.sum_comm
    _ = ∑ a1, ∑ a2, ∑ SA1, ∑ SA2, ∑ c1, ∑ c2, ∑ SB1, ∑ SB2, f a1 a2 c1 c2 SA1 SA2 SB1 SB2 := by
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun SA1 _ => Finset.sum_congr rfl fun SA2 _ => ?_
        exact Finset.sum_congr rfl fun c1 _ =>
          Finset.sum_comm (f := fun SB1 c2 => ∑ SB2, f a1 a2 c1 c2 SA1 SA2 SB1 SB2)
    _ = ∑ a1, ∑ a2, ∑ c1, ∑ c2, ∑ SA1, ∑ SB1, ∑ SA2, ∑ SB2, f a1 a2 c1 c2 SA1 SA2 SB1 SB2 := by
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
        calc ∑ SA1, ∑ SA2, ∑ c1, ∑ c2, ∑ SB1, ∑ SB2, f a1 a2 c1 c2 SA1 SA2 SB1 SB2
            = ∑ SA1, ∑ c1, ∑ SA2, ∑ c2, ∑ SB1, ∑ SB2, f a1 a2 c1 c2 SA1 SA2 SB1 SB2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c1, ∑ SA1, ∑ c2, ∑ SA2, ∑ SB1, ∑ SB2, f a1 a2 c1 c2 SA1 SA2 SB1 SB2 := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c1, ∑ c2, ∑ SA1, ∑ SA2, ∑ SB1, ∑ SB2, f a1 a2 c1 c2 SA1 SA2 SB1 SB2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c1, ∑ c2, ∑ SA1, ∑ SB1, ∑ SA2, ∑ SB2, f a1 a2 c1 c2 SA1 SA2 SB1 SB2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma b2e_pull_Krest {T1 T2 Tr : Type*} [Fintype T1] [Fintype T2] [Fintype Tr]
    (C : T1 → T2 → T1 → T2 → ℂ) (R : Tr → Tr → ℂ) (Krest : ℂ)
    (hR : ∑ Ar : Tr, ∑ Br : Tr, R Ar Br = Krest) :
    (∑ A1, ∑ A2, ∑ Ar, ∑ B1, ∑ B2, ∑ Br, C A1 A2 B1 B2 * R Ar Br) =
    ∑ A1, ∑ A2, ∑ B1, ∑ B2, Krest * C A1 A2 B1 B2 := by
  refine Finset.sum_congr rfl fun A1 _ => Finset.sum_congr rfl fun A2 _ => ?_
  trans ∑ B1, ∑ Ar, ∑ B2, ∑ Br, C A1 A2 B1 B2 * R Ar Br
  · exact Finset.sum_comm
  refine Finset.sum_congr rfl fun B1 _ => ?_
  trans ∑ B2, ∑ Ar, ∑ Br, C A1 A2 B1 B2 * R Ar Br
  · exact Finset.sum_comm
  refine Finset.sum_congr rfl fun B2 _ => ?_
  rw [← hR, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Ar _ => ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun Br _ => mul_comm _ _

private lemma b2e_cross_hci {U : Type*} [Fintype U] [DecidableEq U]
    (g : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin 2) (Fin 2) ℂ)
    (η : Fin 2 → Finset U → ℂ) (F : Fin 2 → Fin 2 → ℂ)
    (hF : ∀ r s : Fin 2, cinnerB (η r) (actAllB g (η s)) = F r s)
    (a c : Fin 2) :
    cinnerB (fun S => ∑ r : Fin 2, R a r * η r S) (actAllB g (fun S => ∑ s : Fin 2, R c s * η s S)) =
      ∑ r : Fin 2, ∑ s : Fin 2, star (R a r) * R c s * F r s := by
  have hact_lin : actAllB g (fun S => ∑ s : Fin 2, R c s * η s S) =
      fun S => ∑ s : Fin 2, R c s * actAllB g (η s) S := funext fun S => by
    unfold actAllB; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hact_lin]; unfold cinnerB
  calc ∑ S, star (∑ r, R a r * η r S) * ∑ s, R c s * actAllB g (η s) S
      = ∑ r, ∑ s, star (R a r) * R c s * ∑ S, star (η r S) * actAllB g (η s) S := by
        simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
        refine Finset.sum_congr rfl fun S _ => by rw [star_mul']; ring
    _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [← hF r s]; rfl

private lemma b2e_split_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (i1 i2 : ι) (hne : i1 ≠ i2)
    (f : (∀ i : ι, α i) → ℂ) :
    ∑ C, f C = ∑ c1, ∑ c2, ∑ Cr : (∀ i : {i : ι // i ≠ i1 ∧ i ≠ i2}, α i.1),
      f (fun i => if h1 : i = i1 then h1 ▸ c1 else if h2 : i = i2 then h2 ▸ c2 else Cr ⟨i, h1, h2⟩) := by
  let eqS : (α i1 × α i2 × (∀ i : {i : ι // i ≠ i1 ∧ i ≠ i2}, α i.1)) ≃ (∀ i : ι, α i) :=
    { toFun := fun ⟨c1, c2, Cr⟩ i => if h1 : i = i1 then h1 ▸ c1 else if h2 : i = i2 then h2 ▸ c2 else Cr ⟨i, h1, h2⟩
      invFun := fun C => (C i1, C i2, fun i => C i.1)
      left_inv := fun ⟨c1, c2, Cr⟩ => Prod.ext (by simp) (Prod.ext (by simp [hne.symm])
        (funext fun i => by simp [i.2.1, i.2.2]))
      right_inv := fun C => funext fun i => by
        by_cases h1 : i = i1
        · subst h1; simp
        · by_cases h2 : i = i2
          · subst h2; simp [h1]
          · simp [h1, h2] }
  rw [← Equiv.sum_comp eqS, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

private lemma b2e_swap_fn {l z : ℕ} (P : BlockPart l z)
    (i1 i2 : P.Idx) (hne : i1 ≠ i2) (u1 : P.site i1) (u2 : P.site i2)
    (φR : ∀ i : P.Idx, Finset (P.site i) → ℂ)
    (C : ∀ i : P.Idx, Finset (P.site i)) :
    let U1' := {u : P.site i1 // u ≠ u1}
    let U2' := {u : P.site i2 // u ≠ u2}
    let mk1 : Finset U1' → Fin 2 → Finset (P.site i1) := fun S r =>
      if r = 1 then insert u1 (S.image Subtype.val) else S.image Subtype.val
    let mk2 : Finset U2' → Fin 2 → Finset (P.site i2) := fun S r =>
      if r = 1 then insert u2 (S.image Subtype.val) else S.image Subtype.val
    let x1 := P.equiv ⟨i1, u1⟩
    let x2 := P.equiv ⟨i2, u2⟩
    P.prodState φR ((P.cfgEquiv C).image (Equiv.swap x1 x2)) =
    (∏ i ∈ (Finset.univ.erase i1).erase i2, φR i (C i)) *
      φR i1 (mk1 (Finset.univ.filter fun u : U1' => u.1 ∈ C i1) (indB (C i2) u2)) *
      φR i2 (mk2 (Finset.univ.filter fun u : U2' => u.1 ∈ C i2) (indB (C i1) u1)) := by
  intro U1' U2' mk1 mk2 x1 x2
  dsimp [BlockPart.prodState]
  have hsym_i : ∀ i : P.Idx, P.cfgEquiv.symm ((P.cfgEquiv C).image (Equiv.swap x1 x2)) i =
      if h1 : i = i1 then h1 ▸ mk1 (Finset.univ.filter fun u : U1' => u.1 ∈ C i1) (indB (C i2) u2)
      else if h2 : i = i2 then h2 ▸ mk2 (Finset.univ.filter fun u : U2' => u.1 ∈ C i2) (indB (C i1) u1)
      else C i := fun i => by
    ext u
    have hmem_im : ∀ (v : X (torus l)), v ∈ (P.cfgEquiv C).image (Equiv.swap x1 x2) ↔ Equiv.swap x1 x2 v ∈ P.cfgEquiv C :=
      fun v => ⟨fun h => by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h; rwa [Equiv.swap_apply_self],
        fun h => Finset.mem_image.mpr ⟨Equiv.swap x1 x2 v, h, Equiv.swap_apply_self _ _ _⟩⟩
    have hmem_symm : ∀ (S : Config (torus l)) (j : P.Idx) (v : P.site j),
        v ∈ P.cfgEquiv.symm S j ↔ P.equiv ⟨j, v⟩ ∈ S := fun _ _ _ => by simp [BlockPart.cfgEquiv]
    rw [hmem_symm, hmem_im]
    by_cases hi1 : i = i1
    · subst hi1; rw [dite_eq_left rfl]
      by_cases hu : u = u1
      · subst hu; rw [show P.equiv ⟨i, u⟩ = x1 from rfl, Equiv.swap_apply_left,
          show x2 = P.equiv ⟨i2, u2⟩ from rfl, P.mem_cfgEquiv_iff]
        by_cases h : u2 ∈ C i2 <;> simp [mk1, indB, h]
      · have hne1 : P.equiv ⟨i, u⟩ ≠ x1 := fun h => hu (eq_of_heq (Sigma.mk.inj (P.equiv.injective h)).2)
        have hne2 : P.equiv ⟨i, u⟩ ≠ x2 := fun h => hne (Sigma.mk.inj (P.equiv.injective h)).1
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, P.mem_cfgEquiv_iff]
        by_cases h : u2 ∈ C i2 <;> simp [mk1, indB, h, hu]
    · rw [dite_eq_right hi1]
      by_cases hi2 : i = i2
      · subst hi2; rw [dite_eq_left rfl]
        by_cases hu : u = u2
        · subst hu; rw [show P.equiv ⟨i, u⟩ = x2 from rfl, Equiv.swap_apply_right,
            show x1 = P.equiv ⟨i1, u1⟩ from rfl, P.mem_cfgEquiv_iff]
          by_cases h : u1 ∈ C i1 <;> simp [mk2, indB, h]
        · have hne1 : P.equiv ⟨i, u⟩ ≠ x1 := fun h => hi1 (Sigma.mk.inj (P.equiv.injective h)).1
          have hne2 : P.equiv ⟨i, u⟩ ≠ x2 := fun h => hu (eq_of_heq (Sigma.mk.inj (P.equiv.injective h)).2)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, P.mem_cfgEquiv_iff]
          by_cases h : u1 ∈ C i1 <;> simp [mk2, indB, h, hu]
      · rw [dite_eq_right hi2]
        have hne1 : P.equiv ⟨i, u⟩ ≠ x1 := fun h => hi1 (Sigma.mk.inj (P.equiv.injective h)).1
        have hne2 : P.equiv ⟨i, u⟩ ≠ x2 := fun h => hi2 (Sigma.mk.inj (P.equiv.injective h)).1
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, P.mem_cfgEquiv_iff]
  simp_rw [hsym_i]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1),
    ← Finset.mul_prod_erase (Finset.univ.erase i1) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
  simp only [dite_true, hne.symm, dite_false]
  have hrest : ∏ i ∈ (Finset.univ.erase i1).erase i2,
      φR i (if h1 : i = i1 then h1 ▸ mk1 (Finset.univ.filter fun u : U1' => u.1 ∈ C i1) (indB (C i2) u2)
            else if h2 : i = i2 then h2 ▸ mk2 (Finset.univ.filter fun u : U2' => u.1 ∈ C i2) (indB (C i1) u1) else C i) =
      ∏ i ∈ (Finset.univ.erase i1).erase i2, φR i (C i) :=
    Finset.prod_congr rfl fun i hi => by
      rw [dite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
        dite_eq_right (Finset.mem_erase.mp hi).1]
  rw [hrest]; ring

private lemma b2e_cross_rest_val {l z : ℕ} (P : BlockPart l z)
    (i1 i2 : P.Idx) (φR : ∀ i : P.Idx, Finset (P.site i) → ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ Ar : (∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1)),
      ∑ Br : (∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1)),
        ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2},
          (star (φR i.1 (Ar i)) * ((∏ u : P.site i.1, g (indB (Ar i) u) (indB (Br i) u)) * φR i.1 (Br i)))) =
    ∏ i ∈ (Finset.univ.erase i1).erase i2, cinnerB (φR i) (actAllB g (φR i)) := by
  calc _ = ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2},
            ∑ A : Finset (P.site i.1), ∑ B : Finset (P.site i.1),
              star (φR i.1 A) * ((∏ u : P.site i.1, g (indB A u) (indB B u)) * φR i.1 B) := by
          rw [Fintype.prod_sum]
          exact Finset.sum_congr rfl fun Ar _ =>
            (Fintype.prod_sum (fun (i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}) (B : Finset (P.site i.1)) =>
              star (φR i.1 (Ar i)) * ((∏ u : P.site i.1, g (indB (Ar i) u) (indB B u)) * φR i.1 B))).symm
    _ = ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, cinnerB (φR i.1) (actAllB g (φR i.1)) :=
          Finset.prod_congr rfl fun i _ => by
            unfold cinnerB actAllB; exact Finset.sum_congr rfl fun A _ => (Finset.mul_sum _ _ _).symm
    _ = _ := Finset.prod_bij (fun i _ => i.1)
          (fun i _ => Finset.mem_erase.mpr ⟨i.2.2, Finset.mem_erase.mpr ⟨i.2.1, Finset.mem_univ _⟩⟩)
          (fun _ _ _ _ he => Subtype.ext he)
          (fun i hi => ⟨⟨i, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)

private lemma b2e_cross_hpull_prod {l z : ℕ} (P : BlockPart l z)
    (i1 i2 : P.Idx) (hne : i1 ≠ i2) (φR : ∀ i : P.Idx, Finset (P.site i) → ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℂ)
    (s1 : Finset (P.site i1)) (s2 : Finset (P.site i2))
    (A1 B1 : Finset (P.site i1)) (A2 B2 : Finset (P.site i2))
    (Ar Br : ∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1)) :
    let CA := fun i => if h1 : i = i1 then h1 ▸ A1 else if h2 : i = i2 then h2 ▸ A2 else Ar ⟨i, h1, h2⟩
    let CB := fun i => if h1 : i = i1 then h1 ▸ B1 else if h2 : i = i2 then h2 ▸ B2 else Br ⟨i, h1, h2⟩
    star (P.prodState φR (P.cfgEquiv CA)) *
      ((∏ i : P.Idx, ∏ u : P.site i, g (indB (CA i) u) (indB (CB i) u)) *
       (∏ i ∈ (Finset.univ.erase i1).erase i2, φR i (CB i)) * φR i1 s1 * φR i2 s2) =
    ((star (φR i1 A1) * (∏ u, g (indB A1 u) (indB B1 u)) * φR i1 s1) *
     (star (φR i2 A2) * (∏ u, g (indB A2 u) (indB B2 u)) * φR i2 s2)) *
    ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2},
      (star (φR i.1 (Ar i)) * ((∏ u, g (indB (Ar i) u) (indB (Br i) u)) * φR i.1 (Br i))) := by
  intro CA CB
  have hψA : star (P.prodState φR (P.cfgEquiv CA)) = star (φR i1 A1) * star (φR i2 A2) *
      ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, star (φR i.1 (Ar i)) := by
    dsimp [BlockPart.prodState]; rw [P.cfgEquiv.symm_apply_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1),
      ← Finset.mul_prod_erase (Finset.univ.erase i1) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
    simp only [← Complex.star_def, star_mul', star_prod, CA, dite_true, hne.symm, dite_false]
    have hr : ∏ i ∈ (Finset.univ.erase i1).erase i2,
        star (φR i (if h1 : i = i1 then h1 ▸ A1 else if h2 : i = i2 then h2 ▸ A2 else Ar ⟨i, h1, h2⟩)) =
        ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, star (φR i.1 (Ar i)) := by
      symm; refine Finset.prod_bij (fun i _ => i.1)
        (fun i _ => Finset.mem_erase.mpr ⟨i.2.2, Finset.mem_erase.mpr ⟨i.2.1, Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ he => Subtype.ext he)
        (fun i hi => ⟨⟨i, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by simp [i.2.1, i.2.2])
    rw [hr]; ring
  have hg_sp : (∏ i : P.Idx, ∏ u : P.site i, g (indB (CA i) u) (indB (CB i) u)) =
      (∏ u, g (indB A1 u) (indB B1 u)) * (∏ u, g (indB A2 u) (indB B2 u)) *
      ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, ∏ u, g (indB (Ar i) u) (indB (Br i) u) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1),
      ← Finset.mul_prod_erase (Finset.univ.erase i1) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
    simp only [CA, CB, dite_true, hne.symm, dite_false]
    have hr : ∏ i ∈ (Finset.univ.erase i1).erase i2, ∏ u, g (indB (CA i) u) (indB (CB i) u) =
        ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, ∏ u, g (indB (Ar i) u) (indB (Br i) u) := by
      symm; refine Finset.prod_bij (fun i _ => i.1)
        (fun i _ => Finset.mem_erase.mpr ⟨i.2.2, Finset.mem_erase.mpr ⟨i.2.1, Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ he => Subtype.ext he)
        (fun i hi => ⟨⟨i, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by simp [CA, CB, i.2.1, i.2.2])
    rw [hr]; ring
  have hB_sp : (∏ i ∈ (Finset.univ.erase i1).erase i2, φR i (CB i)) =
      ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, φR i.1 (Br i) := by
    symm; refine Finset.prod_bij (fun i _ => i.1)
      (fun i _ => Finset.mem_erase.mpr ⟨i.2.2, Finset.mem_erase.mpr ⟨i.2.1, Finset.mem_univ _⟩⟩)
      (fun _ _ _ _ he => Subtype.ext he)
      (fun i hi => ⟨⟨i, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => by simp [CB, i.2.1, i.2.2])
  rw [hψA, hg_sp, hB_sp, Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring

private lemma b2e_cross_hboth_act {l z : ℕ} (P : BlockPart l z)
    (i1 i2 : P.Idx) (hne : i1 ≠ i2) (u1 : P.site i1) (u2 : P.site i2)
    (φR : ∀ i : P.Idx, Finset (P.site i) → ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) (sw : Bool)
    (A : Config (torus l)) :
    let U1' := {u : P.site i1 // u ≠ u1}
    let U2' := {u : P.site i2 // u ≠ u2}
    let mk1 : Finset U1' → Fin 2 → Finset (P.site i1) := fun S r =>
      if r = 1 then insert u1 (S.image Subtype.val) else S.image Subtype.val
    let mk2 : Finset U2' → Fin 2 → Finset (P.site i2) := fun S r =>
      if r = 1 then insert u2 (S.image Subtype.val) else S.image Subtype.val
    let ψ := P.prodState φR
    let x1 := P.equiv ⟨i1, u1⟩
    let x2 := P.equiv ⟨i2, u2⟩
    actAll g (if sw then swapState x1 x2 ψ else ψ) A =
      ∑ CB : (∀ i : P.Idx, Finset (P.site i)),
        (∏ i : P.Idx, ∏ u : P.site i, g (indB (P.cfgEquiv.symm A i) u) (indB (CB i) u)) *
        (∏ i ∈ (Finset.univ.erase i1).erase i2, φR i (CB i)) *
        φR i1 (mk1 (Finset.univ.filter fun u : U1' => u.1 ∈ CB i1) (if sw then indB (CB i2) u2 else indB (CB i1) u1)) *
        φR i2 (mk2 (Finset.univ.filter fun u : U2' => u.1 ∈ CB i2) (if sw then indB (CB i1) u1 else indB (CB i2) u2)) := by
  intro U1' U2' mk1 mk2 ψ x1 x2
  let fB : Config (torus l) → ℂ := fun B =>
    (∏ y : X (torus l), g (indB A y) (indB B y)) * (if sw then swapState x1 x2 ψ else ψ) B
  change ∑ B : Config (torus l), fB B = _
  refine (Equiv.sum_comp P.cfgEquiv fB).symm.trans (Finset.sum_congr rfl fun CB _ => ?_)
  dsimp only [fB]
  have hg_pr : (∏ y : X (torus l), g (indB A y) (indB (P.cfgEquiv CB) y)) =
      ∏ i : P.Idx, ∏ u : P.site i, g (indB (P.cfgEquiv.symm A i) u) (indB (CB i) u) := by
    rw [← Equiv.prod_comp P.equiv, Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun u _ => by
      have h1 : indB (P.cfgEquiv CB) (P.equiv ⟨i, u⟩) = indB (CB i) u := P.ind_cfgEquiv CB i u
      have h2 : indB A (P.equiv ⟨i, u⟩) = indB (P.cfgEquiv.symm A i) u := by
        rw [← P.ind_cfgEquiv (P.cfgEquiv.symm A) i u, P.cfgEquiv.apply_symm_apply]
      rw [h1, h2]
  rw [hg_pr]
  cases sw
  · simp only [Bool.false_eq_true, ite_false]
    have hψCB : ψ (P.cfgEquiv CB) = (∏ i ∈ (Finset.univ.erase i1).erase i2, φR i (CB i)) * φR i1 (CB i1) * φR i2 (CB i2) := by
      dsimp [ψ, BlockPart.prodState]; rw [P.cfgEquiv.symm_apply_apply,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1),
        ← Finset.mul_prod_erase (Finset.univ.erase i1) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
      ring
    have hm1 : mk1 (Finset.univ.filter fun u : U1' => u.1 ∈ CB i1) (indB (CB i1) u1) = CB i1 := by
      ext u; by_cases hu : u = u1
      · subst hu; unfold indB; by_cases h : u ∈ CB i1 <;> simp [mk1, h]
      · unfold indB; by_cases h : u1 ∈ CB i1 <;> simp [mk1, h, hu]
    have hm2 : mk2 (Finset.univ.filter fun u : U2' => u.1 ∈ CB i2) (indB (CB i2) u2) = CB i2 := by
      ext u; by_cases hu : u = u2
      · subst hu; unfold indB; by_cases h : u ∈ CB i2 <;> simp [mk2, h]
      · unfold indB; by_cases h : u2 ∈ CB i2 <;> simp [mk2, h, hu]
    change _ * ψ (P.cfgEquiv CB) = _; rw [hψCB, hm1, hm2]; ring
  · simp only [ite_true]; change _ * P.prodState φR ((P.cfgEquiv CB).image (Equiv.swap (P.equiv ⟨i1, u1⟩) (P.equiv ⟨i2, u2⟩))) = _
    rw [b2e_swap_fn P i1 i2 hne u1 u2 φR CB]; dsimp only [mk1, mk2]; ring

private lemma b2e_cross_hboth_tail {U1 U2 U1' U2' : Type*}
    [Fintype U1] [DecidableEq U1] [Fintype U2] [DecidableEq U2]
    [Fintype U1'] [DecidableEq U1'] [Fintype U2'] [DecidableEq U2']
    (φ1 : Finset U1 → ℂ) (φ2 : Finset U2 → ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) (sw : Bool)
    (u1 : U1) (u2 : U2)
    (mk1 : Finset U1' → Fin 2 → Finset U1) (mk2 : Finset U2' → Fin 2 → Finset U2)
    (e1 : (Finset U1' × Fin 2) ≃ Finset U1) (e2 : (Finset U2' × Fin 2) ≃ Finset U2)
    (he1 : ∀ S r, e1 (S, r) = mk1 S r) (he2 : ∀ S r, e2 (S, r) = mk2 S r)
    (h1_ind : ∀ S r, indB (mk1 S r) u1 = r) (h2_ind : ∀ S r, indB (mk2 S r) u2 = r)
    (hsp1 : ∀ (SA1 SB1 : Finset U1') (a1 c1 : Fin 2),
      (∏ u : U1, g (indB (mk1 SA1 a1) u) (indB (mk1 SB1 c1) u)) =
      g a1 c1 * ∏ u : U1', g (indB SA1 u) (indB SB1 u))
    (hsp2 : ∀ (SA2 SB2 : Finset U2') (a2 c2 : Fin 2),
      (∏ u : U2, g (indB (mk2 SA2 a2) u) (indB (mk2 SB2 c2) u)) =
      g a2 c2 * ∏ u : U2', g (indB SA2 u) (indB SB2 u)) :
    (∑ A1, ∑ A2, ∑ B1, ∑ B2,
      (star (φ1 A1) * (∏ u, g (indB A1 u) (indB B1 u)) * φ1 (mk1 (e1.symm B1).1 (if sw then indB B2 u2 else indB B1 u1))) *
      (star (φ2 A2) * (∏ u, g (indB A2 u) (indB B2 u)) * φ2 (mk2 (e2.symm B2).1 (if sw then indB B1 u1 else indB B2 u2)))) =
    ∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ c1 : Fin 2, ∑ c2 : Fin 2,
      g a1 c1 * g a2 c2 *
      cinnerB (fun S => φ1 (mk1 S a1)) (actAllB g (fun S => φ1 (mk1 S (if sw then c2 else c1)))) *
      cinnerB (fun S => φ2 (mk2 S a2)) (actAllB g (fun S => φ2 (mk2 S (if sw then c1 else c2)))) := by
  have he1_s : ∀ (h : Finset U1 → ℂ), ∑ A, h A = ∑ SA, ∑ a, h (e1 (SA, a)) := fun h =>
    (Equiv.sum_comp e1 h).symm.trans (Fintype.sum_prod_type _)
  have he2_s : ∀ (h : Finset U2 → ℂ), ∑ A, h A = ∑ SA, ∑ a, h (e2 (SA, a)) := fun h =>
    (Equiv.sum_comp e2 h).symm.trans (Fintype.sum_prod_type _)
  trans ∑ SA1, ∑ a1, ∑ SA2, ∑ a2, ∑ SB1, ∑ c1, ∑ SB2, ∑ c2,
      (star (φ1 (e1 (SA1, a1))) * (∏ u, g (indB (e1 (SA1, a1)) u) (indB (e1 (SB1, c1)) u)) *
        φ1 (mk1 (e1.symm (e1 (SB1, c1))).1 (if sw then indB (e2 (SB2, c2)) u2 else indB (e1 (SB1, c1)) u1))) *
      (star (φ2 (e2 (SA2, a2))) * (∏ u, g (indB (e2 (SA2, a2)) u) (indB (e2 (SB2, c2)) u)) *
        φ2 (mk2 (e2.symm (e2 (SB2, c2))).1 (if sw then indB (e1 (SB1, c1)) u1 else indB (e2 (SB2, c2)) u2)))
  · rw [he1_s]
    refine Finset.sum_congr rfl fun SA1 _ => Finset.sum_congr rfl fun a1 _ => ?_
    rw [he2_s]
    refine Finset.sum_congr rfl fun SA2 _ => Finset.sum_congr rfl fun a2 _ => ?_
    rw [he1_s]
    refine Finset.sum_congr rfl fun SB1 _ => Finset.sum_congr rfl fun c1 _ => he2_s _
  have hstep1 : ∀ (SA1 : Finset U1') (a1 : Fin 2) (SA2 : Finset U2') (a2 : Fin 2)
      (SB1 : Finset U1') (c1 : Fin 2) (SB2 : Finset U2') (c2 : Fin 2),
      (star (φ1 (e1 (SA1, a1))) * (∏ u, g (indB (e1 (SA1, a1)) u) (indB (e1 (SB1, c1)) u)) *
        φ1 (mk1 (e1.symm (e1 (SB1, c1))).1 (if sw then indB (e2 (SB2, c2)) u2 else indB (e1 (SB1, c1)) u1))) *
      (star (φ2 (e2 (SA2, a2))) * (∏ u, g (indB (e2 (SA2, a2)) u) (indB (e2 (SB2, c2)) u)) *
        φ2 (mk2 (e2.symm (e2 (SB2, c2))).1 (if sw then indB (e1 (SB1, c1)) u1 else indB (e2 (SB2, c2)) u2))) =
      g a1 c1 * g a2 c2 *
      (star (φ1 (mk1 SA1 a1)) * ((∏ u : U1', g (indB SA1 u) (indB SB1 u)) * φ1 (mk1 SB1 (if sw then c2 else c1)))) *
      (star (φ2 (mk2 SA2 a2)) * ((∏ u : U2', g (indB SA2 u) (indB SB2 u)) * φ2 (mk2 SB2 (if sw then c1 else c2)))) := by
    intro SA1 a1 SA2 a2 SB1 c1 SB2 c2
    rw [e1.symm_apply_apply, e2.symm_apply_apply, he1, he1, he2, he2, h1_ind, h2_ind, hsp1, hsp2]; ring
  trans ∑ SA1, ∑ a1, ∑ SA2, ∑ a2, ∑ SB1, ∑ c1, ∑ SB2, ∑ c2,
      g a1 c1 * g a2 c2 *
      (star (φ1 (mk1 SA1 a1)) * ((∏ u : U1', g (indB SA1 u) (indB SB1 u)) * φ1 (mk1 SB1 (if sw then c2 else c1)))) *
      (star (φ2 (mk2 SA2 a2)) * ((∏ u : U2', g (indB SA2 u) (indB SB2 u)) * φ2 (mk2 SB2 (if sw then c1 else c2))))
  · exact Finset.sum_congr rfl fun SA1 _ => Finset.sum_congr rfl fun a1 _ =>
      Finset.sum_congr rfl fun SA2 _ => Finset.sum_congr rfl fun a2 _ =>
      Finset.sum_congr rfl fun SB1 _ => Finset.sum_congr rfl fun c1 _ =>
      Finset.sum_congr rfl fun SB2 _ => Finset.sum_congr rfl fun c2 _ =>
        hstep1 SA1 a1 SA2 a2 SB1 c1 SB2 c2
  rw [b2e_reord8]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
    Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
  unfold cinnerB actAllB
  symm
  have h1 : g a1 c1 * g a2 c2 *
      (∑ A : Finset U1', star (φ1 (mk1 A a1)) * ∑ C : Finset U1', (∏ x, g (indB A x) (indB C x)) * φ1 (mk1 C (if sw then c2 else c1))) =
      ∑ SA1 : Finset U1', g a1 c1 * g a2 c2 *
        (star (φ1 (mk1 SA1 a1)) * ∑ C : Finset U1', (∏ x, g (indB SA1 x) (indB C x)) * φ1 (mk1 C (if sw then c2 else c1))) :=
    Finset.mul_sum _ _ _
  dsimp only
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun SA1 _ => ?_
  have h2 : g a1 c1 * g a2 c2 *
      (star (φ1 (mk1 SA1 a1)) * ∑ SB1 : Finset U1', (∏ x, g (indB SA1 x) (indB SB1 x)) * φ1 (mk1 SB1 (if sw then c2 else c1))) =
      ∑ SB1 : Finset U1', g a1 c1 * g a2 c2 *
        (star (φ1 (mk1 SA1 a1)) * ((∏ x, g (indB SA1 x) (indB SB1 x)) * φ1 (mk1 SB1 (if sw then c2 else c1)))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun SB1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun SA2 _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]

private lemma b2e_cross_hboth {l z : ℕ} (P : BlockPart l z)
    (i1 i2 : P.Idx) (hne : i1 ≠ i2) (u1 : P.site i1) (u2 : P.site i2)
    (φR : ∀ i : P.Idx, Finset (P.site i) → ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) (sw : Bool) :
    let U1' := {u : P.site i1 // u ≠ u1}
    let U2' := {u : P.site i2 // u ≠ u2}
    let mk1 : Finset U1' → Fin 2 → Finset (P.site i1) := fun S r =>
      if r = 1 then insert u1 (S.image Subtype.val) else S.image Subtype.val
    let mk2 : Finset U2' → Fin 2 → Finset (P.site i2) := fun S r =>
      if r = 1 then insert u2 (S.image Subtype.val) else S.image Subtype.val
    let ψ := P.prodState φR
    let x1 := P.equiv ⟨i1, u1⟩
    let x2 := P.equiv ⟨i2, u2⟩
    cinner ψ (actAll g (if sw then swapState x1 x2 ψ else ψ)) =
    (∏ i ∈ (Finset.univ.erase i1).erase i2, cinnerB (φR i) (actAllB g (φR i))) *
    ∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ c1 : Fin 2, ∑ c2 : Fin 2,
      g a1 c1 * g a2 c2 *
      cinnerB (fun S => φR i1 (mk1 S a1)) (actAllB g (fun S => φR i1 (mk1 S (if sw then c2 else c1)))) *
      cinnerB (fun S => φR i2 (mk2 S a2)) (actAllB g (fun S => φR i2 (mk2 S (if sw then c1 else c2)))) := by
  intro U1' U2' mk1 mk2 ψ x1 x2
  let e1 : (Finset U1' × Fin 2) ≃ Finset (P.site i1) :=
    { toFun := fun ⟨S, r⟩ => mk1 S r
      invFun := fun A => (Finset.univ.filter fun u : U1' => u.1 ∈ A, indB A u1)
      left_inv := fun ⟨S, r⟩ => by
        have hn : u1 ∉ S.image Subtype.val := fun h => by obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h; exact w.2 hw
        exact Prod.ext (by ext u; fin_cases r <;> simp [mk1, u.2]) (by unfold indB; fin_cases r <;> simp [mk1, hn])
      right_inv := fun A => by
        ext u; by_cases hu : u = u1
        · subst hu; unfold indB; by_cases h : u ∈ A <;> simp [mk1, h]
        · unfold indB; by_cases h : u1 ∈ A <;> simp [mk1, h, hu] }
  let e2 : (Finset U2' × Fin 2) ≃ Finset (P.site i2) :=
    { toFun := fun ⟨S, r⟩ => mk2 S r
      invFun := fun A => (Finset.univ.filter fun u : U2' => u.1 ∈ A, indB A u2)
      left_inv := fun ⟨S, r⟩ => by
        have hn : u2 ∉ S.image Subtype.val := fun h => by obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h; exact w.2 hw
        exact Prod.ext (by ext u; fin_cases r <;> simp [mk2, u.2]) (by unfold indB; fin_cases r <;> simp [mk2, hn])
      right_inv := fun A => by
        ext u; by_cases hu : u = u2
        · subst hu; unfold indB; by_cases h : u ∈ A <;> simp [mk2, h]
        · unfold indB; by_cases h : u2 ∈ A <;> simp [mk2, h, hu] }
  have h1_ind : ∀ S r, indB (mk1 S r) u1 = r := fun S r => congrArg Prod.snd (e1.left_inv (S, r))
  have h2_ind : ∀ S r, indB (mk2 S r) u2 = r := fun S r => congrArg Prod.snd (e2.left_inv (S, r))
  have h1_other : ∀ S r (u : U1'), indB (mk1 S r) u.1 = indB S u := fun S r u => by
    unfold indB; fin_cases r <;> simp [mk1, u.2]
  have h2_other : ∀ S r (u : U2'), indB (mk2 S r) u.1 = indB S u := fun S r u => by
    unfold indB; fin_cases r <;> simp [mk2, u.2]
  let Krest := ∏ i ∈ (Finset.univ.erase i1).erase i2, cinnerB (φR i) (actAllB g (φR i))
  have hsp1 : ∀ (SA1 SB1 : Finset U1') (a1 c1 : Fin 2),
      (∏ u : P.site i1, g (indB (mk1 SA1 a1) u) (indB (mk1 SB1 c1) u)) =
      g a1 c1 * ∏ u : U1', g (indB SA1 u) (indB SB1 u) := fun SA1 SB1 a1 c1 => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u1), h1_ind, h1_ind]
    congr 1; refine Finset.prod_bij (fun u hu => ⟨u, (Finset.mem_erase.mp hu).1⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ he => congrArg Subtype.val he)
      (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩)
      (fun u hu => by rw [h1_other SA1 a1 ⟨u, (Finset.mem_erase.mp hu).1⟩, h1_other SB1 c1 ⟨u, (Finset.mem_erase.mp hu).1⟩])
  have hsp2 : ∀ (SA2 SB2 : Finset U2') (a2 c2 : Fin 2),
      (∏ u : P.site i2, g (indB (mk2 SA2 a2) u) (indB (mk2 SB2 c2) u)) =
      g a2 c2 * ∏ u : U2', g (indB SA2 u) (indB SB2 u) := fun SA2 SB2 a2 c2 => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u2), h2_ind, h2_ind]
    congr 1; refine Finset.prod_bij (fun u hu => ⟨u, (Finset.mem_erase.mp hu).1⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ he => congrArg Subtype.val he)
      (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩)
      (fun u hu => by rw [h2_other SA2 a2 ⟨u, (Finset.mem_erase.mp hu).1⟩, h2_other SB2 c2 ⟨u, (Finset.mem_erase.mp hu).1⟩])
  let fA : Config (torus l) → ℂ := fun A => star (ψ A) *
    actAll g (if sw then swapState x1 x2 ψ else ψ) A
  change ∑ A : Config (torus l), fA A = _
  refine (Equiv.sum_comp P.cfgEquiv fA).symm.trans ?_
  dsimp only [fA]
  have hA_eq : ∀ CA : (∀ i : P.Idx, Finset (P.site i)),
      star (ψ (P.cfgEquiv CA)) * actAll g (if sw then swapState x1 x2 ψ else ψ) (P.cfgEquiv CA) =
      ∑ CB : (∀ i : P.Idx, Finset (P.site i)),
        star (ψ (P.cfgEquiv CA)) *
        ((∏ i : P.Idx, ∏ u : P.site i, g (indB (CA i) u) (indB (CB i) u)) *
         (∏ i ∈ (Finset.univ.erase i1).erase i2, φR i (CB i)) *
         φR i1 (mk1 (e1.symm (CB i1)).1 (if sw then indB (CB i2) u2 else indB (CB i1) u1)) *
         φR i2 (mk2 (e2.symm (CB i2)).1 (if sw then indB (CB i1) u1 else indB (CB i2) u2))) := fun CA => by
    rw [b2e_cross_hboth_act P i1 i2 hne u1 u2 φR g sw (P.cfgEquiv CA), P.cfgEquiv.symm_apply_apply, Finset.mul_sum]; rfl
  refine (Finset.sum_congr rfl fun CA _ => hA_eq CA).trans ?_
  rw [b2e_split_sum i1 i2 hne]
  have hrest_val := b2e_cross_rest_val P i1 i2 φR g
  trans ∑ A1, ∑ A2, ∑ B1, ∑ B2, Krest *
      ((star (φR i1 A1) * (∏ u, g (indB A1 u) (indB B1 u)) * φR i1 (mk1 (e1.symm B1).1 (if sw then indB B2 u2 else indB B1 u1))) *
       (star (φR i2 A2) * (∏ u, g (indB A2 u) (indB B2 u)) * φR i2 (mk2 (e2.symm B2).1 (if sw then indB B1 u1 else indB B2 u2))))
  · trans ∑ A1 : Finset (P.site i1), ∑ A2 : Finset (P.site i2),
        ∑ Ar : (∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1)),
        ∑ B1 : Finset (P.site i1), ∑ B2 : Finset (P.site i2),
        ∑ Br : (∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1)),
        ((star (φR i1 A1) * (∏ u, g (indB A1 u) (indB B1 u)) * φR i1 (mk1 (e1.symm B1).1 (if sw then indB B2 u2 else indB B1 u1))) *
         (star (φR i2 A2) * (∏ u, g (indB A2 u) (indB B2 u)) * φR i2 (mk2 (e2.symm B2).1 (if sw then indB B1 u1 else indB B2 u2)))) *
        ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2},
          (star (φR i.1 (Ar i)) * ((∏ u, g (indB (Ar i) u) (indB (Br i) u)) * φR i.1 (Br i)))
    · refine Finset.sum_congr rfl fun A1 _ => Finset.sum_congr rfl fun A2 _ => Finset.sum_congr rfl fun Ar _ => ?_
      rw [b2e_split_sum i1 i2 hne]
      exact Finset.sum_congr rfl fun B1 _ => Finset.sum_congr rfl fun B2 _ => Finset.sum_congr rfl fun Br _ => by
        dsimp only
        rw [dif_pos rfl, dif_neg hne.symm, dif_pos rfl]
        exact b2e_cross_hpull_prod P i1 i2 hne φR g
          (mk1 (e1.symm B1).1 (if sw then indB B2 u2 else indB B1 u1))
          (mk2 (e2.symm B2).1 (if sw then indB B1 u1 else indB B2 u2))
          A1 B1 A2 B2 Ar Br
    exact b2e_pull_Krest
      (T1 := Finset (P.site i1)) (T2 := Finset (P.site i2))
      (Tr := ∀ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2}, Finset (P.site i.1))
      (fun A1 A2 B1 B2 =>
        (star (φR i1 A1) * (∏ u, g (indB A1 u) (indB B1 u)) * φR i1 (mk1 (e1.symm B1).1 (if sw then indB B2 u2 else indB B1 u1))) *
        (star (φR i2 A2) * (∏ u, g (indB A2 u) (indB B2 u)) * φR i2 (mk2 (e2.symm B2).1 (if sw then indB B1 u1 else indB B2 u2))))
      (fun Ar Br => ∏ i : {i : P.Idx // i ≠ i1 ∧ i ≠ i2},
        (star (φR i.1 (Ar i)) * ((∏ u, g (indB (Ar i) u) (indB (Br i) u)) * φR i.1 (Br i))))
      Krest hrest_val
  have hK_out : ∀ (C : Finset (P.site i1) → Finset (P.site i2) → Finset (P.site i1) → Finset (P.site i2) → ℂ),
      (∑ A1, ∑ A2, ∑ B1, ∑ B2, Krest * C A1 A2 B1 B2) = Krest * ∑ A1, ∑ A2, ∑ B1, ∑ B2, C A1 A2 B1 B2 := fun C => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A1 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A2 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B1 _ => ?_
    exact (Finset.mul_sum _ _ _).symm
  rw [hK_out]; congr 1
  exact b2e_cross_hboth_tail (φR i1) (φR i2) g sw u1 u2 mk1 mk2 e1 e2
    (fun _ _ => rfl) (fun _ _ => rfl) h1_ind h2_ind hsp1 hsp2

private lemma b2e_cross_swap_alg (g R1 R2 : Matrix (Fin 2) (Fin 2) ℂ) (F1 F2 q : Fin 2 → Fin 2 → ℂ)
    (hdet_g : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1)
    (hq : ∀ r1 r2 : Fin 2, ∑ a1, ∑ a2, star (R1 a1 r1) * star (R2 a2 r2) * sKet a1 a2 = q r1 r2)
    (hqs : ∀ s1 s2 : Fin 2, ∑ c1, ∑ c2, R1 c1 s1 * R2 c2 s2 * star (sKet c1 c2) = star (q s1 s2)) :
    (∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ c1 : Fin 2, ∑ c2 : Fin 2,
      (1 / 2 : ℂ) * (g a1 c1 * g a2 c2 - g a1 c2 * g a2 c1) *
      (∑ r1, ∑ s1, star (R1 a1 r1) * R1 c1 s1 * F1 r1 s1) *
      (∑ r2, ∑ s2, star (R2 a2 r2) * R2 c2 s2 * F2 r2 s2)) =
    ∑ r1 : Fin 2, ∑ r2 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
      q r1 r2 * star (q s1 s2) * F1 r1 s1 * F2 r2 s2 := by
  have h1 : ∀ a1 a2 c1 c2,
      (1 / 2 : ℂ) * (g a1 c1 * g a2 c2 - g a1 c2 * g a2 c1) *
        (∑ r1, ∑ s1, star (R1 a1 r1) * R1 c1 s1 * F1 r1 s1) *
        (∑ r2, ∑ s2, star (R2 a2 r2) * R2 c2 s2 * F2 r2 s2) =
      ∑ r1, ∑ r2, ∑ s1, ∑ s2,
        (star (R1 a1 r1) * star (R2 a2 r2) * sKet a1 a2) *
        (R1 c1 s1 * R2 c2 s2 * star (sKet c1 c2)) * F1 r1 s1 * F2 r2 s2 := fun a1 a2 c1 c2 => by
    rw [b2e_g_det_s hdet_g a1 a2 c1 c2]
    set c : ℂ := sKet a1 a2 * star (sKet c1 c2)
    calc c * (∑ r1, ∑ s1, star (R1 a1 r1) * R1 c1 s1 * F1 r1 s1) *
            (∑ r2, ∑ s2, star (R2 a2 r2) * R2 c2 s2 * F2 r2 s2)
        = (∑ r1, ∑ s1, c * (star (R1 a1 r1) * R1 c1 s1 * F1 r1 s1)) *
            (∑ r2, ∑ s2, star (R2 a2 r2) * R2 c2 s2 * F2 r2 s2) := by
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r1 _ => Finset.mul_sum _ _ _
      _ = ∑ r1, ∑ s1, ∑ r2, ∑ s2,
            (star (R1 a1 r1) * star (R2 a2 r2) * sKet a1 a2) *
            (R1 c1 s1 * R2 c2 s2 * star (sKet c1 c2)) * F1 r1 s1 * F2 r2 s2 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r1 _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s1 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r2 _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s2 _ => by dsimp [c]; ring
      _ = _ := Finset.sum_congr rfl fun r1 _ => Finset.sum_comm
  refine (Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
    Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => h1 a1 a2 c1 c2).trans ?_
  have pull4 : ∀ (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ),
      (∑ a1, ∑ a2, ∑ c1, ∑ c2, ∑ t, f a1 a2 c1 c2 t) = ∑ t, ∑ a1, ∑ a2, ∑ c1, ∑ c2, f a1 a2 c1 c2 t := fun f => by
    trans ∑ a1, ∑ a2, ∑ t, ∑ c1, ∑ c2, f a1 a2 c1 c2 t
    · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
      trans ∑ c1, ∑ t, ∑ c2, f a1 a2 c1 c2 t
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · exact Finset.sum_comm
    · trans ∑ a1, ∑ t, ∑ a2, ∑ c1, ∑ c2, f a1 a2 c1 c2 t
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · exact Finset.sum_comm
  calc _ = ∑ r1, ∑ a1, ∑ a2, ∑ c1, ∑ c2, ∑ r2, ∑ s1, ∑ s2,
            (star (R1 a1 r1) * star (R2 a2 r2) * sKet a1 a2) *
            (R1 c1 s1 * R2 c2 s2 * star (sKet c1 c2)) * F1 r1 s1 * F2 r2 s2 := pull4 _
    _ = ∑ r1, ∑ r2, ∑ a1, ∑ a2, ∑ c1, ∑ c2, ∑ s1, ∑ s2,
          (star (R1 a1 r1) * star (R2 a2 r2) * sKet a1 a2) *
          (R1 c1 s1 * R2 c2 s2 * star (sKet c1 c2)) * F1 r1 s1 * F2 r2 s2 :=
        Finset.sum_congr rfl fun _ _ => pull4 _
    _ = ∑ r1, ∑ r2, ∑ s1, ∑ a1, ∑ a2, ∑ c1, ∑ c2, ∑ s2,
          (star (R1 a1 r1) * star (R2 a2 r2) * sKet a1 a2) *
          (R1 c1 s1 * R2 c2 s2 * star (sKet c1 c2)) * F1 r1 s1 * F2 r2 s2 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => pull4 _
    _ = ∑ r1, ∑ r2, ∑ s1, ∑ s2, ∑ a1, ∑ a2, ∑ c1, ∑ c2,
          (star (R1 a1 r1) * star (R2 a2 r2) * sKet a1 a2) *
          (R1 c1 s1 * R2 c2 s2 * star (sKet c1 c2)) * F1 r1 s1 * F2 r2 s2 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => pull4 _
    _ = _ := Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ =>
          Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ => by
            rw [← hq r1 r2, ← hqs s1 s2]
            calc ∑ a1, ∑ a2, ∑ c1, ∑ c2,
                    star (R1 a1 r1) * star (R2 a2 r2) * sKet a1 a2 *
                      (R1 c1 s1 * R2 c2 s2 * star (sKet c1 c2)) * F1 r1 s1 * F2 r2 s2
                = ∑ a1, ∑ a2, (star (R1 a1 r1) * star (R2 a2 r2) * sKet a1 a2) *
                    (∑ c1, ∑ c2, R1 c1 s1 * R2 c2 s2 * star (sKet c1 c2)) * F1 r1 s1 * F2 r2 s2 :=
                  Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by
                    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun c1 _ => ?_
                    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              _ = _ := by
                rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a1 _ => ?_
                rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]

private lemma b2e_cross_hφR {U : Type*} [Fintype U] [DecidableEq U]
    (u0 : U) (R : U → Matrix (Fin 2) (Fin 2) ℂ) (φ : Finset U → ℝ)
    (S : Finset {u : U // u ≠ u0}) (a : Fin 2) :
    let U' := {u : U // u ≠ u0}
    let mk : Finset U' → Fin 2 → Finset U := fun T r =>
      if r = 1 then insert u0 (T.image Subtype.val) else T.image Subtype.val
    let ξ : Fin 2 → Finset U' → ℂ := fun r T => (φ (mk T r) : ℂ)
    actSiteAll R (fun T => (φ T : ℂ)) (mk S a) =
      ∑ r : Fin 2, R u0 a r * actSiteAll (fun u : U' => R u.1) (ξ r) S := by
  intro U' mk ξ
  let e : (Finset U' × Fin 2) ≃ Finset U :=
    { toFun := fun ⟨T, r⟩ => mk T r
      invFun := fun A => (Finset.univ.filter fun u : U' => u.1 ∈ A, indB A u0)
      left_inv := fun ⟨T, r⟩ => by
        have hn : u0 ∉ T.image Subtype.val := fun h => by obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h; exact w.2 hw
        exact Prod.ext (by ext u; fin_cases r <;> simp [mk, u.2]) (by unfold indB; fin_cases r <;> simp [mk, hn])
      right_inv := fun A => by
        ext u; by_cases hu : u = u0
        · subst hu; unfold indB; by_cases h : u ∈ A <;> simp [mk, h]
        · unfold indB; by_cases h : u0 ∈ A <;> simp [mk, h, hu] }
  have hind : ∀ T r, indB (mk T r) u0 = r := fun T r => congrArg Prod.snd (e.left_inv (T, r))
  have hoth : ∀ T r (u : U'), indB (mk T r) u.1 = indB T u := fun T r u => by
    unfold indB; fin_cases r <;> simp [mk, u.2]
  dsimp [actSiteAll]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hsp : ∀ (T : Finset U') (r : Fin 2),
      (∏ u : U, R u (indB (mk S a) u) (indB (mk T r) u)) =
      R u0 a r * ∏ u : U', R u.1 (indB S u) (indB T u) := fun T r => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u0), hind, hind]
    congr 1; refine Finset.prod_bij (fun u hu => ⟨u, (Finset.mem_erase.mp hu).1⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ he => congrArg Subtype.val he)
      (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩)
      (fun u hu => by rw [hoth S a ⟨u, (Finset.mem_erase.mp hu).1⟩, hoth T r ⟨u, (Finset.mem_erase.mp hu).1⟩])
  calc ∑ T, ∑ r, (∏ u : U, R u (indB (mk S a) u) (indB (e (T, r)) u)) * (φ (e (T, r)) : ℂ)
      = ∑ T, ∑ r, R u0 a r * ((∏ u : U', R u.1 (indB S u) (indB T u)) * ξ r T) :=
        Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun r _ => by dsimp [e, ξ, mk]; rw [hsp T r]; ring
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm

private lemma b2e_cross_hF_eq {U' : Type*} [Fintype U'] [DecidableEq U']
    {x : ℝ} (ωu : U' → ℂ) (α β γ : ℝ) (ξ : Fin 2 → Finset U' → ℂ) (r s : Fin 2) :
    cinnerB (actSiteAll (fun u : U' => rotMat x (ωu u)) (ξ r))
      (actAllB (su2 α β γ) (actSiteAll (fun u : U' => rotMat x (ωu u)) (ξ s))) =
    cinnerB (ξ r) (actSiteAll (fun u : U' => hMat x (ωu u) α β γ) (ξ s)) := by
  have hmove := actSiteAll_conjTranspose_mul (fun u : U' => (rotMat x (ωu u))ᴴ) (ξ r)
    (actAllB (su2 α β γ) (actSiteAll (fun u : U' => rotMat x (ωu u)) (ξ s)))
  rw [show cinnerB (actSiteAll (fun u : U' => rotMat x (ωu u)) (ξ r))
        (actAllB (su2 α β γ) (actSiteAll (fun u : U' => rotMat x (ωu u)) (ξ s))) =
      cinnerB (ξ r) (actSiteAll (fun u : U' => (rotMat x (ωu u))ᴴ)
        (actAllB (su2 α β γ) (actSiteAll (fun u : U' => rotMat x (ωu u)) (ξ s)))) by
    simpa only [Matrix.conjTranspose_conjTranspose] using hmove.symm]
  change cinnerB (ξ r) (actSiteAll _ (actSiteAll (fun _ : U' => su2 α β γ) (actSiteAll _ (ξ s)))) = _
  rw [actSiteAll_mul, actSiteAll_mul]; rfl

private lemma b2e_cross_diff_step (Krest : ℂ) (g R1 R2 : Matrix (Fin 2) (Fin 2) ℂ)
    (C1 C2 F1 F2 q : Fin 2 → Fin 2 → ℂ)
    (hdet_g : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1)
    (hq : ∀ r1 r2 : Fin 2, ∑ a1, ∑ a2, star (R1 a1 r1) * star (R2 a2 r2) * sKet a1 a2 = q r1 r2)
    (hqs : ∀ s1 s2 : Fin 2, ∑ c1, ∑ c2, R1 c1 s1 * R2 c2 s2 * star (sKet c1 c2) = star (q s1 s2))
    (hC1 : ∀ a c : Fin 2, C1 a c = ∑ r, ∑ s, star (R1 a r) * R1 c s * F1 r s)
    (hC2 : ∀ a c : Fin 2, C2 a c = ∑ r, ∑ s, star (R2 a r) * R2 c s * F2 r s) :
    (1 / 2 : ℂ) * (Krest * ∑ a1, ∑ a2, ∑ c1, ∑ c2, g a1 c1 * g a2 c2 * C1 a1 c1 * C2 a2 c2 -
      Krest * ∑ a1, ∑ a2, ∑ c1, ∑ c2, g a1 c1 * g a2 c2 * C1 a1 c2 * C2 a2 c1) =
    Krest * ∑ r1, ∑ r2, ∑ s1, ∑ s2, q r1 r2 * star (q s1 s2) * F1 r1 s1 * F2 r2 s2 := by
  have hsw_rel : (∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ c1 : Fin 2, ∑ c2 : Fin 2,
      g a1 c1 * g a2 c2 * C1 a1 c2 * C2 a2 c1) =
      ∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ c1 : Fin 2, ∑ c2 : Fin 2,
        g a1 c2 * g a2 c1 * C1 a1 c1 * C2 a2 c2 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hsw_rel, ← mul_sub, ← mul_assoc, mul_comm (1 / 2 : ℂ) Krest, mul_assoc]; congr 1
  calc (1 / 2 : ℂ) * ((∑ a1, ∑ a2, ∑ c1, ∑ c2, g a1 c1 * g a2 c2 * C1 a1 c1 * C2 a2 c2) -
          ∑ a1, ∑ a2, ∑ c1, ∑ c2, g a1 c2 * g a2 c1 * C1 a1 c1 * C2 a2 c2)
      = ∑ a1, ∑ a2, ∑ c1, ∑ c2, (1 / 2 : ℂ) * (g a1 c1 * g a2 c2 * C1 a1 c1 * C2 a2 c2 -
          g a1 c2 * g a2 c1 * C1 a1 c1 * C2 a2 c2) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun c1 _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ∑ a1, ∑ a2, ∑ c1, ∑ c2, (1 / 2 : ℂ) * (g a1 c1 * g a2 c2 - g a1 c2 * g a2 c1) *
          (∑ r1, ∑ s1, star (R1 a1 r1) * R1 c1 s1 * F1 r1 s1) *
          (∑ r2, ∑ s2, star (R2 a2 r2) * R2 c2 s2 * F2 r2 s2) :=
        Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
          Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => by rw [hC1 a1 c1, hC2 a2 c2]; ring
    _ = _ := b2e_cross_swap_alg g R1 R2 F1 F2 q hdet_g hq hqs

lemma cinner_cross_swap_eq {l z : ℕ} (P : BlockPart l z)
    (i1 i2 : P.Idx) (hne : i1 ≠ i2) (u1 : P.site i1) (u2 : P.site i2)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ω : X (torus l) → ℂ) (hω : ∀ y, ‖ω y‖ = 1)
    (φ : ∀ i : P.Idx, Finset (P.site i) → ℝ)
    (α β γ : ℝ) :
    let φR : ∀ i : P.Idx, Finset (P.site i) → ℂ := fun i =>
      actSiteAll (fun a => rotMat x (ω (P.equiv ⟨i, a⟩))) (fun S => (φ i S : ℂ))
    let ψ : CState l := P.prodState φR
    let U1' := {u : P.site i1 // u ≠ u1}
    let U2' := {u : P.site i2 // u ≠ u2}
    let ξ1 : Fin 2 → Finset U1' → ℂ := fun r S =>
      (φ i1 (if r = 1 then insert u1 (S.image Subtype.val) else S.image Subtype.val) : ℂ)
    let ξ2 : Fin 2 → Finset U2' → ℂ := fun r S =>
      (φ i2 (if r = 1 then insert u2 (S.image Subtype.val) else S.image Subtype.val) : ℂ)
    let F1 : Fin 2 → Fin 2 → ℂ := fun r s =>
      cinnerB (ξ1 r) (actSiteAll (fun u : U1' => hMat x (ω (P.equiv ⟨i1, u.1⟩)) α β γ) (ξ1 s))
    let F2 : Fin 2 → Fin 2 → ℂ := fun r s =>
      cinnerB (ξ2 r) (actSiteAll (fun u : U2' => hMat x (ω (P.equiv ⟨i2, u.1⟩)) α β γ) (ξ2 s))
    let ω1 := ω (P.equiv ⟨i1, u1⟩)
    let ω2 := ω (P.equiv ⟨i2, u2⟩)
    (1 / 2 : ℂ) * (cinner ψ (actAll (su2 α β γ) ψ) -
        cinner ψ (actAll (su2 α β γ) (swapState (P.equiv ⟨i1, u1⟩) (P.equiv ⟨i2, u2⟩) ψ))) =
      (∏ i ∈ (Finset.univ.erase i1).erase i2, cinnerB (φR i) (actAllB (su2 α β γ) (φR i))) *
        ∑ r1 : Fin 2, ∑ r2 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
          qVec x ω1 ω2 r1 r2 * star (qVec x ω1 ω2 s1 s2) * F1 r1 s1 * F2 r2 s2 := by
  intro φR ψ U1' U2' ξ1 ξ2 F1 F2 ω1 ω2
  let g := su2 α β γ
  have hdet_g : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := su2_det α β γ
  let mk1 : Finset U1' → Fin 2 → Finset (P.site i1) := fun S r =>
    if r = 1 then insert u1 (S.image Subtype.val) else S.image Subtype.val
  let mk2 : Finset U2' → Fin 2 → Finset (P.site i2) := fun S r =>
    if r = 1 then insert u2 (S.image Subtype.val) else S.image Subtype.val
  have hφR1 : ∀ (S : Finset U1') (a : Fin 2),
      φR i1 (mk1 S a) = ∑ r : Fin 2, rotMat x ω1 a r * actSiteAll (fun u : U1' => rotMat x (ω (P.equiv ⟨i1, u.1⟩))) (ξ1 r) S :=
    fun S a => b2e_cross_hφR u1 (fun u => rotMat x (ω (P.equiv ⟨i1, u⟩))) (φ i1) S a
  have hφR2 : ∀ (S : Finset U2') (a : Fin 2),
      φR i2 (mk2 S a) = ∑ r : Fin 2, rotMat x ω2 a r * actSiteAll (fun u : U2' => rotMat x (ω (P.equiv ⟨i2, u.1⟩))) (ξ2 r) S :=
    fun S a => b2e_cross_hφR u2 (fun u => rotMat x (ω (P.equiv ⟨i2, u⟩))) (φ i2) S a
  let η1 : Fin 2 → Finset U1' → ℂ := fun r => actSiteAll (fun u : U1' => rotMat x (ω (P.equiv ⟨i1, u.1⟩))) (ξ1 r)
  let η2 : Fin 2 → Finset U2' → ℂ := fun r => actSiteAll (fun u : U2' => rotMat x (ω (P.equiv ⟨i2, u.1⟩))) (ξ2 r)
  have hF1_eq : ∀ r s : Fin 2, cinnerB (η1 r) (actAllB g (η1 s)) = F1 r s :=
    fun r s => b2e_cross_hF_eq (fun u : U1' => ω (P.equiv ⟨i1, u.1⟩)) α β γ ξ1 r s
  have hF2_eq : ∀ r s : Fin 2, cinnerB (η2 r) (actAllB g (η2 s)) = F2 r s :=
    fun r s => b2e_cross_hF_eq (fun u : U2' => ω (P.equiv ⟨i2, u.1⟩)) α β γ ξ2 r s
  -- Factor `swapState (P.equiv ⟨i1, u1⟩) (P.equiv ⟨i2, u2⟩) ψ` cleanly over `P.cfgEquiv`.
  let x1 := P.equiv ⟨i1, u1⟩; let x2 := P.equiv ⟨i2, u2⟩
  have hboth : ∀ (sw : Bool),
      cinner ψ (actAll g (if sw then swapState x1 x2 ψ else ψ)) =
      (∏ i ∈ (Finset.univ.erase i1).erase i2, cinnerB (φR i) (actAllB g (φR i))) *
      ∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ c1 : Fin 2, ∑ c2 : Fin 2,
        g a1 c1 * g a2 c2 *
        cinnerB (fun S => φR i1 (mk1 S a1)) (actAllB g (fun S => φR i1 (mk1 S (if sw then c2 else c1)))) *
        cinnerB (fun S => φR i2 (mk2 S a2)) (actAllB g (fun S => φR i2 (mk2 S (if sw then c1 else c2)))) :=
    fun sw => b2e_cross_hboth P i1 i2 hne u1 u2 φR g sw
  rw [show cinner ψ (actAll g ψ) = cinner ψ (actAll g (if false then swapState x1 x2 ψ else ψ)) from rfl,
    show cinner ψ (actAll g (swapState x1 x2 ψ)) = cinner ψ (actAll g (if true then swapState x1 x2 ψ else ψ)) from rfl,
    hboth false, hboth true]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  exact b2e_cross_diff_step _ g (rotMat x ω1) (rotMat x ω2)
    (fun a c => cinnerB (fun S => φR i1 (mk1 S a)) (actAllB g (fun S => φR i1 (mk1 S c))))
    (fun a c => cinnerB (fun S => φR i2 (mk2 S a)) (actAllB g (fun S => φR i2 (mk2 S c))))
    F1 F2 (qVec x ω1 ω2) hdet_g
    (fun r1 r2 => qVec_eq_rot_sKet hx0 hx1 ω1 ω2 r1 r2)
    (fun s1 s2 => by
      have h := congrArg star (qVec_eq_rot_sKet hx0 hx1 ω1 ω2 s1 s2)
      rw [star_sum] at h; rw [← h]
      exact Finset.sum_congr rfl fun c1 _ => by
        rw [star_sum]; exact Finset.sum_congr rfl fun c2 _ => by simp only [star_mul', star_star])
    (fun a c => by
      rw [show (fun S => φR i1 (mk1 S a)) = fun S => ∑ r, rotMat x ω1 a r * η1 r S from funext fun S => hφR1 S a,
        show (fun S => φR i1 (mk1 S c)) = fun S => ∑ r, rotMat x ω1 c r * η1 r S from funext fun S => hφR1 S c]
      exact b2e_cross_hci g (rotMat x ω1) η1 F1 hF1_eq a c)
    (fun a c => by
      rw [show (fun S => φR i2 (mk2 S a)) = fun S => ∑ r, rotMat x ω2 a r * η2 r S from funext fun S => hφR2 S a,
        show (fun S => φR i2 (mk2 S c)) = fun S => ∑ r, rotMat x ω2 c r * η2 r S from funext fun S => hφR2 S c]
      exact b2e_cross_hci g (rotMat x ω2) η2 F2 hF2_eq a c)

end LowerB2e2

end FerroHelix
