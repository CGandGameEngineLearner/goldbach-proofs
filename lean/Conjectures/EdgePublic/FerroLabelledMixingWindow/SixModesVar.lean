import Conjectures.EdgePublic.FerroLabelledMixingWindow.UniformMixing

namespace FerroPermCmp

open Finset BigOperators

section SixModesBasics

noncomputable def F_modes (l : ℕ) (σ : Equiv.Perm (Torus l)) : ℝ :=
  (∑ x : Torus l, ∑ i : Fin 3,
    2 * Real.cos (2 * Real.pi * (((σ x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3))) /
    Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)

lemma F_modes_inv (l : ℕ) (σ : Equiv.Perm (Torus l)) :
    F_modes l σ⁻¹ = F_modes l σ := by
  unfold F_modes
  have hsum : ∑ x : Torus l, ∑ i : Fin 3,
        2 * Real.cos (2 * Real.pi * (((σ⁻¹ x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)) =
      ∑ x : Torus l, ∑ i : Fin 3,
        2 * Real.cos (2 * Real.pi * (((σ x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)) := by
    refine Fintype.sum_equiv σ⁻¹ _ _ fun x => ?_
    apply Finset.sum_congr rfl; intro i _
    have h2 : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
    have harg : 2 * Real.pi * (((σ⁻¹ x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3) =
        -(2 * Real.pi * (((σ (σ⁻¹ x) i).val : ℝ) - ((σ⁻¹ x i).val : ℝ)) / ((l : ℝ) + 3)) := by
      rw [h2]; ring
    rw [harg, Real.cos_neg]
  rw [hsum]

lemma F_modes_one (l : ℕ) :
    F_modes l 1 = 6 * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) := by
  unfold F_modes
  have hsum : ∑ x : Torus l, ∑ i : Fin 3,
      2 * Real.cos (2 * Real.pi * ((((1 : Equiv.Perm (Torus l)) x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)) =
      6 * (((l + 3) ^ 3 : ℕ) : ℝ) := by
    have hterm : ∀ (x : Torus l) (i : Fin 3),
        2 * Real.cos (2 * Real.pi * ((((1 : Equiv.Perm (Torus l)) x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)) = 2 := by
      intro x i
      simp only [Equiv.Perm.coe_one, id_eq, sub_self, mul_zero, zero_div, Real.cos_zero, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcard : Fintype.card (Torus l) = (l + 3) ^ 3 := by simp [Torus]
    rw [hcard]; push_cast; ring
  rw [hsum]
  have hN_pos : (0 : ℝ) < (((l + 3) ^ 3 : ℕ) : ℝ) := by positivity
  have hsq : Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) = (((l + 3) ^ 3 : ℕ) : ℝ) :=
    Real.mul_self_sqrt hN_pos.le
  have hne : Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  rw [div_eq_iff hne]
  nlinarith

lemma cos_zmod_add_one (l : ℕ) (a : ZMod (l + 3)) (b : ℝ) :
    Real.cos (2 * Real.pi * ((((a + 1).val : ℝ) - b) / ((l : ℝ) + 3))) =
      Real.cos (2 * Real.pi * (((a.val : ℝ) - b) / ((l : ℝ) + 3)) + 2 * Real.pi / ((l : ℝ) + 3)) := by
  have hR_pos : (0 : ℝ) < (l : ℝ) + 3 := by positivity
  by_cases hwrap : a.val + 1 < l + 3
  · have hval : (a + 1).val = a.val + 1 := by
      have hc : (((a.val + 1 : ℕ) : ZMod (l + 3))) = a + 1 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [← hc, ZMod.val_natCast_of_lt hwrap]
    rw [hval]; congr 1; push_cast; field_simp; ring
  · have ha_top : a.val = l + 2 := by have := a.val_lt; omega
    have hval : (a + 1).val = 0 := by
      have hc : (((l + 3 : ℕ) : ZMod (l + 3))) = a + 1 := by
        have h1 : (((l + 2 : ℕ) : ZMod (l + 3))) = a := by rw [← ha_top, ZMod.natCast_zmod_val]
        have h2 : (((l + 3 : ℕ) : ZMod (l + 3))) = (((l + 2 : ℕ) : ZMod (l + 3))) + 1 := by
          push_cast; ring
        rw [h2, h1]
      rw [← hc, ZMod.natCast_self, ZMod.val_zero]
    rw [hval, ha_top]
    have harg : 2 * Real.pi * ((((l + 2 : ℕ) : ℝ) - b) / ((l : ℝ) + 3)) + 2 * Real.pi / ((l : ℝ) + 3) =
        2 * Real.pi * ((((0 : ℕ) : ℝ) - b) / ((l : ℝ) + 3)) + 2 * Real.pi := by
      push_cast; field_simp; ring
    rw [harg, Real.cos_add_two_pi]

lemma cos_zmod_sub_one (l : ℕ) (a : ZMod (l + 3)) (b : ℝ) :
    Real.cos (2 * Real.pi * ((((a - 1).val : ℝ) - b) / ((l : ℝ) + 3))) =
      Real.cos (2 * Real.pi * (((a.val : ℝ) - b) / ((l : ℝ) + 3)) - 2 * Real.pi / ((l : ℝ) + 3)) := by
  have h1 := cos_zmod_add_one l (a - 1) b
  rw [sub_add_cancel] at h1
  have h2 := cos_zmod_add_one l (a - 1) b
  rw [sub_add_cancel] at h2
  have harg : 2 * Real.pi * ((((a - 1).val : ℝ) - b) / ((l : ℝ) + 3)) =
      (2 * Real.pi * ((((a - 1).val : ℝ) - b) / ((l : ℝ) + 3)) + 2 * Real.pi / ((l : ℝ) + 3)) -
        2 * Real.pi / ((l : ℝ) + 3) := by ring
  have hR_pos : (0 : ℝ) < (l : ℝ) + 3 := by positivity
  by_cases ha0 : a.val = 0
  · have ha_eq : a = 0 := by
      have := ZMod.natCast_zmod_val a
      rw [ha0, Nat.cast_zero] at this; exact this.symm
    have hval : (a - 1).val = l + 2 := by
      rw [ha_eq, zero_sub]
      have hv1 : (1 : ZMod (l + 3)).val = 1 := ZMod.val_one'' (by omega)
      have h1ne : (1 : ZMod (l + 3)) ≠ 0 := fun h => by
        have := congr_arg ZMod.val h; rw [hv1, ZMod.val_zero] at this; omega
      rw [zmod_val_neg h1ne, hv1]; omega
    rw [hval, ha0]
    have hsub : 2 * Real.pi * ((((l + 2 : ℕ) : ℝ) - b) / ((l : ℝ) + 3)) =
        (2 * Real.pi * ((((0 : ℕ) : ℝ) - b) / ((l : ℝ) + 3)) - 2 * Real.pi / ((l : ℝ) + 3)) + 2 * Real.pi := by
      push_cast; field_simp; ring
    rw [hsub, Real.cos_add_two_pi]
  · have hpos : 1 ≤ a.val := by omega
    have hval : (a - 1).val = a.val - 1 := by
      have hlt : a.val - 1 < l + 3 := by have := a.val_lt; omega
      have hc : (((a.val - 1 : ℕ) : ZMod (l + 3))) = a - 1 := by
        rw [Nat.cast_sub hpos, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [← hc, ZMod.val_natCast_of_lt hlt]
    rw [hval, Nat.cast_sub hpos, Nat.cast_one]
    congr 1; field_simp; ring

lemma F_modes_swap_diff (l : ℕ) (σ : Equiv.Perm (Torus l)) (e : Torus l × Fin 3) :
    F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ =
      (2 / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) *
        ((Real.cos (2 * Real.pi * ((((edgeTip e.1 e.2 e.2).val : ℝ) - ((σ⁻¹ e.1 e.2).val : ℝ)) / ((l : ℝ) + 3))) -
          Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((σ⁻¹ e.1 e.2).val : ℝ)) / ((l : ℝ) + 3)))) +
         (Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((σ⁻¹ (edgeTip e.1 e.2) e.2).val : ℝ)) / ((l : ℝ) + 3))) -
          Real.cos (2 * Real.pi * ((((edgeTip e.1 e.2 e.2).val : ℝ) - ((σ⁻¹ (edgeTip e.1 e.2) e.2).val : ℝ)) / ((l : ℝ) + 3))))) := by
  let u := e.1
  let d := e.2
  let v := edgeTip u d
  have huv : u ≠ v := (edgeTip_ne_self l u d).symm
  let x1 := σ⁻¹ u
  let x2 := σ⁻¹ v
  have hx12 : x1 ≠ x2 := fun h => huv (by
    have := congr_arg σ h; simpa [x1, x2] using this)
  unfold F_modes
  rw [← sub_div, ← Finset.sum_sub_distrib]
  have houter : ∀ x : Torus l,
      (∑ i : Fin 3, 2 * Real.cos (2 * Real.pi * (((((permAct l).act (Equiv.swap u v) σ) x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3))) -
      (∑ i : Fin 3, 2 * Real.cos (2 * Real.pi * (((σ x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3))) =
      if x = x1 then
        2 * (Real.cos (2 * Real.pi * ((((v d).val : ℝ) - ((x1 d).val : ℝ)) / ((l : ℝ) + 3))) -
          Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((x1 d).val : ℝ)) / ((l : ℝ) + 3))))
      else if x = x2 then
        2 * (Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((x2 d).val : ℝ)) / ((l : ℝ) + 3))) -
          Real.cos (2 * Real.pi * ((((v d).val : ℝ) - ((x2 d).val : ℝ)) / ((l : ℝ) + 3))))
      else 0 := by
    intro x
    rw [← Finset.sum_sub_distrib]
    by_cases hx1 : x = x1
    · subst hx1
      simp only [ite_true]
      have hsx : σ x1 = u := σ.apply_symm_apply u
      have hact : ((permAct l).act (Equiv.swap u v) σ) x1 = v := by
        simp only [permAct, Equiv.trans_apply, hsx, Equiv.swap_apply_left]
      rw [Finset.sum_eq_single d]
      · rw [hsx, hact]; ring_nf
      · intro i _ hi
        rw [hsx, hact]
        have hvi : v i = u i := by simp [v, edgeTip, hi]
        rw [hvi, sub_self]
      · intro h; exact absurd (Finset.mem_univ d) h
    · rw [ite_eq_right_iff.mpr fun h => absurd h hx1]
      by_cases hx2 : x = x2
      · subst hx2
        simp only [ite_true]
        have hsx : σ x2 = v := σ.apply_symm_apply v
        have hact : ((permAct l).act (Equiv.swap u v) σ) x2 = u := by
          simp only [permAct, Equiv.trans_apply, hsx, Equiv.swap_apply_right]
        rw [Finset.sum_eq_single d]
        · rw [hsx, hact]; ring_nf
        · intro i _ hi
          rw [hsx, hact]
          have hvi : v i = u i := by simp [v, edgeTip, hi]
          rw [hvi, sub_self]
        · intro h; exact absurd (Finset.mem_univ d) h
      · rw [ite_eq_right_iff.mpr fun h => absurd h hx2]
        apply Finset.sum_eq_zero; intro i _
        have hne1 : σ x ≠ u := fun h => hx1 (by dsimp only [x1]; rw [← h]; exact (σ.symm_apply_apply x).symm)
        have hne2 : σ x ≠ v := fun h => hx2 (by dsimp only [x2]; rw [← h]; exact (σ.symm_apply_apply x).symm)
        have hact : ((permAct l).act (Equiv.swap u v) σ) x = σ x := by
          simp only [permAct, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        rw [hact, sub_self]
  have hsum_out : ∑ x : Torus l,
      ((∑ i : Fin 3, 2 * Real.cos (2 * Real.pi * (((((permAct l).act (Equiv.swap u v) σ) x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3))) -
       (∑ i : Fin 3, 2 * Real.cos (2 * Real.pi * (((σ x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)))) =
      2 * ((Real.cos (2 * Real.pi * ((((v d).val : ℝ) - ((x1 d).val : ℝ)) / ((l : ℝ) + 3))) -
          Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((x1 d).val : ℝ)) / ((l : ℝ) + 3)))) +
        (Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((x2 d).val : ℝ)) / ((l : ℝ) + 3))) -
          Real.cos (2 * Real.pi * ((((v d).val : ℝ) - ((x2 d).val : ℝ)) / ((l : ℝ) + 3))))) := by
    simp_rw [houter]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x1)]
    simp only [ite_true]
    have hrest : ∑ x ∈ Finset.univ.erase x1,
        (if x = x1 then
          2 * (Real.cos (2 * Real.pi * ((((v d).val : ℝ) - ((x1 d).val : ℝ)) / ((l : ℝ) + 3))) -
            Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((x1 d).val : ℝ)) / ((l : ℝ) + 3))))
        else if x = x2 then
          2 * (Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((x2 d).val : ℝ)) / ((l : ℝ) + 3))) -
            Real.cos (2 * Real.pi * ((((v d).val : ℝ) - ((x2 d).val : ℝ)) / ((l : ℝ) + 3))))
        else 0) =
        2 * (Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((x2 d).val : ℝ)) / ((l : ℝ) + 3))) -
          Real.cos (2 * Real.pi * ((((v d).val : ℝ) - ((x2 d).val : ℝ)) / ((l : ℝ) + 3)))) := by
      rw [Finset.sum_eq_single x2]
      · simp [hx12.symm]
      · intro x hx hne2
        have hne1 : x ≠ x1 := (Finset.mem_erase.mp hx).1
        simp [hne1, hne2]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hx12.symm, Finset.mem_univ x2⟩) h
    rw [hrest]; ring
  change (∑ x : Torus l,
      ((∑ i : Fin 3, 2 * Real.cos (2 * Real.pi * (((((permAct l).act (Equiv.swap u v) σ) x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3))) -
       (∑ i : Fin 3, 2 * Real.cos (2 * Real.pi * (((σ x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3))))) /
      Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) = _
  rw [hsum_out]; ring

lemma F_modes_step_bound (l : ℕ) (σ : Equiv.Perm (Torus l)) (e : Torus l × Fin 3) :
    |F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ| ≤
      8 * Real.pi / (((l : ℝ) + 3) * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) := by
  rw [F_modes_swap_diff]
  have htip : edgeTip e.1 e.2 e.2 = e.1 e.2 + 1 := by simp [edgeTip]
  rw [htip, cos_zmod_add_one, cos_zmod_add_one]
  have hcos_lip : ∀ θ δ : ℝ, |Real.cos (θ + δ) - Real.cos θ| ≤ |δ| := fun θ δ => by
    have h1 := Real.abs_cos_sub_cos_le (θ + δ) θ
    simpa [add_sub_cancel_left] using h1
  have h1 := hcos_lip (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((σ⁻¹ e.1 e.2).val : ℝ)) / ((l : ℝ) + 3)))
    (2 * Real.pi / ((l : ℝ) + 3))
  have h2 := hcos_lip (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((σ⁻¹ (edgeTip e.1 e.2) e.2).val : ℝ)) / ((l : ℝ) + 3)))
    (2 * Real.pi / ((l : ℝ) + 3))
  rw [abs_sub_comm] at h2
  have hδ_pos : 0 ≤ 2 * Real.pi / ((l : ℝ) + 3) := by positivity
  rw [abs_of_nonneg hδ_pos] at h1 h2
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ))]
  have htri := abs_add_le
    (Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((σ⁻¹ e.1 e.2).val : ℝ)) / ((l : ℝ) + 3)) + 2 * Real.pi / ((l : ℝ) + 3)) -
      Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((σ⁻¹ e.1 e.2).val : ℝ)) / ((l : ℝ) + 3))))
    (Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((σ⁻¹ (edgeTip e.1 e.2) e.2).val : ℝ)) / ((l : ℝ) + 3))) -
      Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((σ⁻¹ (edgeTip e.1 e.2) e.2).val : ℝ)) / ((l : ℝ) + 3)) + 2 * Real.pi / ((l : ℝ) + 3)))
  have hbd : 2 / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) *
      |(Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((σ⁻¹ e.1 e.2).val : ℝ)) / ((l : ℝ) + 3)) + 2 * Real.pi / ((l : ℝ) + 3)) -
        Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((σ⁻¹ e.1 e.2).val : ℝ)) / ((l : ℝ) + 3)))) +
       (Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((σ⁻¹ (edgeTip e.1 e.2) e.2).val : ℝ)) / ((l : ℝ) + 3))) -
        Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((σ⁻¹ (edgeTip e.1 e.2) e.2).val : ℝ)) / ((l : ℝ) + 3)) + 2 * Real.pi / ((l : ℝ) + 3)))| ≤
      2 / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) * (2 * Real.pi / ((l : ℝ) + 3) + 2 * Real.pi / ((l : ℝ) + 3)) :=
    mul_le_mul_of_nonneg_left (htri.trans (add_le_add h1 h2)) (by positivity)
  refine hbd.trans (le_of_eq ?_)
  have hR_ne : ((l : ℝ) + 3) ≠ 0 := by positivity
  have hs_ne : Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp; ring

lemma torusGen_F_modes (l : ℕ) :
    torusGen l (permAct l) (toE (F_modes l)) =
      (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) • toE (F_modes l) := by
  ext σ
  rw [torusGen_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, toE, WithLp.ofLp_toLp]
  have hneg : ∀ e : Torus l × Fin 3,
      F_modes l σ - F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) =
      -(F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ) := fun _ => by ring
  simp_rw [hneg, F_modes_swap_diff]
  rw [Fintype.sum_prod_type_right]
  have hpull : ∀ d : Fin 3,
      ∑ u : Torus l, -((2 / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) *
        ((Real.cos (2 * Real.pi * ((((edgeTip u d d).val : ℝ) - ((σ⁻¹ u d).val : ℝ)) / ((l : ℝ) + 3))) -
          Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((σ⁻¹ u d).val : ℝ)) / ((l : ℝ) + 3)))) +
         (Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((σ⁻¹ (edgeTip u d) d).val : ℝ)) / ((l : ℝ) + 3))) -
          Real.cos (2 * Real.pi * ((((edgeTip u d d).val : ℝ) - ((σ⁻¹ (edgeTip u d) d).val : ℝ)) / ((l : ℝ) + 3)))))) =
      (2 / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) *
        (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) *
          ∑ u : Torus l, Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((σ⁻¹ u d).val : ℝ)) / ((l : ℝ) + 3)))) := by
    intro d
    let δ : ℝ := 2 * Real.pi / ((l : ℝ) + 3)
    have hsplit : ∑ u : Torus l, -((2 / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) *
        ((Real.cos (2 * Real.pi * ((((edgeTip u d d).val : ℝ) - ((σ⁻¹ u d).val : ℝ)) / ((l : ℝ) + 3))) -
          Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((σ⁻¹ u d).val : ℝ)) / ((l : ℝ) + 3)))) +
         (Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((σ⁻¹ (edgeTip u d) d).val : ℝ)) / ((l : ℝ) + 3))) -
          Real.cos (2 * Real.pi * ((((edgeTip u d d).val : ℝ) - ((σ⁻¹ (edgeTip u d) d).val : ℝ)) / ((l : ℝ) + 3)))))) =
        (2 / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) *
          ((∑ u : Torus l, (Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((σ⁻¹ u d).val : ℝ)) / ((l : ℝ) + 3))) -
              Real.cos (2 * Real.pi * ((((edgeTip u d d).val : ℝ) - ((σ⁻¹ u d).val : ℝ)) / ((l : ℝ) + 3))))) +
           (∑ u : Torus l, (Real.cos (2 * Real.pi * ((((edgeTip u d d).val : ℝ) - ((σ⁻¹ (edgeTip u d) d).val : ℝ)) / ((l : ℝ) + 3))) -
              Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((σ⁻¹ (edgeTip u d) d).val : ℝ)) / ((l : ℝ) + 3)))))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _; ring
    rw [hsplit]; congr 1
    let shiftD : Equiv.Perm (Torus l) :=
      { toFun := fun u => edgeTip u d
        invFun := fun u i => if i = d then u d - 1 else u i
        left_inv := fun u => by funext i; by_cases hi : i = d <;> simp [edgeTip, hi]
        right_inv := fun u => by funext i; by_cases hi : i = d <;> simp [edgeTip, hi] }
    have hshift : ∑ u : Torus l,
        (Real.cos (2 * Real.pi * ((((edgeTip u d d).val : ℝ) - ((σ⁻¹ (edgeTip u d) d).val : ℝ)) / ((l : ℝ) + 3))) -
         Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((σ⁻¹ (edgeTip u d) d).val : ℝ)) / ((l : ℝ) + 3)))) =
        ∑ u : Torus l,
          (Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((σ⁻¹ u d).val : ℝ)) / ((l : ℝ) + 3))) -
           Real.cos (2 * Real.pi * ((((u d - 1).val : ℝ) - ((σ⁻¹ u d).val : ℝ)) / ((l : ℝ) + 3)))) := by
      refine Fintype.sum_equiv shiftD _ _ fun u => ?_
      have h1 : shiftD u = edgeTip u d := rfl
      have h2 : edgeTip u d d - 1 = u d := by simp [edgeTip]
      rw [h1, h2]
    rw [hshift, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    have htip : edgeTip u d d = u d + 1 := by simp [edgeTip]
    rw [htip, cos_zmod_add_one, cos_zmod_sub_one]
    set θ : ℝ := 2 * Real.pi * ((((u d).val : ℝ) - ((σ⁻¹ u d).val : ℝ)) / ((l : ℝ) + 3))
    rw [Real.cos_add, Real.cos_sub]
    ring
  simp_rw [hpull]
  have hsum_d : (1 / 2 : ℝ) * ∑ d : Fin 3,
      (2 / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) *
        (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) *
          ∑ u : Torus l, Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((σ⁻¹ u d).val : ℝ)) / ((l : ℝ) + 3)))) =
      (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) *
        ((∑ x : Torus l, ∑ d : Fin 3,
          2 * Real.cos (2 * Real.pi * (((σ x d).val : ℝ) - ((x d).val : ℝ)) / ((l : ℝ) + 3))) /
          Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) := by
    have hsub_u : ∀ d : Fin 3,
        ∑ u : Torus l, Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((σ⁻¹ u d).val : ℝ)) / ((l : ℝ) + 3))) =
        ∑ x : Torus l, Real.cos (2 * Real.pi * (((σ x d).val : ℝ) - ((x d).val : ℝ)) / ((l : ℝ) + 3)) := by
      intro d
      refine (Fintype.sum_equiv σ _ _ fun x => ?_).symm
      have hss : σ⁻¹ (σ x) = x := σ.symm_apply_apply x
      rw [hss]; congr 1; ring
    simp_rw [hsub_u]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have h2 : ∑ x : Torus l, ∑ d : Fin 3,
          2 * Real.cos (2 * Real.pi * (((σ x d).val : ℝ) - ((x d).val : ℝ)) / ((l : ℝ) + 3)) =
        2 * ∑ x : Torus l, ∑ d : Fin 3,
          Real.cos (2 * Real.pi * (((σ x d).val : ℝ) - ((x d).val : ℝ)) / ((l : ℝ) + 3)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
    rw [h2]; ring
  exact hsum_d

end SixModesBasics

section HeatKernelSymmetry

lemma netEdge_rev {l n : ℕ} (e : Fin n → Torus l × Fin 3) :
    netEdge (e ∘ Fin.rev) = (netEdge e)⁻¹ := by
  induction n with
  | zero =>
    simp [netEdge]
  | succ k ih =>
    unfold netEdge
    have hL : (List.finRange (k + 1)).foldl
        (fun (a : Equiv.Perm (Torus l)) i => a.trans (Equiv.swap ((e ∘ Fin.rev) i).1 (edgeTip ((e ∘ Fin.rev) i).1 ((e ∘ Fin.rev) i).2))) 1 =
        ((List.finRange k).foldl
          (fun (a : Equiv.Perm (Torus l)) i => a.trans (Equiv.swap ((e ∘ Fin.succ ∘ Fin.rev) i).1 (edgeTip ((e ∘ Fin.succ ∘ Fin.rev) i).1 ((e ∘ Fin.succ ∘ Fin.rev) i).2))) 1).trans
          (Equiv.swap (e 0).1 (edgeTip (e 0).1 (e 0).2)) := by
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_map]
      have h0 : Fin.rev (Fin.last k) = (0 : Fin (k + 1)) := by ext; simp
      have hcs : ∀ i : Fin k, Fin.rev i.castSucc = (Fin.rev i).succ := fun i => by
        ext; simp; omega
      simp only [Function.comp_apply, h0]
      congr 1
      have hfl : ∀ (L : List (Fin k)) (g : Equiv.Perm (Torus l)),
          L.foldl (fun a i => a.trans (Equiv.swap (e (Fin.rev i.castSucc)).1 (edgeTip (e (Fin.rev i.castSucc)).1 (e (Fin.rev i.castSucc)).2))) g =
          L.foldl (fun a i => a.trans (Equiv.swap (e (Fin.rev i).succ).1 (edgeTip (e (Fin.rev i).succ).1 (e (Fin.rev i).succ).2))) g := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons x xs ihL => intro g; simp only [List.foldl_cons, hcs x]; exact ihL _
      exact hfl (List.finRange k) 1
    have hR : (List.finRange (k + 1)).foldl
        (fun (a : Equiv.Perm (Torus l)) i => a.trans (Equiv.swap (e i).1 (edgeTip (e i).1 (e i).2))) 1 =
        (Equiv.swap (e 0).1 (edgeTip (e 0).1 (e 0).2)).trans
          ((List.finRange k).foldl
            (fun (a : Equiv.Perm (Torus l)) i => a.trans (Equiv.swap (e i.succ).1 (edgeTip (e i.succ).1 (e i.succ).2))) 1) := by
      rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
      have h1 : (1 : Equiv.Perm (Torus l)).trans (Equiv.swap (e 0).1 (edgeTip (e 0).1 (e 0).2)) =
          Equiv.swap (e 0).1 (edgeTip (e 0).1 (e 0).2) := Equiv.ext fun _ => rfl
      rw [h1]
      have hshift : ∀ (L : List (Fin k)) (g : Equiv.Perm (Torus l)),
          L.foldl (fun a i => a.trans (Equiv.swap (e i.succ).1 (edgeTip (e i.succ).1 (e i.succ).2))) g =
          g.trans (L.foldl (fun a i => a.trans (Equiv.swap (e i.succ).1 (edgeTip (e i.succ).1 (e i.succ).2))) 1) := by
        intro L
        induction L with
        | nil => intro g; exact Equiv.ext fun _ => rfl
        | cons x xs ihL =>
          intro g
          simp only [List.foldl_cons]
          rw [ihL (g.trans _), ihL ((1 : Equiv.Perm (Torus l)).trans _)]
          exact Equiv.ext fun _ => rfl
      exact hshift (List.finRange k) _
    rw [hL, hR]
    have hih := ih (e ∘ Fin.succ)
    unfold netEdge at hih
    have hcomp : (e ∘ Fin.succ) ∘ Fin.rev = e ∘ Fin.succ ∘ Fin.rev := rfl
    rw [hcomp] at hih
    rw [hih]
    refine Equiv.ext fun x => ?_
    change ((Equiv.swap (e 0).1 (edgeTip (e 0).1 (e 0).2)) ((netEdge (e ∘ Fin.succ))⁻¹ x)) =
      (((Equiv.swap (e 0).1 (edgeTip (e 0).1 (e 0).2)).trans (netEdge (e ∘ Fin.succ)))⁻¹ x)
    have hinv_trans : ∀ a b : Equiv.Perm (Torus l), (a.trans b)⁻¹ = b⁻¹.trans a⁻¹ :=
      fun a b => Equiv.ext fun _ => rfl
    rw [hinv_trans, Equiv.trans_apply, Equiv.swap_inv]

lemma pi_symm_inv (l : ℕ) (s : ℝ) (σ : Equiv.Perm (Torus l)) :
    (heatOp l (permAct l) s (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ⁻¹ =
      (heatOp l (permAct l) s (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ := by
  have hsym : ∀ τ : Equiv.Perm (Torus l),
      (heatOp l (permAct l) s (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp τ =
      (heatOp l (permAct l) s (deltaVec τ)).ofLp 1 := fun τ => by
    rw [← inner_deltaVec_left τ, ← inner_deltaVec_left 1, ← heatOp_isSymmetric, real_inner_comm]
  rw [hsym σ⁻¹, hsym σ]
  have hbg1 := heatOp_permAct_eq_bg l s (fun π => if π = σ⁻¹ then (1 : ℝ) else 0)
  have hbg2 := heatOp_permAct_eq_bg l s (fun π => if π = σ then (1 : ℝ) else 0)
  change (heatOp l (permAct l) s (toE fun π => if π = σ⁻¹ then (1 : ℝ) else 0)).ofLp 1 =
    (heatOp l (permAct l) s (toE fun π => if π = σ then (1 : ℝ) else 0)).ofLp 1
  rw [hbg1, hbg2]
  apply congr_arg (Real.exp (-3 * (((l + 3) ^ 3 : ℕ) : ℝ) * s / 2) * ·)
  apply tsum_congr; intro n
  apply congr_arg ((s / 2) ^ n / (n.factorial : ℝ) * ·)
  let revE : (Fin n → Torus l × Fin 3) ≃ (Fin n → Torus l × Fin 3) :=
    { toFun := fun e => e ∘ Fin.rev
      invFun := fun e => e ∘ Fin.rev
      left_inv := fun e => by funext i; simp
      right_inv := fun e => by funext i; simp }
  refine (Fintype.sum_equiv revE _ _ fun e => ?_).symm
  dsimp only [revE, Equiv.coe_fn_mk]
  rw [netEdge_rev]
  by_cases h : netEdge e = σ
  · simp [h]
  · have hne : (netEdge e)⁻¹ ≠ σ⁻¹ := fun hc => h (inv_injective hc)
    simp [h, hne]

lemma pi_nonneg (l : ℕ) {s : ℝ} (hs : 0 ≤ s) (σ : Equiv.Perm (Torus l)) :
    0 ≤ (heatOp l (permAct l) s (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ :=
  heatOp_nonneg l (permAct l) hs (fun τ => by simp only [deltaVec_apply]; split_ifs <;> norm_num) σ

lemma pi_sum_one (l : ℕ) (s : ℝ) :
    ∑ σ : Equiv.Perm (Torus l),
      (heatOp l (permAct l) s (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ = 1 := by
  rw [heatOp_sum_const, Finset.sum_eq_single (1 : Equiv.Perm (Torus l))]
  · simp [deltaVec_apply]
  · intro σ _ hne; simp [deltaVec_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

end HeatKernelSymmetry

section UniformPermMoments

lemma exists_perm_mapping (l k : ℕ) (x y : OmegaK l k) :
    ∃ ρ : Equiv.Perm (Torus l), ∀ i : Fin k, ρ (x.1 i) = y.1 i := by
  let Sx : Finset (Torus l) := Finset.univ.image x.1
  let Sy : Finset (Torus l) := Finset.univ.image y.1
  have hcard_eq : (Finset.univ \ Sx).card = (Finset.univ \ Sy).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.inter_univ,
      Finset.card_image_of_injective _ x.2, Finset.card_image_of_injective _ y.2]
  let eC : { u : Torus l // u ∈ Finset.univ \ Sx } ≃ { u : Torus l // u ∈ Finset.univ \ Sy } :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard_eq)
  let eSx : Fin k ≃ { u : Torus l // u ∈ Sx } :=
    Equiv.ofBijective (fun i : Fin k => (⟨x.1 i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ : { u // u ∈ Sx }))
      ⟨fun i j h => x.2 (congr_arg Subtype.val h), fun ⟨u, hu⟩ => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu
        exact ⟨i, Subtype.ext hi⟩⟩
  let eSy : Fin k ≃ { u : Torus l // u ∈ Sy } :=
    Equiv.ofBijective (fun i : Fin k => (⟨y.1 i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ : { u // u ∈ Sy }))
      ⟨fun i j h => y.2 (congr_arg Subtype.val h), fun ⟨u, hu⟩ => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu
        exact ⟨i, Subtype.ext hi⟩⟩
  let eS : { u : Torus l // u ∈ Sx } ≃ { u : Torus l // u ∈ Sy } := eSx.symm.trans eSy
  let toF : Torus l → Torus l := fun u =>
    if hu : u ∈ Sx then (eS ⟨u, hu⟩).1 else (eC ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩).1
  let invF : Torus l → Torus l := fun u =>
    if hu : u ∈ Sy then (eS.symm ⟨u, hu⟩).1 else (eC.symm ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩).1
  refine ⟨⟨toF, invF, ?_, ?_⟩, ?_⟩
  · intro u
    dsimp only [toF, invF]
    by_cases hu : u ∈ Sx
    · simp only [hu, ↓reduceDIte, (eS ⟨u, hu⟩).2]
      exact congr_arg Subtype.val (eS.symm_apply_apply ⟨u, hu⟩)
    · have hnot : (eC ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩).1 ∉ Sy :=
        (Finset.mem_sdiff.mp (eC ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩).2).2
      simp only [hu, hnot, ↓reduceDIte]
      exact congr_arg Subtype.val (eC.symm_apply_apply ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩)
  · intro u
    dsimp only [toF, invF]
    by_cases hu : u ∈ Sy
    · simp only [hu, ↓reduceDIte, (eS.symm ⟨u, hu⟩).2]
      exact congr_arg Subtype.val (eS.apply_symm_apply ⟨u, hu⟩)
    · have hnot : (eC.symm ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩).1 ∉ Sx :=
        (Finset.mem_sdiff.mp (eC.symm ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩).2).2
      simp only [hu, hnot, ↓reduceDIte]
      exact congr_arg Subtype.val (eC.apply_symm_apply ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩)
  · intro i
    have hi : x.1 i ∈ Sx := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    change toF (x.1 i) = y.1 i
    dsimp only [toF]
    simp only [hi, ↓reduceDIte, eS, Equiv.trans_apply]
    have hinv : eSx.symm ⟨x.1 i, hi⟩ = i := eSx.symm_apply_apply i
    rw [hinv]; rfl

lemma card_perm_torus_eq_fact (l : ℕ) :
    (Fintype.card (Equiv.Perm (Torus l)) : ℝ) = ((((l + 3) ^ 3).factorial : ℕ) : ℝ) := by
  rw [Fintype.card_perm]
  have hT : Fintype.card (Torus l) = (l + 3) ^ 3 := by simp [Torus]
  rw [hT]

lemma U_eval_omegaK_card (l k : ℕ) (x : OmegaK l k) (h : OmegaK l k → ℝ) :
    (∑ σ : Equiv.Perm (Torus l), h ⟨fun i => σ (x.1 i), σ.injective.comp x.2⟩) /
        (Fintype.card (Equiv.Perm (Torus l)) : ℝ) =
      (1 / (Fintype.card (OmegaK l k) : ℝ)) * ∑ y : OmegaK l k, h y := by
  let proj : Equiv.Perm (Torus l) → OmegaK l k := fun σ => ⟨fun i => σ (x.1 i), σ.injective.comp x.2⟩
  let fib (y : OmegaK l k) : Finset (Equiv.Perm (Torus l)) :=
    Finset.univ.filter fun σ => proj σ = y
  have hfib_eq : ∀ y : OmegaK l k, (fib y).card = (fib x).card := by
    intro y
    obtain ⟨ρ, hρ⟩ := exists_perm_mapping l k x y
    refine Finset.card_bij (fun σ _ => σ.trans ρ⁻¹) ?_ ?_ ?_
    · intro σ hσ
      have hpy : proj σ = y := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (funext fun i => ?_)⟩
      have h1 : σ (x.1 i) = y.1 i := congr_fun (congr_arg Subtype.val hpy) i
      change ρ⁻¹ (σ (x.1 i)) = x.1 i
      have hri : ρ⁻¹ (ρ (x.1 i)) = x.1 i := ρ.symm_apply_apply (x.1 i)
      rw [h1, ← hρ i, hri]
    · intro σ₁ _ σ₂ _ heq
      refine Equiv.ext fun u => ?_
      have := congr_arg (fun τ : Equiv.Perm (Torus l) => ρ (τ u)) heq
      simpa [Equiv.trans_apply] using this
    · intro τ hτ
      refine ⟨τ.trans ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (funext fun i => ?_)⟩, ?_⟩
      · have h1 : τ (x.1 i) = x.1 i := congr_fun (congr_arg Subtype.val (Finset.mem_filter.mp hτ).2) i
        change ρ (τ (x.1 i)) = y.1 i
        rw [h1, hρ i]
      · refine Equiv.ext fun u => ?_; simp [Equiv.trans_apply]
  have hcard_perm : (Fintype.card (Equiv.Perm (Torus l)) : ℝ) = (Fintype.card (OmegaK l k) : ℝ) * ((fib x).card : ℝ) := by
    have hsum_card : ∑ y : OmegaK l k, (fib y).card = Fintype.card (Equiv.Perm (Torus l)) := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := proj) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa [fib] using h1.symm
    simp_rw [hfib_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_card
    exact_mod_cast hsum_card.symm
  have hfib_pos : 0 < (fib x).card := Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext rfl⟩⟩
  have hcard_pos : 0 < Fintype.card (OmegaK l k) := Fintype.card_pos_iff.mpr ⟨x⟩
  have hsum_eq : ∑ σ : Equiv.Perm (Torus l), h (proj σ) =
      ((fib x).card : ℝ) * ∑ y : OmegaK l k, h y := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := proj)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    have hconst : ∀ σ ∈ fib y, h (proj σ) = h y := fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
    change ∑ σ ∈ fib y, h (proj σ) = ((fib x).card : ℝ) * h y
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_eq y]
  rw [hsum_eq, hcard_perm]
  have hfp : ((fib x).card : ℝ) ≠ 0 := by exact_mod_cast hfib_pos.ne'
  have hcp : (Fintype.card (OmegaK l k) : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  field_simp

lemma U_eval_omegaK (l k : ℕ) (x : OmegaK l k) (h : OmegaK l k → ℝ) :
    (∑ σ : Equiv.Perm (Torus l), h ⟨fun i => σ (x.1 i), σ.injective.comp x.2⟩) /
        ((((l + 3) ^ 3).factorial : ℕ) : ℝ) =
      (1 / (Fintype.card (OmegaK l k) : ℝ)) * ∑ y : OmegaK l k, h y := by
  rw [← card_perm_torus_eq_fact l]
  exact U_eval_omegaK_card l k x h

lemma card_omegaK_eq_descFactorial (l k : ℕ) :
    Fintype.card (OmegaK l k) = ((l + 3) ^ 3).descFactorial k := by
  have h1 : Fintype.card (OmegaK l k) = Fintype.card (Fin k ↪ Torus l) := by
    refine Fintype.card_congr
      { toFun := fun y => ⟨y.1, y.2⟩
        invFun := fun e => ⟨e.1, e.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Fintype.card_embedding_eq, Fintype.card_fin]
  have hT : Fintype.card (Torus l) = (l + 3) ^ 3 := by simp [Torus]
  rw [hT]

lemma U_cov_two_point_disjoint (l : ℕ) (x₁ x₂ : OmegaK l 2)
    (hdisj : ∀ i j : Fin 2, x₁.1 i ≠ x₂.1 j)
    (h₁ h₂ : OmegaK l 2 → ℝ) {M : ℝ} (hb1 : ∀ y, |h₁ y| ≤ M) (hb2 : ∀ y, |h₂ y| ≤ M) :
    let N : ℕ := (l + 3) ^ 3
    let E1 : ℝ := (∑ σ : Equiv.Perm (Torus l), h₁ ⟨fun i => σ (x₁.1 i), σ.injective.comp x₁.2⟩) / (N.factorial : ℝ)
    let E2 : ℝ := (∑ σ : Equiv.Perm (Torus l), h₂ ⟨fun i => σ (x₂.1 i), σ.injective.comp x₂.2⟩) / (N.factorial : ℝ)
    let E12 : ℝ := (∑ σ : Equiv.Perm (Torus l),
      h₁ ⟨fun i => σ (x₁.1 i), σ.injective.comp x₁.2⟩ *
      h₂ ⟨fun i => σ (x₂.1 i), σ.injective.comp x₂.2⟩) / (N.factorial : ℝ)
    |E12 - E1 * E2| ≤ 10 * M ^ 2 / (N : ℝ) := by
  intro N E1 E2 E12
  have hM_nn : 0 ≤ M := (abs_nonneg (h₁ x₁)).trans (hb1 x₁)
  let x12_fn : Fin 4 → Torus l := fun r =>
    if h : r.1 < 2 then x₁.1 ⟨r.1, h⟩ else x₂.1 ⟨r.1 - 2, by omega⟩
  have hx12_inj : Function.Injective x12_fn := by
    intro a b hab
    dsimp only [x12_fn] at hab
    split_ifs at hab with ha hb hb
    · have := x₁.2 hab; ext; exact congr_arg (Fin.val : Fin 2 → ℕ) this
    · exact absurd hab (hdisj _ _)
    · exact absurd hab.symm (hdisj _ _)
    · have := x₂.2 hab; ext; have hv := congr_arg (Fin.val : Fin 2 → ℕ) this; dsimp at hv; omega
  let x12 : OmegaK l 4 := ⟨x12_fn, hx12_inj⟩
  let split1 (y : OmegaK l 4) : OmegaK l 2 :=
    ⟨fun i => y.1 ⟨i.1, by omega⟩, fun a b h => by have := y.2 h; ext; exact congr_arg (Fin.val : Fin 4 → ℕ) this⟩
  let split2 (y : OmegaK l 4) : OmegaK l 2 :=
    ⟨fun i => y.1 ⟨i.1 + 2, by omega⟩, fun a b h => by
      have := y.2 h; ext; have hv := congr_arg (Fin.val : Fin 4 → ℕ) this; dsimp at hv; omega⟩
  have hE1 : E1 = (1 / (Fintype.card (OmegaK l 2) : ℝ)) * ∑ y : OmegaK l 2, h₁ y := by
    dsimp only [E1, N]; rw [← card_perm_torus_eq_fact l]; exact U_eval_omegaK_card l 2 x₁ h₁
  have hE2 : E2 = (1 / (Fintype.card (OmegaK l 2) : ℝ)) * ∑ y : OmegaK l 2, h₂ y := by
    dsimp only [E2, N]; rw [← card_perm_torus_eq_fact l]; exact U_eval_omegaK_card l 2 x₂ h₂
  have hE12 : E12 = (1 / (Fintype.card (OmegaK l 4) : ℝ)) * ∑ y : OmegaK l 4, h₁ (split1 y) * h₂ (split2 y) := by
    have heq := U_eval_omegaK_card l 4 x12 (fun y => h₁ (split1 y) * h₂ (split2 y))
    have hsum_eq : ∑ σ : Equiv.Perm (Torus l),
          h₁ ⟨fun i => σ (x₁.1 i), σ.injective.comp x₁.2⟩ *
          h₂ ⟨fun i => σ (x₂.1 i), σ.injective.comp x₂.2⟩ =
        ∑ σ : Equiv.Perm (Torus l),
          h₁ (split1 ⟨fun i => σ (x12.1 i), σ.injective.comp x12.2⟩) *
          h₂ (split2 ⟨fun i => σ (x12.1 i), σ.injective.comp x12.2⟩) := by
      apply Finset.sum_congr rfl; intro σ _
      have hs1 : (⟨fun i => σ (x₁.1 i), σ.injective.comp x₁.2⟩ : OmegaK l 2) =
          split1 ⟨fun i => σ (x12.1 i), σ.injective.comp x12.2⟩ := by
        apply Subtype.ext; funext i; have hi : i.1 < 2 := i.2; simp only [split1, x12, x12_fn, hi, ↓reduceDIte]
      have hs2 : (⟨fun i => σ (x₂.1 i), σ.injective.comp x₂.2⟩ : OmegaK l 2) =
          split2 ⟨fun i => σ (x12.1 i), σ.injective.comp x12.2⟩ := by
        apply Subtype.ext; funext i
        have hnot : ¬ (i.1 + 2 < 2) := by omega
        have hsub : i.1 + 2 - 2 = i.1 := by omega
        simp only [split2, x12, x12_fn, hnot, ↓reduceDIte, hsub]
      rw [hs1, hs2]
    dsimp only [E12, N]
    rw [← card_perm_torus_eq_fact l, hsum_eq]
    exact heq
  let D4 : Finset (OmegaK l 2 × OmegaK l 2) :=
    Finset.univ.filter fun p => ∀ i j : Fin 2, p.1.1 i ≠ p.2.1 j
  have hbij4_gen : ∀ g : OmegaK l 2 × OmegaK l 2 → ℝ,
      ∑ y : OmegaK l 4, g (split1 y, split2 y) = ∑ p ∈ D4, g p := by
    intro g
    refine Finset.sum_bij (fun y _ => (split1 y, split2 y)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j h => ?_⟩
      have hv := congr_arg (Fin.val : Fin 4 → ℕ) (y.2 h); dsimp at hv; omega
    · intro y₁ _ y₂ _ h
      have h1 := congr_arg Prod.fst h
      have h2 := congr_arg Prod.snd h
      apply Subtype.ext; funext r
      by_cases hr : r.1 < 2
      · simpa [split1] using congr_fun (congr_arg Subtype.val h1) ⟨r.1, hr⟩
      · have hadd : r.1 - 2 + 2 = r.1 := by omega
        simpa [split2, hadd] using congr_fun (congr_arg Subtype.val h2) ⟨r.1 - 2, by omega⟩
    · intro p hp
      have hpd := (Finset.mem_filter.mp hp).2
      let fn : Fin 4 → Torus l := fun r =>
        if h : r.1 < 2 then p.1.1 ⟨r.1, h⟩ else p.2.1 ⟨r.1 - 2, by omega⟩
      have hinj : Function.Injective fn := by
        intro a b hab; dsimp only [fn] at hab
        split_ifs at hab with ha hb hb
        · have := p.1.2 hab; ext; exact congr_arg (Fin.val : Fin 2 → ℕ) this
        · exact absurd hab (hpd _ _)
        · exact absurd hab.symm (hpd _ _)
        · have := p.2.2 hab; ext; have hv := congr_arg (Fin.val : Fin 2 → ℕ) this; dsimp at hv; omega
      refine ⟨⟨fn, hinj⟩, Finset.mem_univ _, Prod.ext ?_ ?_⟩
      · apply Subtype.ext; funext i; have hi : i.1 < 2 := i.2; simp only [split1, fn, hi, ↓reduceDIte]
      · apply Subtype.ext; funext i
        have hnot : ¬ (i.1 + 2 < 2) := by omega
        have hsub : i.1 + 2 - 2 = i.1 := by omega
        simp only [split2, fn, hnot, ↓reduceDIte, hsub]
  have hbij4 : ∑ y : OmegaK l 4, h₁ (split1 y) * h₂ (split2 y) = ∑ p ∈ D4, h₁ p.1 * h₂ p.2 :=
    hbij4_gen (fun p => h₁ p.1 * h₂ p.2)
  have hD4_card : D4.card = Fintype.card (OmegaK l 4) := by
    have hc := hbij4_gen (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hc
    exact_mod_cast hc.symm
  have hN27 : 27 ≤ N := by
    dsimp only [N]
    have : 3 ≤ l + 3 := by omega
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ (l + 3) ^ 3 := Nat.pow_le_pow_left this 3
  have hc2 : (Fintype.card (OmegaK l 2) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    rw [card_omegaK_eq_descFactorial]
    have hdf : N.descFactorial 2 = N * (N - 1) := by simp [Nat.descFactorial_succ]; ring
    change ((N.descFactorial 2 : ℕ) : ℝ) = _
    rw [hdf, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hc4 : (Fintype.card (OmegaK l 4) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) := by
    rw [card_omegaK_eq_descFactorial]
    have hdf : N.descFactorial 4 = N * (N - 1) * (N - 2) * (N - 3) := by
      simp [Nat.descFactorial_succ]; ring
    change ((N.descFactorial 4 : ℕ) : ℝ) = _
    rw [hdf, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have hNR27 : (27 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN27
  have hN1_p : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hN2_p : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hN3_p : (0 : ℝ) < (N : ℝ) - 3 := by linarith
  have hc2_pos : (0 : ℝ) < (Fintype.card (OmegaK l 2) : ℝ) := by rw [hc2]; positivity
  have hc4_pos : (0 : ℝ) < (Fintype.card (OmegaK l 4) : ℝ) := by rw [hc4]; positivity
  have hprod_sum : E1 * E2 = (1 / ((Fintype.card (OmegaK l 2) : ℝ) ^ 2)) *
      ∑ p : OmegaK l 2 × OmegaK l 2, h₁ p.1 * h₂ p.2 := by
    rw [hE1, hE2, Fintype.sum_prod_type]
    have hmul : ((1 / (Fintype.card (OmegaK l 2) : ℝ)) * ∑ y : OmegaK l 2, h₁ y) *
        ((1 / (Fintype.card (OmegaK l 2) : ℝ)) * ∑ y : OmegaK l 2, h₂ y) =
        (1 / ((Fintype.card (OmegaK l 2) : ℝ) ^ 2)) * ((∑ y : OmegaK l 2, h₁ y) * ∑ y : OmegaK l 2, h₂ y) := by ring
    rw [hmul, Finset.sum_mul_sum]
  have hsplit_all : ∑ p : OmegaK l 2 × OmegaK l 2, h₁ p.1 * h₂ p.2 =
      (∑ p ∈ D4, h₁ p.1 * h₂ p.2) + ∑ p ∈ Finset.univ \ D4, h₁ p.1 * h₂ p.2 := by
    have hd : Disjoint D4 (Finset.univ \ D4) := Finset.disjoint_sdiff
    have hu : D4 ∪ (Finset.univ \ D4) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    conv_lhs => rw [← hu]
    exact Finset.sum_union hd
  have hdiff_eq : E12 - E1 * E2 =
      (1 / (Fintype.card (OmegaK l 4) : ℝ) - 1 / ((Fintype.card (OmegaK l 2) : ℝ) ^ 2)) *
        (∑ p ∈ D4, h₁ p.1 * h₂ p.2) -
      (1 / ((Fintype.card (OmegaK l 2) : ℝ) ^ 2)) *
        (∑ p ∈ Finset.univ \ D4, h₁ p.1 * h₂ p.2) := by
    rw [hE12, hbij4, hprod_sum, hsplit_all]; ring
  have hterm_bd : ∀ p : OmegaK l 2 × OmegaK l 2, |h₁ p.1 * h₂ p.2| ≤ M ^ 2 := fun p => by
    rw [abs_mul, sq]; exact mul_le_mul (hb1 p.1) (hb2 p.2) (abs_nonneg _) hM_nn
  have hsum_D4 : |∑ p ∈ D4, h₁ p.1 * h₂ p.2| ≤ (Fintype.card (OmegaK l 4) : ℝ) * M ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 := Finset.sum_le_sum fun p (_ : p ∈ D4) => hterm_bd p
    rw [Finset.sum_const, nsmul_eq_mul, hD4_card] at h1; exact h1
  have hcompl_card : ((Finset.univ \ D4).card : ℝ) =
      (Fintype.card (OmegaK l 2) : ℝ) ^ 2 - (Fintype.card (OmegaK l 4) : ℝ) := by
    have hle : D4.card ≤ (Finset.univ : Finset (OmegaK l 2 × OmegaK l 2)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_sdiff, Finset.inter_univ, Nat.cast_sub hle, Finset.card_univ,
      Fintype.card_prod, Nat.cast_mul, ← sq, hD4_card]
  have hsum_compl : |∑ p ∈ Finset.univ \ D4, h₁ p.1 * h₂ p.2| ≤
      ((Fintype.card (OmegaK l 2) : ℝ) ^ 2 - (Fintype.card (OmegaK l 4) : ℝ)) * M ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ \ D4) => hterm_bd p
    rw [Finset.sum_const, nsmul_eq_mul, hcompl_card] at h1; exact h1
  have hcoef_nn : 0 ≤ 1 / (Fintype.card (OmegaK l 4) : ℝ) - 1 / ((Fintype.card (OmegaK l 2) : ℝ) ^ 2) := by
    have hc4_le : (Fintype.card (OmegaK l 4) : ℝ) ≤ (Fintype.card (OmegaK l 2) : ℝ) ^ 2 := by
      have h1 : ((N : ℝ) - 2) * ((N : ℝ) - 3) ≤ (N : ℝ) * ((N : ℝ) - 1) := by nlinarith only [hNR27]
      have hnn : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) := by nlinarith only [hNR27]
      rw [hc4, hc2, sq]
      calc (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)
          = ((N : ℝ) * ((N : ℝ) - 1)) * (((N : ℝ) - 2) * ((N : ℝ) - 3)) := by ring
        _ ≤ ((N : ℝ) * ((N : ℝ) - 1)) * ((N : ℝ) * ((N : ℝ) - 1)) := mul_le_mul_of_nonneg_left h1 hnn
    have := one_div_le_one_div_of_le hc4_pos hc4_le
    linarith only [this]
  rw [hdiff_eq]
  have htri := abs_sub
    ((1 / (Fintype.card (OmegaK l 4) : ℝ) - 1 / ((Fintype.card (OmegaK l 2) : ℝ) ^ 2)) * ∑ p ∈ D4, h₁ p.1 * h₂ p.2)
    ((1 / ((Fintype.card (OmegaK l 2) : ℝ) ^ 2)) * ∑ p ∈ Finset.univ \ D4, h₁ p.1 * h₂ p.2)
  rw [abs_mul, abs_mul, abs_of_nonneg hcoef_nn,
    abs_of_nonneg (show (0 : ℝ) ≤ 1 / ((Fintype.card (OmegaK l 2) : ℝ) ^ 2) by positivity)] at htri
  have h1 := add_le_add
    (mul_le_mul_of_nonneg_left hsum_D4 hcoef_nn)
    (mul_le_mul_of_nonneg_left hsum_compl (by positivity : (0 : ℝ) ≤ 1 / ((Fintype.card (OmegaK l 2) : ℝ) ^ 2)))
  have hcombine : (1 / (Fintype.card (OmegaK l 4) : ℝ) - 1 / ((Fintype.card (OmegaK l 2) : ℝ) ^ 2)) *
        ((Fintype.card (OmegaK l 4) : ℝ) * M ^ 2) +
      1 / ((Fintype.card (OmegaK l 2) : ℝ) ^ 2) *
        (((Fintype.card (OmegaK l 2) : ℝ) ^ 2 - (Fintype.card (OmegaK l 4) : ℝ)) * M ^ 2) =
      2 * (1 - (Fintype.card (OmegaK l 4) : ℝ) / ((Fintype.card (OmegaK l 2) : ℝ) ^ 2)) * M ^ 2 := by
    have hc4_ne : (Fintype.card (OmegaK l 4) : ℝ) ≠ 0 := hc4_pos.ne'
    have hc2_ne : (Fintype.card (OmegaK l 2) : ℝ) ≠ 0 := hc2_pos.ne'
    field_simp; ring
  refine (htri.trans h1).trans (le_trans (le_of_eq hcombine) ?_)
  have hratio : 2 * (1 - (Fintype.card (OmegaK l 4) : ℝ) / ((Fintype.card (OmegaK l 2) : ℝ) ^ 2)) ≤ 10 / (N : ℝ) := by
    rw [hc4, hc2]
    have hN_ne : (N : ℝ) ≠ 0 := by linarith only [hNR27]
    have hN1_ne : (N : ℝ) - 1 ≠ 0 := by linarith only [hNR27]
    have hdiff_r : 2 * (1 - (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) /
        (((N : ℝ) * ((N : ℝ) - 1)) ^ 2)) = (8 * (N : ℝ) - 12) / ((N : ℝ) * ((N : ℝ) - 1)) := by
      field_simp; ring
    rw [hdiff_r, div_le_div_iff₀ (by nlinarith only [hNR27]) (by linarith only [hNR27])]
    nlinarith only [hNR27]
  have hmul := mul_le_mul_of_nonneg_right hratio (sq_nonneg M)
  refine hmul.trans (le_of_eq (by ring))

private noncomputable def mode6 (l : ℕ) (b : Fin 6) (u : Torus l) : ℝ :=
  if h : b.1 < 3 then
    Real.sqrt 2 * Real.cos (2 * Real.pi * ((u ⟨b.1, h⟩).val : ℝ) / ((l : ℝ) + 3))
  else
    Real.sqrt 2 * Real.sin (2 * Real.pi * ((u ⟨b.1 - 3, by omega⟩).val : ℝ) / ((l : ℝ) + 3))

private lemma mode6_sum_zero (l : ℕ) (b : Fin 6) :
    ∑ u : Torus l, mode6 l b u = 0 := by
  have h1D : ∀ d : Fin 3,
      ∑ x : ZMod (l + 3), Real.cos (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3)) = 0 ∧
      ∑ x : ZMod (l + 3), Real.sin (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3)) = 0 := by
    intro d
    have horth := zmodChar_sum_orth l 1 0
    have h1ne : (1 : ZMod (l + 3)) ≠ 0 := fun h => by
      have := congr_arg ZMod.val h
      rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
    rw [ite_eq_right_iff.mpr fun h => absurd h h1ne] at horth
    have hterm : ∀ x : ZMod (l + 3),
        zmodChar (l + 3) 1 x * starRingEnd ℂ (zmodChar (l + 3) 0 x) =
        Complex.cos ((2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3) : ℝ) : ℂ) +
        Complex.sin ((2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3) : ℝ) : ℂ) * Complex.I := by
      intro x
      rw [zmodChar_zero_left, map_one, mul_one]
      unfold zmodChar
      rw [ZMod.val_one'' (by omega)]
      have harg : 2 * ↑Real.pi * Complex.I * ((((1 : ℕ) : ℝ) : ℂ) * ((x.val : ℝ) : ℂ)) / (((l + 3 : ℕ) : ℝ) : ℂ) =
          (((2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I]
    simp_rw [hterm] at horth
    constructor
    · have hre := congr_arg Complex.re horth
      rw [Complex.re_sum, Complex.zero_re] at hre
      rw [← hre]; apply Finset.sum_congr rfl; intro x _
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
    · have him := congr_arg Complex.im horth
      rw [Complex.im_sum, Complex.zero_im] at him
      rw [← him]; apply Finset.sum_congr rfl; intro x _
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  have hcoord_sum : ∀ (d : Fin 3) (g : ZMod (l + 3) → ℝ),
      (∑ x : ZMod (l + 3), g x = 0) → ∑ u : Torus l, g (u d) = 0 := by
    intro d g hg
    have hprod : ∑ u : Torus l, g (u d) =
        (∑ u : Torus l, ∏ i : Fin 3, if i = d then g (u i) else 1) := by
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.prod_eq_single d]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ d) h
    rw [hprod]
    have hps : (∑ u : Torus l, ∏ i : Fin 3, if i = d then g (u i) else 1) =
        ∏ i : Fin 3, ∑ x : ZMod (l + 3), if i = d then g x else 1 := by
      convert (Fintype.prod_sum (fun (i : Fin 3) (x : ZMod (l + 3)) => if i = d then g x else 1)).symm
    rw [hps]
    exact Finset.prod_eq_zero (Finset.mem_univ d) (by simp [hg])
  unfold mode6
  split_ifs with h
  · rw [← Finset.mul_sum, hcoord_sum ⟨b.1, h⟩ _ (h1D ⟨b.1, h⟩).1, mul_zero]
  · rw [← Finset.mul_sum, hcoord_sum ⟨b.1 - 3, by omega⟩ _ (h1D ⟨b.1 - 3, by omega⟩).2, mul_zero]

private lemma mode6_inner (l : ℕ) (b₁ b₂ : Fin 6) :
    ∑ u : Torus l, mode6 l b₁ u * mode6 l b₂ u =
      if b₁ = b₂ then (((l + 3) ^ 3 : ℕ) : ℝ) else 0 := by
  have h2_ne : (2 : ZMod (l + 3)) ≠ 0 := fun h => by
    have := congr_arg ZMod.val h
    have hv2 : (2 : ZMod (l + 3)).val = 2 := ZMod.val_natCast_of_lt (show 2 < l + 3 by omega)
    rw [hv2, ZMod.val_zero] at this; omega
  have h2_orth : ∑ x : ZMod (l + 3), Real.cos (2 * (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))) = 0 ∧
      ∑ x : ZMod (l + 3), Real.sin (2 * (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))) = 0 := by
    have horth := zmodChar_sum_orth l 2 0
    rw [ite_eq_right_iff.mpr fun h => absurd h h2_ne] at horth
    have hterm : ∀ x : ZMod (l + 3),
        zmodChar (l + 3) 2 x * starRingEnd ℂ (zmodChar (l + 3) 0 x) =
        Complex.cos ((2 * (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3)) : ℝ) : ℂ) +
        Complex.sin ((2 * (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3)) : ℝ) : ℂ) * Complex.I := by
      intro x
      rw [zmodChar_zero_left, map_one, mul_one]
      unfold zmodChar
      have hv2 : (2 : ZMod (l + 3)).val = 2 := ZMod.val_natCast_of_lt (show 2 < l + 3 by omega)
      rw [hv2]
      have harg : 2 * ↑Real.pi * Complex.I * ((((2 : ℕ) : ℝ) : ℂ) * ((x.val : ℝ) : ℂ)) / (((l + 3 : ℕ) : ℝ) : ℂ) =
          (((2 * (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3)) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I]
    simp_rw [hterm] at horth
    constructor
    · have hre := congr_arg Complex.re horth
      rw [Complex.re_sum, Complex.zero_re] at hre
      rw [← hre]; apply Finset.sum_congr rfl; intro x _
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
    · have him := congr_arg Complex.im horth
      rw [Complex.im_sum, Complex.zero_im] at him
      rw [← him]; apply Finset.sum_congr rfl; intro x _
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  have h1D_cc : ∑ x : ZMod (l + 3), (Real.sqrt 2 * Real.cos (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))) ^ 2 = (l : ℝ) + 3 := by
    have hrew : ∀ x : ZMod (l + 3),
        (Real.sqrt 2 * Real.cos (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))) ^ 2 =
        1 + Real.cos (2 * (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))) := fun x => by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.cos_two_mul]; ring
    simp_rw [hrew, Finset.sum_add_distrib, h2_orth.1, add_zero, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]; push_cast; rfl
  have h1D_ss : ∑ x : ZMod (l + 3), (Real.sqrt 2 * Real.sin (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))) ^ 2 = (l : ℝ) + 3 := by
    have hrew : ∀ x : ZMod (l + 3),
        (Real.sqrt 2 * Real.sin (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))) ^ 2 =
        1 - Real.cos (2 * (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))) := fun x => by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))]
    simp_rw [hrew, Finset.sum_sub_distrib, h2_orth.1, sub_zero, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]; push_cast; rfl
  have h1D_cs : ∑ x : ZMod (l + 3),
      (Real.sqrt 2 * Real.cos (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))) *
      (Real.sqrt 2 * Real.sin (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))) = 0 := by
    have hrew : ∀ x : ZMod (l + 3),
        (Real.sqrt 2 * Real.cos (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))) *
        (Real.sqrt 2 * Real.sin (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))) =
        Real.sin (2 * (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))) := fun x => by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc (Real.sqrt 2 * Real.cos (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))) *
            (Real.sqrt 2 * Real.sin (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3)))
          = (Real.sqrt 2 * Real.sqrt 2) *
            (Real.sin (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3)) *
             Real.cos (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))) := by ring
        _ = Real.sin (2 * (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))) := by
            rw [h2, Real.sin_two_mul]; ring
    simp_rw [hrew]; exact h2_orth.2
  have h1D_0 : ∑ x : ZMod (l + 3), Real.sqrt 2 * Real.cos (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3)) = 0 ∧
      ∑ x : ZMod (l + 3), Real.sqrt 2 * Real.sin (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3)) = 0 := by
    have h1 := mode6_sum_zero l ⟨0, by omega⟩
    have h2 := mode6_sum_zero l ⟨3, by omega⟩
    have hfac : ∀ g : ZMod (l + 3) → ℝ,
        ∑ u : Torus l, g (u 0) = (((l + 3) ^ 2 : ℕ) : ℝ) * ∑ x : ZMod (l + 3), g x := by
      intro g
      have hprod : ∑ u : Torus l, g (u 0) =
          ∑ u : Torus l, ∏ i : Fin 3, if i = 0 then g (u i) else 1 := by
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.prod_eq_single 0]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ (0 : Fin 3)) h
      rw [hprod]
      have hps : (∑ u : Torus l, ∏ i : Fin 3, if i = 0 then g (u i) else 1) =
          ∏ i : Fin 3, ∑ x : ZMod (l + 3), if i = 0 then g x else 1 := by
        convert (Fintype.prod_sum (fun (i : Fin 3) (x : ZMod (l + 3)) => if i = 0 then g x else 1)).symm
      rw [hps, Fin.prod_univ_three]
      simp only [ite_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ite_false,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      push_cast; ring
    have hpos : (((l + 3) ^ 2 : ℕ) : ℝ) ≠ 0 := by positivity
    constructor
    · simp only [mode6, show (0 : ℕ) < 3 by omega, ↓reduceDIte] at h1
      have h1' : ∑ u : Torus l, Real.sqrt 2 * Real.cos (2 * Real.pi * ((u 0).val : ℝ) / ((l : ℝ) + 3)) = 0 := h1
      rw [hfac (fun x => Real.sqrt 2 * Real.cos (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3)))] at h1'
      exact (mul_eq_zero.mp h1').resolve_left hpos
    · simp only [mode6, show ¬ (3 : ℕ) < 3 by omega, ↓reduceDIte] at h2
      have h2' : ∑ u : Torus l, Real.sqrt 2 * Real.sin (2 * Real.pi * ((u 0).val : ℝ) / ((l : ℝ) + 3)) = 0 := h2
      rw [hfac (fun x => Real.sqrt 2 * Real.sin (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3)))] at h2'
      exact (mul_eq_zero.mp h2').resolve_left hpos
  let dOf (b : Fin 6) : Fin 3 := if h : b.1 < 3 then ⟨b.1, h⟩ else ⟨b.1 - 3, by omega⟩
  let gOf (b : Fin 6) : ZMod (l + 3) → ℝ := fun x =>
    if b.1 < 3 then Real.sqrt 2 * Real.cos (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))
    else Real.sqrt 2 * Real.sin (2 * Real.pi * (x.val : ℝ) / ((l : ℝ) + 3))
  have hmode_eq : ∀ b u, mode6 l b u = gOf b (u (dOf b)) := fun b u => by
    unfold mode6 gOf dOf; split_ifs <;> rfl
  simp_rw [hmode_eq]
  by_cases hd : dOf b₁ = dOf b₂
  · rw [← hd]
    have hprod : ∑ u : Torus l, gOf b₁ (u (dOf b₁)) * gOf b₂ (u (dOf b₁)) =
        ∏ i : Fin 3, ∑ x : ZMod (l + 3), if i = dOf b₁ then gOf b₁ x * gOf b₂ x else 1 := by
      have h1 : ∀ u : Torus l, gOf b₁ (u (dOf b₁)) * gOf b₂ (u (dOf b₁)) =
          ∏ i : Fin 3, if i = dOf b₁ then gOf b₁ (u i) * gOf b₂ (u i) else 1 := fun u => by
        rw [Finset.prod_eq_single (dOf b₁)]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ (dOf b₁)) h
      simp_rw [h1]
      convert (Fintype.prod_sum (fun (i : Fin 3) (x : ZMod (l + 3)) =>
        if i = dOf b₁ then gOf b₁ x * gOf b₂ x else 1)).symm
    rw [hprod]
    by_cases heq : b₁ = b₂
    · subst heq
      simp only [ite_true]
      have hsingle : ∑ x : ZMod (l + 3), gOf b₁ x * gOf b₁ x = (l : ℝ) + 3 := by
        dsimp only [gOf]
        split_ifs
        · simpa [sq] using h1D_cc
        · simpa [sq] using h1D_ss
      have hterm : ∀ i : Fin 3,
          (∑ x : ZMod (l + 3), if i = dOf b₁ then gOf b₁ x * gOf b₁ x else 1) = (l : ℝ) + 3 := by
        intro i
        by_cases hi : i = dOf b₁
        · simp only [hi, ite_true]; exact hsingle
        · simp only [hi, ite_false, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
          push_cast; rfl
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast; rfl
    · rw [ite_eq_right_iff.mpr fun h => absurd h heq]
      refine Finset.prod_eq_zero (Finset.mem_univ (dOf b₁)) ?_
      simp only [ite_true]
      dsimp only [gOf]
      have hdiff : (b₁.1 < 3 ∧ ¬ b₂.1 < 3) ∨ (¬ b₁.1 < 3 ∧ b₂.1 < 3) := by
        dsimp only [dOf] at hd
        split_ifs at hd with h1 h2 h2
        · exfalso; apply heq; ext; exact congr_arg (Fin.val : Fin 3 → ℕ) hd
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exfalso; apply heq; ext; have hv := congr_arg (Fin.val : Fin 3 → ℕ) hd; dsimp at hv; omega
      rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, h2, ite_true, ite_false]; exact h1D_cs
      · simp only [h1, h2, ite_true, ite_false]
        simpa [mul_comm] using h1D_cs
  · have hne : b₁ ≠ b₂ := fun h => hd (congr_arg dOf h)
    rw [ite_eq_right_iff.mpr fun h => absurd h hne]
    have hprod : ∑ u : Torus l, gOf b₁ (u (dOf b₁)) * gOf b₂ (u (dOf b₂)) =
        ∏ i : Fin 3, ∑ x : ZMod (l + 3),
          if i = dOf b₁ then gOf b₁ x else if i = dOf b₂ then gOf b₂ x else 1 := by
      have h1 : ∀ u : Torus l, gOf b₁ (u (dOf b₁)) * gOf b₂ (u (dOf b₂)) =
          ∏ i : Fin 3, if i = dOf b₁ then gOf b₁ (u i) else if i = dOf b₂ then gOf b₂ (u i) else 1 := by
        intro u
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (dOf b₁))]
        simp only [ite_true]
        congr 1
        rw [Finset.prod_eq_single (dOf b₂)]
        · simp [Ne.symm hd]
        · intro i hi hne2
          have hne1 : i ≠ dOf b₁ := (Finset.mem_erase.mp hi).1
          simp [hne1, hne2]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hd, Finset.mem_univ _⟩) h
      simp_rw [h1]
      convert (Fintype.prod_sum (fun (i : Fin 3) (x : ZMod (l + 3)) =>
        if i = dOf b₁ then gOf b₁ x else if i = dOf b₂ then gOf b₂ x else 1)).symm
    rw [hprod]
    refine Finset.prod_eq_zero (Finset.mem_univ (dOf b₁)) ?_
    simp only [ite_true]
    dsimp only [gOf]
    split_ifs
    · exact h1D_0.1
    · exact h1D_0.2

private lemma U_mode6_pair (l : ℕ) (b₁ b₂ : Fin 6) (x y : Torus l) :
    let N : ℕ := (l + 3) ^ 3
    (∑ σ : Equiv.Perm (Torus l), mode6 l b₁ (σ x) * mode6 l b₂ (σ y)) / (N.factorial : ℝ) =
      if x = y then (if b₁ = b₂ then 1 else 0)
      else (if b₁ = b₂ then -1 / ((N : ℝ) - 1) else 0) := by
  intro N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hN27 : 27 ≤ N := by
    dsimp only [N]; calc 27 = 3 ^ 3 := by norm_num
      _ ≤ (l + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (27 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN27
    linarith
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true]
    let x1 : OmegaK l 1 := ⟨fun _ => x, fun a b _ => Subsingleton.elim a b⟩
    have hev := U_eval_omegaK_card l 1 x1 (fun z => mode6 l b₁ (z.1 0) * mode6 l b₂ (z.1 0))
    have hc1 : (Fintype.card (OmegaK l 1) : ℝ) = (N : ℝ) := by
      rw [card_omegaK_eq_descFactorial]; simp [N]
    have hsum1 : ∑ z : OmegaK l 1, mode6 l b₁ (z.1 0) * mode6 l b₂ (z.1 0) =
        ∑ u : Torus l, mode6 l b₁ u * mode6 l b₂ u := by
      let e1 : OmegaK l 1 ≃ Torus l :=
        { toFun := fun z => z.1 0
          invFun := fun u => ⟨fun _ => u, fun a b _ => Subsingleton.elim a b⟩
          left_inv := fun z => by apply Subtype.ext; funext i; rw [Subsingleton.elim i 0]
          right_inv := fun _ => rfl }
      exact Fintype.sum_equiv e1
        (fun z => mode6 l b₁ (z.1 0) * mode6 l b₂ (z.1 0))
        (fun u => mode6 l b₁ u * mode6 l b₂ u) fun _ => rfl
    dsimp only [N]
    rw [← card_perm_torus_eq_fact l, hev, hc1, hsum1, mode6_inner]
    split_ifs with hb
    · dsimp only [N]; field_simp
    · simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h hxy]
    let x2 : OmegaK l 2 := ⟨fun i => if i = 0 then x else y, fun a b h => by
      fin_cases a <;> fin_cases b <;> simp_all⟩
    have hev := U_eval_omegaK_card l 2 x2 (fun z => mode6 l b₁ (z.1 0) * mode6 l b₂ (z.1 1))
    have hsum_L : ∑ σ : Equiv.Perm (Torus l), mode6 l b₁ (σ x) * mode6 l b₂ (σ y) =
        ∑ σ : Equiv.Perm (Torus l), mode6 l b₁ (σ (x2.1 0)) * mode6 l b₂ (σ (x2.1 1)) :=
      Finset.sum_congr rfl fun σ _ => by simp [x2]
    dsimp only [N]
    rw [← card_perm_torus_eq_fact l, hsum_L, hev]
    have hc2 : (Fintype.card (OmegaK l 2) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      rw [card_omegaK_eq_descFactorial]
      have hdf : N.descFactorial 2 = N * (N - 1) := by simp [Nat.descFactorial_succ]; ring
      change ((N.descFactorial 2 : ℕ) : ℝ) = _
      rw [hdf, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hsum2 : ∑ z : OmegaK l 2, mode6 l b₁ (z.1 0) * mode6 l b₂ (z.1 1) =
        -(if b₁ = b₂ then (N : ℝ) else 0) := by
      let S_off := Finset.univ.filter fun p : Torus l × Torus l => p.1 ≠ p.2
      have hbij : ∑ z : OmegaK l 2, mode6 l b₁ (z.1 0) * mode6 l b₂ (z.1 1) =
          ∑ p ∈ S_off, mode6 l b₁ p.1 * mode6 l b₂ p.2 := by
        refine Finset.sum_bij (fun z _ => (z.1 0, z.1 1)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro z _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => by
            have := z.2 h; exact absurd this (by decide)⟩
        · intro z₁ _ z₂ _ h
          apply Subtype.ext; funext i; fin_cases i
          · exact congr_arg Prod.fst h
          · exact congr_arg Prod.snd h
        · intro p hp
          have hne := (Finset.mem_filter.mp hp).2
          refine ⟨⟨fun i => if i = 0 then p.1 else p.2, fun a b h => by
            fin_cases a <;> fin_cases b <;> simp_all⟩, Finset.mem_univ _, by simp⟩
      have hall : ∑ p : Torus l × Torus l, mode6 l b₁ p.1 * mode6 l b₂ p.2 = 0 := by
        rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, mode6_sum_zero, zero_mul]
      have hdiag : ∑ p ∈ Finset.univ \ S_off, mode6 l b₁ p.1 * mode6 l b₂ p.2 =
          if b₁ = b₂ then (N : ℝ) else 0 := by
        have hbij_d : ∑ p ∈ Finset.univ \ S_off, mode6 l b₁ p.1 * mode6 l b₂ p.2 =
            ∑ u : Torus l, mode6 l b₁ u * mode6 l b₂ u := by
          symm
          refine Finset.sum_bij (fun u _ => (u, u)) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro u _; simp [S_off]
          · intro _ _ _ _ h; exact congr_arg Prod.fst h
          · intro p hp
            have heq : p.1 = p.2 := by simpa [S_off] using (Finset.mem_sdiff.mp hp).2
            exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl heq⟩
        rw [hbij_d, mode6_inner]
      have hd : Disjoint S_off (Finset.univ \ S_off) := Finset.disjoint_sdiff
      have hu : S_off ∪ (Finset.univ \ S_off) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      rw [← hu, Finset.sum_union hd, hdiag] at hall
      rw [hbij]; linarith
    rw [hc2, hsum2]
    split_ifs with hb
    · dsimp only [N]; field_simp
    · simp

lemma U_F_modes_sq (l : ℕ) :
    let N : ℕ := (l + 3) ^ 3
    (∑ σ : Equiv.Perm (Torus l), (F_modes l σ) ^ 2) / (N.factorial : ℝ) =
      6 * (N : ℝ) / ((N : ℝ) - 1) := by
  intro N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hN27 : 27 ≤ N := by
    dsimp only [N]; calc 27 = 3 ^ 3 := by norm_num
      _ ≤ (l + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (27 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN27
    linarith
  have hF_exp : ∀ σ : Equiv.Perm (Torus l),
      F_modes l σ = (∑ b : Fin 6, ∑ x : Torus l, mode6 l b x * mode6 l b (σ x)) / Real.sqrt (N : ℝ) := by
    intro σ
    unfold F_modes
    have hsum : ∑ x : Torus l, ∑ i : Fin 3,
          2 * Real.cos (2 * Real.pi * (((σ x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)) =
        ∑ b : Fin 6, ∑ x : Torus l, mode6 l b x * mode6 l b (σ x) := by
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Fin.sum_univ_six, Fin.sum_univ_three]
      have hpair : ∀ d : Fin 3,
          2 * Real.cos (2 * Real.pi * (((σ x d).val : ℝ) - ((x d).val : ℝ)) / ((l : ℝ) + 3)) =
          mode6 l ⟨d.1, by omega⟩ x * mode6 l ⟨d.1, by omega⟩ (σ x) +
          mode6 l ⟨d.1 + 3, by omega⟩ x * mode6 l ⟨d.1 + 3, by omega⟩ (σ x) := by
        intro d
        simp only [mode6, d.2, ↓reduceDIte, show ¬ d.1 + 3 < 3 by omega,
          show d.1 + 3 - 3 = d.1 by omega, Fin.eta]
        have harg : 2 * Real.pi * (((σ x d).val : ℝ) - ((x d).val : ℝ)) / ((l : ℝ) + 3) =
            2 * Real.pi * ((σ x d).val : ℝ) / ((l : ℝ) + 3) -
            2 * Real.pi * ((x d).val : ℝ) / ((l : ℝ) + 3) := by ring
        rw [harg, Real.cos_sub]
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc 2 * (Real.cos (2 * Real.pi * ((σ x d).val : ℝ) / ((l : ℝ) + 3)) *
                Real.cos (2 * Real.pi * ((x d).val : ℝ) / ((l : ℝ) + 3)) +
              Real.sin (2 * Real.pi * ((σ x d).val : ℝ) / ((l : ℝ) + 3)) *
                Real.sin (2 * Real.pi * ((x d).val : ℝ) / ((l : ℝ) + 3)))
            = (Real.sqrt 2 * Real.sqrt 2) *
                (Real.cos (2 * Real.pi * ((σ x d).val : ℝ) / ((l : ℝ) + 3)) *
                  Real.cos (2 * Real.pi * ((x d).val : ℝ) / ((l : ℝ) + 3)) +
                Real.sin (2 * Real.pi * ((σ x d).val : ℝ) / ((l : ℝ) + 3)) *
                  Real.sin (2 * Real.pi * ((x d).val : ℝ) / ((l : ℝ) + 3))) := by rw [h2]
          _ = _ := by ring
      have h0 : 2 * Real.cos (2 * Real.pi * (((σ x 0).val : ℝ) - ((x 0).val : ℝ)) / ((l : ℝ) + 3)) =
          mode6 l 0 x * mode6 l 0 (σ x) + mode6 l 3 x * mode6 l 3 (σ x) := hpair 0
      have h1 : 2 * Real.cos (2 * Real.pi * (((σ x 1).val : ℝ) - ((x 1).val : ℝ)) / ((l : ℝ) + 3)) =
          mode6 l 1 x * mode6 l 1 (σ x) + mode6 l 4 x * mode6 l 4 (σ x) := hpair 1
      have h2 : 2 * Real.cos (2 * Real.pi * (((σ x 2).val : ℝ) - ((x 2).val : ℝ)) / ((l : ℝ) + 3)) =
          mode6 l 2 x * mode6 l 2 (σ x) + mode6 l 5 x * mode6 l 5 (σ x) := hpair 2
      linarith only [h0, h1, h2]
    rw [hsum]
  simp_rw [hF_exp, div_pow, Real.sq_sqrt hN_pos.le, ← Finset.sum_div, div_div, mul_comm (N : ℝ) (N.factorial : ℝ), ← div_div]
  have hsq_sum : (∑ σ : Equiv.Perm (Torus l),
      (∑ b : Fin 6, ∑ x : Torus l, mode6 l b x * mode6 l b (σ x)) ^ 2) / (N.factorial : ℝ) =
      6 * (N : ℝ) ^ 2 / ((N : ℝ) - 1) := by
    have hexp : ∀ σ : Equiv.Perm (Torus l),
        (∑ b : Fin 6, ∑ x : Torus l, mode6 l b x * mode6 l b (σ x)) ^ 2 =
        ∑ b₁ : Fin 6, ∑ b₂ : Fin 6, ∑ x : Torus l, ∑ y : Torus l,
          mode6 l b₁ x * mode6 l b₂ y * (mode6 l b₁ (σ x) * mode6 l b₂ (σ y)) := by
      intro σ
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro b₁ _
      apply Finset.sum_congr rfl; intro b₂ _
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hpull1 : ∀ b₁ : Fin 6,
        (∑ σ : Equiv.Perm (Torus l), ∑ b₂ : Fin 6, ∑ x : Torus l, ∑ y : Torus l,
          mode6 l b₁ x * mode6 l b₂ y * (mode6 l b₁ (σ x) * mode6 l b₂ (σ y))) / (N.factorial : ℝ) =
        ∑ b₂ : Fin 6, ∑ x : Torus l, ∑ y : Torus l,
          mode6 l b₁ x * mode6 l b₂ y *
            ((∑ σ : Equiv.Perm (Torus l), mode6 l b₁ (σ x) * mode6 l b₂ (σ y)) / (N.factorial : ℝ)) := by
      intro b₁
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl; intro b₂ _
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl; intro y _
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [Finset.sum_div]
    simp_rw [hpull1]
    have hsub_pair : ∑ b₁ : Fin 6, ∑ b₂ : Fin 6, ∑ x : Torus l, ∑ y : Torus l,
          mode6 l b₁ x * mode6 l b₂ y *
            ((∑ σ : Equiv.Perm (Torus l), mode6 l b₁ (σ x) * mode6 l b₂ (σ y)) / (N.factorial : ℝ)) =
        ∑ b₁ : Fin 6, ∑ b₂ : Fin 6, ∑ x : Torus l, ∑ y : Torus l,
          mode6 l b₁ x * mode6 l b₂ y *
            (if x = y then (if b₁ = b₂ then (1 : ℝ) else 0)
            else (if b₁ = b₂ then -1 / ((N : ℝ) - 1) else 0)) := by
      apply Finset.sum_congr rfl; intro b₁ _
      apply Finset.sum_congr rfl; intro b₂ _
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      rw [U_mode6_pair l b₁ b₂ x y]
    rw [hsub_pair]
    have hper_b : ∀ b₁ : Fin 6,
        ∑ b₂ : Fin 6, ∑ x : Torus l, ∑ y : Torus l,
          mode6 l b₁ x * mode6 l b₂ y *
            (if x = y then (if b₁ = b₂ then (1 : ℝ) else 0)
            else (if b₁ = b₂ then -1 / ((N : ℝ) - 1) else 0)) =
        (N : ℝ) ^ 2 / ((N : ℝ) - 1) := by
      intro b₁
      rw [Finset.sum_eq_single b₁]
      · simp only [ite_true]
        have hrew : ∀ x y : Torus l,
            mode6 l b₁ x * mode6 l b₁ y * (if x = y then (1 : ℝ) else -1 / ((N : ℝ) - 1)) =
            (-1 / ((N : ℝ) - 1)) * (mode6 l b₁ x * mode6 l b₁ y) +
            (if x = y then (1 + 1 / ((N : ℝ) - 1)) * (mode6 l b₁ x * mode6 l b₁ x) else 0) := by
          intro x y; split_ifs with h
          · subst h; ring
          · ring
        simp_rw [hrew, Finset.sum_add_distrib]
        have h1 : ∑ x : Torus l, ∑ y : Torus l, (-1 / ((N : ℝ) - 1)) * (mode6 l b₁ x * mode6 l b₁ y) = 0 := by
          simp_rw [← Finset.mul_sum, mode6_sum_zero, mul_zero, Finset.sum_const_zero, mul_zero]
        have h2 : ∑ x : Torus l, ∑ y : Torus l,
            (if x = y then (1 + 1 / ((N : ℝ) - 1)) * (mode6 l b₁ x * mode6 l b₁ x) else 0) =
            (1 + 1 / ((N : ℝ) - 1)) * (N : ℝ) := by
          have hin : ∀ x : Torus l,
              ∑ y : Torus l, (if x = y then (1 + 1 / ((N : ℝ) - 1)) * (mode6 l b₁ x * mode6 l b₁ x) else 0) =
              (1 + 1 / ((N : ℝ) - 1)) * (mode6 l b₁ x * mode6 l b₁ x) := fun x => by
            rw [Finset.sum_eq_single x]
            · simp
            · intro y _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ x) h
          simp_rw [hin, ← Finset.mul_sum, mode6_inner, ite_true]; rfl
        rw [h1, h2, zero_add]
        have hN1_ne : (N : ℝ) - 1 ≠ 0 := hN1_pos.ne'
        field_simp; ring
      · intro b₂ _ hne
        apply Finset.sum_eq_zero; intro x _
        apply Finset.sum_eq_zero; intro y _
        simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ b₁) h
    simp_rw [hper_b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hsq_sum]
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := hN1_pos.ne'
  field_simp

end UniformPermMoments

section CarreDuChamp

noncomputable def Q_var (l : ℕ) (σ : Equiv.Perm (Torus l)) : ℝ :=
  (1 / 4 : ℝ) * ∑ e : Torus l × Fin 3,
    (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ) ^ 2

lemma Q_var_nonneg (l : ℕ) (σ : Equiv.Perm (Torus l)) : 0 ≤ Q_var l σ := by
  unfold Q_var
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma gap_ge_eight_div_Rsq (l : ℕ) :
    8 / ((l : ℝ) + 3) ^ 2 ≤ 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)) := by
  have h := one_sub_cos_zmod_ge_sq l (1 : ZMod (l + 3))
  have hv1 : (1 : ZMod (l + 3)).val = 1 := ZMod.val_one'' (by omega)
  have hd1 : zmodDist (l + 3) 1 0 = 1 := by
    unfold zmodDist; simp only [sub_zero, zero_sub]
    have h1ne : (1 : ZMod (l + 3)) ≠ 0 := fun h0 => by
      have := congr_arg ZMod.val h0; rw [hv1, ZMod.val_zero] at this; omega
    rw [zmod_val_neg h1ne, hv1]; omega
  rw [hv1, hd1] at h
  simpa using h

lemma Q_var_le_65_gap (l : ℕ) (σ : Equiv.Perm (Torus l)) :
    Q_var l σ ≤ 65 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) := by
  unfold Q_var
  let R : ℝ := (l : ℝ) + 3
  let N : ℕ := (l + 3) ^ 3
  have hterm : ∀ e : Torus l × Fin 3,
      (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ) ^ 2 ≤
        64 * Real.pi ^ 2 / (R ^ 2 * (N : ℝ)) := by
    intro e
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (F_modes_step_bound l σ e) 2
    rw [sq_abs, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
    refine h1.trans (le_of_eq ?_); dsimp only [R, N]; ring
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hterm e
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hT : Fintype.card (Torus l) = N := by simp [Torus, N]
  rw [hT] at hsum
  have hN_ne : (N : ℝ) ≠ 0 := by dsimp [N]; positivity
  have hR_ne : R ≠ 0 := by dsimp [R]; positivity
  have hbound : (1 / 4 : ℝ) * (((N * 3 : ℕ) : ℝ) * (64 * Real.pi ^ 2 / (R ^ 2 * (N : ℝ)))) =
      48 * Real.pi ^ 2 / R ^ 2 := by push_cast; field_simp; ring
  have h1 := (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans (le_of_eq hbound)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have h48 : 48 * Real.pi ^ 2 ≤ 520 := by nlinarith [Real.pi_pos]
  have h2 : 48 * Real.pi ^ 2 / R ^ 2 ≤ 65 * (8 / R ^ 2) := by
    have := div_le_div_of_nonneg_right h48 (sq_nonneg R)
    linarith [show 65 * (8 / R ^ 2) = 520 / R ^ 2 by ring]
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (gap_ge_eight_div_Rsq l) (by norm_num)))

lemma U_Q_var (l : ℕ) :
    let N : ℕ := (l + 3) ^ 3
    let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
    (∑ σ : Equiv.Perm (Torus l), Q_var l σ) / (N.factorial : ℝ) =
      gap * (6 * (N : ℝ) / ((N : ℝ) - 1)) := by
  intro N gap
  have hinner : ∑ σ : Equiv.Perm (Torus l), Q_var l σ =
      gap * ∑ σ : Equiv.Perm (Torus l), (F_modes l σ) ^ 2 := by
    have h1 := inner_torusGen_eq_sum_hForm l (permAct l) (toE (F_modes l))
    rw [torusGen_F_modes, inner_smul_right, real_inner_self_eq_norm_sq, norm_sq_eq_sum] at h1
    have hL : ∑ e : Torus l × Fin 3, hForm (permAct l) e.1 (edgeTip e.1 e.2) (toE (F_modes l)).ofLp =
        ∑ σ : Equiv.Perm (Torus l), Q_var l σ := by
      unfold hForm Q_var
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
      rfl
    rw [← hL, ← h1]; rfl
  rw [hinner, mul_div_assoc, U_F_modes_sq]

noncomputable def qEdge (l : ℕ) (e : Torus l × Fin 3) (y : OmegaK l 2) : ℝ :=
  let u := e.1
  let d := e.2
  let v := edgeTip u d
  let R : ℝ := (l : ℝ) + 3
  (1 / (((l + 3) ^ 3 : ℕ) : ℝ)) *
    ((Real.cos (2 * Real.pi * ((((v d).val : ℝ) - ((y.1 0 d).val : ℝ)) / R)) -
      Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((y.1 0 d).val : ℝ)) / R))) +
     (Real.cos (2 * Real.pi * ((((u d).val : ℝ) - ((y.1 1 d).val : ℝ)) / R)) -
      Real.cos (2 * Real.pi * ((((v d).val : ℝ) - ((y.1 1 d).val : ℝ)) / R)))) ^ 2

def edgePair (l : ℕ) (e : Torus l × Fin 3) : OmegaK l 2 :=
  ⟨fun i => if i = 0 then e.1 else edgeTip e.1 e.2, fun a b h => by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h (edgeTip_ne_self l e.1 e.2).symm
    · exact absurd h (edgeTip_ne_self l e.1 e.2)
    · rfl⟩

lemma Q_var_inv_eq_sum_qEdge (l : ℕ) (σ : Equiv.Perm (Torus l)) :
    Q_var l σ⁻¹ = ∑ e : Torus l × Fin 3,
      qEdge l e ⟨fun i => σ ((edgePair l e).1 i), σ.injective.comp (edgePair l e).2⟩ := by
  unfold Q_var
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [F_modes_swap_diff]
  simp only [inv_inv, qEdge, edgePair, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
  ring

lemma qEdge_nonneg (l : ℕ) (e : Torus l × Fin 3) (y : OmegaK l 2) : 0 ≤ qEdge l e y := by
  unfold qEdge; positivity

lemma qEdge_le (l : ℕ) (e : Torus l × Fin 3) (y : OmegaK l 2) :
    qEdge l e y ≤ 20 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) / (((l + 3) ^ 3 : ℕ) : ℝ) := by
  unfold qEdge
  dsimp only
  have htip : edgeTip e.1 e.2 e.2 = e.1 e.2 + 1 := by simp [edgeTip]
  rw [htip, cos_zmod_add_one, cos_zmod_add_one]
  have hcos_lip : ∀ θ δ : ℝ, |Real.cos (θ + δ) - Real.cos θ| ≤ |δ| := fun θ δ => by
    simpa [add_sub_cancel_left] using Real.abs_cos_sub_cos_le (θ + δ) θ
  have hδ_pos : 0 ≤ 2 * Real.pi / ((l : ℝ) + 3) := by positivity
  have h1 := hcos_lip (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((y.1 0 e.2).val : ℝ)) / ((l : ℝ) + 3)))
    (2 * Real.pi / ((l : ℝ) + 3))
  have h2 := hcos_lip (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((y.1 1 e.2).val : ℝ)) / ((l : ℝ) + 3)))
    (2 * Real.pi / ((l : ℝ) + 3))
  rw [abs_sub_comm] at h2
  rw [abs_of_nonneg hδ_pos] at h1 h2
  have habs : |(Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((y.1 0 e.2).val : ℝ)) / ((l : ℝ) + 3)) + 2 * Real.pi / ((l : ℝ) + 3)) -
        Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((y.1 0 e.2).val : ℝ)) / ((l : ℝ) + 3)))) +
       (Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((y.1 1 e.2).val : ℝ)) / ((l : ℝ) + 3))) -
        Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((y.1 1 e.2).val : ℝ)) / ((l : ℝ) + 3)) + 2 * Real.pi / ((l : ℝ) + 3)))| ≤
      4 * Real.pi / ((l : ℝ) + 3) := by
    have htri := abs_add_le
      (Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((y.1 0 e.2).val : ℝ)) / ((l : ℝ) + 3)) + 2 * Real.pi / ((l : ℝ) + 3)) -
        Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((y.1 0 e.2).val : ℝ)) / ((l : ℝ) + 3))))
      (Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((y.1 1 e.2).val : ℝ)) / ((l : ℝ) + 3))) -
        Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((y.1 1 e.2).val : ℝ)) / ((l : ℝ) + 3)) + 2 * Real.pi / ((l : ℝ) + 3)))
    have hadd2 : 2 * Real.pi / ((l : ℝ) + 3) + 2 * Real.pi / ((l : ℝ) + 3) = 4 * Real.pi / ((l : ℝ) + 3) := by ring
    linarith only [htri, h1, h2, hadd2]
  have hsq : ((Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((y.1 0 e.2).val : ℝ)) / ((l : ℝ) + 3)) + 2 * Real.pi / ((l : ℝ) + 3)) -
        Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((y.1 0 e.2).val : ℝ)) / ((l : ℝ) + 3)))) +
       (Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((y.1 1 e.2).val : ℝ)) / ((l : ℝ) + 3))) -
        Real.cos (2 * Real.pi * ((((e.1 e.2).val : ℝ) - ((y.1 1 e.2).val : ℝ)) / ((l : ℝ) + 3)) + 2 * Real.pi / ((l : ℝ) + 3)))) ^ 2 ≤
      20 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) := by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hpow
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h16 : (4 * Real.pi / ((l : ℝ) + 3)) ^ 2 ≤ 20 * (8 / ((l : ℝ) + 3) ^ 2) := by
      have hnum : 16 * Real.pi ^ 2 ≤ 160 := by nlinarith [Real.pi_pos]
      have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg ((l : ℝ) + 3))
      have hL : (4 * Real.pi / ((l : ℝ) + 3)) ^ 2 = 16 * Real.pi ^ 2 / ((l : ℝ) + 3) ^ 2 := by
        have : (l : ℝ) + 3 ≠ 0 := by positivity
        field_simp; ring
      have hR : 20 * (8 / ((l : ℝ) + 3) ^ 2) = 160 / ((l : ℝ) + 3) ^ 2 := by ring
      linarith only [hdiv, hL, hR]
    exact hpow.trans (h16.trans (mul_le_mul_of_nonneg_left (gap_ge_eight_div_Rsq l) (by norm_num)))
  have hmul := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 1 / (((l + 3) ^ 3 : ℕ) : ℝ) by positivity)
  refine hmul.trans (le_of_eq (by ring))

lemma U_Q_var_sub_6gap_sq (l : ℕ) :
    let N : ℕ := (l + 3) ^ 3
    let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
    (∑ σ : Equiv.Perm (Torus l), (Q_var l σ - 6 * gap) ^ 2) / (N.factorial : ℝ) ≤
      100000 * gap ^ 2 / (N : ℝ) := by
  intro N gap
  have hN27 : 27 ≤ N := by
    dsimp only [N]; calc 27 = 3 ^ 3 := by norm_num
      _ ≤ (l + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hNR27 : (27 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN27
  have hgap_nn : 0 ≤ gap := by dsimp [gap]; linarith [Real.cos_le_one (2 * Real.pi / ((l : ℝ) + 3))]
  have hinv_eq : (∑ σ : Equiv.Perm (Torus l), (Q_var l σ - 6 * gap) ^ 2) / (N.factorial : ℝ) =
      (∑ σ : Equiv.Perm (Torus l), (Q_var l σ⁻¹ - 6 * gap) ^ 2) / (N.factorial : ℝ) := by
    apply congr_arg (· / (N.factorial : ℝ))
    exact (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Torus l))) _ _ fun _ => rfl).symm
  rw [hinv_eq]
  let μQ : ℝ := (∑ σ : Equiv.Perm (Torus l), Q_var l σ⁻¹) / (N.factorial : ℝ)
  have hμQ_eq : μQ = gap * (6 * (N : ℝ) / ((N : ℝ) - 1)) := by
    dsimp only [μQ]
    have h1 : ∑ σ : Equiv.Perm (Torus l), Q_var l σ⁻¹ = ∑ σ : Equiv.Perm (Torus l), Q_var l σ :=
      Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Torus l))) _ _ fun _ => rfl
    rw [h1]; exact U_Q_var l
  have hcard : (Fintype.card (Equiv.Perm (Torus l)) : ℝ) = (N.factorial : ℝ) := by
    rw [Fintype.card_perm]; simp [Torus, N]
  have hNf_ne : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  have hbias_var : (∑ σ : Equiv.Perm (Torus l), (Q_var l σ⁻¹ - 6 * gap) ^ 2) / (N.factorial : ℝ) =
      ((∑ σ : Equiv.Perm (Torus l), (Q_var l σ⁻¹) ^ 2) / (N.factorial : ℝ) - μQ ^ 2) +
        (μQ - 6 * gap) ^ 2 := by
    have hexp : ∀ σ : Equiv.Perm (Torus l),
        (Q_var l σ⁻¹ - 6 * gap) ^ 2 =
        (Q_var l σ⁻¹) ^ 2 - 12 * gap * Q_var l σ⁻¹ + 36 * gap ^ 2 := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    dsimp only [μQ]
    field_simp; ring
  have hbias : (μQ - 6 * gap) ^ 2 ≤ 100 * gap ^ 2 / (N : ℝ) := by
    rw [hμQ_eq]
    have hdiff : gap * (6 * (N : ℝ) / ((N : ℝ) - 1)) - 6 * gap = 6 * gap / ((N : ℝ) - 1) := by
      have : (N : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [hdiff, div_pow, mul_pow]
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
    have hN_ineq : 36 * (N : ℝ) ≤ 100 * ((N : ℝ) - 1) ^ 2 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right hN_ineq (sq_nonneg gap)
    have hL : (6 : ℝ) ^ 2 * gap ^ 2 * (N : ℝ) = 36 * (N : ℝ) * gap ^ 2 := by ring
    have hR : 100 * gap ^ 2 * ((N : ℝ) - 1) ^ 2 = 100 * ((N : ℝ) - 1) ^ 2 * gap ^ 2 := by ring
    linarith only [h1, hL, hR]
  let Mq : ℝ := 20 * gap / (N : ℝ)
  have hMq_nn : 0 ≤ Mq := by dsimp [Mq]; positivity
  have hq_abs : ∀ (e : Torus l × Fin 3) (y : OmegaK l 2), |qEdge l e y| ≤ Mq := fun e y => by
    rw [abs_of_nonneg (qEdge_nonneg l e y)]; exact qEdge_le l e y
  let fE (e : Torus l × Fin 3) (σ : Equiv.Perm (Torus l)) : ℝ :=
    qEdge l e ⟨fun i => σ ((edgePair l e).1 i), σ.injective.comp (edgePair l e).2⟩
  let mE (e : Torus l × Fin 3) : ℝ := (∑ σ : Equiv.Perm (Torus l), fE e σ) / (N.factorial : ℝ)
  have hvar_eq : (∑ σ : Equiv.Perm (Torus l), (Q_var l σ⁻¹) ^ 2) / (N.factorial : ℝ) - μQ ^ 2 =
      ∑ p : (Torus l × Fin 3) × (Torus l × Fin 3),
        ((∑ σ : Equiv.Perm (Torus l), fE p.1 σ * fE p.2 σ) / (N.factorial : ℝ) - mE p.1 * mE p.2) := by
    have hQ_eq : ∀ σ, Q_var l σ⁻¹ = ∑ e : Torus l × Fin 3, fE e σ := Q_var_inv_eq_sum_qEdge l
    have hμ_sum : μQ = ∑ e : Torus l × Fin 3, mE e := by
      dsimp only [μQ, mE]; simp_rw [hQ_eq]; rw [Finset.sum_comm, Finset.sum_div]
    rw [hμ_sum, sq, Finset.sum_mul_sum]
    have hsq_in : (∑ σ : Equiv.Perm (Torus l), (Q_var l σ⁻¹) ^ 2) / (N.factorial : ℝ) =
        ∑ p : (Torus l × Fin 3) × (Torus l × Fin 3),
          (∑ σ : Equiv.Perm (Torus l), fE p.1 σ * fE p.2 σ) / (N.factorial : ℝ) := by
      simp_rw [hQ_eq, sq, Finset.sum_mul_sum]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl; intro e₁ _
      rw [Finset.sum_comm, Finset.sum_div]
    rw [hsq_in, Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e₁ _
    rw [← Finset.sum_sub_distrib]
  let DisjPairs : Finset ((Torus l × Fin 3) × (Torus l × Fin 3)) :=
    Finset.univ.filter fun p => ∀ i j : Fin 2, (edgePair l p.1).1 i ≠ (edgePair l p.2).1 j
  have hdisj_bd : ∀ p ∈ DisjPairs,
      |(∑ σ : Equiv.Perm (Torus l), fE p.1 σ * fE p.2 σ) / (N.factorial : ℝ) - mE p.1 * mE p.2| ≤
        10 * Mq ^ 2 / (N : ℝ) := fun p hp =>
    U_cov_two_point_disjoint l (edgePair l p.1) (edgePair l p.2) (Finset.mem_filter.mp hp).2
      (qEdge l p.1) (qEdge l p.2) (hq_abs p.1) (hq_abs p.2)
  have hover_bd : ∀ p : (Torus l × Fin 3) × (Torus l × Fin 3),
      |(∑ σ : Equiv.Perm (Torus l), fE p.1 σ * fE p.2 σ) / (N.factorial : ℝ) - mE p.1 * mE p.2| ≤
        2 * Mq ^ 2 := by
    intro p
    have hNf_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
    have h1 : |(∑ σ : Equiv.Perm (Torus l), fE p.1 σ * fE p.2 σ) / (N.factorial : ℝ)| ≤ Mq ^ 2 := by
      rw [abs_div, abs_of_pos hNf_pos, div_le_iff₀ hNf_pos]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hs : ∑ σ : Equiv.Perm (Torus l), |fE p.1 σ * fE p.2 σ| ≤
          ∑ _σ : Equiv.Perm (Torus l), Mq ^ 2 :=
        Finset.sum_le_sum fun σ _ => by
          rw [abs_mul, sq]
          exact mul_le_mul (hq_abs p.1 _) (hq_abs p.2 _) (abs_nonneg _) hMq_nn
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hs; linarith
    have hm_bd : ∀ e, |mE e| ≤ Mq := fun e => by
      dsimp only [mE]
      rw [abs_div, abs_of_pos hNf_pos, div_le_iff₀ hNf_pos]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hs : ∑ σ : Equiv.Perm (Torus l), |fE e σ| ≤
          ∑ _σ : Equiv.Perm (Torus l), Mq :=
        Finset.sum_le_sum fun σ _ => hq_abs e _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hs; linarith
    have h2 : |mE p.1 * mE p.2| ≤ Mq ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hm_bd p.1) (hm_bd p.2) (abs_nonneg _) hMq_nn
    exact (abs_sub _ _).trans (by linarith)
  have hover_card : (Finset.univ \ DisjPairs).card ≤ 36 * N := by
    let incAt (u : Torus l) : Finset (Torus l × Fin 3) :=
      (Finset.univ.image fun d : Fin 3 => (u, d)) ∪
      (Finset.univ.image fun d : Fin 3 => (fun i => if i = d then u d - 1 else u i, d))
    have hinc_card : ∀ u : Torus l, (incAt u).card ≤ 6 := fun u =>
      (Finset.card_union_le _ _).trans (by
        have h1 : (Finset.univ.image fun d : Fin 3 => (u, d)).card ≤ 3 :=
          Finset.card_image_le.trans (by simp)
        have h2 : (Finset.univ.image fun d : Fin 3 => (fun i => if i = d then u d - 1 else u i, d)).card ≤ 3 :=
          Finset.card_image_le.trans (by simp)
        omega)
    let overSet := Finset.univ.biUnion fun e₁ : Torus l × Fin 3 =>
      (incAt e₁.1 ∪ incAt (edgeTip e₁.1 e₁.2)).image fun e₂ => (e₁, e₂)
    have hsub : Finset.univ \ DisjPairs ⊆ overSet := by
      intro p hp
      have hnot : ¬ ∀ i j : Fin 2, (edgePair l p.1).1 i ≠ (edgePair l p.2).1 j := by
        simpa [DisjPairs] using (Finset.mem_sdiff.mp hp).2
      push Not at hnot
      obtain ⟨i, j, hij⟩ := hnot
      refine Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, Finset.mem_image.mpr ⟨p.2, ?_, rfl⟩⟩
      have hmem_inc : ∀ u : Torus l, (p.2.1 = u ∨ edgeTip p.2.1 p.2.2 = u) → p.2 ∈ incAt u := by
        intro u hor
        rcases hor with h1 | h1
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.2.2, Finset.mem_univ _, by ext <;> simp [h1]⟩)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.2.2, Finset.mem_univ _, ?_⟩)
          ext k
          · have hk := congr_fun h1 k
            by_cases hkd : k = p.2.2
            · subst hkd; simp only [edgeTip, ite_true] at hk ⊢; rw [← hk]; ring
            · simp only [edgeTip, hkd, ite_false] at hk ⊢; simpa using hk.symm
          · rfl
      have hor2 : p.2.1 = (edgePair l p.1).1 i ∨ edgeTip p.2.1 p.2.2 = (edgePair l p.1).1 i := by
        fin_cases j
        · exact Or.inl hij.symm
        · exact Or.inr hij.symm
      fin_cases i
      · exact Finset.mem_union_left _ (hmem_inc p.1.1 hor2)
      · exact Finset.mem_union_right _ (hmem_inc (edgeTip p.1.1 p.1.2) hor2)
    calc (Finset.univ \ DisjPairs).card
        ≤ overSet.card := Finset.card_le_card hsub
      _ ≤ ∑ e₁ : Torus l × Fin 3, ((incAt e₁.1 ∪ incAt (edgeTip e₁.1 e₁.2)).image fun e₂ => (e₁, e₂)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e₁ : Torus l × Fin 3, 12 := Finset.sum_le_sum fun e₁ _ =>
          Finset.card_image_le.trans ((Finset.card_union_le _ _).trans (by have := hinc_card e₁.1; have := hinc_card (edgeTip e₁.1 e₁.2); omega))
      _ = 36 * N := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
          have hT : Fintype.card (Torus l) = N := by simp [Torus, N]
          rw [hT]; ring
  have hdisj_card : DisjPairs.card ≤ 9 * N ^ 2 := by
    have h1 := Finset.card_le_card (Finset.subset_univ DisjPairs)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at h1
    have hT : Fintype.card (Torus l) = N := by simp [Torus, N]
    rw [hT] at h1; linarith
  have hvar_bd : (∑ σ : Equiv.Perm (Torus l), (Q_var l σ⁻¹) ^ 2) / (N.factorial : ℝ) - μQ ^ 2 ≤
      70000 * gap ^ 2 / (N : ℝ) := by
    rw [hvar_eq]
    have hd : Disjoint DisjPairs (Finset.univ \ DisjPairs) := Finset.disjoint_sdiff
    have hu : DisjPairs ∪ (Finset.univ \ DisjPairs) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [← hu, Finset.sum_union hd]
    have hP1 : ∑ p ∈ DisjPairs,
        ((∑ σ : Equiv.Perm (Torus l), fE p.1 σ * fE p.2 σ) / (N.factorial : ℝ) - mE p.1 * mE p.2) ≤
        36000 * gap ^ 2 / (N : ℝ) := by
      have h1 : ∑ p ∈ DisjPairs,
          ((∑ σ : Equiv.Perm (Torus l), fE p.1 σ * fE p.2 σ) / (N.factorial : ℝ) - mE p.1 * mE p.2) ≤
          ∑ _p ∈ DisjPairs, (10 * Mq ^ 2 / (N : ℝ)) :=
        Finset.sum_le_sum fun p hp => (le_abs_self _).trans (hdisj_bd p hp)
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hc : (DisjPairs.card : ℝ) ≤ 9 * (N : ℝ) ^ 2 := by exact_mod_cast hdisj_card
      have h2 := h1.trans (mul_le_mul_of_nonneg_right hc (by positivity))
      refine h2.trans (le_of_eq ?_)
      dsimp only [Mq]
      have hN_ne : (N : ℝ) ≠ 0 := by linarith
      field_simp; ring
    have hP2 : ∑ p ∈ Finset.univ \ DisjPairs,
        ((∑ σ : Equiv.Perm (Torus l), fE p.1 σ * fE p.2 σ) / (N.factorial : ℝ) - mE p.1 * mE p.2) ≤
        28800 * gap ^ 2 / (N : ℝ) := by
      have h1 : ∑ p ∈ Finset.univ \ DisjPairs,
          ((∑ σ : Equiv.Perm (Torus l), fE p.1 σ * fE p.2 σ) / (N.factorial : ℝ) - mE p.1 * mE p.2) ≤
          ∑ _p ∈ Finset.univ \ DisjPairs, (2 * Mq ^ 2) :=
        Finset.sum_le_sum fun p _ => (le_abs_self _).trans (hover_bd p)
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hc : ((Finset.univ \ DisjPairs).card : ℝ) ≤ 36 * (N : ℝ) := by exact_mod_cast hover_card
      have h2 := h1.trans (mul_le_mul_of_nonneg_right hc (by positivity))
      refine h2.trans (le_of_eq ?_)
      dsimp only [Mq]
      have hN_ne : (N : ℝ) ≠ 0 := by linarith
      field_simp; ring
    have hnn : 0 ≤ gap ^ 2 / (N : ℝ) := by positivity
    have hadd : 36000 * gap ^ 2 / (N : ℝ) + 28800 * gap ^ 2 / (N : ℝ) ≤ 70000 * gap ^ 2 / (N : ℝ) := by
      have h1 : 36000 * gap ^ 2 / (N : ℝ) + 28800 * gap ^ 2 / (N : ℝ) = 64800 * (gap ^ 2 / (N : ℝ)) := by ring
      have h2 : 70000 * gap ^ 2 / (N : ℝ) = 70000 * (gap ^ 2 / (N : ℝ)) := by ring
      linarith only [h1, h2, hnn]
    linarith only [hP1, hP2, hadd]
  rw [hbias_var]
  have hnn : 0 ≤ gap ^ 2 / (N : ℝ) := by positivity
  have hadd2 : 70000 * gap ^ 2 / (N : ℝ) + 100 * gap ^ 2 / (N : ℝ) ≤ 100000 * gap ^ 2 / (N : ℝ) := by
    have h1 : 70000 * gap ^ 2 / (N : ℝ) + 100 * gap ^ 2 / (N : ℝ) = 70100 * (gap ^ 2 / (N : ℝ)) := by ring
    have h2 : 100000 * gap ^ 2 / (N : ℝ) = 100000 * (gap ^ 2 / (N : ℝ)) := by ring
    linarith only [h1, h2, hnn]
  linarith only [hvar_bd, hbias, hadd2]

noncomputable def mixVarConst : ℝ :=
  4400 * Real.sqrt (max (nashConst 2) (max (nashConst 3) (nashConst 4)))

lemma mixVarConst_pos : 0 < mixVarConst := by
  unfold mixVarConst
  have hpos : 0 < max (nashConst 2) (max (nashConst 3) (nashConst 4)) :=
    lt_of_lt_of_le (nashConst_pos 2) (le_max_left _ _)
  have : 0 < Real.sqrt (max (nashConst 2) (max (nashConst 3) (nashConst 4))) :=
    Real.sqrt_pos.mpr hpos
  positivity

theorem pi_Q_var_sub_6gap_sq (l : ℕ) (hl4 : 4 ≤ l + 3)
    (heps : (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13) ≤ 1 / 2)
    {v : ℝ} (hv : ((l : ℝ) + 3) ^ 2 ≤ v) :
    let N : ℕ := (l + 3) ^ 3
    let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
    ∑ σ : Equiv.Perm (Torus l),
      (heatOp l (permAct l) v (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ *
        (Q_var l σ - 6 * gap) ^ 2 ≤
      100000 * gap ^ 2 / (N : ℝ) +
        mixVarConst * gap ^ 2 * Real.exp (-(1 / 4 : ℝ) * gap * (v - ((l : ℝ) + 3) ^ 2)) := by
  intro N gap
  have hgap_nn : 0 ≤ gap := by dsimp [gap]; linarith [Real.cos_le_one (2 * Real.pi / ((l : ℝ) + 3))]
  let πv : Equiv.Perm (Torus l) → ℝ := fun σ =>
    (heatOp l (permAct l) v (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ
  have hπ_sum : ∑ σ : Equiv.Perm (Torus l), πv σ = 1 := pi_sum_one l v
  have hinv_lhs : ∑ σ : Equiv.Perm (Torus l), πv σ * (Q_var l σ - 6 * gap) ^ 2 =
      ∑ σ : Equiv.Perm (Torus l), πv σ * (Q_var l σ⁻¹ - 6 * gap) ^ 2 := by
    refine (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Torus l))) _ _ fun σ => ?_).symm
    change (heatOp l (permAct l) v (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ * (Q_var l σ⁻¹ - 6 * gap) ^ 2 =
      (heatOp l (permAct l) v (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ⁻¹ * (Q_var l σ⁻¹ - 6 * gap) ^ 2
    rw [pi_symm_inv]
  have hinv_u : (∑ σ : Equiv.Perm (Torus l), (Q_var l σ - 6 * gap) ^ 2) / (N.factorial : ℝ) =
      (∑ σ : Equiv.Perm (Torus l), (Q_var l σ⁻¹ - 6 * gap) ^ 2) / (N.factorial : ℝ) := by
    apply congr_arg (· / (N.factorial : ℝ))
    exact (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Torus l))) _ _ fun _ => rfl).symm
  let fE (e : Torus l × Fin 3) (σ : Equiv.Perm (Torus l)) : ℝ :=
    qEdge l e ⟨fun i => σ ((edgePair l e).1 i), σ.injective.comp (edgePair l e).2⟩
  let Mq : ℝ := 20 * gap / (N : ℝ)
  have hMq_nn : 0 ≤ Mq := by dsimp [Mq]; positivity
  have hq_abs : ∀ (e : Torus l × Fin 3) (y : OmegaK l 2), |qEdge l e y| ≤ Mq := fun e y => by
    rw [abs_of_nonneg (qEdge_nonneg l e y)]; exact qEdge_le l e y
  let Cmax : ℝ := max (nashConst 2) (max (nashConst 3) (nashConst 4))
  have hC2 : Real.sqrt (nashConst 2) ≤ Real.sqrt Cmax := Real.sqrt_le_sqrt (le_max_left _ _)
  have hC3 : Real.sqrt (nashConst 3) ≤ Real.sqrt Cmax :=
    Real.sqrt_le_sqrt (le_trans (le_max_left _ _) (le_max_right _ _))
  have hC4 : Real.sqrt (nashConst 4) ≤ Real.sqrt Cmax :=
    Real.sqrt_le_sqrt (le_trans (le_max_right _ _) (le_max_right _ _))
  let decay : ℝ := Real.exp (-(1 / 4 : ℝ) * gap * (v - ((l : ℝ) + 3) ^ 2))
  have hdecay_nn : 0 ≤ decay := (Real.exp_pos _).le
  have hlin_err : ∀ e : Torus l × Fin 3,
      |(∑ σ : Equiv.Perm (Torus l), πv σ * fE e σ) -
        (∑ σ : Equiv.Perm (Torus l), fE e σ) / (N.factorial : ℝ)| ≤
      Mq * Real.sqrt Cmax * decay := by
    intro e
    dsimp only [N]
    rw [← card_perm_torus_eq_fact l, U_eval_omegaK_card l 2 (edgePair l e) (qEdge l e)]
    have hmix := perm_k_point_mixing l 2 (by norm_num) (by omega) heps hv (edgePair l e) (qEdge l e) (hq_abs e)
    exact hmix.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC2 hMq_nn) hdecay_nn)
  have hquad_err : ∀ e₁ e₂ : Torus l × Fin 3,
      |(∑ σ : Equiv.Perm (Torus l), πv σ * (fE e₁ σ * fE e₂ σ)) -
        (∑ σ : Equiv.Perm (Torus l), fE e₁ σ * fE e₂ σ) / (N.factorial : ℝ)| ≤
      Mq ^ 2 * Real.sqrt Cmax * decay := by
    intro e₁ e₂
    let S : Finset (Torus l) :=
      {(edgePair l e₁).1 0, (edgePair l e₁).1 1, (edgePair l e₂).1 0, (edgePair l e₂).1 1}
    let kS := S.card
    have hk_ge2 : 2 ≤ kS := by
      have hsub : {(edgePair l e₁).1 0, (edgePair l e₁).1 1} ⊆ S := by
        intro u hu; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
      have hne : (edgePair l e₁).1 0 ≠ (edgePair l e₁).1 1 := fun h =>
        absurd ((edgePair l e₁).2 h) (by decide)
      have hc2 : ({(edgePair l e₁).1 0, (edgePair l e₁).1 1} : Finset (Torus l)).card = 2 :=
        Finset.card_pair hne
      exact hc2 ▸ Finset.card_le_card hsub
    have hk_le4 : kS ≤ 4 := by
      dsimp only [kS, S]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
    let eS : Fin kS ≃ { u : Torus l // u ∈ S } := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let xS : OmegaK l kS := ⟨fun i => (eS i).1, fun a b h => eS.injective (Subtype.ext h)⟩
    have hm10 : (edgePair l e₁).1 0 ∈ S := by simp [S]
    have hm11 : (edgePair l e₁).1 1 ∈ S := by simp [S]
    have hm20 : (edgePair l e₂).1 0 ∈ S := by simp [S]
    have hm21 : (edgePair l e₂).1 1 ∈ S := by simp [S]
    let i10 : Fin kS := eS.symm ⟨(edgePair l e₁).1 0, hm10⟩
    let i11 : Fin kS := eS.symm ⟨(edgePair l e₁).1 1, hm11⟩
    let i20 : Fin kS := eS.symm ⟨(edgePair l e₂).1 0, hm20⟩
    let i21 : Fin kS := eS.symm ⟨(edgePair l e₂).1 1, hm21⟩
    have hi1_ne : i10 ≠ i11 := fun h => by
      have := congr_arg (fun j => (eS j).1) h
      simp only [i10, i11, Equiv.apply_symm_apply] at this
      exact absurd ((edgePair l e₁).2 this) (by decide)
    have hi2_ne : i20 ≠ i21 := fun h => by
      have := congr_arg (fun j => (eS j).1) h
      simp only [i20, i21, Equiv.apply_symm_apply] at this
      exact absurd ((edgePair l e₂).2 this) (by decide)
    let hS : OmegaK l kS → ℝ := fun y =>
      qEdge l e₁ ⟨fun i => if i = 0 then y.1 i10 else y.1 i11, fun a b h => by
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd (y.2 h) hi1_ne
        · exact absurd (y.2 h) hi1_ne.symm
        · rfl⟩ *
      qEdge l e₂ ⟨fun i => if i = 0 then y.1 i20 else y.1 i21, fun a b h => by
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd (y.2 h) hi2_ne
        · exact absurd (y.2 h) hi2_ne.symm
        · rfl⟩
    have hhS_eq : ∀ σ : Equiv.Perm (Torus l),
        hS ⟨fun i => σ (xS.1 i), σ.injective.comp xS.2⟩ = fE e₁ σ * fE e₂ σ := by
      intro σ
      have h1 : (⟨fun i => if i = 0 then σ (xS.1 i10) else σ (xS.1 i11), fun a b h => by
          fin_cases a <;> fin_cases b
          · rfl
          · exact absurd ((σ.injective.comp xS.2) h) hi1_ne
          · exact absurd ((σ.injective.comp xS.2) h) hi1_ne.symm
          · rfl⟩ : OmegaK l 2) =
          ⟨fun i => σ ((edgePair l e₁).1 i), σ.injective.comp (edgePair l e₁).2⟩ := by
        apply Subtype.ext; funext i; fin_cases i
        · simp [xS, i10]
        · simp [xS, i11]
      have h2 : (⟨fun i => if i = 0 then σ (xS.1 i20) else σ (xS.1 i21), fun a b h => by
          fin_cases a <;> fin_cases b
          · rfl
          · exact absurd ((σ.injective.comp xS.2) h) hi2_ne
          · exact absurd ((σ.injective.comp xS.2) h) hi2_ne.symm
          · rfl⟩ : OmegaK l 2) =
          ⟨fun i => σ ((edgePair l e₂).1 i), σ.injective.comp (edgePair l e₂).2⟩ := by
        apply Subtype.ext; funext i; fin_cases i
        · simp [xS, i20]
        · simp [xS, i21]
      exact congrArg₂ (· * ·) (congrArg (qEdge l e₁) h1) (congrArg (qEdge l e₂) h2)
    have hhS_bd : ∀ y : OmegaK l kS, |hS y| ≤ Mq ^ 2 := fun y => by
      dsimp only [hS]; rw [abs_mul, sq]
      exact mul_le_mul (hq_abs e₁ _) (hq_abs e₂ _) (abs_nonneg _) hMq_nn
    have hrew1 : ∑ σ : Equiv.Perm (Torus l), πv σ * (fE e₁ σ * fE e₂ σ) =
        ∑ σ : Equiv.Perm (Torus l), πv σ * hS ⟨fun i => σ (xS.1 i), σ.injective.comp xS.2⟩ :=
      Finset.sum_congr rfl fun σ _ => by rw [hhS_eq σ]
    have hrew2 : (∑ σ : Equiv.Perm (Torus l), fE e₁ σ * fE e₂ σ) / (N.factorial : ℝ) =
        (1 / (Fintype.card (OmegaK l kS) : ℝ)) * ∑ y : OmegaK l kS, hS y := by
      have hsum_eq : ∑ σ : Equiv.Perm (Torus l), fE e₁ σ * fE e₂ σ =
          ∑ σ : Equiv.Perm (Torus l), hS ⟨fun i => σ (xS.1 i), σ.injective.comp xS.2⟩ :=
        Finset.sum_congr rfl fun σ _ => (hhS_eq σ).symm
      dsimp only [N]
      rw [← card_perm_torus_eq_fact l, hsum_eq]
      exact U_eval_omegaK_card l kS xS hS
    rw [hrew1, hrew2]
    have hmix := perm_k_point_mixing l kS (by omega) (by omega) heps hv xS hS hhS_bd
    have hCk : Real.sqrt (nashConst kS) ≤ Real.sqrt Cmax := by
      have hcases : kS = 2 ∨ kS = 3 ∨ kS = 4 := by omega
      rcases hcases with hk | hk | hk
      · rw [hk]; exact hC2
      · rw [hk]; exact hC3
      · rw [hk]; exact hC4
    exact hmix.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCk (sq_nonneg Mq)) hdecay_nn)
  have hdiff : |(∑ σ : Equiv.Perm (Torus l), πv σ * (Q_var l σ⁻¹ - 6 * gap) ^ 2) -
        (∑ σ : Equiv.Perm (Torus l), (Q_var l σ⁻¹ - 6 * gap) ^ 2) / (N.factorial : ℝ)| ≤
      mixVarConst * gap ^ 2 * decay := by
    have hcard : (Fintype.card (Equiv.Perm (Torus l)) : ℝ) = (N.factorial : ℝ) := by
      rw [Fintype.card_perm]; simp [Torus, N]
    have hNf_ne : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
    have hexp_pi : ∑ σ : Equiv.Perm (Torus l), πv σ * (Q_var l σ⁻¹ - 6 * gap) ^ 2 =
        (∑ e₁ : Torus l × Fin 3, ∑ e₂ : Torus l × Fin 3,
          ∑ σ : Equiv.Perm (Torus l), πv σ * (fE e₁ σ * fE e₂ σ)) -
        12 * gap * (∑ e : Torus l × Fin 3, ∑ σ : Equiv.Perm (Torus l), πv σ * fE e σ) +
        36 * gap ^ 2 := by
      have h1 : ∀ σ, πv σ * (Q_var l σ⁻¹ - 6 * gap) ^ 2 =
          (∑ e₁ : Torus l × Fin 3, ∑ e₂ : Torus l × Fin 3, πv σ * (fE e₁ σ * fE e₂ σ)) -
          12 * gap * (∑ e : Torus l × Fin 3, πv σ * fE e σ) + 36 * gap ^ 2 * πv σ := by
        intro σ
        have hq := Q_var_inv_eq_sum_qEdge l σ
        change πv σ * ((Q_var l σ⁻¹) - 6 * gap) ^ 2 = _
        rw [hq]
        have hsq : (∑ e : Torus l × Fin 3, fE e σ) ^ 2 =
            ∑ e₁ : Torus l × Fin 3, ∑ e₂ : Torus l × Fin 3, fE e₁ σ * fE e₂ σ := by
          rw [sq, Finset.sum_mul_sum]
        have hstep : πv σ * ((∑ e : Torus l × Fin 3, fE e σ) - 6 * gap) ^ 2 =
            πv σ * (∑ e : Torus l × Fin 3, fE e σ) ^ 2 -
            12 * gap * (πv σ * ∑ e : Torus l × Fin 3, fE e σ) + 36 * gap ^ 2 * πv σ := by ring
        have hA : πv σ * ∑ e₁ : Torus l × Fin 3, ∑ e₂ : Torus l × Fin 3, fE e₁ σ * fE e₂ σ =
            ∑ e₁ : Torus l × Fin 3, ∑ e₂ : Torus l × Fin 3, πv σ * (fE e₁ σ * fE e₂ σ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e₁ _; rw [Finset.mul_sum]
        rw [hstep, hsq, hA, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hT1 : ∑ σ : Equiv.Perm (Torus l), ∑ e₁ : Torus l × Fin 3, ∑ e₂ : Torus l × Fin 3,
            πv σ * (fE e₁ σ * fE e₂ σ) =
          ∑ e₁ : Torus l × Fin 3, ∑ e₂ : Torus l × Fin 3,
            ∑ σ : Equiv.Perm (Torus l), πv σ * (fE e₁ σ * fE e₂ σ) := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e₁ _; rw [Finset.sum_comm]
      have hT2 : ∑ σ : Equiv.Perm (Torus l), 12 * gap * ∑ e : Torus l × Fin 3, πv σ * fE e σ =
          12 * gap * ∑ e : Torus l × Fin 3, ∑ σ : Equiv.Perm (Torus l), πv σ * fE e σ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      have hT3 : ∑ σ : Equiv.Perm (Torus l), 36 * gap ^ 2 * πv σ = 36 * gap ^ 2 := by
        rw [← Finset.mul_sum, hπ_sum, mul_one]
      rw [hT1, hT2, hT3]
    have hexp_u : (∑ σ : Equiv.Perm (Torus l), (Q_var l σ⁻¹ - 6 * gap) ^ 2) / (N.factorial : ℝ) =
        (∑ e₁ : Torus l × Fin 3, ∑ e₂ : Torus l × Fin 3,
          (∑ σ : Equiv.Perm (Torus l), fE e₁ σ * fE e₂ σ) / (N.factorial : ℝ)) -
        12 * gap * (∑ e : Torus l × Fin 3, (∑ σ : Equiv.Perm (Torus l), fE e σ) / (N.factorial : ℝ)) +
        36 * gap ^ 2 := by
      have h1 : ∀ σ, (Q_var l σ⁻¹ - 6 * gap) ^ 2 =
          (∑ e₁ : Torus l × Fin 3, ∑ e₂ : Torus l × Fin 3, fE e₁ σ * fE e₂ σ) -
          12 * gap * (∑ e : Torus l × Fin 3, fE e σ) + 36 * gap ^ 2 := by
        intro σ
        rw [Q_var_inv_eq_sum_qEdge l σ]
        have hsq : (∑ e : Torus l × Fin 3, fE e σ) ^ 2 =
            ∑ e₁ : Torus l × Fin 3, ∑ e₂ : Torus l × Fin 3, fE e₁ σ * fE e₂ σ := by
          rw [sq, Finset.sum_mul_sum]
        change ((∑ e : Torus l × Fin 3, fE e σ) - 6 * gap) ^ 2 = _
        linarith [show ((∑ e : Torus l × Fin 3, fE e σ) - 6 * gap) ^ 2 =
          (∑ e : Torus l × Fin 3, fE e σ) ^ 2 - 12 * gap * (∑ e : Torus l × Fin 3, fE e σ) + 36 * gap ^ 2 by ring]
      rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_add_distrib, Finset.sum_sub_distrib, add_div, sub_div]
      have hT1 : (∑ σ : Equiv.Perm (Torus l), ∑ e₁ : Torus l × Fin 3, ∑ e₂ : Torus l × Fin 3,
            fE e₁ σ * fE e₂ σ) / (N.factorial : ℝ) =
          ∑ e₁ : Torus l × Fin 3, ∑ e₂ : Torus l × Fin 3,
            (∑ σ : Equiv.Perm (Torus l), fE e₁ σ * fE e₂ σ) / (N.factorial : ℝ) := by
        rw [Finset.sum_comm, Finset.sum_div]
        apply Finset.sum_congr rfl; intro e₁ _
        rw [Finset.sum_comm, Finset.sum_div]
      have hT2 : (∑ σ : Equiv.Perm (Torus l), 12 * gap * ∑ e : Torus l × Fin 3, fE e σ) / (N.factorial : ℝ) =
          12 * gap * ∑ e : Torus l × Fin 3, (∑ σ : Equiv.Perm (Torus l), fE e σ) / (N.factorial : ℝ) := by
        rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm, Finset.sum_div]
      have hT3 : (∑ _σ : Equiv.Perm (Torus l), (36 * gap ^ 2 : ℝ)) / (N.factorial : ℝ) = 36 * gap ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_div_cancel_left₀ _ hNf_ne]
      rw [hT1, hT2, hT3]
    rw [hexp_pi, hexp_u]
    have hrew : ((∑ e₁ : Torus l × Fin 3, ∑ e₂ : Torus l × Fin 3,
          ∑ σ : Equiv.Perm (Torus l), πv σ * (fE e₁ σ * fE e₂ σ)) -
        12 * gap * (∑ e : Torus l × Fin 3, ∑ σ : Equiv.Perm (Torus l), πv σ * fE e σ) + 36 * gap ^ 2) -
        ((∑ e₁ : Torus l × Fin 3, ∑ e₂ : Torus l × Fin 3,
          (∑ σ : Equiv.Perm (Torus l), fE e₁ σ * fE e₂ σ) / (N.factorial : ℝ)) -
        12 * gap * (∑ e : Torus l × Fin 3, (∑ σ : Equiv.Perm (Torus l), fE e σ) / (N.factorial : ℝ)) + 36 * gap ^ 2) =
        (∑ e₁ : Torus l × Fin 3, ∑ e₂ : Torus l × Fin 3,
          ((∑ σ : Equiv.Perm (Torus l), πv σ * (fE e₁ σ * fE e₂ σ)) -
            (∑ σ : Equiv.Perm (Torus l), fE e₁ σ * fE e₂ σ) / (N.factorial : ℝ))) -
        12 * gap * (∑ e : Torus l × Fin 3,
          ((∑ σ : Equiv.Perm (Torus l), πv σ * fE e σ) -
            (∑ σ : Equiv.Perm (Torus l), fE e σ) / (N.factorial : ℝ))) := by
      simp_rw [Finset.sum_sub_distrib]; ring
    rw [hrew]
    have hE_card : (Fintype.card (Torus l × Fin 3) : ℝ) = 3 * (N : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      have hT : Fintype.card (Torus l) = N := by simp [Torus, N]
      rw [hT]; push_cast; ring
    have hB1 : |∑ e₁ : Torus l × Fin 3, ∑ e₂ : Torus l × Fin 3,
        ((∑ σ : Equiv.Perm (Torus l), πv σ * (fE e₁ σ * fE e₂ σ)) -
          (∑ σ : Equiv.Perm (Torus l), fE e₁ σ * fE e₂ σ) / (N.factorial : ℝ))| ≤
        3600 * Real.sqrt Cmax * gap ^ 2 * decay := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 := Finset.sum_le_sum fun e₁ (_ : e₁ ∈ Finset.univ) =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e₂ (_ : e₂ ∈ Finset.univ) => hquad_err e₁ e₂)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hE_card] at h1
      refine h1.trans (le_of_eq ?_)
      dsimp only [Mq]; have hN_ne : (N : ℝ) ≠ 0 := by dsimp [N]; positivity
      field_simp; ring
    have hB2 : |12 * gap * ∑ e : Torus l × Fin 3,
        ((∑ σ : Equiv.Perm (Torus l), πv σ * fE e σ) -
          (∑ σ : Equiv.Perm (Torus l), fE e σ) / (N.factorial : ℝ))| ≤
        720 * Real.sqrt Cmax * gap ^ 2 * decay := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 12 * gap)]
      have h1 := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hlin_err e)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hE_card] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 12 * gap)
      refine h2.trans (le_of_eq ?_)
      dsimp only [Mq]; have hN_ne : (N : ℝ) ≠ 0 := by dsimp [N]; positivity
      field_simp; ring
    have htri := (abs_sub _ _).trans (add_le_add hB1 hB2)
    refine htri.trans ?_
    dsimp only [mixVarConst, Cmax]
    have hnn : 0 ≤ Real.sqrt (max (nashConst 2) (max (nashConst 3) (nashConst 4))) * gap ^ 2 * decay := by
      positivity
    linarith
  have hU := U_Q_var_sub_6gap_sq l
  have hle_diff := (le_abs_self _).trans hdiff
  change ∑ σ : Equiv.Perm (Torus l), πv σ * (Q_var l σ - 6 * gap) ^ 2 ≤ _
  rw [hinv_lhs]
  dsimp only [N, gap] at hU hinv_u hle_diff ⊢
  linarith

end CarreDuChamp

end FerroPermCmp
