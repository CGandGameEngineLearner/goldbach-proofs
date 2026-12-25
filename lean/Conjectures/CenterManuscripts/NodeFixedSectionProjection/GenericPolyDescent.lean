import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.GenericPolyTrans

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve

private lemma finsupp_sum_single_apply {α β : Type} [DecidableEq α] [AddCommMonoid β]
    (s : Finset α) (f : α → β) (Q : α) :
    (∑ R ∈ s, Finsupp.single R (f R)) Q = ∑ R ∈ s, Finsupp.single R (f R) Q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

private lemma deg_single_one {k F : Type} [Field k] [Field F] [Algebra k F] [IsFunctionField k F]
    (P : Place k F) (n : ℤ) :
    Divisor.deg (Finsupp.single P n : Divisor k F) = n * P.deg := by
  change Finsupp.weight (fun Q : Place k F => (Q.deg : ℤ)) (Finsupp.single P n) = n * P.deg
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

set_option maxHeartbeats 1600000 in
/-- Unified main theorem for `4 ≤ n`: produces `m`, `b ≠ 0`, `g_R`, such that for
`T = {g_R, ∂₀g_R, ∂₁g_R}` and `J = span T` over `F = FractionRing (ℚ[X_0..X_{m-1}])`,
we have `J.IsPrime`, `IsDomain (F[X₀, X₁] ⧸ J)`, `FiniteDimensional F (F[X₀, X₁] ⧸ J)`,
`finrank F (F[X₀, X₁] ⧸ J) = N`, `W.Finite ∧ W.Nonempty ∧ W.ncard = N` (over `AlgebraicClosure F`),
and for every `x : Fin m → ℚ` with `eval x b ≠ 0`, there exists `w` satisfying `target l B n e w`
with `map (algebraMap ℚ K) (map (eval x) g_R) = C c * polyK w` (`c ≠ 0`). -/
lemma node_projection_main {l : Input} {B : List (ℚ × ℚ)} {e : Bool}
    (hl : one l) (hB_nd : B.Nodup) (hB_mem : ∀ u ∈ B, u ∈ Z l)
    (he0 : e = false → B = []) (he1 : e = true → ∀ u, ¬ bad l u)
    (hn4 : 4 ≤ (poly l).totalDegree + B.length) :
    let n := (poly l).totalDegree + B.length
    let N := n * (n - 3) / 2
    ∃ m : ℕ,
      let R := MvPolynomial (Fin m) ℚ
      let F := FractionRing R
      ∃ (b : R) (g : MvPolynomial (Fin 2) R),
        let T : Finset (MvPolynomial (Fin 2) R) :=
          insert g (Finset.univ.image (fun i : Fin 2 => MvPolynomial.pderiv i g))
        let J : Ideal (MvPolynomial (Fin 2) F) :=
          Ideal.span ((MvPolynomial.map (algebraMap R F)) '' (↑T : Set (MvPolynomial (Fin 2) R)))
        let D := MvPolynomial (Fin 2) F ⧸ J
        let L := AlgebraicClosure F
        let W : Set (L × L) :=
          {u | ∀ f ∈ T, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.map (algebraMap R F) f) = 0}
        b ≠ 0 ∧ J.IsPrime ∧ IsDomain D ∧ FiniteDimensional F D ∧ Module.finrank F D = N ∧
        W.Finite ∧ W.Nonempty ∧ W.ncard = N ∧
        ∀ x : Fin m → ℚ, MvPolynomial.eval x b ≠ 0 →
          ∃ w : Input, target l B n e w ∧
            ∃ c : K, c ≠ 0 ∧
              MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.map (MvPolynomial.eval x) g) =
                MvPolynomial.C c * polyK w := by
  classical
  let n := (poly l).totalDegree + B.length
  let N := n * (n - 3) / 2
  obtain ⟨F₀, instF0, instA0, instFF0, instIC0, x₀, x₁, hm₀,
      E_K, instFK, instAK, instA0K, instFFK, hExtK, S_B, g,
      hgenK, hmK, _, hSB_cov_iff, hSB_bij, hD_deg, hD_nn, hSB_disj_H, hg0_fn, hg_li, hD_span⟩ :=
    exists_rat_basis_LD hl hB_nd hB_mem he0 he1
  letI := instF0; letI := instA0; letI := instFF0; letI := instIC0
  letI := instFK; letI := instAK; letI := instA0K; letI := instFFK
  let jK := algebraMap F₀ E_K
  let x₀K : E_K := jK x₀
  let x₁K : E_K := jK x₁
  let H_infK : Divisor K E_K :=
    ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)))
  let D_K : Divisor K E_K := H_infK + ∑ P ∈ S_B, Finsupp.single P 1
  have hH_apply (P : Place K E_K) : H_infK P = max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)) := by
    let S_inf := (poles K x₀K).support ∪ (poles K x₁K).support
    dsimp only [H_infK]
    rw [finsum_eq_sum_of_support_subset _ (s := S_inf) fun Q hQ => by
      rw [Function.mem_support] at hQ; by_contra hn; apply hQ
      have a0 : 0 ≤ Q.ord x₀K := by by_contra hlt; exact hn (Finset.mem_union_left _ (by simp [poles_apply, not_le.mp hlt]))
      have a1 : 0 ≤ Q.ord x₁K := by by_contra hlt; exact hn (Finset.mem_union_right _ (by simp [poles_apply, not_le.mp hlt]))
      simp [a0, a1]]
    rw [finsupp_sum_single_apply]
    by_cases hP : P ∈ S_inf
    · rw [Finset.sum_eq_single P (fun Q _ hne => by simp [hne]) (fun hn => (hn hP).elim),
        Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun Q hQ => by simp [show Q ≠ P from fun he => hP (he ▸ hQ)]]
      have a0 : 0 ≤ P.ord x₀K := by by_contra hlt; exact hP (Finset.mem_union_left _ (by simp [poles_apply, not_le.mp hlt]))
      have a1 : 0 ≤ P.ord x₁K := by by_contra hlt; exact hP (Finset.mem_union_right _ (by simp [poles_apply, not_le.mp hlt]))
      simp [a0, a1]
  have hSB_fin : ∀ P ∈ S_B, P.1 x₀K ≤ 1 ∧ P.1 x₁K ≤ 1 := fun P hP => by
    have hnot := hSB_disj_H P hP
    have h0 : H_infK P = 0 := Finsupp.notMem_support_iff.mp hnot
    rw [hH_apply] at h0
    exact ⟨P.valuation_le_one_iff.mpr (by omega), P.valuation_le_one_iff.mpr (by omega)⟩
  have hSB_cov : ∀ P ∈ S_B, ∃ u ∈ B,
      P ∈ fibre K x₀K (algebraMap ℚ K u.1) ∧ P ∈ fibre K x₁K (algebraMap ℚ K u.2) :=
    fun P hP => (hSB_cov_iff P).mp hP
  have hg0 : g ⟨0, by omega⟩ = 1 := hg0_fn (by omega)
  have hD_ell_sub : ∀ P ∈ D_K.support, ∃ i : Fin n, jK (g i) ≠ 0 ∧ P.ord (jK (g i)) = -D_K P := by
    intro P hPD
    have hrr1 : (D_K.ell : ℤ) = D_K.deg := by
      have := ell_sub_eq_of_genus_one hgenK (D := D_K) (E := 0) (by rw [map_zero, sub_zero, hD_deg]; omega)
      simpa using this
    have hrr2 : ((D_K - Finsupp.single P 1).ell : ℤ) = D_K.deg - 1 := by
      have := ell_sub_eq_of_genus_one hgenK (D := D_K) (E := (Finsupp.single P 1 : Divisor K E_K))
        (by rw [hD_deg, deg_single_one, P.deg_eq_one]; simp; omega)
      rw [deg_single_one, P.deg_eq_one] at this; simpa using this
    have hlt : Module.finrank K (D_K - Finsupp.single P 1).sections < Module.finrank K D_K.sections := by
      change (D_K - Finsupp.single P 1).ell < D_K.ell; omega
    have hsub_sec : (D_K - Finsupp.single P 1).sections ≤ D_K.sections := fun f hf => by
      by_cases hf0 : f = 0
      · rw [hf0]; exact Submodule.zero_mem _
      · intro Q
        have hQ := hf Q
        have hle_D : (D_K - Finsupp.single P 1 : Divisor K E_K) Q ≤ D_K Q := by
          by_cases hQP : Q = P
          · subst hQP; simp only [Finsupp.sub_apply, Finsupp.single_eq_same]; omega
          · simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne hQP, sub_zero]; rfl
        exact hQ.trans (WithZero.exp_le_exp.mpr hle_D)
    have hne_sec : (D_K - Finsupp.single P 1).sections ≠ D_K.sections := fun he => by
      rw [he] at hlt; exact lt_irrefl _ hlt
    by_contra hall; push Not at hall
    have hle_sec : D_K.sections ≤ (D_K - Finsupp.single P 1).sections := by
      rw [← hD_span]; refine Submodule.span_le.mpr fun _ ⟨i, hi⟩ => ?_
      rw [← hi]; by_cases h0 : jK (g i) = 0
      · change jK (g i) ∈ (D_K - Finsupp.single P 1).sections
        rw [h0]; exact Submodule.zero_mem _
      · intro Q
        have hmem_D : jK (g i) ∈ D_K.sections := by
          rw [← hD_span]; exact Submodule.subset_span ⟨i, rfl⟩
        have hQ := hmem_D Q
        by_cases hQP : Q = P
        · subst hQP
          rw [Q.valuation_eq_exp_neg_ord h0, WithZero.exp_le_exp] at hQ ⊢
          have hord_ne : Q.ord (jK (g i)) ≠ -D_K Q := hall i h0
          simp only [Finsupp.sub_apply, Finsupp.single_eq_same]; omega
        · simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne hQP, sub_zero]; exact hQ
    exact hne_sec (le_antisymm hsub_sec hle_sec)
  -- Call generic_poly_exists!
  obtain ⟨E_L, instFL, instAL, instAKL, instFFL, hExtL, g_R, d₀, hd₀_ne, hg_tot, hg_lead,
      hg_irr, hg_eval, hgL_ev, hgL_lead, hab_ind⟩ :=
    generic_poly_exists hl hB_nd hB_mem he0 he1 hn4 hm₀ hExtK hgenK hmK hD_deg hD_span hg_li hg0 hSB_fin
  letI := instFL; letI := instAL; letI := instAKL; letI := instFFL
  let R := MvPolynomial (Fin (2 * n)) ℚ
  let F := FractionRing R
  let R_K := MvPolynomial (Fin (2 * n)) K
  let F_K := FractionRing R_K
  let L' := AlgebraicClosure F_K
  haveI : CharZero L' := Algebra.charZero_of_charZero K L'
  let a : Fin n → L' := fun i => algebraMap R_K L' (X ⟨i.val, by omega⟩)
  let b_vec : Fin n → L' := fun i => algebraMap R_K L' (X ⟨n + i.val, by omega⟩)
  let jL := algebraMap E_K E_L
  let gL : Fin n → E_L := fun i => jL (jK (g i))
  let s₁ : E_L := ∑ i : Fin n, algebraMap L' E_L (a i) * gL i
  let s₂ : E_L := ∑ i : Fin n, algebraMap L' E_L (b_vec i) * gL i
  let g_L : MvPolynomial (Fin 2) L' := MvPolynomial.map (algebraMap R_K L')
    (MvPolynomial.map (MvPolynomial.map (algebraMap ℚ K)) g_R)
  -- Call generic_proj_general_position_proved on the SAME E_L!
  obtain ⟨liftPlace, hgenL, hDL_deg, hp1, hp2, hdist_ratios, hsub_ord, hno_cusp, hno_vert, hno_tac, hno_triple, hbir⟩ :=
    generic_proj_general_position_proved hl hB_nd hB_mem he0 he1 hn4 hm₀ hExtK hgenK hmK
      hD_deg hD_span hg_li hg0 hSB_fin hExtL a b_vec hab_ind
  let H_infL : Divisor L' E_L :=
    ∑ᶠ P : Place L' E_L, Finsupp.single P (max (0 : ℤ) (max (-P.ord (jL x₀K)) (-P.ord (jL x₁K))))
  let D_L : Divisor L' E_L := H_infL + ∑ P ∈ S_B.image liftPlace, Finsupp.single P 1
  have hgL_tot : ∀ s ∈ g_L.support, s 0 + s 1 ≤ n := fun s hs =>
    hg_tot s (by
      rw [MvPolynomial.mem_support_iff] at hs ⊢; intro h0; apply hs; simp [g_L, MvPolynomial.coeff_map, h0])
  -- Call generic_poly_nodes_and_hessian!
  obtain ⟨hW'_fin, hW'_ne, hW'_card, hW'_to_double, hW'_from_double, hHess⟩ :=
    generic_poly_nodes_and_hessian hgenL hn4 hDL_deg hp1 hp2 hdist_ratios hsub_ord
      hno_cusp hno_vert hno_tac hno_triple hbir g_L hgL_tot hgL_lead hgL_ev
  let W' : Set (L' × L') := {w | aeval ![w.1, w.2] g_L = 0 ∧
    aeval ![w.1, w.2] (pderiv 0 g_L) = 0 ∧ aeval ![w.1, w.2] (pderiv 1 g_L) = 0}
  -- Apply node_ideal_eq_iInf_and_finrank!
  obtain ⟨hJL_eq, hJL_fd, hJL_fin⟩ :=
    node_ideal_eq_iInf_and_finrank g_L rfl hW'_fin hHess
  -- Map ι : F →+* L' via F → F_K → L'!
  let ι_R : R →+* R_K := MvPolynomial.map (algebraMap ℚ K)
  have hιR_inj : Function.Injective ι_R := MvPolynomial.map_injective _ (algebraMap ℚ K).injective
  let ι_F : F →+* F_K := IsFractionRing.lift (g := (algebraMap R_K F_K).comp ι_R)
    ((IsFractionRing.injective R_K F_K).comp hιR_inj)
  let ι : F →+* L' := (algebraMap F_K L').comp ι_F
  let T : Finset (MvPolynomial (Fin 2) R) :=
    insert g_R (Finset.univ.image (fun i : Fin 2 => MvPolynomial.pderiv i g_R))
  let T_F : Finset (MvPolynomial (Fin 2) F) := T.image (MvPolynomial.map (algebraMap R F))
  let J : Ideal (MvPolynomial (Fin 2) F) :=
    Ideal.span ((MvPolynomial.map (algebraMap R F)) '' (↑T : Set (MvPolynomial (Fin 2) R)))
  have hJ_span_TF : J = Ideal.span (T_F : Set (MvPolynomial (Fin 2) F)) := by
    simp [J, T_F, Finset.coe_image]
  have hcomp_R : ι.comp (algebraMap R F) = (algebraMap R_K L').comp ι_R := by
    apply RingHom.ext; intro r
    change algebraMap F_K L' (ι_F (algebraMap R F r)) = _
    rw [IsFractionRing.lift_algebraMap]
    exact (IsScalarTower.algebraMap_apply R_K F_K L' (ι_R r)).symm
  have hmap_gR : MvPolynomial.map ι (MvPolynomial.map (algebraMap R F) g_R) = g_L := by
    rw [MvPolynomial.map_map, hcomp_R, ← MvPolynomial.map_map]
  have hmap_pd (i : Fin 2) :
      MvPolynomial.map ι (MvPolynomial.map (algebraMap R F) (pderiv i g_R)) = pderiv i g_L := by
    rw [MvPolynomial.map_map, hcomp_R, ← MvPolynomial.map_map,
      MvPolynomial.pderiv_map, MvPolynomial.pderiv_map]
  have hJL_map_eq : J.map (MvPolynomial.map ι) = Ideal.span {g_L, pderiv 0 g_L, pderiv 1 g_L} := by
    rw [show J = Ideal.span ((MvPolynomial.map (algebraMap R F)) '' (↑T : Set _)) from rfl,
      Ideal.map_span, ← Set.image_comp]
    congr 1; ext p; simp only [Set.mem_image, Function.comp_apply, Finset.mem_coe, T,
      Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨q, rfl | ⟨i, rfl⟩, rfl⟩
      · left; exact hmap_gR
      · fin_cases i
        · right; left; exact hmap_pd 0
        · right; right; exact hmap_pd 1
    · rintro (rfl | rfl | rfl)
      · exact ⟨g_R, Or.inl rfl, hmap_gR⟩
      · exact ⟨pderiv 0 g_R, Or.inr ⟨0, rfl⟩, hmap_pd 0⟩
      · exact ⟨pderiv 1 g_R, Or.inr ⟨1, rfl⟩, hmap_pd 1⟩
  -- Prove hsep_pts and hDL_reg_g for aut_transitive_on_nodes!
  have hH_infL_nn (P : Place L' E_L) : 0 ≤ H_infL P := by
    let S_inf := (poles L' (jL x₀K)).support ∪ (poles L' (jL x₁K)).support
    dsimp only [H_infL]
    rw [finsum_eq_sum_of_support_subset _ (s := S_inf) fun Q hQ => by
      rw [Function.mem_support] at hQ; by_contra hn; apply hQ
      have a0 : 0 ≤ Q.ord (jL x₀K) := by by_contra hlt; exact hn (Finset.mem_union_left _ (by simp [poles_apply, not_le.mp hlt]))
      have a1 : 0 ≤ Q.ord (jL x₁K) := by by_contra hlt; exact hn (Finset.mem_union_right _ (by simp [poles_apply, not_le.mp hlt]))
      simp [a0, a1]]
    rw [finsupp_sum_single_apply]
    by_cases hP : P ∈ S_inf
    · rw [Finset.sum_eq_single P (fun Q _ hne' => by simp [hne']) (fun hn => (hn hP).elim),
        Finsupp.single_eq_same]; exact le_max_left _ _
    · rw [Finset.sum_eq_zero fun Q hQ => by simp [show Q ≠ P from fun he => hP (he ▸ hQ)]]
  have hDL_span : Submodule.span L' (Set.range gL) = D_L.sections := by
    obtain ⟨liftPlace', _, _, _, _, _, _, _, _, hDL'_deg, _, hDL'_span⟩ :=
      base_change_LD hExtL hgenK (by omega : 3 ≤ n) (by simpa [x₀K, x₁K, jK, H_infK, D_K, n] using hD_deg)
        (by simpa [x₀K, x₁K, jK, H_infK, D_K] using hD_span) hg_li hSB_fin
    let D_L' : Divisor L' E_L := H_infL + ∑ P ∈ S_B.image liftPlace', Finsupp.single P 1
    have hDL'_span' : Submodule.span L' (Set.range gL) = D_L'.sections := hDL'_span
    have hDL'_nn (P : Place L' E_L) : 0 ≤ D_L' P := by
      have h2 : 0 ≤ (∑ Q ∈ S_B.image liftPlace', Finsupp.single Q (1 : ℤ)) P := by
        rw [finsupp_sum_single_apply]
        exact Finset.sum_nonneg fun Q _ => by by_cases h : Q = P <;> simp [h]
      change 0 ≤ H_infL P + (∑ Q ∈ S_B.image liftPlace', Finsupp.single Q (1 : ℤ)) P
      have := hH_infL_nn P; omega
    have hs1_ne : s₁ ≠ 0 := fun h0 => by
      have hd := congrArg Divisor.deg hp1
      change Divisor.deg (poles L' s₁) = Divisor.deg D_L at hd
      rw [h0, show poles L' (0 : E_L) = 0 by ext Q; simp [poles_apply], map_zero, hDL_deg] at hd; omega
    have hs1_mem : s₁ ∈ D_L'.sections := by
      rw [← hDL'_span']
      exact Submodule.sum_mem _ fun i _ => by
        rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨i, rfl⟩)
    have hle_D (P : Place L' E_L) : D_L P ≤ D_L' P := by
      have h1 := hs1_mem P
      rw [P.valuation_eq_exp_neg_ord hs1_ne, WithZero.exp_le_exp] at h1
      have hpe : D_L P = (poles L' s₁) P := congrArg (fun D : Divisor L' E_L => D P) hp1.symm
      rw [hpe, poles_apply]
      exact max_le (by omega) (hDL'_nn P)
    have hdiff_deg : Divisor.deg (D_L' - D_L) = 0 := by
      rw [map_sub, show Divisor.deg D_L' = (n : ℤ) from hDL'_deg, hDL_deg, sub_self]
    have hDL_eq : D_L = D_L' := by
      ext P
      have hnn_all : ∀ Q ∈ (D_L' - D_L).support, 0 ≤ (D_L' - D_L) Q * Q.deg := fun Q _ =>
        mul_nonneg (by simp only [Finsupp.sub_apply]; have := hle_D Q; omega) (by rw [Q.deg_eq_one]; norm_num)
      rw [show Divisor.deg (D_L' - D_L) = ∑ Q ∈ (D_L' - D_L).support, (D_L' - D_L) Q * Q.deg by
        change Finsupp.weight (fun Q : Place L' E_L => (Q.deg : ℤ)) (D_L' - D_L) = _
        simp [Finsupp.weight_apply, Finsupp.sum]] at hdiff_deg
      by_cases hPs : P ∈ (D_L' - D_L).support
      · have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_all).mp hdiff_deg P hPs
        rw [P.deg_eq_one] at h0; simp only [Finsupp.sub_apply, Nat.cast_one, mul_one] at h0; omega
      · have h0 := Finsupp.notMem_support_iff.mp hPs; simp only [Finsupp.sub_apply] at h0; omega
    rw [hDL_eq]; exact hDL'_span'
  have hsep_pts : ∀ P₁ P₂ : Place L' E_L, P₁ ≠ P₂ →
      (∀ i : Fin n, P₁.1 (gL i) ≤ 1) → (∀ i : Fin n, P₂.1 (gL i) ≤ 1) →
      ∃ i : Fin n, P₁.value (gL i) ≠ P₂.value (gL i) := by
    intro P₁ P₂ hne hP1 hP2
    have hP1_D : D_L P₁ = 0 := by
      by_contra hnz
      have hnn : 0 ≤ D_L P₁ := by
        have h1 := hH_infL_nn P₁
        have h2 : 0 ≤ (∑ P ∈ S_B.image liftPlace, Finsupp.single P (1 : ℤ)) P₁ := by
          rw [finsupp_sum_single_apply]
          exact Finset.sum_nonneg fun P _ => by by_cases h : P = P₁ <;> simp [h]
        change 0 ≤ H_infL P₁ + (∑ P ∈ S_B.image liftPlace, Finsupp.single P (1 : ℤ)) P₁; omega
      have hpos : 1 ≤ D_L P₁ := by omega
      have hrr1 : (D_L.ell : ℤ) = D_L.deg := by
        have := ell_sub_eq_of_genus_one hgenL (D := D_L) (E := 0) (by rw [map_zero, sub_zero, hDL_deg]; omega)
        simpa using this
      have hrr2 : ((D_L - Finsupp.single P₁ 1).ell : ℤ) = D_L.deg - 1 := by
        have := ell_sub_eq_of_genus_one hgenL (D := D_L) (E := (Finsupp.single P₁ 1 : Divisor L' E_L))
          (by rw [hDL_deg, deg_single_one, P₁.deg_eq_one]; simp; omega)
        rw [deg_single_one, P₁.deg_eq_one] at this; simpa using this
      have hlt : Module.finrank L' (D_L - Finsupp.single P₁ 1).sections < Module.finrank L' D_L.sections := by
        change (D_L - Finsupp.single P₁ 1).ell < D_L.ell; omega
      have hle_sec : D_L.sections ≤ (D_L - Finsupp.single P₁ 1).sections := by
        rw [← hDL_span]; refine Submodule.span_le.mpr fun _ ⟨i, hi⟩ => ?_
        rw [← hi]; by_cases h0 : gL i = 0
        · rw [h0]; exact Submodule.zero_mem _
        · intro Q
          have hmem : gL i ∈ D_L.sections := by rw [← hDL_span]; exact Submodule.subset_span ⟨i, rfl⟩
          have hQ := hmem Q
          by_cases hQP : Q = P₁
          · subst hQP
            rw [Q.valuation_eq_exp_neg_ord h0, WithZero.exp_le_exp]
            have hord0 : 0 ≤ Q.ord (gL i) := Q.valuation_le_one_iff.mp (hP1 i)
            simp only [Finsupp.sub_apply, Finsupp.single_eq_same]; omega
          · simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne hQP, sub_zero]; exact hQ
      have := Submodule.finrank_mono hle_sec; omega
    have hP2_D : D_L P₂ = 0 := by
      by_contra hnz
      have hnn : 0 ≤ D_L P₂ := by
        have h1 := hH_infL_nn P₂
        have h2 : 0 ≤ (∑ P ∈ S_B.image liftPlace, Finsupp.single P (1 : ℤ)) P₂ := by
          rw [finsupp_sum_single_apply]
          exact Finset.sum_nonneg fun P _ => by by_cases h : P = P₂ <;> simp [h]
        change 0 ≤ H_infL P₂ + (∑ P ∈ S_B.image liftPlace, Finsupp.single P (1 : ℤ)) P₂; omega
      have hpos : 1 ≤ D_L P₂ := by omega
      have hrr1 : (D_L.ell : ℤ) = D_L.deg := by
        have := ell_sub_eq_of_genus_one hgenL (D := D_L) (E := 0) (by rw [map_zero, sub_zero, hDL_deg]; omega)
        simpa using this
      have hrr2 : ((D_L - Finsupp.single P₂ 1).ell : ℤ) = D_L.deg - 1 := by
        have := ell_sub_eq_of_genus_one hgenL (D := D_L) (E := (Finsupp.single P₂ 1 : Divisor L' E_L))
          (by rw [hDL_deg, deg_single_one, P₂.deg_eq_one]; simp; omega)
        rw [deg_single_one, P₂.deg_eq_one] at this; simpa using this
      have hlt : Module.finrank L' (D_L - Finsupp.single P₂ 1).sections < Module.finrank L' D_L.sections := by
        change (D_L - Finsupp.single P₂ 1).ell < D_L.ell; omega
      have hle_sec : D_L.sections ≤ (D_L - Finsupp.single P₂ 1).sections := by
        rw [← hDL_span]; refine Submodule.span_le.mpr fun _ ⟨i, hi⟩ => ?_
        rw [← hi]; by_cases h0 : gL i = 0
        · rw [h0]; exact Submodule.zero_mem _
        · intro Q
          have hmem : gL i ∈ D_L.sections := by rw [← hDL_span]; exact Submodule.subset_span ⟨i, rfl⟩
          have hQ := hmem Q
          by_cases hQP : Q = P₂
          · subst hQP
            rw [Q.valuation_eq_exp_neg_ord h0, WithZero.exp_le_exp]
            have hord0 : 0 ≤ Q.ord (gL i) := Q.valuation_le_one_iff.mp (hP2 i)
            simp only [Finsupp.sub_apply, Finsupp.single_eq_same]; omega
          · simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne hQP, sub_zero]; exact hQ
      have := Submodule.finrank_mono hle_sec; omega
    have hrr1 : ((D_L - Finsupp.single P₁ 1).ell : ℤ) = D_L.deg - 1 := by
      have := ell_sub_eq_of_genus_one hgenL (D := D_L) (E := (Finsupp.single P₁ 1 : Divisor L' E_L))
        (by rw [hDL_deg, deg_single_one, P₁.deg_eq_one]; simp; omega)
      rw [deg_single_one, P₁.deg_eq_one] at this; simpa using this
    have hrr2 : ((D_L - Finsupp.single P₁ 1 - Finsupp.single P₂ 1).ell : ℤ) = D_L.deg - 2 := by
      have hdeg2 : Divisor.deg (Finsupp.single P₁ 1 + Finsupp.single P₂ 1 : Divisor L' E_L) = 2 := by
        rw [map_add, deg_single_one, deg_single_one, P₁.deg_eq_one, P₂.deg_eq_one]; norm_num
      have := ell_sub_eq_of_genus_one hgenL (D := D_L) (E := (Finsupp.single P₁ 1 + Finsupp.single P₂ 1 : Divisor L' E_L))
        (by rw [hDL_deg, hdeg2]; omega)
      rw [hdeg2] at this
      rw [sub_sub]; exact this
    have hlt : Module.finrank L' (D_L - Finsupp.single P₁ 1 - Finsupp.single P₂ 1).sections <
        Module.finrank L' (D_L - Finsupp.single P₁ 1).sections := by
      change (D_L - Finsupp.single P₁ 1 - Finsupp.single P₂ 1).ell < (D_L - Finsupp.single P₁ 1).ell; omega
    have hnot_le : ¬ (D_L - Finsupp.single P₁ 1).sections ≤ (D_L - Finsupp.single P₁ 1 - Finsupp.single P₂ 1).sections :=
      fun hle => not_lt_of_ge (Submodule.finrank_mono hle) hlt
    obtain ⟨f, hf1, hf2⟩ := SetLike.not_le_iff_exists.mp hnot_le
    have hf_ne : f ≠ 0 := fun h0 => hf2 (by rw [h0]; exact Submodule.zero_mem _)
    have hf_D : f ∈ D_L.sections := fun Q => by
      have hQ := hf1 Q
      have hle_D : (D_L - Finsupp.single P₁ 1 : Divisor L' E_L) Q ≤ D_L Q := by
        by_cases hQP : Q = P₁
        · subst hQP; simp only [Finsupp.sub_apply, Finsupp.single_eq_same]; omega
        · simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne hQP, sub_zero]; rfl
      exact hQ.trans (WithZero.exp_le_exp.mpr hle_D)
    have hP1_pos : 1 ≤ P₁.ord f := by
      have hQ := hf1 P₁
      rw [P₁.valuation_eq_exp_neg_ord hf_ne, WithZero.exp_le_exp] at hQ
      simp only [Finsupp.sub_apply, Finsupp.single_eq_same, hP1_D] at hQ; omega
    have hP2_ord0 : P₂.ord f = 0 := by
      have hge : 0 ≤ P₂.ord f := by
        have hQ := hf1 P₂
        rw [P₂.valuation_eq_exp_neg_ord hf_ne, WithZero.exp_le_exp] at hQ
        simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne.symm, sub_zero, hP2_D] at hQ; omega
      by_contra hne0; apply hf2; intro Q
      have hQ := hf1 Q
      by_cases hQP : Q = P₂
      · subst hQP
        rw [Q.valuation_eq_exp_neg_ord hf_ne, WithZero.exp_le_exp]
        simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne.symm, sub_zero, Finsupp.single_eq_same, hP2_D]; omega
      · simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne hQP, sub_zero]; exact hQ
    have hv1 : P₁.value f = 0 :=
      (P₁.valuation_lt_one_iff_of_mem_fibre (P₁.mem_fibre_value P₁.deg_eq_one (P₁.valuation_le_one_iff.mpr (by omega)))).mp
        (by simpa using (P₁.valuation_lt_one_iff hf_ne).mpr (by omega))
    have hv2 : P₂.value f ≠ 0 :=
      P₂.value_ne_zero P₂.deg_eq_one (by
        rw [P₂.valuation_eq_exp_neg_ord hf_ne, hP2_ord0]; simp)
    have hf_span : f ∈ Submodule.span L' (Set.range gL) := hDL_span.symm ▸ hf_D
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hf_span
    obtain ⟨c, rfl⟩ := hf_span
    by_contra hall; push Not at hall
    have heq : P₁.value (c.sum fun i r => r • gL i) = P₂.value (c.sum fun i r => r • gL i) := by
      rw [Finsupp.sum, map_sum P₁.value, map_sum P₂.value]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, pval_mul P₁ (P₁.algebraMap_mem_ring _) (hP1 i),
        pval_mul P₂ (P₂.algebraMap_mem_ring _) (hP2 i),
        P₁.value_algebraMap, P₂.value_algebraMap, hall i]
    exact hv2 (heq.symm.trans hv1)
  have hg1_tr : Transcendental K (jK (g ⟨1, by omega⟩)) := fun ha => by
    obtain ⟨r, hr0, hr⟩ := ha
    have halg_in_K : ∃ c : K, jK (g ⟨1, by omega⟩) = algebraMap K E_K c := by
      have hsp := (IsAlgClosed.splits r).eq_prod_roots
      rw [show Polynomial.aeval (jK (g ⟨1, by omega⟩)) r = (r.map (algebraMap K E_K)).eval (jK (g ⟨1, by omega⟩)) by
        rw [Polynomial.eval_map, ← Polynomial.aeval_def]] at hr
      have : r.map (algebraMap K E_K) = Polynomial.C (algebraMap K E_K r.leadingCoeff) *
          (r.roots.map fun c => Polynomial.X - Polynomial.C (algebraMap K E_K c)).prod := by
        have h1 := congrArg (Polynomial.map (algebraMap K E_K)) hsp
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map] at h1
        simpa using h1
      rw [this, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map] at hr
      have hlc : algebraMap K E_K r.leadingCoeff ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap K E_K).injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hr0)
      obtain ⟨c, _, hc0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hr).resolve_left hlc))
      exact ⟨c, sub_eq_zero.mp (by simpa using hc0)⟩
    obtain ⟨c, hc⟩ := halg_in_K
    have hdep := Fintype.linearIndependent_iff.mp hg_li
      (fun i => if i = ⟨0, by omega⟩ then -c else if i = ⟨1, by omega⟩ then 1 else 0)
      (by
        have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
          ← Finset.add_sum_erase (Finset.univ.erase _) _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
        simp only [ite_eq_left rfl, ite_eq_right h01.symm]
        have hrest : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase ⟨1, by omega⟩,
            (if i = ⟨0, by omega⟩ then -c else if i = ⟨1, by omega⟩ then 1 else 0) • jK (g i) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have h1 := (Finset.mem_erase.mp hi).1
            have h0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [h0, h1]
        rw [hrest, add_zero]; simp [h01.symm, hg0, hc, Algebra.smul_def]
        exact (congrArg (-(algebraMap K E_K c) + ·) hc).trans (neg_add_cancel _))
      ⟨1, by omega⟩
    have h01 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    simp [h01] at hdep
  have hFK_eq : ∀ τ : L' ≃+* L',
      (∀ c : K, τ (algebraMap K L' c) = algebraMap K L' c) →
      (∀ i : Fin n, τ (a i) = a i ∧ τ (b_vec i) = b_vec i) →
      ∀ c : F_K, τ (algebraMap F_K L' c) = algebraMap F_K L' c := by
    intro τ hτK hτab c
    obtain ⟨⟨p, q⟩, hq⟩ := IsLocalization.surj (nonZeroDivisors R_K) c
    have hτR (r : R_K) : τ (algebraMap R_K L' r) = algebraMap R_K L' r := by
      induction r using MvPolynomial.induction_on with
      | C k =>
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K R_K L']
        exact hτK k
      | add r₁ r₂ h1 h2 => rw [map_add, map_add, h1, h2]
      | mul_X r₁ idx h1 =>
        rw [map_mul, map_mul, h1]; congr 1
        by_cases hlt : idx.val < n
        · have hidx : (⟨idx.val, by omega⟩ : Fin (2 * n)) = idx := Fin.ext rfl
          exact hidx ▸ (hτab ⟨idx.val, hlt⟩).1
        · have hidx : (⟨n + (idx.val - n), by omega⟩ : Fin (2 * n)) = idx := Fin.ext (by dsimp; omega)
          exact hidx ▸ (hτab ⟨idx.val - n, by omega⟩).2
    have hq_ne : algebraMap R_K L' q.val ≠ 0 := by
      have hne : q.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q.property
      have hinj : Function.Injective (algebraMap R_K L') := by
        rw [IsScalarTower.algebraMap_eq R_K F_K L']
        exact (algebraMap F_K L').injective.comp (IsFractionRing.injective R_K F_K)
      exact (map_ne_zero_iff _ hinj).mpr hne
    have hmul : algebraMap F_K L' c * algebraMap R_K L' q.val = algebraMap R_K L' p := by
      have h1 := congrArg (algebraMap F_K L') hq
      rw [map_mul, ← IsScalarTower.algebraMap_apply R_K F_K L', ← IsScalarTower.algebraMap_apply R_K F_K L'] at h1
      exact h1
    have hτmul := congrArg τ hmul
    rw [map_mul, hτR q.val, hτR p] at hτmul
    exact mul_right_cancel₀ hq_ne (hτmul.trans hmul.symm)
  have hFK_sub : ∀ (M : IntermediateField K L'), (∀ i : Fin n, a i ∈ M ∧ b_vec i ∈ M) →
      ∀ c : F_K, algebraMap F_K L' c ∈ M := by
    intro M hM c
    obtain ⟨⟨p, q⟩, hq⟩ := IsLocalization.surj (nonZeroDivisors R_K) c
    have hR_mem (r : R_K) : algebraMap R_K L' r ∈ M := by
      induction r using MvPolynomial.induction_on with
      | C k =>
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K R_K L']
        exact IntermediateField.algebraMap_mem M k
      | add r₁ r₂ h1 h2 => rw [map_add]; exact M.add_mem h1 h2
      | mul_X r₁ idx h1 =>
        rw [map_mul]; refine M.mul_mem h1 ?_
        by_cases hlt : idx.val < n
        · have hidx : (⟨idx.val, by omega⟩ : Fin (2 * n)) = idx := Fin.ext rfl
          exact hidx ▸ (hM ⟨idx.val, hlt⟩).1
        · have hidx : (⟨n + (idx.val - n), by omega⟩ : Fin (2 * n)) = idx := Fin.ext (by dsimp; omega)
          exact hidx ▸ (hM ⟨idx.val - n, by omega⟩).2
    have hq_ne : algebraMap R_K L' q.val ≠ 0 := by
      have hne : q.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q.property
      have hinj : Function.Injective (algebraMap R_K L') := by
        rw [IsScalarTower.algebraMap_eq R_K F_K L']
        exact (algebraMap F_K L').injective.comp (IsFractionRing.injective R_K F_K)
      exact (map_ne_zero_iff _ hinj).mpr hne
    have heq : algebraMap F_K L' c = algebraMap R_K L' p / algebraMap R_K L' q.val := by
      apply (eq_div_iff hq_ne).mpr
      have h1 := congrArg (algebraMap F_K L') hq
      rw [map_mul, ← IsScalarTower.algebraMap_apply R_K F_K L', ← IsScalarTower.algebraMap_apply R_K F_K L'] at h1
      exact h1
    rw [heq]; exact div_mem (hR_mem p) (hR_mem q.val)
  have htrans : ∀ w₁ ∈ W', ∀ w₂ ∈ W',
      ∃ τ : L' ≃+* L', (∀ c : F, τ (ι c) = ι c) ∧ τ w₁.1 = w₂.1 ∧ τ w₁.2 = w₂.2 := by
    intro w₁ hw₁ w₂ hw₂
    obtain ⟨P₁, Q₁, hP1_ne, hP1_nD, hQ1_nD, ha1, ha2, hb1, hb2⟩ := hW'_to_double w₁ hw₁
    obtain ⟨P₂, Q₂, hP2_ne, hP2_nD, hQ2_nD, hc1, hc2, hd1, hd2⟩ := hW'_to_double w₂ hw₂
    have hreg_g (P : Place L' E_L) (hPnD : P ∉ D_L.support) (i : Fin n) : P.1 (gL i) ≤ 1 := by
      have h0 : D_L P = 0 := Finsupp.notMem_support_iff.mp hPnD
      have hmem : gL i ∈ D_L.sections := by rw [← hDL_span]; exact Submodule.subset_span ⟨i, rfl⟩
      simpa [h0] using hmem P
    obtain ⟨τ, hτ_FK, hτ1, hτ2⟩ := aut_transitive_on_nodes (by omega : 2 ≤ n) hmK hExtL
      (g := fun i => jK (g i)) (by rw [hg0, map_one]) hg1_tr hsep_pts a b_vec hab_ind hFK_eq hFK_sub
      P₁ Q₁ P₂ Q₂ hP1_ne hP2_ne (hreg_g P₁ hP1_nD) (hreg_g Q₁ hQ1_nD) (hreg_g P₂ hP2_nD) (hreg_g Q₂ hQ2_nD)
      ⟨ha1.trans hb1.symm, ha2.trans hb2.symm⟩ ⟨hc1.trans hd1.symm, hc2.trans hd2.symm⟩
    refine ⟨τ, fun c => hτ_FK (ι_F c), ?_, ?_⟩
    · rwa [ha1, hc1] at hτ1
    · rwa [ha2, hc2] at hτ2
  -- Descent to F!
  obtain ⟨hJ_prime, hdom, hfd_F, hfin_F, hW_fin, hW_ne, hW_card⟩ :=
    descent_node_ideal ι J hW'_fin hW'_ne hW'_card
      (by rw [hJL_map_eq]; exact hJL_eq)
      (by rw [hJL_map_eq, hJL_fin, hW'_card])
      (by rw [hJL_map_eq]; exact hJL_fd)
      htrans hJ_span_TF
  -- Specialize family to target!
  obtain ⟨b_spec, hb_ne, hspec⟩ :=
    specialize_family_to_target hl hB_mem he1 hn4 hm₀ hExtK hmK hSB_fin hSB_bij hSB_cov
      hD_deg hD_span g_R d₀ hd₀_ne hg_tot hg_lead hg_irr hg_eval hD_ell_sub
  have hW_set_eq :
      {u : AlgebraicClosure F × AlgebraicClosure F |
        ∀ f ∈ T, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.map (algebraMap R F) f) = 0} =
      {u : AlgebraicClosure F × AlgebraicClosure F |
        ∀ f ∈ T_F, MvPolynomial.aeval ![u.1, u.2] f = 0} := by
    ext u; simp only [Set.mem_setOf_eq, T_F, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
  refine ⟨2 * n, b_spec, g_R, hb_ne, hJ_prime, hdom, hfd_F, hfin_F, ?_, ?_, ?_, hspec⟩
  · rwa [hW_set_eq]
  · rwa [hW_set_eq]
  · rwa [hW_set_eq]

end Conjectures.CenterManuscripts.NodeAlg
