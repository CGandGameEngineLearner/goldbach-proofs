import Mathlib
import Conjectures.CenterManuscripts.QuinticFixedEquation.Back
import Conjectures.CenterManuscripts.QuinticFixedEquation.Count

noncomputable section

open Polynomial QFE

namespace QuinticUniformConductor

/-! ## Generic second-jet subalgebra `ApP k P` of `BB k` -/

def goodP (k : ℕ) (P : ℚ[X] → Prop) (z : EN k 3) : Prop :=
  ∃ (g : ℚ) (v : ℚ[X]), v.natDegree < dd k ∧ P v ∧ z = mkN k 3 (C g + Jq k ^ 2 * v)

lemma goodP_C (k : ℕ) {P : ℚ[X] → Prop} (h0 : P 0) (g : ℚ) :
    goodP k P (mkN k 3 (C g)) :=
  ⟨g, 0, by rw [natDegree_zero]; exact dd_pos k, h0, by simp⟩

lemma goodP_add (k : ℕ) {P : ℚ[X] → Prop} (hadd : ∀ v w, P v → P w → P (v + w))
    {a b : EN k 3} (ha : goodP k P a) (hb : goodP k P b) : goodP k P (a + b) := by
  obtain ⟨g1, v1, d1, l1, rfl⟩ := ha
  obtain ⟨g2, v2, d2, l2, rfl⟩ := hb
  refine ⟨g1 + g2, v1 + v2, lt_of_le_of_lt (natDegree_add_le _ _) (max_lt d1 d2),
    hadd v1 v2 l1 l2, ?_⟩
  rw [← map_add, C_add]; congr 1; ring

lemma goodP_mul (k : ℕ) {P : ℚ[X] → Prop} (hadd : ∀ v w, P v → P w → P (v + w))
    (hsmul : ∀ c v, P v → P (C c * v))
    {a b : EN k 3} (ha : goodP k P a) (hb : goodP k P b) : goodP k P (a * b) := by
  obtain ⟨g1, v1, d1, l1, rfl⟩ := ha
  obtain ⟨g2, v2, d2, l2, rfl⟩ := hb
  refine ⟨g1 * g2, C g1 * v2 + C g2 * v1, lt_of_le_of_lt (natDegree_add_le _ _)
    (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) d2)
      (lt_of_le_of_lt (natDegree_C_mul_le _ _) d1)),
    hadd _ _ (hsmul _ _ l2) (hsmul _ _ l1), ?_⟩
  rw [← map_mul, mkN_eq_iff]
  exact ⟨Jq k * v1 * v2, by rw [C_mul]; ring⟩

def ApP (k : ℕ) (P : ℚ[X] → Prop) (h0 : P 0) (hadd : ∀ v w, P v → P w → P (v + w))
    (hsmul : ∀ c v, P v → P (C c * v)) : Subalgebra ℤ (BB k) :=
  { carrier := {b | goodP k P (rhoN k 3 b)}
    mul_mem' := fun ha hb => by change goodP k P (rhoN k 3 _); rw [map_mul]; exact goodP_mul k hadd hsmul ha hb, add_mem' := fun ha hb => by change goodP k P (rhoN k 3 _); rw [map_add]; exact goodP_add k hadd ha hb
    algebraMap_mem' := fun r => by
      change goodP k P (rhoN k 3 (algebraMap ℤ (BB k) r))
      rw [eq_intCast, map_intCast]
      have h : (r : EN k 3) = mkN k 3 (C (r : ℚ)) := by simp
      rw [h]; exact goodP_C k h0 r }

private def A1_y0 (k : ℕ) : BB k := Yn k 0
private def A1_lam (k : ℕ) : BB k := 6 * A1_y0 k + 5
private def A1_ginv (k : ℕ) : BB k := ((gU k)⁻¹ : (BB k)ˣ)
private def A1_Jb (k : ℕ) : BB k := algebraMap ℤ[X] (BB k) (JJ k)
private def A1_z0 (k : ℕ) : BB k := A1_ginv k + A1_Jb k * A1_ginv k ^ 2 + A1_Jb k ^ 2 * A1_ginv k ^ 3
private def A1_Xb (k : ℕ) : BB k := algebraMap ℤ[X] (BB k) X
private def A1_aX (k : ℕ) : BB k := (A1_Xb k ^ dd k + 10 * A1_lam k ^ dd k) ^ 3
private def A1_aG (k : ℕ) : BB k := (A1_ginv k - A1_z0 k) ^ 3
private def A1_aF (k : ℕ) (i : Fin k) : BB k := (((fU k i)⁻¹ : (BB k)ˣ) - 1) ^ 3

private def A1_gens (k : ℕ) : Finset (BB k) := by
  classical
  exact {A1_y0 k, A1_z0 k, A1_aX k, A1_aG k} ∪ Finset.univ.image (A1_aF k)

private def A1_sub (k : ℕ) : Subalgebra ℤ (BB k) :=
  Algebra.adjoin ℤ (A1_gens k : Set (BB k))

private lemma A1_sub_le_ApP (k : ℕ) (P : ℚ[X] → Prop) (h0 : P 0)
    (hadd : ∀ v w, P v → P w → P (v + w)) (hsmul : ∀ c v, P v → P (C c * v)) :
    A1_sub k ≤ ApP k P h0 hadd hsmul := by
  classical
  have hmkC : ∀ n : ℕ, (n : EN k 3) = mkN k 3 (C (n : ℚ)) := fun n => by
    rw [← map_natCast (mkN k 3) n, ← map_natCast C n]
  have hy0_rho : rhoN k 3 (A1_y0 k) = mkN k 3 (C (-14 / 17)) := by
    have := rho3_Yn k 0; simpa only [A1_y0, mul_zero, add_zero] using this
  have hlam_rho : rhoN k 3 (A1_lam k) = mkN k 3 (C (1 / 17)) := by
    simp only [A1_lam, map_add, map_mul, map_ofNat, hy0_rho]
    rw [show (6 : EN k 3) = mkN k 3 (C 6) from hmkC 6,
      show (5 : EN k 3) = mkN k 3 (C 5) from hmkC 5,
      ← map_mul (mkN k 3), ← map_add (mkN k 3), ← C_mul, ← C_add]
    congr 1; congr 1; norm_num
  have hJb_rho : rhoN k 3 (A1_Jb k) = mkN k 3 (Jq k) := by
    unfold A1_Jb; rw [rhoN_alg, rho0_JJ]
  have hJb3 : rhoN k 3 (A1_Jb k ^ 3) = 0 := by
    rw [map_pow, hJb_rho, mkN_J_pow]
  have h2ginv : 2 * A1_ginv k = 1 - A1_Jb k * A1_ginv k := by
    have hGg : (gU k : BB k) * A1_ginv k = 1 := Units.mul_inv (gU k)
    have hGG : (gU k : BB k) = 2 + A1_Jb k := by
      unfold A1_Jb
      rw [gU_val, GG_eq, map_add, show algebraMap ℤ[X] (BB k) (C 2) = 2 by simp [map_ofNat]]
    rw [hGG] at hGg
    linear_combination hGg
  have h2z0 : 2 * A1_z0 k = 1 - A1_Jb k ^ 3 * A1_ginv k ^ 3 := by
    have h1 : 2 * A1_z0 k = (2 * A1_ginv k) * (1 + A1_Jb k * A1_ginv k + A1_Jb k ^ 2 * A1_ginv k ^ 2) := by
      unfold A1_z0; ring
    rw [h1, h2ginv]; ring
  have h2inv : mkN k 3 (C (1 / 2)) * 2 = 1 := by
    rw [show (2 : EN k 3) = mkN k 3 (C 2) from hmkC 2, ← map_mul, ← C_mul]; norm_num
  have hz0_rho : rhoN k 3 (A1_z0 k) = mkN k 3 (C (1 / 2)) := by
    have h2 := congrArg (rhoN k 3) h2z0
    rw [map_mul, map_ofNat, map_sub, map_one, map_mul, hJb3, zero_mul, sub_zero] at h2
    calc rhoN k 3 (A1_z0 k) = mkN k 3 (C (1 / 2)) * (2 * rhoN k 3 (A1_z0 k)) := by
          linear_combination -rhoN k 3 (A1_z0 k) * h2inv
      _ = mkN k 3 (C (1 / 2)) := by rw [h2, mul_one]
  have haX_rho : rhoN k 3 (A1_aX k) = 0 := by
    have hbase : rhoN k 3 (A1_Xb k ^ dd k + 10 * A1_lam k ^ dd k) =
        mkN k 3 (C ((1 / 17) ^ dd k)) * mkN k 3 (Jq k) := by
      simp only [A1_Xb, map_add, map_mul, map_pow, map_ofNat, rhoN_X, hlam_rho]
      rw [show (10 : EN k 3) = mkN k 3 (C 10) from hmkC 10,
        ← map_mul (mkN k 3) (C (1 / 17)) X, ← map_pow (mkN k 3), ← map_pow (mkN k 3),
        ← map_mul (mkN k 3), ← map_add (mkN k 3), ← map_mul (mkN k 3)]
      congr 1
      rw [mul_pow, ← C_pow, Jq]
      ring
    unfold A1_aX
    rw [map_pow, hbase, mul_pow, mkN_J_pow, mul_zero]
  have haG_rho : rhoN k 3 (A1_aG k) = 0 := by
    have hdiff : 2 * (A1_ginv k - A1_z0 k) = -A1_Jb k * A1_ginv k + A1_Jb k ^ 3 * A1_ginv k ^ 3 := by
      linear_combination h2ginv - h2z0
    have hrho : 2 * rhoN k 3 (A1_ginv k - A1_z0 k) = -mkN k 3 (Jq k) * rhoN k 3 (A1_ginv k) := by
      have := congrArg (rhoN k 3) hdiff
      rw [map_mul, map_ofNat, map_add, map_mul, map_neg, hJb_rho, map_mul, hJb3, zero_mul, add_zero] at this
      exact this
    have hbase : rhoN k 3 (A1_ginv k - A1_z0 k) =
        (-mkN k 3 (C (1 / 2)) * rhoN k 3 (A1_ginv k)) * mkN k 3 (Jq k) := by
      calc rhoN k 3 (A1_ginv k - A1_z0 k)
          = mkN k 3 (C (1 / 2)) * (2 * rhoN k 3 (A1_ginv k - A1_z0 k)) := by
            linear_combination -rhoN k 3 (A1_ginv k - A1_z0 k) * h2inv
        _ = (-mkN k 3 (C (1 / 2)) * rhoN k 3 (A1_ginv k)) * mkN k 3 (Jq k) := by rw [hrho]; ring
    unfold A1_aG
    rw [map_pow, hbase, mul_pow, mkN_J_pow, mul_zero]
  have haF_rho : ∀ i : Fin k, rhoN k 3 (A1_aF k i) = 0 := fun i => by
    have hFi : (fU k i : BB k) * ((fU k i)⁻¹ : (BB k)ˣ) = 1 := Units.mul_inv (fU k i)
    have hFF : (fU k i : BB k) = 1 + 2 * algebraMap ℤ[X] (BB k) (TT ^ 3 ^ (i : ℕ)) * A1_Jb k := by
      unfold A1_Jb
      rw [fU_val, FF, map_add, map_one, map_mul, map_mul,
        show algebraMap ℤ[X] (BB k) (C 2) = 2 by simp [map_ofNat]]
    have hdiff : (((fU k i)⁻¹ : (BB k)ˣ) : BB k) - 1 =
        (-2 * algebraMap ℤ[X] (BB k) (TT ^ 3 ^ (i : ℕ)) * (((fU k i)⁻¹ : (BB k)ˣ) : BB k)) * A1_Jb k := by
      rw [hFF] at hFi
      linear_combination hFi
    unfold A1_aF
    rw [map_pow, hdiff, map_mul, hJb_rho, mul_pow, mkN_J_pow, mul_zero]
  rw [A1_sub, Algebra.adjoin_le_iff]
  intro b hb
  simp only [A1_gens, Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hb
  rcases hb with (rfl | rfl | rfl | rfl) | ⟨i, rfl⟩
  · change goodP k P (rhoN k 3 (A1_y0 k)); rw [hy0_rho]; exact goodP_C k h0 _
  · change goodP k P (rhoN k 3 (A1_z0 k)); rw [hz0_rho]; exact goodP_C k h0 _
  · change goodP k P (rhoN k 3 (A1_aX k)); rw [haX_rho]
    rw [show (0 : EN k 3) = mkN k 3 (C 0) by simp]; exact goodP_C k h0 0
  · change goodP k P (rhoN k 3 (A1_aG k)); rw [haG_rho]
    rw [show (0 : EN k 3) = mkN k 3 (C 0) by simp]; exact goodP_C k h0 0
  · change goodP k P (rhoN k 3 (A1_aF k i)); rw [haF_rho i]
    rw [show (0 : EN k 3) = mkN k 3 (C 0) by simp]; exact goodP_C k h0 0

private lemma A1_sub_finite_and_noetherian (k : ℕ) :
    IsNoetherianRing (A1_sub k) ∧ Algebra.IsIntegral (A1_sub k) (BB k) ∧
      Module.Finite (A1_sub k) (BB k) := by
  classical
  haveI : IsDomain (BB k) := isDomainAway (FA k) (FA_ne k)
  have hFT_Z : Algebra.FiniteType ℤ (A1_sub k) := by
    let S : Finset (A1_sub k) := (A1_gens k).attach.image (fun x => ⟨x.1, Algebra.subset_adjoin x.2⟩)
    refine ⟨⟨S, ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hle : A1_sub k ≤ (Algebra.adjoin ℤ (S : Set (A1_sub k))).map (A1_sub k).val := by
      conv_lhs => unfold A1_sub
      rw [Algebra.adjoin_le_iff]
      intro y hy
      exact ⟨⟨y, Algebra.subset_adjoin hy⟩,
        Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)), rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle hx
    rwa [show (⟨x, hx⟩ : A1_sub k) = y from Subtype.ext hyx.symm]
  have hNoeth : IsNoetherianRing (A1_sub k) := Algebra.FiniteType.isNoetherianRing ℤ (A1_sub k)
  have hy0_A1 : A1_y0 k ∈ A1_sub k := Algebra.subset_adjoin (by simp [A1_gens])
  have hlam_A1 : A1_lam k ∈ A1_sub k :=
    (A1_sub k).add_mem ((A1_sub k).mul_mem (ofNat_mem (A1_sub k) 6) hy0_A1) (ofNat_mem (A1_sub k) 5)
  have hz0_A1 : A1_z0 k ∈ A1_sub k := Algebra.subset_adjoin (by simp [A1_gens])
  have haX_A1 : A1_aX k ∈ A1_sub k := Algebra.subset_adjoin (by simp [A1_gens])
  have haG_A1 : A1_aG k ∈ A1_sub k := Algebra.subset_adjoin (by simp [A1_gens])
  have haF_A1 : ∀ i : Fin k, A1_aF k i ∈ A1_sub k := fun i =>
    Algebra.subset_adjoin (by simp [A1_gens])
  have hXb_int : IsIntegral (A1_sub k) (A1_Xb k) := by
    refine ⟨(Polynomial.X ^ dd k + Polynomial.C (⟨10 * A1_lam k ^ dd k,
      (A1_sub k).mul_mem (ofNat_mem (A1_sub k) 10) ((A1_sub k).pow_mem hlam_A1 _)⟩ : A1_sub k)) ^ 3 -
      Polynomial.C ⟨A1_aX k, haX_A1⟩, ?_, ?_⟩
    · have hmon1 : (Polynomial.X ^ dd k + Polynomial.C (⟨10 * A1_lam k ^ dd k,
        (A1_sub k).mul_mem (ofNat_mem (A1_sub k) 10) ((A1_sub k).pow_mem hlam_A1 _)⟩ : A1_sub k)).Monic := by
        apply (Polynomial.monic_X_pow (dd k)).add_of_left
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (dd_pos k))
      apply (hmon1.pow 3).sub_of_left
      rw [Polynomial.degree_pow, Polynomial.degree_eq_natDegree hmon1.ne_zero,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt
          (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C]; exact dd_pos k),
        Polynomial.natDegree_X_pow, nsmul_eq_mul]
      exact lt_of_le_of_lt Polynomial.degree_C_le
        (WithBot.coe_lt_coe.mpr (Nat.mul_pos (by decide : 0 < 3) (dd_pos k)))
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add,
        Polynomial.eval₂_C, Polynomial.eval₂_X]
      exact sub_self (A1_aX k)
  have hginv_int : IsIntegral (A1_sub k) (A1_ginv k) := by
    refine ⟨(Polynomial.X - Polynomial.C ⟨A1_z0 k, hz0_A1⟩) ^ 3 - Polynomial.C ⟨A1_aG k, haG_A1⟩, ?_, ?_⟩
    · apply ((Polynomial.monic_X_sub_C _).pow 3).sub_of_left
      rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_eq_mul, mul_one]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (by decide))
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      exact sub_self (A1_aG k)
  have hfinv_int : ∀ i : Fin k, IsIntegral (A1_sub k) (((fU k i)⁻¹ : (BB k)ˣ) : BB k) := fun i => by
    refine ⟨(Polynomial.X - Polynomial.C (1 : A1_sub k)) ^ 3 - Polynomial.C ⟨A1_aF k i, haF_A1 i⟩, ?_, ?_⟩
    · apply ((Polynomial.monic_X_sub_C _).pow 3).sub_of_left
      rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_eq_mul, mul_one]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (by decide))
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      exact sub_self (A1_aF k i)
  let T_gen : Finset (BB k) := {A1_Xb k, A1_ginv k} ∪ Finset.univ.image (fun i : Fin k => ((fU k i)⁻¹ : (BB k)ˣ))
  have htop : Algebra.adjoin (A1_sub k) (T_gen : Set (BB k)) = ⊤ := by
    rw [eq_top_iff]
    intro b _
    obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (FA k) b
    have hFAinv : (((FA_unit k).unit⁻¹ : (BB k)ˣ) : BB k) ∈ Algebra.adjoin (A1_sub k) (T_gen : Set (BB k)) := by
      have hprod : (((FA_unit k).unit⁻¹ : (BB k)ˣ) : BB k) =
          A1_ginv k * ∏ i : Fin k, (((fU k i)⁻¹ : (BB k)ˣ) : BB k) := by
        have h1 : algebraMap ℤ[X] (BB k) (FA k) * (A1_ginv k * ∏ i : Fin k, (((fU k i)⁻¹ : (BB k)ˣ) : BB k)) = 1 := by
          rw [FA_val, Units.val_mul, Units.coe_prod]
          calc ((gU k : BB k) * ∏ i : Fin k, (fU k i : BB k)) *
                (A1_ginv k * ∏ i : Fin k, (((fU k i)⁻¹ : (BB k)ˣ) : BB k))
              = ((gU k : BB k) * A1_ginv k) *
                ((∏ i : Fin k, (fU k i : BB k)) * ∏ i : Fin k, (((fU k i)⁻¹ : (BB k)ˣ) : BB k)) := by ring
            _ = 1 * (∏ i : Fin k, ((fU k i : BB k) * (((fU k i)⁻¹ : (BB k)ˣ) : BB k))) := by
                rw [A1_ginv, Units.mul_inv, Finset.prod_mul_distrib]
            _ = 1 := by simp [Units.mul_inv]
        have h2 := congrArg (fun t => (((FA_unit k).unit⁻¹ : (BB k)ˣ) : BB k) * t) h1
        rw [← mul_assoc, show (((FA_unit k).unit⁻¹ : (BB k)ˣ) : BB k) * algebraMap ℤ[X] (BB k) (FA k) = 1 from
          Units.inv_mul (FA_unit k).unit, one_mul, mul_one] at h2
        exact h2.symm
      rw [hprod]
      refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (by simp [T_gen]))
        (Subalgebra.prod_mem _ fun i _ => Algebra.subset_adjoin (by simp [T_gen]))
    have hp_mem : algebraMap ℤ[X] (BB k) p ∈ Algebra.adjoin (A1_sub k) (T_gen : Set (BB k)) := by
      clear hp
      induction p using Polynomial.induction_on' with
      | add p1 p2 hp1 hp2 => rw [map_add]; exact Subalgebra.add_mem _ hp1 hp2
      | monomial e c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        have hc : algebraMap ℤ[X] (BB k) (Polynomial.C c) =
            algebraMap (A1_sub k) (BB k) (algebraMap ℤ (A1_sub k) c) := by
          simp [eq_intCast]
        rw [hc]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp [T_gen, A1_Xb])) e)
    have hb_eq : b = algebraMap ℤ[X] (BB k) p * ((((FA_unit k).unit⁻¹ : (BB k)ˣ) : BB k)) ^ n := by
      have h1 := congrArg (fun t => t * ((((FA_unit k).unit⁻¹ : (BB k)ˣ) : BB k)) ^ n) hp
      rw [mul_assoc, ← mul_pow, show algebraMap ℤ[X] (BB k) (FA k) * (((FA_unit k).unit⁻¹ : (BB k)ˣ) : BB k) = 1 from
        Units.mul_inv (FA_unit k).unit, one_pow, mul_one] at h1
      exact h1
    rw [hb_eq]
    exact Subalgebra.mul_mem _ hp_mem (Subalgebra.pow_mem _ hFAinv n)
  have hint : Algebra.IsIntegral (A1_sub k) (BB k) := by
    refine ⟨fun b => ?_⟩
    have hb : b ∈ Algebra.adjoin (A1_sub k) (T_gen : Set (BB k)) := htop.symm ▸ Algebra.mem_top
    refine Algebra.adjoin_induction (p := fun y _ => IsIntegral (A1_sub k) y) ?_ ?_ ?_ ?_ hb
    · intro y hy
      simp only [Finset.mem_coe, T_gen, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hy
      rcases hy with (rfl | rfl) | ⟨i, rfl⟩
      · exact hXb_int
      · exact hginv_int
      · exact hfinv_int i
    · intro a; exact isIntegral_algebraMap
    · intro a b _ _ ha hb; exact ha.add hb
    · intro a b _ _ ha hb; exact ha.mul hb
  have hft : Algebra.FiniteType (A1_sub k) (BB k) := ⟨htop ▸ Subalgebra.fg_adjoin_finset T_gen⟩
  have hfin : Module.Finite (A1_sub k) (BB k) :=
    Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨hint, hft⟩
  exact ⟨hNoeth, hint, hfin⟩

lemma ApP_integral_and_fg (k : ℕ) (P : ℚ[X] → Prop) (h0 : P 0)
    (hadd : ∀ v w, P v → P w → P (v + w)) (hsmul : ∀ c v, P v → P (C c * v)) :
    let Ap := ApP k P h0 hadd hsmul
    Ap.FG ∧ ∀ b : BB k, IsIntegral Ap b := by
  classical
  intro Ap
  have hA1_le : A1_sub k ≤ Ap := A1_sub_le_ApP k P h0 hadd hsmul
  obtain ⟨hNoeth, hint, hfin⟩ := A1_sub_finite_and_noetherian k
  haveI : IsNoetherian (A1_sub k) (BB k) := isNoetherian_of_isNoetherianRing_of_finite (A1_sub k) (BB k)
  let Ap_mod : Submodule (A1_sub k) (BB k) :=
    { carrier := Ap, add_mem' := Ap.add_mem, zero_mem' := Ap.zero_mem
      smul_mem' := fun c x hx => Ap.mul_mem (hA1_le c.2) hx }
  obtain ⟨G_mod, hG_mod⟩ := IsNoetherian.noetherian Ap_mod
  refine ⟨⟨A1_gens k ∪ G_mod, le_antisymm ?_ ?_⟩, fun b => ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    simp only [Finset.coe_union, Set.mem_union] at hx
    rcases hx with h1 | h2
    · exact hA1_le (Algebra.subset_adjoin h1)
    · have hx_mod : x ∈ Ap_mod := hG_mod ▸ Submodule.subset_span h2
      exact hx_mod
  · intro x hx
    have hx_mod : x ∈ Submodule.span (A1_sub k) (G_mod : Set (BB k)) := hG_mod.symm ▸ hx
    refine Submodule.span_induction
      (p := fun y _ => y ∈ Algebra.adjoin ℤ ((A1_gens k ∪ G_mod : Finset (BB k)) : Set (BB k)))
      ?_ ?_ ?_ ?_ hx_mod
    · intro y hy
      exact Algebra.subset_adjoin (by simp only [Finset.coe_union]; exact Or.inr hy)
    · exact Subalgebra.zero_mem _
    · intro a b _ _ ha hb; exact Subalgebra.add_mem _ ha hb
    · intro c y _ hy
      have hc : c.1 ∈ Algebra.adjoin ℤ ((A1_gens k ∪ G_mod : Finset (BB k)) : Set (BB k)) :=
        Algebra.adjoin_mono (by simp only [Finset.coe_union]; exact Set.subset_union_left) c.2
      exact Subalgebra.mul_mem _ hc hy
  · obtain ⟨p, hpm, hp0⟩ := hint.isIntegral b
    let inc : A1_sub k →+* Ap := Subalgebra.inclusion hA1_le
    refine ⟨p.map inc, hpm.map inc, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hp0

lemma backP (k : ℕ) (P : ℚ[X] → Prop) (h0 : P 0)
    (hadd : ∀ v w, P v → P w → P (v + w)) (hsmul : ∀ c v, P v → P (C c * v))
    (xb yb : BB k) (hx : xb ∈ ApP k P h0 hadd hsmul)
    (hq : qq (io k xb) (io k yb)) :
    ∃ n : Fin k → ℤ, P (C (-1 / 17) * (Lp k (-1) n) ^ 2) ∧ xb = Xn k n ∧ yb = Yn k n := by
  haveI := isDomainAway (FA k) (FA_ne k)
  haveI := charZeroAway (FA k) (FA_ne k)
  haveI := intClosedAway (FA k) (FA_ne k)
  have hres := qq_res k xb yb hq
  obtain ⟨u, ⟨hf, hg, hdvd, h17⟩, -⟩ := Conjectures.CenterManuscripts.QuinticNormalParameter (BB k)
    (not_unit_17 (FA k) (FA_prim k)) 0 xb yb hres
  have hux : u * (7 + 17 * xb) = (u - 1) ^ 2 * (u - 2) := by
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_add, eval_ofNat,
      Nat.cast_zero, mul_zero, zero_mul, add_zero, mul_one] at hg
    linear_combination -hg
  have huy : u * (14 + 17 * yb) = (u - 1) ^ 3 * (u - 2) ^ 2 := by
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_add, eval_ofNat] at hf
    linear_combination -hf
  obtain ⟨v, hv⟩ := hdvd
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hv
    exact (show (4 : BB k) ≠ 0 by exact_mod_cast (by norm_num : (4 : ℕ) ≠ 0)) hv
  obtain ⟨s, hs, a, ha, kk, n, hu⟩ := divisor_four k u v hv.symm
  have hc := cong17 k s a kk n (hu ▸ h17)
  obtain ⟨γ, vv, hvd, hlin, hρ⟩ := hx
  have hx2 : rhoN k 2 xb = mkN k 2 (C γ) := by
    rw [← pr32_rho, hρ, pr32_mk, mkN_eq_iff]
    exact ⟨vv, by ring⟩
  have hu2 : rhoN k 2 u = ev k ((s : ℚ) * 2 ^ a * 2 ^ kk) (Lp k kk n) := by
    rw [hu, rho2_unit]
  by_cases hL : Lp k kk n = 0
  · exfalso
    have h0' := congrArg (fun p : ℚ[X] => p.coeff 0) hL
    simp only [Lp_coeff0, coeff_zero] at h0'
    have hk : kk = 0 := by
      have : (kk : ℚ) = 0 := by linarith
      exact_mod_cast this
    rw [hk] at hc
    exact zmod_case0 s hs a ha hc
  have hw := crit k u xb _ (Lp k kk n) hL (Lp_natDeg k kk n) hu2 γ hx2 hux
  obtain ⟨rfl, rfl⟩ := w_one s hs a kk hw
  have ha1 := zmod_case1 a ha hc
  subst ha1
  have hU : u = Un k n := by rw [hu, Un_form]; rfl
  subst hU
  have h17' : (17 : BB k) ≠ 0 := by exact_mod_cast (by norm_num : (17 : ℕ) ≠ 0)
  have ex : xb = Xn k n := by
    have := mul_left_cancel₀ hu0 (hux.trans (Un_x k n).symm)
    exact mul_left_cancel₀ h17' (add_left_cancel this)
  have ey : yb = Yn k n := by
    have := mul_left_cancel₀ hu0 (huy.trans (Un_y k n).symm)
    exact mul_left_cancel₀ h17' (add_left_cancel this)
  subst ex
  rw [rho3_Xn, mkN_eq_iff] at hρ
  have e' : mkN k 3 (C (-7 / 17 - γ) + Jq k * 0 + Jq k ^ 2 *
      (C (-1 / 17) * (Lp k (-1) n) ^ 2 - vv)) = 0 := by
    rw [mkN_eq_zero]
    convert hρ using 1
    rw [C_sub]; ring
  have hd2 : (C (-1 / 17) * (Lp k (-1) n) ^ 2 - vv).degree < (Jq k).degree := by
    apply deg_lt_of_natDeg
    exact lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) (Lsq_natDeg k (-1) n)) hvd)
  have hd0 : (C (-7 / 17 - γ)).degree < (Jq k).degree :=
    deg_lt_of_natDeg k _ (by rw [natDegree_C]; exact dd_pos k)
  have hd1 : (0 : ℚ[X]).degree < (Jq k).degree := by
    rw [degree_zero]; exact WithBot.bot_lt_iff_ne_bot.mpr (by rw [Jq_degree]; simp)
  obtain ⟨-, -, h2⟩ := digits3 k _ _ _ hd0 hd1 hd2 e'
  rw [sub_eq_zero] at h2
  rw [← h2] at hlin
  exact ⟨n, hlin, rfl, ey⟩

/-! ## Uniform monomial indexing for `(m, d)` -/

def dPlus (d : ℕ) : ℕ := max d 1

def monomDeg {m d : ℕ} (α : Fin m → Fin (dPlus d + 1)) : ℕ :=
  ∑ i : Fin m, (α i).val

def monomFinset (m d : ℕ) : Finset (Fin m → Fin (dPlus d + 1)) :=
  Finset.univ.filter (fun α => 1 ≤ monomDeg α ∧ monomDeg α ≤ dPlus d)

def wireCount (m d : ℕ) : ℕ := (monomFinset m d).card

def wireEquiv (m d : ℕ) : Fin (wireCount m d) ≃ {α // α ∈ monomFinset m d} :=
  (Finset.equivFin (monomFinset m d)).symm

def toFinsupp {m d : ℕ} (α : Fin m → Fin (dPlus d + 1)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (α i).val)

def varMonom {m d : ℕ} (j : Fin m) : Fin m → Fin (dPlus d + 1) :=
  fun i => if i = j then ⟨1, by unfold dPlus; omega⟩ else ⟨0, by omega⟩

lemma varMonom_mem {m d : ℕ} (j : Fin m) : varMonom (d := d) j ∈ monomFinset m d := by
  unfold monomFinset
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have hsum : monomDeg (varMonom (d := d) j) = 1 := by
    unfold monomDeg varMonom
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hsum]
  exact ⟨le_rfl, by unfold dPlus; omega⟩

def varWire (m d : ℕ) (j : Fin m) : Fin (wireCount m d) :=
  (wireEquiv m d).symm ⟨varMonom j, varMonom_mem j⟩

def evalMonom {m d : ℕ} (x : Fin m → ℤ) (α : Fin m → Fin (dPlus d + 1)) : ℤ :=
  ∏ i : Fin m, (x i) ^ (α i).val

lemma evalMonom_varMonom {m d : ℕ} (x : Fin m → ℤ) (j : Fin m) :
    evalMonom x (varMonom (d := d) j) = x j := by
  unfold evalMonom varMonom
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma exists_pos_coord {m d : ℕ} {α : Fin m → Fin (dPlus d + 1)} (h2 : 2 ≤ monomDeg α) :
    ∃ j : Fin m, 1 ≤ (α j).val := by
  by_contra h
  push Not at h
  have h0 : monomDeg α = 0 := by
    unfold monomDeg
    exact Finset.sum_eq_zero (fun i _ => by have := h i; omega)
  omega

def splitCoord {m d : ℕ} (α : Fin m → Fin (dPlus d + 1)) (h2 : 2 ≤ monomDeg α) : Fin m :=
  Classical.choose (exists_pos_coord h2)

lemma splitCoord_pos {m d : ℕ} (α : Fin m → Fin (dPlus d + 1)) (h2 : 2 ≤ monomDeg α) :
    1 ≤ (α (splitCoord α h2)).val :=
  Classical.choose_spec (exists_pos_coord h2)

def splitTail {m d : ℕ} (α : Fin m → Fin (dPlus d + 1)) (h2 : 2 ≤ monomDeg α) :
    Fin m → Fin (dPlus d + 1) :=
  Function.update α (splitCoord α h2)
    ⟨(α (splitCoord α h2)).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (α _).isLt⟩

lemma monomDeg_splitTail {m d : ℕ} (α : Fin m → Fin (dPlus d + 1)) (h2 : 2 ≤ monomDeg α) :
    monomDeg (splitTail α h2) + 1 = monomDeg α := by
  set j := splitCoord α h2
  have hj : 1 ≤ (α j).val := splitCoord_pos α h2
  unfold monomDeg splitTail
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j,
      (Function.update α j ⟨(α j).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (α j).isLt⟩ i).val =
      ∑ i ∈ Finset.univ.erase j, (α i).val :=
    Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest]
  change ((α j).val - 1) + ∑ i ∈ Finset.univ.erase j, (α i).val + 1 =
    (α j).val + ∑ i ∈ Finset.univ.erase j, (α i).val
  omega

lemma splitTail_mem {m d : ℕ} {α : Fin m → Fin (dPlus d + 1)}
    (hα : α ∈ monomFinset m d) (h2 : 2 ≤ monomDeg α) :
    splitTail α h2 ∈ monomFinset m d := by
  unfold monomFinset at hα ⊢
  rw [Finset.mem_filter] at hα ⊢
  have hdeg := monomDeg_splitTail α h2
  exact ⟨Finset.mem_univ _, by omega, by omega⟩

lemma evalMonom_split {m d : ℕ} (x : Fin m → ℤ) (α : Fin m → Fin (dPlus d + 1)) (h2 : 2 ≤ monomDeg α) :
    evalMonom x α = x (splitCoord α h2) * evalMonom x (splitTail α h2) := by
  set j := splitCoord α h2
  have hj : 1 ≤ (α j).val := splitCoord_pos α h2
  unfold evalMonom splitTail
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  have hrest : ∏ i ∈ Finset.univ.erase j,
      (x i) ^ (Function.update α j ⟨(α j).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (α j).isLt⟩ i).val =
      ∏ i ∈ Finset.univ.erase j, (x i) ^ (α i).val :=
    Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest]
  change x j ^ (α j).val * ∏ i ∈ Finset.univ.erase j, x i ^ (α i).val =
    x j * (x j ^ ((α j).val - 1) * ∏ i ∈ Finset.univ.erase j, x i ^ (α i).val)
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj]

lemma eq_varMonom_of_deg_one {m d : ℕ} {α : Fin m → Fin (dPlus d + 1)} (h1 : monomDeg α = 1) :
    ∃ j : Fin m, α = varMonom j := by
  have hex : ∃ j : Fin m, (α j).val ≠ 0 := by
    by_contra h
    push Not at h
    have : monomDeg α = 0 := Finset.sum_eq_zero fun i _ => h i
    omega
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, funext fun i => ?_⟩
  have hsplit : (α j).val + ∑ l ∈ Finset.univ.erase j, (α l).val = 1 := by
    rw [Finset.add_sum_erase (s := Finset.univ) (f := fun l : Fin m => (α l).val) (Finset.mem_univ j)]
    exact h1
  by_cases hij : i = j
  · subst hij
    ext; simp only [varMonom, ↓reduceIte]; omega
  · have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have hi0 : (α i).val = 0 := by
      have hle : (α i).val ≤ ∑ l ∈ Finset.univ.erase j, (α l).val :=
        Finset.single_le_sum (f := fun l : Fin m => (α l).val) (fun l _ => Nat.zero_le _) hi_mem
      omega
    ext; simp only [varMonom, hij, ↓reduceIte]; exact hi0

lemma eval_mvPoly_eq {m d : ℕ} (g : MvPolynomial (Fin m) ℤ) (hg : g.totalDegree ≤ dPlus d)
    (x : Fin m → ℤ) :
    MvPolynomial.eval x g =
      g.coeff 0 + ∑ w : Fin (wireCount m d), g.coeff (toFinsupp (wireEquiv m d w).1) *
        evalMonom x (wireEquiv m d w).1 := by
  rw [MvPolynomial.eval_eq']
  have hsub : g.support ⊆ insert 0 (Finset.univ.image (fun w : Fin (wireCount m d) =>
      toFinsupp (wireEquiv m d w).1)) := by
    intro s hs
    by_cases hs0 : s = 0
    · exact Finset.mem_insert.mpr (Or.inl hs0)
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      have hdeg_le : ∑ i : Fin m, s i ≤ dPlus d := by
        have h1 : s.sum (fun _ e => e) ≤ g.totalDegree :=
          Finset.le_sup (f := fun t : Fin m →₀ ℕ => t.sum fun _ e => e) hs
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
        exact h1.trans hg
      have hdeg_pos : 1 ≤ ∑ i : Fin m, s i := by
        by_contra h0
        have hsum0 : ∑ i : Fin m, s i = 0 := by omega
        apply hs0
        ext i
        have hle := Finset.single_le_sum (f := fun l => s l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      let α : Fin m → Fin (dPlus d + 1) := fun i =>
        ⟨s i, Nat.lt_succ_of_le ((Finset.single_le_sum (f := fun l => s l) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans hdeg_le)⟩
      have hα_mem : α ∈ monomFinset m d := by
        unfold monomFinset
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hdeg_pos, hdeg_le⟩
      refine Finset.mem_image.mpr ⟨(wireEquiv m d).symm ⟨α, hα_mem⟩, Finset.mem_univ _, ?_⟩
      rw [Equiv.apply_symm_apply]
      ext i; simp [toFinsupp, α]
  have hsum_ext : ∑ s ∈ g.support, g.coeff s * ∏ i : Fin m, x i ^ s i =
      ∑ s ∈ insert 0 (Finset.univ.image (fun w : Fin (wireCount m d) =>
        toFinsupp (wireEquiv m d w).1)), g.coeff s * ∏ i : Fin m, x i ^ s i :=
    Finset.sum_subset hsub fun s _ hs => by
      rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
  rw [hsum_ext]
  have h0_not_mem : (0 : Fin m →₀ ℕ) ∉ Finset.univ.image (fun w : Fin (wireCount m d) =>
      toFinsupp (wireEquiv m d w).1) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro w hw
    have hmem := (wireEquiv m d w).2
    unfold monomFinset at hmem
    rw [Finset.mem_filter] at hmem
    have h0 : monomDeg (wireEquiv m d w).1 = 0 := by
      unfold monomDeg
      refine Finset.sum_eq_zero fun i _ => ?_
      have := DFunLike.congr_fun hw i
      simpa [toFinsupp] using this
    omega
  rw [Finset.sum_insert h0_not_mem]
  congr 1
  · simp
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun w _ => ?_
      congr 1
    · intro w1 _ w2 _ hEq
      apply (wireEquiv m d).injective
      ext i
      have := DFunLike.congr_fun hEq i
      simpa [toFinsupp] using this

/-! ## Linear conditions on the second jet for a system `H` -/

lemma Lsq_cross (k : ℕ) (n : Fin k → ℤ) {i j : Fin k} (hij : i < j) :
    ((Lp k (-1) n) ^ 2).coeff (3 ^ (i : ℕ) + 3 ^ (j : ℕ)) = 8 * (n i : ℚ) * (n j : ℚ) := by
  rw [Lsq_coeff]
  have hc := Conjectures.CenterManuscripts.CuspSquareCoefficients k (-1) n
  dsimp only at hc
  have hcross := hc.2.2 i j hij
  rw [show L0 k n = C (-1 : ℤ) + ∑ l : Fin k, monomial (3 ^ (l : ℕ)) (4 * n l) from rfl, hcross]
  push_cast; ring

def quadCond (m d : ℕ) (w : Fin (wireCount m d)) (h2 : 2 ≤ monomDeg (wireEquiv m d w).1)
    (v : ℚ[X]) : Prop :=
  let α := (wireEquiv m d w).1
  let w1 := varWire m d (splitCoord α h2)
  let w2 := (wireEquiv m d).symm ⟨splitTail α h2, splitTail_mem (wireEquiv m d w).2 h2⟩
  if w1 = w2 then
    v.coeff (2 * 3 ^ w1.val) + 2 * v.coeff (3 ^ w.val) = 0
  else if w1 < w2 then
    v.coeff (3 ^ w1.val + 3 ^ w2.val) + 4 * v.coeff (3 ^ w.val) = 0
  else
    v.coeff (3 ^ w2.val + 3 ^ w1.val) + 4 * v.coeff (3 ^ w.val) = 0

def polyCond (m d : ℕ) (g : MvPolynomial (Fin m) ℤ) (v : ℚ[X]) : Prop :=
  (∑ w : Fin (wireCount m d), (g.coeff (toFinsupp (wireEquiv m d w).1) : ℚ) * v.coeff (3 ^ w.val)) -
    8 * (g.coeff 0 : ℚ) * v.coeff 0 = 0

def linH (m d : ℕ) (H : Finset (MvPolynomial (Fin m) ℤ)) (v : ℚ[X]) : Prop :=
  (∀ (w : Fin (wireCount m d)) (h2 : 2 ≤ monomDeg (wireEquiv m d w).1), quadCond m d w h2 v) ∧
  (∀ g ∈ H, polyCond m d g v)

lemma linH_zero (m d : ℕ) (H : Finset (MvPolynomial (Fin m) ℤ)) : linH m d H 0 := by
  refine ⟨fun w h2 => ?_, fun g _ => ?_⟩
  · unfold quadCond; dsimp only; split_ifs <;> simp
  · unfold polyCond; simp

lemma linH_add (m d : ℕ) (H : Finset (MvPolynomial (Fin m) ℤ)) (v w : ℚ[X])
    (hv : linH m d H v) (hw : linH m d H w) : linH m d H (v + w) := by
  refine ⟨fun i h2 => ?_, fun g hg => ?_⟩
  · have h1 := hv.1 i h2
    have h2' := hw.1 i h2
    unfold quadCond at h1 h2' ⊢
    dsimp only at h1 h2' ⊢
    split_ifs at h1 h2' ⊢ <;> simp only [coeff_add] <;> linear_combination h1 + h2'
  · have h1 := hv.2 g hg
    have h2' := hw.2 g hg
    unfold polyCond at h1 h2' ⊢
    simp only [coeff_add, mul_add, Finset.sum_add_distrib]
    linear_combination h1 + h2'

lemma linH_smul (m d : ℕ) (H : Finset (MvPolynomial (Fin m) ℤ)) (c : ℚ) (v : ℚ[X])
    (hv : linH m d H v) : linH m d H (C c * v) := by
  refine ⟨fun i h2 => ?_, fun g hg => ?_⟩
  · have h1 := hv.1 i h2
    unfold quadCond at h1 ⊢
    dsimp only at h1 ⊢
    split_ifs at h1 ⊢ <;> simp only [coeff_C_mul] <;> linear_combination c * h1
  · have h1 := hv.2 g hg
    unfold polyCond at h1 ⊢
    simp only [coeff_C_mul]
    have hsum : ∑ w : Fin (wireCount m d),
        (g.coeff (toFinsupp (wireEquiv m d w).1) : ℚ) * (c * v.coeff (3 ^ w.val)) =
        c * ∑ w : Fin (wireCount m d),
          (g.coeff (toFinsupp (wireEquiv m d w).1) : ℚ) * v.coeff (3 ^ w.val) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]; linear_combination c * h1

def liftSol (m d : ℕ) (x : Fin m → ℤ) : Fin (wireCount m d) → ℤ :=
  fun w => evalMonom x (wireEquiv m d w).1

lemma liftSol_varWire (m d : ℕ) (x : Fin m → ℤ) (j : Fin m) :
    liftSol m d x (varWire m d j) = x j := by
  unfold liftSol varWire
  rw [Equiv.apply_symm_apply]
  exact evalMonom_varMonom x j

lemma linH_iff (m d : ℕ) (H : Finset (MvPolynomial (Fin m) ℤ))
    (hdeg : ∀ g ∈ H, g.totalDegree ≤ dPlus d) (n : Fin (wireCount m d) → ℤ) :
    linH m d H (C (-1 / 17) * (Lp (wireCount m d) (-1) n) ^ 2) ↔
      ∃ x : Fin m → ℤ, (∀ g ∈ H, MvPolynomial.eval x g = 0) ∧ n = liftSol m d x := by
  have hquad_iff : ∀ (w : Fin (wireCount m d)) (h2 : 2 ≤ monomDeg (wireEquiv m d w).1),
      quadCond m d w h2 (C (-1 / 17) * (Lp (wireCount m d) (-1) n) ^ 2) ↔
        n w = n (varWire m d (splitCoord (wireEquiv m d w).1 h2)) *
          n ((wireEquiv m d).symm ⟨splitTail (wireEquiv m d w).1 h2,
            splitTail_mem (wireEquiv m d w).2 h2⟩) := fun w h2 => by
    unfold quadCond
    dsimp only
    set w1 := varWire m d (splitCoord (wireEquiv m d w).1 h2)
    set w2 := (wireEquiv m d).symm ⟨splitTail (wireEquiv m d w).1 h2,
      splitTail_mem (wireEquiv m d w).2 h2⟩
    by_cases heq : w1 = w2
    · rw [ite_eq_left_iff.mpr (fun h => absurd heq h), coeff_C_mul, coeff_C_mul, Lsq_c2, Lsq_c1, heq]
      constructor
      · intro h
        have hQ : (n w : ℚ) = (n w2 : ℚ) * (n w2 : ℚ) := by linarith
        exact_mod_cast hQ
      · intro h; rw [h]; push_cast; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]
      by_cases hlt : w1 < w2
      · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), coeff_C_mul, coeff_C_mul,
          Lsq_cross _ _ hlt, Lsq_c1]
        constructor
        · intro h
          have hQ : (n w : ℚ) = (n w1 : ℚ) * (n w2 : ℚ) := by linarith
          exact_mod_cast hQ
        · intro h; rw [h]; push_cast; ring
      · have hgt : w2 < w1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hlt), coeff_C_mul, coeff_C_mul,
          Lsq_cross _ _ hgt, Lsq_c1]
        constructor
        · intro h
          have hQ : (n w : ℚ) = (n w1 : ℚ) * (n w2 : ℚ) := by linarith
          exact_mod_cast hQ
        · intro h; rw [h]; push_cast; ring
  have hpoly_iff : ∀ g ∈ H,
      polyCond m d g (C (-1 / 17) * (Lp (wireCount m d) (-1) n) ^ 2) ↔
        g.coeff 0 + ∑ w : Fin (wireCount m d), g.coeff (toFinsupp (wireEquiv m d w).1) * n w = 0 := by
    intro g _
    unfold polyCond
    simp only [coeff_C_mul, Lsq_c1, Lsq_c0]
    have hsum : (∑ w : Fin (wireCount m d),
        (g.coeff (toFinsupp (wireEquiv m d w).1) : ℚ) * (-1 / 17 * (-2 * (n w : ℚ)))) =
        (2 / 17 : ℚ) * ∑ w : Fin (wireCount m d),
          (g.coeff (toFinsupp (wireEquiv m d w).1) : ℚ) * (n w : ℚ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]
    constructor
    · intro h
      have hQ : ((g.coeff 0 + ∑ w : Fin (wireCount m d),
          g.coeff (toFinsupp (wireEquiv m d w).1) * n w : ℤ) : ℚ) = 0 := by
        push_cast; linarith
      exact_mod_cast hQ
    · intro h
      have hQ : ((g.coeff 0 : ℚ) + ∑ w : Fin (wireCount m d),
          (g.coeff (toFinsupp (wireEquiv m d w).1) : ℚ) * (n w : ℚ)) = 0 := by
        exact_mod_cast h
      linarith
  constructor
  · rintro ⟨hq, hp⟩
    let x : Fin m → ℤ := fun j => n (varWire m d j)
    have hlift : ∀ (deg : ℕ) (w : Fin (wireCount m d)),
        monomDeg (wireEquiv m d w).1 = deg → n w = liftSol m d x w := by
      intro deg
      induction deg using Nat.strong_induction_on with
      | _ deg ih =>
        intro w hwdeg
        have hmem := (wireEquiv m d w).2
        unfold monomFinset at hmem
        rw [Finset.mem_filter] at hmem
        by_cases h1 : deg = 1
        · obtain ⟨j, hj⟩ := eq_varMonom_of_deg_one (hwdeg.trans h1)
          have hw_eq : w = varWire m d j := by
            apply (wireEquiv m d).injective
            ext i; simp only [varWire, Equiv.apply_symm_apply]; rw [hj]
          rw [hw_eq, liftSol_varWire]
        · have h2 : 2 ≤ monomDeg (wireEquiv m d w).1 := by omega
          have hstep := (hquad_iff w h2).mp (hq w h2)
          set w2 := (wireEquiv m d).symm ⟨splitTail (wireEquiv m d w).1 h2,
            splitTail_mem (wireEquiv m d w).2 h2⟩
          have hw2_deg : monomDeg (wireEquiv m d w2).1 < deg := by
            have := monomDeg_splitTail (wireEquiv m d w).1 h2
            simp only [w2, Equiv.apply_symm_apply]; omega
          have ihw2 := ih (monomDeg (wireEquiv m d w2).1) hw2_deg w2 rfl
          rw [hstep, ihw2]
          unfold liftSol
          rw [evalMonom_split x (wireEquiv m d w).1 h2]
          simp only [x, w2, Equiv.apply_symm_apply]
    have hn_eq : n = liftSol m d x := funext fun w => hlift _ w rfl
    refine ⟨x, fun g hg => ?_, hn_eq⟩
    rw [eval_mvPoly_eq g (hdeg g hg) x]
    have hpg := (hpoly_iff g hg).mp (hp g hg)
    simpa only [hn_eq, liftSol] using hpg
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun w h2 => (hquad_iff w h2).mpr ?_, fun g hg => (hpoly_iff g hg).mpr ?_⟩
    · rw [liftSol_varWire]
      simp only [liftSol, Equiv.apply_symm_apply]
      exact evalMonom_split x (wireEquiv m d w).1 h2
    · have := hx g hg
      rw [eval_mvPoly_eq g (hdeg g hg) x] at this
      exact this

/-! ## Normalization properties of `B = (⊤ : Subalgebra ℤ (BB k)).map (iZ k)` -/

private lemma exists_psi_div (z : RatFunc ℚ) :
    ∃ (p q : Polynomial ℤ), q ≠ 0 ∧ z = psi p / psi q := by
  have hclear : ∀ f : Polynomial ℚ, ∃ (d : ℕ) (g : Polynomial ℤ), 0 < d ∧
      Polynomial.C (d : ℚ) * f = g.map (Int.castRingHom ℚ) := by
    intro f
    let d : ℕ := f.support.prod (fun i => (f.coeff i).den)
    have hd : 0 < d := Finset.prod_pos fun i _ => (f.coeff i).den_pos
    have hdiv : ∀ i : ℕ, ((f.coeff i).den : ℕ) ∣ d := by
      intro i
      by_cases hi : i ∈ f.support
      · exact Finset.dvd_prod_of_mem _ hi
      · rw [Polynomial.notMem_support_iff.mp hi]; simp
    let g : Polynomial ℤ := ∑ i ∈ f.support,
      Polynomial.monomial i ((f.coeff i).num * ((d / (f.coeff i).den : ℕ) : ℤ))
    refine ⟨d, g, hd, ?_⟩
    ext i
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    have hgi : g.coeff i = ∑ j ∈ f.support,
        (if j = i then (f.coeff j).num * ((d / (f.coeff j).den : ℕ) : ℤ) else 0) := by
      change (Polynomial.lcoeff ℤ i) g = _
      dsimp only [g]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      exact Finsupp.single_apply
    rw [hgi, Finset.sum_ite_eq']
    simp only [eq_intCast]
    by_cases hi : i ∈ f.support
    · rw [ite_eq_left_iff.mpr (fun h => absurd hi h), Int.cast_mul, Int.cast_natCast]
      set r : ℚ := f.coeff i
      have hmul : (d : ℚ) = ((d / r.den : ℕ) : ℚ) * (r.den : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel (hdiv i)).symm
      have hrat : (r.den : ℚ) * r = (r.num : ℚ) := Rat.den_mul_eq_num r
      rw [hmul, mul_assoc, hrat]; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hi), Polynomial.notMem_support_iff.mp hi,
        mul_zero, Int.cast_zero]
  obtain ⟨d1, p, hd1, hp⟩ := hclear (RatFunc.num z)
  obtain ⟨d2, q, hd2, hq⟩ := hclear (RatFunc.denom z)
  have hden0 : RatFunc.denom z ≠ 0 := RatFunc.denom_ne_zero z
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hq
    have hd2Q : (Polynomial.C (d2 : ℚ) : Polynomial ℚ) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hd2.ne')
    exact (mul_eq_zero.mp hq).elim hd2Q hden0
  have hd10 : (Polynomial.C (d1 : ℤ) : Polynomial ℤ) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hd1.ne')
  refine ⟨Polynomial.C (d2 : ℤ) * p, Polynomial.C (d1 : ℤ) * q, mul_ne_zero hd10 hq0, ?_⟩
  rw [← RatFunc.num_div_denom z]
  have hd1Q : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (d1 : ℚ)) ≠ 0 := by
    rw [← map_zero (algebraMap (Polynomial ℚ) (RatFunc ℚ))]
    exact (RatFunc.algebraMap_injective ℚ).ne (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hd1.ne'))
  have hd2Q : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (d2 : ℚ)) ≠ 0 := by
    rw [← map_zero (algebraMap (Polynomial ℚ) (RatFunc ℚ))]
    exact (RatFunc.algebraMap_injective ℚ).ne (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hd2.ne'))
  have hdenRF : algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom z) ≠ 0 := by
    rw [← map_zero (algebraMap (Polynomial ℚ) (RatFunc ℚ))]
    exact (RatFunc.algebraMap_injective ℚ).ne hden0
  have hmapd1 : (Polynomial.C (d1 : ℤ)).map (Int.castRingHom ℚ) = Polynomial.C (d1 : ℚ) := by simp
  have hmapd2 : (Polynomial.C (d2 : ℤ)).map (Int.castRingHom ℚ) = Polynomial.C (d2 : ℚ) := by simp
  simp only [psi_apply, hmapd1, hmapd2, map_mul, ← hp, ← hq]
  field_simp [hd1Q, hd2Q, hdenRF]

lemma B_properties (k : ℕ) :
    let B : Subalgebra ℤ (RatFunc ℚ) := (⊤ : Subalgebra ℤ (BB k)).map (iZ k)
    B.FG ∧ IsIntegrallyClosed B ∧ IsFractionRing B (RatFunc ℚ) := by
  intro B
  have hFG : B.FG := Subalgebra.FG.map (iZ k) Algebra.FiniteType.out
  have hFrac : IsFractionRing B (RatFunc ℚ) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      exact isUnit_iff_ne_zero.mpr (by simpa using nonZeroDivisors.coe_ne_zero ⟨s, hs⟩)
    · intro z
      obtain ⟨p, q, hq0, rfl⟩ := exists_psi_div z
      have hpB : psi p ∈ B := ⟨algebraMap ℤ[X] (BB k) p, Algebra.mem_top, iota_alg (FA k) (FA_ne k) p⟩
      have hqB : psi q ∈ B := ⟨algebraMap ℤ[X] (BB k) q, Algebra.mem_top, iota_alg (FA k) (FA_ne k) q⟩
      have hqRF : psi q ≠ 0 := fun h => hq0 (psi_inj (h.trans (map_zero psi).symm))
      have hqB_nz : (⟨psi q, hqB⟩ : B) ≠ 0 := fun h => hqRF (congrArg Subtype.val h)
      refine ⟨(⟨psi p, hpB⟩, ⟨⟨psi q, hqB⟩, mem_nonZeroDivisors_of_ne_zero hqB_nz⟩), ?_⟩
      exact div_mul_cancel₀ (psi p) hqRF
    · intro a b hab
      exact ⟨1, by simp [Subtype.ext hab]⟩
  have hIC : IsIntegrallyClosed B := by
    have : IsDomain (BB k) := isDomainAway (FA k) (FA_ne k)
    have : IsIntegrallyClosed (BB k) := intClosedAway (FA k) (FA_ne k)
    let fB : BB k →+* B :=
      { toFun := fun b => ⟨iZ k b, ⟨b, Algebra.mem_top, rfl⟩⟩
        map_one' := by ext; exact map_one (iZ k)
        map_mul' := fun a b => by ext; exact map_mul (iZ k) a b
        map_zero' := by ext; exact map_zero (iZ k)
        map_add' := fun a b => by ext; exact map_add (iZ k) a b }
    let eB : BB k ≃+* B :=
      RingEquiv.ofBijective fB
        ⟨fun a b h => io_inj k (congrArg Subtype.val h),
         fun ⟨_, b, _, hb⟩ => ⟨b, Subtype.ext hb⟩⟩
    exact IsIntegrallyClosed.of_equiv eB
  exact ⟨hFG, hIC, hFrac⟩

end QuinticUniformConductor

open QuinticUniformConductor

theorem Conjectures.CenterManuscripts.QuinticUniformConductor : (by
  classical
  exact let q := fun (e : ℕ) (x y : RatFunc ℚ) => let U : Polynomial (RatFunc ℚ) := Polynomial.X; Polynomial.resultant ((U-1)^3*(U-2)^2-Polynomial.C (14+17*y)*U) ((U-1)^2*(U-2)*(1+Polynomial.C (17*(e : RatFunc ℚ))*(U-1))-Polynomial.C (7+17*x)*U) = 0; ∀ m b d : ℕ, ∃ B : Subalgebra ℤ (RatFunc ℚ), B.FG ∧ IsIntegrallyClosed B ∧ IsFractionRing B (RatFunc ℚ) ∧ ∃ c ∈ B, c ≠ 0 ∧ ∀ H : Finset (MvPolynomial (Fin m) ℤ), H.card ≤ b → (∀ g ∈ H, g.totalDegree ≤ d) → ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧ (∀ t : ℚ, algebraMap ℚ (RatFunc ℚ) t ∈ A ↔ ∃ z : ℤ, t = z) ∧ A ≤ B ∧ (∀ v ∈ B, c*v ∈ A) ∧ (∀ v ∈ B, IsIntegral A v) ∧ Nonempty ({n : Fin m → ℤ // ∀ g ∈ H, MvPolynomial.eval n g = 0} ≃ {p : RatFunc ℚ × RatFunc ℚ // p.1 ∈ A ∧ p.2 ∈ A ∧ q 0 p.1 p.2})) := by
  intro q m b d
  set k := wireCount m d
  let B : Subalgebra ℤ (RatFunc ℚ) := (⊤ : Subalgebra ℤ (BB k)).map (iZ k)
  obtain ⟨hB_fg, hB_IC, hB_frac⟩ := B_properties k
  let c : RatFunc ℚ := iZ k (algebraMap ℤ[X] (BB k) (JJ k ^ 3))
  have hc_mem : c ∈ B := ⟨algebraMap ℤ[X] (BB k) (JJ k ^ 3), Algebra.mem_top, rfl⟩
  have hc_ne : c ≠ 0 := by
    have hJne : JJ k ≠ 0 := by
      intro h0
      have := congrArg (fun p : ℤ[X] => p.coeff 0) h0
      simp only [JJ, TT_pow, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_zero,
        (dd_pos k).ne, ↓reduceIte, mul_zero, add_zero] at this
      omega
    intro h0
    have h1 : psi (JJ k ^ 3) = 0 := by
      simpa only [c, iZ_apply, iota_alg] using h0
    exact pow_ne_zero 3 hJne (psi_inj (h1.trans (map_zero psi).symm))
  refine ⟨B, hB_fg, hB_IC, hB_frac, c, hc_mem, hc_ne, ?_⟩
  intro H _ hdeg
  have hdeg' : ∀ g ∈ H, g.totalDegree ≤ dPlus d := fun g hg =>
    (hdeg g hg).trans (le_max_left d 1)
  let Ap := ApP k (linH m d H) (linH_zero m d H) (linH_add m d H) (linH_smul m d H)
  let A : Subalgebra ℤ (RatFunc ℚ) := Ap.map (iZ k)
  obtain ⟨hAp_fg, hAp_int⟩ :=
    ApP_integral_and_fg k (linH m d H) (linH_zero m d H) (linH_add m d H) (linH_smul m d H)
  have hA_fg : A.FG := Subalgebra.FG.map (iZ k) hAp_fg
  have hA_consts : ∀ t : ℚ, algebraMap ℚ (RatFunc ℚ) t ∈ A ↔ ∃ z : ℤ, t = z :=
    consts k A (fun x ⟨y, _, hy⟩ => ⟨y, hy⟩)
  have hA_le_B : A ≤ B := Subalgebra.map_mono le_top
  have hcond : ∀ v ∈ B, c * v ∈ A := by
    rintro v ⟨x, _, rfl⟩
    refine ⟨algebraMap ℤ[X] (BB k) (JJ k ^ 3) * x, ?_, map_mul (iZ k) _ _⟩
    change goodP k (linH m d H) (rhoN k 3 (algebraMap ℤ[X] (BB k) (JJ k ^ 3) * x))
    rw [map_mul, map_pow, map_pow, rhoN_alg, rho0_JJ, mkN_J_pow, zero_mul]
    rw [show (0 : EN k 3) = mkN k 3 (C 0) by simp]
    exact goodP_C k (linH_zero m d H) 0
  have hint : ∀ v ∈ B, IsIntegral A v := by
    rintro v ⟨x, _, rfl⟩
    obtain ⟨p, hpm, hp0⟩ := hAp_int x
    let φ : Ap →+* A :=
      { toFun := fun a => ⟨iZ k a.1, ⟨a.1, a.2, rfl⟩⟩
        map_one' := by ext; exact map_one (iZ k)
        map_mul' := fun a b => by ext; exact map_mul (iZ k) a.1 b.1
        map_zero' := by ext; exact map_zero (iZ k)
        map_add' := fun a b => by ext; exact map_add (iZ k) a.1 b.1 }
    refine ⟨p.map φ, hpm.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap A (RatFunc ℚ)).comp φ = (iZ k).toRingHom.comp (algebraMap Ap (BB k)) := by
      ext a; rfl
    rw [hcomp]
    change Polynomial.eval₂ ((iZ k).toRingHom.comp (algebraMap Ap (BB k))) ((iZ k).toRingHom x) p = 0
    rw [← Polynomial.hom_eval₂, hp0, map_zero]
  let f : {n : Fin m → ℤ // ∀ g ∈ H, MvPolynomial.eval n g = 0} →
      {p : RatFunc ℚ × RatFunc ℚ // p.1 ∈ A ∧ p.2 ∈ A ∧ q 0 p.1 p.2} :=
    fun n =>
      ⟨(iZ k (Xn k (liftSol m d n.1)), iZ k (Yn k (liftSol m d n.1))),
        ⟨Xn k (liftSol m d n.1),
          ⟨-7 / 17, _, lt_of_le_of_lt (natDegree_C_mul_le _ _) (Lsq_natDeg k (-1) _),
            (linH_iff m d H hdeg' (liftSol m d n.1)).mpr ⟨n.1, n.2, rfl⟩, rho3_Xn k _⟩, rfl⟩,
        ⟨Yn k (liftSol m d n.1),
          ⟨-14 / 17, 0, by rw [natDegree_zero]; exact dd_pos k, linH_zero m d H, rho3_Yn k _⟩, rfl⟩,
        qq_pt k _⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro n1 n2 hEq
      have h1 : iZ k (Xn k (liftSol m d n1.1)) = iZ k (Xn k (liftSol m d n2.1)) :=
        congrArg (fun p => p.1.1) hEq
      have h2 : liftSol m d n1.1 = liftSol m d n2.1 := Xn_inj k _ _ (io_inj k h1)
      apply Subtype.ext
      funext j
      have := congrFun h2 (varWire m d j)
      rwa [liftSol_varWire, liftSol_varWire] at this
    · rintro ⟨⟨x, y⟩, hxA, hyA, hq⟩
      obtain ⟨xb, hxb, hxe⟩ := hxA
      obtain ⟨yb, hyb, hye⟩ := hyA
      dsimp only at hxe hye hq
      have hq' : qq (io k xb) (io k yb) := by
        rw [← hxe, ← hye] at hq
        exact hq
      obtain ⟨n, hlin, rfl, rfl⟩ :=
        backP k (linH m d H) (linH_zero m d H) (linH_add m d H) (linH_smul m d H) xb yb hxb hq'
      obtain ⟨x0, hx0, rfl⟩ := (linH_iff m d H hdeg' n).mp hlin
      refine ⟨⟨x0, hx0⟩, ?_⟩
      apply Subtype.ext
      exact Prod.ext hxe hye
  exact ⟨A, hA_fg, hA_consts, hA_le_B, hcond, hint, ⟨Equiv.ofBijective f hf_bij⟩⟩
