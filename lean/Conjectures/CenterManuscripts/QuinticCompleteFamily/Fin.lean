import Mathlib
import Conjectures.CenterManuscripts.QuinticCompleteFamily.Lifts

/-! Finite generation of A' (Artin-Tate): B is a finite A'-module, spanned by the powers
X^j, j < 6d. -/

open Polynomial

namespace QCF
noncomputable section

variable {k : ℕ} (Qs : List (MvPolynomial (Fin k) ℤ))

abbrev Xb (k : ℕ) : BB k := al k X

theorem al_aeval (p : ℤ[X]) : al k p = aeval (Xb k) p := by
  have := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℤ[X] (BB k)) (X : ℤ[X]) p
  rw [aeval_X_left_apply] at this
  exact this.symm

def NN (k : ℕ) : ℤ[X] := JL k ^ 3 * JJ k ^ 3

theorem kerJ_NN : kerJ k (al k (NN k)) := by
  refine ⟨?_, ?_⟩
  · rw [rL_al, mkN_eq_zero, NN, map_mul, map_pow, rho0_JL]; exact dvd_mul_right _ _
  · rw [rJ_al, mkN_eq_zero, NN, map_mul, map_pow, map_pow, rho0_JJ]; exact dvd_mul_left _ _

def DD (k : ℕ) : ℕ := 6 * dd k

theorem NN_natDeg : (NN k).natDegree = DD k := by
  rw [NN, natDegree_mul (pow_ne_zero _ (JL_ne k)) (pow_ne_zero _ (JJ_ne k)), natDegree_pow,
    natDegree_pow, JL_natDeg, JJ_natDeg, DD]; ring

theorem NN_lc : (NN k).leadingCoeff = 2 ^ 3 * 17 ^ (6 * dd k) := by
  rw [NN, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_pow, JL_lc, JJ_lc]; ring

def MM : Submodule (Ap Qs) (BB k) :=
  Submodule.span (Ap Qs) (Set.range (fun j : Fin (DD k) => Xb k ^ (j : ℕ)))

theorem mul_mem_MM (a m : BB k) (ha : a ∈ Ap Qs) (hm : m ∈ MM Qs) : a * m ∈ MM Qs :=
  (MM Qs).smul_mem ⟨a, ha⟩ hm

theorem pow_mem_MM (j : ℕ) (hj : j < DD k) : Xb k ^ j ∈ MM Qs :=
  Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

theorem DD_pos : 0 < DD k := by unfold DD; have := dd_pos k; omega

theorem one_mem_MM : (1 : BB k) ∈ MM Qs := by
  have := pow_mem_MM Qs 0 DD_pos; rwa [pow_zero] at this

theorem ap_mem_MM (a : BB k) (ha : a ∈ Ap Qs) : a ∈ MM Qs := by
  have := mul_mem_MM Qs a 1 ha (one_mem_MM Qs); rwa [mul_one] at this

theorem int_mem_Ap (z : ℤ) : (z : BB k) ∈ Ap Qs := by
  rw [← eq_intCast (algebraMap ℤ (BB k))]; exact (Ap Qs).algebraMap_mem z

theorem top_pow_mem : Xb k ^ DD k ∈ MM Qs := by
  set ℓ := half k ^ 3 * inv17 k ^ (6 * dd k)
  have hℓ : diag k ℓ ((1 / 2) ^ 3 * (1 / 17) ^ (6 * dd k)) :=
    diag_mul k _ _ _ _ (diag_pow k _ _ (diag_half k) 3) (diag_pow k _ _ (diag_inv17 k) _)
  have hℓA : ℓ ∈ Ap Qs := diag_mem Qs _ _ hℓ
  set lc : ℤ := 2 ^ 3 * 17 ^ (6 * dd k)
  have hsum : al k (NN k) = ∑ i ∈ Finset.range (DD k), ((NN k).coeff i : BB k) * Xb k ^ i +
      (lc : BB k) * Xb k ^ DD k := by
    rw [al_aeval, aeval_eq_sum_range, NN_natDeg, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_); rw [Algebra.smul_def, eq_intCast]
    · rw [Algebra.smul_def, eq_intCast, ← NN_natDeg, coeff_natDegree, NN_lc]
  have hker : kerJ k (1 - ℓ * (lc : BB k)) := by
    have hc : ((1 / 2 : ℚ) ^ 3 * (1 / 17) ^ (6 * dd k)) * (lc : ℚ) = 1 := by
      simp only [lc]; push_cast; rw [one_div_pow, one_div_pow]; field_simp; norm_num
    have hl1 : ((lc : ℤ) : EN (Jl k) 3) = mkN (Jl k) 3 (C (lc : ℚ)) := by simp
    have hl2 : ((lc : ℤ) : EN (Jq k) 3) = mkN (Jq k) 3 (C (lc : ℚ)) := by simp
    refine ⟨?_, ?_⟩
    · rw [map_sub, map_one, map_mul, hℓ.1, map_intCast, hl1, ← map_mul, ← C_mul, hc, C_1, map_one,
        sub_self]
    · rw [map_sub, map_one, map_mul, hℓ.2, map_intCast, hl2, ← map_mul, ← C_mul, hc, C_1, map_one,
        sub_self]
  have key : Xb k ^ DD k = ℓ * al k (NN k) -
      ∑ i ∈ Finset.range (DD k), (ℓ * ((NN k).coeff i : BB k)) * Xb k ^ i +
      (1 - ℓ * (lc : BB k)) * Xb k ^ DD k := by
    rw [hsum, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
    ring
  rw [key]
  refine add_mem (sub_mem ?_ ?_) ?_
  · exact ap_mem_MM Qs _ (mul_mem hℓA (kerJ_mem Qs _ kerJ_NN))
  · refine sum_mem (fun i hi => mul_mem_MM Qs _ _ (mul_mem hℓA (int_mem_Ap Qs _)) ?_)
    exact pow_mem_MM Qs i (Finset.mem_range.mp hi)
  · rw [mul_comm]
    exact ap_mem_MM Qs _ (kerJ_mem Qs _ (kerJ_mul k _ _ hker))

theorem X_mul_mem (m : BB k) (hm : m ∈ MM Qs) : Xb k * m ∈ MM Qs := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [← pow_succ']
    by_cases h : (j : ℕ) + 1 < DD k
    · exact pow_mem_MM Qs _ h
    · have : (j : ℕ) + 1 = DD k := by have := j.isLt; omega
      rw [this]; exact top_pow_mem Qs
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have : Xb k * (a • x) = (a : BB k) * (Xb k * x) := by
      rw [Subalgebra.smul_def]; ring
    rw [this]; exact mul_mem_MM Qs _ _ a.2 hx

/-- multipliers of MM -/
def Mu (b : BB k) : Prop := ∀ m ∈ MM Qs, b * m ∈ MM Qs

theorem Mu_ap (a : BB k) (ha : a ∈ Ap Qs) : Mu Qs a := fun m hm => mul_mem_MM Qs a m ha hm

theorem Mu_add (a b : BB k) (ha : Mu Qs a) (hb : Mu Qs b) : Mu Qs (a + b) :=
  fun m hm => by rw [add_mul]; exact add_mem (ha m hm) (hb m hm)

theorem Mu_mul (a b : BB k) (ha : Mu Qs a) (hb : Mu Qs b) : Mu Qs (a * b) :=
  fun m hm => by rw [mul_assoc]; exact ha _ (hb m hm)

theorem Mu_sub (a b : BB k) (ha : Mu Qs a) (hb : Mu Qs b) : Mu Qs (a - b) :=
  fun m hm => by rw [sub_mul]; exact sub_mem (ha m hm) (hb m hm)

theorem Mu_pow (a : BB k) (ha : Mu Qs a) (n : ℕ) : Mu Qs (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun m hm => by rwa [one_mul]
  | succ n ih => rw [pow_succ]; exact Mu_mul Qs _ _ ih ha

theorem Mu_X : Mu Qs (Xb k) := fun m hm => X_mul_mem Qs m hm

theorem Mu_sum {ι : Type} (s : Finset ι) (f : ι → BB k) (h : ∀ i ∈ s, Mu Qs (f i)) :
    Mu Qs (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Mu_ap Qs 0 (zero_mem _)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact Mu_add Qs _ _ (h j (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem Mu_prod {ι : Type} (s : Finset ι) (f : ι → BB k) (h : ∀ i ∈ s, Mu Qs (f i)) :
    Mu Qs (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Mu_ap Qs 1 (one_mem _)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact Mu_mul Qs _ _ (h j (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem Mu_al (p : ℤ[X]) : Mu Qs (al k p) := by
  rw [al_aeval, aeval_eq_sum_range]
  refine Mu_sum Qs _ _ (fun i _ => ?_)
  rw [Algebra.smul_def, eq_intCast]
  exact Mu_mul Qs _ _ (Mu_ap Qs _ (int_mem_Ap Qs _)) (Mu_pow Qs _ (Mu_X Qs) i)

theorem Mu_inv (u : (BB k)ˣ) (q : BB k) (hq : Mu Qs q) (hk : kerJ k ((u : BB k) * q - 1)) :
    Mu Qs (((u⁻¹ : (BB k)ˣ) : BB k)) := by
  have e : ((u⁻¹ : (BB k)ˣ) : BB k) = q - ((u⁻¹ : (BB k)ˣ) : BB k) * ((u : BB k) * q - 1) := by
    have : ((u⁻¹ : (BB k)ˣ) : BB k) * (u : BB k) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    linear_combination q * this
  rw [e]
  exact Mu_sub Qs _ _ hq (Mu_ap Qs _ (kerJ_mem Qs _ (kerJ_mul k _ _ hk)))

theorem Mu_fUinv (i : Fin k) : Mu Qs (((fU k i)⁻¹ : (BB k)ˣ) : BB k) := by
  apply Mu_inv Qs _ (al k (1 - RR k i + RR k i ^ 2)) (Mu_al Qs _)
  have e : ((fU k i : (BB k)ˣ) : BB k) * al k (1 - RR k i + RR k i ^ 2) - 1 = al k (RR k i ^ 3) := by
    rw [fU_val, ← map_mul, ← map_one (algebraMap ℤ[X] (BB k)), ← map_sub, FF_main]; congr 1; ring
  rw [e]
  have hR : rho0 (RR k i) = C 3 * X ^ (3 ^ (i : ℕ)) * Jl k * Jq k ^ 3 := by
    rw [RR]; simp only [map_mul, map_pow, rho0_C, rho0_TT, rho0_JL, rho0_JJ]; simp
  refine ⟨?_, ?_⟩
  · rw [rL_al, mkN_eq_zero, map_pow, hR]
    exact ⟨(C 3 * X ^ (3 ^ (i : ℕ)) * Jq k ^ 3) ^ 3, by ring⟩
  · rw [rJ_al, mkN_eq_zero, map_pow, hR]
    exact ⟨(C 3 * X ^ (3 ^ (i : ℕ)) * Jl k) ^ 3 * Jq k ^ 6, by ring⟩

def gq (k : ℕ) : BB k := al k (EL k) * (1 + 3 * half k ^ 2 * al k (JL k) - 15 * half k ^ 4 * al k (JL k) ^ 2) +
  al k (EQ k) * (half k + 9 * half k ^ 2 * al k (JJ k) ^ 2)

theorem Mu_gq : Mu Qs (gq k) := by
  have hh : Mu Qs (half k) := Mu_ap Qs _ (diag_mem Qs _ _ (diag_half k))
  unfold gq
  refine Mu_add Qs _ _ (Mu_mul Qs _ _ (Mu_al Qs _) ?_) (Mu_mul Qs _ _ (Mu_al Qs _) ?_)
  · refine Mu_sub Qs _ _ (Mu_add Qs _ _ (Mu_ap Qs 1 (one_mem _)) ?_) ?_
    · exact Mu_mul Qs _ _ (Mu_mul Qs _ _ (Mu_ap Qs _ (int_mem_Ap Qs 3)) (Mu_pow Qs _ hh 2)) (Mu_al Qs _)
    · exact Mu_mul Qs _ _ (Mu_mul Qs _ _ (Mu_ap Qs _ (int_mem_Ap Qs 15)) (Mu_pow Qs _ hh 4))
        (Mu_pow Qs _ (Mu_al Qs _) 2)
  · exact Mu_add Qs _ _ hh (Mu_mul Qs _ _ (Mu_mul Qs _ _ (Mu_ap Qs _ (int_mem_Ap Qs 9))
      (Mu_pow Qs _ hh 2)) (Mu_pow Qs _ (Mu_al Qs _) 2))

theorem ker_gq : kerJ k ((gU k : BB k) * gq k - 1) := by
  have h1 := (diag_half k).1
  have h2 := (diag_half k).2
  refine ⟨?_, ?_⟩
  · have e : rL k 3 ((gU k : BB k) * gq k - 1) = mkN (Jl k) 3 (rho0 (GG k) *
        (1 + 3 * C (1 / 2) ^ 2 * Jl k - 15 * C (1 / 2) ^ 4 * Jl k ^ 2) - 1) := by
      rw [gq, gU_val]
      simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat]
      rw [rL_EL, rL_EQ, h1]
      simp only [rL_al, rho0_JL]
      ring
    rw [e, mkN_eq_zero, rho0_GG]
    refine ⟨C (197 / 64) - C (15 / 32) * Jl k - C (75 / 64) * Jl k ^ 2, ?_⟩
    rw [show Jq k = C (1 / 2) * (Jl k + 1) by apply Polynomial.funext; intro t; simp [Jq, Jl]; ring]
    apply Polynomial.funext; intro t; simp; ring
  · have e : rJ k 3 ((gU k : BB k) * gq k - 1) = mkN (Jq k) 3 ((C 2 - C 9 * Jq k ^ 2) *
        (C (1 / 2) + 9 * C (1 / 2) ^ 2 * Jq k ^ 2) - 1) := by
      rw [gq]
      simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat]
      rw [rJ_gU k 3 le_rfl, rJ_EL, rJ_EQ, h2]
      simp only [rJ_al, rho0_JJ, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [e, mkN_eq_zero]
    refine ⟨-(C (81 / 4) * Jq k), ?_⟩
    apply Polynomial.funext; intro t; simp; ring

theorem Mu_all (b : BB k) : Mu Qs b := by
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj (FA k) b
  have hinv : Mu Qs (((gU k * ∏ i, fU k i)⁻¹ : (BB k)ˣ) : BB k) := by
    rw [mul_inv, ← Finset.prod_inv_distrib, Units.val_mul, Units.coe_prod]
    exact Mu_mul Qs _ _ (Mu_inv Qs _ _ (Mu_gq Qs) ker_gq) (Mu_prod Qs _ _ (fun i _ => Mu_fUinv Qs i))
  have e : b = al k a * (((gU k * ∏ i, fU k i)⁻¹ : (BB k)ˣ) : BB k) ^ n := by
    rw [show al k a = algebraMap ℤ[X] (BB k) a from rfl, ← h, FA_val, mul_assoc, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow,
      mul_one]
  rw [e]
  exact Mu_mul Qs _ _ (Mu_al Qs _) (Mu_pow Qs _ hinv n)

theorem MM_top : MM Qs = ⊤ := by
  rw [eq_top_iff]
  intro b _
  have := Mu_all Qs b 1 (one_mem_MM Qs)
  rwa [mul_one] at this

theorem module_fg : (⊤ : Submodule (Ap Qs) (BB k)).FG := by
  rw [← MM_top]; exact Submodule.fg_span (Set.finite_range _)

theorem alg_fg (k : ℕ) : (⊤ : Subalgebra ℤ (BB k)).FG := by
  classical
  let S : Finset (BB k) := insert (Xb k) (insert (((gU k)⁻¹ : (BB k)ˣ) : BB k)
    (Finset.univ.image (fun i : Fin k => (((fU k i)⁻¹ : (BB k)ˣ) : BB k))))
  refine ⟨S, ?_⟩
  rw [eq_top_iff]
  intro b _
  set T := Algebra.adjoin ℤ (S : Set (BB k))
  have hX : Xb k ∈ T := Algebra.subset_adjoin (by simp [S])
  have hg : (((gU k)⁻¹ : (BB k)ˣ) : BB k) ∈ T := Algebra.subset_adjoin (by simp [S])
  have hf : ∀ i : Fin k, (((fU k i)⁻¹ : (BB k)ˣ) : BB k) ∈ T :=
    fun i => Algebra.subset_adjoin (by simp [S])
  have hal : ∀ p : ℤ[X], al k p ∈ T := by
    intro p
    rw [al_aeval]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (by simp [S]))
      (Polynomial.aeval_mem_adjoin_singleton ℤ (Xb k))
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj (FA k) b
  have e : b = al k a * (((gU k * ∏ i, fU k i)⁻¹ : (BB k)ˣ) : BB k) ^ n := by
    rw [show al k a = algebraMap ℤ[X] (BB k) a from rfl, ← h, FA_val, mul_assoc, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow,
      mul_one]
  rw [e, mul_inv, ← Finset.prod_inv_distrib, Units.val_mul, Units.coe_prod]
  exact mul_mem (hal a) (pow_mem (mul_mem hg (prod_mem (fun i _ => hf i))) n)

theorem Ap_fg : (Ap Qs).FG := by
  have := fg_of_fg_of_fg (A := ℤ) (B := Ap Qs) (C := BB k) (alg_fg k) (module_fg Qs)
    Subtype.val_injective
  exact (Subalgebra.fg_top _).mp this

end
end QCF
