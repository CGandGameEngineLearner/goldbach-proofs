import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothUpperBoxBase

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

namespace FerroHelix

section SingleBoxResUpper

/-- Parseval slice bound for a single particle coordinate `r : Fin p`:
if `u` is a linear combination of `modeProduct (nBoxMode L)` words with every coordinate
satisfying `β' * nBoxEig L (m r) ≤ K1 / 2`, then
`∑_{k : β' eB (k r) > K1} (coeff (tensorWord φB) u k)^2 ≤ |Lset| * (2 CV / K1)^2 * ∑ x, u x^2`. -/
lemma tensor_overlap_coord {L : Fin 3 → ℕ} {p : ℕ}
    (φB : Rect L → Rect L → ℝ) (eB : Rect L → ℝ)
    (eN_idx : Fin (Fintype.card (Rect L)) ≃ Rect L)
    (K1 CV δ α β' : ℝ) (hK1 : 0 < K1) (hCV : 0 ≤ CV) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ' : 0 ≤ β')
    (HB HV HH : (Rect L → ℝ) → (Rect L → ℝ))
    (hrel : ∀ f x, HB f x = (1 - δ) * HH f x - α * HV f x)
    (hHH : ∀ f x, HH f x = ∑ y, rectLap false L x y * f y)
    (hV_l2 : ∀ f, ∑ x, (β' * HV f x) ^ 2 ≤ CV ^ 2 * ∑ x, f x ^ 2)
    (hφ_on : ∀ i j, ∑ x, φB i x * φB j x = if i = j then 1 else 0)
    (hφ_eig : ∀ i x, HB (φB i) x = eB i * φB i x)
    (hB_sym : ∀ f g, ∑ x, f x * HB g x = ∑ x, HB f x * g x)
    (u : (Fin p → Rect L) → ℝ) (r : Fin p)
    (hu_supp : ∀ x : Fin p → Rect L, ∀ m : Rect L, K1 / 2 < β' * nBoxEig L m →
      ∑ y : Rect L, u (Function.update x r y) * nBoxMode L m y = 0) :
    let Lset : Finset (Rect L) := Finset.univ.filter fun m : Rect L => β' * nBoxEig L m ≤ K1 / 2
    ∑ k ∈ Finset.univ.filter (fun k : Fin p → Rect L => K1 < β' * eB (k r)),
        (coeff (tensorWord φB) u k) ^ 2 ≤
      (Lset.card : ℝ) * (2 * CV / K1) ^ 2 * ∑ x : Fin p → Rect L, u x ^ 2 := by
  intro Lset
  let φF : Fin (Fintype.card (Rect L)) → Rect L → ℝ := fun i => φB (eN_idx i)
  let eBF : Fin (Fintype.card (Rect L)) → ℝ := fun i => eB (eN_idx i)
  have hφF_on : ∀ i j, ∑ x, φF i x * φF j x = if i = j then 1 else 0 := fun i j => by
    dsimp [φF]; rw [hφ_on]; by_cases h : i = j
    · subst h; simp
    · simp [h, eN_idx.injective.ne h]
  have hφF_eig : ∀ i x, HB (φF i) x = eBF i * φF i x := fun i x => hφ_eig (eN_idx i) x
  -- Factor `coeff` along coordinate `r` using a bijection `(Fin p → Rect L) ≃ Rect L × ({t // t ≠ r} → Rect L)`.
  let eSplit : (Fin p → Rect L) ≃ Rect L × ({t : Fin p // t ≠ r} → Rect L) :=
    { toFun := fun x => (x r, fun t => x t.val)
      invFun := fun ⟨y, x'⟩ t => if h : t = r then y else x' ⟨t, h⟩
      left_inv := fun x => funext fun t => by by_cases h : t = r <;> simp [h]
      right_inv := fun ⟨y, x'⟩ => by
        apply Prod.ext
        · simp
        · funext ⟨t, ht⟩; simp [ht] }
  let gSlice : ({t : Fin p // t ≠ r} → Rect L) → Rect L → ℝ := fun x' y => u (eSplit.symm (y, x'))
  have hg_eq : ∀ x' y, gSlice x' y = u (Function.update (eSplit.symm (y, x')) r y) := fun x' y => by
    dsimp [gSlice]; congr 1; funext t
    by_cases h : t = r
    · subst h; simp [eSplit]
    · simp [Function.update, h]
  have hcoeff_fac : ∀ k : Fin p → Rect L,
      coeff (tensorWord φB) u k =
        ∑ x' : {t : Fin p // t ≠ r} → Rect L,
          (∏ t : {t : Fin p // t ≠ r}, φB (k t.val) (x' t)) *
          (∑ y : Rect L, gSlice x' y * φB (k r) y) := fun k => by
    unfold coeff tensorWord tMode
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    have hprod : ∏ t : Fin p, φB (k t) (eSplit.symm (y, x') t) =
        φB (k r) y * ∏ t : {t : Fin p // t ≠ r}, φB (k t.val) (x' t) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      congr 1
      · simp [eSplit]
      · refine Finset.prod_bij (fun t ht => ⟨t, (Finset.mem_erase.mp ht).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨t, ht⟩ _ => ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩, rfl⟩)
          (fun t ht => by simp [eSplit, (Finset.mem_erase.mp ht).1])
    rw [hprod]; dsimp [gSlice]; ring
  -- Parseval in the `p - 1` coordinates `{t // t ≠ r}`!
  have hpars_rest : ∀ f : ({t : Fin p // t ≠ r} → Rect L) → ℝ,
      ∑ k' : {t : Fin p // t ≠ r} → Rect L,
        (∑ x' : {t : Fin p // t ≠ r} → Rect L, (∏ t, φB (k' t) (x' t)) * f x') ^ 2 =
      ∑ x' : {t : Fin p // t ≠ r} → Rect L, f x' ^ 2 := fun f => by
    have ho : ∀ k1 k2 : {t : Fin p // t ≠ r} → Rect L,
        ∑ x' : {t : Fin p // t ≠ r} → Rect L, (∏ t, φB (k1 t) (x' t)) * (∏ t, φB (k2 t) (x' t)) =
          if k1 = k2 then 1 else 0 :=
      tMode_orth (X := fun _ : {t : Fin p // t ≠ r} => Rect L) (fun _ => φB) (fun _ => hφ_on)
    have h := modes_parseval (fun k' x' => ∏ t, φB (k' t) (x' t)) ho f f
    simpa only [coeff, sq] using h
  have hsum_eq : ∑ k ∈ Finset.univ.filter (fun k : Fin p → Rect L => K1 < β' * eB (k r)),
        (coeff (tensorWord φB) u k) ^ 2 =
      ∑ x' : {t : Fin p // t ≠ r} → Rect L,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Rect L)) => K1 < β' * eBF i),
          (∑ y : Rect L, gSlice x' y * φF i y) ^ 2 := by
    have hbij_in : ∑ k ∈ Finset.univ.filter (fun k : Fin p → Rect L => K1 < β' * eB (k r)),
          (coeff (tensorWord φB) u k) ^ 2 =
        ∑ z ∈ Finset.univ.filter (fun z : Rect L × ({t : Fin p // t ≠ r} → Rect L) => K1 < β' * eB (eSplit.symm z r)),
          (coeff (tensorWord φB) u (eSplit.symm z)) ^ 2 :=
      (Finset.sum_bij (fun z _ => eSplit.symm z)
        (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
        (fun _ _ _ _ h => eSplit.symm.injective h)
        (fun k hk => ⟨eSplit k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hk).2⟩, eSplit.symm_apply_apply k⟩)
        (fun _ _ => rfl)).symm
    rw [hbij_in]
    have hstep1 : ∑ z ∈ Finset.univ.filter (fun z : Rect L × ({t : Fin p // t ≠ r} → Rect L) => K1 < β' * eB (eSplit.symm z r)),
          (coeff (tensorWord φB) u (eSplit.symm z)) ^ 2 =
        ∑ kr ∈ Finset.univ.filter (fun kr : Rect L => K1 < β' * eB kr),
          ∑ x' : {t : Fin p // t ≠ r} → Rect L, (∑ y : Rect L, gSlice x' y * φB kr y) ^ 2 := by
      have hfil2 : ∑ z ∈ Finset.univ.filter (fun z : Rect L × ({t : Fin p // t ≠ r} → Rect L) => K1 < β' * eB (eSplit.symm z r)),
            (coeff (tensorWord φB) u (eSplit.symm z)) ^ 2 =
          ∑ kr ∈ Finset.univ.filter (fun kr : Rect L => K1 < β' * eB kr),
            ∑ k' : {t : Fin p // t ≠ r} → Rect L,
              (∑ x', (∏ t, φB (k' t) (x' t)) * (∑ y, gSlice x' y * φB kr y)) ^ 2 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
        refine Finset.sum_congr rfl fun kr _ => ?_
        by_cases hkr : K1 < β' * eB kr
        · rw [ite_eq_left hkr]; refine Finset.sum_congr rfl fun k' _ => ?_
          rw [ite_eq_left (by simpa [eSplit] using hkr), hcoeff_fac]; congr 1
          exact Finset.sum_congr rfl fun x' _ => by
            congr 1
            · exact Finset.prod_congr rfl fun ⟨t, ht⟩ _ => by simp [eSplit, ht]
            · simp [eSplit]
        · rw [ite_eq_right hkr]; exact Finset.sum_eq_zero fun k' _ => by
            rw [ite_eq_right (by simpa [eSplit] using hkr)]
      rw [hfil2]; exact Finset.sum_congr rfl fun kr _ => hpars_rest _
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    refine (Finset.sum_bij (fun i _ => eN_idx i)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => eN_idx.injective h)
      (fun kr hkr => ⟨eN_idx.symm kr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [eBF] using (Finset.mem_filter.mp hkr).2⟩, eN_idx.apply_symm_apply kr⟩)
      (fun _ _ => rfl)).symm
  rw [hsum_eq]
  calc ∑ x', ∑ i ∈ Finset.univ.filter (fun i => K1 < β' * eBF i), (∑ y, gSlice x' y * φF i y) ^ 2
      ≤ ∑ x', (Lset.card : ℝ) * (2 * CV / K1) ^ 2 * ∑ y, gSlice x' y ^ 2 := by
        refine Finset.sum_le_sum fun x' _ => ?_
        exact overlap_high_low_le (nBoxEig L) eBF K1 CV δ α β' hK1 hCV hδ0 hδ1 hα0 hα1 hβ'
          HB HV HH hrel hV_l2 φF (nBoxMode L) hφF_on
          (fun k j => (nBoxMode_orth L k j).trans (by by_cases h : k = j <;> simp [h]))
          hφF_eig (fun k x => (hHH _ _).trans (nBoxMode_eigen L k x)) (nBoxEig_nonneg L) hB_sym (gSlice x')
          (fun m hm => by
            have hupd : ∀ y : Rect L, Function.update (eSplit.symm (m, x')) r y = eSplit.symm (y, x') :=
              fun y => funext fun t => by by_cases h : t = r <;> simp [eSplit, h]
            have := hu_supp (eSplit.symm (m, x')) m hm
            simpa only [hupd] using this) rfl
    _ = (Lset.card : ℝ) * (2 * CV / K1) ^ 2 * ∑ x : Fin p → Rect L, u x ^ 2 := by
        rw [← Finset.mul_sum]; congr 1
        rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Finset.sum_comm]

/-- If a word is not in `lowWords L Meff p'` and has no zero-mode factor, some factor exceeds `K1`. -/
private lemma lowWord_not_mem_imp_bad {L : Fin 3 → ℕ} {p' Meff : ℕ}
    {F δ βl K1 : ℝ} {eBB : Rect L → ℝ}
    (hF : 0 < F) (hδ : 0 < δ) (hβl : 0 < βl)
    (hL_pos : ∀ j : Fin 3, 1 ≤ L j)
    (hLF : ∀ j : Fin 3, (L j : ℝ) ≤ 2 * F * Real.sqrt βl)
    (hMeff : Meff = ⌊Real.sqrt (K1 * F ^ 2 / δ)⌋₊ + 1)
    (hK1_pos : 0 < K1)
    (hweyl1B : ∀ k : Rect L, 2 * δ * nBoxEig L k ≤ eBB k)
    {k : Fin p' → Rect L}
    (hk : k ∉ lowWords L Meff p')
    (h0 : ∀ r : Fin p', ∃ j : Fin 3, (k r j).val ≠ 0) :
    ∃ r : Fin p', K1 < βl * eBB (k r) := by
  by_contra hnb; push Not at hnb
  apply hk; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ⟨h0 r, fun j => ?_⟩⟩
  by_contra hge; push Not at hge
  have hMj : (Meff : ℝ) ≤ ((k r j).val : ℝ) := by exact_mod_cast hge
  have hMgt : Real.sqrt (K1 * F ^ 2 / δ) < (Meff : ℝ) := by
    rw [hMeff]; push_cast; exact Nat.lt_floor_add_one _
  have hMsq : K1 * F ^ 2 / δ < ((k r j).val : ℝ) ^ 2 := by
    have := pow_lt_pow_left₀ (lt_of_lt_of_le hMgt hMj) (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at this
  have hLj_pos : (0 : ℝ) < L j := by exact_mod_cast hL_pos j
  have hcos := one_sub_cos_ge_sq_div_pi
    (show 0 ≤ nAngle (L j) (k r j) by unfold nAngle; positivity)
    (show nAngle (L j) (k r j) ≤ Real.pi by
      unfold nAngle; have hlt : ((k r j).val : ℝ) ≤ L j := by exact_mod_cast (k r j).isLt.le
      exact (div_le_iff₀ hLj_pos).mpr (by linarith only [mul_le_mul_of_nonneg_right hlt Real.pi_pos.le]))
  have ha_eq : nAngle (L j) (k r j) / Real.pi = ((k r j).val : ℝ) / (L j : ℝ) := by unfold nAngle; field_simp
  rw [ha_eq] at hcos
  have hLj_sq : (L j : ℝ) ^ 2 ≤ 4 * F ^ 2 * βl := by
    have := pow_le_pow_left₀ hLj_pos.le (hLF j) 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt hβl.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
  have heN_lb : ((k r j).val : ℝ) ^ 2 / (2 * F ^ 2) ≤ βl * nBoxEig L (k r) := by
    have hdiv : ((k r j).val : ℝ) ^ 2 / (2 * F ^ 2) ≤ βl * (2 * (((k r j).val : ℝ) / (L j : ℝ)) ^ 2) := by
      rw [div_pow, show βl * (2 * (((k r j).val : ℝ) ^ 2 / (L j : ℝ) ^ 2)) =
          2 * βl * ((k r j).val : ℝ) ^ 2 / (L j : ℝ) ^ 2 by ring,
        le_div_iff₀ (sq_pos_of_pos hLj_pos)]
      have h1 := mul_le_mul_of_nonneg_left hLj_sq (show 0 ≤ ((k r j).val : ℝ) ^ 2 / (2 * F ^ 2) by positivity)
      have h2 : ((k r j).val : ℝ) ^ 2 / (2 * F ^ 2) * (4 * F ^ 2 * βl) = 2 * βl * ((k r j).val : ℝ) ^ 2 := by
        field_simp; ring
      rw [h2] at h1; linarith only [h1]
    exact hdiv.trans (mul_le_mul_of_nonneg_left
      (hcos.trans (Finset.single_le_sum (fun t _ => nEig_nonneg (L t) (k r t)) (Finset.mem_univ j))) hβl.le)
  have hw := mul_le_mul_of_nonneg_left (hweyl1B (k r)) hβl.le
  have hK1lt : K1 < βl * eBB (k r) := by
    have h2 : K1 < 2 * δ * (((k r j).val : ℝ) ^ 2 / (2 * F ^ 2)) := by
      have ht := mul_lt_mul_of_pos_left hMsq (div_pos hδ (sq_pos_of_pos hF))
      have hL_eq : (δ / F ^ 2) * (K1 * F ^ 2 / δ) = K1 := by
        have hδne := hδ.ne'; have hFne := hF.ne'; field_simp [hδne, hFne]
      have hR_eq : (δ / F ^ 2) * ((k r j).val : ℝ) ^ 2 = 2 * δ * (((k r j).val : ℝ) ^ 2 / (2 * F ^ 2)) := by ring
      linarith only [ht, hL_eq, hR_eq]
    have h3 := mul_le_mul_of_nonneg_left heN_lb (show 0 ≤ 2 * δ by linarith only [hδ])
    linarith only [hw, h2, h3]
  linarith only [hK1lt, hnb r]

private lemma one_sub_cos_le_sq_div_two (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hc := Real.cos_two_mul (θ / 2)
  have hp := Real.sin_sq_add_cos_sq (θ / 2)
  have hs := Real.abs_sin_le_abs (x := θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hc
  have h1 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (θ / 2)]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  nlinarith only [hc, hp, h1]

private lemma tLap_avgWord' {B : Type*} [Fintype B] [DecidableEq B] {p : ℕ}
    (L : B → B → ℝ) (φ : B → B → ℝ) (e : B → ℝ) (k : Fin p → B)
    (heig : ∀ r y, ∑ z, L y z * φ (k r) z = e (k r) * φ (k r) y) (x : Fin p → B) :
    tLap (X := fun _ : Fin p => B) (fun _ => L) (avgWord φ k) x =
      (∑ r : Fin p, e (k r)) * avgWord φ k x := by
  have hword : ∀ (τ : Equiv.Perm (Fin p)),
      tLap (X := fun _ : Fin p => B) (fun _ => L) (tensorWord φ (k ∘ τ)) x =
      (∑ r : Fin p, e (k r)) * tensorWord φ (k ∘ τ) x := fun τ => by
    unfold tLap tensorWord tMode
    have hcoord : ∀ i : Fin p, ∑ y : B, L (x i) y * ∏ r : Fin p, φ (k (τ r)) (Function.update x i y r) =
        e (k (τ i)) * ∏ r : Fin p, φ (k (τ r)) (x r) := fun i => by
      have hfac : ∀ y : B, ∏ r : Fin p, φ (k (τ r)) (Function.update x i y r) =
          φ (k (τ i)) y * ∏ r ∈ Finset.univ.erase i, φ (k (τ r)) (x r) := fun y => by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
        congr 1; exact Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
      simp_rw [hfac, ← mul_assoc]; rw [← Finset.sum_mul, heig (τ i) (x i), mul_assoc]
      congr 1; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    change ∑ i : Fin p, (∑ y : B, L (x i) y * ∏ r : Fin p, φ (k (τ r)) (Function.update x i y r)) =
      (∑ r : Fin p, e (k r)) * ∏ r : Fin p, φ (k (τ r)) (x r)
    simp_rw [hcoord]; rw [← Finset.sum_mul]; congr 1
    exact Equiv.sum_comp τ (fun r => e (k r))
  unfold tLap avgWord
  have hlin : ∑ i : Fin p, ∑ y : B, L (x i) y *
        ((∑ τ : Equiv.Perm (Fin p), tensorWord φ (k ∘ τ) (Function.update x i y)) / (p.factorial : ℝ)) =
      (∑ τ : Equiv.Perm (Fin p), tLap (X := fun _ : Fin p => B) (fun _ => L) (tensorWord φ (k ∘ τ)) x) / (p.factorial : ℝ) := by
    have hstep : ∀ (i : Fin p) (y : B),
        L (x i) y * ((∑ τ : Equiv.Perm (Fin p), tensorWord φ (k ∘ τ) (Function.update x i y)) / (p.factorial : ℝ)) =
        (∑ τ : Equiv.Perm (Fin p), L (x i) y * tensorWord φ (k ∘ τ) (Function.update x i y)) / (p.factorial : ℝ) :=
      fun i y => by rw [← mul_div_assoc, Finset.mul_sum]
    simp_rw [hstep, ← Finset.sum_div]; congr 1
    calc ∑ i : Fin p, ∑ y : B, ∑ τ : Equiv.Perm (Fin p),
            L (x i) y * tensorWord φ (k ∘ τ) (Function.update x i y)
        = ∑ i : Fin p, ∑ τ : Equiv.Perm (Fin p), ∑ y : B,
            L (x i) y * tensorWord φ (k ∘ τ) (Function.update x i y) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ τ : Equiv.Perm (Fin p), ∑ i : Fin p, ∑ y : B,
            L (x i) y * tensorWord φ (k ∘ τ) (Function.update x i y) := Finset.sum_comm
  rw [hlin]; simp_rw [hword, ← Finset.mul_sum, mul_div_assoc]

private lemma avgWord_symm' {B : Type*} [Fintype B] [DecidableEq B] {p : ℕ}
    (φ : B → B → ℝ) (k x : Fin p → B) (σ : Equiv.Perm (Fin p)) :
    avgWord φ k (x ∘ σ) = avgWord φ k x := by
  unfold avgWord; congr 1
  have h1 : ∀ τ : Equiv.Perm (Fin p), tensorWord φ (k ∘ τ) (x ∘ σ) = tensorWord φ (k ∘ (τ * σ⁻¹)) x := fun τ => by
    unfold tensorWord tMode; refine (Equiv.prod_comp σ⁻¹ _).symm.trans (Finset.prod_congr rfl fun r _ => ?_)
    simp
  simp_rw [h1]
  exact Equiv.sum_comp (Equiv.mulRight σ⁻¹) (fun τ => tensorWord φ (k ∘ τ) x)

private lemma avgWord_pair' {B : Type*} [Fintype B] [DecidableEq B] {p : ℕ}
    (φ : B → B → ℝ) (k : Fin p → B) (u : (Fin p → B) → ℝ)
    (hu : ∀ x (τ : Equiv.Perm (Fin p)), u (x ∘ τ) = u x) :
    (∑ x, avgWord φ k x * u x) = coeff (tensorWord φ) u k := by
  unfold avgWord coeff
  have hfac : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]; rw [Finset.sum_comm]
  have hterm : ∀ τ : Equiv.Perm (Fin p), ∑ x, tensorWord φ (k ∘ τ) x * u x = ∑ x, tensorWord φ k x * u x := fun τ => by
    refine (Equiv.sum_comp (Equiv.arrowCongr τ.symm (Equiv.refl B)) _).symm.trans (Finset.sum_congr rfl fun x _ => ?_)
    have ht : tensorWord φ (k ∘ τ) (x ∘ τ) = tensorWord φ k x := by
      unfold tensorWord tMode; refine (Equiv.prod_comp τ.symm _).symm.trans (Finset.prod_congr rfl fun r _ => ?_)
      simp
    have hu' : u (x ∘ τ) = u x := hu x τ
    exact congrArg₂ (· * ·) (by simpa [Equiv.arrowCongr] using ht) (by simpa [Equiv.arrowCongr] using hu')
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hfac.ne']

/-- Single-eigenstate leakage mass bound outside `lowWords L Meff p'`. -/
private lemma box_leakage_mass {l l0l nl p' Meff s Ns : ℕ} {L : Fin 3 → ℕ}
    {F δ α G βl K1 : ℝ}
    (hF : 0 < F) (hδ : 0 < δ) (hδ8 : δ < 1 / 8)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβl : 0 < βl) (hG : 1 ≤ G)
    (hl01 : 1 ≤ l0l) (hnl1 : 1 ≤ nl) (hNs1 : 1 ≤ Ns) (hs1 : 1 ≤ s)
    (hsp_pos : G ^ 2 * βl ≤ 4 * stepVar nl)
    (hL_pos : ∀ j : Fin 3, 1 ≤ L j) (hL_hi : ∀ j : Fin 3, L j ≤ l + 3)
    (hLF : ∀ j : Fin 3, (L j : ℝ) ≤ 2 * F * Real.sqrt βl)
    (hL_lo : ∀ j : Fin 3, F / 2 * Real.sqrt βl ≤ (L j : ℝ))
    (hs_m : ∀ j : Fin 3, s ≤ L j)
    (hs_lo : F / (3 * (Ns : ℝ)) * Real.sqrt βl ≤ (s : ℝ))
    (hK1_def : K1 = 3456 * Real.pi ^ 2 * (Ns : ℝ) ^ 2 / F ^ 2) (hK1_pos : 0 < K1)
    (hMeff : Meff = ⌊Real.sqrt (K1 * F ^ 2 / δ)⌋₊ + 1)
    (φB : Rect L → Rect L → ℝ) (eBB : Rect L → ℝ) (eN_idx : Fin (Fintype.card (Rect L)) ≃ Rect L)
    (hφB_zero : ∀ j : Rect L, (∀ t : Fin 3, (j t).val = 0) → ∀ x : Rect L, φB j x = φB j j)
    (hφB_on : ∀ j1 j2 : Rect L, ∑ x : Rect L, φB j1 x * φB j2 x = if j1 = j2 then 1 else 0)
    (hφB_eig : ∀ j x : Rect L, ∑ y : Rect L, kernelLap (resBoxK l l0l nl L δ α) x y * φB j y = eBB j * φB j x)
    (hweyl1B : ∀ j : Rect L, 2 * δ * nBoxEig L j ≤ eBB j)
    (ψi : HSec (rectBox L) p' → ℝ) (Ei : ℝ)
    (hψ_n : ∑ A, ψi A * ψi A = 1)
    (htop : ∀ q', ∀ h : p' = q' + 1, topSector (h ▸ ψi : ParticleSet (Lattice L) (q' + 1) → ℝ))
    (hE_lb : 2 * δ * βl * dotProduct ψi (HMat (rectBox L) p' *ᵥ ψi) ≤ Ei) (hEi_nn : 0 ≤ Ei) :
    1 ≤ (∑ k ∈ lowWords L Meff p', coeff (tensorWord φB) (labelled ψi) k ^ 2) +
      (2 * (p' : ℝ) * (60 * Real.pi * (Ns : ℝ) + 3) ^ 3 * (48 / (K1 * G ^ 2)) ^ 2 + 24 * (p' : ℝ) ^ 2 / (s : ℝ)) +
      (48 * (s : ℝ) ^ 2 / (δ * βl)) * Ei := by
  let u : (Fin p' → Rect L) → ℝ := labelled (ψi)
  have hu_norm : ∑ x, u x ^ 2 = 1 :=
    (Finset.sum_congr rfl fun _ _ => sq _).trans ((labelled_orth (ψi) (ψi)).trans (hψ_n))
  have hnorm_a : ∑ k, coeff (tensorWord φB) u k ^ 2 = 1 := norm_coeff_word φB hφB_on (ψi) (hψ_n)
  have hz_a : ∀ k, (∃ r, ∀ j, (k r j).val = 0) → coeff (tensorWord φB) u k = 0 := fun k hk =>
    zero_coefficient φB hφB_zero ψi htop k hk
  -- Any `k ∉ lowWords L Meff p'` with `coeff (tensorWord φB) u k ≠ 0` has `∃ r, K1 < βl * eBB (k r)`.
  let Bad := Finset.univ.filter fun k : Fin p' → Rect L => ∃ r, K1 < βl * eBB (k r)
  have hle_bad : 1 ≤ (∑ k ∈ lowWords L Meff p', coeff (tensorWord φB) u k ^ 2) + ∑ k ∈ Bad, coeff (tensorWord φB) u k ^ 2 := by
    rw [← hnorm_a]
    have he : ∀ T : Finset (Fin p' → Rect L), ∑ k ∈ T, coeff (tensorWord φB) u k ^ 2 = ∑ k, if k ∈ T then coeff (tensorWord φB) u k ^ 2 else 0 :=
      fun T => by rw [← Finset.sum_filter]; simp
    rw [he (lowWords L Meff p'), he Bad, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k ∈ lowWords L Meff p'
    · rw [ite_eq_left hk]; exact le_add_of_nonneg_right (by split_ifs; exact sq_nonneg _; exact le_rfl)
    · rw [ite_eq_right hk, zero_add]
      by_cases h0 : ∃ r, ∀ j, (k r j).val = 0
      · simp [hz_a k h0]
      · rw [ite_eq_left]; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        push Not at h0
        exact lowWord_not_mem_imp_bad hF hδ hβl hL_pos hLF hMeff hK1_pos hweyl1B hk h0
  -- Split `u = u_lo + u_hi` in the `nBoxMode` basis!
  let cN : (Fin p' → Rect L) → ℝ := coeff (tensorWord (nBoxMode L)) u
  let u_lo : (Fin p' → Rect L) → ℝ := fun x =>
    ∑ m ∈ (highWords L s p')ᶜ, cN m * tensorWord (nBoxMode L) m x
  let u_hi : (Fin p' → Rect L) → ℝ := fun x =>
    ∑ m ∈ highWords L s p', cN m * tensorWord (nBoxMode L) m x
  have hN_orth : ∀ k1 k2 : Fin p' → Rect L,
      ∑ x, tensorWord (nBoxMode L) k1 x * tensorWord (nBoxMode L) k2 x = if k1 = k2 then 1 else 0 :=
    tMode_orth (X := fun _ : Fin p' => Rect L) (fun _ => nBoxMode L) (fun _ => nBoxMode_orth L)
  have hB_orth : ∀ k1 k2 : Fin p' → Rect L,
      ∑ x, tensorWord φB k1 x * tensorWord φB k2 x = if k1 = k2 then 1 else 0 :=
    tMode_orth (X := fun _ : Fin p' => Rect L) (fun _ => φB) (fun _ => hφB_on)
  have hu_split : ∀ x, u x = u_lo x + u_hi x := fun x => by
    dsimp [u_lo, u_hi]; rw [add_comm, Finset.sum_add_sum_compl]
    exact (modes_expand (tensorWord (nBoxMode L)) hN_orth u x).symm
  have ha_split : ∀ k, coeff (tensorWord φB) u k ^ 2 ≤ 2 * coeff (tensorWord φB) u_lo k ^ 2 + 2 * coeff (tensorWord φB) u_hi k ^ 2 := fun k => by
    have : coeff (tensorWord φB) u k = coeff (tensorWord φB) u_lo k + coeff (tensorWord φB) u_hi k := by
      unfold coeff; simp_rw [hu_split, mul_add, Finset.sum_add_distrib]
    rw [this]; nlinarith [sq_nonneg (coeff (tensorWord φB) u_lo k - coeff (tensorWord φB) u_hi k)]
  have hbad_le : ∑ k ∈ Bad, coeff (tensorWord φB) u k ^ 2 ≤
      2 * ∑ k ∈ Bad, coeff (tensorWord φB) u_lo k ^ 2 + 2 * ∑ k ∈ Bad, coeff (tensorWord φB) u_hi k ^ 2 := by
    refine (Finset.sum_le_sum fun k _ => ha_split k).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hhi_bd : ∑ k ∈ Bad, coeff (tensorWord φB) u_hi k ^ 2 ≤
      24 * (s : ℝ) ^ 2 / (δ * βl) * Ei + 12 * (p' : ℝ) ^ 2 / (s : ℝ) := by
    have h1 : ∑ k ∈ Bad, coeff (tensorWord φB) u_hi k ^ 2 ≤ ∑ k, coeff (tensorWord φB) u_hi k ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have h2 : ∑ k, coeff (tensorWord φB) u_hi k ^ 2 = ∑ x, u_hi x ^ 2 := by
      simpa only [sq] using modes_parseval (tensorWord φB) hB_orth u_hi u_hi
    have h3 : ∑ x, u_hi x ^ 2 = ∑ m ∈ highWords L s p', cN m ^ 2 := by
      have hp := modes_parseval (tensorWord (nBoxMode L)) hN_orth u_hi u_hi
      have hc : ∀ m, coeff (tensorWord (nBoxMode L)) u_hi m = if m ∈ highWords L s p' then cN m else 0 := fun m => by
        unfold coeff; dsimp [u_hi]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        have hre : ∀ k : Fin p' → Rect L, ∑ x, tensorWord (nBoxMode L) m x * (cN k * tensorWord (nBoxMode L) k x) =
            cN k * if m = k then 1 else 0 := fun k => by
          rw [← hN_orth m k, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [hre]
        by_cases hm : m ∈ highWords L s p'
        · rw [ite_eq_left hm, Finset.sum_eq_single m (fun k _ hne => by simp [Ne.symm hne]) (fun h => absurd hm h)]; simp
        · rw [ite_eq_right hm]; exact Finset.sum_eq_zero fun k hk => by simp [show m ≠ k from fun he => hm (he ▸ hk)]
      have hsum_eq : ∑ x, u_hi x ^ 2 = ∑ m, coeff (tensorWord (nBoxMode L)) u_hi m ^ 2 := by
        simpa only [sq] using hp.symm
      rw [hsum_eq]; simp_rw [hc, ite_pow, zero_pow (by decide : 2 ≠ 0)]
      rw [← Finset.sum_filter]; refine (Finset.sum_congr (by ext m; simp) fun _ _ => rfl)
    have h4 := nBox_highWords_energy hs_m hs1 ψi
    have hψ_sq : ∑ A, ψi A ^ 2 = 1 := (Finset.sum_congr rfl fun _ _ => sq _).trans hψ_n
    have h4' : 2 * (s : ℝ) * ∑ m ∈ highWords L s p', cN m ^ 2 ≤
        96 * (s : ℝ) ^ 3 * dotProduct ψi (HMat (rectBox L) p' *ᵥ ψi) + 24 * (p' : ℝ) ^ 2 := by
      have h1_rhs : 24 * ((p' : ℝ) ^ 2 * ∑ A, ψi A ^ 2) = 24 * (p' : ℝ) ^ 2 := by
        rw [hψ_sq, mul_one]
      refine h4.trans_eq ?_; congr 1
    have hs_p : (0 : ℝ) < s := by exact_mod_cast hs1
    have h5 : ∑ m ∈ highWords L s p', cN m ^ 2 ≤
        48 * (s : ℝ) ^ 2 * dotProduct ψi (HMat (rectBox L) p' *ᵥ ψi) + 12 * (p' : ℝ) ^ 2 / (s : ℝ) := by
      have := (le_div_iff₀ (show 0 < 2 * (s : ℝ) by positivity)).mpr
        (by rw [mul_comm _ (2 * (s : ℝ))]; exact h4' :
          (∑ m ∈ highWords L s p', cN m ^ 2) * (2 * (s : ℝ)) ≤
            96 * (s : ℝ) ^ 3 * dotProduct ψi (HMat (rectBox L) p' *ᵥ ψi) + 24 * (p' : ℝ) ^ 2)
      refine this.trans_eq ?_; field_simp; ring
    have h6 : 48 * (s : ℝ) ^ 2 * dotProduct ψi (HMat (rectBox L) p' *ᵥ ψi) ≤
        24 * (s : ℝ) ^ 2 / (δ * βl) * Ei := by
      have h1 := mul_le_mul_of_nonneg_left hE_lb (show 0 ≤ 48 * (s : ℝ) ^ 2 / (2 * δ * βl) by positivity)
      have hl : 48 * (s : ℝ) ^ 2 / (2 * δ * βl) * (2 * δ * βl * dotProduct ψi (HMat (rectBox L) p' *ᵥ ψi)) =
          48 * (s : ℝ) ^ 2 * dotProduct ψi (HMat (rectBox L) p' *ᵥ ψi) := by field_simp
      have hr : 48 * (s : ℝ) ^ 2 / (2 * δ * βl) * Ei = 24 * (s : ℝ) ^ 2 / (δ * βl) * Ei := by field_simp; ring
      rw [hl, hr] at h1; exact h1
    linarith only [h1, h2, h3, h5, h6]
  have hu_lo_norm : ∑ x, u_lo x ^ 2 ≤ 1 := by
    have hp := modes_parseval (tensorWord (nBoxMode L)) hN_orth u_lo u_lo
    have hc : ∀ m, coeff (tensorWord (nBoxMode L)) u_lo m = if m ∈ (highWords L s p')ᶜ then cN m else 0 := fun m => by
      unfold coeff; dsimp [u_lo]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hre : ∀ k : Fin p' → Rect L, ∑ x, tensorWord (nBoxMode L) m x * (cN k * tensorWord (nBoxMode L) k x) =
          cN k * if m = k then 1 else 0 := fun k => by
        rw [← hN_orth m k, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hre]
      by_cases hm : m ∈ (highWords L s p')ᶜ
      · rw [ite_eq_left hm, Finset.sum_eq_single m (fun k _ hne => by simp [Ne.symm hne]) (fun h => absurd hm h)]; simp
      · rw [ite_eq_right hm]; exact Finset.sum_eq_zero fun k hk => by simp [show m ≠ k from fun he => hm (he ▸ hk)]
    have h1 : ∑ x, u_lo x ^ 2 = ∑ m ∈ (highWords L s p')ᶜ, cN m ^ 2 := by
      have hsum_eq : ∑ x, u_lo x ^ 2 = ∑ m, coeff (tensorWord (nBoxMode L)) u_lo m ^ 2 := by
        simpa only [sq] using hp.symm
      rw [hsum_eq]; simp_rw [hc, ite_pow, zero_pow (by decide : 2 ≠ 0)]
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext m; simp) fun _ _ => rfl
    rw [h1]
    have hpar_u : ∑ m, cN m ^ 2 = 1 :=
      (Finset.sum_congr rfl fun _ _ => sq _).trans
        ((modes_parseval (tensorWord (nBoxMode L)) hN_orth u u).trans
          ((Finset.sum_congr rfl fun _ _ => (sq _).symm).trans hu_norm))
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans_eq hpar_u
  have hu_lo_supp : ∀ (r : Fin p') (x : Fin p' → Rect L) (m : Rect L), K1 / 2 < βl * nBoxEig L m →
      ∑ y : Rect L, u_lo (Function.update x r y) * nBoxMode L m y = 0 := fun r x m hm => by
    dsimp [u_lo]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hnot : w ∉ highWords L s p' := Finset.mem_compl.mp hw
    have hw_small : βl * nBoxEig L (w r) ≤ K1 / 2 := by
      have hlt : ∀ j : Fin 3, (w r j).val * s < 2 * L j := fun j => by
        by_contra hge; push Not at hge
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, j, hge⟩)
      have hsum_le : ∑ j : Fin 3, nEig (L j) (w r j) ≤
          ∑ j : Fin 3, ((12 * (Ns : ℝ)) * Real.pi / (L j : ℝ)) ^ 2 / 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hLj_pos : (0 : ℝ) < L j := by exact_mod_cast hL_pos j
        have h1 := one_sub_cos_le_sq_div_two (nAngle (L j) (w r j))
        have hwr : ((w r j).val : ℝ) ≤ 12 * (Ns : ℝ) := by
          have h2 : ((w r j).val : ℝ) * (s : ℝ) < 2 * (L j : ℝ) := by exact_mod_cast hlt j
          have h3 : (s : ℝ) * (w r j).val ≤ 4 * F * Real.sqrt (βl) := by linarith only [h2, hLF j]
          have h4 := mul_le_mul_of_nonneg_right hs_lo (Nat.cast_nonneg (w r j).val)
          have hNsp : (0 : ℝ) < Ns := by exact_mod_cast hNs1
          have h5 : F / (3 * (Ns : ℝ)) * Real.sqrt (βl) * (w r j).val ≤ 4 * F * Real.sqrt (βl) := h4.trans h3
          have h6 : 0 < F * Real.sqrt (βl) := by positivity
          field_simp at h5; nlinarith only [h5, h6, hNsp]
        have hang : (nAngle (L j) (w r j)) ^ 2 ≤ ((12 * (Ns : ℝ)) * Real.pi / (L j : ℝ)) ^ 2 := by
          unfold nAngle; refine pow_le_pow_left₀ (by positivity) ?_ 2
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hwr Real.pi_pos.le) hLj_pos.le
        exact h1.trans (div_le_div_of_nonneg_right hang (by norm_num))
      have htot : βl * ∑ j : Fin 3, ((12 * (Ns : ℝ)) * Real.pi / (L j : ℝ)) ^ 2 / 2 ≤ K1 / 2 := by
        have heach : ∀ j : Fin 3, βl * (((12 * (Ns : ℝ)) * Real.pi / (L j : ℝ)) ^ 2 / 2) ≤
            288 * Real.pi ^ 2 * (Ns : ℝ) ^ 2 / F ^ 2 := fun j => by
          have hLj_lo := hL_lo j
          have hLj_sq : (F / 2) ^ 2 * βl ≤ (L j : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hLj_lo 2
            rwa [mul_pow, Real.sq_sqrt hβl.le] at this
          rw [div_pow, show βl * ((12 * (Ns : ℝ) * Real.pi) ^ 2 / (L j : ℝ) ^ 2 / 2) =
              72 * Real.pi ^ 2 * (Ns : ℝ) ^ 2 * βl / (L j : ℝ) ^ 2 by ring,
            div_le_div_iff₀ (sq_pos_of_pos (by exact_mod_cast hL_pos j)) (sq_pos_of_pos hF)]
          nlinarith only [hLj_sq, show 0 ≤ Real.pi ^ 2 * (Ns : ℝ) ^ 2 by positivity]
        rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun j _ => heach j).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        rw [hK1_def]
        have hpos : 0 ≤ Real.pi ^ 2 * (Ns : ℝ) ^ 2 / F ^ 2 := by positivity
        rw [show 3456 * Real.pi ^ 2 * (Ns : ℝ) ^ 2 / F ^ 2 / 2 = 1728 * (Real.pi ^ 2 * (Ns : ℝ) ^ 2 / F ^ 2) by ring,
            show 3 * (288 * Real.pi ^ 2 * (Ns : ℝ) ^ 2 / F ^ 2) = 864 * (Real.pi ^ 2 * (Ns : ℝ) ^ 2 / F ^ 2) by ring]
        linarith only [hpos]
      exact (mul_le_mul_of_nonneg_left hsum_le hβl.le).trans htot
    have hne : w r ≠ m := fun he => by rw [he] at hw_small; linarith only [hw_small, hm]
    have hfac : ∑ y : Rect L, tensorWord (nBoxMode L) w (Function.update x r y) * nBoxMode L m y =
        (∏ t ∈ Finset.univ.erase r, nBoxMode L (w t) (x t)) *
        (∑ y : Rect L, nBoxMode L (w r) y * nBoxMode L m y) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
      unfold tensorWord tMode
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
      have hrest : ∏ t ∈ Finset.univ.erase r, nBoxMode L (w t) (Function.update x r y t) =
          ∏ t ∈ Finset.univ.erase r, nBoxMode L (w t) (x t) :=
        Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
      rw [hrest]; ring
    rw [show ∑ y : Rect L, cN w * tensorWord (nBoxMode L) w (Function.update x r y) * nBoxMode L m y =
        cN w * ∑ y : Rect L, tensorWord (nBoxMode L) w (Function.update x r y) * nBoxMode L m y by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      hfac, nBoxMode_orth L (w r) m, ite_eq_right hne, mul_zero, mul_zero]
  have hlo_bd : ∑ k ∈ Bad, coeff (tensorWord φB) u_lo k ^ 2 ≤
      (p' : ℝ) * (60 * Real.pi * (Ns : ℝ) + 3) ^ 3 * (48 / (K1 * G ^ 2)) ^ 2 := by
    let Lset : Finset (Rect L) := Finset.univ.filter fun m : Rect L => βl * nBoxEig L m ≤ K1 / 2
    have hLcard : (Lset.card : ℝ) ≤ (60 * Real.pi * (Ns : ℝ) + 3) ^ 3 := by
      let B0 : ℕ := Nat.floor (60 * Real.pi * (Ns : ℝ)) + 1
      have hB_le : (B0 : ℝ) ≤ 60 * Real.pi * (Ns : ℝ) + 3 := by
        have hfl := Nat.floor_le (show 0 ≤ 60 * Real.pi * (Ns : ℝ) by positivity)
        have hcast : (B0 : ℝ) = (Nat.floor (60 * Real.pi * (Ns : ℝ)) : ℝ) + 1 := by dsimp [B0]; push_cast; rfl
        linarith only [hfl, hcast]
      let embL : ↥Lset → (Fin 3 → Fin B0) := fun ⟨m, hm⟩ j => ⟨(m j).val, by
        have hmem := (Finset.mem_filter.mp hm).2
        have hLj_pos : (0 : ℝ) < L j := by exact_mod_cast hL_pos j
        have hcos := one_sub_cos_ge_sq_div_pi
          (show 0 ≤ nAngle (L j) (m j) by unfold nAngle; positivity)
          (show nAngle (L j) (m j) ≤ Real.pi by
            unfold nAngle; exact (div_le_iff₀ hLj_pos).mpr (by nlinarith [Real.pi_pos, show ((m j).val : ℝ) ≤ L j by exact_mod_cast (m j).isLt.le]))
        rw [show nAngle (L j) (m j) / Real.pi = ((m j).val : ℝ) / (L j : ℝ) by unfold nAngle; field_simp] at hcos
        have hLj_sq : (L j : ℝ) ^ 2 ≤ 4 * F ^ 2 * βl := by
          have := pow_le_pow_left₀ hLj_pos.le (hLF j) 2
          rwa [mul_pow, mul_pow, Real.sq_sqrt hβl.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
        have heN_lb : ((m j).val : ℝ) ^ 2 / (2 * F ^ 2) ≤ βl * nBoxEig L m := by
          have hdiv : ((m j).val : ℝ) ^ 2 / (2 * F ^ 2) ≤ βl * (2 * (((m j).val : ℝ) / (L j : ℝ)) ^ 2) := by
            rw [div_pow, show βl * (2 * (((m j).val : ℝ) ^ 2 / (L j : ℝ) ^ 2)) =
                2 * βl * ((m j).val : ℝ) ^ 2 / (L j : ℝ) ^ 2 by ring,
              le_div_iff₀ (sq_pos_of_pos hLj_pos)]
            have h1 := mul_le_mul_of_nonneg_left hLj_sq (show 0 ≤ ((m j).val : ℝ) ^ 2 / (2 * F ^ 2) by positivity)
            have h2 : ((m j).val : ℝ) ^ 2 / (2 * F ^ 2) * (4 * F ^ 2 * βl) = 2 * βl * ((m j).val : ℝ) ^ 2 := by
              field_simp; ring
            rw [h2] at h1; linarith only [h1]
          exact hdiv.trans (mul_le_mul_of_nonneg_left
            (hcos.trans (Finset.single_le_sum (fun t _ => nEig_nonneg (L t) (m t)) (Finset.mem_univ j))) hβl.le)
        have hsq_le : ((m j).val : ℝ) ^ 2 ≤ (60 * Real.pi * (Ns : ℝ)) ^ 2 := by
          have h1 : ((m j).val : ℝ) ^ 2 ≤ K1 * F ^ 2 := by
            have := heN_lb.trans hmem; field_simp at this; linarith only [this]
          have h2 : K1 * F ^ 2 = 3456 * Real.pi ^ 2 * (Ns : ℝ) ^ 2 := by rw [hK1_def]; field_simp
          rw [h2] at h1; nlinarith only [h1, show 0 ≤ Real.pi ^ 2 * (Ns : ℝ) ^ 2 by positivity]
        have hle : ((m j).val : ℝ) ≤ 60 * Real.pi * (Ns : ℝ) := by
          nlinarith only [hsq_le, (Nat.cast_nonneg (m j).val : (0 : ℝ) ≤ _), show 0 ≤ 60 * Real.pi * (Ns : ℝ) by positivity]
        exact Nat.lt_succ_of_le (Nat.le_floor hle)⟩
      have hinj : Function.Injective embL := by
        rintro ⟨m1, _⟩ ⟨m2, _⟩ he; apply Subtype.ext; funext j
        exact Fin.ext (congrArg (fun f => (f j).val) he)
      have hc : Lset.card ≤ B0 ^ 3 := by simpa using Fintype.card_le_of_injective embL hinj
      exact (by exact_mod_cast hc : (Lset.card : ℝ) ≤ (B0 : ℝ) ^ 3).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le 3)
    have hunion : ∑ k ∈ Bad, coeff (tensorWord φB) u_lo k ^ 2 ≤
        ∑ r : Fin p', ∑ k ∈ Finset.univ.filter (fun k : Fin p' → Rect L => K1 < βl * eBB (k r)),
          coeff (tensorWord φB) u_lo k ^ 2 := by
      have hstep : ∀ k : Fin p' → Rect L,
          (if k ∈ Bad then coeff (tensorWord φB) u_lo k ^ 2 else 0) ≤
          ∑ r : Fin p', if K1 < βl * eBB (k r) then coeff (tensorWord φB) u_lo k ^ 2 else 0 := fun k => by
        by_cases hk : k ∈ Bad
        · obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hk).2
          rw [ite_eq_left hk]
          refine le_trans (le_of_eq (ite_eq_left hr).symm)
            (Finset.single_le_sum (f := fun r : Fin p' => if K1 < βl * eBB (k r) then coeff (tensorWord φB) u_lo k ^ 2 else 0)
              (fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl) (Finset.mem_univ r))
        · rw [ite_eq_right hk]; exact Finset.sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl
      have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hstep k
      rw [← Finset.sum_filter] at this; simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at this
      rw [Finset.sum_comm] at this
      simpa only [Finset.sum_filter] using this
    have hcoord : ∀ r : Fin p',
        ∑ k ∈ Finset.univ.filter (fun k : Fin p' → Rect L => K1 < βl * eBB (k r)),
          coeff (tensorWord φB) u_lo k ^ 2 ≤
        (Lset.card : ℝ) * (2 * (24 / G ^ 2) / K1) ^ 2 := fun r => by
      have hv_l2 := kernelLap_vBoxKernel_l2_le hl01 hnl1 L hL_hi hβl (by linarith) hsp_pos
      have ht := tensor_overlap_coord φB eBB eN_idx K1 (24 / G ^ 2) δ α (βl)
        hK1_pos (by positivity) hδ.le (by linarith) hα0 hα1 hβl.le
        (fun f x => ∑ y, kernelLap (resBoxK l (l0l) (nl) L δ α) x y * f y)
        (fun f x => ∑ y, kernelLap (vBoxKernel l (l0l) (nl) L) x y * f y)
        (fun f x => ∑ y, rectLap false L x y * f y)
        (fun f x => by
          simp_rw [kernelLap_resBoxK, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum])
        (fun _ _ => rfl)
        hv_l2 hφB_on hφB_eig
        (fun f g => by
          have hsym := resBoxK_symm (l := l) (l0 := l0l) hnl1 L δ α
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hkeq : kernelLap (resBoxK l (l0l) (nl) L δ α) y x = kernelLap (resBoxK l (l0l) (nl) L δ α) x y := by
            unfold kernelLap
            by_cases hxy : y = x
            · subst hxy; rfl
            · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), hsym y x]
          rw [hkeq]; ring)
        u_lo r (hu_lo_supp r)
      exact ht.trans (mul_le_of_le_one_right (by positivity) hu_lo_norm)
    refine hunion.trans ((Finset.sum_le_sum fun r _ => hcoord r).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have heq : 2 * (24 / G ^ 2) / K1 = 48 / (K1 * G ^ 2) := by field_simp; ring
    rw [heq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLcard (Nat.cast_nonneg p')) (sq_nonneg _)
  linarith only [hle_bad, hbad_le, hlo_bd, hhi_bd,
    show 2 * ((p' : ℝ) * (60 * Real.pi * (Ns : ℝ) + 3) ^ 3 * (48 / (K1 * G ^ 2)) ^ 2) =
      2 * (p' : ℝ) * (60 * Real.pi * (Ns : ℝ) + 3) ^ 3 * (48 / (K1 * G ^ 2)) ^ 2 by ring,
    show 2 * (24 * (s : ℝ) ^ 2 / (δ * βl) * Ei) = 48 * (s : ℝ) ^ 2 / (δ * βl) * Ei by ring,
    show 2 * (12 * (p' : ℝ) ^ 2 / (s : ℝ)) = 24 * (p' : ℝ) ^ 2 / (s : ℝ) by ring]

/-- Extracted `p' = q + 1` sector upper bound for `single_box_res_upper` (fresh heartbeat budget!). -/
private lemma box_res_sector_succ {l l0l nl p' P Meff s Ns : ℕ} {L : Fin 3 → ℕ}
    {F δ α G βl K1 Λ Cinf Clip Rbox ξ : ℝ}
    (hF : 0 < F) (hδ : 0 < δ) (hδ8 : δ < 1 / 8)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβl : 0 < βl) (hG : 1 ≤ G)
    (hCinf_ge1 : 1 ≤ Cinf) (hClip_nn : 0 ≤ Clip) (hξ : 0 < ξ)
    (hl01 : 1 ≤ l0l) (hnl1 : 1 ≤ nl) (hNs1 : 1 ≤ Ns) (hs1 : 1 ≤ s)
    (hsp_pos : G ^ 2 * βl ≤ 4 * stepVar nl)
    (hL_pos : ∀ i, 1 ≤ L i) (hL_hi : ∀ i, L i ≤ l + 3)
    (hLF : ∀ i, (L i : ℝ) ≤ 2 * F * Real.sqrt βl)
    (hL_lo : ∀ i, F / 2 * Real.sqrt βl ≤ (L i : ℝ))
    (hs_le : (s : ℝ) ≤ F / (2 * (Ns : ℝ)) * Real.sqrt βl)
    (hs_lo : F / (3 * (Ns : ℝ)) * Real.sqrt βl ≤ (s : ℝ))
    (hs_m : ∀ j : Fin 3, s ≤ L j)
    (hs_D : 24 * (P : ℝ) ^ 3 / (s : ℝ) ≤ ξ / 4)
    (hK1_def : K1 = 3456 * Real.pi ^ 2 * (Ns : ℝ) ^ 2 / F ^ 2) (hK1_pos : 0 < K1)
    (hMeff : Meff = Nat.floor (Real.sqrt (K1 * F ^ 2 / δ)) + 1)
    (hΛ_def : Λ = 6 * Real.pi ^ 2 * K1 / δ)
    (hNs_ov : 2 * (P : ℝ) * (60 * Real.pi * (Ns : ℝ) + 3) ^ 3 * (48 / (K1 * G ^ 2)) ^ 2 ≤ ξ / 4)
    (hNs_en : 24 * (P : ℝ) * F ^ 2 / (δ * (Ns : ℝ) ^ 2) ≤ ξ / 4)
    (hRbox_pos : 0 < Rbox)
    (hSR_eq : ((Meff : ℝ) ^ 3) ^ P * Rbox = ξ / 4)
    (hRl : 2 * βl ^ 2 * (P : ℝ) ^ 4 *
      (3 * 1 * (Clip / (F / 2 * Real.sqrt βl)) ^ 2 +
        (12 / (G ^ 2 * βl)) * (12 / (G ^ 2 * βl * (l0l : ℝ) ^ 3)) * (2 * Cinf) ^ 2) *
      (8 * Cinf ^ 2) ^ P ≤ (F / 2 * Real.sqrt βl) ^ 3 * Rbox ^ 2)
    (hP1 : 1 ≤ P) (hp : p' ≤ P) (h2p : 2 * p' ≤ V (rectBox L)) (hp1 : 1 ≤ p')
    (φB : Rect L → Rect L → ℝ) (eBB : Rect L → ℝ) (eN_idx : Fin (Fintype.card (Rect L)) ≃ Rect L)
    (hφB_zero : ∀ j : Rect L, (∀ t, (j t).val = 0) → ∀ x, φB j x = φB j j)
    (hφB_on : ∀ j1 j2, ∑ x, φB j1 x * φB j2 x = if j1 = j2 then 1 else 0)
    (hφB_eig : ∀ j x, ∑ y, kernelLap (resBoxK l l0l nl L δ α) x y * φB j y = eBB j * φB j x)
    (hweyl1B : ∀ j, 2 * δ * nBoxEig L j ≤ eBB j)
    (hweyl_hiB : ∀ j, eBB j ≤ (1 - δ) * nBoxEig L j)
    (h1p_bd : ∀ j : Rect L, βl * eBB j ≤ Λ →
      (∀ x : Rect L, |φB j x| ≤ Cinf * Real.sqrt (8 / (Fintype.card (Rect L) : ℝ))) ∧
      (∀ x y : Rect L, (∃ i : Fin 3, Function.update x i (y i) = y ∧ ((x i).val + 1 = (y i).val ∨ (y i).val + 1 = (x i).val)) →
        |φB j x - φB j y| ≤ Clip / (Finset.inf' Finset.univ Finset.univ_nonempty (fun i => (L i : ℝ))) *
          Real.sqrt (8 / (Fintype.card (Rect L) : ℝ))))
    (KH KV : Rect L → Rect L → ℝ)
    (hKH_def : ∀ a b, KH a b = (1 - δ) * rectKernel L a b)
    (hKV_def : ∀ a b, KV a b = α * vBoxKernel l l0l nl L a b)
    (hsH : ∀ a b, KH a b = KH b a) (hsV : ∀ a b, KV a b = KV b a)
    (hkH : ∀ a b, 0 ≤ KH a b) (hkH' : ∀ a b, KH a b ≤ 1)
    (hrowH : ∀ a, ∑ b, KH a b ≤ 3) (hdiagH : ∀ a, KH a a = 0)
    (hkV : ∀ a b, 0 ≤ KV a b)
    (hdV_bd : ∀ a, ∑ b, KV a b ≤ 12 / (G ^ 2 * βl))
    (hMKV_bd : ∀ a b, KV a b ≤ 12 / (G ^ 2 * βl * (l0l : ℝ) ^ 3))
    (hdiagV : ∀ a, KV a a = 0)
    (Ktop Khalf : X (rectBox L) → X (rectBox L) → ℝ)
    (htop_eq : opMat (rectBox L) Ktop p' = opMat (rectBox L) (fun x y => βl * resBoxK l l0l nl L δ α x y) p')
    (hKhalf_def : Khalf = fun x y => (βl / 2) * resBoxK l l0l nl L δ α x y)
    (hres_lb_p : ∀ v : HSec (rectBox L) p' → ℝ,
      2 * δ * dotProduct v (HMat (rectBox L) p' *ᵥ v) ≤
        dotProduct v (opMat (rectBox L) (resBoxK l l0l nl L δ α) p' *ᵥ v))
    (hhalf_le : kerSpTrace (rectBox L) Khalf p' ≤ W (rectBox L) (δ * βl) p') :
    kerSpTrace (rectBox L) Ktop p' ≤
      (∑ k ∈ lowWords L Meff p', Real.exp (-βl * ∑ r, eBB (k r)) * symWeight k) +
      ξ * W (rectBox L) (δ * βl) p' := by
  have hcard_pos : (0 : ℝ) < Fintype.card (Rect L) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hL_pos _⟩⟩)
  let ψ : Fin (kDim (rectBox L) p') → HSec (rectBox L) p' → ℝ :=
    fun i => (kerBasisK (rectBox L) Ktop p' i).1.ofLp
  let E : Fin (kDim (rectBox L) p') → ℝ := fun i => kerEvalK (rectBox L) Ktop p' i
  let a : Fin (kDim (rectBox L) p') → (Fin p' → Rect L) → ℝ :=
    fun i k => coeff (tensorWord φB) (labelled (ψ i)) k
  have hψ_on : ∀ i j, ∑ A, ψ i A * ψ j A = if i = j then 1 else 0 := fun i j => by
    have hd : inner ℝ (kerBasisK (rectBox L) Ktop p' i) (kerBasisK (rectBox L) Ktop p' j) =
        ∑ A, ψ i A * ψ j A := by
      change inner ℝ (kerBasisK (rectBox L) Ktop p' i).1 (kerBasisK (rectBox L) Ktop p' j).1 = _
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
    rw [← hd]; by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, (kerBasisK (rectBox L) Ktop p').orthonormal.1 i, one_pow]
    · rw [ite_eq_right h]; exact (kerBasisK (rectBox L) Ktop p').orthonormal.2 h
  have hψ_n : ∀ i, ∑ A, ψ i A * ψ i A = 1 := fun i => by rw [hψ_on i i, ite_eq_left rfl]
  have hE_eq : ∀ i, E i = βl * dotProduct (ψ i) (opMat (rectBox L) (resBoxK l l0l nl L δ α) p' *ᵥ ψ i) := fun i => by
    have h1 : E i = dotProduct (ψ i) (opMat (rectBox L) Ktop p' *ᵥ ψ i) := by
      change kerEvalK (rectBox L) Ktop p' i =
        dotProduct (kerBasisK (rectBox L) Ktop p' i).1.ofLp
          (opMat (rectBox L) Ktop p' *ᵥ (kerBasisK (rectBox L) Ktop p' i).1.ofLp)
      rw [kerBasisK_eig (rectBox L) Ktop p' i, dotProduct_smul, smul_eq_mul, kerBasisK_norm, mul_one]
    rw [h1, htop_eq, opMat_smul (rectBox L) βl (resBoxK l l0l nl L δ α) p']
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hE_lb : ∀ i, 2 * δ * βl * dotProduct (ψ i) (HMat (rectBox L) p' *ᵥ ψ i) ≤ E i := fun i => by
    rw [hE_eq i]
    have hm := mul_le_mul_of_nonneg_left (hres_lb_p (ψ i)) hβl.le
    have heq : βl * (2 * δ * dotProduct (ψ i) (HMat (rectBox L) p' *ᵥ ψ i)) =
        2 * δ * βl * dotProduct (ψ i) (HMat (rectBox L) p' *ᵥ ψ i) := by ring
    linarith only [hm, heq]
  have hE_nn : ∀ i, 0 ≤ E i := fun i => by
    have hHnn : 0 ≤ dotProduct (ψ i) (HMat (rectBox L) p' *ᵥ ψ i) := by
      rw [quad_HMat]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact (mul_nonneg (by positivity) hHnn).trans (hE_lb i)
  let Dtot : ℝ := 2 * (p' : ℝ) * (60 * Real.pi * (Ns : ℝ) + 3) ^ 3 * (48 / (K1 * G ^ 2)) ^ 2 +
    24 * (p' : ℝ) ^ 2 / (s : ℝ)
  let Ctot : ℝ := 48 * (s : ℝ) ^ 2 / (δ * βl)
  have hD_le : Dtot ≤ ξ / 2 := by
    have hpP : (p' : ℝ) ≤ (P : ℝ) := by exact_mod_cast hp
    have h1 : 2 * (p' : ℝ) * (60 * Real.pi * (Ns : ℝ) + 3) ^ 3 * (48 / (K1 * G ^ 2)) ^ 2 ≤ ξ / 4 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hpP]) (by positivity))
        (by positivity)).trans hNs_ov
    have hp2 : (p' : ℝ) ^ 2 ≤ (P : ℝ) ^ 3 := by
      have hP1r : (1 : ℝ) ≤ P := by exact_mod_cast hP1
      exact (pow_le_pow_left₀ (by positivity) hpP 2).trans
        (by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; exact le_mul_of_one_le_right (by positivity) hP1r)
    have h2 : 24 * (p' : ℝ) ^ 2 / (s : ℝ) ≤ ξ / 4 :=
      (div_le_div_of_nonneg_right (by linarith only [hp2]) (by positivity)).trans hs_D
    linarith only [h1, h2]
  have hC_le : 2 * Ctot ≤ ξ / 4 := by
    have h1 : (s : ℝ) ^ 2 ≤ F ^ 2 / (4 * (Ns : ℝ) ^ 2) * βl := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le 2
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hβl.le] at this
      linarith only [this]
    have h2 : 2 * Ctot ≤ 24 * (P : ℝ) * F ^ 2 / (δ * (Ns : ℝ) ^ 2) := by
      dsimp [Ctot]
      have hP1r : (1 : ℝ) ≤ P := by exact_mod_cast hP1
      have hNsp : (0 : ℝ) < Ns := by exact_mod_cast hNs1
      have hstep : 2 * (48 * (s : ℝ) ^ 2 / (δ * βl)) ≤ 24 * F ^ 2 / (δ * (Ns : ℝ) ^ 2) := by
        rw [show 2 * (48 * (s : ℝ) ^ 2 / (δ * βl)) = 96 * (s : ℝ) ^ 2 / (δ * βl) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 96 * (δ * (Ns : ℝ) ^ 2) by positivity)
        have heq : 96 * (δ * (Ns : ℝ) ^ 2) * (F ^ 2 / (4 * (Ns : ℝ) ^ 2) * βl) =
            24 * F ^ 2 * (δ * βl) := by field_simp [hNsp.ne']; ring
        linarith only [hm, heq]
      exact hstep.trans (div_le_div_of_nonneg_right (by nlinarith only [hP1r, sq_nonneg F]) (by positivity))
    exact h2.trans hNs_en
  have hSR_le : ((lowWords L Meff p').card : ℝ) * Rbox ≤ ξ / 4 := by
    have hc : ((lowWords L Meff p').card : ℝ) ≤ ((Meff : ℝ) ^ 3) ^ p' := by exact_mod_cast lowWords_card L Meff p'
    have hp_pow : ((Meff : ℝ) ^ 3) ^ p' ≤ ((Meff : ℝ) ^ 3) ^ P :=
      pow_le_pow_right₀ (by exact_mod_cast (Nat.one_le_pow 3 Meff (by rw [hMeff]; omega) : 1 ≤ Meff ^ 3)) hp
    exact (mul_le_mul_of_nonneg_right (hc.trans hp_pow) hRbox_pos.le).trans_eq hSR_eq
  have hmass : ∀ i, 1 ≤ (∑ k ∈ lowWords L Meff p', a i k ^ 2) + Dtot + Ctot * E i := fun i =>
    box_leakage_mass hF hδ hδ8 hα0 hα1 hβl hG hl01 hnl1 hNs1 hs1 hsp_pos
      hL_pos hL_hi hLF hL_lo hs_m hs_lo hK1_def hK1_pos hMeff
      φB eBB eN_idx hφB_zero hφB_on hφB_eig hweyl1B (ψ i) (E i) (hψ_n i)
      (fun q' hq' => by
        have hm := kerBasisK_mem (rectBox L) Ktop p' i
        have hconv : ∀ (n : ℕ) (v : HSec (rectBox L) n → ℝ), v ∈ KSub (rectBox L) n →
            ∀ h : n = q' + 1, topSector (h ▸ v : ParticleSet (Lattice L) (q' + 1) → ℝ) :=
          fun n v hv hn => by subst hn; intro A; exact congrFun hv A
        exact hconv p' (ψ i) hm hq')
      (hE_lb i) (hE_nn i)
  have hres_bd : ∀ i, ∀ k ∈ lowWords L Meff p',
      |(βl * (∑ r, eBB (k r)) - βl * (E i / βl)) * a i k| ≤ Rbox := fun i k hk => by
    have heig_i : ∀ A, spinAct (fun x y => KH x y - KV x y) (ψ i) A = (E i / βl) * ψ i A := fun A => by
      have hsub_eq : (fun x y => KH x y - KV x y) = resBoxK l l0l nl L δ α := by
        funext x y; rw [hKH_def, hKV_def]; rfl
      have h1 := congr_fun (spinAct_eq_opMat_mulVec (B := Rect L) L (resBoxK l l0l nl L δ α) p' (ψ i)) A
      have h2 := congr_fun (kerBasisK_eig (rectBox L) Ktop p' i) A
      change (opMat (rectBox L) Ktop p' *ᵥ ψ i) A = E i * ψ i A at h2
      rw [htop_eq] at h2
      have h3 : (opMat (rectBox L) (fun x y : X (rectBox L) => βl * resBoxK l l0l nl L δ α x y) p' *ᵥ ψ i) A =
          βl * (opMat (rectBox L) (resBoxK l l0l nl L δ α) p' *ᵥ ψ i) A := by
        rw [opMat_smul (rectBox L) βl (resBoxK l l0l nl L δ α) p', Matrix.smul_mulVec]; rfl
      rw [h3] at h2
      rw [hsub_eq, h1]
      rw [div_mul_eq_mul_div, eq_div_iff hβl.ne']; linarith only [h2]
    have htLap_k : ∀ x, tLap (X := fun _ : Fin p' => Rect L)
        (fun _ => kernelLap (fun a b => KH a b - KV a b)) (avgWord φB k) x =
        (∑ r, eBB (k r)) * avgWord φB k x := fun x => by
      have hsub_eq : (fun a b => KH a b - KV a b) = resBoxK l l0l nl L δ α := by
        funext a b; rw [hKH_def, hKV_def]; rfl
      rw [hsub_eq]
      exact tLap_avgWord' _ φB eBB k (fun r y => hφB_eig (k r) y) x
    have hpair_k : (∑ x, avgWord φB k x * labelled (ψ i) x) = a i k :=
      avgWord_pair' φB k (labelled (ψ i)) (fun x τ => labelled_symm (ψ i) x τ)
    have hμ_le_all : ∀ j : Fin p', βl * eBB (k j) ≤ Λ := fun j => by
      have hk_j : ∀ t, (k j t).val < Meff := ((Finset.mem_filter.mp hk).2 j).2
      have hsum_n : βl * nBoxEig L (k j) ≤ Λ := by
        rw [nBoxEig, Finset.mul_sum]
        refine (Finset.sum_le_sum (g := fun _ : Fin 3 => 2 * Real.pi ^ 2 * K1 / δ) fun t _ => ?_).trans_eq (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rw [hΛ_def]; ring)
        have hlt : ((k j t).val : ℝ) ≤ Real.sqrt (K1 * F ^ 2 / δ) := by
          have h1 : (k j t).val ≤ Nat.floor (Real.sqrt (K1 * F ^ 2 / δ)) := by
            have := hk_j t; rw [hMeff] at this; exact Nat.lt_succ_iff.mp this
          exact (by exact_mod_cast h1 : ((k j t).val : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
        have hsq : ((k j t).val : ℝ) ^ 2 ≤ K1 * F ^ 2 / δ :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hlt 2).trans_eq (Real.sq_sqrt (by positivity))
        have hLt_sq : (F / 2) ^ 2 * βl ≤ (L t : ℝ) ^ 2 := by
          have hF2_nn : 0 ≤ F / 2 * Real.sqrt βl := mul_nonneg (by linarith only [hF]) (Real.sqrt_nonneg βl)
          have := pow_le_pow_left₀ hF2_nn (hL_lo t) 2
          rwa [mul_pow, Real.sq_sqrt hβl.le] at this
        have h1 := one_sub_cos_le_sq_div_two (nAngle (L t) (k j t))
        refine (mul_le_mul_of_nonneg_left h1 hβl.le).trans ?_
        unfold nAngle; rw [div_pow, mul_pow]
        rw [show βl * ((((k j t).val : ℝ) ^ 2 * Real.pi ^ 2) / (L t : ℝ) ^ 2 / 2) =
            (((k j t).val : ℝ) ^ 2 * Real.pi ^ 2 * βl) / (2 * (L t : ℝ) ^ 2) by ring,
          div_le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos (by exact_mod_cast hL_pos t))) hδ]
        have h2 : ((k j t).val : ℝ) ^ 2 * Real.pi ^ 2 * βl * δ ≤ K1 * F ^ 2 * Real.pi ^ 2 * βl := by
          have := mul_le_mul_of_nonneg_right hsq (show 0 ≤ Real.pi ^ 2 * βl * δ by positivity)
          field_simp at this ⊢; linarith only [this]
        nlinarith only [h2, hLt_sq, show 0 ≤ Real.pi ^ 2 * K1 by positivity]
      have he_le_n : eBB (k j) ≤ nBoxEig L (k j) :=
        (hweyl_hiB (k j)).trans (by nlinarith only [hδ, nBoxEig_nonneg L (k j)])
      exact (mul_le_mul_of_nonneg_left he_le_n hβl.le).trans hsum_n
    have hC_bd : ∀ j z, |φB (k j) z| ≤ Cinf * Real.sqrt (8 / (Fintype.card (Rect L) : ℝ)) :=
      fun j z => (h1p_bd (k j) (hμ_le_all j)).1 z
    have hF2 : 0 ≤ F / 2 * Real.sqrt βl := mul_nonneg (by linarith only [hF]) (Real.sqrt_nonneg βl)
    have hV_bd : (Fintype.card (Rect L) : ℝ) ≥ (F / 2 * Real.sqrt βl) ^ 3 := by
      have hcard_nat : Fintype.card (Rect L) = L 0 * L 1 * L 2 := by
        change Fintype.card (∀ t : Fin 3, Fin (L t)) = L 0 * L 1 * L 2
        rw [Fintype.card_pi, Fin.prod_univ_three, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      have hcard_eq : (Fintype.card (Rect L) : ℝ) = (L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ) := by
        rw [hcard_nat]; push_cast; rfl
      rw [hcard_eq]
      calc (F / 2 * Real.sqrt βl) ^ 3
          = (F / 2 * Real.sqrt βl) * (F / 2 * Real.sqrt βl) * (F / 2 * Real.sqrt βl) := by ring
        _ ≤ (L 0 : ℝ) * (L 1 : ℝ) * (L 2 : ℝ) :=
            mul_le_mul (mul_le_mul (hL_lo 0) (hL_lo 1) hF2 (hF2.trans (hL_lo 0)))
              (hL_lo 2) hF2 (mul_nonneg (hF2.trans (hL_lo 0)) (hF2.trans (hL_lo 1)))
    have hLmin_ge : F / 2 * Real.sqrt βl ≤ Finset.inf' Finset.univ Finset.univ_nonempty (fun t => (L t : ℝ)) :=
      Finset.le_inf' Finset.univ_nonempty _ fun t _ => hL_lo t
    have hl0p : (0 : ℝ) < (l0l : ℝ) := by exact_mod_cast hl01
    exact res_scaled_residual KH KV hsH hsV φB k (ψ i) (E i / βl) (∑ r, eBB (k r))
      heig_i htLap_k (avgWord_symm' φB k) hpair_k (hψ_n i)
      3 1 (Clip / (F / 2 * Real.sqrt βl))
      (12 / (G ^ 2 * βl)) (12 / (G ^ 2 * βl * (l0l : ℝ) ^ 3)) (2 * Cinf) Cinf
      (by norm_num) (by norm_num) (by positivity) (by positivity) hCinf_ge1
      hkH hkH' hrowH hdiagH hkV hMKV_bd hdV_bd hdiagV hcard_pos hC_bd
      (fun j x y hne => by
        have hne' : x ≠ y := fun e => hne (by subst e; exact hdiagH x)
        have hposK : 0 < rectKernel L x y := by
          by_contra hle; push Not at hle
          exact hne (by rw [hKH_def, le_antisymm hle (rectKernel_nonneg L x y), mul_zero])
        have hadj : ∃ t : Fin 3, Function.update x t (y t) = y ∧ ((x t).val + 1 = (y t).val ∨ (y t).val + 1 = (x t).val) := by
          rw [rectKernel, ite_eq_right hne', rectLap_entry] at hposK
          by_contra hno; push Not at hno
          have h0 : ∑ t : Fin 3, (if Function.update x t (y t) = y then pathLap false (L t) (x t) (y t) else 0) = 0 :=
            Finset.sum_eq_zero fun t _ => by
              by_cases hu : Function.update x t (y t) = y
              · rw [ite_eq_left hu]
                have hnet : x t ≠ y t := fun e => hne' (by rw [← hu, ← e, Function.update_eq_self])
                have ⟨h1, h2⟩ := hno t hu
                simp [pathLap, hnet, h1, h2]
              · rw [ite_eq_right hu]
          rw [h0, neg_zero] at hposK; linarith
        have hl := (h1p_bd (k j) (hμ_le_all j)).2 x y hadj
        refine hl.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
        exact div_le_div_of_nonneg_left hClip_nn (by positivity) hLmin_ge)
      (fun j x y _ => by
        have h1 := hC_bd j x; have h2 := hC_bd j y
        have := abs_sub (φB (k j) x) (φB (k j) y)
        linarith only [this, h1, h2])
      βl Rbox hRbox_pos.le (by
        have hpP : (p' : ℝ) ≤ (P : ℝ) := by exact_mod_cast hp
        have hpow : (8 * Cinf ^ 2) ^ p' ≤ (8 * Cinf ^ 2) ^ P :=
          pow_le_pow_right₀ (by nlinarith only [hCinf_ge1]) hp
        calc 2 * βl ^ 2 * (p' : ℝ) ^ 4 *
              (3 * 1 * (Clip / (F / 2 * Real.sqrt βl)) ^ 2 +
                (12 / (G ^ 2 * βl)) * (12 / (G ^ 2 * βl * (l0l : ℝ) ^ 3)) * (2 * Cinf) ^ 2) *
              (8 * Cinf ^ 2) ^ p'
            ≤ 2 * βl ^ 2 * (P : ℝ) ^ 4 *
              (3 * 1 * (Clip / (F / 2 * Real.sqrt βl)) ^ 2 +
                (12 / (G ^ 2 * βl)) * (12 / (G ^ 2 * βl * (l0l : ℝ) ^ 3)) * (2 * Cinf) ^ 2) *
              (8 * Cinf ^ 2) ^ P := by
              have h4 : (p' : ℝ) ^ 4 ≤ (P : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hpP 4
              gcongr
          _ ≤ (F / 2 * Real.sqrt βl) ^ 3 * Rbox ^ 2 := hRl
          _ ≤ (Fintype.card (Rect L) : ℝ) * Rbox ^ 2 :=
              mul_le_mul_of_nonneg_right hV_bd (sq_nonneg _))
  have htr := trace_upper_modes (lowWords L Meff p') a E
    (fun k => βl * ∑ r, eBB (k r)) symWeight Dtot Ctot Rbox hE_nn (by dsimp [Dtot]; positivity)
    (by dsimp [Ctot]; positivity) hRbox_pos.le
    (fun i k _ => norm_coeff_le_one _ (norm_coeff_word φB hφB_on (ψ i) (hψ_n i)) k)
    hmass
    (fun i k hk => by
      have := hres_bd i k hk
      rwa [mul_div_cancel₀ _ hβl.ne'] at this)
    (fun k _ => symTrial_bessel φB hφB_on ψ hψ_on k)
  have hloss : Dtot + 2 * Ctot + ((lowWords L Meff p').card : ℝ) * Rbox ≤ ξ := by
    linarith only [hD_le, hC_le, hSR_le]
  have hhalf_sum : ∑ i, Real.exp (-E i / 2) ≤ W (rectBox L) (δ * βl) p' := by
    have heq : ∑ i, Real.exp (-E i / 2) = kerSpTrace (rectBox L) Khalf p' := by
      have h1 := kerSpTrace_eq_sum_of_basis (rectBox L) Khalf p' ψ (fun i => E i / 2)
        (fun i j => by
          have := hψ_on i j
          by_cases h : i = j
          · subst h; rw [ite_eq_left rfl]; rwa [ite_eq_left rfl] at this
          · rw [ite_eq_right h]; rwa [ite_eq_right h] at this)
        (fun i => by
          rcases (kerBasisK (rectBox L) Ktop p' i).2 with ⟨w, hw, hEq⟩
          have : ψ i = w := congrArg WithLp.ofLp hEq.symm; rwa [this])
        (Fintype.card_fin _)
        (fun i => by
          have hK : opMat (rectBox L) Khalf p' = (1 / 2 : ℝ) • opMat (rectBox L) Ktop p' := by
            let resX : X (rectBox L) → X (rectBox L) → ℝ := resBoxK l l0l nl L δ α
            have h1 : opMat (rectBox L) Khalf p' = (βl / 2) • opMat (rectBox L) resX p' := by
              rw [hKhalf_def]; exact opMat_smul (rectBox L) (βl / 2) resX p'
            have h2 : opMat (rectBox L) Ktop p' = βl • opMat (rectBox L) resX p' := by
              rw [htop_eq]; exact opMat_smul (rectBox L) βl resX p'
            rw [h1, h2, smul_smul]; congr 1; ring
          rw [hK, Matrix.smul_mulVec, kerBasisK_eig, smul_smul]; congr 1; ring)
      rw [h1]; exact Finset.sum_congr rfl fun i _ => by ring_nf
    rw [heq]; exact hhalf_le
  exact htr.trans (by
    have h1 : ∑ j ∈ lowWords L Meff p', Real.exp (-(βl * ∑ r, eBB (j r))) * symWeight j =
        ∑ k ∈ lowWords L Meff p', Real.exp (-βl * ∑ r, eBB (k r)) * symWeight k :=
      Finset.sum_congr rfl fun _ _ => by simp [neg_mul]
    have h2 := mul_le_mul hloss hhalf_sum (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hξ.le
    linarith only [h1, h2])

/-- Extracted `p ≤ P` Bose mode-sum upper bound for `single_box_res_upper` (fresh heartbeat budget!). -/
private lemma box_res_low_sum {P Meff : ℕ} {L : Fin 3 → ℕ} {F δ G βl K0 : ℝ}
    (hL_pos : ∀ i, 1 ≤ L i) (hLF : ∀ i, (L i : ℝ) ≤ 2 * F * Real.sqrt βl)
    (hβl : 0 < βl) (hF : 0 < F) (hδ : 0 < δ) (hδ8 : δ < 1 / 8) (hG : 1 ≤ G)
    (hK0_def : K0 = 24 / (G ^ 2 * δ))
    (eBB : Rect L → ℝ)
    (hweyl1B : ∀ j, 2 * δ * nBoxEig L j ≤ eBB j)
    (hweyl2B : ∀ j, (1 - δ) * nBoxEig L j - 24 / (G ^ 2 * βl) ≤ eBB j)
    (hcost_box : UpperCost L Meff ((1 - 2 * δ) * βl) ((1 - 2 * δ) * (1 - δ)) F) :
    ∑ p ∈ Finset.range (P + 1),
      ∑ k ∈ lowWords L Meff p, Real.exp (-βl * ∑ r, eBB (k r)) * symWeight k ≤
    Real.exp (neumannLog 0 ((1 - 2 * δ) * (1 - δ)) F + 1152 / (G ^ 2 * δ * Real.sqrt δ) * F ^ 3) := by
  have h1d : 0 < 1 - 2 * δ := by linarith
  have h1d' : 0 < 1 - δ := by linarith
  let wRes : Freq3 → ℝ := fun idx =>
    if ∃ m : Rect L, unsignedIndex m = idx ∧ βl * nBoxEig L m ≤ K0 then
      -(2 * δ * (βl * (if h : ∃ m : Rect L, unsignedIndex m = idx then nBoxEig L h.choose else 0)))
    else
      -((1 - 2 * δ) * (βl * (if h : ∃ m : Rect L, unsignedIndex m = idx then nBoxEig L h.choose else 0)))
  have hwRes_low : ∀ m : Rect L, βl * nBoxEig L m ≤ K0 →
      wRes (unsignedIndex m) = -(2 * δ * (βl * nBoxEig L m)) := fun m hle => by
    have hex : ∃ m' : Rect L, unsignedIndex m' = unsignedIndex m := ⟨m, rfl⟩
    have hex' : ∃ m' : Rect L, unsignedIndex m' = unsignedIndex m ∧ βl * nBoxEig L m' ≤ K0 := ⟨m, rfl, hle⟩
    dsimp [wRes]; rw [ite_eq_left hex', dite_eq_left hex, unsigned_inj L hex.choose_spec]
  have hwRes_hi : ∀ m : Rect L, ¬ βl * nBoxEig L m ≤ K0 →
      wRes (unsignedIndex m) = -((1 - 2 * δ) * (βl * nBoxEig L m)) := fun m hgt => by
    have hex : ∃ m' : Rect L, unsignedIndex m' = unsignedIndex m := ⟨m, rfl⟩
    have hnot' : ¬ ∃ m' : Rect L, unsignedIndex m' = unsignedIndex m ∧ βl * nBoxEig L m' ≤ K0 := by
      rintro ⟨m', hm', hle⟩; exact hgt (by rwa [unsigned_inj L hm'] at hle)
    dsimp [wRes]; rw [ite_eq_right hnot', dite_eq_left hex, unsigned_inj L hex.choose_spec]
  let S_all : Finset Freq3 := (Finset.univ.filter fun m : Rect L =>
    (∃ i, 0 < (m i).val) ∧ ∀ i, (m i).val < Meff).image unsignedIndex
  have hsec : ∀ p ∈ Finset.range (P + 1),
      ∑ k ∈ lowWords L Meff p, Real.exp (-βl * ∑ r, eBB (k r)) * symWeight k ≤
      ∑ k : Fin p → S_all, wordWeight k * Real.exp (∑ r, wRes (k r).val) := fun p _ => by
    refine le_trans ?_ (word_subset_upper (lowWords L Meff p) (unsigned_inj L) S_all
      (fun k hk r => Finset.mem_image.mpr ⟨k r, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          obtain ⟨i, hi⟩ := ((Finset.mem_filter.mp hk).2 r).1
          exact ⟨i, Nat.pos_of_ne_zero hi⟩,
          ((Finset.mem_filter.mp hk).2 r).2⟩, rfl⟩) wRes)
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (symWeight_nonneg k)
    rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hlow : βl * nBoxEig L (k r) ≤ K0
    · rw [hwRes_low (k r) hlow]
      linarith only [mul_le_mul_of_nonneg_left (hweyl1B (k r)) hβl.le]
    · rw [hwRes_hi (k r) hlow]
      have h2 := mul_le_mul_of_nonneg_left (hweyl2B (k r)) hβl.le
      have hK0_eq : βl * (24 / (G ^ 2 * βl)) = 24 / G ^ 2 := by field_simp
      have hgt : 24 / G ^ 2 ≤ δ * (βl * nBoxEig L (k r)) := by
        push Not at hlow; rw [hK0_def] at hlow
        have := mul_le_mul_of_nonneg_left hlow.le hδ.le
        have he : δ * (24 / (G ^ 2 * δ)) = 24 / G ^ 2 := by field_simp
        linarith only [this, he]
      linarith only [h2, hK0_eq, hgt]
  have hneg_w : ∀ idx ∈ S_all, wRes idx < 0 := fun idx hidx => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hidx
    obtain ⟨⟨i, hi⟩, _⟩ := (Finset.mem_filter.mp hm).2
    have hLi : (0 : ℝ) < L i := by exact_mod_cast hL_pos i
    have hθ0 : 0 ≤ nAngle (L i) (m i) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) hLi.le
    have hθpi : nAngle (L i) (m i) ≤ Real.pi := by
      unfold nAngle; exact (div_le_iff₀ hLi).mpr
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast (m i).isLt.le) Real.pi_pos.le).trans_eq (mul_comm _ _))
    have hcos := one_sub_cos_ge_sq_div_pi hθ0 hθpi
    have hpos : 0 < (nAngle (L i) (m i) / Real.pi) ^ 2 :=
      sq_pos_of_pos (div_pos (div_pos (mul_pos (by exact_mod_cast hi) Real.pi_pos) hLi) Real.pi_pos)
    have he_pos : 0 < nBoxEig L m :=
      lt_of_lt_of_le (by change 2 * (nAngle (L i) (m i) / Real.pi) ^ 2 ≤ nEig (L i) (m i) at hcos; linarith only [hcos, hpos])
        (Finset.single_le_sum (fun j _ => nEig_nonneg (L j) (m j)) (Finset.mem_univ i))
    by_cases hlow : βl * nBoxEig L m ≤ K0
    · rw [hwRes_low m hlow]
      exact neg_neg_of_pos (mul_pos (mul_pos (by norm_num) hδ) (mul_pos hβl he_pos))
    · rw [hwRes_hi m hlow]
      exact neg_neg_of_pos (mul_pos h1d (mul_pos hβl he_pos))
  have hsum1 := (Finset.sum_le_sum hsec).trans (word_sum_le_occupancy P (fun n : S_all => wRes n.val))
  refine hsum1.trans ((Real.log_le_iff_le_exp (occupancyZ_pos _ _ _)).mp ?_)
  rw [log_occupancyZ_eq]
  have hgeom : ∑ idx ∈ S_all, Real.log (∑ i ∈ Finset.range (P + 1), Real.exp (wRes idx) ^ i) ≤
      ∑ idx ∈ S_all, -Real.log (1 - Real.exp (wRes idx)) :=
    Finset.sum_le_sum fun idx hidx => log_geometric_le (hneg_w idx hidx) P
  refine hgeom.trans ?_
  let S_low := S_all.filter fun idx => ∃ m : Rect L, unsignedIndex m = idx ∧ βl * nBoxEig L m ≤ K0
  let S_hi := S_all.filter fun idx => ¬ ∃ m : Rect L, unsignedIndex m = idx ∧ βl * nBoxEig L m ≤ K0
  rw [← Finset.sum_filter_add_sum_filter_not S_all (fun idx => ∃ m : Rect L, unsignedIndex m = idx ∧ βl * nBoxEig L m ≤ K0)]
  have hbd_low : ∑ idx ∈ S_low, -Real.log (1 - Real.exp (wRes idx)) ≤
      1152 / (G ^ 2 * δ * Real.sqrt δ) * F ^ 3 := by
    let T_all : Finset (Rect L) := Finset.univ.filter fun m : Rect L =>
      (∃ i, 0 < (m i).val) ∧ βl * nBoxEig L m ≤ K0
    let T_sub : Finset (Rect L) := T_all.filter fun m => ∀ i, (m i).val < Meff
    have hbij : ∑ idx ∈ S_low, -Real.log (1 - Real.exp (wRes idx)) =
        ∑ m ∈ T_sub, -Real.log (1 - Real.exp (-(2 * δ * (βl * nBoxEig L m)))) :=
      Finset.sum_bij (fun idx hidx => (Finset.mem_filter.mp hidx).2.choose)
        (fun idx hidx => by
          obtain ⟨hmem, hcond⟩ := Finset.mem_filter.mp hidx
          obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp hmem
          have hce : hcond.choose = m := unsigned_inj L (hcond.choose_spec.1.trans hm_eq.symm)
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [hce]; exact (Finset.mem_filter.mp hm).2.1, hcond.choose_spec.2⟩,
            by rw [hce]; exact (Finset.mem_filter.mp hm).2.2⟩)
        (fun idx1 h1 idx2 h2 he => by
          have := congrArg unsignedIndex he
          rwa [(Finset.mem_filter.mp h1).2.choose_spec.1, (Finset.mem_filter.mp h2).2.choose_spec.1] at this)
        (fun m hm => by
          obtain ⟨hm1, hmM⟩ := Finset.mem_filter.mp hm
          obtain ⟨_, hpos, hle⟩ := Finset.mem_filter.mp hm1
          refine ⟨unsignedIndex m, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨m,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hmM⟩, rfl⟩, m, rfl, hle⟩, ?_⟩
          generalize_proofs hp; exact unsigned_inj L hp.choose_spec.1)
        (fun idx hidx => by
          have hcond := (Finset.mem_filter.mp hidx).2
          have h1 := hwRes_low hcond.choose hcond.choose_spec.2
          rw [hcond.choose_spec.1] at h1; rw [h1])
    have hsub : ∑ m ∈ T_sub, -Real.log (1 - Real.exp (-(2 * δ * (βl * nBoxEig L m)))) ≤
        ∑ m ∈ T_all, -Real.log (1 - Real.exp (-(2 * δ * (βl * nBoxEig L m)))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm _ => by
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hm).2.1
        have hLi : (0 : ℝ) < L i := by exact_mod_cast hL_pos i
        have hθ0 : 0 ≤ nAngle (L i) (m i) :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) hLi.le
        have hθpi : nAngle (L i) (m i) ≤ Real.pi := by
          unfold nAngle; exact (div_le_iff₀ hLi).mpr
            ((mul_le_mul_of_nonneg_right (by exact_mod_cast (m i).isLt.le) Real.pi_pos.le).trans_eq (mul_comm _ _))
        have hcos := one_sub_cos_ge_sq_div_pi hθ0 hθpi
        have hpos : 0 < nBoxEig L m :=
          lt_of_lt_of_le (by
            change 2 * (nAngle (L i) (m i) / Real.pi) ^ 2 ≤ nEig (L i) (m i) at hcos
            have hsq : 0 < (nAngle (L i) (m i) / Real.pi) ^ 2 :=
              sq_pos_of_pos (div_pos (div_pos (mul_pos (by exact_mod_cast hi) Real.pi_pos) hLi) Real.pi_pos)
            linarith only [hcos, hsq])
            (Finset.single_le_sum (fun j _ => nEig_nonneg (L j) (m j)) (Finset.mem_univ i))
        have hlt1 : Real.exp (-(2 * δ * (βl * nBoxEig L m))) < 1 :=
          Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (mul_pos (by norm_num) hδ) (mul_pos hβl hpos)))
        exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(2 * δ * (βl * nBoxEig L m)))]))
    have hT_eq : T_all = Finset.univ.filter (fun m : Rect L =>
        (∃ i, 0 < (m i).val) ∧ βl * nBoxEig L m ≤ 24 / (G ^ 2 * δ)) := by
      dsimp [T_all]; rw [hK0_def]
    exact (hbij.le.trans hsub).trans (hT_eq ▸ bose_low_tail_le L hL_pos hβl hδ hF (by linarith [hG]) hLF)
  have hbd_hi : ∑ idx ∈ S_hi, -Real.log (1 - Real.exp (wRes idx)) ≤
      neumannLog 0 ((1 - 2 * δ) * (1 - δ)) F := by
    have hsub : ∑ idx ∈ S_hi, -Real.log (1 - Real.exp (wRes idx)) ≤
        ∑ idx ∈ S_hi, modeLog false 0 ((1 - 2 * δ) * (1 - δ)) F idx := by
      refine Finset.sum_le_sum fun idx hidx => ?_
      obtain ⟨hmem, hnot⟩ := Finset.mem_filter.mp hidx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨⟨i, hi⟩, hmM⟩ := (Finset.mem_filter.mp hm).2
      have hnz : ¬ omitMode false (unsignedIndex m) := fun h => by
        have := congrArg (fun p : Freq3 => p.1) h.2
        have := congrArg (fun p : Freq3 => p.2.1) h.2
        have := congrArg (fun p : Freq3 => p.2.2) h.2
        fin_cases i <;> simp_all [unsignedIndex]
      have hgt : ¬ βl * nBoxEig L m ≤ K0 := fun hle => hnot ⟨m, rfl, hle⟩
      rw [hwRes_hi m hgt, modeLog, ite_eq_right hnz]
      have hc := hcost_box m hmM
      have hle_exp : -((1 - 2 * δ) * (βl * nBoxEig L m)) ≤ modeExponent false 0 ((1 - 2 * δ) * (1 - δ)) F (unsignedIndex m) := by
        unfold modeExponent; linarith only [hc]
      have h1 : Real.exp (-((1 - 2 * δ) * (βl * nBoxEig L m))) ≤ Real.exp (modeExponent false 0 ((1 - 2 * δ) * (1 - δ)) F (unsignedIndex m)) :=
        Real.exp_le_exp.mpr hle_exp
      have h2 : Real.exp (modeExponent false 0 ((1 - 2 * δ) * (1 - δ)) F (unsignedIndex m)) < 1 :=
        Real.exp_lt_one_iff.mpr (modeExponent_neg le_rfl (mul_pos h1d h1d') hF hnz)
      have hlog_le := Real.log_le_log (by linarith only [h2]) (by linarith only [h1] :
        1 - Real.exp (modeExponent false 0 ((1 - 2 * δ) * (1 - δ)) F (unsignedIndex m)) ≤
        1 - Real.exp (-((1 - 2 * δ) * (βl * nBoxEig L m))))
      unfold modeExponent at hlog_le; linarith only [hlog_le]
    exact hsub.trans ((modeLog_hasSum false le_rfl (mul_pos h1d h1d') hF).summable.sum_le_tsum S_hi
      fun idx _ => modeLog_nonneg false le_rfl (mul_pos h1d h1d') hF idx)
  linarith only [hbd_low, hbd_hi]


/-- Extracted tail `P < p ≤ V / 2` bound for `single_box_res_upper` (fresh heartbeat budget!). -/
private lemma box_res_tail_bd {l l0l nl P : ℕ} {L : Fin 3 → ℕ}
    {F δ α βl ξ : ℝ}
    (hF : 0 < F) (hδ : 0 < δ) (hβl : 0 < βl) (hξ : 0 < ξ)
    (hP_tail : Real.exp (-(δ / (96 * F ^ 2)) * (P : ℝ)) ≤ ξ)
    (hLF : ∀ i, (L i : ℝ) ≤ 2 * F * Real.sqrt βl)
    (hL_pos : ∀ i, 1 ≤ L i)
    (hres_lb_p : ∀ (p : ℕ) (v : HSec (rectBox L) p → ℝ),
      2 * δ * dotProduct v (HMat (rectBox L) p *ᵥ v) ≤
      dotProduct v (opMat (rectBox L) (resBoxK l l0l nl L δ α) p *ᵥ v))
    (Ktop Khalf : X (rectBox L) → X (rectBox L) → ℝ)
    (htop_eq : ∀ p, opMat (rectBox L) Ktop p =
      opMat (rectBox L) (fun x y => βl * resBoxK l l0l nl L δ α x y) p)
    (hKhalf_eq : Khalf = fun x y => (βl / 2) * resBoxK l l0l nl L δ α x y)
    (hhalf_le : ∀ p, 2 * p ≤ V (rectBox L) → kerSpTrace (rectBox L) Khalf p ≤ W (rectBox L) (δ * βl) p) :
    ∑ p ∈ (Finset.range (V (rectBox L) / 2 + 1)).filter (P < ·), kerSpTrace (rectBox L) Ktop p ≤
      ξ * topZ (rectBox L) (δ * βl) 0 := by
  have hcmp := rect_compare (L := L) (r := 2 * F * Real.sqrt βl) hLF
  have hcmp_eq : 24 * (2 * F * Real.sqrt βl) ^ 2 = 96 * F ^ 2 * βl := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hβl.le]; ring
  rw [hcmp_eq] at hcmp
  have hV_pos_n : 0 < V (rectBox L) := by
    rw [← card_X (rectBox L)]
    exact Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hL_pos _⟩⟩
  have hsub : ∀ p ∈ (Finset.range (V (rectBox L) / 2 + 1)).filter (P < ·),
      kerSpTrace (rectBox L) Ktop p ≤ ξ * W (rectBox L) (δ * βl) p := fun p hp => by
    have hp_lt := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hp_gt := (Finset.mem_filter.mp hp).2
    have h2p : 2 * p ≤ V (rectBox L) := by omega
    have hadd := kerSpTrace_add_const (G := rectBox L) (K := Khalf) (K' := Ktop) (p := p)
      (c := (δ / (96 * F ^ 2)) * (p : ℝ)) (fun v hv => by
        have h1 : opMat (rectBox L) Ktop p = βl • opMat (rectBox L) (resBoxK l l0l nl L δ α) p := by
          rw [htop_eq p, opMat_smul (rectBox L) βl (resBoxK l l0l nl L δ α) p]
        have h2 : opMat (rectBox L) Khalf p = (βl / 2) • opMat (rectBox L) (resBoxK l l0l nl L δ α) p := by
          rw [hKhalf_eq]; exact opMat_smul _ _ _ _
        rw [h1, h2, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul]
        have hres := hres_lb_p p v
        have hgap : (p : ℝ) / (96 * F ^ 2 * βl) * dotProduct v v ≤ dotProduct v (HMat (rectBox L) p *ᵥ v) := by
          cases p with
          | zero =>
            simp only [Nat.cast_zero, zero_div, zero_mul]
            rw [quad_HMat]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          | succ q =>
            have hs := hcmp (q + 1) v
            have hsp : Sp (rectBox L) q v = 0 := hv
            rw [sum_swap_complete_eq, hsp, dotProduct_zero, sub_zero] at hs
            have hVpos : (0 : ℝ) < V (rectBox L) := by exact_mod_cast hV_pos_n
            have hsz : 2 * ((q : ℝ) + 1) ≤ V (rectBox L) := by exact_mod_cast h2p
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 96 * F ^ 2 * βl)]
            apply le_of_mul_le_mul_left _ hVpos
            push_cast at hs ⊢
            have hdn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun A _ => mul_self_nonneg (v A)
            have h1 : ((q : ℝ) + 1) * (V (rectBox L) : ℝ) ≤ 2 * ((q : ℝ) + 1) * ((V (rectBox L) : ℝ) - ((q : ℝ) + 1)) := by
              nlinarith only [hsz, show 0 ≤ (q : ℝ) + 1 by positivity]
            have h2 := mul_le_mul_of_nonneg_right h1 hdn
            calc (V (rectBox L) : ℝ) * (((q : ℝ) + 1) * dotProduct v v)
                = ((q : ℝ) + 1) * (V (rectBox L) : ℝ) * dotProduct v v := by ring
              _ ≤ 2 * ((q : ℝ) + 1) * ((V (rectBox L) : ℝ) - ((q : ℝ) + 1)) * dotProduct v v := h2
              _ ≤ 2 * (((q : ℝ) + 1) * ((V (rectBox L) : ℝ) - ((q : ℝ) + 1) + 1) * dotProduct v v) := by
                  nlinarith only [hdn, show 0 ≤ (q : ℝ) + 1 by positivity]
              _ ≤ (96 * F ^ 2 * βl) * (V (rectBox L) : ℝ) * dotProduct v (HMat (rectBox L) (q + 1) *ᵥ v) := by
                  linarith only [hs]
              _ = (V (rectBox L) : ℝ) * (dotProduct v (HMat (rectBox L) (q + 1) *ᵥ v) * (96 * F ^ 2 * βl)) := by ring
        have hmul : (δ / (96 * F ^ 2)) * (p : ℝ) * dotProduct v v ≤
            (δ * βl) * dotProduct v (HMat (rectBox L) p *ᵥ v) := by
          have := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ δ * βl)
          have heq : δ * βl * ((p : ℝ) / (96 * F ^ 2 * βl) * dotProduct v v) =
              (δ / (96 * F ^ 2)) * (p : ℝ) * dotProduct v v := by field_simp
          linarith only [this, heq]
        have hdiff := mul_le_mul_of_nonneg_left hres (show 0 ≤ βl / 2 by positivity)
        linarith only [hdiff, hmul])
    have hexp : Real.exp (-((δ / (96 * F ^ 2)) * (p : ℝ))) ≤ ξ :=
      (Real.exp_le_exp.mpr (by
        have : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_gt.le
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ δ / (96 * F ^ 2))
        linarith only [this])).trans hP_tail
    exact hadd.trans (mul_le_mul hexp (hhalf_le p h2p) (kerSpTrace_nonneg_of_eq_W _ _ _) hξ.le)
  refine (Finset.sum_le_sum hsub).trans ?_
  rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hξ.le
  unfold topZ; simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
    (W_pos (by have := Finset.mem_range.mp hp; omega) _).le

/-- Extracted `hsec_bd` (sectors `0..P`) for `single_box_res_upper_at` (fresh heartbeat budget!). -/
private lemma box_res_zero_sector {L : Fin 3 → ℕ} {Meff : ℕ} {βl δ ξ : ℝ}
    (hL_pos : ∀ i, 1 ≤ L i) (hξ : 0 < ξ) (eBB : Rect L → ℝ)
    (Ktop : X (rectBox L) → X (rectBox L) → ℝ) :
    kerSpTrace (rectBox L) Ktop 0 ≤
      (∑ k ∈ lowWords L Meff 0, Real.exp (-βl * ∑ r, eBB (k r)) * symWeight k) +
      ξ * W (rectBox L) (δ * βl) 0 := by
  have hV_pos : 0 < V (rectBox L) := by
    rw [← card_X (rectBox L)]
    exact Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hL_pos _⟩⟩
  have hk0 : kerSpTrace (rectBox L) Ktop 0 = 1 := by
    have hc : kDim (rectBox L) 0 = 1 := by rw [kDim_eq_choose (by omega)]
    have h0 : ∀ i : Fin (kDim (rectBox L) 0), kerEvalK (rectBox L) Ktop 0 i = 0 := fun i => by
      have := kerBasisK_eig (rectBox L) Ktop 0 i
      have hnorm := kerBasisK_norm (rectBox L) Ktop 0 i
      have hq : dotProduct (kerBasisK (rectBox L) Ktop 0 i).1.ofLp
          (opMat (rectBox L) Ktop 0 *ᵥ (kerBasisK (rectBox L) Ktop 0 i).1.ofLp) = 0 := by
        rw [opMat_quad]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
          mul_eq_zero_of_right _ (Finset.sum_eq_zero fun A _ => ?_))
        have hA : permAction (Equiv.swap x y) A = A := Subtype.ext (by
          have : A.1 = ∅ := Finset.card_eq_zero.mp A.2; simp [permAction, this])
        rw [hA, sub_self, zero_pow (by decide)]
      rw [this, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hq; exact hq
    unfold kerSpTrace; simp [h0, hc]
  have hmem0 : (Fin.elim0 : Fin 0 → Rect L) ∈ lowWords L Meff 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => Fin.elim0 r⟩
  have hlow0 : 1 ≤ ∑ k ∈ lowWords L Meff 0, Real.exp (-βl * ∑ r, eBB (k r)) * symWeight k := by
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => mul_nonneg (Real.exp_pos _).le (symWeight_nonneg k)) hmem0)
    simp [symWeight]
  rw [hk0]; exact hlow0.trans (le_add_of_nonneg_right (mul_nonneg hξ.le (W_pos (by omega) _).le))

private lemma box_res_zero_eig {L : Fin 3 → ℕ} (hL_pos : ∀ i, 1 ≤ L i)
    (eN_idx : Fin (Fintype.card (Rect L)) ≃ Rect L)
    (heN_mono : ∀ i j, i ≤ j → nBoxEig L (eN_idx i) ≤ nBoxEig L (eN_idx j))
    [NeZero (Fintype.card (Rect L))] :
    eN_idx 0 = (fun _ => ⟨0, hL_pos _⟩) := by
  have h0le : nBoxEig L (eN_idx 0) ≤ nBoxEig L (fun _ => ⟨0, hL_pos _⟩) :=
    (heN_mono 0 _ (Fin.zero_le (eN_idx.symm (fun _ => ⟨0, hL_pos _⟩)))).trans_eq
      (congrArg (nBoxEig L) (eN_idx.apply_symm_apply _))
  have h0z : nBoxEig L (fun _ => ⟨0, hL_pos _⟩) = 0 := by simp [nBoxEig, nEig, nAngle]
  rw [h0z] at h0le
  have hze := le_antisymm h0le (nBoxEig_nonneg L (eN_idx 0))
  funext i; apply Fin.ext
  have hi : nEig (L i) (eN_idx 0 i) = 0 := by
    have h1 := Finset.single_le_sum (f := fun j => nEig (L j) (eN_idx 0 j))
      (fun j _ => nEig_nonneg _ _) (Finset.mem_univ i)
    exact le_antisymm (h1.trans_eq hze) (nEig_nonneg _ _)
  let θ := nAngle (L i) (eN_idx 0 i)
  have hLip : (0 : ℝ) < L i := by exact_mod_cast hL_pos i
  have hθ0 : 0 ≤ θ := by dsimp [θ, nAngle]; positivity
  have hθpi : θ ≤ Real.pi := by
    dsimp [θ, nAngle]
    have hlt : ((eN_idx 0 i).val : ℝ) ≤ L i := by exact_mod_cast (eN_idx 0 i).isLt.le
    exact (div_le_iff₀ hLip).mpr (by linarith only [mul_le_mul_of_nonneg_right hlt Real.pi_pos.le])
  have ha : θ = 0 := by
    have hcos := one_sub_cos_ge_sq_div_pi hθ0 hθpi
    have hsq : (θ / Real.pi) ^ 2 ≤ 0 := by
      change 2 * (θ / Real.pi) ^ 2 ≤ nEig (L i) (eN_idx 0 i) at hcos
      linarith only [hcos, hi]
    have h0' : θ / Real.pi = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    exact (div_eq_zero_iff.mp h0').resolve_right Real.pi_pos.ne'
  have hv : ((eN_idx 0 i).val : ℝ) = 0 := by
    have := (div_eq_zero_iff.mp ha).resolve_right hLip.ne'
    exact (mul_eq_zero.mp this).resolve_right Real.pi_pos.ne'
  exact_mod_cast hv

private lemma box_res_finish {L : Fin 3 → ℕ} {P Meff : ℕ}
    {βl F δ G ε Chalf ξ : ℝ}
    (hL_pos : ∀ i, 1 ≤ L i) (h2P_le_V : 2 * P ≤ V (rectBox L))
    (hβl : 0 < βl) (hF : 0 < F) (hδ : 0 < δ) (hδ8 : δ < 1 / 8) (hG : 1 ≤ G)
    (hε : 0 < ε) (hξ_def : ξ = ε / (2 * Real.exp Chalf)) (hξ : 0 < ξ)
    (hCh_box : Real.log (topZ (rectBox L) (δ * βl / 2) 0) ≤ Chalf)
    (Ktop : X (rectBox L) → X (rectBox L) → ℝ)
    (eBB : Rect L → ℝ)
    (hlow_sum : ∑ p ∈ Finset.range (P + 1),
        ∑ k ∈ lowWords L Meff p, Real.exp (-βl * ∑ r, eBB (k r)) * symWeight k ≤
      Real.exp (neumannLog 0 ((1 - 2 * δ) * (1 - δ)) F + 1152 / (G ^ 2 * δ * Real.sqrt δ) * F ^ 3))
    (htail_bd : ∑ p ∈ (Finset.range (V (rectBox L) / 2 + 1)).filter (P < ·), kerSpTrace (rectBox L) Ktop p ≤
      ξ * topZ (rectBox L) (δ * βl) 0)
    (hsec_bd : ∀ p ≤ P,
      kerSpTrace (rectBox L) Ktop p ≤
        (∑ k ∈ lowWords L Meff p, Real.exp (-βl * ∑ r, eBB (k r)) * symWeight k) +
        ξ * W (rectBox L) (δ * βl) p) :
    Real.log (topZMat (rectBox L) Ktop 0) ≤
    neumannLog 0 ((1 - 2 * δ) * (1 - δ)) F + 1152 / (G ^ 2 * δ * Real.sqrt δ) * F ^ 3 + ε := by
  have htot : topZMat (rectBox L) Ktop 0 ≤
      Real.exp (neumannLog 0 ((1 - 2 * δ) * (1 - δ)) F + 1152 / (G ^ 2 * δ * Real.sqrt δ) * F ^ 3) +
      (ξ + ξ) * topZ (rectBox L) (δ * βl) 0 := by
    have hs : (Finset.range (V (rectBox L) / 2 + 1)).filter (fun i => ¬ P < i) = Finset.range (P + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hlow_tot : ∑ p ∈ Finset.range (P + 1), kerSpTrace (rectBox L) Ktop p ≤
        Real.exp (neumannLog 0 ((1 - 2 * δ) * (1 - δ)) F + 1152 / (G ^ 2 * δ * Real.sqrt δ) * F ^ 3) +
        ξ * topZ (rectBox L) (δ * βl) 0 := by
      have hm : ∑ p ∈ Finset.range (P + 1), W (rectBox L) (δ * βl) p ≤ topZ (rectBox L) (δ * βl) 0 := by
        unfold topZ; simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun p hp _ =>
          (W_pos (by have := Finset.mem_range.mp hp; omega) _).le
      refine (Finset.sum_le_sum fun p hp => hsec_bd p (by have := Finset.mem_range.mp hp; omega)).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h2 := mul_le_mul_of_nonneg_left hm hξ.le
      linarith only [hlow_sum, h2]
    unfold topZMat; simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
    rw [← Finset.sum_filter_add_sum_filter_not _ (P < ·), hs]
    linarith only [htail_bd, hlow_tot]
  have hCh' : Real.log (topZ (rectBox L) (δ * βl) 0) ≤ Chalf := by
    refine (Real.log_le_log (topZ_pos _ _ _) ?_).trans hCh_box
    unfold topZ; refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h2p : 2 * p ≤ V (rectBox L) := by have := Finset.mem_range.mp hp; omega
    rw [W_eq_sum_kEval _ _ h2p, W_eq_sum_kEval _ _ h2p]
    refine Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr ?_
    have hk_nn := kEval_nonneg (rectBox L) p i
    have hdb : 0 ≤ δ * βl * kEval (rectBox L) p i := mul_nonneg (mul_pos hδ hβl).le hk_nn
    linarith only [hdb]
  rw [hξ_def] at htot
  exact log_upper_finish (topZMat_pos _ _ _) (topZ_pos _ _ _)
    (add_nonneg (by
      unfold neumannLog
      exact tsum_nonneg fun n => modeLog_nonneg false le_rfl
        (show 0 < (1 - 2 * δ) * (1 - δ) from
          mul_pos (show 0 < 1 - 2 * δ by linarith only [hδ8]) (show 0 < 1 - δ by linarith only [hδ8])) hF n)
      (mul_nonneg (div_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg (sq_nonneg G) hδ.le) (Real.sqrt_nonneg δ))) (pow_nonneg hF.le 3)))
    hε hCh' htot

/-- Extracted single-box `L` bound for `single_box_res_upper` (fresh heartbeat budget!). -/
private lemma single_box_res_upper_at {m l0 n : ℕ → ℕ} {β : ℕ → ℝ}
    {F δ α G ε Chalf ξ K1 Λ K0 Cinf Clip Rbox : ℝ} {P Ns Meff l : ℕ} {L : Fin 3 → ℕ}
    (hF : 0 < F) (hδ : 0 < δ) (hδ8 : δ < 1 / 8)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hα_le : α * (1 + δ / 2) ≤ 1 - 3 * δ) (hG : 1 ≤ G) (hε : 0 < ε)
    (h1d : 0 < 1 - 2 * δ) (h1d' : 0 < 1 - δ) (hξ_def : ξ = ε / (2 * Real.exp Chalf)) (hξ : 0 < ξ)
    (hP_tail : Real.exp (-(δ / (96 * F ^ 2)) * (P : ℝ)) ≤ ξ)
    (hNs1 : 1 ≤ Ns)
    (hNs_ov : 2 * (P : ℝ) * (60 * Real.pi * (Ns : ℝ) + 3) ^ 3 * (48 / (K1 * G ^ 2)) ^ 2 ≤ ξ / 4)
    (hNs_en : 24 * (P : ℝ) * F ^ 2 / (δ * (Ns : ℝ) ^ 2) ≤ ξ / 4)
    (hK1_def : K1 = 3456 * Real.pi ^ 2 * (Ns : ℝ) ^ 2 / F ^ 2) (hK1_pos : 0 < K1)
    (hΛ_def : Λ = 6 * Real.pi ^ 2 * K1 / δ)
    (hMeff : Meff = Nat.floor (Real.sqrt (K1 * F ^ 2 / δ)) + 1)
    (hK0_def : K0 = 24 / (G ^ 2 * δ))
    (hCinf_def : Cinf = Real.sqrt (1 + (3 / 2) * ((Λ * Real.sqrt (Λ / δ) + 72 * (4 * F) + 24 * Real.sqrt (Λ / δ)) / (1 - δ)) ^ 2) *
      Real.sqrt (1 + 48 / (1 / (2 * F ^ 2)) ^ 3))
    (hClip_def : Clip = Real.pi * Real.sqrt (1 + (3 / 2) * ((Λ * Real.sqrt (Λ / δ) + 72 * (4 * F) + 24 * Real.sqrt (Λ / δ)) / (1 - δ)) ^ 2) *
      Real.sqrt (24 / (1 / (2 * F ^ 2)) ^ 3))
    (hCinf_ge1 : 1 ≤ Cinf) (hClip_nn : 0 ≤ Clip)
    (hRbox_def : Rbox = ξ / (4 * ((Meff : ℝ) ^ 3) ^ P)) (hRbox_pos : 0 < Rbox)
    (hβl : 0 < β l)
    (hl0l : 1 ≤ l0 l ∧ 2 * l0 l < l + 3 ∧ Real.sqrt (β l) ≤ (l0 l : ℝ) * (4 * F))
    (hnl : 1 ≤ n l ∧ 2 * n l + l0 l < l + 3 ∧ G ^ 2 * β l ≤ 4 * stepVar (n l))
    (hfitl : m l + 1 + (2 * n l + l0 l) < l + 3)
    (hκl : 12 * ((l0 l : ℝ) / (n l : ℝ)) + 9 * ((l0 l : ℝ) / (n l : ℝ)) ^ 2 ≤ δ / 2)
    (hChl : ∀ L : Fin 3 → ℕ, (∀ i, m l ≤ L i) → (∀ i, L i ≤ m l + 1) → Real.log (topZ (rectBox L) (δ * β l / 2) 0) ≤ Chalf)
    (hcostl : ∀ L : Fin 3 → ℕ, (∀ i, L i ≤ m l + 1) → UpperCost L Meff ((1 - 2 * δ) * β l) ((1 - 2 * δ) * (1 - δ)) F)
    (hsl : let s := Nat.floor (F / (2 * (Ns : ℝ)) * Real.sqrt (β l));
      1 ≤ s ∧ (s : ℝ) ≤ F / (2 * (Ns : ℝ)) * Real.sqrt (β l) ∧
      F / (3 * (Ns : ℝ)) * Real.sqrt (β l) ≤ (s : ℝ) ∧ s ≤ m l ∧ 24 * (P : ℝ) ^ 3 / (s : ℝ) ≤ ξ / 4)
    (hRl : 2 * (β l) ^ 2 * (P : ℝ) ^ 4 *
      (3 * 1 * (Clip / (F / 2 * Real.sqrt (β l))) ^ 2 +
        (12 / (G ^ 2 * β l)) * (12 / (G ^ 2 * β l * (l0 l : ℝ) ^ 3)) * (2 * Cinf) ^ 2) *
      (8 * Cinf ^ 2) ^ P ≤ (F / 2 * Real.sqrt (β l)) ^ 3 * Rbox ^ 2)
    (hrl : F / 2 < (m l : ℝ) / Real.sqrt (β l) ∧ (m l : ℝ) / Real.sqrt (β l) < 3 / 2 * F)
    (h1l : (1 : ℝ) ≤ F / 2 * Real.sqrt (β l) ∧ (m l : ℝ) + 1 ≤ 2 * F * Real.sqrt (β l) ∧
      2 * P ≤ m l ∧ 2 * m l + 1 ≤ 3 * m l ∧ (l + 3 : ℝ) ≥ (m l : ℝ) + 1)
    (hm1l : 1 ≤ m l)
    (hL : ∀ i, m l ≤ L i ∧ L i ≤ m l + 1) :
    Real.log (topZMat (rectBox L)
      (fun x y => (1 - δ) * β l * symBoardKernel (rectBox L) x y -
        α * β l * vBoxKernel l (l0 l) (n l) L x y) 0) ≤
    neumannLog 0 ((1 - 2 * δ) * (1 - δ)) F + 1152 / (G ^ 2 * δ * Real.sqrt δ) * F ^ 3 + ε := by
  have hL_pos : ∀ i, 1 ≤ L i := fun i => hm1l.trans (hL i).1
  have hL_hi : ∀ i, L i ≤ l + 3 := fun i => by have := hL i; have := hnl.2.1; omega
  have hL_fit : ∀ i, L i + (2 * n l + l0 l) < l + 3 := fun i => by have := (hL i).2; omega
  have hLF : ∀ i, (L i : ℝ) ≤ 2 * F * Real.sqrt (β l) := fun i => by
    have : (L i : ℝ) ≤ (m l : ℝ) + 1 := by exact_mod_cast (hL i).2
    linarith only [this, h1l.2.1]
  have hL_lo : ∀ i, F / 2 * Real.sqrt (β l) ≤ (L i : ℝ) := fun i => by
    have hlo : F / 2 * Real.sqrt (β l) < (m l : ℝ) := (lt_div_iff₀ (Real.sqrt_pos.mpr hβl)).mp hrl.1
    exact hlo.le.trans (by exact_mod_cast (hL i).1)
  have hV_quad_p : ∀ (p : ℕ) (v : HSec (rectBox L) p → ℝ),
      dotProduct v (opMat (rectBox L) (vBoxKernel l (l0 l) (n l) L) p *ᵥ v) ≤
      (1 + δ / 2) * dotProduct v (HMat (rectBox L) p *ᵥ v) := fun p v => by
    have h1 := vBoxKernel_quad_le_HMat hl0l.1 hnl.1 L hL_fit v
    have hHnn : 0 ≤ dotProduct v (HMat (rectBox L) p *ᵥ v) := by
      rw [quad_HMat]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hκl]) hHnn)
  have hres_lb_p : ∀ (p : ℕ) (v : HSec (rectBox L) p → ℝ),
      2 * δ * dotProduct v (HMat (rectBox L) p *ᵥ v) ≤
      dotProduct v (opMat (rectBox L) (resBoxK l (l0 l) (n l) L δ α) p *ᵥ v) := fun p v => by
    have hdecomp : opMat (rectBox L) (resBoxK l (l0 l) (n l) L δ α) p =
        (1 - δ) • HMat (rectBox L) p - α • opMat (rectBox L) (vBoxKernel l (l0 l) (n l) L) p := by
      change opMat (rectBox L) (fun x y : X (rectBox L) => (1 - δ) * rectKernel L x y - α * vBoxKernel l (l0 l) (n l) L x y) p = _
      rw [opMat_sub, opMat_smul (rectBox L) (1 - δ) (rectKernel L) p,
        opMat_smul (rectBox L) α (vBoxKernel l (l0 l) (n l) L) p, opMat_rectKernel_eq_HMat]
    rw [hdecomp, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hHnn : 0 ≤ dotProduct v (HMat (rectBox L) p *ᵥ v) := by
      rw [quad_HMat]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hV := mul_le_mul_of_nonneg_left (hV_quad_p p v) hα0
    nlinarith only [hV, mul_le_mul_of_nonneg_right hα_le hHnn]
  have hB_box : ∀ f : Rect L → ℝ,
      2 * δ * ∑ x : Rect L, f x * (∑ y : Rect L, rectLap false L x y * f y) ≤
      (1 - δ) * ∑ x : Rect L, f x * (∑ y : Rect L, rectLap false L x y * f y) -
        α * ∑ x : Rect L, f x * (∑ y : Rect L, kernelLap (vBoxKernel l (l0 l) (n l) L) x y * f y) := by
    intro f
    have hqH := rectLap_quad_eq_opMat_one L (rectKernel L) (rectKernel_symm L) f
    have hqV := rectLap_quad_eq_opMat_one L (vBoxKernel l (l0 l) (n l) L) (vBoxKernel_symm hnl.1 L) f
    have hlap : ∀ x y, kernelLap (rectKernel L) x y = rectLap false L x y :=
      fun x y => congrFun (congrFun (rectKernel_lap L) x) y
    simp_rw [hlap] at hqH
    rw [hqH, hqV, opMat_rectKernel_eq_HMat]
    let v : HSec (rectBox L) 1 → ℝ := fun A => ∑ x ∈ A.1, f x
    have hHnn : 0 ≤ dotProduct v (HMat (rectBox L) 1 *ᵥ v) := by
      rw [quad_HMat]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hV := mul_le_mul_of_nonneg_left (hV_quad_p 1 v) hα0
    nlinarith only [hV, mul_le_mul_of_nonneg_right hα_le hHnn]
  have hCh_box := hChl L (fun i => (hL i).1) (fun i => (hL i).2)
  have hcost_box := hcostl L (fun i => (hL i).2)
  obtain ⟨φ, eB, eN_idx, hφ0, heB0, heB_mono, heB_nn, heN_mono, hφ_on, hφ_eig, hweyl1, hweyl2, hweyl_hi⟩ :=
    box_1p_eigenbasis hl0l.1 hnl.1 L hL_pos hL_hi hβl hδ hδ8 hα0 hα1 (by linarith) hnl.2.2 hB_box
  have : NeZero (Fintype.card (Rect L)) :=
    ⟨(Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hL_pos _⟩⟩).ne'⟩
  -- Reindex `(φ, eB)` by `Rect L` via `eN_idx.symm` so `φB 0 = const` and `nBoxEig` aligns!
  let φB : Rect L → Rect L → ℝ := fun j x => φ (eN_idx.symm j) x
  let eBB : Rect L → ℝ := fun j => eB (eN_idx.symm j)
  have h0_eq : eN_idx 0 = (fun _ => ⟨0, hL_pos _⟩) := box_res_zero_eig hL_pos eN_idx heN_mono
  have hφB_zero : ∀ j : Rect L, (∀ i, (j i).val = 0) → ∀ x, φB j x = φB j j := fun j hj x => by
    have hj0 : j = eN_idx 0 := by rw [h0_eq]; funext i; exact Fin.ext (hj i)
    dsimp [φB]; rw [hj0, Equiv.symm_apply_apply]
    change φ ⟨0, _⟩ x = φ ⟨0, _⟩ (eN_idx 0)
    rw [hφ0 x, hφ0 (eN_idx 0)]
  have hφB_on : ∀ i j, ∑ x, φB i x * φB j x = if i = j then 1 else 0 := fun i j => by
    dsimp [φB]; rw [hφ_on]; by_cases h : i = j
    · subst h; simp
    · simp [h, eN_idx.symm.injective.ne h]
  have hφB_eig : ∀ j x, ∑ y, kernelLap (resBoxK l (l0 l) (n l) L δ α) x y * φB j y = eBB j * φB j x :=
    fun j x => hφ_eig (eN_idx.symm j) x
  have hweyl1B : ∀ j, 2 * δ * nBoxEig L j ≤ eBB j := fun j => by
    simpa [eBB] using hweyl1 (eN_idx.symm j)
  have hweyl2B : ∀ j, (1 - δ) * nBoxEig L j - 24 / (G ^ 2 * β l) ≤ eBB j := fun j => by
    simpa [eBB] using hweyl2 (eN_idx.symm j)
  have hweyl_hiB : ∀ j, eBB j ≤ (1 - δ) * nBoxEig L j := fun j => by
    simpa [eBB] using hweyl_hi (eN_idx.symm j)
  have heBB_nn : ∀ j, 0 ≤ eBB j := fun j => heB_nn (eN_idx.symm j)
  -- `KH`, `KV`, `resBoxK` operator bounds!
  let KH : Rect L → Rect L → ℝ := fun x y => (1 - δ) * rectKernel L x y
  let KV : Rect L → Rect L → ℝ := fun x y => α * vBoxKernel l (l0 l) (n l) L x y
  have hsH : ∀ a b, KH a b = KH b a := fun a b => by dsimp [KH]; rw [rectKernel_symm]
  have hsV : ∀ a b, KV a b = KV b a := fun a b => by dsimp [KV]; rw [vBoxKernel_symm hnl.1]
  have hkH : ∀ a b, 0 ≤ KH a b := fun a b => mul_nonneg (by linarith) (rectKernel_nonneg L a b)
  have hkH' : ∀ a b, KH a b ≤ 1 := fun a b => (mul_le_of_le_one_left (rectKernel_nonneg L a b) (by linarith)).trans (rectKernel_le L a b)
  have hrowH : ∀ a, ∑ b, KH a b ≤ 3 := fun a => by
    dsimp [KH]; rw [← Finset.mul_sum]; exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => rectKernel_nonneg L a _) (by linarith)).trans (rectKernel_row_le L a)
  have hdiagH : ∀ a, KH a a = 0 := fun a => by dsimp [KH]; rw [rectKernel_diag, mul_zero]
  have hkV : ∀ a b, 0 ≤ KV a b := fun a b => mul_nonneg hα0 (vBoxKernel_nonneg l (l0 l) (n l) L a b)
  have hsp_pos : 0 < stepVar (n l) := by nlinarith only [hnl.2.2, show 1 ≤ G ^ 2 by nlinarith only [hG], hβl]
  have hdV_bd : ∀ a, ∑ b, KV a b ≤ 12 / (G ^ 2 * β l) := fun a => by
    dsimp [KV]; rw [← Finset.mul_sum]
    refine (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => vBoxKernel_nonneg _ _ _ _ _ _) hα1).trans ?_
    refine (vBoxKernel_row_sum_le hl0l.1 hnl.1 L hL_hi a).trans ?_
    rw [div_le_div_iff₀ hsp_pos (by positivity)]; linarith only [hnl.2.2]
  have hMKV_bd : ∀ a b, KV a b ≤ 12 / (G ^ 2 * β l * (l0 l : ℝ) ^ 3) := fun a b => by
    dsimp [KV]; refine (mul_le_of_le_one_left (vBoxKernel_nonneg _ _ _ _ _ _) hα1).trans ?_
    refine (vBoxKernel_le hl0l.1 (by omega) hnl.1 L a b).trans ?_
    have hl0p : (0 : ℝ) < l0 l := by exact_mod_cast hl0l.1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hnl.2.2 (show 0 ≤ (l0 l : ℝ) ^ 3 by positivity)
    linarith only [this]
  have hdiagV : ∀ a, KV a a = 0 := fun a => by
    have hl0_le_n : l0 l ≤ n l := by
      have hnp : (0 : ℝ) < n l := by exact_mod_cast hnl.1
      have h1 : 12 * ((l0 l : ℝ) / (n l : ℝ)) ≤ 1 / 16 := by
        have := sq_nonneg ((l0 l : ℝ) / (n l : ℝ)); linarith only [hκl, hδ8, this]
      have h2 : (l0 l : ℝ) ≤ (n l : ℝ) := by
        have := (div_le_iff₀ hnp).mp (show (l0 l : ℝ) / (n l : ℝ) ≤ 1 by linarith only [h1]); linarith only [this]
      exact_mod_cast h2
    dsimp [KV]; rw [vBoxKernel_diag hnl.1 hl0_le_n hnl.2.1, mul_zero]
  let Ktop := fun x y => (1 - δ) * β l * symBoardKernel (rectBox L) x y - α * β l * vBoxKernel l (l0 l) (n l) L x y
  let Khalf := fun x y => (β l / 2) * resBoxK l (l0 l) (n l) L δ α x y
  have htop_eq : ∀ p, opMat (rectBox L) Ktop p = opMat (rectBox L) (fun x y => β l * resBoxK l (l0 l) (n l) L δ α x y) p :=
    fun p => (opMat_resBoxK_eq l (l0 l) (n l) p L (β l) δ α).symm
  have hhalf_le : ∀ p, 2 * p ≤ V (rectBox L) → kerSpTrace (rectBox L) Khalf p ≤ W (rectBox L) (δ * β l) p := fun p h2p => by
    rw [← kerSpTrace_scale_HMat (rectBox L) p h2p (δ * β l)]
    refine kerSpTrace_mono fun v _ => ?_
    have h1 : opMat (rectBox L) Khalf p = (β l / 2) • opMat (rectBox L) (resBoxK l (l0 l) (n l) L δ α) p :=
      opMat_smul _ _ _ _
    have h2 : opMat (rectBox L) (fun x y => δ * β l * boardKernel (rectBox L) x y) p = (δ * β l) • HMat (rectBox L) p := by
      rw [opMat_smul, opMat_boardKernel]
    rw [h1, h2, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hres := hres_lb_p p v
    nlinarith only [hres, hβl]
  -- Tail `P < p ≤ V / 2` bound via `kerSpTrace_add_const` + `rect_compare` + `hP_tail`!
  have hV_ge_m : m l ≤ V (rectBox L) := by
    have h1 := lattice_volume_ge (fun i => (hL i).1)
    have h2 : m l ≤ m l ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) (m l)
    exact h2.trans (h1.trans_eq (card_X (rectBox L)))
  have h2P_le_V : 2 * P ≤ V (rectBox L) := h1l.2.2.1.trans hV_ge_m
  have htail_bd : ∑ p ∈ (Finset.range (V (rectBox L) / 2 + 1)).filter (P < ·), kerSpTrace (rectBox L) Ktop p ≤
      ξ * topZ (rectBox L) (δ * β l) 0 :=
    box_res_tail_bd hF hδ hβl hξ hP_tail hLF hL_pos hres_lb_p Ktop Khalf htop_eq rfl hhalf_le
  -- Low sectors `p ≤ P` via `trace_upper_modes` + `tensor_overlap_coord` + `res_scaled_residual`!
  let s : ℕ := Nat.floor (F / (2 * (Ns : ℝ)) * Real.sqrt (β l))
  have hs1 : 1 ≤ s := hsl.1
  have hs_le : (s : ℝ) ≤ F / (2 * (Ns : ℝ)) * Real.sqrt (β l) := hsl.2.1
  have hs_lo : F / (3 * (Ns : ℝ)) * Real.sqrt (β l) ≤ (s : ℝ) := hsl.2.2.1
  have hs_m : s ≤ m l := hsl.2.2.2.1
  have hs_D : 24 * (P : ℝ) ^ 3 / (s : ℝ) ≤ ξ / 4 := hsl.2.2.2.2
  have h1p_bd : ∀ (j : Rect L), β l * eBB j ≤ Λ →
      (∀ x : Rect L, |φB j x| ≤ Cinf * Real.sqrt (8 / (Fintype.card (Rect L) : ℝ))) ∧
      (∀ x y : Rect L, (∃ i : Fin 3, Function.update x i (y i) = y ∧ ((x i).val + 1 = (y i).val ∨ (y i).val + 1 = (x i).val)) →
        |φB j x - φB j y| ≤ Clip / (Finset.inf' Finset.univ Finset.univ_nonempty (fun i => (L i : ℝ))) *
          Real.sqrt (8 / (Fintype.card (Rect L) : ℝ))) := fun j hμ => by
    have hV_op_1 : ∀ f : Rect L → ℝ,
        ∑ x : Rect L, f x * (∑ y : Rect L, kernelLap (vBoxKernel l (l0 l) (n l) L) x y * f y) ≤
        (1 + δ / 2) * ∑ x : Rect L, f x * (∑ y : Rect L, rectLap false L x y * f y) := fun f => by
      have hqH := rectLap_quad_eq_opMat_one L (rectKernel L) (rectKernel_symm L) f
      have hqV := rectLap_quad_eq_opMat_one L (vBoxKernel l (l0 l) (n l) L) (vBoxKernel_symm hnl.1 L) f
      simp_rw [rectKernel_lap L] at hqH
      rw [hqH, hqV, opMat_rectKernel_eq_HMat]
      exact hV_quad_p 1 _
    have hnorm_j : ∑ x : Rect L, φB j x ^ 2 = 1 := by
      have := hφB_on j j; rw [ite_eq_left rfl] at this
      simpa only [sq] using this
    have heig_j : ∀ x : Rect L,
        (1 - δ) * (∑ y : Rect L, rectLap false L x y * φB j y) -
          α * (∑ y : Rect L, kernelLap (vBoxKernel l (l0 l) (n l) L) x y * φB j y) = eBB j * φB j x := fun x => by
      have h := hφB_eig j x
      simp_rw [kernelLap_resBoxK, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at h
      linarith only [h]
    have hres := eigen_linf_and_lip hl0l.1 (by omega) hnl.1 L hL_pos hL_hi hβl hδ hδ8 hα0 hα1
      (by rw [hΛ_def]; positivity) hF hLF hV_op_1 hB_box
      (le_trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hG (n := 2)) hβl.le) hnl.2.2)
      hl0l.2.2 (φB j) (eBB j) hnorm_j heig_j hμ
    refine ⟨fun x => ?_, fun x y hxy => ?_⟩
    · rw [hCinf_def]; exact hres.1 x
    · rw [hClip_def]; exact hres.2 x y hxy
  have hsec_bd : ∀ p ≤ P,
      kerSpTrace (rectBox L) Ktop p ≤
        (∑ k ∈ lowWords L Meff p, Real.exp (-β l * ∑ r, eBB (k r)) * symWeight k) +
        ξ * W (rectBox L) (δ * β l) p := fun p hp => by
    cases p with
    | zero => exact box_res_zero_sector (δ := δ) hL_pos hξ eBB Ktop
    | succ q =>
      have hSR_eq : ((Meff : ℝ) ^ 3) ^ P * Rbox = ξ / 4 := by
        have hMne : (Meff : ℝ) ≠ 0 := by rw [hMeff]; positivity
        rw [hRbox_def]; field_simp [hMne]
      exact box_res_sector_succ hF hδ hδ8 hα0 hα1 hβl hG hCinf_ge1 hClip_nn hξ
        hl0l.1 hnl.1 hNs1 hs1 hnl.2.2 hL_pos hL_hi hLF hL_lo hs_le hs_lo
        (fun j => hs_m.trans (hL j).1) hs_D hK1_def hK1_pos hMeff hΛ_def hNs_ov hNs_en hRbox_pos hSR_eq hRl
        (by omega) hp (by have := h2P_le_V; omega) (Nat.succ_pos q)
        φB eBB eN_idx hφB_zero hφB_on hφB_eig hweyl1B hweyl_hiB h1p_bd
        KH KV (fun _ _ => rfl) (fun _ _ => rfl) hsH hsV hkH hkH' hrowH hdiagH hkV hdV_bd hMKV_bd hdiagV
        Ktop Khalf (htop_eq (q + 1)) rfl (hres_lb_p (q + 1)) (hhalf_le (q + 1) (by have := h2P_le_V; omega))
  -- Combine `p ≤ P` and `P < p ≤ V / 2` and apply `bose_low_tail_le` + `hcost_box` + `log_upper_finish`!
  have hlow_sum : ∑ p ∈ Finset.range (P + 1),
        ∑ k ∈ lowWords L Meff p, Real.exp (-β l * ∑ r, eBB (k r)) * symWeight k ≤
      Real.exp (neumannLog 0 ((1 - 2 * δ) * (1 - δ)) F + 1152 / (G ^ 2 * δ * Real.sqrt δ) * F ^ 3) :=
    box_res_low_sum hL_pos hLF hβl hF hδ hδ8 hG hK0_def eBB hweyl1B hweyl2B hcost_box
  exact box_res_finish hL_pos h2P_le_V hβl hF hδ hδ8 hG hε hξ_def hξ hCh_box Ktop eBB hlow_sum htail_bd hsec_bd

/-- Single-box residual upper bound via `trace_upper_modes` + `overlap_high_low_le` + `bose_low_tail_le`! -/
theorem single_box_res_upper {m : ℕ → ℕ} {l0 n : ℕ → ℕ} {β : ℕ → ℝ}
    {F δ α G ε : ℝ}
    (hm : Tendsto m atTop atTop)
    (hβ : ∀ l, 0 < β l) (hβ_top : Tendsto β atTop atTop)
    (hr : Tendsto (fun l => (m l : ℝ) / Real.sqrt (β l)) atTop (𝓝 F))
    (hl0 : ∀ᶠ l in atTop, 1 ≤ l0 l ∧ 2 * l0 l < l + 3 ∧ Real.sqrt (β l) ≤ (l0 l : ℝ) * (4 * F))
    (hl0_top : Tendsto (fun l => (l0 l : ℝ)) atTop atTop)
    (hn : ∀ᶠ l in atTop, 1 ≤ n l ∧ 2 * n l + l0 l < l + 3 ∧ G ^ 2 * β l ≤ 4 * stepVar (n l))
    (hfit : ∀ᶠ l in atTop, m l + 1 + (2 * n l + l0 l) < l + 3)
    (hκ_le : ∀ᶠ l in atTop, 12 * ((l0 l : ℝ) / (n l : ℝ)) + 9 * ((l0 l : ℝ) / (n l : ℝ)) ^ 2 ≤ δ / 2)
    (hF : 0 < F) (hδ : 0 < δ) (hδ8 : δ < 1 / 8)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hα_le : α * (1 + δ / 2) ≤ 1 - 3 * δ) (hG : 1 ≤ G) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ (L : Fin 3 → ℕ), (∀ i, m l ≤ L i ∧ L i ≤ m l + 1) →
      Real.log (topZMat (rectBox L)
        (fun x y => (1 - δ) * β l * symBoardKernel (rectBox L) x y -
          α * β l * vBoxKernel l (l0 l) (n l) L x y) 0) ≤
      neumannLog 0 ((1 - 2 * δ) * (1 - δ)) F + 1152 / (G ^ 2 * δ * Real.sqrt δ) * F ^ 3 + ε := by
  have h1d : 0 < 1 - 2 * δ := by linarith
  have h1d' : 0 < 1 - δ := by linarith
  have hK0_pos : 0 < 24 / (G ^ 2 * δ) := by positivity
  -- Step 1: Uniform half-time bound `log (topZ (rectBox L) (δ * β l) 0) ≤ C_half`.
  obtain ⟨Chalf, hChalf⟩ := half_time hm hβ hβ_top hr hF hδ
  -- Step 2: Choose sector cutoff `P` and high-word cutoff `Ns` (hence `K1`, `Meff`, `Λ`) independently of `l`!
  let ξ : ℝ := ε / (2 * Real.exp Chalf)
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  obtain ⟨P, hP_tail⟩ := small_tail (show 0 < δ / (96 * F ^ 2) by positivity) hξ
  -- Pick `Ns` large enough so BOTH `2 * P * Lset_card(Ns) * (48 / (K1(Ns) * G^2))^2 ≤ ξ / 4`
  -- AND `24 * P * F^2 / (δ * Ns^2) ≤ ξ / 4`!
  have hNs_ex : ∃ Ns : ℕ, 1 ≤ Ns ∧
      let K1 : ℝ := 3456 * Real.pi ^ 2 * (Ns : ℝ) ^ 2 / F ^ 2
      2 * (P : ℝ) * (60 * Real.pi * (Ns : ℝ) + 3) ^ 3 * (48 / (K1 * G ^ 2)) ^ 2 ≤ ξ / 4 ∧
      24 * (P : ℝ) * F ^ 2 / (δ * (Ns : ℝ) ^ 2) ≤ ξ / 4 := by
    have hlim1 : Tendsto (fun Ns : ℕ =>
        2 * (P : ℝ) * (60 * Real.pi * (Ns : ℝ) + 3) ^ 3 *
          (48 / ((3456 * Real.pi ^ 2 * (Ns : ℝ) ^ 2 / F ^ 2) * G ^ 2)) ^ 2) atTop (𝓝 0) := by
      let A : ℝ := 2 * (P : ℝ) * (63 * Real.pi) ^ 3 * (48 * F ^ 2 / (3456 * Real.pi ^ 2 * G ^ 2)) ^ 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds (x := A).div_atTop tendsto_natCast_atTop_atTop)
        (Eventually.of_forall fun _ => by positivity) ?_
      filter_upwards [eventually_ge_atTop 1] with Ns hNs
      have hNsp : (0 : ℝ) < Ns := by exact_mod_cast hNs
      have hle : 60 * Real.pi * (Ns : ℝ) + 3 ≤ 63 * Real.pi * (Ns : ℝ) := by
        nlinarith [Real.pi_gt_three, show (1 : ℝ) ≤ Ns by exact_mod_cast hNs]
      calc _ ≤ 2 * (P : ℝ) * (63 * Real.pi * (Ns : ℝ)) ^ 3 *
                (48 / ((3456 * Real.pi ^ 2 * (Ns : ℝ) ^ 2 / F ^ 2) * G ^ 2)) ^ 2 := by gcongr
        _ = A / (Ns : ℝ) := by dsimp [A]; field_simp
    have hlim2 : Tendsto (fun Ns : ℕ => 24 * (P : ℝ) * F ^ 2 / (δ * (Ns : ℝ) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop |>.const_mul_atTop hδ)
    obtain ⟨Ns, h1, h2, h3⟩ := ((eventually_ge_atTop 1).and
      ((hlim1.eventually (gt_mem_nhds (by positivity : 0 < ξ / 4))).and
       (hlim2.eventually (gt_mem_nhds (by positivity : 0 < ξ / 4))))).exists
    exact ⟨Ns, h1, h2.le, h3.le⟩
  obtain ⟨Ns, hNs1, hNs_ov, hNs_en⟩ := hNs_ex
  let K1 : ℝ := 3456 * Real.pi ^ 2 * (Ns : ℝ) ^ 2 / F ^ 2
  have hK1_pos : 0 < K1 := by dsimp [K1]; positivity
  let Λ : ℝ := 6 * Real.pi ^ 2 * K1 / δ
  let Meff : ℕ := Nat.floor (Real.sqrt (K1 * F ^ 2 / δ)) + 1
  let K0 : ℝ := 24 / (G ^ 2 * δ)
  let C1 : ℝ := (Λ * Real.sqrt (Λ / δ) + 72 * (4 * F) + 24 * Real.sqrt (Λ / δ)) / (1 - δ)
  let C2 : ℝ := 1 + (3 / 2) * C1 ^ 2
  let cF : ℝ := 1 / (2 * F ^ 2)
  let Cinf : ℝ := Real.sqrt C2 * Real.sqrt (1 + 48 / cF ^ 3)
  let Clip : ℝ := Real.pi * Real.sqrt C2 * Real.sqrt (24 / cF ^ 3)
  have hCinf_ge1 : 1 ≤ Cinf := by
    have h1 : 1 ≤ C2 := by dsimp [C2]; linarith [sq_nonneg C1]
    have h2 : 1 ≤ 1 + 48 / cF ^ 3 := by
      have : 0 ≤ 48 / cF ^ 3 := by dsimp [cF]; positivity
      linarith
    have hs1 : 1 ≤ Real.sqrt C2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    have hs2 : 1 ≤ Real.sqrt (1 + 48 / cF ^ 3) := Real.one_le_sqrt.mpr h2
    exact one_le_mul_of_one_le_of_one_le hs1 hs2
  let Rbox : ℝ := ξ / (4 * ((Meff : ℝ) ^ 3) ^ P)
  have hRbox_pos : 0 < Rbox := by dsimp [Rbox]; positivity
  have hcost_ev := upper_cost_eventual hm hβ hβ_top hr hF h1d hδ Meff
  -- Step 3: Eventual size bounds (`s → ∞`, `R_H + R_V → 0`, `MKV ≤ 1`).
  have hs_ev : ∀ᶠ l in atTop,
      let s := Nat.floor (F / (2 * (Ns : ℝ)) * Real.sqrt (β l))
      1 ≤ s ∧ (s : ℝ) ≤ F / (2 * (Ns : ℝ)) * Real.sqrt (β l) ∧
      F / (3 * (Ns : ℝ)) * Real.sqrt (β l) ≤ (s : ℝ) ∧
      s ≤ m l ∧ 24 * (P : ℝ) ^ 3 / (s : ℝ) ≤ ξ / 4 := by
    have hfl_top : Tendsto (fun l => F / (2 * (Ns : ℝ)) * Real.sqrt (β l)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp hβ_top).const_mul_atTop (by positivity)
    have hrat := hr.eventually (lt_mem_nhds (show F / (2 * (Ns : ℝ)) < F by
      have : (2 : ℝ) ≤ 2 * (Ns : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * Ns)
      exact div_lt_self hF (by linarith)))
    filter_upwards [hfl_top.eventually_ge_atTop (max 6 (96 * (P : ℝ) ^ 3 / ξ + 1)), hrat] with l hbig hrm
    have hs_ge1 : (1 : ℝ) ≤ F / (2 * (Ns : ℝ)) * Real.sqrt (β l) - 1 := by linarith [le_max_left 6 (96 * (P : ℝ) ^ 3 / ξ + 1) |>.trans hbig]
    have hs_le := Nat.floor_le (by linarith : 0 ≤ F / (2 * (Ns : ℝ)) * Real.sqrt (β l))
    have hs_gt := Nat.sub_one_lt_floor (F / (2 * (Ns : ℝ)) * Real.sqrt (β l))
    have hs_lo : F / (3 * (Ns : ℝ)) * Real.sqrt (β l) ≤ (Nat.floor (F / (2 * (Ns : ℝ)) * Real.sqrt (β l)) : ℝ) := by
      have h1 : F / (3 * (Ns : ℝ)) * Real.sqrt (β l) = (2 / 3 : ℝ) * (F / (2 * (Ns : ℝ)) * Real.sqrt (β l)) := by field_simp
      linarith [le_max_left 6 (96 * (P : ℝ) ^ 3 / ξ + 1) |>.trans hbig]
    have hs_1 : 1 ≤ Nat.floor (F / (2 * (Ns : ℝ)) * Real.sqrt (β l)) :=
      Nat.le_floor (by linarith [le_max_left 6 (96 * (P : ℝ) ^ 3 / ξ + 1) |>.trans hbig])
    have hs_m : Nat.floor (F / (2 * (Ns : ℝ)) * Real.sqrt (β l)) ≤ m l := by
      have hml := (lt_div_iff₀ (Real.sqrt_pos.mpr (hβ l))).mp hrm
      exact_mod_cast (hs_le.trans hml.le : (_ : ℝ) ≤ (m l : ℝ))
    have hs_D : 24 * (P : ℝ) ^ 3 / (Nat.floor (F / (2 * (Ns : ℝ)) * Real.sqrt (β l)) : ℝ) ≤ ξ / 4 := by
      have hsp : (0 : ℝ) < Nat.floor (F / (2 * (Ns : ℝ)) * Real.sqrt (β l)) := by exact_mod_cast hs_1
      have hge := (le_max_right 6 (96 * (P : ℝ) ^ 3 / ξ + 1)).trans hbig
      rw [div_le_div_iff₀ hsp (by norm_num : (0 : ℝ) < 4)]
      have h1 : 96 * (P : ℝ) ^ 3 / ξ ≤ (Nat.floor (F / (2 * (Ns : ℝ)) * Real.sqrt (β l)) : ℝ) := by linarith
      rw [div_le_iff₀ hξ] at h1; linarith
    exact ⟨hs_1, hs_le, hs_lo, hs_m, hs_D⟩
  have hR_ev : ∀ᶠ l in atTop,
      2 * (β l) ^ 2 * (P : ℝ) ^ 4 *
        (3 * 1 * (Clip / (F / 2 * Real.sqrt (β l))) ^ 2 +
         (12 / (G ^ 2 * β l)) * (12 / (G ^ 2 * β l * (l0 l : ℝ) ^ 3)) * (2 * Cinf) ^ 2) *
        (8 * Cinf ^ 2) ^ P ≤ (F / 2 * Real.sqrt (β l)) ^ 3 * Rbox ^ 2 := by
    let CH : ℝ := 2 * (P : ℝ) ^ 4 * 3 * Clip ^ 2 / (F / 2) ^ 2 * (8 * Cinf ^ 2) ^ P
    let CVc : ℝ := 2 * (P : ℝ) ^ 4 * (144 / G ^ 4) * (2 * Cinf) ^ 2 * (8 * Cinf ^ 2) ^ P
    have h1 : Tendsto (fun l => CH / Real.sqrt (β l)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hβ_top)
    have h2 : Tendsto (fun l => CVc / ((F / 2) ^ 3 * (l0 l : ℝ) ^ 3 * β l * Real.sqrt (β l))) atTop (𝓝 0) := by
      have hden1 : Tendsto (fun l => (F / 2) ^ 3 * (l0 l : ℝ) ^ 3) atTop atTop :=
        ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hl0_top).const_mul_atTop (by positivity)
      have hden2 : Tendsto (fun l => β l * Real.sqrt (β l)) atTop atTop :=
        hβ_top.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp hβ_top)
      have hden : Tendsto (fun l => (F / 2) ^ 3 * (l0 l : ℝ) ^ 3 * β l * Real.sqrt (β l)) atTop atTop :=
        (hden1.atTop_mul_atTop₀ hden2).congr fun l => by ring
      exact tendsto_const_nhds.div_atTop hden
    filter_upwards [h1.eventually (gt_mem_nhds (by positivity : 0 < (F / 2) ^ 3 * Rbox ^ 2 / 2)),
      h2.eventually (gt_mem_nhds (by positivity : 0 < Rbox ^ 2 / 2)),
      hl0] with l h1l h2l hl0l
    have hβl := hβ l
    have hsq := Real.sq_sqrt hβl.le
    have hl0p : (0 : ℝ) < l0 l := by exact_mod_cast hl0l.1
    have hT1 : 2 * (β l) ^ 2 * (P : ℝ) ^ 4 * (3 * 1 * (Clip / (F / 2 * Real.sqrt (β l))) ^ 2) * (8 * Cinf ^ 2) ^ P ≤
        (F / 2 * Real.sqrt (β l)) ^ 3 * (Rbox ^ 2 / 2) := by
      have heq : 2 * (β l) ^ 2 * (P : ℝ) ^ 4 * (3 * 1 * (Clip / (F / 2 * Real.sqrt (β l))) ^ 2) * (8 * Cinf ^ 2) ^ P =
          (CH / Real.sqrt (β l)) * (Real.sqrt (β l)) ^ 3 := by
        have hβne : β l ≠ 0 := hβl.ne'
        have hsqne : Real.sqrt (β l) ≠ 0 := (Real.sqrt_pos.mpr hβl).ne'
        have hFne : F ≠ 0 := hF.ne'
        have hβ4 : (β l) ^ 2 = (Real.sqrt (β l)) ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
        dsimp [CH]; rw [div_pow, mul_pow (F / 2), hβ4]; field_simp [hβne, hsqne, hFne]
      rw [heq, mul_pow, mul_comm ((F / 2) ^ 3), mul_comm (CH / _), mul_assoc]
      have hle' : CH / Real.sqrt (β l) ≤ (F / 2) ^ 3 * (Rbox ^ 2 / 2) := by linarith only [h1l.le]
      exact mul_le_mul_of_nonneg_left hle' (pow_nonneg (Real.sqrt_nonneg (β l)) 3)
    have hT2 : 2 * (β l) ^ 2 * (P : ℝ) ^ 4 * ((12 / (G ^ 2 * β l)) * (12 / (G ^ 2 * β l * (l0 l : ℝ) ^ 3)) * (2 * Cinf) ^ 2) * (8 * Cinf ^ 2) ^ P ≤
        (F / 2 * Real.sqrt (β l)) ^ 3 * (Rbox ^ 2 / 2) := by
      have heq : 2 * (β l) ^ 2 * (P : ℝ) ^ 4 * ((12 / (G ^ 2 * β l)) * (12 / (G ^ 2 * β l * (l0 l : ℝ) ^ 3)) * (2 * Cinf) ^ 2) * (8 * Cinf ^ 2) ^ P =
          (CVc / ((F / 2) ^ 3 * (l0 l : ℝ) ^ 3 * β l * Real.sqrt (β l))) * (F / 2 * Real.sqrt (β l)) ^ 3 := by
        dsimp [CVc]; field_simp; rw [show Real.sqrt (β l) ^ 2 = β l from hsq]; ring
      rw [heq, mul_comm]
      exact mul_le_mul_of_nonneg_left h2l.le (by positivity)
    linarith only [hT1, hT2]
  have hr_win := hr.eventually (Ioo_mem_nhds (show F / 2 < F by linarith) (show F < 3 / 2 * F by linarith))
  have h1_ev : ∀ᶠ l in atTop, (1 : ℝ) ≤ F / 2 * Real.sqrt (β l) ∧ (m l : ℝ) + 1 ≤ 2 * F * Real.sqrt (β l) ∧
      2 * P ≤ m l ∧ 2 * (m l) + 1 ≤ 3 * m l ∧ (l + 3 : ℝ) ≥ (m l : ℝ) + 1 := by
    filter_upwards [hr_win, hβ_top.eventually_ge_atTop (max 1 (4 / F ^ 2)),
      hm.eventually (eventually_ge_atTop (max (2 * P) 1)), hfit] with l hrl hβb hmb hfitl
    have hsq := Real.sq_sqrt (hβ l).le
    have hF2 : F / 2 * Real.sqrt (β l) ≥ 1 := by
      have h1 : 4 / F ^ 2 ≤ β l := (le_max_right _ _).trans hβb
      have h2 : 4 ≤ F ^ 2 * β l := by rw [div_le_iff₀ (sq_pos_of_pos hF)] at h1; linarith
      have hsq2 : 1 ≤ (F / 2 * Real.sqrt (β l)) ^ 2 := by rw [mul_pow, hsq]; linarith
      nlinarith only [hF, Real.sqrt_nonneg (β l), hsq2, show 0 ≤ F / 2 * Real.sqrt (β l) by positivity]
    have hlo : F / 2 * Real.sqrt (β l) < (m l : ℝ) := (lt_div_iff₀ (Real.sqrt_pos.mpr (hβ l))).mp hrl.1
    have hhi : (m l : ℝ) < 3 / 2 * F * Real.sqrt (β l) := (div_lt_iff₀ (Real.sqrt_pos.mpr (hβ l))).mp hrl.2
    refine ⟨hF2, by linarith, (le_max_left _ _).trans hmb, by have := (le_max_right _ _).trans hmb; omega, ?_⟩
    have : m l + 1 ≤ l + 3 := by omega
    exact_mod_cast this
  -- Step 4: Assemble the bound on every box `L` with `m l ≤ L i ≤ m l + 1`!
  filter_upwards [hl0, hn, hfit, hκ_le, hChalf, hcost_ev, hs_ev, hR_ev, hr_win, h1_ev,
    hm.eventually (eventually_ge_atTop 1)] with l hl0l hnl hfitl hκl hChl hcostl hsl hRl hrl h1l hm1l
  intro L hL
  exact single_box_res_upper_at hF hδ hδ8 hα0 hα1 hα_le hG hε h1d h1d' rfl hξ hP_tail hNs1
    hNs_ov hNs_en rfl hK1_pos rfl rfl rfl rfl rfl hCinf_ge1 (mul_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) rfl hRbox_pos
    (hβ l) hl0l hnl hfitl hκl hChl hcostl hsl hRl hrl h1l hm1l hL


end SingleBoxResUpper

end FerroHelix
