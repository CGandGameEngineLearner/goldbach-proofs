import Conjectures.Goldbach.GouFunctionFieldGoldbach.PolynomialGoldbachR7Part05

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.PolynomialGoldbachR7Part06
section
section


open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial BigOperators
















































open Polynomial
open scoped BigOperators


namespace PolynomialGoldbach


noncomputable section


noncomputable local instance (pg : Prop) : Decidable pg := Classical.propDecidable pg
noncomputable local instance (Tg : Type*) : DecidableEq Tg := Classical.decEq Tg


variable {F : Type} [Field F] [Fintype F]








set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem monics_filter_dvd_sub_eq_image {j n : ℕ} {C N : Polynomial F}
    (hC : C ∈ monics F j) (hjn : j ≤ n) :
    (monics F n).filter (fun f => C ∣ N - f) =
      (monics F (n - j)).image (fun g => C * g + N %ₘ C) := by
  obtain ⟨hCm, hCd⟩ := (mem_monics C j).mp hC
  let r := N %ₘ C
  have hr_lt : r.degree < (n : WithBot ℕ) :=
    (degree_modByMonic_lt N hCm).trans_le (by
      rw [degree_eq_natDegree hCm.ne_zero, hCd]
      exact_mod_cast hjn)
  have hrc : C ∣ r - N := dvd_modByMonic_sub N C
  have hshift : ∀ f : Polynomial F, C ∣ N - f ↔ C ∣ f - r := by
    intro f
    constructor
    · intro h
      have h1 : C ∣ f - N := by
        simpa [neg_sub] using dvd_neg.mpr h
      simpa using dvd_sub h1 hrc
    · intro h
      have h1 : C ∣ f - N := by
        convert dvd_add h hrc using 1
        ring
      simpa [neg_sub] using dvd_neg.mpr h1
  ext f
  constructor
  · intro hf
    obtain ⟨hfM, hcong⟩ := Finset.mem_filter.mp hf
    obtain ⟨hfm, hfd⟩ := (mem_monics f n).mp hfM
    obtain ⟨g, hg⟩ := (hshift f).mp hcong
    have hfd' : f.degree = (n : WithBot ℕ) := by
      rw [degree_eq_natDegree hfm.ne_zero, hfd]
    have hlt : r.degree < f.degree := hfd' ▸ hr_lt
    have hgm : g.Monic := hCm.of_mul_monic_left (hg ▸ hfm.sub_of_left hlt)
    have hnat := natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt)
    rw [hg, natDegree_mul hCm.ne_zero hgm.ne_zero, hCd, hfd] at hnat
    refine Finset.mem_image.mpr ⟨g, (mem_monics g (n - j)).mpr ⟨hgm, by omega⟩, ?_⟩
    rw [← hg]
    abel
  · intro hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hgm, hgd⟩ := (mem_monics g (n - j)).mp hg
    have hm : (C * g).Monic := hCm.mul hgm
    have hdeg : (C * g).natDegree = n := by
      rw [natDegree_mul hCm.ne_zero hgm.ne_zero, hCd, hgd]
      omega
    have hlt : r.degree < (C * g).degree := by
      rwa [degree_eq_natDegree hm.ne_zero, hdeg]
    refine Finset.mem_filter.mpr ⟨(mem_monics _ n).mpr ⟨hm.add_of_left hlt, ?_⟩, (hshift _).mpr ?_⟩
    · exact (natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt)).trans hdeg
    · simp [r]





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def monicCongruenceEquiv {j n : ℕ} {C : Polynomial F} (N : Polynomial F)
    (hC : C ∈ monics F j) (hjn : j ≤ n) :
    {g // g ∈ monics F (n - j)} ≃ {f // f ∈ (monics F n).filter (fun f => C ∣ N - f)} where
  toFun g := ⟨C * g.1 + N %ₘ C, by
    rw [monics_filter_dvd_sub_eq_image hC hjn]
    exact Finset.mem_image_of_mem _ g.2⟩
  invFun f := ⟨f.1 /ₘ C, by
    have hCm : C.Monic := ((mem_monics C j).mp hC).1
    have hf : f.1 ∈ (monics F (n - j)).image (fun g => C * g + N %ₘ C) := by
      simpa only [← monics_filter_dvd_sub_eq_image hC hjn] using f.2
    obtain ⟨g, hg, hfg⟩ := Finset.mem_image.mp hf
    have hdiv : (C * g + N %ₘ C) /ₘ C = g := by
      rw [add_divByMonic, mul_divByMonic_cancel_left g hCm,
        (divByMonic_eq_zero_iff hCm).mpr (degree_modByMonic_lt N hCm), add_zero]
    rw [← hfg, hdiv]
    exact hg⟩
  left_inv g := by
    have hCm : C.Monic := ((mem_monics C j).mp hC).1
    apply Subtype.ext
    dsimp only
    rw [add_divByMonic, mul_divByMonic_cancel_left g.1 hCm,
      (divByMonic_eq_zero_iff hCm).mpr (degree_modByMonic_lt N hCm), add_zero]
  right_inv f := by
    have hCm : C.Monic := ((mem_monics C j).mp hC).1
    apply Subtype.ext
    dsimp only
    have hf : f.1 ∈ (monics F (n - j)).image (fun g => C * g + N %ₘ C) := by
      simpa only [← monics_filter_dvd_sub_eq_image hC hjn] using f.2
    obtain ⟨g, _, hfg⟩ := Finset.mem_image.mp hf
    have hdiv : (C * g + N %ₘ C) /ₘ C = g := by
      rw [add_divByMonic, mul_divByMonic_cancel_left g hCm,
        (divByMonic_eq_zero_iff hCm).mpr (degree_modByMonic_lt N hCm), add_zero]
    rw [← hfg, hdiv]


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
@[simp]
theorem monicCongruenceEquiv_apply {j n : ℕ} {C : Polynomial F} (N : Polynomial F)
    (hC : C ∈ monics F j) (hjn : j ≤ n) (g : {g // g ∈ monics F (n - j)}) :
    (monicCongruenceEquiv N hC hjn g).1 = C * g.1 + N %ₘ C := rfl


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
@[simp]
theorem monicCongruenceEquiv_symm_apply {j n : ℕ} {C : Polynomial F} (N : Polynomial F)
    (hC : C ∈ monics F j) (hjn : j ≤ n)
    (f : {f // f ∈ (monics F n).filter (fun f => C ∣ N - f)}) :
    ((monicCongruenceEquiv N hC hjn).symm f).1 = f.1 /ₘ C := rfl




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_monics_filter_dvd_sub {j n : ℕ} {C N : Polynomial F}
    (hC : C ∈ monics F j) (hjn : j ≤ n) :
    ((monics F n).filter (fun f => C ∣ N - f)).card = Fintype.card F ^ (n - j) := by
  have hCm : C.Monic := ((mem_monics C j).mp hC).1
  rw [monics_filter_dvd_sub_eq_image hC hjn, Finset.card_image_of_injective, card_monics]
  intro g₁ g₂ h
  exact mul_right_injective₀ hCm.ne_zero (add_right_cancel h)



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum_monics_filter_dvd_sub_eq {M : Type*} [AddCommMonoid M]
    {j n : ℕ} {C N : Polynomial F} (hC : C ∈ monics F j) (hjn : j ≤ n)
    (φ : Polynomial F → M) :
    ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), φ f =
      ∑ g ∈ monics F (n - j), φ (C * g + N %ₘ C) := by
  have hCm : C.Monic := ((mem_monics C j).mp hC).1
  rw [monics_filter_dvd_sub_eq_image hC hjn, Finset.sum_image]
  intro g₁ _ g₂ _ h
  exact mul_right_injective₀ hCm.ne_zero (add_right_cancel h)



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem monics_filter_crt_eq {n : ℕ} {C₁ C₂ N : Polynomial F}
    (hcop : IsCoprime C₁ C₂) :
    (monics F n).filter (fun f => C₁ * C₂ ∣ N - f) =
      (monics F n).filter (fun f => C₁ ∣ N - f ∧ C₂ ∣ N - f) := by
  ext f
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  constructor
  · intro h
    exact ⟨(dvd_mul_right C₁ C₂).trans h, (dvd_mul_left C₂ C₁).trans h⟩
  · rintro ⟨h1, h2⟩
    exact hcop.mul_dvd h1 h2




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_monics_filter_crt {j₁ j₂ n : ℕ} {C₁ C₂ N : Polynomial F}
    (hC₁ : C₁ ∈ monics F j₁) (hC₂ : C₂ ∈ monics F j₂)
    (hcop : IsCoprime C₁ C₂) (hjn : j₁ + j₂ ≤ n) :
    ((monics F n).filter (fun f => C₁ ∣ N - f ∧ C₂ ∣ N - f)).card =
      Fintype.card F ^ (n - (j₁ + j₂)) := by
  rw [← monics_filter_crt_eq hcop]
  obtain ⟨h1m, h1d⟩ := (mem_monics C₁ j₁).mp hC₁
  obtain ⟨h2m, h2d⟩ := (mem_monics C₂ j₂).mp hC₂
  have hprod : C₁ * C₂ ∈ monics F (j₁ + j₂) := by
    rw [mem_monics]
    exact ⟨h1m.mul h2m, by rw [natDegree_mul h1m.ne_zero h2m.ne_zero, h1d, h2d]⟩
  exact card_monics_filter_dvd_sub hprod hjn






set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem prod_real_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx]
    have hx0 := h0 x (Finset.mem_insert_self x t)
    have hx1 := h1 x (Finset.mem_insert_self x t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, f i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hprod0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg ht0
    have hprod1 : ∏ i ∈ t, f i ≤ 1 := ih ht0 ht1
    nlinarith



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem prod_real_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hfx : 0 ≤ f x := hf x (Finset.mem_insert_self x t)
    have hfgx : f x ≤ g x := hfg x (Finset.mem_insert_self x t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hprodf : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg hft
    have hprod_le := ih hft hfgt
    exact mul_le_mul hfgx hprod_le hprodf (hfx.trans hfgx)



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem polyPhi_le_pow_natDegree {C : Polynomial F} (_hC : C ≠ 0) :
    polyPhi C ≤ (Fintype.card F : ℝ) ^ C.natDegree := by
  unfold polyPhi
  have hprod_le : ∏ p ∈ primeDivisors C, (1 - 1 / (Fintype.card F : ℝ) ^ p.natDegree) ≤ 1 := by
    apply prod_real_le_one
    · intro p _
      have hq : (1 : ℝ) ≤ Fintype.card F := by
        exact_mod_cast Fintype.card_pos (α := F)
      have hpow : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ p.natDegree := one_le_pow₀ hq
      have hdiv : 1 / (Fintype.card F : ℝ) ^ p.natDegree ≤ 1 := div_le_one_of_le₀ hpow (by positivity)
      linarith
    · intro p _
      have hpos : 0 ≤ 1 / (Fintype.card F : ℝ) ^ p.natDegree := by positivity
      linarith
  calc (Fintype.card F : ℝ) ^ C.natDegree *
        ∏ p ∈ primeDivisors C, (1 - 1 / (Fintype.card F : ℝ) ^ p.natDegree)
      ≤ (Fintype.card F : ℝ) ^ C.natDegree * 1 :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = (Fintype.card F : ℝ) ^ C.natDegree := mul_one _



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem sub_one_pow_le_pow_sub_one {a : ℝ} (ha : 1 ≤ a) {d : ℕ} (hd : 1 ≤ d) :
    (a - 1) ^ d ≤ a ^ d - 1 := by
  induction d with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      have ha0 : 0 ≤ a - 1 := by linarith
      have h1 : (a - 1) ^ (m + 1) = (a - 1) ^ m * (a - 1) := pow_succ (a - 1) m
      have hpow : a ^ (m + 1) = a ^ m * a := pow_succ a m
      have h2 : (a - 1) ^ m * (a - 1) ≤ (a ^ m - 1) * (a - 1) :=
        mul_le_mul_of_nonneg_right hih ha0
      have h3 : 1 ≤ a ^ m := one_le_pow₀ ha
      nlinarith



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pow_sub_one_le_polyPhi_of_squarefree (hq : 2 ≤ Fintype.card F)
    {C : Polynomial F} (hCm : C.Monic) (hCsq : Squarefree C) :
    ((Fintype.card F : ℝ) - 1) ^ C.natDegree ≤ polyPhi C := by
  rw [polyPhi_sqfree_eq_prod hCm hCsq]
  have heq : C = ∏ p ∈ primeDivisors C, p := eq_prod_primeDivisors_of_squarefree hCm hCsq
  have hdeg : C.natDegree = ∑ p ∈ primeDivisors C, p.natDegree := by
    conv_lhs => rw [heq]
    exact natDegree_prod_of_monic _ _ (fun p hp => ((mem_primeDivisors hCm.ne_zero).mp hp).1)
  rw [hdeg, ← Finset.prod_pow_eq_pow_sum]
  apply prod_real_le_prod
  · intro p _
    have hq1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast (show 1 ≤ Fintype.card F by omega)
    exact pow_nonneg (by linarith) _
  · intro p hp
    have hpi := ((mem_primeDivisors hCm.ne_zero).mp hp).2.1
    have hdp : 1 ≤ p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpi)
    have hq1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast (show 1 ≤ Fintype.card F by omega)
    exact sub_one_pow_le_pow_sub_one hq1 hdp



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem one_sub_prod_one_sub_le_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x t)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x t)
    have ht0 : ∀ i ∈ t, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
    have hih := ih ht0 ht1
    have hprod_nonneg : 0 ≤ ∏ i ∈ t, (1 - a i) :=
      Finset.prod_nonneg (fun i hi => by linarith [ht1 i hi])
    have hprod_le_one : ∏ i ∈ t, (1 - a i) ≤ 1 :=
      prod_real_le_one t (fun i => 1 - a i)
        (fun i hi => by linarith [ht1 i hi]) (fun i hi => by linarith [ht0 i hi])
    nlinarith




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem main_term_sub_ap_card_eq (hq : 2 ≤ Fintype.card F)
    {j n : ℕ} {C : Polynomial F} (hC : C ∈ monics F j) (hjn : j ≤ n) :
    (Fintype.card F : ℝ) ^ n / polyPhi C - (Fintype.card F : ℝ) ^ (n - j) =
      (Fintype.card F : ℝ) ^ (n - j) *
        (((Fintype.card F : ℝ) ^ j - polyPhi C) / polyPhi C) := by
  have hCm : C.Monic := ((mem_monics C j).mp hC).1
  have hphi_pos : 0 < polyPhi C := polyPhi_pos hq hCm.ne_zero
  have hpow : (Fintype.card F : ℝ) ^ n = (Fintype.card F : ℝ) ^ (n - j) * (Fintype.card F : ℝ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjn]
  rw [hpow]
  field_simp [hphi_pos.ne']








set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem main_term_sub_ap_card_bounds_of_squarefree (hq : 2 ≤ Fintype.card F)
    {j n : ℕ} {C : Polynomial F} (hC : C ∈ monics F j) (_hj1 : 1 ≤ j) (hjn : j ≤ n)
    (hCsq : Squarefree C) :
    let q : ℝ := Fintype.card F
    (0 ≤ q ^ n / polyPhi C - q ^ (n - j)) ∧
    (q ^ n / polyPhi C - q ^ (n - j) ≤
      (q ^ n / polyPhi C) * ∑ p ∈ primeDivisors C, 1 / q ^ p.natDegree) ∧
    (q ^ n / polyPhi C - q ^ (n - j) ≤ (q ^ n / polyPhi C) * ((j : ℝ) / q)) ∧
    (q ^ n / polyPhi C - q ^ (n - j) ≤
      q ^ (n - j) * (((j : ℝ) * q ^ (j - 1)) / (q - 1) ^ j)) := by
  dsimp only
  obtain ⟨hCm, hCd⟩ := (mem_monics C j).mp hC
  have hqR : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < Fintype.card F := by linarith
  have hphi_pos : 0 < polyPhi C := polyPhi_pos hq hCm.ne_zero
  have hphi_le : polyPhi C ≤ (Fintype.card F : ℝ) ^ j := by
    rw [← hCd]; exact polyPhi_le_pow_natDegree hCm.ne_zero
  have hphi_ge : ((Fintype.card F : ℝ) - 1) ^ j ≤ polyPhi C := by
    rw [← hCd]; exact pow_sub_one_le_polyPhi_of_squarefree hq hCm hCsq
  have hpow : (Fintype.card F : ℝ) ^ n = (Fintype.card F : ℝ) ^ (n - j) * (Fintype.card F : ℝ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjn]
  have hb1 : 0 ≤ (Fintype.card F : ℝ) ^ n / polyPhi C - (Fintype.card F : ℝ) ^ (n - j) := by
    rw [main_term_sub_ap_card_eq hq hC hjn]
    exact mul_nonneg (by positivity) (div_nonneg (by linarith) hphi_pos.le)
  have hfact : (Fintype.card F : ℝ) ^ n / polyPhi C - (Fintype.card F : ℝ) ^ (n - j) =
      ((Fintype.card F : ℝ) ^ n / polyPhi C) *
        (1 - ∏ p ∈ primeDivisors C, (1 - 1 / (Fintype.card F : ℝ) ^ p.natDegree)) := by
    have hphi_eq : polyPhi C = (Fintype.card F : ℝ) ^ j *
        ∏ p ∈ primeDivisors C, (1 - 1 / (Fintype.card F : ℝ) ^ p.natDegree) := by
      unfold polyPhi; rw [hCd]
    have hqj_ne : (Fintype.card F : ℝ) ^ j ≠ 0 := by positivity
    rw [hpow]
    calc (Fintype.card F : ℝ) ^ (n - j) * (Fintype.card F : ℝ) ^ j / polyPhi C -
            (Fintype.card F : ℝ) ^ (n - j)
        = (Fintype.card F : ℝ) ^ (n - j) * (Fintype.card F : ℝ) ^ j / polyPhi C *
            (1 - polyPhi C / (Fintype.card F : ℝ) ^ j) := by
          field_simp [hphi_pos.ne', hqj_ne]
      _ = _ := by
          congr 2
          rw [hphi_eq, mul_div_cancel_left₀ _ hqj_ne]
  have hb2 : (Fintype.card F : ℝ) ^ n / polyPhi C - (Fintype.card F : ℝ) ^ (n - j) ≤
      ((Fintype.card F : ℝ) ^ n / polyPhi C) *
        ∑ p ∈ primeDivisors C, 1 / (Fintype.card F : ℝ) ^ p.natDegree := by
    rw [hfact]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) hphi_pos.le)
    apply one_sub_prod_one_sub_le_sum
    · intro p _; positivity
    · intro p hp
      have hqp : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ p.natDegree := one_le_pow₀ (by linarith)
      exact div_le_one_of_le₀ hqp (by positivity)
  have hsum_le_jq : ∑ p ∈ primeDivisors C, 1 / (Fintype.card F : ℝ) ^ p.natDegree ≤
      (j : ℝ) / (Fintype.card F : ℝ) := by
    have hterm : ∀ p ∈ primeDivisors C,
        1 / (Fintype.card F : ℝ) ^ p.natDegree ≤ (p.natDegree : ℝ) / (Fintype.card F : ℝ) := by
      intro p hp
      have hpi := ((mem_primeDivisors hCm.ne_zero).mp hp).2.1
      have hdp : 1 ≤ p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpi)
      have hqp : (Fintype.card F : ℝ) ≤ (Fintype.card F : ℝ) ^ p.natDegree := by
        calc (Fintype.card F : ℝ) = (Fintype.card F : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (Fintype.card F : ℝ) ^ p.natDegree := pow_le_pow_right₀ (by linarith) hdp
      have h1 : 1 / (Fintype.card F : ℝ) ^ p.natDegree ≤ 1 / (Fintype.card F : ℝ) :=
        one_div_le_one_div_of_le hqpos hqp
      have h2 : (1 : ℝ) / (Fintype.card F : ℝ) ≤ (p.natDegree : ℝ) / (Fintype.card F : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hdp) hqpos.le
      exact h1.trans h2
    have hdeg_sum : (∑ p ∈ primeDivisors C, (p.natDegree : ℝ)) = (j : ℝ) := by
      have heq : C = ∏ p ∈ primeDivisors C, p := eq_prod_primeDivisors_of_squarefree hCm hCsq
      have hdeg : j = ∑ p ∈ primeDivisors C, p.natDegree := by
        rw [← hCd]
        conv_lhs => rw [heq]
        exact natDegree_prod_of_monic _ _ (fun p hp => ((mem_primeDivisors hCm.ne_zero).mp hp).1)
      exact_mod_cast hdeg.symm
    calc ∑ p ∈ primeDivisors C, 1 / (Fintype.card F : ℝ) ^ p.natDegree
        ≤ ∑ p ∈ primeDivisors C, (p.natDegree : ℝ) / (Fintype.card F : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (∑ p ∈ primeDivisors C, (p.natDegree : ℝ)) / (Fintype.card F : ℝ) :=
          (Finset.sum_div _ _ _).symm
      _ = (j : ℝ) / (Fintype.card F : ℝ) := by rw [hdeg_sum]
  have hb3 : (Fintype.card F : ℝ) ^ n / polyPhi C - (Fintype.card F : ℝ) ^ (n - j) ≤
      ((Fintype.card F : ℝ) ^ n / polyPhi C) * ((j : ℝ) / (Fintype.card F : ℝ)) :=
    hb2.trans (mul_le_mul_of_nonneg_left hsum_le_jq (div_nonneg (by positivity) hphi_pos.le))
  have hpow_diff : (Fintype.card F : ℝ) ^ j - ((Fintype.card F : ℝ) - 1) ^ j ≤
      (j : ℝ) * (Fintype.card F : ℝ) ^ (j - 1) := by
    have hgeom : (Fintype.card F : ℝ) ^ j - ((Fintype.card F : ℝ) - 1) ^ j =
        ∑ k ∈ Finset.range j, (Fintype.card F : ℝ) ^ k * ((Fintype.card F : ℝ) - 1) ^ (j - 1 - k) := by
      have hsub := geom_sum₂_mul (Fintype.card F : ℝ) ((Fintype.card F : ℝ) - 1) j
      have hdiff : (Fintype.card F : ℝ) - ((Fintype.card F : ℝ) - 1) = 1 := by ring
      rw [hdiff, mul_one] at hsub
      exact hsub.symm
    rw [hgeom]
    calc ∑ k ∈ Finset.range j, (Fintype.card F : ℝ) ^ k * ((Fintype.card F : ℝ) - 1) ^ (j - 1 - k)
        ≤ ∑ k ∈ Finset.range j, (Fintype.card F : ℝ) ^ k * (Fintype.card F : ℝ) ^ (j - 1 - k) := by
          apply Finset.sum_le_sum
          intro k _
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = ∑ _k ∈ Finset.range j, (Fintype.card F : ℝ) ^ (j - 1) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          rw [← pow_add, show k + (j - 1 - k) = j - 1 by omega]
      _ = (j : ℝ) * (Fintype.card F : ℝ) ^ (j - 1) := by
          simp
  have hb4 : (Fintype.card F : ℝ) ^ n / polyPhi C - (Fintype.card F : ℝ) ^ (n - j) ≤
      (Fintype.card F : ℝ) ^ (n - j) *
        (((j : ℝ) * (Fintype.card F : ℝ) ^ (j - 1)) / ((Fintype.card F : ℝ) - 1) ^ j) := by
    rw [main_term_sub_ap_card_eq hq hC hjn]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hnum : (Fintype.card F : ℝ) ^ j - polyPhi C ≤ (j : ℝ) * (Fintype.card F : ℝ) ^ (j - 1) := by
      linarith
    have hden_pos : 0 < ((Fintype.card F : ℝ) - 1) ^ j := pow_pos (by linarith) j
    calc ((Fintype.card F : ℝ) ^ j - polyPhi C) / polyPhi C
        ≤ ((j : ℝ) * (Fintype.card F : ℝ) ^ (j - 1)) / polyPhi C :=
          div_le_div_of_nonneg_right hnum hphi_pos.le
      _ ≤ ((j : ℝ) * (Fintype.card F : ℝ) ^ (j - 1)) / ((Fintype.card F : ℝ) - 1) ^ j :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hphi_ge
  exact ⟨hb1, hb2, hb3, hb4⟩









set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem weight_eq_sum_polyMu_mul_quot_natDegree {g : Polynomial F} (hg : g.Monic) :
    weight g = ∑ d ∈ monicDivisors g, polyMu d * ((g /ₘ d).natDegree : ℝ) := by
  by_cases h0 : g.natDegree = 0
  · have hg1 : g = 1 := eq_one_of_monic_natDegree_zero hg h0
    subst hg1
    simp [monicDivisors_one, weight_one]
  · have hpos : 0 < g.natDegree := Nat.pos_of_ne_zero h0
    have hg1 : g ≠ 1 := by rintro rfl; simp at h0
    rw [weight_eq_neg_sum_polyMu_mul_natDegree hg hpos]
    have h2 : ∑ d ∈ monicDivisors g, polyMu d * ((g /ₘ d).natDegree : ℝ) =
        (g.natDegree : ℝ) * ∑ d ∈ monicDivisors g, polyMu d -
          ∑ d ∈ monicDivisors g, polyMu d * (d.natDegree : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      have hd' := (mem_monicDivisors hg.ne_zero).mp hd
      have hdeg := (monic_divByMonic_of_dvd hg hd'.1 hd'.2).2.2
      have hcast : ((g /ₘ d).natDegree : ℝ) = (g.natDegree : ℝ) - (d.natDegree : ℝ) := by
        have : ((g /ₘ d).natDegree : ℝ) + (d.natDegree : ℝ) = (g.natDegree : ℝ) := by
          exact_mod_cast hdeg
        linarith
      rw [hcast]
      ring
    rw [h2, sum_monicDivisors_polyMu hg, ite_eq_right hg1]
    ring



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem sum_monicDivisors_swap {g : Polynomial F} (hg : g.Monic)
    (φ : Polynomial F → Polynomial F → ℝ) :
    (∑ d ∈ monicDivisors g, ∑ a ∈ monicDivisors (g /ₘ d), φ d a) =
      ∑ a ∈ monicDivisors g, ∑ d ∈ monicDivisors (g /ₘ a), φ d a := by
  have hpair1 : (∑ d ∈ monicDivisors g, ∑ a ∈ monicDivisors (g /ₘ d), φ d a) =
      ∑ x ∈ (monicDivisors g ×ˢ monicDivisors g).filter (fun x => x.1 * x.2 ∣ g),
        φ x.1 x.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro d hd
    have hd' := (mem_monicDivisors hg.ne_zero).mp hd
    have hqm := (monic_divByMonic_of_dvd hg hd'.1 hd'.2).1
    have hmul := (monic_divByMonic_of_dvd hg hd'.1 hd'.2).2.1
    have hq_dvd : g /ₘ d ∣ g := ⟨d, by rw [mul_comm, hmul]⟩
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext a
    simp only [mem_monicDivisors hqm.ne_zero, Finset.mem_filter, mem_monicDivisors hg.ne_zero]
    constructor
    · rintro ⟨ham, had⟩
      exact ⟨⟨ham, had.trans hq_dvd⟩, hmul ▸ mul_dvd_mul_left d had⟩
    · rintro ⟨⟨ham, _⟩, hda⟩
      refine ⟨ham, ?_⟩
      obtain ⟨w, hw⟩ := hda
      refine ⟨w, mul_left_cancel₀ hd'.1.ne_zero ?_⟩
      rw [hmul, hw, mul_assoc]
  have hpair2 : (∑ a ∈ monicDivisors g, ∑ d ∈ monicDivisors (g /ₘ a), φ d a) =
      ∑ x ∈ (monicDivisors g ×ˢ monicDivisors g).filter (fun x => x.1 * x.2 ∣ g),
        φ x.1 x.2 := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := (mem_monicDivisors hg.ne_zero).mp ha
    have hqm := (monic_divByMonic_of_dvd hg ha'.1 ha'.2).1
    have hmul := (monic_divByMonic_of_dvd hg ha'.1 ha'.2).2.1
    have hq_dvd : g /ₘ a ∣ g := ⟨a, by rw [mul_comm, hmul]⟩
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [mem_monicDivisors hqm.ne_zero, Finset.mem_filter, mem_monicDivisors hg.ne_zero]
    constructor
    · rintro ⟨hdm, hdd⟩
      exact ⟨⟨hdm, hdd.trans hq_dvd⟩, by rw [mul_comm]; exact hmul ▸ mul_dvd_mul_left a hdd⟩
    · rintro ⟨⟨hdm, _⟩, hda⟩
      refine ⟨hdm, ?_⟩
      obtain ⟨w, hw⟩ := hda
      refine ⟨w, mul_left_cancel₀ ha'.1.ne_zero ?_⟩
      rw [hmul, hw]; ring
  rw [hpair1, hpair2]





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem vaughan_identity {g : Polynomial F} (hg : g.Monic) (U V : ℕ) (hU : U < g.natDegree) :
    weight g =
      (∑ d ∈ (monicDivisors g).filter (fun d => d.natDegree ≤ V),
          polyMu d * ((g /ₘ d).natDegree : ℝ))
      - (∑ d ∈ (monicDivisors g).filter (fun d => d.natDegree ≤ V),
          polyMu d * ∑ a ∈ (monicDivisors (g /ₘ d)).filter (fun a => a.natDegree ≤ U), weight a)
      + (∑ d ∈ (monicDivisors g).filter (fun d => V < d.natDegree),
          polyMu d * ∑ a ∈ (monicDivisors (g /ₘ d)).filter (fun a => U < a.natDegree), weight a) := by
  have hS1 : (∑ d ∈ (monicDivisors g).filter (fun d => d.natDegree ≤ V),
        polyMu d * ((g /ₘ d).natDegree : ℝ)) =
      (∑ d ∈ (monicDivisors g).filter (fun d => d.natDegree ≤ V),
        polyMu d * ∑ a ∈ (monicDivisors (g /ₘ d)).filter (fun a => a.natDegree ≤ U), weight a) +
      (∑ d ∈ (monicDivisors g).filter (fun d => d.natDegree ≤ V),
        polyMu d * ∑ a ∈ (monicDivisors (g /ₘ d)).filter (fun a => U < a.natDegree), weight a) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    have hd' := (mem_monicDivisors hg.ne_zero).mp (Finset.mem_filter.mp hd).1
    have hqm := (monic_divByMonic_of_dvd hg hd'.1 hd'.2).1
    rw [← mul_add, ← sum_monicDivisors_weight hqm]
    congr 1
    have hnot : (monicDivisors (g /ₘ d)).filter (fun a => ¬ a.natDegree ≤ U) =
        (monicDivisors (g /ₘ d)).filter (fun a => U < a.natDegree) := by
      congr 1; ext a; exact Nat.not_le
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  have hcomb :
      (∑ d ∈ (monicDivisors g).filter (fun d => d.natDegree ≤ V),
        polyMu d * ∑ a ∈ (monicDivisors (g /ₘ d)).filter (fun a => U < a.natDegree), weight a) +
      (∑ d ∈ (monicDivisors g).filter (fun d => V < d.natDegree),
        polyMu d * ∑ a ∈ (monicDivisors (g /ₘ d)).filter (fun a => U < a.natDegree), weight a) =
      weight g := by
    have hnotV : (monicDivisors g).filter (fun d => ¬ d.natDegree ≤ V) =
        (monicDivisors g).filter (fun d => V < d.natDegree) := by
      congr 1; ext d; exact Nat.not_le
    rw [← hnotV, Finset.sum_filter_add_sum_filter_not]
    have hpush : (∑ d ∈ monicDivisors g,
          polyMu d * ∑ a ∈ (monicDivisors (g /ₘ d)).filter (fun a => U < a.natDegree), weight a) =
        ∑ d ∈ monicDivisors g, ∑ a ∈ monicDivisors (g /ₘ d),
          (if U < a.natDegree then polyMu d * weight a else 0) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum, Finset.sum_filter]
    rw [hpush, sum_monicDivisors_swap hg]
    have hpull : (∑ a ∈ monicDivisors g, ∑ d ∈ monicDivisors (g /ₘ a),
          (if U < a.natDegree then polyMu d * weight a else 0)) =
        ∑ a ∈ monicDivisors g,
          (if U < a.natDegree then weight a * ∑ d ∈ monicDivisors (g /ₘ a), polyMu d else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      split_ifs
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _; ring
      · simp
    rw [hpull, Finset.sum_eq_single g]
    · have hgdiv : g /ₘ g = 1 := by
        have h := (monic_divByMonic_of_dvd hg hg dvd_rfl).2.1
        exact mul_left_cancel₀ hg.ne_zero (by rw [h, mul_one])
      rw [ite_eq_left hU, hgdiv, sum_monicDivisors_polyMu monic_one, ite_eq_left rfl, mul_one]
    · intro a ha hag
      split_ifs
      · have ha' := (mem_monicDivisors hg.ne_zero).mp ha
        have hqm := (monic_divByMonic_of_dvd hg ha'.1 ha'.2).1
        have hmul := (monic_divByMonic_of_dvd hg ha'.1 ha'.2).2.1
        have hqne1 : g /ₘ a ≠ 1 := by
          intro h1; rw [h1, mul_one] at hmul; exact hag hmul
        rw [sum_monicDivisors_polyMu hqm, ite_eq_right hqne1, mul_zero]
      · rfl
    · intro hnot
      exact (hnot (self_mem_monicDivisors hg)).elim
  linarith



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum_monics_weight (n : ℕ) (hn : 1 ≤ n) :
    ∑ f ∈ monics F n, weight f = (Fintype.card F : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hdeg_sum : ∑ f ∈ monics F n, (f.natDegree : ℝ) = (n : ℝ) * (Fintype.card F : ℝ) ^ n := by
      have hconst : ∀ f ∈ monics F n, (f.natDegree : ℝ) = (n : ℝ) := by
        intro f hf; rw [((mem_monics f n).mp hf).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_monics, nsmul_eq_mul]
      push_cast; ring
    have hdouble : ∑ f ∈ monics F n, (f.natDegree : ℝ) =
        ∑ k ∈ Finset.Icc 1 n, (Fintype.card F : ℝ) ^ (n - k) * ∑ d ∈ monics F k, weight d := by
      have h1 : ∑ f ∈ monics F n, (f.natDegree : ℝ) =
          ∑ f ∈ monics F n, ∑ d ∈ monicDivisors f, weight d := by
        apply Finset.sum_congr rfl
        intro f hf
        exact (sum_monicDivisors_weight ((mem_monics f n).mp hf).1).symm
      rw [h1]
      have h2 : (∑ f ∈ monics F n, ∑ d ∈ monicDivisors f, weight d) =
          ∑ k ∈ Finset.range (n + 1), ∑ d ∈ monics F k,
            ∑ h ∈ monics F (n - k), weight d := by
        have hbij : (∑ k ∈ Finset.range (n + 1), ∑ d ∈ monics F k,
              ∑ h ∈ monics F (n - k), weight d) =
            ∑ x ∈ (Finset.range (n + 1)).sigma (fun k => monics F k ×ˢ monics F (n - k)),
              weight x.2.1 := by
          rw [Finset.sum_sigma]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_product]
        rw [hbij]
        have hbij2 : (∑ f ∈ monics F n, ∑ d ∈ monicDivisors f, weight d) =
            ∑ y ∈ (monics F n).sigma (fun f => monicDivisors f), weight y.2 :=
          (Finset.sum_sigma (monics F n) (fun f => monicDivisors f) (fun y => weight y.2)).symm
        rw [hbij2]
        symm
        apply Finset.sum_bij (fun x _ => ⟨x.2.1 * x.2.2, x.2.1⟩)
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hx ⊢
          obtain ⟨hk, hd, hh⟩ := hx
          obtain ⟨hdm, hdd⟩ := (mem_monics _ _).mp hd
          obtain ⟨hhm, hhd⟩ := (mem_monics _ _).mp hh
          have hfm : (x.2.1 * x.2.2).Monic := hdm.mul hhm
          have hfd : (x.2.1 * x.2.2).natDegree = n := by
            rw [natDegree_mul hdm.ne_zero hhm.ne_zero, hdd, hhd]; omega
          exact ⟨(mem_monics _ n).mpr ⟨hfm, hfd⟩,
            (mem_monicDivisors hfm.ne_zero).mpr ⟨hdm, dvd_mul_right _ _⟩⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          obtain ⟨hmul, hd_eq⟩ := heq
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hx₁ hx₂
          have hdm₁ := ((mem_monics _ _).mp hx₁.2.1).1
          have hdd₁ := ((mem_monics _ _).mp hx₁.2.1).2
          have hdd₂ := ((mem_monics _ _).mp hx₂.2.1).2
          have hk_eq : x₁.1 = x₂.1 := by rw [← hdd₁, hd_eq, hdd₂]
          have hh_eq : x₁.2.2 = x₂.2.2 := mul_left_cancel₀ hdm₁.ne_zero (by rw [hmul, hd_eq])
          cases x₁; cases x₂
          dsimp only at hk_eq hd_eq hh_eq
          subst hk_eq
          congr 1
          exact Prod.ext hd_eq hh_eq
        · intro y hy
          simp only [Finset.mem_sigma] at hy
          obtain ⟨hf, hd⟩ := hy
          obtain ⟨hfm, hfd⟩ := (mem_monics _ n).mp hf
          obtain ⟨hdm, hdd⟩ := (mem_monicDivisors hfm.ne_zero).mp hd
          have hinfo := monic_divByMonic_of_dvd hfm hdm hdd
          refine ⟨⟨y.2.natDegree, (y.2, y.1 /ₘ y.2)⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product]
            refine ⟨by omega, (mem_monics _ _).mpr ⟨hdm, rfl⟩,
              (mem_monics _ _).mpr ⟨hinfo.1, by omega⟩⟩
          · exact Sigma.ext hinfo.2.1 (heq_of_eq rfl)
        · intro _ _; rfl
      rw [h2, Finset.sum_range_succ']
      have hzero : ∑ d ∈ monics F 0, ∑ _h ∈ monics F (n - 0), weight d = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        have hdm := ((mem_monics d 0).mp hd).1
        have hdd := ((mem_monics d 0).mp hd).2
        have hd1 : d = 1 := eq_one_of_monic_natDegree_zero hdm hdd
        subst hd1
        simp [weight_one]
      rw [hzero, add_zero]
      refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ heq; dsimp only at heq; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro k _
        simp only [Finset.sum_const, card_monics, nsmul_eq_mul, Finset.mul_sum]
        push_cast; rfl
    rw [hdeg_sum] at hdouble
    have hn_eq : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hn_eq, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hdouble
    simp only [Nat.sub_self, pow_zero, one_mul] at hdouble
    have hprev : ∑ k ∈ Finset.Icc 1 (n - 1),
        (Fintype.card F : ℝ) ^ (n - k) * ∑ d ∈ monics F k, weight d =
        ((n - 1 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ n := by
      have hterm : ∀ k ∈ Finset.Icc 1 (n - 1),
          (Fintype.card F : ℝ) ^ (n - k) * ∑ d ∈ monics F k, weight d =
            (Fintype.card F : ℝ) ^ n := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [ih k (by omega) hk.1, ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hsub : n - 1 + 1 - 1 = n - 1 := by omega
      rw [hsub]
    rw [hprev] at hdouble
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hcast] at hdouble
    linarith


omit [Fintype F] in

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem weight_nonneg (f : Polynomial F) : 0 ≤ weight f := by
  classical
  unfold weight
  split_ifs with h
  · exact Nat.cast_nonneg _
  · exact le_rfl


omit [Fintype F] in

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem associated_of_irreducible_dvd {a b : Polynomial F}
    (ha : Irreducible a) (hb : Irreducible b) (h : a ∣ b) : Associated a b := by
  obtain ⟨u, rfl⟩ := h
  rcases hb.isUnit_or_isUnit rfl with hua | huu
  · exact (ha.not_isUnit hua).elim
  · exact ⟨huu.unit, rfl⟩




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum_monics_not_coprime_weight_le (n : ℕ) {C : Polynomial F} (hC : C ≠ 0) :
    0 ≤ ∑ f ∈ (monics F n).filter (fun f => ¬IsCoprime f C), weight f ∧
    ∑ f ∈ (monics F n).filter (fun f => ¬IsCoprime f C), weight f ≤ (C.natDegree : ℝ) := by
  constructor
  · exact Finset.sum_nonneg (fun f _ => weight_nonneg f)
  · let S := (monics F n).filter (fun f => ¬IsCoprime f C ∧ weight f ≠ 0)
    have hsum_eq : ∑ f ∈ (monics F n).filter (fun f => ¬IsCoprime f C), weight f =
        ∑ f ∈ S, weight f := by
      symm
      apply Finset.sum_subset
      · intro f hf
        simp only [S, Finset.mem_filter] at hf ⊢
        exact ⟨hf.1, hf.2.1⟩
      · intro f hf hnot
        simp only [Finset.mem_filter] at hf
        simp only [S, Finset.mem_filter, not_and, not_not] at hnot
        exact hnot hf.1 hf.2
    rw [hsum_eq]
    have hprime : ∀ f ∈ S, ∃ p ∈ primeDivisors C, ∃ k : ℕ, 1 ≤ k ∧ f = p ^ k ∧ weight f = (p.natDegree : ℝ) := by
      intro f hf
      simp only [S, Finset.mem_filter] at hf
      obtain ⟨_, hncop, hwne⟩ := hf
      have hbase : ∃ p : Polynomial F, p.Monic ∧ Irreducible p ∧ ∃ k : ℕ, 1 ≤ k ∧ f = p ^ k := by
        unfold weight at hwne
        split_ifs at hwne with h
        · obtain ⟨p, k, hpm, hpi, hk, hfeq⟩ := h
          exact ⟨p, hpm, hpi, k, hk, hfeq⟩
        · exact (hwne rfl).elim
      obtain ⟨p, hpm, hpi, k, hk, hfeq⟩ := hbase
      have hp_dvd_C : p ∣ C := by
        by_contra hndvd
        have hcop_p : IsCoprime p C := hpi.coprime_iff_not_dvd.mpr hndvd
        exact hncop (hfeq ▸ hcop_p.pow_left)
      refine ⟨p, (mem_primeDivisors hC).mpr ⟨hpm, hpi, hp_dvd_C⟩, k, hk, hfeq, ?_⟩
      rw [hfeq]
      exact chosen_prime_power_weight p hpm hpi hk
    choose p_of hp_mem k_of hk_pos hfeq_of hw_of using hprime
    have hinj : ∀ f₁ (hf₁ : f₁ ∈ S) f₂ (hf₂ : f₂ ∈ S), p_of f₁ hf₁ = p_of f₂ hf₂ → f₁ = f₂ := by
      intro f₁ hf₁ f₂ hf₂ hp_eq
      have hdeg1 : f₁.natDegree = n := ((mem_monics f₁ n).mp (Finset.mem_filter.mp hf₁).1).2
      have hdeg2 : f₂.natDegree = n := ((mem_monics f₂ n).mp (Finset.mem_filter.mp hf₂).1).2
      have hp1i := ((mem_primeDivisors hC).mp (hp_mem f₁ hf₁)).2.1
      have hp1pos : 0 < (p_of f₁ hf₁).natDegree :=
        natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp1i)
      have hk1 : k_of f₁ hf₁ * (p_of f₁ hf₁).natDegree = n := by
        rw [← natDegree_pow, ← hfeq_of f₁ hf₁, hdeg1]
      have hk2 : k_of f₂ hf₂ * (p_of f₁ hf₁).natDegree = n := by
        rw [hp_eq, ← natDegree_pow, ← hfeq_of f₂ hf₂, hdeg2]
      have hk_eq : k_of f₁ hf₁ = k_of f₂ hf₂ :=
        Nat.eq_of_mul_eq_mul_right hp1pos (hk1.trans hk2.symm)
      rw [hfeq_of f₁ hf₁, hfeq_of f₂ hf₂, hp_eq, hk_eq]
    have hsum_le : ∑ f ∈ S, weight f ≤ ∑ p ∈ primeDivisors C, (p.natDegree : ℝ) := by
      have hrew : ∑ f ∈ S, weight f = ∑ f : S, ((p_of f.1 f.2).natDegree : ℝ) := by
        rw [← Finset.sum_attach S]
        apply Finset.sum_congr rfl
        intro f _
        exact hw_of f.1 f.2
      rw [hrew]
      have himg : ∑ f : S, ((p_of f.1 f.2).natDegree : ℝ) =
          ∑ p ∈ (Finset.univ : Finset S).image (fun f => p_of f.1 f.2), (p.natDegree : ℝ) := by
        symm
        rw [Finset.sum_image]
        intro x _ y _ hxy
        exact Subtype.ext (hinj x.1 x.2 y.1 y.2 hxy)
      rw [himg]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hp
        exact hp_mem f.1 f.2
      · intro p _ _; exact Nat.cast_nonneg _
    have hdeg_prod : ∑ p ∈ primeDivisors C, p.natDegree ≤ C.natDegree := by
      have hprod_dvd : (∏ p ∈ primeDivisors C, p) ∣ C := by
        have hpair : (primeDivisors C : Set (Polynomial F)).Pairwise (fun a b => IsCoprime a b) := by
          intro a ha b hb hab
          have ha' := (mem_primeDivisors hC).mp ha
          have hb' := (mem_primeDivisors hC).mp hb
          exact ha'.2.1.coprime_iff_not_dvd.mpr fun hd =>
            hab (eq_of_monic_of_associated ha'.1 hb'.1 (associated_of_irreducible_dvd ha'.2.1 hb'.2.1 hd))
        exact Finset.prod_dvd_of_coprime hpair (fun p hp => ((mem_primeDivisors hC).mp hp).2.2)
      have hprod_deg : (∏ p ∈ primeDivisors C, p).natDegree = ∑ p ∈ primeDivisors C, p.natDegree :=
        natDegree_prod_of_monic _ _ (fun p hp => ((mem_primeDivisors hC).mp hp).1)
      rw [← hprod_deg]
      exact natDegree_le_of_dvd hprod_dvd hC
    exact hsum_le.trans (by exact_mod_cast hdeg_prod)





omit [Fintype F] in

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem quotient_mk_eq_iff_dvd_sub {C N f : Polynomial F} :
    Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f =
      Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) N ↔ C ∣ N - f := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
  constructor
  · intro h; simpa [neg_sub] using dvd_neg.mpr h
  · intro h; simpa [neg_sub] using dvd_neg.mpr h


omit [Fintype F] in

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem isUnit_quotient_mk_iff_isCoprime {C f : Polynomial F} :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f) ↔ IsCoprime f C := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ).1
    have hmul : Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) (f * g) =
        Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) 1 := by
      rw [map_mul, map_one, ← hu, hg, Units.mul_inv]
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton] at hmul
    obtain ⟨h, hh⟩ := hmul
    refine ⟨g, -h, ?_⟩
    linear_combination hh
  · rintro ⟨a, b, hab⟩
    rw [isUnit_iff_exists_inv]
    refine ⟨Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) a, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F)))),
      Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
    refine ⟨-b, ?_⟩
    linear_combination hab



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def polyQuotEquivPolyDegLt {C : Polynomial F} (hCm : C.Monic) :
    (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) ≃ {r // r ∈ polyDegLt F C.natDegree} where
  toFun := Quotient.lift (fun f => ⟨f %ₘ C, by
      rw [mem_polyDegLt]
      exact (degree_modByMonic_lt f hCm).trans_eq (degree_eq_natDegree hCm.ne_zero)⟩) (by
      intro f₁ f₂ hrel
      apply Subtype.ext
      have hsub : C ∣ f₁ - f₂ := by
        have hmem : f₁ - f₂ ∈ Ideal.span ({C} : Set (Polynomial F)) := by
          simpa [sub_eq_add_neg] using
            (Submodule.quotientRel_def (Ideal.span ({C} : Set (Polynomial F)))).mp hrel
        exact Ideal.mem_span_singleton.mp hmem
      have hmod0 : (f₁ - f₂) %ₘ C = 0 := (modByMonic_eq_zero_iff_dvd hCm).mpr hsub
      have hsub_mod : (f₁ - f₂) %ₘ C = f₁ %ₘ C - f₂ %ₘ C := sub_modByMonic f₁ f₂ C
      exact sub_eq_zero.mp (hsub_mod.symm.trans hmod0))
  invFun r := Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) r.1
  left_inv x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) (f %ₘ C) =
      Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
    exact dvd_modByMonic_sub f C
  right_inv r := by
    apply Subtype.ext
    change r.1 %ₘ C = r.1
    have hlt : r.1.degree < C.degree := by
      rw [degree_eq_natDegree hCm.ne_zero]
      exact (mem_polyDegLt r.1).mp r.2
    exact (modByMonic_eq_self_iff hCm).mpr hlt



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev fintypePolyQuot {C : Polynomial F} (hCm : C.Monic) :
    Fintype (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) :=
  Fintype.ofEquiv {r // r ∈ polyDegLt F C.natDegree} (polyQuotEquivPolyDegLt hCm).symm



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_polyQuot {C : Polynomial F} (hCm : C.Monic) :
    @Fintype.card (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) (fintypePolyQuot hCm) =
      Fintype.card F ^ C.natDegree := by
  let _ : Fintype (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) := fintypePolyQuot hCm
  rw [Fintype.card_congr (polyQuotEquivPolyDegLt hCm), Fintype.card_coe, card_polyDegLt]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_units_polyQuot_of_irreducible {p : Polynomial F} (hpm : p.Monic) (hpi : Irreducible p) :
    Nat.card (F[X] ⧸ Ideal.span ({p} : Set (Polynomial F)))ˣ =
      Fintype.card F ^ p.natDegree - 1 := by
  let _ : Fintype (F[X] ⧸ Ideal.span ({p} : Set (Polynomial F))) := fintypePolyQuot hpm
  have _ : (Ideal.span ({p} : Set (Polynomial F))).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hpi
  let _ : Field (F[X] ⧸ Ideal.span ({p} : Set (Polynomial F))) :=
    Ideal.Quotient.field (Ideal.span ({p} : Set (Polynomial F)))
  rw [Nat.card_eq_fintype_card, Fintype.card_units, card_polyQuot hpm]




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_units_polyQuot_eq_polyPhi {C : Polynomial F} (hCm : C.Monic) (hCsq : Squarefree C) :
    (Nat.card (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ : ℝ) = polyPhi C := by
  rw [polyPhi_sqfree_eq_prod hCm hCsq]
  let ι := {p // p ∈ primeDivisors C}
  let I : ι → Ideal (Polynomial F) := fun p => Ideal.span ({p.1} : Set (Polynomial F))
  have hpair : Pairwise (Function.onFun IsCoprime I) := by
    intro p₁ p₂ hne
    have h1 := (mem_primeDivisors hCm.ne_zero).mp p₁.2
    have h2 := (mem_primeDivisors hCm.ne_zero).mp p₂.2
    have hcop : IsCoprime p₁.1 p₂.1 :=
      h1.2.1.coprime_iff_not_dvd.mpr fun hd =>
        hne (Subtype.ext (eq_of_monic_of_associated h1.1 h2.1
          (associated_of_irreducible_dvd h1.2.1 h2.2.1 hd)))
    rw [Function.onFun, Ideal.isCoprime_iff_add, Ideal.add_eq_sup, Ideal.one_eq_top,
      Ideal.eq_top_iff_one]
    obtain ⟨a, b, hab⟩ := hcop
    have ha : a * p₁.1 ∈ I p₁ := Ideal.mem_span_singleton.mpr ⟨a, (mul_comm p₁.1 a).symm⟩
    have hb : b * p₂.1 ∈ I p₂ := Ideal.mem_span_singleton.mpr ⟨b, (mul_comm p₂.1 b).symm⟩
    have hadd : a * p₁.1 + b * p₂.1 ∈ I p₁ ⊔ I p₂ := Submodule.add_mem_sup ha hb
    rwa [hab] at hadd
  have hinf : Ideal.span ({C} : Set (Polynomial F)) = ⨅ p : ι, I p := by
    have heq : C = ∏ p ∈ primeDivisors C, p := eq_prod_primeDivisors_of_squarefree hCm hCsq
    ext f
    simp only [Ideal.mem_span_singleton, Ideal.mem_iInf, I]
    constructor
    · intro hf p
      exact ((mem_primeDivisors hCm.ne_zero).mp p.2).2.2.trans hf
    · intro hf
      rw [heq]
      have hpair' : (primeDivisors C : Set (Polynomial F)).Pairwise (fun a b => IsCoprime a b) := by
        intro a ha b hb hab
        have h1 := (mem_primeDivisors hCm.ne_zero).mp ha
        have h2 := (mem_primeDivisors hCm.ne_zero).mp hb
        exact h1.2.1.coprime_iff_not_dvd.mpr fun hd =>
          hab (eq_of_monic_of_associated h1.1 h2.1
            (associated_of_irreducible_dvd h1.2.1 h2.2.1 hd))
      exact Finset.prod_dvd_of_coprime hpair' (fun p hp => hf ⟨p, hp⟩)
  have hcrt : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) ≃+*
      ((p : ι) → F[X] ⧸ I p) :=
    (Ideal.quotEquivOfEq hinf).trans (Ideal.quotientInfRingEquivPiQuotient I hpair)
  have hunits : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ ≃*
      ((p : ι) → (F[X] ⧸ I p)ˣ) :=
    (Units.mapEquiv hcrt.toMulEquiv).trans MulEquiv.piUnits
  have hcard_nat : Nat.card (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ =
      ∏ p ∈ primeDivisors C, (Fintype.card F ^ p.natDegree - 1) := by
    rw [Nat.card_congr hunits.toEquiv, Nat.card_pi]
    rw [← Finset.prod_coe_sort (primeDivisors C)]
    apply Finset.prod_congr rfl
    intro p _
    have hp := (mem_primeDivisors hCm.ne_zero).mp p.2
    exact card_units_polyQuot_of_irreducible hp.1 hp.2.1
  rw [hcard_nat, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro p _
  have hpow1 : 1 ≤ Fintype.card F ^ p.natDegree :=
    Nat.one_le_pow p.natDegree (Fintype.card F) Fintype.card_pos
  rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev PolyDirichletChar (C : Polynomial F) :=
  MulChar (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) ℂ



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev fintypePolyDirichletChar {C : Polynomial F} (hCm : C.Monic) :
    Fintype (PolyDirichletChar C) := by
  letI : Fintype (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) := fintypePolyQuot hCm
  exact Fintype.ofFinite (PolyDirichletChar C)



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_polyDirichletChar {C : Polynomial F} (hCm : C.Monic) :
    Nat.card (PolyDirichletChar C) =
      Nat.card (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ := by
  let _ : Fintype (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) := fintypePolyQuot hCm
  exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity _ ℂ




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum_polyDirichletChar_eq {C : Polynomial F} (hCm : C.Monic)
    (a : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) :
    letI := fintypePolyDirichletChar hCm
    ∑ χ : PolyDirichletChar C, χ a =
      if a = 1 then (Nat.card (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ : ℂ) else 0 := by
  let _ : Fintype (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) := fintypePolyQuot hCm
  let _ : Fintype (PolyDirichletChar C) := fintypePolyDirichletChar hCm
  split_ifs with ha
  · subst ha
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, card_polyDirichletChar hCm]
  · obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity
      (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) ℂ ha
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun _ => rfl





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum_polyDirichletChar_inv_mul_eq {C : Polynomial F} (hCm : C.Monic)
    (u : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ)
    (b : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) :
    letI := fintypePolyDirichletChar hCm
    ∑ χ : PolyDirichletChar C, χ (u⁻¹ : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ) * χ b =
      if (u : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) = b then
        (Nat.card (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ : ℂ)
      else 0 := by
  let _ := fintypePolyDirichletChar hCm
  have hcond : ((u⁻¹ : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ) :
        F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) * b = 1 ↔
      (u : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) = b := by
    constructor
    · intro h
      have := congrArg (fun x => (u : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) * x) h
      simpa [← mul_assoc] using this.symm
    · rintro rfl
      exact Units.inv_mul u
  simp_rw [← map_mul]
  rw [sum_polyDirichletChar_eq hCm]
  exact if_congr hcond rfl rfl







set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sawin_ap_dirichlet_expansion (hq : 2 ≤ Fintype.card F)
    {j n : ℕ} {C N : Polynomial F} (hC : C ∈ monics F j) (hn : 1 ≤ n)
    (hcop : IsCoprime C N) (hCsq : Squarefree C) :
    let hCm : C.Monic := ((mem_monics C j).mp hC).1
    letI := fintypePolyDirichletChar hCm
    let uN : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ :=
      (isUnit_quotient_mk_iff_isCoprime.mpr hcop.symm).unit
    ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f : ℝ) : ℂ) -
        ((Fintype.card F : ℝ) ^ n / polyPhi C : ℂ) =
      -(1 / (polyPhi C : ℂ)) *
        (∑ f ∈ (monics F n).filter (fun f => ¬IsCoprime f C), (weight f : ℂ)) +
      (1 / (polyPhi C : ℂ)) *
        ∑ χ ∈ (Finset.univ : Finset (PolyDirichletChar C)).erase 1,
          χ (uN⁻¹ : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ) *
            ∑ f ∈ monics F n, (weight f : ℂ) *
              χ (Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f) := by
  have hCm : C.Monic := ((mem_monics C j).mp hC).1
  let _ := fintypePolyDirichletChar hCm
  let uN : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ :=
    (isUnit_quotient_mk_iff_isCoprime.mpr hcop.symm).unit
  have huN_val : (uN : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) =
      Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) N :=
    (isUnit_quotient_mk_iff_isCoprime.mpr hcop.symm).unit_spec
  have hphi_pos : 0 < polyPhi C := polyPhi_pos hq hCm.ne_zero
  have hphi_ne : (polyPhi C : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
  have hcard_C : (Nat.card (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ : ℂ) = (polyPhi C : ℂ) := by
    have hR := card_units_polyQuot_eq_polyPhi hCm hCsq
    exact_mod_cast hR
  have hmain : (polyPhi C : ℂ) *
        ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f : ℝ) : ℂ) =
      ∑ χ : PolyDirichletChar C,
        χ (uN⁻¹ : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ) *
          ∑ f ∈ monics F n, (weight f : ℂ) *
            χ (Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f) := by
    rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_filter]
    have hstep1 : (∑ f ∈ monics F n,
          if C ∣ N - f then (polyPhi C : ℂ) * (weight f : ℂ) else 0) =
        ∑ f ∈ monics F n, (weight f : ℂ) *
          ∑ χ : PolyDirichletChar C,
            χ (uN⁻¹ : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ) *
              χ (Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f) := by
      apply Finset.sum_congr rfl
      intro f _
      rw [sum_polyDirichletChar_inv_mul_eq hCm uN, hcard_C, huN_val]
      have hiff : Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) N =
          Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f ↔ C ∣ N - f := by
        rw [eq_comm]; exact quotient_mk_eq_iff_dvd_sub
      rw [if_congr hiff rfl rfl]
      split_ifs <;> ring
    rw [hstep1]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro f _; ring
  have hsplit : (∑ χ : PolyDirichletChar C,
        χ (uN⁻¹ : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ) *
          ∑ f ∈ monics F n, (weight f : ℂ) *
            χ (Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f)) =
      (∑ f ∈ (monics F n).filter (fun f => IsCoprime f C), (weight f : ℂ)) +
      ∑ χ ∈ (Finset.univ : Finset (PolyDirichletChar C)).erase 1,
        χ (uN⁻¹ : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ) *
          ∑ f ∈ monics F n, (weight f : ℂ) *
            χ (Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : PolyDirichletChar C))]
    congr 1
    have h1u : (1 : PolyDirichletChar C) (uN⁻¹ : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ) = 1 :=
      MulChar.one_apply (Units.isUnit _)
    rw [h1u, one_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hcf : IsCoprime f C
    · have hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f) :=
        isUnit_quotient_mk_iff_isCoprime.mpr hcf
      rw [ite_eq_left hcf, MulChar.one_apply hu, mul_one]
    · have hnu : ¬IsUnit (Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f) := by
        rwa [isUnit_quotient_mk_iff_isCoprime]
      rw [ite_eq_right hcf, MulChar.map_nonunit _ hnu, mul_zero]
  have hcop_sub : (∑ f ∈ (monics F n).filter (fun f => IsCoprime f C), (weight f : ℂ)) =
      ((Fintype.card F : ℝ) ^ n : ℂ) -
        ∑ f ∈ (monics F n).filter (fun f => ¬IsCoprime f C), (weight f : ℂ) := by
    have htot : (∑ f ∈ monics F n, (weight f : ℂ)) = ((Fintype.card F : ℝ) ^ n : ℂ) := by
      have hR := sum_monics_weight (F := F) n hn
      have hC' : ((∑ f ∈ monics F n, weight f : ℝ) : ℂ) = ((Fintype.card F : ℝ) ^ n : ℂ) := by
        exact_mod_cast hR
      simpa [Complex.ofReal_sum] using hC'
    have hpart := Finset.sum_filter_add_sum_filter_not (monics F n) (fun f => IsCoprime f C)
      (fun f => (weight f : ℂ))
    rw [htot] at hpart
    exact eq_sub_of_add_eq hpart
  have hdiv : ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f : ℝ) : ℂ) =
      (1 / (polyPhi C : ℂ)) *
        ((polyPhi C : ℂ) *
          ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f : ℝ) : ℂ)) := by
    field_simp [hphi_ne]
  rw [hdiv, hmain, hsplit, hcop_sub]
  field_simp [hphi_ne]
  ring





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sawin_ap_error_le_principal_add_nonprincipal (hq : 2 ≤ Fintype.card F)
    {j n : ℕ} {C N : Polynomial F} (hC : C ∈ monics F j) (hn : 1 ≤ n)
    (hcop : IsCoprime C N) (hCsq : Squarefree C) :
    let hCm : C.Monic := ((mem_monics C j).mp hC).1
    letI := fintypePolyDirichletChar hCm
    let uN : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ :=
      (isUnit_quotient_mk_iff_isCoprime.mpr hcop.symm).unit
    |(∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f) -
        (Fintype.card F : ℝ) ^ n / polyPhi C| ≤
      (C.natDegree : ℝ) / polyPhi C +
      ‖(1 / (polyPhi C : ℂ)) *
        ∑ χ ∈ (Finset.univ : Finset (PolyDirichletChar C)).erase 1,
          χ (uN⁻¹ : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ) *
            ∑ f ∈ monics F n, (weight f : ℂ) *
              χ (Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f)‖ := by
  have hCm : C.Monic := ((mem_monics C j).mp hC).1
  let _ := fintypePolyDirichletChar hCm
  let uN : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ :=
    (isUnit_quotient_mk_iff_isCoprime.mpr hcop.symm).unit
  have hphi_pos : 0 < polyPhi C := polyPhi_pos hq hCm.ne_zero
  have hexp := sawin_ap_dirichlet_expansion hq hC hn hcop hCsq
  have hnorm_lhs : |(∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f) -
        (Fintype.card F : ℝ) ^ n / polyPhi C| =
      ‖((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f : ℝ) : ℂ) -
        ((Fintype.card F : ℝ) ^ n / polyPhi C : ℂ)‖ := by
    have hcast : ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f -
          (Fintype.card F : ℝ) ^ n / polyPhi C : ℝ) : ℂ) =
        ((∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f : ℝ) : ℂ) -
          ((Fintype.card F : ℝ) ^ n / polyPhi C : ℂ) := by
      push_cast; rfl
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_lhs, hexp]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  have hnc_bounds := sum_monics_not_coprime_weight_le (F := F) n hCm.ne_zero
  have hsum_cast : (∑ f ∈ (monics F n).filter (fun f => ¬IsCoprime f C), (weight f : ℂ)) =
      ((∑ f ∈ (monics F n).filter (fun f => ¬IsCoprime f C), weight f : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
  rw [hsum_cast, norm_mul, norm_neg, one_div, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hphi_pos, abs_of_nonneg hnc_bounds.1,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hnc_bounds.2 hphi_pos.le




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sawin_principal_error_le_one (hq : 3 ≤ Fintype.card F)
    {j : ℕ} {C : Polynomial F} (hC : C ∈ monics F j) (hCsq : Squarefree C) :
    (C.natDegree : ℝ) / polyPhi C ≤ 1 := by
  obtain ⟨hCm, _⟩ := (mem_monics C j).mp hC
  have hphi_pos : 0 < polyPhi C := polyPhi_pos (by omega) hCm.ne_zero
  rw [div_le_one hphi_pos]
  have hphi_ge := pow_sub_one_le_polyPhi_of_squarefree (by omega) hCm hCsq
  have hj_le_2 : (C.natDegree : ℝ) ≤ (2 : ℝ) ^ C.natDegree := by
    exact_mod_cast Nat.lt_two_pow_self.le
  have h2_le : (2 : ℝ) ^ C.natDegree ≤ ((Fintype.card F : ℝ) - 1) ^ C.natDegree := by
    apply pow_le_pow_left₀ (by norm_num)
    have hq3 : (3 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
    linarith
  exact (hj_le_2.trans h2_le).trans hphi_ge


end





noncomputable section


noncomputable local instance (pg : Prop) : Decidable pg := Classical.propDecidable pg
noncomputable local instance (Tg : Type*) : DecidableEq Tg := Classical.decEq Tg










set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def CohomologicalTraceBoundForSawin : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ d : ℕ, 25 ≤ d → ∀ N ∈ monics F d,
    let n := d - 1
    let K := 5 * n / 6
    ∀ j : ℕ, 1 ≤ j → j ≤ K → ∀ C : Polynomial F, ∀ (hC : C ∈ monics F j),
      ∀ (hcop : IsCoprime C N), Squarefree C →
      let L := n - j
      let hCm : C.Monic := ((mem_monics C j).mp hC).1
      letI := fintypePolyDirichletChar hCm
      let uN : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ :=
        (isUnit_quotient_mk_iff_isCoprime.mpr hcop.symm).unit
      ∃ (S_pos S_neg chi h : ℕ → ℕ) (B : ℕ → ℕ → ℝ) (b_bez n_sum e_rad degD : ℕ),

        (S_pos L ≤ chi L) ∧
        (∀ m < L, S_neg m ≤ S_pos (m + 1)) ∧
        (∀ m < L, S_pos m ≤ S_neg m + chi m) ∧

        (∀ a ≤ L, chi (L - a) ≤ ∑ r ∈ Finset.range (a + 1), h r) ∧

        (((∑ r ∈ Finset.range (L + 1), (2 * (L - r) + 1) * h r : ℕ) : ℝ) ≤ B L e_rad) ∧

        (∀ a r, 0 ≤ B a r) ∧
        (∀ r, B 0 r ≤ B 0 0) ∧
        (∀ a r, 1 ≤ a → 1 ≤ r → B a r ≤ B a (r - 1) + B (a - 1) (r - 1)) ∧
        (∀ a ≤ L, B a 0 ≤
          ((9 : ℝ) + (2 * (L : ℝ) - 1) * (b_bez : ℝ) + 3 * (L : ℝ) ^ 4) *
            ((7 : ℝ) / 5) ^ (2 * b_bez) / ((1 : ℝ) / 5) ^ a) ∧

        (2 ≤ n_sum ∧ b_bez ≤ 2 * n_sum ∧ e_rad ≤ degD ∧ 2 * n_sum + degD ≤ L + 4) ∧

        (‖(1 / (polyPhi C : ℂ)) *
          ∑ χ ∈ (Finset.univ : Finset (PolyDirichletChar C)).erase 1,
            χ (uN⁻¹ : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ) *
              ∑ f ∈ monics F n, (weight f : ℂ) *
                χ (Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f)‖ ≤
          ((S_pos 0 + S_neg 0 : ℕ) : ℝ) * (q : ℝ) ^ ((L : ℝ) / 2))








set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sawinShortDivisorEstimate_of_cohomological_trace
    (hTrace : CohomologicalTraceBoundForSawin) :
    SawinShortDivisorEstimate := by
  intro F _ _ q hodd hq
  refine ⟨(10 : ℝ) ^ 5 + 1, by positivity, ?_⟩
  intro d hd N hN n K j hj1 hjK C hC hcop hCsq
  have hq3 : 3 ≤ Fintype.card F := by
    have : 3 ≤ 10 ^ 200 := by norm_num
    exact this.trans hq.le
  have hn1 : 1 ≤ n := by dsimp only [n]; omega
  have hL1 : 1 ≤ n - j := by dsimp only [n, K] at *; omega
  set L : ℕ := n - j
  have hCm : C.Monic := ((mem_monics C j).mp hC).1
  let _ : Fintype (PolyDirichletChar C) := fintypePolyDirichletChar hCm

  have hdecomp := sawin_ap_error_le_principal_add_nonprincipal (by omega) hC hn1 hcop hCsq

  have hprin : (C.natDegree : ℝ) / polyPhi C ≤ 1 :=
    sawin_principal_error_le_one hq3 hC hCsq

  obtain ⟨S_pos, S_neg, chi, h, B, b_bez, n_sum, e_rad, degD,
    hWL_base, hWL_neg, hWL_pos, hDbl, hSlice_le,
    hB_nonneg, hB_zero, hB_step, hB_base,
    ⟨hn_sum, hb_bez, he_rad, hparam⟩, hWeil⟩ :=
    hTrace F hodd hq d hd N hN j hj1 hjK C hC hcop hCsq

  have hS_le_chi : S_pos 0 + S_neg 0 ≤ chi 0 + 2 * ∑ m ∈ Finset.Icc 1 L, chi m :=
    weak_lefschetz_slicing_bound L hL1 S_pos S_neg chi hWL_base hWL_neg hWL_pos
  have hchi_le_h : chi 0 + 2 * ∑ m ∈ Finset.Icc 1 L, chi m ≤
      ∑ r ∈ Finset.range (L + 1), (2 * (L - r) + 1) * h r :=
    weak_lefschetz_double_sum_bound L chi h hDbl
  have hS_le_B : ((S_pos 0 + S_neg 0 : ℕ) : ℝ) ≤ B L e_rad :=
    (by exact_mod_cast (hS_le_chi.trans hchi_le_h) :
      ((S_pos 0 + S_neg 0 : ℕ) : ℝ) ≤
        ((∑ r ∈ Finset.range (L + 1), (2 * (L - r) + 1) * h r : ℕ) : ℝ)).trans hSlice_le

  have hM_nonneg : 0 ≤ ((9 : ℝ) + (2 * (L : ℝ) - 1) * (b_bez : ℝ) + 3 * (L : ℝ) ^ 4) *
      ((7 : ℝ) / 5) ^ (2 * b_bez) := by
    have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have h1 : (0 : ℝ) ≤ (9 : ℝ) + (2 * (L : ℝ) - 1) * (b_bez : ℝ) + 3 * (L : ℝ) ^ 4 := by
      have : 0 ≤ (2 * (L : ℝ) - 1) * (b_bez : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      positivity
    exact mul_nonneg h1 (by positivity)
  have hB_closed : B L e_rad ≤
      (((9 : ℝ) + (2 * (L : ℝ) - 1) * (b_bez : ℝ) + 3 * (L : ℝ) ^ 4) *
        ((7 : ℝ) / 5) ^ (2 * b_bez)) * (1 + (1 : ℝ) / 5) ^ e_rad / ((1 : ℝ) / 5) ^ L :=
    hyperplane_excision_closed_bound B L e_rad hM_nonneg (by norm_num)
      hB_nonneg hB_zero hB_step hB_base
  have hB_rew : (((9 : ℝ) + (2 * (L : ℝ) - 1) * (b_bez : ℝ) + 3 * (L : ℝ) ^ 4) *
        ((7 : ℝ) / 5) ^ (2 * b_bez)) * (1 + (1 : ℝ) / 5) ^ e_rad / ((1 : ℝ) / 5) ^ L =
      ((9 : ℝ) + (2 * (L : ℝ) - 1) * (b_bez : ℝ) + 3 * (L : ℝ) ^ 4) *
        (5 : ℝ) ^ L * ((7 : ℝ) / 5) ^ (2 * b_bez) * ((6 : ℝ) / 5) ^ e_rad := by
    have h15 : (1 : ℝ) + 1 / 5 = 6 / 5 := by norm_num
    rw [h15, one_div, inv_pow, div_inv_eq_mul]
    ring

  have hten : ((9 : ℝ) + (2 * (L : ℝ) - 1) * (b_bez : ℝ) + 3 * (L : ℝ) ^ 4) *
        (5 : ℝ) ^ L * ((7 : ℝ) / 5) ^ (2 * b_bez) * ((6 : ℝ) / 5) ^ e_rad ≤
      (10 : ℝ) ^ (L + 2 * n_sum + degD + 1) :=
    bihom_betti_bound_le_ten_pow L b_bez n_sum e_rad degD hL1 hn_sum hb_bez he_rad
  have hten_le : (10 : ℝ) ^ (L + 2 * n_sum + degD + 1) ≤ (10 : ℝ) ^ 5 * (352 * Real.exp 1) ^ L := by
    have hexp_le : L + 2 * n_sum + degD + 1 ≤ 5 + 2 * L := by omega
    have h100 : (100 : ℝ) ≤ 352 * Real.exp 1 := by
      have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      linarith
    calc (10 : ℝ) ^ (L + 2 * n_sum + degD + 1)
        ≤ (10 : ℝ) ^ (5 + 2 * L) := pow_le_pow_right₀ (by norm_num) hexp_le
      _ = (10 : ℝ) ^ 5 * ((10 : ℝ) ^ 2) ^ L := by rw [pow_add, pow_mul]
      _ = (10 : ℝ) ^ 5 * (100 : ℝ) ^ L := by norm_num
      _ ≤ (10 : ℝ) ^ 5 * (352 * Real.exp 1) ^ L :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h100 L) (by positivity)
  have hS_final : ((S_pos 0 + S_neg 0 : ℕ) : ℝ) ≤ (10 : ℝ) ^ 5 * (352 * Real.exp 1) ^ L :=
    hS_le_B.trans (hB_closed.trans (hB_rew ▸ hten.trans hten_le))

  have hq_rpow_ge_one : (1 : ℝ) ≤ (q : ℝ) ^ ((L : ℝ) / 2) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ q by omega)) (by positivity)
  have hbase_ge_one : (1 : ℝ) ≤ (352 * Real.exp 1) ^ L := by
    apply one_le_pow₀
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    linarith
  have hone_le : (1 : ℝ) ≤ (352 * Real.exp 1) ^ L * (q : ℝ) ^ ((L : ℝ) / 2) :=
    one_le_mul_of_one_le_of_one_le hbase_ge_one hq_rpow_ge_one
  have hnonprin : ‖(1 / (polyPhi C : ℂ)) *
        ∑ χ ∈ (Finset.univ : Finset (PolyDirichletChar C)).erase 1,
          χ (((isUnit_quotient_mk_iff_isCoprime.mpr hcop.symm).unit)⁻¹ :
            (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ) *
            ∑ f ∈ monics F n, (weight f : ℂ) *
              χ (Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f)‖ ≤
      (10 : ℝ) ^ 5 * (352 * Real.exp 1) ^ L * (q : ℝ) ^ ((L : ℝ) / 2) :=
    hWeil.trans (mul_le_mul_of_nonneg_right hS_final (by positivity))
  calc |(∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), weight f) -
          (q : ℝ) ^ n / polyPhi C|
      ≤ (C.natDegree : ℝ) / polyPhi C +
        ‖(1 / (polyPhi C : ℂ)) *
          ∑ χ ∈ (Finset.univ : Finset (PolyDirichletChar C)).erase 1,
            χ (((isUnit_quotient_mk_iff_isCoprime.mpr hcop.symm).unit)⁻¹ :
              (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ) *
              ∑ f ∈ monics F n, (weight f : ℂ) *
                χ (Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f)‖ := hdecomp
    _ ≤ 1 + (10 : ℝ) ^ 5 * (352 * Real.exp 1) ^ L * (q : ℝ) ^ ((L : ℝ) / 2) :=
        (add_le_add hprin hnonprin)
    _ ≤ (352 * Real.exp 1) ^ L * (q : ℝ) ^ ((L : ℝ) / 2) +
          (10 : ℝ) ^ 5 * (352 * Real.exp 1) ^ L * (q : ℝ) ^ ((L : ℝ) / 2) := by
        linarith
    _ = ((10 : ℝ) ^ 5 + 1) * (352 * Real.exp 1) ^ L * (q : ℝ) ^ ((L : ℝ) / 2) := by
        ring





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem target_of_cohomological_trace_and_discr_char_sum
    (hTrace : CohomologicalTraceBoundForSawin)
    (hDiscr : DiscriminantCharSumEstimate) :
    Target :=
  target_of_sawin_and_discr_char_sum
    (sawinShortDivisorEstimate_of_cohomological_trace hTrace) hDiscr


end


end PolynomialGoldbach















































namespace PolynomialGoldbach


open Polynomial
open scoped BigOperators


noncomputable section
noncomputable local instance (pg : Prop) : Decidable pg := Classical.propDecidable pg
noncomputable local instance (Tg : Type*) : DecidableEq Tg := Classical.decEq Tg





section SchwartzZippel


variable {F : Type*} [Field F]




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem finSuccEquiv_coeff_totalDegree_add_le {k : ℕ}
    (P : MvPolynomial (Fin (k + 1)) F) {i : ℕ}
    (hi : (MvPolynomial.finSuccEquiv F k P).coeff i ≠ 0) :
    i + ((MvPolynomial.finSuccEquiv F k P).coeff i).totalDegree ≤ P.totalDegree := by
  let c := (MvPolynomial.finSuccEquiv F k P).coeff i
  have hmem : ∀ m' ∈ c.support, i + m'.sum (fun _ e => e) ≤ P.totalDegree := by
    intro m' hm'
    have hcoeff : P.coeff (Finsupp.cons i m') ≠ 0 := by
      rw [← MvPolynomial.finSuccEquiv_coeff_coeff]
      exact MvPolynomial.mem_support_iff.mp hm'
    have hsupp : Finsupp.cons i m' ∈ P.support := MvPolynomial.mem_support_iff.mpr hcoeff
    have hsum : (Finsupp.cons i m').sum (fun _ e => e) = i + m'.sum (fun _ e => e) := by
      rw [Finsupp.sum_cons]
    rw [← hsum]
    exact Finset.le_sup (f := fun s => s.sum (fun _ e => e)) hsupp
  have hne : c.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    apply hi
    exact MvPolynomial.support_eq_empty.mp h0
  obtain ⟨m₀, hm₀⟩ := hne
  have hi_le : i ≤ P.totalDegree := le_trans (Nat.le_add_right i _) (hmem m₀ hm₀)
  have hc_le : c.totalDegree ≤ P.totalDegree - i := by
    change c.support.sup (fun s => s.sum (fun _ e => e)) ≤ P.totalDegree - i
    apply Finset.sup_le
    intro m' hm'
    have h := hmem m' hm'
    omega
  change i + c.totalDegree ≤ P.totalDegree
  omega




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem finSuccEquiv_natDegree_add_leadingCoeff_totalDegree_le {k : ℕ}
    (P : MvPolynomial (Fin (k + 1)) F) (hP : P ≠ 0) :
    (MvPolynomial.finSuccEquiv F k P).natDegree +
      (MvPolynomial.finSuccEquiv F k P).leadingCoeff.totalDegree ≤ P.totalDegree := by
  have hQ : MvPolynomial.finSuccEquiv F k P ≠ 0 := by
    intro h0
    apply hP
    exact (MvPolynomial.finSuccEquiv F k).injective (by simp [h0])
  have hlc : (MvPolynomial.finSuccEquiv F k P).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hQ
  rw [Polynomial.leadingCoeff] at hlc ⊢
  exact finSuccEquiv_coeff_totalDegree_add_le P hlc



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_roots_filter_le_natDegree [Fintype F] (p : Polynomial F) (hp : p ≠ 0) :
    ((Finset.univ : Finset F).filter (fun t => p.eval t = 0)).card ≤ p.natDegree := by
  have hsub : ((Finset.univ : Finset F).filter (fun t => p.eval t = 0)) ⊆ p.roots.toFinset := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact ht.2
  calc ((Finset.univ : Finset F).filter (fun t => p.eval t = 0)).card
      ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
    _ ≤ p.natDegree := Polynomial.card_roots' p





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem schwartz_zippel [Fintype F] : ∀ {m : ℕ} (P : MvPolynomial (Fin m) F), P ≠ 0 →
    ((Finset.univ : Finset (Fin m → F)).filter (fun x => MvPolynomial.eval x P = 0)).card ≤
      P.totalDegree * (Fintype.card F) ^ (m - 1)
  | 0, P, hP => by
    have hconst : P = MvPolynomial.C (P.coeff 0) := by
      ext d
      rw [Subsingleton.elim d 0, MvPolynomial.coeff_C]; simp
    have hc_ne : P.coeff 0 ≠ 0 := by
      intro h0
      apply hP
      rw [hconst, h0, map_zero]
    have hempty : ((Finset.univ : Finset (Fin 0 → F)).filter (fun x => MvPolynomial.eval x P = 0)) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [hconst, MvPolynomial.eval_C]
      exact hc_ne
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  | k + 1, P, hP => by
    let Q : Polynomial (MvPolynomial (Fin k) F) := MvPolynomial.finSuccEquiv F k P
    have hQ : Q ≠ 0 := by
      intro h0
      apply hP
      exact (MvPolynomial.finSuccEquiv F k).injective (by simp [Q, h0])
    let d : ℕ := Q.natDegree
    let lc : MvPolynomial (Fin k) F := Q.leadingCoeff
    have hlc : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hdeg : d + lc.totalDegree ≤ P.totalDegree :=
      finSuccEquiv_natDegree_add_leadingCoeff_totalDegree_le P hP

    let e : F × (Fin k → F) ≃ (Fin (k + 1) → F) := Fin.consEquiv (fun _ => F)
    have hcard_eq :
        ((Finset.univ : Finset (Fin (k + 1) → F)).filter (fun x => MvPolynomial.eval x P = 0)).card =
        ((Finset.univ : Finset (F × (Fin k → F))).filter
          (fun p => MvPolynomial.eval (Fin.cons p.1 p.2) P = 0)).card := by
      refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have heq : Fin.cons (e.symm x).1 (e.symm x).2 = x := e.apply_symm_apply x
        rw [heq]
        exact hx.2
      · intro x₁ _ x₂ _ h
        exact e.symm.injective h
      · intro p hp
        rw [Finset.mem_filter] at hp
        refine ⟨e p, ?_, e.symm_apply_apply p⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hp.2⟩
    rw [hcard_eq]

    have hfiber_sum :
        ((Finset.univ : Finset (F × (Fin k → F))).filter
          (fun p => MvPolynomial.eval (Fin.cons p.1 p.2) P = 0)).card =
        ∑ y : Fin k → F,
          ((Finset.univ : Finset F).filter
            (fun t => MvPolynomial.eval (Fin.cons t y) P = 0)).card := by
      rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product_right]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.card_filter]
    rw [hfiber_sum]

    let bad : Finset (Fin k → F) :=
      (Finset.univ : Finset (Fin k → F)).filter (fun y => MvPolynomial.eval y lc = 0)
    let good : Finset (Fin k → F) :=
      (Finset.univ : Finset (Fin k → F)).filter (fun y => MvPolynomial.eval y lc ≠ 0)
    have hsplit :
        (∑ y : Fin k → F,
          ((Finset.univ : Finset F).filter
            (fun t => MvPolynomial.eval (Fin.cons t y) P = 0)).card) =
        (∑ y ∈ bad,
          ((Finset.univ : Finset F).filter
            (fun t => MvPolynomial.eval (Fin.cons t y) P = 0)).card) +
        (∑ y ∈ good,
          ((Finset.univ : Finset F).filter
            (fun t => MvPolynomial.eval (Fin.cons t y) P = 0)).card) := by
      simpa [bad, good] using (Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin k → F))
        (fun y => MvPolynomial.eval y lc = 0)
        (fun y => ((Finset.univ : Finset F).filter
          (fun t => MvPolynomial.eval (Fin.cons t y) P = 0)).card)).symm
    rw [hsplit]

    have hgood_fiber : ∀ y ∈ good,
        ((Finset.univ : Finset F).filter
          (fun t => MvPolynomial.eval (Fin.cons t y) P = 0)).card ≤ d := by
      intro y hy
      rw [Finset.mem_filter] at hy
      let Ry : Polynomial F := Q.map (MvPolynomial.eval y)
      have hRy_ne : Ry ≠ 0 := by
        intro h0
        have hc0 : Ry.coeff d = 0 := by rw [h0, Polynomial.coeff_zero]
        rw [Polynomial.coeff_map] at hc0
        exact hy.2 hc0
      have hRy_deg : Ry.natDegree ≤ d := Polynomial.natDegree_map_le
      have heval_eq :
          ((Finset.univ : Finset F).filter
            (fun t => MvPolynomial.eval (Fin.cons t y) P = 0)) =
          ((Finset.univ : Finset F).filter (fun t => Ry.eval t = 0)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ry, Q]
        rw [MvPolynomial.eval_eq_eval_mv_eval']
      rw [heval_eq]
      exact (card_roots_filter_le_natDegree Ry hRy_ne).trans hRy_deg
    have hgood_sum :
        (∑ y ∈ good,
          ((Finset.univ : Finset F).filter
            (fun t => MvPolynomial.eval (Fin.cons t y) P = 0)).card) ≤
        d * (Fintype.card F) ^ k := by
      calc (∑ y ∈ good,
            ((Finset.univ : Finset F).filter
              (fun t => MvPolynomial.eval (Fin.cons t y) P = 0)).card)
          ≤ ∑ _y ∈ good, d := Finset.sum_le_sum hgood_fiber
        _ = good.card * d := by simp
        _ ≤ (Finset.univ : Finset (Fin k → F)).card * d :=
            Nat.mul_le_mul_right d (Finset.card_le_card (Finset.filter_subset _ _))
        _ = d * (Fintype.card F) ^ k := by
            simp [Finset.card_univ, Fintype.card_fin, mul_comm]

    have hbad_sum :
        (∑ y ∈ bad,
          ((Finset.univ : Finset F).filter
            (fun t => MvPolynomial.eval (Fin.cons t y) P = 0)).card) ≤
        lc.totalDegree * (Fintype.card F) ^ k := by
      have hbad_triv :
          (∑ y ∈ bad,
            ((Finset.univ : Finset F).filter
              (fun t => MvPolynomial.eval (Fin.cons t y) P = 0)).card) ≤
          bad.card * Fintype.card F := by
        calc (∑ y ∈ bad,
              ((Finset.univ : Finset F).filter
                (fun t => MvPolynomial.eval (Fin.cons t y) P = 0)).card)
            ≤ ∑ _y ∈ bad, Fintype.card F :=
              Finset.sum_le_sum (fun _ _ =>
                (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))
          _ = bad.card * Fintype.card F := by simp
      cases k with
      | zero =>

        have hbad_empty : bad = ∅ := by
          ext y
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          have hconst : lc = MvPolynomial.C (lc.coeff 0) := by
            ext d'
            rw [Subsingleton.elim d' 0, MvPolynomial.coeff_C]; simp
          have hc_ne : lc.coeff 0 ≠ 0 := by
            intro h0
            apply hlc
            rw [hconst, h0, map_zero]
          rw [hconst, MvPolynomial.eval_C]
          exact hc_ne
        rw [hbad_empty, Finset.sum_empty]
        exact Nat.zero_le _
      | succ r =>
        have hih : bad.card ≤ lc.totalDegree * (Fintype.card F) ^ r :=
          schwartz_zippel lc hlc
        calc (∑ y ∈ bad,
              ((Finset.univ : Finset F).filter
                (fun t => MvPolynomial.eval (Fin.cons t y) P = 0)).card)
            ≤ bad.card * Fintype.card F := hbad_triv
          _ ≤ (lc.totalDegree * (Fintype.card F) ^ r) * Fintype.card F :=
              Nat.mul_le_mul_right _ hih
          _ = lc.totalDegree * (Fintype.card F) ^ (r + 1) := by
              rw [mul_assoc, ← pow_succ]

    calc (∑ y ∈ bad,
            ((Finset.univ : Finset F).filter
              (fun t => MvPolynomial.eval (Fin.cons t y) P = 0)).card) +
          (∑ y ∈ good,
            ((Finset.univ : Finset F).filter
              (fun t => MvPolynomial.eval (Fin.cons t y) P = 0)).card)
        ≤ lc.totalDegree * (Fintype.card F) ^ k + d * (Fintype.card F) ^ k :=
          Nat.add_le_add hbad_sum hgood_sum
      _ = (d + lc.totalDegree) * (Fintype.card F) ^ k := by ring
      _ ≤ P.totalDegree * (Fintype.card F) ^ k := Nat.mul_le_mul_right _ hdeg
      _ = P.totalDegree * (Fintype.card F) ^ ((k + 1) - 1) := by simp


end SchwartzZippel


section PolyDegLtBridge


variable {F : Type} [Field F]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def polyOfCoeffs {m : ℕ} (c : Fin m → F) : Polynomial F :=
  ∑ i : Fin m, Polynomial.monomial i.val (c i)


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem coeff_polyOfCoeffs {m : ℕ} (c : Fin m → F) (j : ℕ) :
    (polyOfCoeffs c).coeff j = if hj : j < m then c ⟨j, hj⟩ else 0 := by
  unfold polyOfCoeffs
  rw [finsetSum_coeff]
  split_ifs with hj
  · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin m)]
    · simp
    · intro i _ hi
      have hne : i.val ≠ j := fun h => hi (Fin.ext h)
      simp [coeff_monomial, hne]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have hne : i.val ≠ j := fun h => hj (h ▸ i.isLt)
    simp [coeff_monomial, hne]


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem polyOfCoeffs_mem_polyDegLt [Fintype F] {m : ℕ} (c : Fin m → F) :
    polyOfCoeffs c ∈ polyDegLt F m := by
  rw [mem_polyDegLt, Polynomial.degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_polyOfCoeffs]
  have hnot : ¬ j < m := not_lt.mpr hj
  simp [hnot]


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem polyOfCoeffs_coeff [Fintype F] {m : ℕ} {u : Polynomial F} (hu : u ∈ polyDegLt F m) :
    polyOfCoeffs (fun i : Fin m => u.coeff i.val) = u := by
  ext j
  rw [coeff_polyOfCoeffs]
  split_ifs with hj
  · rfl
  · exact ((Polynomial.degree_lt_iff_coeff_zero u m).mp ((mem_polyDegLt u).mp hu) j
      (Nat.le_of_not_lt hj)).symm



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum_polyDegLt_eq_sum_fin [Fintype F] {α : Type*} [AddCommMonoid α]
    (m : ℕ) (g : Polynomial F → α) :
    ∑ u ∈ polyDegLt F m, g u = ∑ c : Fin m → F, g (polyOfCoeffs c) := by
  symm
  refine Finset.sum_bij (fun c _ => polyOfCoeffs c) ?_ ?_ ?_ ?_
  · intro c _
    exact polyOfCoeffs_mem_polyDegLt c
  · intro c₁ _ c₂ _ h
    funext i
    have hi := congr_arg (fun p : Polynomial F => p.coeff i.val) h
    simpa [coeff_polyOfCoeffs, i.isLt] using hi
  · intro u hu
    exact ⟨fun i : Fin m => u.coeff i.val, Finset.mem_univ _, polyOfCoeffs_coeff hu⟩
  · intro _ _
    rfl



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem schwartz_zippel_polyDegLt [Fintype F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (hP : P ≠ 0) :
    ((polyDegLt F m).filter (fun u => MvPolynomial.eval (fun i : Fin m => u.coeff i.val) P = 0)).card ≤
      P.totalDegree * (Fintype.card F) ^ (m - 1) := by
  have hcard :
      ((polyDegLt F m).filter (fun u => MvPolynomial.eval (fun i : Fin m => u.coeff i.val) P = 0)).card =
      ((Finset.univ : Finset (Fin m → F)).filter (fun c => MvPolynomial.eval c P = 0)).card := by
    refine Finset.card_bij (fun u _ => fun i : Fin m => u.coeff i.val) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, hu.2⟩
    · intro u₁ hu₁ u₂ hu₂ h
      rw [Finset.mem_filter] at hu₁ hu₂
      rw [← polyOfCoeffs_coeff hu₁.1, ← polyOfCoeffs_coeff hu₂.1, h]
    · intro c hc
      rw [Finset.mem_filter] at hc
      refine ⟨polyOfCoeffs c, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨polyOfCoeffs_mem_polyDegLt c, ?_⟩
        have hce : (fun i : Fin m => (polyOfCoeffs c).coeff i.val) = c := by
          funext i
          simp [coeff_polyOfCoeffs, i.isLt]
        rw [hce]
        exact hc.2
      · funext i
        simp [coeff_polyOfCoeffs, i.isLt]
  rw [hcard]
  exact schwartz_zippel P hP


end PolyDegLtBridge





section FiberSlicing


variable {F : Type*} [Field F] [Fintype F]


omit [Field F] in

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum_fin_succ_eq_sum_fibers {m : ℕ} (f : (Fin (m + 1) → F) → ℝ) :
    ∑ x : Fin (m + 1) → F, f x = ∑ y : Fin m → F, ∑ t : F, f (Fin.cons t y) := by
  let e : F × (Fin m → F) ≃ (Fin (m + 1) → F) := Fin.consEquiv (fun _ => F)
  calc ∑ x : Fin (m + 1) → F, f x
      = ∑ p : F × (Fin m → F), f (e p) := (Equiv.sum_comp e f).symm
    _ = ∑ y : Fin m → F, ∑ t : F, f (Fin.cons t y) := by
        rw [Fintype.sum_prod_type_right]
        rfl


omit [Fintype F] in

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem fin_insertNth_eq_affine_line {m : ℕ} (i : Fin (m + 1)) (y : Fin m → F) (t : F) :
    Fin.insertNth i t y = Fin.insertNth i 0 y + t • Pi.single i (1 : F) := by
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Fin.succAboveCases i ?_ ?_ j
  · simp [Fin.insertNth_apply_same, Pi.single_eq_same]
  · intro k
    simp [Fin.insertNth_apply_succAbove]




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def affineLineEquiv {m : ℕ} (i : Fin (m + 1)) :
    (Fin m → F) × F ≃ (Fin (m + 1) → F) where
  toFun p := Fin.insertNth i 0 p.1 + p.2 • Pi.single i (1 : F)
  invFun x := (fun k => x (i.succAbove k), x i)
  left_inv p := by
    ext k
    · dsimp only
      rw [← fin_insertNth_eq_affine_line, Fin.insertNth_apply_succAbove]
    · dsimp only
      rw [← fin_insertNth_eq_affine_line, Fin.insertNth_apply_same]
  right_inv x := by
    dsimp only
    rw [← fin_insertNth_eq_affine_line]
    funext j
    refine Fin.succAboveCases i ?_ ?_ j
    · simp [Fin.insertNth_apply_same]
    · intro k
      simp [Fin.insertNth_apply_succAbove]




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum_fin_succ_eq_sum_affine_lines {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → F) → ℝ) :
    ∑ x : Fin (m + 1) → F, f x =
      ∑ y : Fin m → F, ∑ t : F, f (Fin.insertNth i 0 y + t • Pi.single i (1 : F)) := by
  calc ∑ x : Fin (m + 1) → F, f x
      = ∑ p : (Fin m → F) × F, f (affineLineEquiv i p) :=
        (Equiv.sum_comp (affineLineEquiv i) f).symm
    _ = ∑ y : Fin m → F, ∑ t : F, f (Fin.insertNth i 0 y + t • Pi.single i (1 : F)) := by
        rw [Fintype.sum_prod_type]
        rfl


omit [Field F] in





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem abs_sum_fiber_slicing_bound {m : ℕ}
    (fiber : (Fin m → F) × F ≃ (Fin (m + 1) → F))
    (f : (Fin (m + 1) → F) → ℝ)
    (bad : Finset (Fin m → F)) (B : ℕ) (M : ℝ)
    (hM : 0 ≤ M)
    (hbad_card : bad.card ≤ B)
    (hbad_bound : ∀ y ∈ bad, |∑ t : F, f (fiber (y, t))| ≤ (Fintype.card F : ℝ))
    (hgood_bound : ∀ y ∉ bad,
      |∑ t : F, f (fiber (y, t))| ≤ M * Real.sqrt (Fintype.card F)) :
    |∑ x : Fin (m + 1) → F, f x| ≤
      (B : ℝ) * (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ m * (M * Real.sqrt (Fintype.card F)) := by
  have hdecomp : ∑ x : Fin (m + 1) → F, f x =
      ∑ y : Fin m → F, ∑ t : F, f (fiber (y, t)) := by
    calc ∑ x : Fin (m + 1) → F, f x
        = ∑ p : (Fin m → F) × F, f (fiber p) := (Equiv.sum_comp fiber f).symm
      _ = ∑ y : Fin m → F, ∑ t : F, f (fiber (y, t)) := Fintype.sum_prod_type _
  rw [hdecomp]
  have hsplit :
      ∑ y : Fin m → F, |∑ t : F, f (fiber (y, t))| =
        (∑ y ∈ bad, |∑ t : F, f (fiber (y, t))|) +
        (∑ y ∈ (Finset.univ : Finset (Fin m → F)) \ bad, |∑ t : F, f (fiber (y, t))|) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    congr 1
    ext y
    simp
  have hbad_sum :
      ∑ y ∈ bad, |∑ t : F, f (fiber (y, t))| ≤ (B : ℝ) * (Fintype.card F : ℝ) := by
    calc ∑ y ∈ bad, |∑ t : F, f (fiber (y, t))|
        ≤ ∑ _y ∈ bad, (Fintype.card F : ℝ) := Finset.sum_le_sum hbad_bound
      _ = (bad.card : ℝ) * (Fintype.card F : ℝ) := by simp
      _ ≤ (B : ℝ) * (Fintype.card F : ℝ) := by
          gcongr
  have hgood_sum :
      ∑ y ∈ (Finset.univ : Finset (Fin m → F)) \ bad, |∑ t : F, f (fiber (y, t))| ≤
        (Fintype.card F : ℝ) ^ m * (M * Real.sqrt (Fintype.card F)) := by
    have hgood_mem : ∀ y ∈ (Finset.univ : Finset (Fin m → F)) \ bad,
        |∑ t : F, f (fiber (y, t))| ≤ M * Real.sqrt (Fintype.card F) := by
      intro y hy
      exact hgood_bound y (Finset.mem_sdiff.mp hy).2
    have hcard_le : (((Finset.univ : Finset (Fin m → F)) \ bad).card : ℝ) ≤
        (Fintype.card F : ℝ) ^ m := by
      have hnat : ((Finset.univ : Finset (Fin m → F)) \ bad).card ≤ (Fintype.card F) ^ m := by
        calc ((Finset.univ : Finset (Fin m → F)) \ bad).card
            ≤ (Finset.univ : Finset (Fin m → F)).card :=
              Finset.card_le_card Finset.sdiff_subset
          _ = (Fintype.card F) ^ m := by
              simp [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hnat
    have hnonneg : 0 ≤ M * Real.sqrt (Fintype.card F) := by positivity
    calc ∑ y ∈ (Finset.univ : Finset (Fin m → F)) \ bad, |∑ t : F, f (fiber (y, t))|
        ≤ ∑ _y ∈ (Finset.univ : Finset (Fin m → F)) \ bad,
            (M * Real.sqrt (Fintype.card F)) := Finset.sum_le_sum hgood_mem
      _ = (((Finset.univ : Finset (Fin m → F)) \ bad).card : ℝ) *
            (M * Real.sqrt (Fintype.card F)) := by simp
      _ ≤ (Fintype.card F : ℝ) ^ m * (M * Real.sqrt (Fintype.card F)) :=
          mul_le_mul_of_nonneg_right hcard_le hnonneg
  calc |∑ y : Fin m → F, ∑ t : F, f (fiber (y, t))|
      ≤ ∑ y : Fin m → F, |∑ t : F, f (fiber (y, t))| := Finset.abs_sum_le_sum_abs _ _
    _ = (∑ y ∈ bad, |∑ t : F, f (fiber (y, t))|) +
        (∑ y ∈ (Finset.univ : Finset (Fin m → F)) \ bad,
          |∑ t : F, f (fiber (y, t))|) := hsplit
    _ ≤ (B : ℝ) * (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ m * (M * Real.sqrt (Fintype.card F)) :=
      (add_le_add hbad_sum hgood_sum)


omit [Field F] in

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem abs_sum_coord_fiber_slicing_bound {m : ℕ}
    (f : (Fin (m + 1) → F) → ℝ)
    (hf : ∀ x, |f x| ≤ 1)
    (bad : Finset (Fin m → F)) (B : ℕ) (M : ℝ)
    (hM : 0 ≤ M)
    (hbad_card : bad.card ≤ B)
    (hgood_bound : ∀ y ∉ bad,
      |∑ t : F, f (Fin.cons t y)| ≤ M * Real.sqrt (Fintype.card F)) :
    |∑ x : Fin (m + 1) → F, f x| ≤
      (B : ℝ) * (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ m * (M * Real.sqrt (Fintype.card F)) := by
  let fiber : (Fin m → F) × F ≃ (Fin (m + 1) → F) :=
    (Equiv.prodComm (Fin m → F) F).trans (Fin.consEquiv (fun _ => F))
  refine abs_sum_fiber_slicing_bound fiber f bad B M hM hbad_card ?_ hgood_bound
  intro y _
  calc |∑ t : F, f (fiber (y, t))|
      ≤ ∑ t : F, |f (fiber (y, t))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : F, (1 : ℝ) := Finset.sum_le_sum (fun t _ => hf _)
    _ = (Fintype.card F : ℝ) := by simp




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem abs_sum_affine_line_slicing_bound {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → F) → ℝ)
    (hf : ∀ x, |f x| ≤ 1)
    (bad : Finset (Fin m → F)) (B : ℕ) (M : ℝ)
    (hM : 0 ≤ M)
    (hbad_card : bad.card ≤ B)
    (hgood_bound : ∀ y ∉ bad,
      |∑ t : F, f (Fin.insertNth i 0 y + t • Pi.single i (1 : F))| ≤
        M * Real.sqrt (Fintype.card F)) :
    |∑ x : Fin (m + 1) → F, f x| ≤
      (B : ℝ) * (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ m * (M * Real.sqrt (Fintype.card F)) := by
  refine abs_sum_fiber_slicing_bound (affineLineEquiv i) f bad B M hM hbad_card ?_ hgood_bound
  intro y _
  calc |∑ t : F, f (affineLineEquiv i (y, t))|
      ≤ ∑ t : F, |f (affineLineEquiv i (y, t))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : F, (1 : ℝ) := Finset.sum_le_sum (fun t _ => hf _)
    _ = (Fintype.card F : ℝ) := by simp






set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem abs_sum_fiber_slicing_schwartz_zippel {m : ℕ} (hm : 1 ≤ m)
    (fiber : (Fin m → F) × F ≃ (Fin (m + 1) → F))
    (f : (Fin (m + 1) → F) → ℝ)
    (hf : ∀ x, |f x| ≤ 1)
    (Q : MvPolynomial (Fin m) F) (hQ : Q ≠ 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hgood_bound : ∀ y : Fin m → F, MvPolynomial.eval y Q ≠ 0 →
      |∑ t : F, f (fiber (y, t))| ≤ M * Real.sqrt (Fintype.card F)) :
    |∑ x : Fin (m + 1) → F, f x| ≤
      (Q.totalDegree : ℝ) * (Fintype.card F : ℝ) ^ m +
        (Fintype.card F : ℝ) ^ m * (M * Real.sqrt (Fintype.card F)) := by
  let bad : Finset (Fin m → F) :=
    (Finset.univ : Finset (Fin m → F)).filter (fun y => MvPolynomial.eval y Q = 0)
  have hbad_card : bad.card ≤ Q.totalDegree * (Fintype.card F) ^ (m - 1) :=
    schwartz_zippel Q hQ
  have h1 := abs_sum_fiber_slicing_bound fiber f bad
    (Q.totalDegree * (Fintype.card F) ^ (m - 1)) M hM hbad_card
    (fun y _ => by
      calc |∑ t : F, f (fiber (y, t))|
          ≤ ∑ t : F, |f (fiber (y, t))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t : F, (1 : ℝ) := Finset.sum_le_sum (fun t _ => hf _)
        _ = (Fintype.card F : ℝ) := by simp)
    (fun y hy => by
      apply hgood_bound y
      intro h0
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
  have hpow : (((Q.totalDegree * (Fintype.card F) ^ (m - 1) : ℕ) : ℝ)) * (Fintype.card F : ℝ) =
      (Q.totalDegree : ℝ) * (Fintype.card F : ℝ) ^ m := by
    push_cast
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
  linarith


end FiberSlicing





section CohomologyInterface









set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
structure KummerCohomologyData {F : Type} [Field F] [Fintype F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (κ : ℕ) where

  trace : ℕ → ℝ

  betti : ℕ → ℕ

  trace_formula :
    (∑ c : Fin m → F, (quadraticChar F (MvPolynomial.eval c P) : ℝ)) =
      ∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i * trace i

  weil_weight_bound : ∀ i ≤ 2 * m,
    |trace i| ≤ (betti i : ℝ) * (Fintype.card F : ℝ) ^ ((i : ℝ) / 2)

  top_vanishing : ∀ i, 2 * m - κ < i → i ≤ 2 * m → betti i = 0

  total_betti_bound :
    ∑ i ∈ Finset.range (2 * m + 1), betti i ≤ 10 ^ (m + P.totalDegree + 1)






set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem total_betti_bound_of_weak_lefschetz {B : ℕ} (m : ℕ) (hm : 1 ≤ m)
    (betti S_pos S_neg chi : ℕ → ℕ)
    (hbetti_eq : ∑ i ∈ Finset.range (2 * m + 1), betti i ≤ S_pos 0 + S_neg 0)
    (hbase : S_pos m ≤ chi m)
    (hstep_neg : ∀ j < m, S_neg j ≤ S_pos (j + 1))
    (hstep_pos : ∀ j < m, S_pos j ≤ S_neg j + chi j)
    (hchi_bound : chi 0 + 2 * ∑ j ∈ Finset.Icc 1 m, chi j ≤ B) :
    ∑ i ∈ Finset.range (2 * m + 1), betti i ≤ B := by
  exact le_trans hbetti_eq
    (le_trans (weak_lefschetz_slicing_bound m hm S_pos S_neg chi hbase hstep_neg hstep_pos)
      hchi_bound)





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem abs_charSum_le_of_kummerCohomologyData {F : Type} [Field F] [Fintype F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) {κ : ℕ} (hκ : κ ≤ 2 * m)
    (data : KummerCohomologyData P κ) :
    |∑ c : Fin m → F, (quadraticChar F (MvPolynomial.eval c P) : ℝ)| ≤
      (10 : ℝ) ^ (m + P.totalDegree + 1) *
        (Fintype.card F : ℝ) ^ ((m : ℝ) - (κ : ℝ) / 2) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq1 : (1 : ℝ) ≤ q := by
    change (1 : ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast (show 1 ≤ Fintype.card F from Fintype.card_pos)
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hterm : ∀ i ∈ Finset.range (2 * m + 1),
      |(-1 : ℝ) ^ i * data.trace i| ≤ (data.betti i : ℝ) * q ^ ((m : ℝ) - (κ : ℝ) / 2) := by
    intro i hi
    have hi_le : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    by_cases htop : 2 * m - κ < i
    · have hb0 : data.betti i = 0 := data.top_vanishing i htop hi_le
      have ht0 := data.weil_weight_bound i hi_le
      rw [hb0] at ht0 ⊢
      simpa using ht0
    · have hi_bound : i ≤ 2 * m - κ := Nat.le_of_not_lt htop
      have hexp : (i : ℝ) / 2 ≤ (m : ℝ) - (κ : ℝ) / 2 := by
        have hcast : (i : ℝ) ≤ ((2 * m - κ : ℕ) : ℝ) := by exact_mod_cast hi_bound
        rw [Nat.cast_sub hκ] at hcast
        push_cast at hcast
        linarith
      calc |data.trace i|
          ≤ (data.betti i : ℝ) * q ^ ((i : ℝ) / 2) := data.weil_weight_bound i hi_le
        _ ≤ (data.betti i : ℝ) * q ^ ((m : ℝ) - (κ : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_left
            · exact Real.rpow_le_rpow_of_exponent_le hq1 hexp
            · positivity
  have hbetti_cast :
      (∑ i ∈ Finset.range (2 * m + 1), (data.betti i : ℝ)) ≤
        (10 : ℝ) ^ (m + P.totalDegree + 1) := by
    rw [← Nat.cast_sum]
    have h := data.total_betti_bound
    exact_mod_cast h
  rw [data.trace_formula]
  calc |∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i * data.trace i|
      ≤ ∑ i ∈ Finset.range (2 * m + 1), |(-1 : ℝ) ^ i * data.trace i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (2 * m + 1),
          (data.betti i : ℝ) * q ^ ((m : ℝ) - (κ : ℝ) / 2) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (2 * m + 1), (data.betti i : ℝ)) * q ^ ((m : ℝ) - (κ : ℝ) / 2) := by
        rw [← Finset.sum_mul]
    _ ≤ (10 : ℝ) ^ (m + P.totalDegree + 1) * q ^ ((m : ℝ) - (κ : ℝ) / 2) := by
        apply mul_le_mul_of_nonneg_right hbetti_cast
        exact Real.rpow_nonneg hq0 _








set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def AffineDiscrCohomologyBound : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ (m : ℕ) (a₁ b₁ : Polynomial F),
    13 ≤ m → a₁ ≠ 0 → b₁.Monic →
    a₁.natDegree + m ≤ b₁.natDegree →
    Nonempty (KummerCohomologyData (affineDiscrMvPoly a₁ b₁ m) (m / 2 - 1)) ∧
    (∀ (a₂ b₂ : Polynomial F),
      a₂ ≠ 0 → b₂.Monic →
      a₁ * b₂ - a₂ * b₁ ≠ 0 →
      a₂.natDegree + m ≤ b₂.natDegree →
      Nonempty (KummerCohomologyData
        (affineDiscrMvPoly a₁ b₁ m * affineDiscrMvPoly a₂ b₂ m) (m / 2 - 1)))






set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem unrestrictedAffineDiscrCharSumBound_of_cohomology
    (hC : AffineDiscrCohomologyBound) :
    UnrestrictedAffineDiscrCharSumBound := by
  intro F _ _ q hodd hq m a₁ b₁ hm ha₁ hb₁ hdeg₁
  obtain ⟨⟨data₁⟩, hdata₂⟩ := hC F hodd hq m a₁ b₁ hm ha₁ hb₁ hdeg₁
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (show 1 ≤ q by omega)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith
  have hκ_le : m / 2 - 1 ≤ 2 * m := by omega
  have hexp : (m : ℝ) - ((m / 2 - 1 : ℕ) : ℝ) / 2 ≤ (3 : ℝ) * m / 4 + 3 := by
    have hk := kappa_exponent_le_three_fourths m (by omega)
    linarith
  have hq_exp : (q : ℝ) ^ ((m : ℝ) - ((m / 2 - 1 : ℕ) : ℝ) / 2) ≤
      (q : ℝ) ^ ((3 : ℝ) * m / 4 + 3) :=
    Real.rpow_le_rpow_of_exponent_le hq1 hexp
  constructor
  ·                                                     
    have hsum_eq :
        (∑ u ∈ polyDegLt F m, (quadraticChar F (a₁ * u + b₁).discr : ℝ)) =
        ∑ c : Fin m → F,
          (quadraticChar F (MvPolynomial.eval c (affineDiscrMvPoly a₁ b₁ m)) : ℝ) := by
      rw [sum_polyDegLt_eq_sum_fin]
      apply Finset.sum_congr rfl
      intro c _
      rw [eval_affineDiscrMvPoly hb₁ hdeg₁ c]
      rfl
    rw [hsum_eq]
    have hcoh := abs_charSum_le_of_kummerCohomologyData (affineDiscrMvPoly a₁ b₁ m) hκ_le data₁
    have htd : (affineDiscrMvPoly a₁ b₁ m).totalDegree ≤ 2 * b₁.natDegree :=
      totalDegree_affineDiscrMvPoly_le_two_mul hb₁ hdeg₁
    have hpow10 : (10 : ℝ) ^ (m + (affineDiscrMvPoly a₁ b₁ m).totalDegree + 1) ≤
        (10 : ℝ) ^ (m + 2 * b₁.natDegree + 1) := by
      apply pow_le_pow_right₀ (by norm_num)
      omega
    calc |∑ c : Fin m → F,
            (quadraticChar F (MvPolynomial.eval c (affineDiscrMvPoly a₁ b₁ m)) : ℝ)|
        ≤ (10 : ℝ) ^ (m + (affineDiscrMvPoly a₁ b₁ m).totalDegree + 1) *
            (q : ℝ) ^ ((m : ℝ) - ((m / 2 - 1 : ℕ) : ℝ) / 2) := hcoh
      _ ≤ (10 : ℝ) ^ (m + 2 * b₁.natDegree + 1) *
            (q : ℝ) ^ ((3 : ℝ) * m / 4 + 3) := by
          exact mul_le_mul hpow10 hq_exp (Real.rpow_nonneg hq0 _) (by positivity)
  ·                                                     
    intro a₂ b₂ ha₂ hb₂ hdet hdeg₂
    obtain ⟨data₂⟩ := hdata₂ a₂ b₂ ha₂ hb₂ hdet hdeg₂
    have hsum_eq :
        (∑ u ∈ polyDegLt F m,
          (quadraticChar F ((a₁ * u + b₁).discr * (a₂ * u + b₂).discr) : ℝ)) =
        ∑ c : Fin m → F,
          (quadraticChar F (MvPolynomial.eval c
            (affineDiscrMvPoly a₁ b₁ m * affineDiscrMvPoly a₂ b₂ m)) : ℝ) := by
      rw [sum_polyDegLt_eq_sum_fin]
      apply Finset.sum_congr rfl
      intro c _
      rw [MvPolynomial.eval_mul, eval_affineDiscrMvPoly hb₁ hdeg₁ c, eval_affineDiscrMvPoly hb₂ hdeg₂ c]
      rfl
    rw [hsum_eq]
    have hcoh := abs_charSum_le_of_kummerCohomologyData
      (affineDiscrMvPoly a₁ b₁ m * affineDiscrMvPoly a₂ b₂ m) hκ_le data₂
    have htd₁ : (affineDiscrMvPoly a₁ b₁ m).totalDegree ≤ 2 * b₁.natDegree :=
      totalDegree_affineDiscrMvPoly_le_two_mul hb₁ hdeg₁
    have htd₂ : (affineDiscrMvPoly a₂ b₂ m).totalDegree ≤ 2 * b₂.natDegree :=
      totalDegree_affineDiscrMvPoly_le_two_mul hb₂ hdeg₂
    have htd : (affineDiscrMvPoly a₁ b₁ m * affineDiscrMvPoly a₂ b₂ m).totalDegree ≤
        2 * (b₁.natDegree + b₂.natDegree) := by
      calc (affineDiscrMvPoly a₁ b₁ m * affineDiscrMvPoly a₂ b₂ m).totalDegree
          ≤ (affineDiscrMvPoly a₁ b₁ m).totalDegree +
              (affineDiscrMvPoly a₂ b₂ m).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ 2 * b₁.natDegree + 2 * b₂.natDegree := Nat.add_le_add htd₁ htd₂
        _ = 2 * (b₁.natDegree + b₂.natDegree) := by ring
    have hpow10 :
        (10 : ℝ) ^ (m + (affineDiscrMvPoly a₁ b₁ m * affineDiscrMvPoly a₂ b₂ m).totalDegree + 1) ≤
        (10 : ℝ) ^ (m + 2 * (b₁.natDegree + b₂.natDegree) + 1) := by
      apply pow_le_pow_right₀ (by norm_num)
      omega
    calc |∑ c : Fin m → F,
            (quadraticChar F (MvPolynomial.eval c
              (affineDiscrMvPoly a₁ b₁ m * affineDiscrMvPoly a₂ b₂ m)) : ℝ)|
        ≤ (10 : ℝ) ^ (m + (affineDiscrMvPoly a₁ b₁ m * affineDiscrMvPoly a₂ b₂ m).totalDegree + 1) *
            (q : ℝ) ^ ((m : ℝ) - ((m / 2 - 1 : ℕ) : ℝ) / 2) := hcoh
      _ ≤ (10 : ℝ) ^ (m + 2 * (b₁.natDegree + b₂.natDegree) + 1) *
            (q : ℝ) ^ ((3 : ℝ) * m / 4 + 3) := by
          exact mul_le_mul hpow10 hq_exp (Real.rpow_nonneg hq0 _) (by positivity)





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem discriminantCharSumEstimate_of_cohomology
    (hC : AffineDiscrCohomologyBound) :
    DiscriminantCharSumEstimate :=
  discriminantCharSumEstimate_of_unrestricted
    (unrestrictedAffineDiscrCharSumBound_of_cohomology hC)





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem affineMobiusEstimate_of_cohomology
    (hC : AffineDiscrCohomologyBound) :
    AffineMobiusEstimate :=
  affineMobiusEstimate_of_discrCharSum
    (discriminantCharSumEstimate_of_cohomology hC)


end CohomologyInterface


end


end PolynomialGoldbach


namespace PolynomialGoldbach






set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem target_of_cohomological_interfaces
    (hSawin : CohomologicalTraceBoundForSawin)
    (hDiscr : AffineDiscrCohomologyBound) : Target :=
  target_of_sawin_and_affine_mobius
    (sawinShortDivisorEstimate_of_cohomological_trace hSawin)
    (affineMobiusEstimate_of_cohomology hDiscr)


end PolynomialGoldbach

end
end
