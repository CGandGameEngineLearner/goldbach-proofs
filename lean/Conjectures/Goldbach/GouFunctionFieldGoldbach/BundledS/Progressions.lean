import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GouSafeMathlibImports

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.FqtBezoutUnitsAndProgressionAvg
section
-- From TwinPrimes/FqtBezoutUnitsAndProgressionAvg by @susuqqim 37ea8a2a7a.

namespace GammaBezoutAux

open scoped BigOperators Classical
open Polynomial Finset

/-! ### Part 1: Bezout uniqueness in K[X] -/

lemma bezout_unique_iff {K : Type} [Field K] (n : ℕ) (f P : Polynomial K)
    (hn : 1 ≤ n) (hf : f.Monic) (hfn : f.natDegree = n) (hP : P.natDegree < n) :
    IsCoprime P f ↔ ∃! z : Polynomial K × Polynomial K,
      z.1.natDegree < n ∧ z.2.natDegree < n ∧ P * z.1 - f * z.2 = 1 := by
  constructor
  · intro hcop
    have ⟨a, b, hab⟩ := hcop
    let u : Polynomial K := a % f
    let q : Polynomial K := a / f
    let v : Polynomial K := -(b + P * q)
    have hdiv : f * q + u = a := EuclideanDomain.div_add_mod a f
    have hu_deg : u.natDegree < n := by
      by_cases hu0 : u = 0
      · rw [hu0, natDegree_zero]; omega
      · have hlt : u.degree < f.degree := Polynomial.degree_mod_lt a hf.ne_zero
        have hnat : u.natDegree < f.natDegree := Polynomial.natDegree_lt_natDegree hu0 hlt
        omega
    have huv : P * u - f * v = 1 := by
      have hu_eq : u = a - f * q := eq_sub_of_add_eq' hdiv
      dsimp only [v]
      rw [hu_eq]
      calc
        P * (a - f * q) - f * -(b + P * q) = a * P + b * f := by ring
        _ = 1 := hab
    have hv_deg : v.natDegree < n := by
      by_cases hv0 : v = 0
      · rw [hv0, natDegree_zero]; omega
      · have hfv : f * v = P * u - 1 := by
          linear_combination -huv
        have hmul : (f * v).natDegree = f.natDegree + v.natDegree :=
          Polynomial.natDegree_mul hf.ne_zero hv0
        have hsub : (P * u - 1).natDegree ≤ max (P * u).natDegree (1 : Polynomial K).natDegree :=
          Polynomial.natDegree_sub_le (P * u) 1
        have hPu : (P * u).natDegree ≤ P.natDegree + u.natDegree :=
          Polynomial.natDegree_mul_le
        have h1 : (1 : Polynomial K).natDegree = 0 := Polynomial.natDegree_one
        rw [hfv] at hmul
        omega
    refine ⟨(u, v), ⟨hu_deg, hv_deg, huv⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨hu', hv', huv'⟩
    dsimp only at hu' hv' huv'
    have hdiff : P * (u' - u) = f * (v' - v) := by
      linear_combination huv' - huv
    have hdvd : f ∣ u' - u := hcop.symm.dvd_of_dvd_mul_left ⟨v' - v, hdiff⟩
    have hu_eq : u' = u := by
      by_contra hne
      have hsub_ne : u' - u ≠ 0 := sub_ne_zero.mpr hne
      have hle : f.natDegree ≤ (u' - u).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hsub_ne
      have hmax : (u' - u).natDegree ≤ max u'.natDegree u.natDegree :=
        Polynomial.natDegree_sub_le u' u
      omega
    have hv_eq : v' = v := by
      have hfv : f * (v' - v) = 0 := by
        rw [← hdiff, hu_eq, sub_self, mul_zero]
      have : v' - v = 0 := (mul_eq_zero.mp hfv).resolve_left hf.ne_zero
      exact sub_eq_zero.mp this
    exact Prod.ext hu_eq hv_eq
  · rintro ⟨⟨u, v⟩, ⟨_, _, huv⟩, _⟩
    dsimp only at huv
    refine ⟨u, -v, ?_⟩
    linear_combination huv

/-! ### Part 2: Binomial identities -/

lemma choose_le_two_pow (m k : ℕ) : Nat.choose m k ≤ 2 ^ m := by
  by_cases hk : k ≤ m
  · have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    calc
      Nat.choose m k ≤ ∑ i ∈ Finset.range (m + 1), Nat.choose m i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      _ = 2 ^ m := Nat.sum_range_choose m
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    exact Nat.zero_le _

lemma binom_part (D n r d k : ℕ) :
    2 ^ (2 * n) * Nat.choose (D + 3 * n + 1) (2 * n + 1) ≤ 2 ^ (D + 5 * n + 1) ∧
    ((Finset.range (d + 1)).sum fun j => Nat.choose (r + j) j) = Nat.choose (r + d + 1) (r + 1) ∧
    ((Finset.univ : Finset (Fin (r + k))).powerset.sum fun s => Nat.choose s.card k) =
      2 ^ r * Nat.choose (r + k) k := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      2 ^ (2 * n) * Nat.choose (D + 3 * n + 1) (2 * n + 1)
          ≤ 2 ^ (2 * n) * 2 ^ (D + 3 * n + 1) :=
            Nat.mul_le_mul_left _ (choose_le_two_pow _ _)
      _ = 2 ^ (2 * n + (D + 3 * n + 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ (D + 5 * n + 1) := by congr 1; omega
  · induction d with
    | zero =>
      simp [Nat.choose_self]
    | succ d ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : Nat.choose (r + d + 1) (r + 1) = Nat.choose (r + d + 1) d := by
        have := Nat.choose_symm_add (a := r + 1) (b := d)
        have heq : r + 1 + d = r + d + 1 := by omega
        rw [heq] at this
        exact this
      have h2 : Nat.choose (r + (d + 1) + 1) (r + 1) = Nat.choose (r + (d + 1) + 1) (d + 1) := by
        have := Nat.choose_symm_add (a := r + 1) (b := d + 1)
        have heq : r + 1 + (d + 1) = r + (d + 1) + 1 := by omega
        rw [heq] at this
        exact this
      rw [h1, h2]
      have h3 : r + (d + 1) = r + d + 1 := by omega
      rw [h3]
      exact (Nat.choose_succ_succ (r + d + 1) d).symm
  · let U : Finset (Fin (r + k)) := Finset.univ
    have hstep : ∀ s ∈ U.powerset,
        Nat.choose s.card k = ∑ t ∈ U.powersetCard k, if t ⊆ s then 1 else 0 := by
      intro s _
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : (U.powersetCard k).filter (fun t => t ⊆ s) = s.powersetCard k := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨_, htcard⟩, hts⟩
          exact ⟨hts, htcard⟩
        · rintro ⟨hts, htcard⟩
          exact ⟨⟨Finset.subset_univ t, htcard⟩, hts⟩
      rw [hfilt, Finset.card_powersetCard]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    have hinner : ∀ t ∈ U.powersetCard k,
        (∑ s ∈ U.powerset, if t ⊆ s then 1 else 0) = 2 ^ r := by
      intro t ht
      rw [Finset.sum_boole, Nat.cast_id]
      have htcard : t.card = k := (Finset.mem_powersetCard.mp ht).2
      have hbij : (U.powerset.filter (fun s => t ⊆ s)).card = (U \ t).powerset.card := by
        refine Finset.card_bij (fun s _ => s \ t) ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_powerset] at hs ⊢
          exact Finset.sdiff_subset_sdiff hs.1 subset_rfl
        · intro s₁ hs₁ s₂ hs₂ h
          simp only [Finset.mem_filter, Finset.mem_powerset] at hs₁ hs₂
          have h1 : s₁ = (s₁ \ t) ∪ t := (Finset.sdiff_union_of_subset hs₁.2).symm
          have h2 : s₂ = (s₂ \ t) ∪ t := (Finset.sdiff_union_of_subset hs₂.2).symm
          rw [h1, h2, h]
        · intro u hu
          simp only [Finset.mem_powerset] at hu
          refine ⟨u ∪ t, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨Finset.subset_univ _, Finset.subset_union_right⟩
          · have hdisj : Disjoint u t :=
              Finset.disjoint_of_subset_left hu Finset.sdiff_disjoint
            exact Finset.union_sdiff_cancel_right hdisj
      rw [hbij, Finset.card_powerset, Finset.card_sdiff, Finset.inter_univ]
      simp only [U, Finset.card_univ, Fintype.card_fin, htcard]
      congr 1
      omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard]
    simp only [U, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring

/-! ### Part 3: von Mangoldt sum over monic polynomials in F_q[X] -/

section Fqt

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def low (d : ℕ) : Finset (Polynomial F) :=
  Finset.univ.image (fun c : Fin d → F =>
    Finset.univ.sum fun i : Fin d => Polynomial.C (c i) * Polynomial.X ^ i.val)

noncomputable def mon (d : ℕ) : Finset (Polynomial F) :=
  (low (F := F) d).image (fun f => Polynomial.X ^ d + f)

noncomputable def sel (s : Finset (Polynomial F)) (p : Polynomial F → Prop) :
    Finset (Polynomial F) :=
  @Finset.filter _ p (fun x => Classical.propDecidable (p x)) s

noncomputable def primes (f : Polynomial F) : Finset (Polynomial F) :=
  sel ((Finset.Icc 1 f.natDegree).biUnion (mon (F := F))) (fun P => Irreducible P ∧ P ∣ f)

noncomputable def Λ (f : Polynomial F) : ℝ :=
  (primes f).sum fun P =>
    @ite ℝ (∃ a : ℕ, 1 ≤ a ∧ f = P ^ a) (Classical.propDecidable _) (P.natDegree : ℝ) 0

omit [Fintype F] [DecidableEq F] in
lemma mem_sel {s : Finset (Polynomial F)} {p : Polynomial F → Prop} {x : Polynomial F} :
    x ∈ sel s p ↔ x ∈ s ∧ p x := by
  simp [sel]

omit [Fintype F] [DecidableEq F] in
lemma polyOfVec_coeff {d : ℕ} (c : Fin d → F) (j : ℕ) :
    (Finset.univ.sum fun i : Fin d => Polynomial.C (c i) * Polynomial.X ^ i.val).coeff j =
      if h : j < d then c ⟨j, h⟩ else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hj : j < d
  · simp only [hj, dite_true]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb
      have : j ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hj, dite_false]
    apply Finset.sum_eq_zero
    intro b _
    have : j ≠ b.val := fun h => hj (h ▸ b.isLt)
    simp [this]

lemma mem_low_iff {d : ℕ} {f : Polynomial F} :
    f ∈ low d ↔ ∀ j ≥ d, f.coeff j = 0 := by
  constructor
  · intro hf j hj
    rcases Finset.mem_image.mp hf with ⟨c, _, rfl⟩
    rw [polyOfVec_coeff]
    exact dite_eq_right_iff.mpr (fun h => by omega)
  · intro hf
    rw [low, Finset.mem_image]
    refine ⟨fun i => f.coeff i.val, Finset.mem_univ _, ?_⟩
    ext j
    rw [polyOfVec_coeff]
    by_cases hj : j < d
    · simp [hj]
    · simp only [hj, dite_false]
      exact (hf j (by omega)).symm

lemma mem_low_iff_degree_lt {d : ℕ} {f : Polynomial F} :
    f ∈ low d ↔ f.degree < (d : WithBot ℕ) := by
  rw [mem_low_iff]
  constructor
  · intro hf
    by_cases hf0 : f = 0
    · rw [hf0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
    · rw [Polynomial.degree_eq_natDegree hf0]
      norm_cast
      by_contra h
      have hge : d ≤ f.natDegree := Nat.le_of_not_lt h
      exact Polynomial.leadingCoeff_ne_zero.mpr hf0 (hf f.natDegree hge)
  · intro hlt j hj
    exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt (by exact_mod_cast hj))

lemma card_low (d : ℕ) : (low (F := F) d).card = (Fintype.card F) ^ d := by
  rw [low, Finset.card_image_of_injective]
  · simp
  · intro c₁ c₂ h
    funext i
    have hc := congr_arg (fun p => p.coeff i.val) h
    simp only [polyOfVec_coeff, i.isLt, dite_true] at hc
    exact hc

lemma mem_mon_iff {d : ℕ} {f : Polynomial F} :
    f ∈ mon d ↔ f.Monic ∧ f.natDegree = d := by
  constructor
  · intro hf
    rcases Finset.mem_image.mp hf with ⟨r, hr, rfl⟩
    have hdeg : r.degree < (Polynomial.X ^ d : Polynomial F).degree := by
      rw [Polynomial.degree_X_pow]
      exact mem_low_iff_degree_lt.mp hr
    refine ⟨?_, ?_⟩
    · exact (Polynomial.monic_X_pow d).add_of_left hdeg
    · rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg, Polynomial.natDegree_X_pow]
  · rintro ⟨hm, hdeg⟩
    rw [mon, Finset.mem_image]
    refine ⟨f - Polynomial.X ^ d, ?_, by ring⟩
    rw [mem_low_iff]
    intro j hj
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    by_cases hjd : j = d
    · subst hjd
      simp [← hdeg, hm.coeff_natDegree]
    · simp only [hjd, ite_false, sub_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma card_mon (d : ℕ) : (mon (F := F) d).card = (Fintype.card F) ^ d := by
  rw [mon, Finset.card_image_of_injective]
  · exact card_low d
  · intro a b h
    exact add_left_cancel h

omit [Fintype F] [DecidableEq F] in
lemma irreducible_natDegree_pos {P : Polynomial F} (hP : Irreducible P) : 1 ≤ P.natDegree := by
  by_contra h
  have h0 : P.natDegree = 0 := by omega
  have hne : P ≠ 0 := hP.ne_zero
  have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
  have hc0 : P.coeff 0 ≠ 0 := by
    intro hc
    apply hne
    rw [hC, hc, map_zero]
  have hu : IsUnit P := by
    rw [hC]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  exact hP.not_isUnit hu

lemma mem_primes_iff {f P : Polynomial F} (hf : f ≠ 0) :
    P ∈ primes f ↔ P.Monic ∧ Irreducible P ∧ P ∣ f := by
  simp only [primes, mem_sel, Finset.mem_biUnion, Finset.mem_Icc, mem_mon_iff]
  constructor
  · rintro ⟨⟨d, ⟨_, _⟩, hPm, _⟩, hPi, hdvd⟩
    exact ⟨hPm, hPi, hdvd⟩
  · rintro ⟨hPm, hPi, hdvd⟩
    refine ⟨⟨P.natDegree, ⟨irreducible_natDegree_pos hPi, Polynomial.natDegree_le_of_dvd hdvd hf⟩,
      hPm, rfl⟩, hPi, hdvd⟩

omit [Fintype F] [DecidableEq F] in
lemma monic_eq_of_irreducible_dvd_pow {P Q : Polynomial F}
    (hPm : P.Monic) (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q)
    {a : ℕ} (hdvd : Q ∣ P ^ a) : Q = P := by
  have hQp : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQi
  have hQP : Q ∣ P := hQp.dvd_of_dvd_pow hdvd
  rcases hQP with ⟨c, hc⟩
  have hcu : IsUnit c := (hPi.isUnit_or_isUnit hc).resolve_left hQi.not_isUnit
  have hassoc : Associated Q P := ⟨hcu.unit, hc.symm⟩
  exact Polynomial.eq_of_monic_of_associated hQm hPm hassoc

lemma primes_pow {P : Polynomial F} (hPm : P.Monic) (hPi : Irreducible P)
    {a : ℕ} (ha : 1 ≤ a) : primes (P ^ a) = {P} := by
  ext Q
  rw [mem_primes_iff (pow_ne_zero a hPm.ne_zero), Finset.mem_singleton]
  constructor
  · rintro ⟨hQm, hQi, hdvd⟩
    exact monic_eq_of_irreducible_dvd_pow hPm hPi hQm hQi hdvd
  · rintro rfl
    exact ⟨hPm, hPi, dvd_pow_self _ (by omega)⟩

lemma lambda_pow {P : Polynomial F} (hPm : P.Monic) (hPi : Irreducible P)
    {a : ℕ} (ha : 1 ≤ a) : Λ (P ^ a) = (P.natDegree : ℝ) := by
  unfold Λ
  rw [primes_pow hPm hPi ha, Finset.sum_singleton]
  have h : ∃ b : ℕ, 1 ≤ b ∧ P ^ a = P ^ b := ⟨a, ha, rfl⟩
  simp [h]

lemma lambda_eq_zero_of_not_prime_pow {f : Polynomial F}
    (h : ¬ ∃ P : Polynomial F, P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 1 ≤ a ∧ f = P ^ a) :
    Λ f = 0 := by
  by_cases hf0 : f = 0
  · subst hf0
    unfold Λ
    apply Finset.sum_eq_zero
    intro P hP
    have hPm : P.Monic := by
      simp only [primes, mem_sel, Finset.mem_biUnion, mem_mon_iff] at hP
      rcases hP.1 with ⟨_, _, hPm, _⟩
      exact hPm
    have hno : ¬ ∃ a : ℕ, 1 ≤ a ∧ (0 : Polynomial F) = P ^ a := by
      rintro ⟨a, _, ha⟩
      exact pow_ne_zero a hPm.ne_zero ha.symm
    simp [hno]
  · unfold Λ
    apply Finset.sum_eq_zero
    intro P hP
    rw [mem_primes_iff hf0] at hP
    have hno : ¬ ∃ a : ℕ, 1 ≤ a ∧ f = P ^ a := fun ⟨a, ha, hfa⟩ =>
      h ⟨P, hP.1, hP.2.1, a, ha, hfa⟩
    simp [hno]

omit [Fintype F] [DecidableEq F] in
lemma exists_monic_irreducible_dvd {f : Polynomial F} (hf : f.Monic) (hdeg : 1 ≤ f.natDegree) :
    ∃ P : Polynomial F, P.Monic ∧ Irreducible P ∧ P ∣ f := by
  have hnu : ¬ IsUnit f := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨Q, hQi, hQdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf.ne_zero
  let c : F := Q.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQi.ne_zero
  let P : Polynomial F := Polynomial.C c⁻¹ * Q
  have hCu : IsUnit (Polynomial.C c⁻¹ : Polynomial F) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))
  have hPm : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hc]
  have hPi : Irreducible P := by
    have hassoc : Associated Q P := ⟨hCu.unit, by simp [P, mul_comm]⟩
    exact hassoc.irreducible hQi
  have hPdvd : P ∣ f := by
    rcases hQdvd with ⟨g, hg⟩
    refine ⟨Polynomial.C c * g, ?_⟩
    calc
      f = Q * g := hg
      _ = (Polynomial.C c⁻¹ * Q) * (Polynomial.C c * g) := by
        rw [← mul_assoc, mul_comm (Polynomial.C c⁻¹) Q, mul_assoc Q, ← map_mul,
          inv_mul_cancel₀ hc, map_one, mul_one]
  exact ⟨P, hPm, hPi, hPdvd⟩

noncomputable def vp (P f : Polynomial F) : ℕ :=
  Nat.findGreatest (fun a => P ^ a ∣ f) f.natDegree

omit [Fintype F] [DecidableEq F] in
lemma pow_dvd_iff_le_vp {P f : Polynomial F} (hPm : P.Monic) (hPi : Irreducible P) (hf : f ≠ 0)
    (a : ℕ) : P ^ a ∣ f ↔ a ≤ vp P f := by
  have hPdeg : 1 ≤ P.natDegree := irreducible_natDegree_pos hPi
  constructor
  · intro hdvd
    have hle : a ≤ f.natDegree := by
      have := Polynomial.natDegree_le_of_dvd hdvd hf
      rw [Polynomial.natDegree_pow' (by rw [hPm.leadingCoeff]; simp)] at this
      nlinarith
    exact Nat.le_findGreatest hle hdvd
  · intro hle
    have hmax : P ^ vp P f ∣ f :=
      Nat.findGreatest_spec (P := fun a => P ^ a ∣ f) (m := 0) (Nat.zero_le f.natDegree) (by simp)
    exact (pow_dvd_pow P hle).trans hmax

lemma vp_pos_of_mem_primes {P f : Polynomial F} (hf : f ≠ 0) (hP : P ∈ primes f) :
    1 ≤ vp P f := by
  rcases (mem_primes_iff hf).mp hP with ⟨hPm, hPi, hdvd⟩
  exact (pow_dvd_iff_le_vp hPm hPi hf 1).mp (by simpa using hdvd)

omit [Fintype F] [DecidableEq F] in
lemma vp_mul_self {P g : Polynomial F} (hPm : P.Monic) (hPi : Irreducible P) (hg : g ≠ 0) :
    vp P (P * g) = vp P g + 1 := by
  have hPg : P * g ≠ 0 := mul_ne_zero hPm.ne_zero hg
  apply le_antisymm
  · by_contra hgt
    have hle : vp P g + 2 ≤ vp P (P * g) := by omega
    have hdvd : P ^ (vp P g + 2) ∣ P * g := (pow_dvd_iff_le_vp hPm hPi hPg _).mpr hle
    have hdvd' : P * P ^ (vp P g + 1) ∣ P * g := by
      rwa [pow_succ'] at hdvd
    have hg_dvd : P ^ (vp P g + 1) ∣ g := (mul_dvd_mul_iff_left hPm.ne_zero).mp hdvd'
    have := (pow_dvd_iff_le_vp hPm hPi hg _).mp hg_dvd
    omega
  · apply (pow_dvd_iff_le_vp hPm hPi hPg _).mp
    rw [pow_succ']
    exact mul_dvd_mul_left P ((pow_dvd_iff_le_vp hPm hPi hg _).mpr le_rfl)

omit [Fintype F] [DecidableEq F] in
lemma vp_mul_ne {P Q g : Polynomial F} (hPm : P.Monic) (hPi : Irreducible P)
    (hQm : Q.Monic) (hQi : Irreducible Q) (hne : Q ≠ P) (hg : g ≠ 0) :
    vp Q (P * g) = vp Q g := by
  have hPg : P * g ≠ 0 := mul_ne_zero hPm.ne_zero hg
  have hQnotP : ¬ Q ∣ P := by
    intro h
    exact hne (monic_eq_of_irreducible_dvd_pow hPm hPi hQm hQi (a := 1) (by simpa using h))
  have hcop : ∀ a : ℕ, IsCoprime (Q ^ a) P := by
    intro a
    apply IsCoprime.pow_left
    exact (hQi.coprime_iff_not_dvd).mpr hQnotP
  apply le_antisymm
  · apply (pow_dvd_iff_le_vp hQm hQi hg _).mp
    have hdvd : Q ^ vp Q (P * g) ∣ P * g :=
      (pow_dvd_iff_le_vp hQm hQi hPg _).mpr le_rfl
    exact (hcop _).dvd_of_dvd_mul_left hdvd
  · apply (pow_dvd_iff_le_vp hQm hQi hPg _).mp
    exact dvd_mul_of_dvd_right ((pow_dvd_iff_le_vp hQm hQi hg _).mpr le_rfl) P

lemma sum_vp_mul_natDegree (n : ℕ) :
    ∀ f : Polynomial F, f.Monic → f.natDegree = n →
      (primes f).sum (fun P => vp P f * P.natDegree) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf hfn
    by_cases hn0 : n = 0
    · subst hn0
      have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hfn
      subst hf1
      have hemp : primes (1 : Polynomial F) = ∅ := by
        ext P
        rw [mem_primes_iff one_ne_zero]
        simp only [Finset.notMem_empty, iff_false, not_and]
        intro _ hPi hdvd
        exact hPi.not_isUnit (isUnit_of_dvd_one hdvd)
      rw [hemp, Finset.sum_empty]
    · have hpos : 1 ≤ f.natDegree := by omega
      obtain ⟨P, hPm, hPi, g, hg⟩ := exists_monic_irreducible_dvd hf hpos
      have hgne : g ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hg
        exact hf.ne_zero hg
      have hgm : g.Monic := by
        have hlc := congr_arg Polynomial.leadingCoeff hg
        rw [hf.leadingCoeff, Polynomial.leadingCoeff_mul, hPm.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hdeg_add : f.natDegree = P.natDegree + g.natDegree := by
        rw [hg, Polynomial.natDegree_mul hPm.ne_zero hgne]
      have hPdeg : 1 ≤ P.natDegree := irreducible_natDegree_pos hPi
      have hg_lt : g.natDegree < n := by omega
      have ihg := ih g.natDegree hg_lt g hgm rfl
      have hprimes_eq : primes f = insert P (primes g) := by
        ext Q
        rw [mem_primes_iff hf.ne_zero, Finset.mem_insert, mem_primes_iff hgne]
        constructor
        · rintro ⟨hQm, hQi, hQdvd⟩
          rw [hg] at hQdvd
          have hQp : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQi
          rcases hQp.dvd_or_dvd hQdvd with hQP | hQg
          · left
            exact monic_eq_of_irreducible_dvd_pow hPm hPi hQm hQi (a := 1) (by simpa using hQP)
          · right
            exact ⟨hQm, hQi, hQg⟩
        · rintro (rfl | ⟨hQm, hQi, hQg⟩)
          · exact ⟨hPm, hPi, ⟨g, hg⟩⟩
          · exact ⟨hQm, hQi, by rw [hg]; exact dvd_mul_of_dvd_right hQg P⟩
      have hrest : ∀ Q ∈ (primes g).erase P, vp Q f * Q.natDegree = vp Q g * Q.natDegree := by
        intro Q hQ
        have hQne : Q ≠ P := (Finset.mem_erase.mp hQ).1
        have hQg : Q ∈ primes g := (Finset.mem_erase.mp hQ).2
        rcases (mem_primes_iff hgne).mp hQg with ⟨hQm, hQi, _⟩
        rw [hg, vp_mul_ne hPm hPi hQm hQi hQne hgne]
      have hvpP : vp P f = vp P g + 1 := by
        rw [hg, vp_mul_self hPm hPi hgne]
      by_cases hPg : P ∈ primes g
      · have hpf : primes f = primes g := by
          rw [hprimes_eq, Finset.insert_eq_of_mem hPg]
        rw [hpf, ← Finset.add_sum_erase _ _ hPg, Finset.sum_congr rfl hrest, hvpP]
        have hsplit := Finset.add_sum_erase (primes g) (fun Q => vp Q g * Q.natDegree) hPg
        rw [← ihg, ← hsplit] at hdeg_add
        nlinarith
      · rw [hprimes_eq, Finset.sum_insert hPg]
        have herase : (primes g).erase P = primes g := Finset.erase_eq_of_notMem hPg
        rw [← herase, Finset.sum_congr rfl hrest, herase, ihg, hvpP]
        have hvp0 : vp P g = 0 := by
          by_contra hne0
          have hdvd1 : P ^ 1 ∣ g := (pow_dvd_iff_le_vp hPm hPi hgne 1).mpr (by omega)
          exact hPg ((mem_primes_iff hgne).mpr ⟨hPm, hPi, by simpa using hdvd1⟩)
        rw [hvp0]
        omega

lemma sum_lambda_monic_divisors {f : Polynomial F} (hf : f.Monic) :
    ((Finset.Icc 1 f.natDegree).sum fun k =>
      (sel (mon (F := F) k) (fun d => d ∣ f)).sum Λ) = (f.natDegree : ℝ) := by
  let divSet : Finset (Polynomial F) :=
    (Finset.Icc 1 f.natDegree).biUnion (fun k => sel (mon (F := F) k) (fun d => d ∣ f))
  have hdisj : ∀ k₁ ∈ Finset.Icc 1 f.natDegree, ∀ k₂ ∈ Finset.Icc 1 f.natDegree,
      k₁ ≠ k₂ → Disjoint (sel (mon (F := F) k₁) (fun d => d ∣ f))
        (sel (mon (F := F) k₂) (fun d => d ∣ f)) := by
    intro k₁ _ k₂ _ hne
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    rw [mem_sel, mem_mon_iff] at hd₁ hd₂
    exact hne (hd₁.1.2.symm.trans hd₂.1.2)
  rw [← Finset.sum_biUnion hdisj]
  let powSet : Finset (Polynomial F) :=
    (primes f).biUnion (fun P => (Finset.Icc 1 (vp P f)).image (fun a => P ^ a))
  have hsub : powSet ⊆ divSet := by
    intro d hd
    simp only [powSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hd
    rcases hd with ⟨P, hP, a, ⟨ha1, havp⟩, rfl⟩
    rcases (mem_primes_iff hf.ne_zero).mp hP with ⟨hPm, hPi, _⟩
    have hdvd : P ^ a ∣ f := (pow_dvd_iff_le_vp hPm hPi hf.ne_zero a).mpr havp
    have hdeg_pos : 1 ≤ (P ^ a).natDegree := by
      rw [Polynomial.natDegree_pow' (by rw [hPm.leadingCoeff]; simp)]
      have := irreducible_natDegree_pos hPi
      nlinarith
    have hdeg_le : (P ^ a).natDegree ≤ f.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hf.ne_zero
    simp only [divSet, Finset.mem_biUnion, Finset.mem_Icc, mem_sel, mem_mon_iff]
    exact ⟨(P ^ a).natDegree, ⟨hdeg_pos, hdeg_le⟩, ⟨hPm.pow a, rfl⟩, hdvd⟩
  have hzero : ∀ d ∈ divSet, d ∉ powSet → Λ d = 0 := by
    intro d hd hnot
    apply lambda_eq_zero_of_not_prime_pow
    rintro ⟨P, hPm, hPi, a, ha1, rfl⟩
    apply hnot
    simp only [divSet, Finset.mem_biUnion, mem_sel] at hd
    rcases hd with ⟨k, _, _, hdvd⟩
    have hPdvd : P ∣ f := (dvd_pow_self P (by omega)).trans hdvd
    have hPmem : P ∈ primes f := (mem_primes_iff hf.ne_zero).mpr ⟨hPm, hPi, hPdvd⟩
    have havp : a ≤ vp P f := (pow_dvd_iff_le_vp hPm hPi hf.ne_zero a).mp hdvd
    simp only [powSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    exact ⟨P, hPmem, a, ⟨ha1, havp⟩, rfl⟩
  rw [← Finset.sum_subset hsub hzero]
  have hdisjP : ∀ P₁ ∈ primes f, ∀ P₂ ∈ primes f, P₁ ≠ P₂ →
      Disjoint ((Finset.Icc 1 (vp P₁ f)).image (fun a => P₁ ^ a))
        ((Finset.Icc 1 (vp P₂ f)).image (fun a => P₂ ^ a)) := by
    intro P₁ hP₁ P₂ hP₂ hne
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    rcases Finset.mem_image.mp hd₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hd₂ with ⟨a₂, ha₂, hEq⟩
    rcases (mem_primes_iff hf.ne_zero).mp hP₁ with ⟨hP₁m, hP₁i, _⟩
    rcases (mem_primes_iff hf.ne_zero).mp hP₂ with ⟨hP₂m, hP₂i, _⟩
    have ha₁' : 1 ≤ a₁ := (Finset.mem_Icc.mp ha₁).1
    have hdvd : P₁ ∣ P₂ ^ a₂ := by
      rw [hEq]
      exact dvd_pow_self P₁ (by omega)
    exact hne (monic_eq_of_irreducible_dvd_pow hP₂m hP₂i hP₁m hP₁i hdvd)
  rw [Finset.sum_biUnion hdisjP]
  have hterm : ∀ P ∈ primes f,
      ((Finset.Icc 1 (vp P f)).image (fun a => P ^ a)).sum Λ =
        ((vp P f * P.natDegree : ℕ) : ℝ) := by
    intro P hP
    rcases (mem_primes_iff hf.ne_zero).mp hP with ⟨hPm, hPi, _⟩
    have hinj : Set.InjOn (fun a : ℕ => P ^ a) (Finset.Icc 1 (vp P f)) := by
      intro a₁ _ a₂ _ hEq
      have hdeg := congr_arg Polynomial.natDegree hEq
      simp only [Polynomial.natDegree_pow' (by rw [hPm.leadingCoeff]; simp)] at hdeg
      have hPdeg := irreducible_natDegree_pos hPi
      nlinarith
    rw [Finset.sum_image hinj]
    have hval : ∀ a ∈ Finset.Icc 1 (vp P f), Λ (P ^ a) = (P.natDegree : ℝ) := by
      intro a ha
      exact lambda_pow hPm hPi (Finset.mem_Icc.mp ha).1
    rw [Finset.sum_congr rfl hval, Finset.sum_const, Nat.card_Icc]
    have : vp P f + 1 - 1 = vp P f := by omega
    rw [this, nsmul_eq_mul, Nat.cast_mul]
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, sum_vp_mul_natDegree f.natDegree f hf rfl]

lemma card_mon_multiples {k n : ℕ} (hkn : k ≤ n) {d : Polynomial F} (hd : d ∈ mon k) :
    (sel (mon (F := F) n) (fun f => d ∣ f)).card = (Fintype.card F) ^ (n - k) := by
  rcases mem_mon_iff.mp hd with ⟨hdm, hdk⟩
  rw [← card_mon (F := F) (n - k)]
  refine Finset.card_bij (fun f _ => f / d) ?_ ?_ ?_
  · intro f hf
    rw [mem_sel, mem_mon_iff] at hf
    rcases hf with ⟨⟨hfm, hfn⟩, ⟨g, hg⟩⟩
    have hdiv : f / d = g := by
      rw [hg, mul_div_cancel_left₀ g hdm.ne_zero]
    rw [hdiv, mem_mon_iff]
    have hgne : g ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hg; exact hfm.ne_zero hg
    refine ⟨?_, ?_⟩
    · have hlc := congr_arg Polynomial.leadingCoeff hg
      rw [hfm.leadingCoeff, Polynomial.leadingCoeff_mul, hdm.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    · have hdeg := congr_arg Polynomial.natDegree hg
      rw [hfn, Polynomial.natDegree_mul hdm.ne_zero hgne, hdk] at hdeg
      omega
  · intro f₁ hf₁ f₂ hf₂ hEq
    rw [mem_sel] at hf₁ hf₂
    rcases hf₁.2 with ⟨g₁, rfl⟩
    rcases hf₂.2 with ⟨g₂, rfl⟩
    rw [mul_div_cancel_left₀ g₁ hdm.ne_zero, mul_div_cancel_left₀ g₂ hdm.ne_zero] at hEq
    rw [hEq]
  · intro g hg
    rcases mem_mon_iff.mp hg with ⟨hgm, hgn⟩
    refine ⟨d * g, ?_, mul_div_cancel_left₀ g hdm.ne_zero⟩
    rw [mem_sel, mem_mon_iff]
    refine ⟨⟨hdm.mul hgm, ?_⟩, dvd_mul_right d g⟩
    rw [Polynomial.natDegree_mul hdm.ne_zero hgm.ne_zero, hdk, hgn]
    omega

lemma sum_weighted_lambda (n : ℕ) :
    ((Finset.Icc 1 n).sum fun k =>
      ((mon (F := F) k).sum Λ) * ((Fintype.card F : ℝ) ^ (n - k))) =
        (n : ℝ) * (Fintype.card F : ℝ) ^ n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hleft : (n : ℝ) * (Fintype.card F : ℝ) ^ n =
      (mon (F := F) n).sum (fun f => (f.natDegree : ℝ)) := by
    have hconst : ∀ f ∈ mon (F := F) n, (f.natDegree : ℝ) = (n : ℝ) := by
      intro f hf
      rw [(mem_mon_iff.mp hf).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_mon, nsmul_eq_mul, Nat.cast_pow,
      mul_comm]
  rw [hleft]
  have hinner : ∀ f ∈ mon (F := F) n,
      (f.natDegree : ℝ) = (Finset.Icc 1 n).sum (fun k =>
        (sel (mon (F := F) k) (fun d => d ∣ f)).sum Λ) := by
    intro f hf
    have hfm : f.Monic := (mem_mon_iff.mp hf).1
    have hfn : f.natDegree = n := (mem_mon_iff.mp hf).2
    rw [← hfn]
    exact (sum_lambda_monic_divisors hfm).symm
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hrewrite : ∀ f ∈ mon (F := F) n,
      (sel (mon (F := F) k) (fun d => d ∣ f)).sum Λ =
        (mon (F := F) k).sum (fun d => if d ∣ f then Λ d else 0) := by
    intro f _
    simp [sel, Finset.sum_filter]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hfilt : (mon (F := F) n).sum (fun f => if d ∣ f then Λ d else 0) =
      ((sel (mon (F := F) n) (fun f => d ∣ f)).card : ℝ) * Λ d := by
    rw [← Finset.sum_filter]
    have heq : (mon (F := F) n).filter (fun f => d ∣ f) =
        sel (mon (F := F) n) (fun f => d ∣ f) := by
      ext f; simp [sel]
    rw [heq, Finset.sum_const, nsmul_eq_mul]
  rw [hfilt, card_mon_multiples hkn hd, Nat.cast_pow, mul_comm]

lemma sum_mon_lambda {n : ℕ} (hn : 1 ≤ n) :
    (mon (F := F) n).sum Λ = (Fintype.card F : ℝ) ^ n := by
  let q : ℝ := (Fintype.card F : ℝ)
  have h1 := sum_weighted_lambda (F := F) n
  have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero, mul_one] at h1
  have h2 := sum_weighted_lambda (F := F) (n - 1)
  have hshift : ((Finset.Icc 1 (n - 1)).sum fun k =>
      ((mon (F := F) k).sum Λ) * q ^ (n - k)) =
      q * ((Finset.Icc 1 (n - 1)).sum fun k =>
        ((mon (F := F) k).sum Λ) * q ^ (n - 1 - k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    have hexp : n - k = (n - 1 - k) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  change (mon (F := F) n).sum Λ + _ = (n : ℝ) * q ^ n at h1
  rw [hshift] at h1
  change ((Finset.Icc 1 (n - 1)).sum fun k => ((mon (F := F) k).sum Λ) * q ^ (n - 1 - k)) =
    ((n - 1 : ℕ) : ℝ) * q ^ (n - 1) at h2
  rw [h2] at h1
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub hn
  have hpow : q * q ^ (n - 1) = q ^ n := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  rw [hcast] at h1
  have : (mon (F := F) n).sum Λ = (n : ℝ) * q ^ n - q * (((n : ℝ) - 1) * q ^ (n - 1)) := by
    linarith
  rw [this]
  calc
    (n : ℝ) * q ^ n - q * (((n : ℝ) - 1) * q ^ (n - 1))
        = (n : ℝ) * q ^ n - ((n : ℝ) - 1) * (q * q ^ (n - 1)) := by ring
    _ = (n : ℝ) * q ^ n - ((n : ℝ) - 1) * q ^ n := by rw [hpow]
    _ = q ^ n := by ring

lemma mod_mem_low {g : Polynomial F} (hg : g.Monic) (f : Polynomial F) :
    f % g ∈ low g.natDegree := by
  rw [mem_low_iff_degree_lt]
  rw [← Polynomial.degree_eq_natDegree hg.ne_zero]
  exact Polynomial.degree_mod_lt f hg.ne_zero

lemma dvd_sub_iff_mod_eq {g : Polynomial F} (hg : g.Monic) {f b : Polynomial F}
    (hb : b ∈ low g.natDegree) : g ∣ f - b ↔ f % g = b := by
  constructor
  · intro hdvd
    have hdiv : g * (f / g) + f % g = f := EuclideanDomain.div_add_mod f g
    have hdvd2 : g ∣ f % g - b := by
      have : f % g - b = (f - b) - g * (f / g) := by linear_combination hdiv
      rw [this]
      exact dvd_sub hdvd (dvd_mul_right g _)
    by_contra hne
    have hne' : f % g - b ≠ 0 := sub_ne_zero.mpr hne
    have hle : g.degree ≤ (f % g - b).degree := Polynomial.degree_le_of_dvd hdvd2 hne'
    have hlt1 : (f % g).degree < g.degree := Polynomial.degree_mod_lt f hg.ne_zero
    have hlt2 : b.degree < g.degree := by
      rw [Polynomial.degree_eq_natDegree hg.ne_zero]
      exact mem_low_iff_degree_lt.mp hb
    have hlt : (f % g - b).degree < g.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hlt1 hlt2)
    exact not_lt_of_ge hle hlt
  · intro heq
    have hdiv : g * (f / g) + f % g = f := EuclideanDomain.div_add_mod f g
    refine ⟨f / g, ?_⟩
    rw [← heq]
    linear_combination -hdiv

omit [Fintype F] [DecidableEq F] in
lemma isCoprime_mod_iff {f g : Polynomial F} : IsCoprime (f % g) g ↔ IsCoprime f g := by
  have hdiv : g * (f / g) + f % g = f := EuclideanDomain.div_add_mod f g
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b - a * (f / g), ?_⟩
    calc
      a * f + (b - a * (f / g)) * g = a * (g * (f / g) + f % g) + (b - a * (f / g)) * g := by
        rw [hdiv]
      _ = a * (f % g) + b * g := by ring
      _ = 1 := hab
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b + a * (f / g), ?_⟩
    calc
      a * (f % g) + (b + a * (f / g)) * g = a * (g * (f / g) + f % g) + b * g := by ring
      _ = a * f + b * g := by rw [hdiv]
      _ = 1 := hab

lemma progression_avg {n : ℕ} (hn : 1 ≤ n) {g : Polynomial F} (hg : g.Monic) :
    let E := (sel (primes g) (fun P => P.natDegree ∣ n)).sum Polynomial.natDegree
    (mon (F := F) n).sum Λ = (Fintype.card F : ℝ) ^ n ∧
    ((sel (low (F := F) g.natDegree) (fun b => IsCoprime b g)).sum fun b =>
      (sel (mon (F := F) n) (fun f => g ∣ f - b)).sum Λ) = (Fintype.card F : ℝ) ^ n - E ∧
    E ≤ g.natDegree := by
  intro E
  refine ⟨sum_mon_lambda hn, ?_, ?_⟩
  · -- Rewrite double sum as sum over coprime f ∈ mon n
    have hdouble :
        ((sel (low (F := F) g.natDegree) (fun b => IsCoprime b g)).sum fun b =>
          (sel (mon (F := F) n) (fun f => g ∣ f - b)).sum Λ) =
        (sel (mon (F := F) n) (fun f => IsCoprime f g)).sum Λ := by
      have hfib : ∀ b ∈ sel (low (F := F) g.natDegree) (fun b => IsCoprime b g),
          sel (mon (F := F) n) (fun f => g ∣ f - b) =
            (sel (mon (F := F) n) (fun f => IsCoprime f g)).filter (fun f => f % g = b) := by
        intro b hb
        rw [mem_sel] at hb
        ext f
        simp only [mem_sel, Finset.mem_filter]
        constructor
        · rintro ⟨hf, hdvd⟩
          have hmod : f % g = b := (dvd_sub_iff_mod_eq hg hb.1).mp hdvd
          exact ⟨⟨hf, isCoprime_mod_iff.mp (hmod ▸ hb.2)⟩, hmod⟩
        · rintro ⟨⟨hf, _⟩, hmod⟩
          exact ⟨hf, (dvd_sub_iff_mod_eq hg hb.1).mpr hmod⟩
      rw [Finset.sum_congr rfl (fun b hb => congr_arg (fun s => s.sum Λ) (hfib b hb))]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f hf
      rw [Finset.sum_ite_eq]
      have hmem : f % g ∈ sel (low (F := F) g.natDegree) (fun b => IsCoprime b g) := by
        rw [mem_sel] at hf ⊢
        exact ⟨mod_mem_low hg f, isCoprime_mod_iff.mpr hf.2⟩
      simp [hmem]
    rw [hdouble]
    -- Split mon n into coprime and non-coprime
    have hsplit : (sel (mon (F := F) n) (fun f => IsCoprime f g)).sum Λ +
        (sel (mon (F := F) n) (fun f => ¬ IsCoprime f g)).sum Λ = (mon (F := F) n).sum Λ := by
      simp only [sel]
      convert Finset.sum_filter_add_sum_filter_not (mon (F := F) n) (fun f => IsCoprime f g) Λ
    -- Compute the non-coprime sum = E
    have hnoncop : (sel (mon (F := F) n) (fun f => ¬ IsCoprime f g)).sum Λ = (E : ℝ) := by
      let S := sel (primes g) (fun P => P.natDegree ∣ n)
      let T := S.image (fun P => P ^ (n / P.natDegree))
      have hTsub : T ⊆ sel (mon (F := F) n) (fun f => ¬ IsCoprime f g) := by
        intro f hf
        rcases Finset.mem_image.mp hf with ⟨P, hP, rfl⟩
        rw [mem_sel] at hP
        rcases (mem_primes_iff hg.ne_zero).mp hP.1 with ⟨hPm, hPi, hPdvd⟩
        have hPdeg := irreducible_natDegree_pos hPi
        have ha1 : 1 ≤ n / P.natDegree := Nat.div_pos (Nat.le_of_dvd (by omega) hP.2) hPdeg
        rw [mem_sel, mem_mon_iff]
        refine ⟨⟨hPm.pow _, ?_⟩, ?_⟩
        · rw [Polynomial.natDegree_pow' (by rw [hPm.leadingCoeff]; simp)]
          exact Nat.div_mul_cancel hP.2
        · rintro ⟨u, v, huv⟩
          have hP1 : P ∣ 1 := by
            rw [← huv]
            exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self P (by omega)) u)
              (dvd_mul_of_dvd_right hPdvd v)
          exact hPi.not_isUnit (isUnit_of_dvd_one hP1)
      have hTzero : ∀ f ∈ sel (mon (F := F) n) (fun f => ¬ IsCoprime f g), f ∉ T → Λ f = 0 := by
        intro f hf hnot
        apply lambda_eq_zero_of_not_prime_pow
        rintro ⟨P, hPm, hPi, a, ha1, rfl⟩
        apply hnot
        rw [mem_sel, mem_mon_iff] at hf
        have hdeg : a * P.natDegree = n := by
          have := hf.1.2
          rwa [Polynomial.natDegree_pow' (by rw [hPm.leadingCoeff]; simp)] at this
        have hPdvdn : P.natDegree ∣ n := ⟨a, by linarith⟩
        have haeq : a = n / P.natDegree := by
          have hPdeg := irreducible_natDegree_pos hPi
          exact Nat.eq_div_of_mul_eq_left (by omega) hdeg
        have hPdvdg : P ∣ g := by
          by_contra hndvd
          have hPcop : IsCoprime P g := (hPi.coprime_iff_not_dvd).mpr hndvd
          exact hf.2 (hPcop.pow_left)
        rw [Finset.mem_image]
        refine ⟨P, ?_, by rw [haeq]⟩
        rw [mem_sel]
        exact ⟨(mem_primes_iff hg.ne_zero).mpr ⟨hPm, hPi, hPdvdg⟩, hPdvdn⟩
      rw [← Finset.sum_subset hTsub hTzero]
      have hinj : Set.InjOn (fun P : Polynomial F => P ^ (n / P.natDegree)) S := by
        intro P₁ hP₁ P₂ hP₂ hEq
        have hP₁' := mem_sel.mp (Finset.mem_coe.mp hP₁)
        have hP₂' := mem_sel.mp (Finset.mem_coe.mp hP₂)
        rcases (mem_primes_iff hg.ne_zero).mp hP₁'.1 with ⟨hP₁m, hP₁i, _⟩
        rcases (mem_primes_iff hg.ne_zero).mp hP₂'.1 with ⟨hP₂m, hP₂i, _⟩
        have ha₁ : 1 ≤ n / P₁.natDegree :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hP₁'.2) (irreducible_natDegree_pos hP₁i)
        dsimp only at hEq
        have hdvd : P₁ ∣ P₂ ^ (n / P₂.natDegree) := by
          rw [← hEq]
          exact dvd_pow_self P₁ (by omega)
        exact monic_eq_of_irreducible_dvd_pow hP₂m hP₂i hP₁m hP₁i hdvd
      rw [Finset.sum_image hinj]
      have hval : ∀ P ∈ S, Λ (P ^ (n / P.natDegree)) = (P.natDegree : ℝ) := by
        intro P hP
        rw [mem_sel] at hP
        rcases (mem_primes_iff hg.ne_zero).mp hP.1 with ⟨hPm, hPi, _⟩
        have ha1 : 1 ≤ n / P.natDegree :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hP.2) (irreducible_natDegree_pos hPi)
        exact lambda_pow hPm hPi ha1
      rw [Finset.sum_congr rfl hval, ← Nat.cast_sum]
    rw [sum_mon_lambda hn, hnoncop] at hsplit
    linarith
  · -- E ≤ g.natDegree
    have hsub : sel (primes g) (fun P => P.natDegree ∣ n) ⊆ primes g := by
      intro P hP
      exact (mem_sel.mp hP).1
    calc
      E ≤ (primes g).sum Polynomial.natDegree :=
        Finset.sum_le_sum_of_subset hsub
      _ ≤ (primes g).sum (fun P => vp P g * P.natDegree) := by
        apply Finset.sum_le_sum
        intro P hP
        have hvp := vp_pos_of_mem_primes hg.ne_zero hP
        exact Nat.le_mul_of_pos_left P.natDegree hvp
      _ = g.natDegree := sum_vp_mul_natDegree g.natDegree g hg rfl

end Fqt

end GammaBezoutAux

theorem GammaProg.FqtBezoutUnitsAndProgressionAvg : (
(∀ (K : Type) [Field K] (n : ℕ) (f P : Polynomial K),
  1 ≤ n → f.Monic → f.natDegree = n → P.natDegree < n →
  (IsCoprime P f ↔ ∃! z : Polynomial K × Polynomial K,
    z.1.natDegree < n ∧ z.2.natDegree < n ∧ P * z.1 - f * z.2 = 1)) ∧
(∀ D n r d k : ℕ,
  2 ^ (2*n) * Nat.choose (D + 3*n + 1) (2*n + 1) ≤ 2 ^ (D + 5*n + 1) ∧
  ((Finset.range (d+1)).sum fun j => Nat.choose (r+j) j) = Nat.choose (r+d+1) (r+1) ∧
  ((Finset.univ : Finset (Fin (r+k))).powerset.sum fun s => Nat.choose s.card k) =
    2 ^ r * Nat.choose (r+k) k) ∧
(∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  let q := Fintype.card F
  let low := fun d : ℕ => Finset.univ.image (fun c : Fin d → F =>
    Finset.univ.sum fun i : Fin d => Polynomial.C (c i) * Polynomial.X ^ i.val)
  let mon := fun d : ℕ => (low d).image (fun f => Polynomial.X ^ d + f)
  let sel := fun (s : Finset (Polynomial F)) (p : Polynomial F → Prop) =>
    @Finset.filter _ p (fun x => Classical.propDecidable (p x)) s
  let primes := fun f : Polynomial F =>
    sel ((Finset.Icc 1 f.natDegree).biUnion mon) (fun P => Irreducible P ∧ P ∣ f)
  let Λ := fun f : Polynomial F => (primes f).sum fun P =>
    @ite ℝ (∃ a : ℕ, 1 ≤ a ∧ f = P ^ a) (Classical.propDecidable _) (P.natDegree : ℝ) 0
  ∀ n : ℕ, 1 ≤ n → ∀ g : Polynomial F, g.Monic →
    let E := (sel (primes g) (fun P => P.natDegree ∣ n)).sum Polynomial.natDegree
    (mon n).sum Λ = (q : ℝ) ^ n ∧
    ((sel (low g.natDegree) (fun b => IsCoprime b g)).sum fun b =>
      (sel (mon n) (fun f => g ∣ f - b)).sum Λ) = (q : ℝ) ^ n - E ∧ E ≤ g.natDegree)
) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ n f P hn hf hfn hP
    exact GammaBezoutAux.bezout_unique_iff n f P hn hf hfn hP
  · intro D n r d k
    exact GammaBezoutAux.binom_part D n r d k
  · intro F _ _ _
    dsimp only
    intro n hn g hg
    exact GammaBezoutAux.progression_avg hn hg

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.FqtPoleDecoupling
section
-- From TwinPrimes/FqtPoleDecoupling by @nero-oss d3ee00bc52.

theorem GammaProg.FqtPoleDecoupling : (∀ (k : ℕ) (α c : Fin k → ℂ) (M C R : ℝ),
  Function.Injective α → (∀ i, α i ≠ 0) → 0 ≤ C → 0 < R →
  (∑ i, ‖c i‖) ≤ M →
  (∀ s : ℕ, 1 ≤ s → ‖∑ i, c i * α i ^ s‖ ≤ C * R ^ s) →
  (∀ i, c i ≠ 0 → ‖α i‖ ≤ R) ∧
  (∀ s : ℕ, 1 ≤ s → ‖∑ i, c i * α i ^ s‖ ≤ M * R ^ s) ∧
  ‖∑ i, c i * α i‖ ≤ M * R) := by
  intro k α c M C R hinj hα0 hC hR hM hbd
  have hnorm_le : ∀ i : Fin k, c i ≠ 0 → ‖α i‖ ≤ R := by
    intro i₀ hci₀
    let S : Finset (Fin k) := Finset.univ.erase i₀
    let P : Polynomial ℂ := ∏ j ∈ S, (Polynomial.X - Polynomial.C (α j))
    have hPeval_ne : P.eval (α i₀) ≠ 0 := by
      change Polynomial.evalRingHom (α i₀) P ≠ 0
      simp only [P, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C]
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      rw [Finset.mem_erase] at hj
      exact sub_ne_zero.mpr (fun h => hj.1 (hinj h).symm)
    have hPeval_zero : ∀ j : Fin k, j ≠ i₀ → P.eval (α j) = 0 := by
      intro j hj
      change Polynomial.evalRingHom (α j) P = 0
      simp only [P, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) (sub_self _)
    let D := P.natDegree + 1
    let K : ℝ := ∑ r ∈ Finset.range D, ‖P.coeff r‖ * C * R ^ r
    have hkey : ∀ s : ℕ, 1 ≤ s → ‖c i₀ * P.eval (α i₀)‖ * ‖α i₀‖ ^ s ≤ K * R ^ s := by
      intro s hs
      have hcomb :
          c i₀ * P.eval (α i₀) * α i₀ ^ s =
            ∑ r ∈ Finset.range D, P.coeff r * (∑ j : Fin k, c j * α j ^ (s + r)) := by
        calc
          c i₀ * P.eval (α i₀) * α i₀ ^ s
              = ∑ j : Fin k, c j * P.eval (α j) * α j ^ s := by
                rw [Finset.sum_eq_single i₀]
                · intro j _ hj
                  rw [hPeval_zero j hj, mul_zero, zero_mul]
                · intro hi; exact absurd (Finset.mem_univ i₀) hi
          _ = ∑ j : Fin k, c j * (∑ r ∈ Finset.range D, P.coeff r * α j ^ r) * α j ^ s := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [Polynomial.eval_eq_sum_range]
          _ = ∑ j : Fin k, ∑ r ∈ Finset.range D, P.coeff r * (c j * α j ^ (s + r)) := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [pow_add]; ring
          _ = ∑ r ∈ Finset.range D, ∑ j : Fin k, P.coeff r * (c j * α j ^ (s + r)) :=
                Finset.sum_comm
          _ = ∑ r ∈ Finset.range D, P.coeff r * (∑ j : Fin k, c j * α j ^ (s + r)) := by
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.mul_sum]
      calc
        ‖c i₀ * P.eval (α i₀)‖ * ‖α i₀‖ ^ s
            = ‖c i₀ * P.eval (α i₀) * α i₀ ^ s‖ := by simp only [norm_mul, norm_pow]
        _ = ‖∑ r ∈ Finset.range D, P.coeff r * (∑ j : Fin k, c j * α j ^ (s + r))‖ := by rw [hcomb]
        _ ≤ ∑ r ∈ Finset.range D, ‖P.coeff r * (∑ j : Fin k, c j * α j ^ (s + r))‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range D, (‖P.coeff r‖ * C * R ^ r) * R ^ s := by
              refine Finset.sum_le_sum (fun r _ => ?_)
              rw [norm_mul]
              have h1 := hbd (s + r) (by omega)
              calc
                ‖P.coeff r‖ * ‖∑ j : Fin k, c j * α j ^ (s + r)‖
                    ≤ ‖P.coeff r‖ * (C * R ^ (s + r)) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
                _ = (‖P.coeff r‖ * C * R ^ r) * R ^ s := by rw [pow_add]; ring
        _ = K * R ^ s := by rw [← Finset.sum_mul]
    by_contra hgt
    push Not at hgt
    have hcoeff_pos : 0 < ‖c i₀ * P.eval (α i₀)‖ := norm_pos_iff.mpr (mul_ne_zero hci₀ hPeval_ne)
    have hratio : 1 < ‖α i₀‖ / R := (one_lt_div hR).mpr hgt
    obtain ⟨s, hs⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt hratio).eventually
        (Filter.eventually_gt_atTop (K / ‖c i₀ * P.eval (α i₀)‖))).exists
    have hs1 : 1 ≤ s + 1 := Nat.succ_le_succ (Nat.zero_le s)
    have hpow_gt : K / ‖c i₀ * P.eval (α i₀)‖ < (‖α i₀‖ / R) ^ (s + 1) := by
      calc
        K / ‖c i₀ * P.eval (α i₀)‖ < (‖α i₀‖ / R) ^ s := hs
        _ ≤ (‖α i₀‖ / R) ^ (s + 1) := by
            rw [pow_succ]
            exact le_mul_of_one_le_right (pow_nonneg (by positivity) s) hratio.le
    have hpow_le : (‖α i₀‖ / R) ^ (s + 1) ≤ K / ‖c i₀ * P.eval (α i₀)‖ := by
      rw [div_pow, div_le_div_iff₀ (pow_pos hR (s + 1)) hcoeff_pos]
      have h1 := hkey (s + 1) hs1
      linarith
    linarith
  have hpart2 : ∀ s : ℕ, 1 ≤ s → ‖∑ i, c i * α i ^ s‖ ≤ M * R ^ s := by
    intro s _
    calc
      ‖∑ i, c i * α i ^ s‖ ≤ ∑ i, ‖c i * α i ^ s‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖c i‖ * R ^ s := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            by_cases hci : c i = 0
            · simp [hci]
            · rw [norm_mul, norm_pow]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm_le i hci) s) (norm_nonneg _)
      _ = (∑ i, ‖c i‖) * R ^ s := (Finset.sum_mul _ _ _).symm
      _ ≤ M * R ^ s := mul_le_mul_of_nonneg_right hM (pow_nonneg hR.le s)
  refine ⟨hnorm_le, hpart2, ?_⟩
  simpa using hpart2 1 le_rfl

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Progressions
section
-- From Goldbach/TgfqtShort/Progressions by @lovelytoady 354e3d8172.

/-
Progression sums, extension fields, and exponential polynomials.

Repeated bases are combined and zero bases discarded at positive times before
applying the pole bound. We keep the missing weight in the progression average
and connect the finite sums with the two finite support sums in the statement.
-/

noncomputable section
namespace GammaProg.RH

section
open Finset
open scoped Classical

section Merge

variable {ι : Type} (s : Finset ι) (α c : ι → ℂ)

def roots : Finset ℂ := (s.image α).erase 0

def coeff (z : ℂ) : ℂ := ∑ i ∈ s, if α i = z then c i else 0

theorem merge_sum {r : ℕ} (hr : 1 ≤ r) :
    ∑ z ∈ roots s α, coeff s α c z * z^r = ∑ i ∈ s, c i * α i ^ r := by
  simp only [coeff, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_ite_eq]
  by_cases h : α i = 0
  · simp [h, zero_pow (show r ≠ 0 by omega)]
  · exact ite_eq_left (Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem α hi⟩)

theorem merge_mass :
    ∑ z ∈ roots s α, ‖coeff s α c z‖ ≤ ∑ i ∈ s, ‖c i‖ := by
  calc
    _ ≤ ∑ z ∈ roots s α, ∑ i ∈ s, ‖if α i = z then c i else (0:ℂ)‖ :=
      Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [apply_ite (fun x : ℂ => ‖x‖), norm_zero, Finset.sum_ite_eq]
      split
      · exact le_rfl
      · exact norm_nonneg _

theorem poles_unmerged {M C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hM : ∑ i ∈ s, ‖c i‖ ≤ M)
    (h : ∀ r : ℕ, 1 ≤ r → ‖∑ i ∈ s, c i * α i ^ r‖ ≤ C * R ^ r) :
    ∀ r : ℕ, 1 ≤ r → ‖∑ i ∈ s, c i * α i ^ r‖ ≤ M * R ^ r := by
  let t := roots s α
  let e := (Fintype.equivFin ↥t).symm
  let v := fun i => (e i).val
  have hv : Function.Injective v := Subtype.val_injective.comp e.injective
  have hv0 : ∀ i, v i ≠ 0 := fun i => (Finset.mem_erase.mp (e i).property).1
  have transfer {β : Type} [AddCommMonoid β] (f : ℂ → β) :
      (∑ i, f (v i)) = ∑ z ∈ t, f z := by
    calc
      _ = ∑ z : ↥t, f z.val := Equiv.sum_comp e (fun z => f z.val)
      _ = ∑ z ∈ t, f z := Finset.sum_attach t f
  let w := fun i => coeff s α c (v i)
  have he (r : ℕ) (hr : 1 ≤ r) :
      (∑ i, w i * v i ^ r) = ∑ i ∈ s, c i * α i ^ r :=
    (transfer (fun z => coeff s α c z * z ^ r)).trans (merge_sum s α c hr)
  have hw : ∑ i, ‖w i‖ ≤ M :=
    (transfer (fun z => ‖coeff s α c z‖)).le.trans ((merge_mass s α c).trans hM)
  have hh (r : ℕ) (hr : 1 ≤ r) : ‖∑ i, w i * v i ^ r‖ ≤ C * R ^ r := by
    rw [he r hr]
    exact h r hr
  have key := GammaProg.FqtPoleDecoupling _ v w M C R hv hv0 hC hR hw hh
  intro r hr
  rw [← he r hr]
  exact key.2.1 r hr

end Merge

theorem from_traces {T : ℕ → ℝ} {M C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hbound : ∀ r : ℕ, 1 ≤ r → |T r| ≤ C * R ^ r)
    {ι : Type} (s : Finset ι) (α c : ι → ℂ) (hM : ∑ i ∈ s, ‖c i‖ ≤ M)
    (hexp : ∀ r : ℕ, 1 ≤ r → (T r : ℂ) = ∑ i ∈ s, c i * α i ^ r) :
    ∀ r : ℕ, 1 ≤ r → |T r| ≤ M * R ^ r := by
  have he (r : ℕ) (hr : 1 ≤ r) : ‖∑ i ∈ s, c i * α i ^ r‖ = |T r| := by
    rw [← hexp r hr, Complex.norm_real, Real.norm_eq_abs]
  have hk := poles_unmerged s α c hC hR hM fun r hr => (he r hr).le.trans (hbound r hr)
  exact fun r hr => (he r hr).ge.trans (hk r hr)

end

section
open Polynomial Finset GammaBezoutAux
open scoped Classical ComplexConjugate
section

def eulerFactor (z : ℂ) : ℂ[X] := 1 - C z * X

theorem euler_prod_succ (Q : ℂ[X]) (z : ℂ) (n : ℕ) :
    (Q * eulerFactor z).coeff (n+1) = Q.coeff (n+1) - Q.coeff n * z := by
  rw [eulerFactor, mul_sub, mul_one, ← mul_assoc, coeff_sub, coeff_mul_X, coeff_mul_C]

theorem euler_partial (Q : ℂ[X]) (z : ℂ) (n : ℕ) :
    ∑ k ∈ range (n+1), z^(k+1) * (Q * eulerFactor z).coeff (n-k) = z * Q.coeff n := by
  induction n with
  | zero => simp [eulerFactor]
  | succ n ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero, euler_prod_succ]
    simp only [Nat.add_sub_add_right]
    have he : (∑ k ∈ range (n+1), z ^ (k+1+1) * (Q * eulerFactor z).coeff (n-k)) =
        z * (z * Q.coeff n) := by
      conv_rhs => rw [← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ' z (k+1), mul_assoc]
    rw [he]
    ring

theorem euler_column (Q : ℂ[X]) (z : ℂ) (n : ℕ) :
    ∑ k ∈ Icc 1 (n+1), -z^k * (Q * eulerFactor z).coeff (n+1-k) =
      (Q * derivative (eulerFactor z)).coeff n := by
  have h : derivative (eulerFactor z) = -C z := by simp [eulerFactor]
  rw [h, mul_neg, coeff_neg, coeff_mul_C, mul_comm (Q.coeff n) z, ← euler_partial,
    ← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij (fun k _ => k+1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_range] at hk
    rw [mem_Icc]
    omega
  · exact fun _ _ _ _ h => Nat.add_right_cancel h
  · intro k hk
    rw [mem_Icc] at hk
    exact ⟨k-1, mem_range.mpr (by omega), by omega⟩
  · intro k _
    rw [Nat.add_sub_add_right, neg_mul]

def powers {r : ℕ} (α : Fin r → ℂ) (k : ℕ) : ℂ := ∑ i, -(α i)^k

theorem newton_identity {r : ℕ} {α : Fin r → ℂ} {P : ℂ[X]}
    (he : P = ∏ i, eulerFactor (α i)) (n : ℕ) :
    (∑ k ∈ Icc 1 (n+1), powers α k * P.coeff (n+1-k)) = ((n+1:ℕ):ℂ) * P.coeff (n+1) := by
  have h (i : Fin r) (_ : i ∈ univ) :
      (∑ k ∈ Icc 1 (n+1), -(α i)^k * P.coeff (n+1-k)) =
        ((∏ j ∈ univ.erase i, eulerFactor (α j)) * derivative (eulerFactor (α i))).coeff n := by
    rw [← euler_column, Finset.prod_erase_mul _ _ (mem_univ i), he]
  simp only [powers, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl h, ← finsetSum_coeff, ← derivative_prod_finset,
    ← he, coeff_derivative, Nat.cast_succ, mul_comm]

theorem prod_as_fin {M : Type} [CommMonoid M] (w : Multiset ℂ) (f : ℂ → M) :
    ∃ r : ℕ, r = w.card ∧ ∃ β : Fin r → ℂ,
      (w.map f).prod = ∏ i, f (β i) ∧ ∀ i, β i ∈ w := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep w
  change ∃ r : ℕ, r = (l:Multiset ℂ).card ∧ ∃ β : Fin r → ℂ, _
  refine ⟨l.length, rfl, l.get, ?_, fun i => List.get_mem l i⟩
  change (Multiset.map f (l : Multiset ℂ)).prod = _
  rw [Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
  have h : List.ofFn (fun i => f (l.get i)) = l.map f := by
    have hm := congrArg (List.map f) (List.ofFn_get l)
    rw [List.map_ofFn] at hm
    exact hm
  rw [h]

theorem factor_polynomial {P : ℂ[X]} (hP : P.coeff 0 = 1) :
    ∃ r : ℕ, r = P.natDegree ∧ ∃ α : Fin r → ℂ, P = ∏ i, eulerFactor (α i) := by
  have hs := IsAlgClosed.splits P
  obtain ⟨r, hr, β, hb, hm⟩ := prod_as_fin P.roots (fun x => X - C x)
  refine ⟨r, hr.trans hs.natDegree_eq_card_roots.symm, (fun i => (β i)⁻¹), ?_⟩
  have hP0 : P.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hP]
  have hp : P ≠ 0 := by intro h; simp [h] at hP0
  have hfactor (i : Fin r) : X - C (β i) = C (-(β i)) * eulerFactor (β i)⁻¹ := by
    have hne : β i ≠ 0 := by
      intro h
      have hroot := (Polynomial.mem_roots hp).mp (hm i)
      rw [Polynomial.IsRoot, h, hP0] at hroot
      exact one_ne_zero hroot
    rw [eulerFactor, mul_sub, mul_one, ← mul_assoc, ← C_mul]
    simp [hne]
    ring
  have he := hs.eq_prod_roots
  rw [hb] at he
  simp_rw [hfactor] at he
  rw [Finset.prod_mul_distrib, ← mul_assoc, ← map_prod, ← map_mul] at he
  have hc := congrArg (fun F : ℂ[X] => F.eval 0) he
  simp [hP0, eval_prod, eulerFactor] at hc
  nth_rw 1 [he]
  rw [← hc, C_1, one_mul]

end

section

theorem positive_poles {r : ℕ} {β : Fin r → ℂ} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖powers β n‖ ≤ C * R^n) (i : Fin r) : ‖β i‖ ≤ R := by
  let t := roots univ β
  let e := (Fintype.equivFin ↥t).symm
  let v := fun j => (e j).val
  let w := fun j => coeff univ β (fun _ => 1) (v j)
  have hv : Function.Injective v := Subtype.val_injective.comp e.injective
  have hv0 : ∀ j, v j ≠ 0 := fun j => (mem_erase.mp (e j).property).1
  have hw (j) : w j ≠ 0 := by
    have hj := (mem_erase.mp (e j).property).2
    obtain ⟨l, _, hl⟩ := mem_image.mp hj
    have hp : 0 < (univ.filter fun i => β i = v j).card :=
      card_pos.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, hl⟩⟩
    unfold w coeff
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hp.ne'
  have hs (n : ℕ) (hn : 1 ≤ n) : ‖∑ j, w j * v j ^ n‖ ≤ C * R^n := by
    have ht : (∑ j, w j * v j^n) = ∑ z ∈ t, coeff univ β (fun _ => 1) z * z^n := by
      exact (Equiv.sum_comp e (fun z => coeff univ β (fun _ => 1) z.val * z.val^n)).trans
        (Finset.sum_attach t (fun z => coeff univ β (fun _ => 1) z * z^n))
    rw [ht, show t = roots univ β from rfl, merge_sum _ _ _ hn]
    simpa only [powers, one_mul, Finset.sum_neg_distrib, norm_neg] using hb n hn
  have h := (GammaProg.FqtPoleDecoupling _ v w _ C R hv hv0 hC hR
    le_rfl hs).1
  by_cases hi : β i = 0
  · rw [hi, norm_zero]
    exact hR.le
  have ht : β i ∈ t := mem_erase.mpr ⟨hi, mem_image_of_mem β (mem_univ _)⟩
  obtain ⟨j, hj⟩ := e.surjective ⟨β i, ht⟩
  have he : v j = β i := congrArg Subtype.val hj
  rw [← he]
  exact h j (hw j)

theorem ray_poles {r d : ℕ} (hd : 1 ≤ d) {α : Fin r → ℂ}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (h : ∀ s : ℕ, 1 ≤ s → ‖powers α (d*s)‖ ≤ C * R^(d*s)) :
    ∀ i, ‖α i‖ ≤ R := by
  let β := fun i => α i ^ d
  have hh (s : ℕ) (hs : 1 ≤ s) : ‖powers β s‖ ≤ C * (R^d)^s := by
    simpa only [powers, β, pow_mul] using h s hs
  intro i
  have ht := positive_poles hC (pow_pos hR d) hh i
  unfold β at ht
  rw [norm_pow] at ht
  exact le_of_pow_le_pow_left₀ (by omega : d ≠ 0) hR.le ht

theorem bound_powers {r : ℕ} {α : Fin r → ℂ} {R : ℝ} (h : ∀ i, ‖α i‖ ≤ R) (n : ℕ) :
    ‖powers α n‖ ≤ r * R^n := by
  calc
    _ ≤ ∑ i, ‖-(α i)^n‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin r, R^n := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_neg, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h i) n
    _ = _ := by simp

end

end

section
open Real

/- Numerical bounds for the fixed logarithmic saving. -/

def saving (q : ℝ) (p : ℕ) : ℝ :=
  Real.logb q (Real.sqrt q / (600 * Real.exp 1 * p)) / 2

def radius (q : ℝ) (d : ℕ) : ℝ :=
  q ^ (((d : ℝ) + 1) / 2)

theorem degree_window {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ 101*n/200) :
    2 ≤ n ∧ m < n ∧ 99*n ≤ 200*(n-m) ∧ 49*n ≤ 100*(n-m) ∧
    5*n ≤ 11*(n-m) ∧ n ≤ 3*(n-m) := by
  omega

theorem base_lower {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (4608 : ℝ) < 600 * Real.exp 1 * p := by
  have h2 := hp.two_le
  obtain ⟨k, hk⟩ := ho
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have he := Real.exp_one_gt_d9
  calc
    (4608 : ℝ) < 600 * Real.exp 1 * 3 := by linarith only [he]
    _ ≤ 600 * Real.exp 1 * p := by gcongr

theorem saving_bounds {p : ℕ} {q : ℝ} (hp : p.Prime) (ho : Odd p)
    (h : (600 * Real.exp 1 * p : ℝ) ^ 2 < q) :
    1 < q ∧ 0 < saving q p ∧ saving q p < 1 / 4 := by
  have hb := base_lower hp ho
  have h1 : (1 : ℝ) < 600 * Real.exp 1 * p := by linarith only [hb]
  have h0 := zero_lt_one.trans h1
  have hq : 1 < q := by nlinarith only [h1, h]
  have hq0 := zero_lt_one.trans hq
  have hs : 600 * Real.exp 1 * p < Real.sqrt q := Real.lt_sqrt_of_sq_lt h
  have hr : 1 < Real.sqrt q / (600 * Real.exp 1 * p) := (one_lt_div h0).mpr hs
  have hu : Real.sqrt q / (600 * Real.exp 1 * p) < Real.sqrt q :=
    div_lt_self (Real.sqrt_pos.2 hq0) h1
  refine ⟨hq, div_pos (Real.logb_pos hq hr) (by norm_num), ?_⟩
  have hl := Real.logb_lt_logb hq (zero_lt_one.trans hr) hu
  rw [Real.sqrt_eq_rpow, Real.logb_rpow hq0 hq.ne'] at hl
  unfold saving
  rw [Real.sqrt_eq_rpow]
  linarith only [hl]

theorem target_base {p : ℕ} {q : ℝ} (hp : p.Prime) (ho : Odd p)
    (h : (600 * Real.exp 1 * p : ℝ) ^ 2 < q) :
    4608 * Real.sqrt q ≤ q ^ (1 - saving q p) := by
  obtain ⟨hq, hd, _⟩ := saving_bounds hp ho h
  have hq0 := zero_lt_one.trans hq
  let A := 600 * Real.exp 1 * (p : ℝ)
  have hA : 4608 < A := base_lower hp ho
  have hA0 : 0 < A := by linarith only [hA]
  have hs := Real.sqrt_pos.2 hq0
  have he : 2 * saving q p = Real.logb q (Real.sqrt q / A) := by
    unfold saving A
    ring
  calc
    4608 * Real.sqrt q ≤ A * Real.sqrt q :=
      mul_le_mul_of_nonneg_right hA.le hs.le
    _ = q ^ (1 - 2 * saving q p) := by
      rw [he, Real.rpow_sub hq0, Real.rpow_one, Real.rpow_logb hq0 hq.ne' (div_pos hs hA0)]
      rw [eq_div_iff (div_pos hs hA0).ne']
      calc
        A * Real.sqrt q * (Real.sqrt q / A) = (Real.sqrt q)^2 := by field_simp
        _ = q := Real.sq_sqrt hq0.le
    _ ≤ q ^ (1 - saving q p) :=
      Real.rpow_le_rpow_of_exponent_le hq.le (by linarith only [hd])

theorem linear_budget {n d : ℕ} (hnd : n ≤ 3*d) :
    (n : ℝ) ≤ 24 * (9/8 : ℝ)^d := by
  have hn : (n : ℝ) ≤ 3 * d := by exact_mod_cast hnd
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1/8 by norm_num) d
  rw [show (1:ℝ) + 1/8 = 9/8 by norm_num] at hb
  linarith only [hn, hb]

theorem radius_eq {q : ℝ} (hq : 0 < q) (d : ℕ) :
    radius q d = Real.sqrt q * (Real.sqrt q)^d := by
  unfold radius
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hq.le, ← Real.rpow_add hq]
  congr 1
  ring

theorem absorb_loss {q : ℝ} {p n m : ℕ} (hp : p.Prime) (ho : Odd p)
    (h : (600 * Real.exp 1 * p : ℝ)^2 < q) (hmn : m ≤ 101*n/200) :
    (m : ℝ) ≤ 24 * q ^ ((1 - saving q p) * ((n-m : ℕ) : ℝ)) := by
  have hq := (saving_bounds hp ho h).1
  have hq0 := zero_lt_one.trans hq
  have hs : 1 ≤ Real.sqrt q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.one_le_rpow hq.le (by norm_num)
  have ht : (9/8:ℝ) ≤ q ^ (1 - saving q p) :=
    le_trans (by linarith only [hs]) (target_base hp ho h)
  rw [Real.rpow_mul_natCast hq0.le]
  exact le_trans (linear_budget (n := m) (d := n-m) (by omega))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht _) (by norm_num))

end

section
open Polynomial Finset GammaBezoutAux
section
open scoped Classical

/- The average over units has a missing term. -/

section

variable {K : Type} [Field K]

def weight (f : Polynomial K) : ℝ :=
  ∑ᶠ P : Polynomial K,
    if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a
    then (P.natDegree : ℝ) else 0

def original (n : ℕ) (g a : Polynomial K) : ℝ :=
  ∑ᶠ f : Polynomial K, if (f.Monic ∧ f.natDegree = n) ∧ g ∣ f - a then weight f else 0

def phi (g : Polynomial K) : ℝ :=
  (Set.ncard {a : Polynomial K | a.degree < g.degree ∧ IsCoprime a g} : ℝ)

theorem congr_mod (g f a : Polynomial K) :
    g ∣ f - (a % g) ↔ g ∣ f - a := by
  have he := EuclideanDomain.div_add_mod a g
  have h : f - a % g = f - a + g * (a / g) := by linear_combination -he
  rw [h]
  exact dvd_add_left (dvd_mul_right g (a / g))

theorem rep_coprime (g a : Polynomial K) :
    IsCoprime (a % g) g ↔ IsCoprime a g :=
  isCoprime_mod_iff

variable [Fintype K] [DecidableEq K]

def reps (g : Polynomial K) : Finset (Polynomial K) :=
  sel (low g.natDegree) (fun a => IsCoprime a g)

def ap (n : ℕ) (g a : Polynomial K) : ℝ :=
  (sel (mon n) (fun f => g ∣ f - a)).sum Λ

def missing (n : ℕ) (g : Polynomial K) : ℕ :=
  (sel (primes g) (fun P => P.natDegree ∣ n)).sum Polynomial.natDegree

theorem mem_reps {a g : Polynomial K} (hg : g.Monic) :
    a ∈ reps g ↔ a.degree < g.degree ∧ IsCoprime a g := by
  rw [reps, mem_sel, mem_low_iff_degree_lt, Polynomial.degree_eq_natDegree hg.ne_zero]

theorem rep_mem {a g : Polynomial K} (hg : g.Monic) (ha : IsCoprime a g) :
    a % g ∈ reps g :=
  (mem_reps hg).mpr ⟨degree_mod_lt _ hg.ne_zero, (rep_coprime g a).mpr ha⟩

theorem reps_nonempty {g : Polynomial K} (hg : g.Monic) : (reps g).Nonempty :=
  ⟨1 % g, rep_mem hg isCoprime_one_left⟩

theorem phi_eq_card {g : Polynomial K} (hg : g.Monic) : phi g = ((reps g).card : ℝ) := by
  have he : {a : Polynomial K | a.degree < g.degree ∧ IsCoprime a g} = (reps g : Set _) := by
    ext a
    exact (mem_reps hg).symm
  rw [phi, he, Set.ncard_coe_finset]

theorem phi_one_le {g : Polynomial K} (hg : g.Monic) : 1 ≤ phi g := by
  rw [phi_eq_card hg]
  exact_mod_cast Finset.card_pos.mpr (reps_nonempty hg)

theorem phi_pos {g : Polynomial K} (hg : g.Monic) : 0 < phi g :=
  lt_of_lt_of_le zero_lt_one (phi_one_le hg)

theorem weight_eq {f : Polynomial K} (hf : f ≠ 0) : weight f = Λ f := by
  unfold weight Λ
  rw [finsum_eq_sum_of_support_subset _ (s := primes f)]
  · refine Finset.sum_congr rfl fun P hP => ?_
    obtain ⟨hm, hi, _⟩ := (mem_primes_iff hf).mp hP
    simp only [hm, hi, true_and, Nat.succ_le_iff]
  · intro P hP
    have ht : P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a := by
      by_contra hn
      exact hP (ite_eq_right hn)
    obtain ⟨hm, hi, i, hpos, he⟩ := ht
    exact (mem_primes_iff hf).mpr ⟨hm, hi, he.symm ▸ dvd_pow_self _ hpos.ne'⟩

theorem original_eq (n : ℕ) (g a : Polynomial K) : original n g a = ap n g a := by
  unfold original ap
  rw [finsum_eq_sum_of_support_subset _ (s := sel (mon n) (fun f => g ∣ f - a))]
  · refine Finset.sum_congr rfl fun f hf => ?_
    obtain ⟨hmon, hdvd⟩ := mem_sel.mp hf
    have hM := mem_mon_iff.mp hmon
    rw [ite_eq_left ⟨hM, hdvd⟩, weight_eq hM.1.ne_zero]
  · intro f hf
    apply mem_sel.mpr
    rw [mem_mon_iff]
    by_contra hn
    exact hf (ite_eq_right hn)

theorem ap_mod (n : ℕ) (g a : Polynomial K) : ap n g (a % g) = ap n g a := by
  unfold ap
  have he : sel (mon n) (fun f => g ∣ f - a % g) = sel (mon n) (fun f => g ∣ f - a) := by
    ext f
    rw [mem_sel, mem_sel, congr_mod]
  rw [he]

theorem average_exact {n : ℕ} (hn : 1 ≤ n) {g : Polynomial K} (hg : g.Monic) :
    (∑ b ∈ reps g, ap n g b) = (Fintype.card K : ℝ)^n - (missing n g : ℝ) ∧
      missing n g ≤ g.natDegree :=
  (GammaProg.FqtBezoutUnitsAndProgressionAvg.2.2 K n hn g hg).2

theorem error_identity {n : ℕ} (hn : 1 ≤ n) {g : Polynomial K} (hg : g.Monic)
    (a : Polynomial K) :
    ap n g a - (Fintype.card K : ℝ)^n / phi g =
      ((∑ b ∈ reps g, (ap n g a - ap n g b)) - missing n g) / phi g := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, (average_exact hn hg).1,
    ← phi_eq_card hg]
  have hphi := (phi_pos hg).ne'
  field_simp
  ring

theorem error_le_of_pair {n : ℕ} (hn : 1 ≤ n) {g a : Polynomial K} (hg : g.Monic)
    (_ha : IsCoprime a g) {R : ℝ}
    (hpair : ∀ b ∈ reps g, |ap n g (a % g) - ap n g b| ≤ R) :
    |original n g a - (Fintype.card K : ℝ)^n / phi g| ≤ R + g.natDegree := by
  have hphi := phi_pos hg
  have hE : (missing n g : ℝ) ≤ (g.natDegree : ℝ) := by exact_mod_cast (average_exact hn hg).2
  rw [original_eq, ← ap_mod n g a, error_identity hn hg, abs_div, abs_of_pos hphi]
  apply (div_le_iff₀ hphi).mpr
  have hdiff : |∑ b ∈ reps g, (ap n g (a % g) - ap n g b)| ≤ phi g * R := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hpair).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, phi_eq_card hg]
  calc
    _ ≤ |∑ b ∈ reps g, (ap n g (a % g) - ap n g b)| + |(missing n g : ℝ)| :=
      abs_sub _ _
    _ ≤ phi g * R + g.natDegree * phi g := by
      rw [abs_of_nonneg (Nat.cast_nonneg (missing n g) : 0 ≤ (missing n g : ℝ))]
      exact add_le_add hdiff (hE.trans (le_mul_of_one_le_right (by positivity) (phi_one_le hg)))
    _ = _ := by ring

end

section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def progression (n : ℕ) (g a : Polynomial K) : Finset (Polynomial K) :=
  sel (mon n) (fun f => g ∣ f - a)

theorem mem_progression {n : ℕ} {g a f : Polynomial K} :
    f ∈ progression n g a ↔ (f.Monic ∧ f.natDegree = n) ∧ g ∣ f - a := by
  rw [progression, mem_sel, mem_mon_iff]

theorem progression_card {n : ℕ} {g : Polynomial K} (hg : g.Monic)
    (hm : g.natDegree ≤ n) (a : Polynomial K) :
    (progression n g a).card = Fintype.card K ^ (n-g.natDegree) := by
  let r := a % g
  have hr : r.degree < (n : WithBot ℕ) :=
    (degree_mod_lt a hg.ne_zero).trans_le (by rw [degree_eq_natDegree hg.ne_zero]; exact_mod_cast hm)
  rw [← card_mon (F := K)]
  symm
  refine Finset.card_bij (fun b _ => r + g*b) ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb, hd⟩ := mem_mon_iff.mp hb
    have hd' : (g*b).natDegree = n := by
      rw [natDegree_mul hg.ne_zero hb.ne_zero, hd, Nat.add_sub_of_le hm]
    have hlt : r.degree < (g*b).degree := by
      rw [degree_eq_natDegree (hg.mul hb).ne_zero, hd']
      exact hr
    rw [mem_progression, ← congr_mod g (r+g*b) a]
    exact ⟨⟨(hg.mul hb).add_of_right hlt, (natDegree_add_eq_right_of_degree_lt hlt).trans hd'⟩,
      b, add_sub_cancel_left r (g*b)⟩
  · intro b _ c _ he
    exact mul_left_cancel₀ hg.ne_zero (add_left_cancel he)
  · intro f hf
    rw [mem_progression, ← congr_mod g f a] at hf
    obtain ⟨⟨hfm, hfn⟩, b, he⟩ := hf
    have hlt : r.degree < f.degree := by rw [degree_eq_natDegree hfm.ne_zero, hfn]; exact hr
    have hmb : (g*b).Monic := he ▸ hfm.sub_of_left hlt
    have hb := hg.of_mul_monic_left hmb
    refine ⟨b, mem_mon_iff.mpr ⟨hb, ?_⟩, ?_⟩
    · have hd : (f-r).natDegree = n :=
        by rw [natDegree, degree_sub_eq_left_of_degree_lt hlt]; exact hfn
      change f - r = g*b at he
      rw [he, natDegree_mul hg.ne_zero hb.ne_zero] at hd
      omega
    · change f - r = g*b at he
      rw [← he, add_sub_cancel]

theorem weight_range {f : Polynomial K} (hf : f.Monic) :
    0 ≤ Λ f ∧ Λ f ≤ f.natDegree := by
  by_cases h : ∃ P : Polynomial K, P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 1 ≤ a ∧ f = P ^ a
  · obtain ⟨P, hm, hi, a, ha, rfl⟩ := h
    rw [lambda_pow hm hi ha]
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (natDegree_le_of_dvd (dvd_pow_self _ (by omega)) hf.ne_zero)⟩
  · rw [lambda_eq_zero_of_not_prime_pow h]
    exact ⟨le_rfl, Nat.cast_nonneg _⟩

theorem ap_range {n : ℕ} {g : Polynomial K} (hg : g.Monic) (hm : g.natDegree ≤ n)
    (a : Polynomial K) :
    0 ≤ ap n g a ∧ ap n g a ≤ (n : ℝ) * (Fintype.card K : ℝ) ^ (n - g.natDegree) := by
  change 0 ≤ (progression n g a).sum Λ ∧ (progression n g a).sum Λ ≤ _
  refine ⟨Finset.sum_nonneg fun f hf => (weight_range (mem_progression.mp hf).1.1).1, ?_⟩
  calc
    _ ≤ ∑ _f ∈ progression n g a, (n : ℝ) := by
      refine Finset.sum_le_sum fun f hf => ?_
      obtain ⟨⟨hf, he⟩, _⟩ := mem_progression.mp hf
      exact (weight_range hf).2.trans_eq (congrArg Nat.cast he)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, progression_card hg hm, Nat.cast_pow, mul_comm]

theorem ap_pair_trivial {n : ℕ} {g : Polynomial K} (hg : g.Monic) (hm : g.natDegree ≤ n)
    (a b : Polynomial K) :
    |ap n g a - ap n g b| ≤ (n : ℝ) * (Fintype.card K : ℝ) ^ (n - g.natDegree) := by
  obtain ⟨ha, ha'⟩ := ap_range hg hm a
  obtain ⟨hb, hb'⟩ := ap_range hg hm b
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hb).trans ha', (sub_le_self _ ha).trans hb'⟩

end

section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem mon_zero : mon (F := K) 0 = {1} := by
  ext f
  rw [mem_mon_iff, Finset.mem_singleton]
  exact ⟨fun h => h.1.natDegree_eq_zero.mp h.2, fun h => h.symm ▸ ⟨monic_one, natDegree_one⟩⟩

end

end

section
open scoped Classical ComplexConjugate
section

section Abstract

variable {R : Type} [CommRing R]

theorem character_unit_norm [Fintype R] (χ : MulChar R ℂ) {a : R} (ha : IsUnit a) :
    ‖χ a‖ = 1 := by
  obtain ⟨u, rfl⟩ := ha
  apply IsOfFinOrder.norm_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Fintype.card Rˣ, Fintype.card_pos, ?_⟩
  rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]

theorem character_norm [Fintype R] (χ : MulChar R ℂ) (a : R) : ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · exact (character_unit_norm χ ha).le
  · rw [MulChar.map_nonunit χ ha, norm_zero]
    exact zero_le_one

theorem orthogonal [Fintype R] [Fintype (MulChar R ℂ)] {a : R} (ha : IsUnit a) (x : R) :
    (∑ χ : MulChar R ℂ, χ (Ring.inverse a) * χ x) =
      if x = a then (Fintype.card (MulChar R ℂ) : ℂ) else 0 := by
  simp only [← map_mul]
  by_cases he : x = a
  · rw [ite_eq_left he, he, Ring.inverse_mul_cancel _ ha]
    simp
  rw [ite_eq_right he]
  have hn : Ring.inverse a * x ≠ 1 := by
    intro h
    apply he
    calc
      x = (a * Ring.inverse a) * x := by rw [Ring.mul_inverse_cancel _ ha, one_mul]
      _ = a := by rw [mul_assoc, h, mul_one]
  obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ hn
  refine eq_zero_of_mul_eq_self_left hχ ?_
  simp only [Finset.mul_sum, ← MulChar.mul_apply]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ (fun _ => rfl)

end Abstract

variable {K : Type} [Field K]

theorem mk_unit_iff {g a : Polynomial K} : IsUnit (AdjoinRoot.mk g a) ↔ IsCoprime a g := by
  rw [isUnit_iff_exists_inv']
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective u
    have he : AdjoinRoot.mk g (v*a) = AdjoinRoot.mk g 1 := by rw [map_mul, hu, map_one]
    obtain ⟨b, hb⟩ := AdjoinRoot.mk_eq_mk.mp he
    exact ⟨v, -b, by linear_combination hb⟩
  · rintro ⟨v, b, hb⟩
    refine ⟨AdjoinRoot.mk g v, ?_⟩
    have he := congrArg (AdjoinRoot.mk g) hb
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] at he
    exact he

variable [Fintype K] [DecidableEq K]

theorem mk_monic_inj {g f h : Polynomial K} (hg : g.Monic)
    (hf : f ∈ mon g.natDegree) (hh : h ∈ mon g.natDegree)
    (he : AdjoinRoot.mk g f = AdjoinRoot.mk g h) : f = h := by
  have hc := progression_card hg le_rfl h
  rw [Nat.sub_self, pow_zero] at hc
  have ht : f ∈ progression g.natDegree g h :=
    mem_sel.mpr ⟨hf, AdjoinRoot.mk_eq_mk.mp he⟩
  have hs : h ∈ progression g.natDegree g h :=
    mem_sel.mpr ⟨hh, by rw [sub_self]; exact dvd_zero g⟩
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hc
  rw [hr, Finset.mem_singleton] at ht hs
  exact ht.trans hs.symm

def mk_monic_equiv {g : Polynomial K} (hg : g.Monic) :
    ↥(mon (F := K) g.natDegree) ≃ AdjoinRoot g :=
  Equiv.ofBijective (fun x => AdjoinRoot.mk g x.val) (by
    constructor
    · exact fun a b h => Subtype.ext (mk_monic_inj hg a.property b.property h)
    · intro x
      obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective x
      have hc := progression_card hg le_rfl r
      rw [Nat.sub_self, pow_zero] at hc
      obtain ⟨f, hf⟩ := Finset.card_pos.mp (show 0 < _ by rw [hc]; exact zero_lt_one)
      exact ⟨⟨f, (mem_sel.mp hf).1⟩, AdjoinRoot.mk_eq_mk.mpr (mem_sel.mp hf).2⟩)

abbrev quotientFintype {g : Polynomial K} (hg : g.Monic) : Fintype (AdjoinRoot g) :=
  Fintype.ofEquiv _ (mk_monic_equiv hg)

def charCoeff {g : Polynomial K} (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) : ℂ :=
  ∑ f ∈ mon n, χ (AdjoinRoot.mk g f)

def psi {g : Polynomial K} (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) : ℂ :=
  ∑ f ∈ mon n, (Λ f : ℂ) * χ (AdjoinRoot.mk g f)

theorem coeff_zero {g : Polynomial K} (χ : MulChar (AdjoinRoot g) ℂ) : charCoeff χ 0 = 1 := by
  rw [charCoeff, mon_zero, Finset.sum_singleton, map_one, map_one]

theorem coeff_vanish {g : Polynomial K} (hg : g.Monic)
    {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1) {n : ℕ} (hn : g.natDegree ≤ n) :
    charCoeff χ n = 0 := by
  let _ := quotientFintype hg
  let t := AdjoinRoot.mk g
  have aux (x : AdjoinRoot g) :
      (∑ f ∈ (mon n).filter (fun f => t f = x), χ (t f)) =
        (Fintype.card K : ℂ)^(n-g.natDegree) * χ x := by
    obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
    have ht : ((mon (F:=K) n).filter fun f => t f = AdjoinRoot.mk g a) = progression n g a := by
      ext f
      rw [Finset.mem_filter, progression, mem_sel, AdjoinRoot.mk_eq_mk]
    rw [ht]
    calc
      _ = ∑ _f ∈ progression n g a, χ (AdjoinRoot.mk g a) := by
        refine Finset.sum_congr rfl fun f hf => ?_
        exact congrArg χ (AdjoinRoot.mk_eq_mk.mpr (mem_sel.mp hf).2)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, progression_card hg hn, Nat.cast_pow]
  unfold charCoeff
  rw [← Finset.sum_fiberwise (mon n) t, Finset.sum_congr rfl (fun x _ => aux x),
    ← Finset.mul_sum, MulChar.sum_eq_zero_of_ne_one hχ, mul_zero]

theorem fourier_ap {g a : Polynomial K} [Fintype (AdjoinRoot g)]
    [Fintype (MulChar (AdjoinRoot g) ℂ)] (ha : IsCoprime a g) (n : ℕ) :
    (∑ χ : MulChar (AdjoinRoot g) ℂ, χ (Ring.inverse (AdjoinRoot.mk g a)) * psi χ n) =
      (Fintype.card (MulChar (AdjoinRoot g) ℂ) : ℂ) * (ap n g a : ℂ) := by
  unfold psi ap sel
  simp only [Finset.mul_sum, Finset.sum_filter, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [mul_left_comm _ (Λ f : ℂ), ← Finset.mul_sum, orthogonal (mk_unit_iff.mpr ha),
    AdjoinRoot.mk_eq_mk]
  split <;> simp [mul_comm]

theorem pair_of_psi {g a b : Polynomial K} (hg : g.Monic)
    (ha : IsCoprime a g) (hb : IsCoprime b g) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbnd : ∀ χ : MulChar (AdjoinRoot g) ℂ, χ ≠ 1 → ‖psi χ n‖ ≤ B) :
    |ap n g a - ap n g b| ≤ 2 * B := by
  let _ := quotientFintype hg
  let _ := Fintype.ofFinite (MulChar (AdjoinRoot g) ℂ)
  let Xs := MulChar (AdjoinRoot g) ℂ
  let z := fun a => Ring.inverse (AdjoinRoot.mk g a)
  have inv_unit (a : Polynomial K) (ha : IsCoprime a g) : IsUnit (z a) :=
    isUnit_iff_exists_inv.mpr ⟨AdjoinRoot.mk g a, Ring.inverse_mul_cancel _ (mk_unit_iff.mpr ha)⟩
  have he : (Fintype.card Xs : ℂ) * ((ap n g a - ap n g b : ℝ) : ℂ) =
      ∑ χ : MulChar (AdjoinRoot g) ℂ, (χ (z a) - χ (z b)) * psi χ n := by
    rw [Complex.ofReal_sub, mul_sub, ← fourier_ap ha, ← fourier_ap hb, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun χ _ => (sub_mul _ _ _).symm
  have hb' (χ : MulChar (AdjoinRoot g) ℂ) :
      ‖(χ (z a) - χ (z b)) * psi χ n‖ ≤ 2 * B := by
    by_cases hc : χ = 1
    · rw [hc, MulChar.one_apply (inv_unit a ha), MulChar.one_apply (inv_unit b hb),
        sub_self, zero_mul, norm_zero]
      positivity
    · rw [norm_mul]
      refine mul_le_mul ?_ (hbnd χ hc) (norm_nonneg _) (by norm_num)
      exact (norm_sub_le _ _).trans
        ((add_le_add (character_norm χ _) (character_norm χ _)).trans_eq (by norm_num))
  have hcard : 0 < (Fintype.card Xs : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hcard
  calc
    _ = ‖(Fintype.card Xs : ℂ) * ((ap n g a - ap n g b : ℝ) : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    _ ≤ ∑ _χ : MulChar (AdjoinRoot g) ℂ, (2*B) := by
      rw [he]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => hb' χ)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end

section
open scoped IntermediateField

/- Irreducible factors, their roots, and the von Mangoldt weight. -/

section

variable (K : Type) [Field K] {L : Type} [Field L] [Algebra K L]

def orbitPoly (x : L) : K[X] := minpoly K x ^ Module.finrank K⟮x⟯ L

variable [Fintype K] [DecidableEq K] [Fintype L] [Module.Finite K L]

theorem orbit_mem (x : L) :
    orbitPoly K x ∈ mon (Module.finrank K L) := by
  have hx := IsIntegral.of_finite K x
  rw [orbitPoly, mem_mon_iff]
  refine ⟨(minpoly.monic hx).pow _, ?_⟩
  rw [natDegree_pow, Nat.mul_comm, ← IntermediateField.adjoin.finrank hx,
    Module.finrank_mul_finrank]

omit [Fintype K] [DecidableEq K] [Module.Finite K L] in
theorem orbit_zero (x : L) : aeval x (orbitPoly K x) = 0 := by
  let _ : Module.Finite K⟮x⟯ L := .of_finite
  rw [orbitPoly, map_pow, minpoly.aeval, zero_pow Module.finrank_pos.ne']

def orbitFiber (L : Type) [Field L] [Algebra K L] [Fintype L] (f : K[X]) : Finset L :=
  univ.filter (fun x => orbitPoly K x = f)

theorem orbitFiber_le (L : Type) [Field L] [Algebra K L] [Fintype L] [Module.Finite K L]
    (f : K[X]) : ((orbitFiber K L f).card : ℝ) ≤ Λ f := by
  by_cases h : (orbitFiber K L f).Nonempty
  · obtain ⟨x, hx⟩ := h
    have he := (Finset.mem_filter.mp hx).2
    let _ : Module.Finite K⟮x⟯ L := .of_finite
    have hi := IsIntegral.of_finite K x
    have hp : 1 ≤ Module.finrank K⟮x⟯ L := Module.finrank_pos
    have hw : Λ f = ((minpoly K x).natDegree : ℝ) := by
      rw [← he, orbitPoly, lambda_pow (minpoly.monic hi) (minpoly.irreducible hi) hp]
    have hs : orbitFiber K L f ⊆ ((minpoly K x).aroots L).toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, mem_aroots]
      refine ⟨(minpoly.monic hi).ne_zero, ?_⟩
      have ht := orbit_zero K y
      rw [(Finset.mem_filter.mp hy).2, ← he, orbitPoly, map_pow] at ht
      exact eq_zero_of_pow_eq_zero ht
    rw [hw]
    exact_mod_cast (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
    unfold Λ
    exact Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem orbitFiber_eq (L : Type) [Field L] [Algebra K L] [Fintype L] [Module.Finite K L] :
    ∀ f ∈ mon (Module.finrank K L), ((orbitFiber K L f).card : ℝ) = Λ f := by
  apply (Finset.sum_eq_sum_iff_of_le (fun f _ => orbitFiber_le K L f)).mp
  have h := Finset.card_eq_sum_card_fiberwise (f := orbitPoly K) (s := univ (α:=L))
    (t := mon (Module.finrank K L)) (fun x _ => orbit_mem K x)
  rw [Finset.card_univ, Module.card_eq_pow_finrank (K:=K)] at h
  rw [sum_mon_lambda Module.finrank_pos, ← Nat.cast_sum, ← Nat.cast_pow]
  exact congrArg (Nat.cast : ℕ → ℝ) h.symm

theorem orbit_weighted_sum (L : Type) [Field L] [Algebra K L] [Fintype L] [Module.Finite K L]
    (W : K[X] → ℝ) :
    (∑ f ∈ mon (Module.finrank K L), Λ f * W f) = ∑ x : L, W (orbitPoly K x) := by
  rw [← Finset.sum_fiberwise_of_maps_to' (s := univ (α:=L)) (g := orbitPoly K)
    (t := mon (Module.finrank K L)) (fun x _ => orbit_mem K x) W]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← orbitFiber_eq K L _ hf]
  rfl

def rootSolutions (L : Type) [Field L] [Algebra K L] [Fintype L] (g a : K[X]) : Finset L :=
  univ.filter (fun x => g ∣ orbitPoly K x - a)

theorem ap_as_roots (L : Type) [Field L] [Algebra K L] [Fintype L] [Module.Finite K L]
    {n : ℕ} (hn : Module.finrank K L = n) (g a : K[X]) :
    ap n g a = ((rootSolutions K L g a).card : ℝ) := by
  have h := orbit_weighted_sum K L (fun f => if g ∣ f-a then 1 else 0)
  rw [hn] at h
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [ap, sel, Finset.sum_filter, h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

end

section

variable (K : Type) [Field K] {L : Type} [Field L] [Algebra K L]
  [Module.Finite K L] [IsGalois K L]

def conjugates (x : L) : Finset L := ((minpoly K x).aroots L).toFinset

theorem mem_conjugates {x y : L} : y ∈ conjugates K x ↔ ∃ σ : Gal(L/K), σ x = y := by
  have hx := IsIntegral.of_finite K x
  rw [conjugates, Multiset.mem_toFinset, mem_aroots, and_iff_right (minpoly.monic hx).ne_zero,
    ← show y ∈ MulAction.orbit Gal(L/K) x ↔ ∃ σ : Gal(L/K), σ x = y from Iff.rfl,
    ← Normal.minpoly_eq_iff_mem_orbit L]
  constructor
  · exact fun h => (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx) h
      (minpoly.monic hx)).symm
  · intro h
    rw [← h, minpoly.aeval]

omit [Module.Finite K L] in
theorem conjugates_val (x : L) : (conjugates K x).val = (minpoly K x).aroots L := by
  have hs : (minpoly K x).Separable := Algebra.IsSeparable.isSeparable K x
  rw [conjugates, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots hs.map)]

omit [Module.Finite K L] in
theorem card_conjugates (x : L) : (conjugates K x).card = (minpoly K x).natDegree := by
  rw [← Finset.card_val, conjugates_val, aroots, ← (Normal.splits (inferInstance : Normal K L)
    x).natDegree_eq_card_roots, Polynomial.natDegree_map]

theorem prod_conjugates (x : L) :
    (∏ y ∈ conjugates K x, (X - C y)) = (minpoly K x).map (algebraMap K L) := by
  rw [Finset.prod_eq_multiset_prod, conjugates_val]
  exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    ((minpoly.monic (IsIntegral.of_finite K x)).map _)
    (Normal.splits (inferInstance : Normal K L) x).natDegree_eq_card_roots.symm

theorem card_aut_fiber {x y : L} (hy : y ∈ conjugates K x) :
    (univ.filter fun σ : Gal(L/K) => σ x = y).card =
      (univ.filter fun σ : Gal(L/K) => σ x = x).card := by
  obtain ⟨g, rfl⟩ := (mem_conjugates K).mp hy
  symm
  refine Finset.card_bij' (fun σ _ => g*σ) (fun σ _ => g⁻¹*σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _, by rw [AlgEquiv.mul_apply, (mem_filter.mp hσ).2]⟩
  · intro σ hσ
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [AlgEquiv.mul_apply, (mem_filter.mp hσ).2, ← AlgEquiv.mul_apply, inv_mul_cancel]
    rfl
  · exact fun _ _ => inv_mul_cancel_left _ _
  · exact fun _ _ => mul_inv_cancel_left _ _

theorem aut_maps (x : L) (σ : Gal(L/K)) (_ : σ ∈ univ) : σ x ∈ conjugates K x :=
  (mem_conjugates K).mpr ⟨σ, rfl⟩

theorem card_aut_stabilizer (x : L) :
    (univ.filter fun σ : Gal(L/K) => σ x = x).card = Module.finrank K⟮x⟯ L := by
  have hp := minpoly.natDegree_pos (IsIntegral.of_finite K x)
  apply Nat.eq_of_mul_eq_mul_left hp
  have h := Finset.card_eq_sum_card_fiberwise (s:=univ) (t:=conjugates K x)
    (f := fun σ : Gal(L/K) => σ x) (fun σ hσ => aut_maps K x σ hσ)
  rw [Finset.sum_congr rfl (fun y hy => card_aut_fiber K hy), Finset.sum_const,
    smul_eq_mul, card_conjugates, Finset.card_univ, Fintype.card_eq_nat_card,
    IsGalois.card_aut_eq_finrank] at h
  rw [← h, ← IntermediateField.adjoin.finrank (IsIntegral.of_finite K x),
    Module.finrank_mul_finrank]

theorem orbitPoly_map (x : L) :
    (orbitPoly K x).map (algebraMap K L) = ∏ σ : Gal(L/K), (X - C (σ x)) := by
  rw [orbitPoly, Polynomial.map_pow, ← prod_conjugates K x, ← Finset.prod_pow,
    ← Finset.prod_fiberwise_of_maps_to' (s:=univ) (t:=conjugates K x)
      (g:=fun σ : Gal(L/K) => σ x) (aut_maps K x) (fun y => X - C y)]
  refine Finset.prod_congr rfl fun y hy => ?_
  rw [Finset.prod_const, card_aut_fiber K hy, card_aut_stabilizer]

end

end

section

section

variable {K E : Type} [Field K] [Field E] [Algebra K E] {g : K[X]}

def splitRoots (E : Type) [Field E] [Algebra K E] (g : K[X]) : Finset E :=
  (g.aroots E).toFinset

theorem splitRoots_mem {x : E} :
    x ∈ splitRoots E g ↔ g ≠ 0 ∧ aeval x g = 0 := by
  rw [splitRoots, Multiset.mem_toFinset, mem_aroots]

theorem sigma_eval (σ : Gal(E/K)) (x : E) (f : K[X]) :
    aeval (σ x) f = σ (aeval x f) := by
  rw [Polynomial.aeval_algEquiv]
  rfl

theorem sigma_splitRoots {x : E} (hx : x ∈ splitRoots E g) (σ : Gal(E/K)) :
    σ x ∈ splitRoots E g := by
  rw [splitRoots_mem] at hx ⊢
  exact ⟨hx.1, by rw [sigma_eval, hx.2, map_zero]⟩

theorem splitRoots_card [Fintype K] (hs : Squarefree g)
    (he : (g.map (algebraMap K E)).Splits) :
    (splitRoots E g).card = g.natDegree := by
  have hsep := PerfectField.separable_iff_squarefree.mpr hs
  rw [splitRoots, aroots, Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
    ← he.natDegree_eq_card_roots, natDegree_map]

theorem mk_eq_by_roots [Fintype K] (hg : g.Monic) (hs : Squarefree g)
    (he : (g.map (algebraMap K E)).Splits) {f h : K[X]}
    (hv : ∀ x ∈ splitRoots E g, aeval x f = aeval x h) :
    AdjoinRoot.mk g f = AdjoinRoot.mk g h := by
  rw [AdjoinRoot.mk_eq_mk, ← Polynomial.map_dvd_map _ (algebraMap K E).injective hg]
  by_cases hz : (f - h).map (algebraMap K E) = 0
  · rw [hz]; exact dvd_zero _
  refine he.dvd_of_roots_le_roots (hg.map _).ne_zero ?_
  have hsep := PerfectField.separable_iff_squarefree.mpr hs
  apply (Multiset.le_iff_subset (nodup_roots hsep.map)).mpr
  intro a ha
  have hm : a ∈ splitRoots E g := Multiset.mem_toFinset.mpr ha
  rw [mem_roots hz, IsRoot, eval_map, ← aeval_def, map_sub, hv a hm, sub_self]

theorem eval_ne_of_unit {f : K[X]} (hu : IsUnit (AdjoinRoot.mk g f))
    {a : E} (ha : a ∈ splitRoots E g) : aeval a f ≠ 0 := by
  obtain ⟨u, v, huv⟩ := mk_unit_iff.mp hu
  have ht := congrArg (aeval a) huv
  intro h
  rw [map_add, map_one, map_mul, map_mul, h, (splitRoots_mem.mp ha).2] at ht
  simp only [mul_zero, zero_add] at ht
  exact zero_ne_one ht

end

end

section

variable (K : Type) [Field K] [Fintype K] {L : Type} [Field L] [Fintype L]

def orderedWord (n : ℕ) (x : L) (i : Fin n) : L := x ^ (Fintype.card K) ^ i.val

def cyclic {n : ℕ} [NeZero n] (z : Fin n → L) : Prop :=
  ∀ i : Fin n, z (i+1) = z i ^ Fintype.card K

omit [Field K] in
theorem ordered_cyclic {n : ℕ} (hc : Fintype.card L = Fintype.card K^(n+1)) (x : L) :
    cyclic K (orderedWord K (n+1) x) := by
  intro i
  unfold orderedWord
  rw [Fin.val_add_one, ← pow_mul, ← pow_succ]
  split
  · next h => rw [h, Fin.val_last, ← hc, FiniteField.pow_card, pow_zero, pow_one]
  · rfl

variable [Algebra K L] [Module.Finite K L]

theorem ordered_product {n : ℕ} (hn : Module.finrank K L = n) (x : L) :
    (∏ i : Fin n, (X - C (orderedWord K n x i))) =
      (orbitPoly K x).map (algebraMap K L) := by
  let _ : IsGalois K L := inferInstance
  subst n
  rw [orbitPoly_map]
  refine Fintype.prod_bijective _
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L) _ _ (fun i => ?_)
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  rfl

end

/- Transport progression sums along finite field equivalences. -/

section

section Transport

variable {K E : Type} [Field K] [Field E]

theorem isPower_map_iff (e : K ≃+* E) (f : K[X]) :
    (∃ P : E[X], P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 1 ≤ a ∧ mapEquiv e f = P^a)
      ↔ ∃ P : K[X], P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 1 ≤ a ∧ f = P^a := by
  constructor
  · rintro ⟨Q, hQ, hi, a, ha, he⟩
    obtain ⟨P, rfl⟩ := (mapEquiv e).surjective Q
    rw [mapEquiv_apply, monic_map_iff] at hQ
    rw [MulEquiv.irreducible_iff] at hi
    rw [← map_pow, (mapEquiv e).injective.eq_iff] at he
    exact ⟨P, hQ, hi, a, ha, he⟩
  · rintro ⟨P, hP, hi, a, ha, rfl⟩
    exact ⟨mapEquiv e P, hP.map _, (MulEquiv.irreducible_iff _).mpr hi, a, ha, map_pow _ _ _⟩

variable [Fintype K] [DecidableEq K] [Fintype E] [DecidableEq E]

theorem lambda_map_equiv (e : K ≃+* E) (f : K[X]) : Λ (mapEquiv e f) = Λ f := by
  by_cases h : ∃ P : K[X], P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 1 ≤ a ∧ f = P^a
  · obtain ⟨P, hP, hi, a, ha, rfl⟩ := h
    have hm : (mapEquiv e P).Monic := by rw [mapEquiv_apply]; exact hP.map _
    rw [map_pow, lambda_pow hm ((MulEquiv.irreducible_iff _).mpr hi) ha, lambda_pow hP hi ha,
      mapEquiv_apply, natDegree_map]
  rw [lambda_eq_zero_of_not_prime_pow h, lambda_eq_zero_of_not_prime_pow
    (mt (isPower_map_iff e f).mp h)]

theorem ap_map_equiv (e : K ≃+* E) (n : ℕ) {g : K[X]} (hg : g.Monic) (a : K[X]) :
    ap n (mapEquiv e g) (mapEquiv e a) = ap n g a := by
  have hmem (f : K[X]) :
      mapEquiv e f ∈ sel (mon n) (fun z => mapEquiv e g ∣ z-mapEquiv e a) ↔
      f ∈ sel (mon n) (fun z => g ∣ z-a) := by
    rw [mem_sel, mem_sel, mem_mon_iff, mem_mon_iff, ← map_sub, mapEquiv_apply,
      monic_map_iff, natDegree_map, mapEquiv_apply, mapEquiv_apply,
      Polynomial.map_dvd_map _ e.injective hg]
  symm
  refine Finset.sum_nbij (mapEquiv e) (fun f hf => (hmem f).mpr hf)
    (mapEquiv e).injective.injOn ?_ (fun f _ => (lambda_map_equiv e f).symm)
  intro z hz
  obtain ⟨f, rfl⟩ := (mapEquiv e).surjective z
  exact ⟨f, (hmem f).mp hz, rfl⟩

theorem ap_map_of_one [Algebra K E] (h : Module.finrank K E = 1)
    (n : ℕ) {g : K[X]} (hg : g.Monic) (a : K[X]) :
    ap n (g.map (algebraMap K E)) (a.map (algebraMap K E)) = ap n g a :=
  ap_map_equiv (RingEquiv.ofBijective (algebraMap K E)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h)) n hg a

end Transport

variable {K : Type} [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]

def liftedAP (n : ℕ) (g a : K[X]) (s : ℕ) : ℝ :=
  if hs : 1 ≤ s then
    let _ : NeZero s := ⟨by omega⟩
    let _ := Fintype.ofFinite (FiniteField.Extension K p s)
    let i := algebraMap K (FiniteField.Extension K p s)
    ap n (g.map i) (a.map i)
  else 0

theorem liftedAP_pos (n : ℕ) (g a : K[X]) {s : ℕ} [NeZero s] :
    liftedAP p n g a s =
      let _ := Fintype.ofFinite (FiniteField.Extension K p s)
      let i := algebraMap K (FiniteField.Extension K p s)
      ap n (g.map i) (a.map i) := by
  rw [liftedAP, dite_eq_left (show 1 ≤ s from NeZero.pos s)]

theorem liftedAP_one [DecidableEq K] (n : ℕ) {g : K[X]} (hg : g.Monic) (a : K[X]) :
    liftedAP p n g a 1 = ap n g a := by
  let _ := Fintype.ofFinite (FiniteField.Extension K p 1)
  rw [liftedAP_pos]
  exact ap_map_of_one (FiniteField.finrank_extension K p 1) n hg a

end

end

end

end GammaProg.RH

end
end
