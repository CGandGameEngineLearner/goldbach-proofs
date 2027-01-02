import Mathlib

namespace AllqCriticalFibresHelpers

private lemma add_sq_char2 {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  calc
    (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
    _ = a ^ 2 + b ^ 2 := by rw [h2]; ring

private lemma sum_sq_char2 {R ι : Type*} [CommRing R] [CharP R 2]
    (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_sq_char2, ih, Finset.sum_insert ha]

private lemma sq_eq_zero_iff_char2 {R : Type*} [CommRing R] [IsDomain R] (a : R) :
    a ^ 2 = 0 ↔ a = 0 :=
  pow_eq_zero_iff (by norm_num)

private lemma sq_injective_char2 {R : Type*} [CommRing R] [IsDomain R] [CharP R 2] :
    Function.Injective (fun x : R => x ^ 2) := by
  intro x y hxy
  dsimp only at hxy
  have h : (x + y) ^ 2 = 0 := by
    rw [add_sq_char2, hxy]
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    calc
      y ^ 2 + y ^ 2 = 2 * y ^ 2 := by ring
      _ = 0 := by rw [h2]; ring
  have hxy0 : x + y = 0 := (sq_eq_zero_iff_char2 _).mp h
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  calc
    x = x + y + y - 2 * y := by ring
    _ = 0 + y - 0 * y := by rw [hxy0, h2]
    _ = y := by ring

private lemma exists_sq_finite_char2 {K : Type*} [Field K] [Fintype K] [CharP K 2] (a : K) :
    ∃ b : K, b ^ 2 = a :=
  (Finite.surjective_of_injective (sq_injective_char2 (R := K))) a

private lemma poly_coeff_sq_even {K : Type*} [Field K] [CharP K 2]
    (F : Polynomial K) (m : ℕ) :
    (F ^ 2).coeff (2 * m) = (F.coeff m) ^ 2 := by
  induction F using Polynomial.induction_on' generalizing m with
  | add p q hp hq =>
    rw [add_sq_char2, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_sq_char2]
  | monomial k a =>
    rw [pow_two, Polynomial.monomial_mul_monomial, ← pow_two, Polynomial.coeff_monomial,
      Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs with h1 h2 h3
    · rfl
    · omega
    · omega
    · simp

private lemma poly_coeff_sq_odd {K : Type*} [Field K] [CharP K 2]
    (F : Polynomial K) (m : ℕ) :
    (F ^ 2).coeff (2 * m + 1) = 0 := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_sq_char2, Polynomial.coeff_add, hp, hq]
    ring
  | monomial k a =>
    rw [pow_two, Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs with h
    · omega
    · rfl

private lemma poly_deriv_coeff_even {K : Type*} [Field K] [CharP K 2]
    (F : Polynomial K) (m : ℕ) :
    (Polynomial.derivative F).coeff (2 * m) = F.coeff (2 * m + 1) := by
  rw [Polynomial.coeff_derivative]
  have hcast : (2 * (m : K)) = 0 := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    rw [h2]; ring
  push_cast
  rw [hcast]
  ring

private lemma poly_deriv_coeff_odd {K : Type*} [Field K] [CharP K 2]
    (F : Polynomial K) (m : ℕ) :
    (Polynomial.derivative F).coeff (2 * m + 1) = 0 := by
  rw [Polynomial.coeff_derivative]
  have hcast : (2 * (m : K) + 1 + 1) = 0 := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    calc
      2 * (m : K) + 1 + 1 = 2 * (m : K) + 2 := by ring
      _ = 0 * (m : K) + 0 := by rw [h2]
      _ = 0 := by ring
  push_cast
  rw [hcast]
  ring

private lemma exists_poly_sq_of_deriv_eq_zero {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (F : Polynomial K) (hF : Polynomial.derivative F = 0) :
    ∃ G : Polynomial K, F = G ^ 2 := by
  classical
  have hodd : ∀ m : ℕ, F.coeff (2 * m + 1) = 0 := by
    intro m
    rw [← poly_deriv_coeff_even, hF, Polynomial.coeff_zero]
  let g : ℕ → K := fun k => Classical.choose (exists_sq_finite_char2 (F.coeff k))
  have hg : ∀ k, (g k) ^ 2 = F.coeff k := fun k =>
    Classical.choose_spec (exists_sq_finite_char2 (F.coeff k))
  refine ⟨∑ k ∈ F.support, Polynomial.monomial (k / 2) (g k), ?_⟩
  rw [sum_sq_char2]
  conv_lhs => rw [F.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Polynomial.mem_support_iff] at hk
  have heven : 2 * (k / 2) = k := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · omega
    · exfalso
      apply hk
      rw [hm]
      exact hodd m
  rw [pow_two, Polynomial.monomial_mul_monomial, ← pow_two, hg k,
    show k / 2 + k / 2 = 2 * (k / 2) by omega, heven, Polynomial.C_mul_X_pow_eq_monomial]

private lemma dvd_of_squarefree_dvd_sq {K : Type*} [Field K]
    {B G : Polynomial K} (hB : Squarefree B) (h : B ∣ G ^ 2) :
    B ∣ G :=
  (hB.dvd_pow_iff_dvd (by norm_num)).mp h

private lemma deriv_eq_sq_iff {K : Type*} [Field K] [CharP K 2]
    {B Z W : Polynomial K} {l : ℕ}
    (hZ : Z.degree < ↑(B.natDegree + l))
    (hW : W.degree < ↑(B.natDegree + l / 2)) :
    Polynomial.derivative (B * Z) = W ^ 2 ↔
      ∀ m : Fin (B.natDegree + l / 2), (B * Z).coeff (2 * m.val + 1) = (W.coeff m.val) ^ 2 := by
  constructor
  · intro h m
    have hc := congr_arg (fun P : Polynomial K => P.coeff (2 * m.val)) h
    rw [poly_deriv_coeff_even, poly_coeff_sq_even] at hc
    exact hc
  · intro h
    ext k
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [show k = 2 * m by omega, poly_deriv_coeff_even, poly_coeff_sq_even]
      by_cases hm' : m < B.natDegree + l / 2
      · exact h ⟨m, hm'⟩
      · have hW0 : W.coeff m = 0 := by
          apply Polynomial.coeff_eq_zero_of_degree_lt
          calc
            W.degree < ↑(B.natDegree + l / 2) := hW
            _ ≤ ↑m := by exact_mod_cast Nat.le_of_not_lt hm'
        have hBZdeg : (B * Z).degree < ↑(2 * B.natDegree + l) := by
          by_cases hB0 : B = 0
          · subst hB0; simp
          · have hBdeg : B.degree ≤ ↑B.natDegree := Polynomial.degree_le_natDegree
            have hBne : B.degree ≠ ⊥ := Polynomial.degree_ne_bot.mpr hB0
            calc
              (B * Z).degree ≤ B.degree + Z.degree := Polynomial.degree_mul_le B Z
              _ < ↑B.natDegree + ↑(B.natDegree + l) :=
                WithBot.add_lt_add_of_le_of_lt hBne hBdeg hZ
              _ = ↑(2 * B.natDegree + l) := by
                have hadd : (B.natDegree : WithBot ℕ) + ((B.natDegree + l : ℕ) : WithBot ℕ) =
                    ((B.natDegree + (B.natDegree + l) : ℕ) : WithBot ℕ) :=
                  (Nat.cast_add B.natDegree (B.natDegree + l)).symm
                rw [hadd]
                congr 1
                omega
        have hBZ0 : (B * Z).coeff (2 * m + 1) = 0 := by
          apply Polynomial.coeff_eq_zero_of_degree_lt
          calc
            (B * Z).degree < ↑(2 * B.natDegree + l) := hBZdeg
            _ ≤ ↑(2 * m + 1) := by exact_mod_cast (by omega : 2 * B.natDegree + l ≤ 2 * m + 1)
        rw [hW0, hBZ0]
        ring
    · rw [hm, poly_deriv_coeff_odd, poly_coeff_sq_odd]

private lemma degree_mul_sq_lt_iff {K : Type*} [Field K]
    {B H : Polynomial K} {l : ℕ} (hB : B.Monic) :
    (B * H ^ 2).degree < ↑(B.natDegree + l) ↔ H.degree < ↑((l + 1) / 2) := by
  by_cases hH : H = 0
  · subst hH
    simp [WithBot.bot_lt_coe]
  · rw [Polynomial.degree_mul, Polynomial.degree_pow,
      Polynomial.degree_eq_natDegree hB.ne_zero, Polynomial.degree_eq_natDegree hH]
    rw [show (2 : ℕ) • (H.natDegree : WithBot ℕ) = ((2 * H.natDegree : ℕ) : WithBot ℕ) by
      simp [nsmul_eq_mul]]
    have hadd : (B.natDegree : WithBot ℕ) + ((2 * H.natDegree : ℕ) : WithBot ℕ) =
        ((B.natDegree + 2 * H.natDegree : ℕ) : WithBot ℕ) :=
      (Nat.cast_add B.natDegree (2 * H.natDegree)).symm
    rw [hadd, Nat.cast_lt, Nat.cast_lt]
    omega

private lemma card_dom_eq_ker_mul_range {K V U : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    (T : V →ₗ[K] U) :
    Nat.card V = Nat.card (LinearMap.ker T) * Nat.card (LinearMap.range T) := by
  classical
  let s : LinearMap.range T → V := fun y => Classical.choose y.property
  have hs : ∀ y : LinearMap.range T, T (s y) = y.val :=
    fun y => Classical.choose_spec y.property
  let e : LinearMap.ker T × LinearMap.range T ≃ V :=
    { toFun := fun p => p.1.val + s p.2
      invFun := fun v =>
        (⟨v - s ⟨T v, ⟨v, rfl⟩⟩, by
            rw [LinearMap.mem_ker, map_sub, hs, sub_self]⟩,
         ⟨T v, ⟨v, rfl⟩⟩)
      left_inv := by
        rintro ⟨⟨k, hk⟩, ⟨y, hy⟩⟩
        have hT : T (k + s ⟨y, hy⟩) = y := by
          rw [map_add, LinearMap.mem_ker.mp hk, zero_add, hs]
        have hsub : (⟨T (k + s ⟨y, hy⟩), ⟨k + s ⟨y, hy⟩, rfl⟩⟩ : LinearMap.range T) = ⟨y, hy⟩ :=
          Subtype.ext hT
        ext
        · dsimp only
          rw [hsub]
          abel
        · exact hT
      right_inv := by
        intro v
        dsimp only
        abel }
  rw [← Nat.card_congr e, Nat.card_prod]

private lemma deriv_mul_sq_char2 {K : Type*} [Field K] [CharP K 2]
    (F J : Polynomial K) :
    Polynomial.derivative (F * J ^ 2) = J ^ 2 * Polynomial.derivative F := by
  have h2 : (2 : Polynomial K) = 0 := by
    rw [← Polynomial.C_ofNat, show (2 : K) = 0 from CharP.cast_eq_zero K 2, map_zero]
  have hdJ2 : Polynomial.derivative (J ^ 2) = 0 := by
    rw [pow_two, Polynomial.derivative_mul]
    calc
      Polynomial.derivative J * J + J * Polynomial.derivative J
          = 2 * (J * Polynomial.derivative J) := by ring
      _ = 0 := by rw [h2]; ring
  rw [Polynomial.derivative_mul, hdJ2]
  ring

private lemma card_degreeLT_eq {K : Type*} [Field K] [Fintype K] (n : ℕ) :
    Nat.card (Polynomial.degreeLT K n) = Fintype.card K ^ n := by
  rw [Nat.card_congr (Polynomial.degreeLTEquiv K n).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

end AllqCriticalFibresHelpers

theorem Conjectures.Goldbach.AllqCriticalFibres : (∀ (K : Type) [Field K] [Fintype K] [CharP K 2], ∀ (B J W : Polynomial K) (l : ℕ), B.Monic → Squarefree B → J ≠ 0 → W.degree < ↑(B.natDegree + l / 2) → Set.ncard {Z : Polynomial K | Z.degree < ↑(B.natDegree + l) ∧ Polynomial.derivative (B * J^2 * Z) = (J * W)^2} = Fintype.card K ^ ((l+1)/2)) := by
  intro K _ _ _ B J W l hBm hBsf hJ hW
  let b := B.natDegree
  let T : Polynomial.degreeLT K (b + l) →ₗ[K] (Fin (b + l / 2) → K) :=
    { toFun := fun Z m => (B * Z.val).coeff (2 * m.val + 1)
      map_add' := fun Z₁ Z₂ => by
        funext m
        change (B * (Z₁.val + Z₂.val)).coeff (2 * m.val + 1) =
          (B * Z₁.val).coeff (2 * m.val + 1) + (B * Z₂.val).coeff (2 * m.val + 1)
        rw [mul_add, Polynomial.coeff_add]
      map_smul' := fun c Z => by
        funext m
        change (B * (c • Z.val)).coeff (2 * m.val + 1) =
          c * (B * Z.val).coeff (2 * m.val + 1)
        rw [mul_smul_comm, Polynomial.coeff_smul, smul_eq_mul] }
  have hker_mem : ∀ Z : Polynomial.degreeLT K (b + l),
      Z ∈ LinearMap.ker T ↔
        ∃ H : Polynomial.degreeLT K ((l + 1) / 2), Z.val = B * H.val ^ 2 := by
    intro Z
    constructor
    · intro hZ
      have hZdeg : Z.val.degree < ↑(B.natDegree + l) :=
        Polynomial.mem_degreeLT.mp Z.property
      have hderiv0 : Polynomial.derivative (B * Z.val) = 0 := by
        have h0deg : (0 : Polynomial K).degree < ↑(B.natDegree + l / 2) := by
          simp
        have hiff := AllqCriticalFibresHelpers.deriv_eq_sq_iff hZdeg h0deg
        rw [show (0 : Polynomial K) ^ 2 = 0 by ring] at hiff
        apply hiff.mpr
        intro m
        have hm := congr_fun (LinearMap.mem_ker.mp hZ) m
        simpa [T] using hm
      rcases AllqCriticalFibresHelpers.exists_poly_sq_of_deriv_eq_zero (B * Z.val) hderiv0 with ⟨G, hG⟩
      have hdvd : B ∣ G :=
        AllqCriticalFibresHelpers.dvd_of_squarefree_dvd_sq hBsf ⟨Z.val, hG.symm⟩
      rcases hdvd with ⟨H, rfl⟩
      have hZeq : Z.val = B * H ^ 2 := by
        apply mul_left_cancel₀ hBm.ne_zero
        calc
          B * Z.val = (B * H) ^ 2 := hG
          _ = B * (B * H ^ 2) := by ring
      have hHdeg : H.degree < ↑((l + 1) / 2) :=
        (AllqCriticalFibresHelpers.degree_mul_sq_lt_iff hBm).mp (hZeq ▸ hZdeg)
      exact ⟨⟨H, Polynomial.mem_degreeLT.mpr hHdeg⟩, hZeq⟩
    · rintro ⟨H, hZeq⟩
      rw [LinearMap.mem_ker]
      funext m
      change (B * Z.val).coeff (2 * m.val + 1) = 0
      rw [hZeq, show B * (B * H.val ^ 2) = (B * H.val) ^ 2 by ring]
      exact AllqCriticalFibresHelpers.poly_coeff_sq_odd (B * H.val) m.val
  let kerEquiv : Polynomial.degreeLT K ((l + 1) / 2) ≃ LinearMap.ker T :=
    { toFun := fun H =>
        ⟨⟨B * H.val ^ 2, Polynomial.mem_degreeLT.mpr
            ((AllqCriticalFibresHelpers.degree_mul_sq_lt_iff hBm).mpr
              (Polynomial.mem_degreeLT.mp H.property))⟩,
          (hker_mem _).mpr ⟨H, rfl⟩⟩
      invFun := fun k => Classical.choose ((hker_mem k.val).mp k.property)
      left_inv := fun H => by
        apply Subtype.ext
        let zH : Polynomial.degreeLT K (b + l) :=
          ⟨B * H.val ^ 2, Polynomial.mem_degreeLT.mpr
            ((AllqCriticalFibresHelpers.degree_mul_sq_lt_iff hBm).mpr
              (Polynomial.mem_degreeLT.mp H.property))⟩
        have hspec := Classical.choose_spec
          ((hker_mem zH).mp ((hker_mem zH).mpr ⟨H, rfl⟩))
        apply AllqCriticalFibresHelpers.sq_injective_char2
        apply mul_left_cancel₀ hBm.ne_zero
        exact hspec.symm
      right_inv := fun k => by
        apply Subtype.ext
        apply Subtype.ext
        exact (Classical.choose_spec ((hker_mem k.val).mp k.property)).symm }
  have hker_card : Nat.card (LinearMap.ker T) = Fintype.card K ^ ((l + 1) / 2) := by
    rw [← Nat.card_congr kerEquiv, AllqCriticalFibresHelpers.card_degreeLT_eq]
  have hdom_card : Nat.card (Polynomial.degreeLT K (b + l)) = Fintype.card K ^ (b + l) :=
    AllqCriticalFibresHelpers.card_degreeLT_eq (b + l)
  have hcod_card : Nat.card (Fin (b + l / 2) → K) = Fintype.card K ^ (b + l / 2) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  have hrange_card : Nat.card (LinearMap.range T) = Nat.card (Fin (b + l / 2) → K) := by
    have hprod := AllqCriticalFibresHelpers.card_dom_eq_ker_mul_range T
    rw [hdom_card, hker_card] at hprod
    have hpow : Fintype.card K ^ (b + l) =
        Fintype.card K ^ ((l + 1) / 2) * Fintype.card K ^ (b + l / 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow] at hprod
    have hpos : 0 < Fintype.card K ^ ((l + 1) / 2) :=
      pow_pos Fintype.card_pos _
    rw [hcod_card]
    exact Nat.eq_of_mul_eq_mul_left hpos hprod.symm
  have hsurj : Function.Surjective T := by
    classical
    let s : Finset (Fin (b + l / 2) → K) := Set.toFinset (LinearMap.range T : Set _)
    have hs_card : s.card = Fintype.card (Fin (b + l / 2) → K) := by
      rw [Set.toFinset_card]
      calc
        Fintype.card ↥(LinearMap.range T : Set (Fin (b + l / 2) → K))
            = Nat.card (LinearMap.range T) := (Nat.card_eq_fintype_card).symm
        _ = Nat.card (Fin (b + l / 2) → K) := hrange_card
        _ = Fintype.card (Fin (b + l / 2) → K) := Nat.card_eq_fintype_card
    have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s hs_card
    intro y
    have hy : y ∈ s := by
      rw [hs_univ]
      exact Finset.mem_univ y
    exact (Set.mem_toFinset).mp hy
  let target : Fin (b + l / 2) → K := fun m => (W.coeff m.val) ^ 2
  rcases hsurj target with ⟨z0, hz0⟩
  have hcond : ∀ (Z : Polynomial K) (hZ : Z.degree < ↑(b + l)),
      (Polynomial.derivative (B * J ^ 2 * Z) = (J * W) ^ 2 ↔
        T ⟨Z, Polynomial.mem_degreeLT.mpr hZ⟩ = target) := by
    intro Z hZ
    have h1 : Polynomial.derivative (B * J ^ 2 * Z) = (J * W) ^ 2 ↔
        Polynomial.derivative (B * Z) = W ^ 2 := by
      rw [show B * J ^ 2 * Z = (B * Z) * J ^ 2 by ring,
        AllqCriticalFibresHelpers.deriv_mul_sq_char2,
        show (J * W) ^ 2 = J ^ 2 * W ^ 2 by ring]
      exact ⟨mul_left_cancel₀ (pow_ne_zero 2 hJ), congr_arg (fun P => J ^ 2 * P)⟩
    rw [h1, AllqCriticalFibresHelpers.deriv_eq_sq_iff hZ hW]
    constructor
    · intro h
      funext m
      exact h m
    · intro h m
      exact congr_fun h m
  let S : Set (Polynomial K) :=
    {Z : Polynomial K | Z.degree < ↑(b + l) ∧ Polynomial.derivative (B * J ^ 2 * Z) = (J * W) ^ 2}
  let fibEquiv : LinearMap.ker T ≃ S :=
    { toFun := fun k =>
        ⟨(z0 + k.val).val,
          ⟨Polynomial.mem_degreeLT.mp (z0 + k.val).property,
            (hcond _ (Polynomial.mem_degreeLT.mp (z0 + k.val).property)).mpr (by
              have : T (z0 + k.val) = target := by
                rw [map_add, hz0, LinearMap.mem_ker.mp k.property, add_zero]
              exact this)⟩⟩
      invFun := fun z =>
        ⟨⟨z.val, Polynomial.mem_degreeLT.mpr z.property.1⟩ - z0, by
          rw [LinearMap.mem_ker, map_sub, hz0]
          have hTz : T ⟨z.val, Polynomial.mem_degreeLT.mpr z.property.1⟩ = target :=
            (hcond z.val z.property.1).mp z.property.2
          rw [hTz, sub_self]⟩
      left_inv := fun k => by
        apply Subtype.ext
        apply Subtype.ext
        change (z0.val + k.val.val) - z0.val = k.val.val
        abel
      right_inv := fun z => by
        apply Subtype.ext
        change z0.val + (z.val - z0.val) = z.val
        abel }
  change Set.ncard S = Fintype.card K ^ ((l + 1) / 2)
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr fibEquiv, hker_card]
