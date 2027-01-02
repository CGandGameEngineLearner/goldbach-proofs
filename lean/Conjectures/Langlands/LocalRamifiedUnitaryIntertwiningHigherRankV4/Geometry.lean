import Mathlib

/- Rank-independent facts adapted from the verified v2 Structure.src,
   SHA-256 0e01042bba57e295283910c4481cb7b45567152e2d3142ebb4485252ab78f8ec.
   No low-rank reduction or full algebraic dual assumption is used here. -/
namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
section Quadratic

variable {F K : Type} [Field F] [Field K] [Algebra F K]

set_option maxHeartbeats 3800000 in
theorem fixed_base (hdeg : Module.finrank F K = 2) (σ : K ≃ₐ[F] K)
    (hσ : σ ≠ AlgEquiv.refl) {z : K} (hz : σ z = z) :
    ∃ a : F, algebraMap F K a = z := by
  let E : IntermediateField F K :=
    { σ.toRingHom.eqLocusField (RingHom.id K) with
      algebraMap_mem' := fun x => σ.commutes x }
  have : IsSimpleOrder (IntermediateField F K) :=
    IntermediateField.isSimpleOrder_of_finrank_prime F K (by rw [hdeg]; exact Nat.prime_two)
  rcases IsSimpleOrder.eq_bot_or_eq_top E with he | he
  · exact IntermediateField.mem_bot.mp (he ▸ (show z ∈ E from hz))
  · exfalso
    apply hσ
    ext x
    exact show x ∈ E from (by rw [he]; exact IntermediateField.mem_top)

set_option maxHeartbeats 3800000 in
theorem aut_involutive [Module.Finite F K] [Algebra.IsSeparable F K]
    (hdeg : Module.finrank F K = 2) (σ : K ≃ₐ[F] K) : Function.Involutive σ := by
  have : Algebra.IsQuadraticExtension F K := ⟨hdeg⟩
  have h : σ ^ 2 = 1 := by
    rw [← hdeg, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  rw [sq] at h
  intro x
  exact congrArg (fun g : K ≃ₐ[F] K => g x) h

end Quadratic

section Integers

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

noncomputable abbrev ints (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K] :=
  (integralClosure (LaurentSeries.powerSeries_as_subring k) K).toSubring

set_option maxHeartbeats 3800000 in
theorem base_integral {a : LaurentSeries k} (ha : Valued.v a ≤ 1) :
    algebraMap (LaurentSeries k) K a ∈ ints k K := by
  obtain ⟨f, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe k a).mp ha
  exact (integralClosure (LaurentSeries.powerSeries_as_subring k) K).algebraMap_mem
    (LaurentSeries.powerSeriesEquivSubring k f)

open Polynomial in
set_option maxHeartbeats 3800000 in
theorem hensel_small {x : LaurentSeries k} (hx : Valued.v x < 1) :
    ∃ a : LaurentSeries k, a ^ 2 - a + x = 0 := by
  obtain ⟨f, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe k x).mp hx.le
  let i := HahnSeries.ofPowerSeries ℤ k
  let I : Ideal (PowerSeries k) := Ideal.span {PowerSeries.X}
  have hI : f ∈ I := by
    rw [show I = IsLocalRing.maximalIdeal (PowerSeries k) from
      PowerSeries.maximalIdeal_eq_span_X.symm]
    change ¬ IsUnit f
    rintro ⟨u, rfl⟩
    have hu : Valued.v (i (↑u⁻¹)) ≤ 1 :=
      (LaurentSeries.val_le_one_iff_eq_coe k _).mpr ⟨_, rfl⟩
    have hlt := (mul_le_of_le_one_right zero_le hu).trans_lt hx
    change Valued.v (i (u : PowerSeries k)) * Valued.v (i (↑u⁻¹)) < 1 at hlt
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one] at hlt
    exact lt_irrefl _ hlt
  let p : Polynomial (PowerSeries k) := X ^ 2 - X + C f
  have hm : p.Monic := by unfold p; monicity; decide
  have hz : p.eval 0 ∈ I := by simpa [p] using hI
  have hd : IsUnit (Ideal.Quotient.mk I (p.derivative.eval 0)) := by
    apply IsUnit.map
    simp [p]
  obtain ⟨a, ha, _⟩ := HenselianRing.is_henselian p hm 0 hz hd
  have h : a ^ 2 - a + f = 0 := by simpa [Polynomial.IsRoot, p] using ha
  exact ⟨i a, by simpa [i] using congrArg i h⟩

open Polynomial in
set_option maxHeartbeats 3800000 in
theorem root_integral {x : K} {t b : LaurentSeries k}
    (ht : Valued.v t ≤ 1) (hb : Valued.v b ≤ 1)
    (hx : x ^ 2 - algebraMap (LaurentSeries k) K t * x + algebraMap (LaurentSeries k) K b = 0) :
    x ∈ ints k K := by
  obtain ⟨f, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe k t).mp ht
  obtain ⟨g, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe k b).mp hb
  let e := LaurentSeries.powerSeriesEquivSubring k
  change IsIntegral (LaurentSeries.powerSeries_as_subring k) x
  refine ⟨X ^ 2 - C (e f) * X + C (e g), by monicity <;> decide, ?_⟩
  simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]
  exact hx

set_option maxHeartbeats 3800000 in
theorem base_or_inv (z : LaurentSeries k) :
    algebraMap (LaurentSeries k) K z ∈ ints k K ∨
    (algebraMap (LaurentSeries k) K z)⁻¹ ∈ ints k K := by
  rcases le_total (Valued.v z) 1 with h | h
  · exact Or.inl (base_integral h)
  · right
    rw [← map_inv₀]
    exact base_integral (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)

variable [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]

/- In degree two the only obstruction to integral coefficients for either
the element or its inverse would put the trace strictly above both 1 and
the norm. Hensel lifting would then split its quadratic over the base. -/
set_option maxHeartbeats 3800000 in
theorem integral_or_inv (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) (z : K) :
    z ∈ ints k K ∨ z⁻¹ ∈ ints k K := by
  by_cases hfix : σ z = z
  · obtain ⟨r, rfl⟩ := fixed_base hdeg σ hσ hfix
    exact base_or_inv r
  have hz : z ≠ 0 := fun h => hfix (by rw [h, map_zero])
  have hs := aut_involutive hdeg σ z
  obtain ⟨t, ht⟩ := fixed_base hdeg σ hσ (z := z + σ z) (by rw [map_add, hs, add_comm])
  obtain ⟨b, hb⟩ := fixed_base hdeg σ hσ (z := z * σ z) (by rw [map_mul, hs, mul_comm])
  have hsz : σ z ≠ 0 := σ.map_ne_zero_iff.mpr hz
  by_cases h₁ : Valued.v t ≤ 1 ∧ Valued.v b ≤ 1
  · exact Or.inl (root_integral h₁.1 h₁.2 (by rw [ht, hb]; ring))
  by_cases h₂ : Valued.v t ≤ Valued.v b ∧ 1 ≤ Valued.v b
  · right
    have hp := lt_of_lt_of_le zero_lt_one h₂.2
    refine root_integral (t := t / b) (b := b⁻¹) ?_ ?_ ?_
    · rw [map_div₀]; exact (div_le_one₀ hp).mpr h₂.1
    · rw [map_inv₀]; exact inv_le_one_of_one_le₀ h₂.2
    · rw [map_div₀, map_inv₀, ht, hb]
      field_simp [hz, hsz]
      ring
  have hlarge : 1 < Valued.v t ∧ Valued.v b < Valued.v t := by
    rcases le_total (Valued.v b) 1 with h | h
    · have hu := lt_of_not_ge (fun h' => h₁ ⟨h', h⟩)
      exact ⟨hu, h.trans_lt hu⟩
    · have hu := lt_of_not_ge (fun h' => h₂ ⟨h', h⟩)
      exact ⟨h.trans_lt hu, hu⟩
  have hsmall : Valued.v (b / t ^ 2) < 1 := by
    rw [map_div₀, map_pow]
    have hsq := pow_lt_pow_right₀ hlarge.1 (show 1 < (2 : ℕ) by decide)
    rw [pow_one] at hsq
    exact (div_lt_one₀ (zero_lt_one.trans (hlarge.1.trans hsq))).mpr (hlarge.2.trans hsq)
  obtain ⟨a, ha⟩ := hensel_small hsmall
  have ht0 : t ≠ 0 := by
    intro h
    have h' := hlarge.1
    rw [h, map_zero] at h'
    exact not_lt_of_ge zero_le_one h'
  have hroot : (a * t) ^ 2 - t * (a * t) + b = 0 := by
    field_simp at ha
    linear_combination ha
  let r := algebraMap (LaurentSeries k) K (a * t)
  have hr : σ r = r := σ.commutes _
  have hprod : (r - z) * (r - σ z) = 0 := by
    have he := congrArg (algebraMap (LaurentSeries k) K) hroot
    rw [map_add, map_sub, map_pow, map_mul _ t, ht, hb, map_zero] at he
    change r ^ 2 - (z + σ z) * r + z * σ z = 0 at he
    linear_combination he
  exfalso
  apply hfix
  rcases mul_eq_zero.mp hprod with h | h
  · rw [← sub_eq_zero.mp h, hr]
  · have e := sub_eq_zero.mp h
    have he : z = r := σ.injective (by rw [hr, e])
    exact e.symm.trans he.symm

end Integers

section Unitary

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

abbrev anti (n : ℕ) (K : Type) [Field K] : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun i j => if i.val + j.val + 1 = n then 1 else 0)

abbrev smallGroup (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) :=
  Subgroup.closure {g : Matrix.GeneralLinearGroup (Fin n) K |
    (g.val.map σ).transpose * anti n K * g.val = anti n K}

noncomputable abbrev smallCompact (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) : Subgroup (smallGroup σ n) :=
  ((Matrix.GeneralLinearGroup.map
    (integralClosure (LaurentSeries.powerSeries_as_subring k) K).toSubring.subtype).range).comap
      (smallGroup σ n).subtype

abbrev form (n : ℕ) (K : Type) [Field K] : Matrix (Fin (n + 2)) (Fin (n + 2)) K :=
  Matrix.of (fun i j => if i.val + j.val = n + 1 then 1 else 0)

abbrev bigU (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) :=
  Subgroup.closure {g : Matrix.GeneralLinearGroup (Fin (n + 2)) K |
    (g.val.map σ).transpose * form n K * g.val = form n K}

noncomputable abbrev bigK (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) : Subgroup (bigU σ n) :=
  ((Matrix.GeneralLinearGroup.map (ints k K).subtype).range).comap (bigU σ n).subtype

abbrev parabolic (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) : Subgroup (bigU σ n) :=
  Subgroup.closure {g : bigU σ n | ∀ i : Fin (n + 2), 0 < i.val → g.val.val i 0 = 0}

set_option maxHeartbeats 3800000 in
theorem preserves {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : K ≃ₐ[LaurentSeries k] K) (J : Matrix ι ι K)
    {A : Matrix.GeneralLinearGroup ι K}
    (ha : A ∈ Subgroup.closure {g : Matrix.GeneralLinearGroup ι K |
      (g.val.map σ).transpose * J * g.val = J}) :
    (A.val.map σ).transpose * J * A.val = J := by
  induction ha using Subgroup.closure_induction with
  | mem a h => exact h
  | one =>
    change (Matrix.map 1 σ).transpose * J * 1 = J
    rw [Matrix.map_one _ (map_zero σ) (map_one σ), transpose_one, one_mul, mul_one]
  | mul a b _ _ h₁ h₂ =>
    rw [GeneralLinearGroup.coe_mul, Matrix.map_mul, transpose_mul,
      mul_assoc _ _ J, ← mul_assoc _ _ b.val, mul_assoc _ _ a.val, h₁, h₂]
  | inv a _ h =>
    have he : ((a⁻¹).val.map σ).transpose * (a.val.map σ).transpose = 1 := by
      rw [← transpose_mul, ← Matrix.map_mul, show a.val * (a⁻¹).val = 1 from a.val_inv,
        Matrix.map_one _ (map_zero σ) (map_one σ), transpose_one]
    calc
      _ = ((a⁻¹).val.map σ).transpose * ((a.val.map σ).transpose * J * a.val) *
          (a⁻¹).val := by rw [h]
      _ = J := by
        rw [← mul_assoc, ← mul_assoc, he, one_mul, mul_assoc,
          show a.val * (a⁻¹).val = 1 from a.val_inv, mul_one]

set_option maxHeartbeats 3800000 in
theorem compact_matrix {n : ℕ} (σ : K ≃ₐ[LaurentSeries k] K)
    (A B : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    (ha : ∀ i j, A i j ∈ ints k K) (hb : ∀ i j, B i j ∈ ints k K)
    (hab : A * B = 1) (hu : (A.map σ).transpose * form n K * A = form n K) :
    ∃ h ∈ bigK σ n, h.val.val = A := by
  let R := ints k K
  let a : Matrix (Fin (n + 2)) (Fin (n + 2)) R := of fun i j => ⟨_, ha i j⟩
  let b : Matrix (Fin (n + 2)) (Fin (n + 2)) R := of fun i j => ⟨_, hb i j⟩
  have he : a * b = 1 := by
    ext i j
    change ((a * b).map R.subtype) i j = ((1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R).map R.subtype) i j
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact congrArg (fun m : Matrix (Fin (n + 2)) (Fin (n + 2)) K => m i j) hab
  let g : Matrix.GeneralLinearGroup (Fin (n + 2)) R := ⟨a, b, he, mul_eq_one_comm.mp he⟩
  let h := Matrix.GeneralLinearGroup.map R.subtype g
  have hh : h ∈ bigU σ n := Subgroup.subset_closure hu
  exact ⟨⟨h, hh⟩, ⟨g, rfl⟩, rfl⟩

set_option maxHeartbeats 3800000 in
theorem iwasawa_of_reduction {G : Type} [Group G] (P H : Subgroup G)
    (hr : ∀ g : G, ∃ k ∈ H, k * g ∈ P) (g : G) :
    ∃ p ∈ P, ∃ k ∈ H, g = p * k := by
  obtain ⟨k, hk, hp⟩ := hr g⁻¹
  exact ⟨_, P.inv_mem hp, k, hk, by group⟩
set_option maxHeartbeats 3800000 in
theorem choice_of_endpoints [Module.Finite (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K]
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) (a b : K) :
    (a ≠ 0 ∧ b / a ∈ ints k K) ∨ (b ≠ 0 ∧ a / b ∈ ints k K) ∨ (a = 0 ∧ b = 0) := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact Or.inr (Or.inr ⟨ha, hb⟩)
    · exact Or.inr (Or.inl ⟨hb, by rw [ha, zero_div]; exact Subring.zero_mem _⟩)
  by_cases hb : b = 0
  · exact Or.inl ⟨ha, by rw [hb, zero_div]; exact Subring.zero_mem _⟩
  rcases integral_or_inv hdeg σ hσ (b / a) with h | h
  · exact Or.inl ⟨ha, h⟩
  · exact Or.inr (Or.inl ⟨hb, by rwa [inv_div] at h⟩)

set_option maxHeartbeats 3800000 in
theorem conjugate_integral (σ : K ≃ₐ[LaurentSeries k] K) {z : K} (hz : z ∈ ints k K) :
    σ z ∈ ints k K := by
  change IsIntegral (LaurentSeries.powerSeries_as_subring k) z at hz
  exact IsIntegral.map σ hz

variable [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
set_option maxHeartbeats 3800000 in
theorem integral_of_prod (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) (x : K)
    (hx : σ x * x ∈ ints k K) : x ∈ ints k K := by
  rcases integral_or_inv hdeg σ hσ x with h | h
  · exact h
  by_cases hx0 : x = 0
  · rw [hx0]; exact Subring.zero_mem _
  have hs : σ x ≠ 0 := σ.map_ne_zero_iff.mpr hx0
  have hm := (ints k K).mul_mem (conjugate_integral σ h) hx
  rwa [map_inv₀, ← mul_assoc, inv_mul_cancel₀ hs, one_mul] at hm


end Unitary
section Basics
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

/- Entrywise divisibility in the integer ring, written without subtype coercions. -/
set_option maxHeartbeats 3800000 in
def Deep (k : Type) [Field k] {K : Type} [Field K] [Algebra (LaurentSeries k) K]
    (d x : K) : Prop := ∃ y ∈ ints k K, x = d * y

namespace Deep
variable {d x y : K}
set_option maxHeartbeats 3800000 in
theorem self (d : K) : Deep k d d := ⟨1, Subring.one_mem _, (mul_one d).symm⟩
set_option maxHeartbeats 3800000 in
theorem zero (d : K) : Deep k d 0 := ⟨0, Subring.zero_mem _, (mul_zero d).symm⟩
set_option maxHeartbeats 3800000 in
theorem mem (hx : Deep k d x) (hd : d ∈ ints k K) : x ∈ ints k K := by
  obtain ⟨x', hx', rfl⟩ := hx
  exact (ints k K).mul_mem hd hx'
set_option maxHeartbeats 3800000 in
theorem mul (hx : Deep k d x) (hy : y ∈ ints k K) : Deep k d (x * y) := by
  obtain ⟨x', hx', rfl⟩ := hx
  exact ⟨x' * y, (ints k K).mul_mem hx' hy, mul_assoc _ _ _⟩
set_option maxHeartbeats 3800000 in
theorem mul' (hx : Deep k d x) (hy : y ∈ ints k K) : Deep k d (y * x) := by
  rw [mul_comm]
  exact hx.mul hy
set_option maxHeartbeats 3800000 in
theorem neg (hx : Deep k d x) : Deep k d (-x) := by
  obtain ⟨x', hx', rfl⟩ := hx
  exact ⟨-x', (ints k K).neg_mem hx', (mul_neg _ _).symm⟩
set_option maxHeartbeats 3800000 in
theorem sub (hx : Deep k d x) (hy : Deep k d y) : Deep k d (x - y) := by
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  exact ⟨x' - y', (ints k K).sub_mem hx' hy', (mul_sub _ _ _).symm⟩
set_option maxHeartbeats 3800000 in
theorem trans (hx : Deep k d x) (hy : Deep k x y) : Deep k d y := by
  obtain ⟨z, hz, rfl⟩ := hy
  exact hx.mul hz
set_option maxHeartbeats 3800000 in
theorem conj (hx : Deep k d x) (σ : K ≃ₐ[LaurentSeries k] K)
    (hd : σ d = d) : Deep k d (σ x) := by
  obtain ⟨x', hx', rfl⟩ := hx
  exact ⟨σ x', conjugate_integral σ hx', by rw [map_mul, hd]⟩
end Deep
set_option maxHeartbeats 3800000 in
theorem odd_two [Fintype k] (ho : Fintype.card k % 2 = 1) :
    (2 : K) ≠ 0 ∧ (2 : K)⁻¹ ∈ ints k K := by
  have hc : ringChar k ≠ 2 := by
    intro hh
    have := FiniteField.even_card_of_char_two hh
    omega
  let j := ((algebraMap (LaurentSeries k) K).comp (HahnSeries.ofPowerSeries ℤ k)).comp
    (PowerSeries.C : k →+* PowerSeries k)
  have hm (x : k) : j x ∈ ints k K :=
    base_integral ((LaurentSeries.val_le_one_iff_eq_coe k _).mpr ⟨PowerSeries.C x, rfl⟩)
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hc
  have he : j 2 = 2 := map_ofNat _ _
  exact ⟨he ▸ (map_ne_zero_iff j j.injective).mpr h2, by
    rw [← he, ← map_inv₀]; exact hm _⟩

abbrev mid (n : ℕ) (i : Fin n) : Fin (n+2) :=
  ⟨i.1+1, Nat.lt_trans (Nat.add_lt_add_right i.2 1) (Nat.lt_succ_self (n+1))⟩

abbrev unip (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) : Subgroup (bigU σ n) :=
  Subgroup.closure {g : bigU σ n | g ∈ parabolic σ n ∧ (∀ i, g.val.val i i = 1) ∧
    (∀ i j : Fin n, i ≠ j → g.val.val (mid n i) (mid n j) = 0)}

set_option maxHeartbeats 3800000 in
def Levi {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}
    (m : bigU σ n) (a : Kˣ) (h : smallGroup σ n) : Prop :=
  m.val.val 0 0 = (a : K) ∧
  m.val.val ⟨n+1, Nat.lt_succ_self _⟩ ⟨n+1, Nat.lt_succ_self _⟩ = (σ (a : K))⁻¹ ∧
  (∀ i j : Fin n, m.val.val (mid n i) (mid n j) = h.val.val i j) ∧
  (∀ i j : Fin (n+2), (i.val = 0 ∧ j.val ≠ 0) ∨ (i.val ≠ 0 ∧ j.val = 0) ∨
    (i.val = n+1 ∧ j.val ≠ n+1) ∨ (i.val ≠ n+1 ∧ j.val = n+1) → m.val.val i j = 0)

set_option maxHeartbeats 3800000 in
noncomputable def absK (k : Type) [Field k] [Fintype k] {K : Type} [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K] (a : Kˣ) : ℝ :=
  (Fintype.card k : ℝ) ^ (-(WithTop.untop (HahnSeries.orderTop
    (Algebra.norm (LaurentSeries k) (a : K)))
    (HahnSeries.orderTop_ne_top.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero))))

variable   {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

set_option maxHeartbeats 3800000 in
theorem mul_first (g h : bigU σ n) (hh : ∀ i : Fin (n+2), 0 < i.val → h.val.val i 0 = 0)
    (i : Fin (n+2)) :
    (g * h).val.val i 0 = g.val.val i 0 * h.val.val 0 0 := by
  change (g.val.val * h.val.val) i 0 = _
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · intro j _ hj
    rw [hh j (Nat.pos_of_ne_zero fun he => hj (Fin.ext he)), mul_zero]
  · simp

set_option maxHeartbeats 3800000 in
theorem parabolic_col {p : bigU σ n} (hp : p ∈ parabolic σ n) :
    ∀ i : Fin (n+2), 0 < i.val → p.val.val i 0 = 0 := by
  induction hp using Subgroup.closure_induction with
  | mem g h => exact h
  | one =>
    intro i hi
    change (1 : Matrix (Fin (n+2)) (Fin (n+2)) K) i 0 = 0
    exact Matrix.one_apply_ne (fun he => by subst i; exact (Nat.lt_irrefl 0 hi))
  | mul g h _ _ hg hh =>
    intro i hi
    rw [mul_first g h hh, hg i hi, zero_mul]
  | inv g _ hg =>
    have he (i) := mul_first g⁻¹ g hg i
    simp only [inv_mul_cancel, Subgroup.coe_one, Units.val_one] at he
    have hu := he 0
    rw [Matrix.one_apply_eq] at hu
    have hne := right_ne_zero_of_mul (hu.symm.trans_ne one_ne_zero)
    intro i hi
    have h := he i
    rw [Matrix.one_apply_ne (show i ≠ 0 from fun e => by subst i; exact Nat.lt_irrefl 0 hi)] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hne


end Basics
section Entrywise

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {r : K}

set_option maxHeartbeats 3800000 in
theorem Deep.add {x y : K} (hx : Deep k r x) (hy : Deep k r y) : Deep k r (x+y) := by
  rw [← sub_neg_eq_add]; exact hx.sub hy.neg

set_option maxHeartbeats 3800000 in
theorem deep_sum {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, Deep k r (f i)) : Deep k r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Deep.zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf _ (Finset.mem_insert_self _ _)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

set_option maxHeartbeats 3800000 in
theorem integral_entries {g : bigU σ n} (hg : g ∈ bigK σ n) (i j : Fin (n+2)) :
    g.val.val i j ∈ ints k K := by
  obtain ⟨A, hA⟩ := hg
  change Matrix.GeneralLinearGroup.map (ints k K).subtype A = g.val at hA
  rw [← hA]
  exact (A.val i j).property

set_option maxHeartbeats 3800000 in
def Near {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} (r : K) (g : bigU σ n) : Prop :=
  ∀ i j, Deep k r ((g.val.val - 1) i j)

set_option maxHeartbeats 3800000 in
theorem Near.diag {g : bigU σ n} (hg : Near r g) (i) :
    Deep k r (g.val.val i i - 1) := by
  simpa only [Matrix.sub_apply, Matrix.one_apply_eq] using hg i i

set_option maxHeartbeats 3800000 in
theorem Near.off {g : bigU σ n} (hg : Near r g) {i j} (hij : i ≠ j) :
    Deep k r (g.val.val i j) := by
  simpa only [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero] using hg i j

set_option maxHeartbeats 3800000 in
theorem Near.weaken {g : bigU σ n} {d : K} (hg : Near r g) (hd : Deep k d r) :
    Near d g := fun i j => hd.trans (hg i j)

set_option maxHeartbeats 3800000 in
theorem Near.mul {g h : bigU σ n} (hg : Near r g) (hh : Near r h) (hi : h ∈ bigK σ n) :
    Near r (g*h) := by
  intro i j
  change Deep k r ((g.val.val * h.val.val - 1) i j)
  rw [show g.val.val * h.val.val - 1 =
      (g.val.val - 1) * h.val.val + (h.val.val - 1) by rw [sub_mul, one_mul]; abel,
    Matrix.add_apply, Matrix.mul_apply]
  exact (deep_sum _ _ (fun l _ => (hg i l).mul (integral_entries hi l j))).add (hh i j)

set_option maxHeartbeats 3800000 in
theorem Near.inv {g : bigU σ n} (hg : Near r g) (hi : g ∈ bigK σ n) :
    Near r g⁻¹ := by
  intro i j
  have he : (g⁻¹).val.val - 1 = -((g.val.val-1)*(g⁻¹).val.val) := by
    rw [sub_mul, one_mul, show g.val.val * (g⁻¹).val.val = 1 from g.val.val_inv, neg_sub]
  rw [he, Matrix.neg_apply, Matrix.mul_apply]
  exact (deep_sum _ _ (fun l _ =>
    (hg i l).mul (integral_entries ((bigK σ n).inv_mem hi) l j))).neg

set_option maxHeartbeats 3800000 in
theorem Near.conjugate {g v : bigU σ n} (hg : Near r g) (hv : v ∈ bigK σ n) :
    Near r (v*g*v⁻¹) := by
  intro i j
  change Deep k r ((v.val.val * g.val.val * (v⁻¹).val.val - 1) i j)
  rw [show v.val.val * g.val.val * (v⁻¹).val.val - 1 =
      v.val.val * (g.val.val - 1) * (v⁻¹).val.val by
      rw [mul_sub, mul_one, sub_mul, show v.val.val * (v⁻¹).val.val = 1 from v.val.val_inv],
    Matrix.mul_apply]
  apply deep_sum
  intro l _
  apply Deep.mul _ (integral_entries ((bigK σ n).inv_mem hv) l j)
  rw [Matrix.mul_apply]
  exact deep_sum _ _ fun t _ => (hg t l).mul' (integral_entries hv i t)

set_option maxHeartbeats 3800000 in
def congruence (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) (r : K) : Subgroup (bigU σ n) where
  carrier := {g | g ∈ bigK σ n ∧ Near r g}
  one_mem' := ⟨(bigK σ n).one_mem, by
    intro i j
    change Deep k r (((1 : Matrix (Fin (n+2)) (Fin (n+2)) K) - 1) i j)
    rw [sub_self, Matrix.zero_apply]; exact Deep.zero _⟩
  mul_mem' := fun hg hh => ⟨(bigK σ n).mul_mem hg.1 hh.1, hg.2.mul hh.2 hh.1⟩
  inv_mem' := fun hg => ⟨(bigK σ n).inv_mem hg.1, hg.2.inv hg.1⟩

set_option maxHeartbeats 3800000 in
theorem congruence_le (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) (r : K) :
    congruence σ n r ≤ bigK σ n := fun _ hg => hg.1

set_option maxHeartbeats 3800000 in
theorem congruence_normal (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) (r : K) :
    ((congruence σ n r).subgroupOf (bigK σ n)).Normal := by
  constructor
  intro g hg v
  have hh : Near r g.val := (show g.val ∈ congruence σ n r from hg).2
  exact ⟨(v*g*v⁻¹).property, hh.conjugate v.property⟩

end Entrywise
section FiniteCongruence

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

set_option maxHeartbeats 3800000 in
theorem finite_base_quotients (k : Type) [Field k] [Fintype k] :
    Ring.HasFiniteQuotients (LaurentSeries.powerSeries_as_subring k) := by
  let e := LaurentSeries.powerSeriesEquivSubring k
  have : Finite (IsLocalRing.ResidueField (PowerSeries k)) :=
    Finite.of_injective _ (PowerSeries.residueFieldOfPowerSeries (k := k)).injective
  constructor
  intro I hI
  let J := Ideal.comap e.toRingHom I
  have hIJ : I = Ideal.map e.toRingHom J :=
    (Ideal.map_comap_of_surjective e.toRingHom e.surjective I).symm
  have hJ : J ≠ ⊥ := by
    intro h
    rw [h, Ideal.map_bot] at hIJ
    exact hI hIJ
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal (PowerSeries k)
    (by rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance) J hJ
  have : Finite (PowerSeries k ⧸ J) := by rw [hn]; infer_instance
  exact Finite.of_surjective _ (Ideal.quotientEquiv J I e hIJ).surjective

set_option maxHeartbeats 3800000 in
theorem finite_integer_quotients (k K : Type) [Field k] [Fintype k] [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K] : Ring.HasFiniteQuotients (ints k K) := by
  let R := LaurentSeries.powerSeries_as_subring k
  let e := LaurentSeries.powerSeriesEquivSubring k
  let S := integralClosure R K
  have : Ring.HasFiniteQuotients R := finite_base_quotients k
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv e
  have : IsFractionRing R (LaurentSeries k) :=
    IsFractionRing.of_ringEquiv_left e.symm (by
      intro x
      exact congrArg (fun a : R => (a : LaurentSeries k)) (e.apply_symm_apply x).symm)
  have : Module.Finite R S := IsIntegralClosure.finite R (LaurentSeries k) K S
  exact Ring.HasFiniteQuotients.of_module_finite R S

set_option maxHeartbeats 3800000 in
theorem near_quotient {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {r : K}
    (g h : bigK σ n)
    (hd : ∀ i j, Deep k r (h.val.val.val i j - g.val.val.val i j)) :
    Near r (g.val⁻¹ * h.val) := by
  intro i j
  change Deep k r (((g.val⁻¹).val.val * h.val.val.val - 1) i j)
  rw [show (g.val⁻¹).val.val * h.val.val.val - 1 =
      (g.val⁻¹).val.val * (h.val.val.val - g.val.val.val) by
      rw [mul_sub, show (g.val⁻¹).val.val * g.val.val.val = 1 from g.val.val.inv_val],
    Matrix.mul_apply]
  exact deep_sum _ _ fun l _ =>
    (hd l j).mul' (integral_entries ((bigK σ n).inv_mem g.property) i l)

set_option maxHeartbeats 3800000 in
theorem congruence_finite_index [Fintype k] [Module.Finite (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K] (σ : K ≃ₐ[LaurentSeries k] K)
    (n : ℕ) {r : K} (hr : r ∈ ints k K) (hr0 : r ≠ 0) :
    ((congruence σ n r).subgroupOf (bigK σ n)).FiniteIndex := by
  let R := ints k K
  let t : R := ⟨r, hr⟩
  let I := Ideal.span ({t} : Set R)
  have ht : t ≠ 0 := fun h => hr0 (congrArg Subtype.val h)
  have : Ring.HasFiniteQuotients R := finite_integer_quotients k K
  have : Finite (R ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient
    (mt Ideal.span_singleton_eq_bot.mp ht)
  let H := (congruence σ n r).subgroupOf (bigK σ n)
  let code (g : bigK σ n) (i j : Fin (n+2)) :=
    Ideal.Quotient.mk I (⟨_, integral_entries g.property i j⟩ : R)
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  refine Finite.of_injective (fun x : bigK σ n ⧸ H => code x.out) ?_
  intro x y he
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq]
  refine ⟨(x.out⁻¹ * y.out).property, near_quotient x.out y.out ?_⟩
  intro i j
  have hd : code y.out i j = code x.out i j := congrFun (congrFun he.symm i) j
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hd)
  exact ⟨v, v.property, congrArg Subtype.val hv⟩

end FiniteCongruence

section Power

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

set_option maxHeartbeats 3800000 in
noncomputable def tpow (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K]
    (m : ℕ) := algebraMap (LaurentSeries k) K (HahnSeries.single (m : ℤ) (1 : k))

set_option maxHeartbeats 3800000 in
theorem tpow_ne (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K]
    (m : ℕ) : tpow k K m ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap (LaurentSeries k) K).injective).mpr
    (HahnSeries.single_ne_zero one_ne_zero)

set_option maxHeartbeats 3800000 in
theorem tpow_mem (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K]
    (m : ℕ) : tpow k K m ∈ ints k K := by
  apply base_integral
  apply (LaurentSeries.val_le_one_iff_eq_coe k _).mpr
  exact ⟨PowerSeries.X ^ m, by simp [HahnSeries.ofPowerSeries_X, HahnSeries.single_pow]⟩

set_option maxHeartbeats 3800000 in
theorem tpow_add (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K]
    (m l : ℕ) : tpow k K (m+l) = tpow k K m * tpow k K l := by
  rw [tpow, tpow, tpow, ← map_mul, HahnSeries.single_mul_single, Nat.cast_add, one_mul]

set_option maxHeartbeats 3800000 in
theorem tpow_dvd {m l : ℕ} (h : m ≤ l) : Deep k (tpow k K m) (tpow k K l) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, tpow_mem k K j, tpow_add k K _ _⟩

variable [Fintype k] [Module.Finite (LaurentSeries k) K]
  [Algebra.IsSeparable (LaurentSeries k) K]

/- The powers of the parameter of the base are cofinal among all
nonzero principal integral ideals, including in the ramified case. -/
set_option maxHeartbeats 3800000 in
theorem depth_power {r : K} (hr : r ∈ ints k K) (hr0 : r ≠ 0) :
    ∃ m : ℕ, 1 ≤ m ∧ Deep k r (tpow k K m) := by
  let R := LaurentSeries.powerSeries_as_subring k
  let S := integralClosure R K
  let e := LaurentSeries.powerSeriesEquivSubring k
  let t : S := ⟨r, hr⟩
  let I := Ideal.span ({t} : Set S)
  have ht : t ≠ 0 := fun h => hr0 (congrArg Subtype.val h)
  have : Ring.HasFiniteQuotients S := finite_integer_quotients k K
  have : Finite (S ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient
    (mt Ideal.span_singleton_eq_bot.mp ht)
  let j := (algebraMap R S).comp e.toRingHom
  let φ := (Ideal.Quotient.mk I).comp j
  have : Finite (PowerSeries k ⧸ RingHom.ker φ) :=
    Finite.of_injective _ (RingHom.quotientKerEquivRange φ).injective
  have : Finite (IsLocalRing.ResidueField (PowerSeries k)) :=
    Finite.of_injective _ (PowerSeries.residueFieldOfPowerSeries (k := k)).injective
  obtain ⟨n, hn⟩ := IsLocalRing.finite_quotient_iff.mp
    (inferInstance : Finite (PowerSeries k ⧸ RingHom.ker φ))
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem] at hn
  have hv : j (PowerSeries.X^n) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hn
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hv
  have hd : Deep k r (tpow k K n) := by
    refine ⟨y, y.property, ?_⟩
    have he := congrArg (fun a : S => (a : K)) hy
    change algebraMap (LaurentSeries k) K ((HahnSeries.ofPowerSeries ℤ k) (PowerSeries.X^n)) =
      r * (y : K) at he
    simpa [tpow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow] using he
  exact ⟨n+1, by omega, hd.trans (tpow_dvd (by omega))⟩


end Power
end UnitaryV4


/- Hyperbolic columns in the antidiagonal model. -/
namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

set_option maxHeartbeats 3800000 in
def pin (i j : Fin m) : K := if i = j then 1 else 0

set_option maxHeartbeats 3800000 in
theorem pin_swap (i j : Fin m) : (pin i j : K) = pin j i := by
  simp only [pin, eq_comm]

set_option maxHeartbeats 3800000 in
theorem pin_rev (i j : Fin m) : (pin i.rev j : K) = pin i j.rev := by
  simp only [pin, Fin.rev_eq_iff]

@[simp] theorem pin_same (i : Fin m) : (pin i i : K) = 1 := ite_eq_left rfl
@[simp] theorem pin_sigma (σ : K ≃ₐ[LaurentSeries k] K) (i j : Fin m) :
    σ (pin i j) = pin i j := by simp [pin, apply_ite σ]

set_option maxHeartbeats 3800000 in
theorem anti_apply (i j : Fin m) : anti m K i j = pin i.rev j := by
  simp only [anti, Matrix.of_apply, pin, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> first | rfl | omega

set_option maxHeartbeats 3800000 in
theorem form_apply (i j : Fin (n+2)) : form n K i j = pin i.rev j := by
  simp only [form, Matrix.of_apply, pin, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> first | rfl | omega

set_option maxHeartbeats 3800000 in
def pairing (σ : K ≃ₐ[LaurentSeries k] K) (v w : Fin m → K) :=
  ∑ i, σ (v i) * w i.rev

set_option maxHeartbeats 3800000 in
theorem left_pin (σ : K ≃ₐ[LaurentSeries k] K) (i : Fin m) (w : Fin m → K) :
    pairing σ (pin i) w = w i.rev := by
  simp only [pairing, pin_sigma]
  simp [pin]

set_option maxHeartbeats 3800000 in
theorem right_pin (σ : K ≃ₐ[LaurentSeries k] K) (v : Fin m → K) (j : Fin m) :
    pairing σ v (pin j) = σ (v j.rev) := by
  simp only [pairing, ← pin_rev]
  simp [pin]

set_option maxHeartbeats 3800000 in
theorem pairing_sub_left (σ : K ≃ₐ[LaurentSeries k] K) (v w y : Fin m → K) (a : K) :
    pairing σ (v - a • w) y = pairing σ v y - σ a * pairing σ w y := by
  simp only [pairing, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
    sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

set_option maxHeartbeats 3800000 in
theorem pairing_sub_right (σ : K ≃ₐ[LaurentSeries k] K) (v w y : Fin m → K) (a : K) :
    pairing σ v (w - a • y) = pairing σ v w - a * pairing σ v y := by
  simp only [pairing, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

set_option maxHeartbeats 3800000 in
def Gram (σ : K ≃ₐ[LaurentSeries k] K) (A : Matrix (Fin m) (Fin m) K) :=
  ∀ i j, pairing σ (fun l => A l i) (fun l => A l j) = pin i.rev j

set_option maxHeartbeats 3800000 in
theorem reverse_rows (J : Matrix (Fin m) (Fin m) K) (hj : ∀ i j, J i j = pin i.rev j)
    (A : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    (J * A) i j = A i.rev j := by simp [Matrix.mul_apply, hj, pin]

set_option maxHeartbeats 3800000 in
theorem gram_iff (σ : K ≃ₐ[LaurentSeries k] K)
    (J : Matrix (Fin m) (Fin m) K) (hj : ∀ i j, J i j = pin i.rev j)
    (A : Matrix (Fin m) (Fin m) K) :
    (A.map σ).transpose * J * A = J ↔ Gram σ A := by
  rw [Matrix.mul_assoc, ← Matrix.ext_iff]
  have h (i j : Fin m) : ((A.map σ).transpose * (J * A)) i j =
      pairing σ (fun l => A l i) (fun l => A l j) := by
    rw [Matrix.mul_apply]
    simp only [reverse_rows J hj, Matrix.transpose_apply, Matrix.map_apply, pairing]
  simp only [h, hj, Gram]

set_option maxHeartbeats 3800000 in
theorem gram_big (g : bigU σ n) : Gram σ g.val.val :=
  (gram_iff σ _ form_apply _).mp (preserves σ _ g.property)

set_option maxHeartbeats 3800000 in
def reflection (σ : K ≃ₐ[LaurentSeries k] K) (A : Matrix (Fin m) (Fin m) K) :=
  Matrix.of fun i j : Fin m => σ (A j.rev i.rev)

set_option maxHeartbeats 3800000 in
theorem gram_inv {A : Matrix (Fin m) (Fin m) K} (hg : Gram σ A) :
    reflection σ A * A = 1 := by
  ext i j
  have h := hg i.rev j
  rw [Fin.rev_rev] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  have he := (Equiv.sum_comp Fin.revPerm (fun l : Fin m => σ (A l i.rev) * A l.rev j)).trans h
  simpa only [reflection, Matrix.of_apply, Fin.revPerm_apply, Fin.rev_rev, pin] using he

set_option maxHeartbeats 3800000 in
theorem compact_of_gram {A : Matrix (Fin (n+2)) (Fin (n+2)) K} (hg : Gram σ A)
    (hi : ∀ i j, A i j ∈ ints k K) : ∃ g ∈ bigK σ n, g.val.val = A :=
  compact_matrix σ A (reflection σ A) hi (fun i j => conjugate_integral σ (hi j.rev i.rev))
    (mul_eq_one_comm.mp (gram_inv hg)) ((gram_iff σ _ form_apply _).mpr hg)

set_option maxHeartbeats 3800000 in
theorem small_of_gram {A : Matrix (Fin n) (Fin n) K} (hg : Gram σ A) :
    ∃ h : smallGroup σ n, h.val.val = A := by
  let a : Matrix.GeneralLinearGroup (Fin n) K :=
    ⟨A, reflection σ A, mul_eq_one_comm.mp (gram_inv hg), gram_inv hg⟩
  exact ⟨⟨a, Subgroup.subset_closure ((gram_iff σ _ anti_apply _).mpr hg)⟩, rfl⟩

end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

set_option maxHeartbeats 3800000 in
theorem pivot_perm (u p : Fin m) (hu : u.rev ≠ u) (hp : p.rev ≠ p) :
    ∃ e : Equiv.Perm (Fin m), e u = p ∧ ∀ i, e i.rev = (e i).rev := by
  by_cases he : p = u.rev
  · exact ⟨Fin.revPerm,he.symm,fun _ => rfl⟩
  have ha : p.rev ≠ u := Fin.rev_ne_iff.mpr he
  refine ⟨(Equiv.swap u p).trans (Equiv.swap u.rev p.rev), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne he hp.symm]
  · intro i
    simp only [Equiv.trans_apply, Fin.rev_injective.map_swap, Fin.rev_rev]
    simp only [Equiv.swap_apply_def]
    grind

set_option maxHeartbeats 3800000 in
def shearCol (σ : K ≃ₐ[LaurentSeries k] K) (v : Fin m → K) (p j : Fin m) : Fin m → K :=
  if j = p then v else pin j - (σ (v j.rev) - pin p.rev j) • pin p.rev

set_option maxHeartbeats 3800000 in
theorem shearCol_gram (hi : Function.Involutive σ) (v : Fin m → K) (p : Fin m)
    (hp : p.rev ≠ p) (hv : v p = 1) (hz : pairing σ v v = 0) (i j : Fin m) :
    pairing σ (shearCol σ v p i) (shearCol σ v p j) = pin i.rev j := by
  by_cases h : i = p
  · subst i
    by_cases hj : j = p
    · subst j
      simpa [shearCol, pin, hp] using hz
    · rw [shearCol, ite_eq_left rfl, shearCol, ite_eq_right hj, pairing_sub_right, right_pin,
        right_pin, Fin.rev_rev, hv, map_one, mul_one, sub_sub_cancel]
  by_cases hj : j = p
  · subst j
    rw [shearCol, ite_eq_right h, shearCol, ite_eq_left rfl, pairing_sub_left, left_pin, left_pin,
      Fin.rev_rev, hv, mul_one, map_sub, hi _, pin_sigma, sub_sub_cancel, pin_rev, pin_swap]
  rw [shearCol, ite_eq_right h, shearCol, ite_eq_right hj, pairing_sub_right, pairing_sub_left,
    pairing_sub_left, left_pin, left_pin, left_pin, left_pin, Fin.rev_rev, pin_swap j i.rev]
  have h1 : (pin j p : K) = 0 := ite_eq_right hj
  have h2 : (pin p.rev i.rev : K) = 0 := ite_eq_right (fun e => h (Fin.rev_injective e).symm)
  have h3 : (pin p.rev p : K) = 0 := ite_eq_right hp
  rw [h1, h2, h3]
  ring

set_option maxHeartbeats 3800000 in
theorem shearCol_int (σ : K ≃ₐ[LaurentSeries k] K) (v : Fin m → K)
    (hv : ∀ i, v i ∈ ints k K) (p i j : Fin m) : shearCol σ v p j i ∈ ints k K := by
  have f (l t : Fin m) : (pin l t : K) ∈ ints k K := by
    unfold pin
    split <;> simp
  unfold shearCol
  split
  · exact hv i
  · exact (ints k K).sub_mem (f j i) ((ints k K).mul_mem
      ((ints k K).sub_mem (conjugate_integral σ (hv j.rev)) (f p.rev j)) (f p.rev i))

set_option maxHeartbeats 3800000 in
theorem first_unitary (hi : Function.Involutive σ) (v : Fin (n+2) → K)
    (p : Fin (n+2)) (hp : p.rev ≠ p) (hv : v p = 1) (hz : pairing σ v v = 0)
    (hb : ∀ i, v i ∈ ints k K) : ∃ g ∈ bigK σ n, ∀ i, g.val.val i 0 = v i := by
  obtain ⟨e,he,hr⟩ := pivot_perm 0 p (by simp [Fin.ext_iff]) hp
  let A := Matrix.of fun i j => shearCol σ v p (e j) i
  have hg : Gram σ A := by
    intro i j
    change pairing σ (shearCol σ v p (e i)) (shearCol σ v p (e j)) = _
    rw [shearCol_gram hi v p hp hv hz, ← hr i]
    simp only [pin, e.injective.eq_iff]
  obtain ⟨g,hg0,heq⟩ := compact_of_gram hg (fun i j => shearCol_int σ v hb p i (e j))
  exact ⟨g,hg0,fun i => by rw [heq]; simp [A, he, shearCol]⟩

end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

set_option maxHeartbeats 3800000 in
theorem fixed_unique {i j : Fin m} (hi : i.rev = i) (hj : j.rev = j) : i = j := by
  have a := congrArg Fin.val hi
  have b := congrArg Fin.val hj
  simp only [Fin.val_rev] at a b
  omega

set_option maxHeartbeats 3800000 in
theorem noncentral_nonzero (v : Fin m → K) (hz : pairing σ v v = 0)
    (hn : ∃ i, v i ≠ 0) : ∃ i, i.rev ≠ i ∧ v i ≠ 0 := by
  by_contra! h
  obtain ⟨j,hj⟩ := hn
  have hfix : j.rev = j := Classical.byContradiction fun a => hj (h _ a)
  unfold pairing at hz
  rw [Finset.sum_eq_single j, hfix] at hz
  · exact mul_ne_zero (σ.map_ne_zero_iff.mpr hj) hj hz
  · intro i _ hi
    rw [h i (fun he => hi (fixed_unique he hfix)),map_zero,zero_mul]
  · simp

variable [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
include hdeg hσ

set_option maxHeartbeats 3800000 in
theorem max_pivot (v : Fin m → K) (s : Finset (Fin m)) :
    (∀ i ∈ s, v i = 0) ∨
    (∃ p ∈ s, v p ≠ 0 ∧ ∀ i ∈ s, v i / v p ∈ ints k K) := by
  induction s using Finset.induction_on with
  | empty => exact .inl (by simp)
  | @insert i s hi ih =>
    rcases ih with hz | ⟨p,hp,hp0,hm⟩
    · by_cases h : v i = 0
      · exact .inl (by simpa [h] using hz)
      refine .inr ⟨i, Finset.mem_insert_self _ _, h, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [div_self h]; exact Subring.one_mem _
      · rw [hz j hj,zero_div]; exact Subring.zero_mem _
    rcases choice_of_endpoints hdeg σ hσ (v p) (v i) with ⟨_,ha⟩ | ⟨h0,hb⟩ | ⟨hz,_⟩
    · exact .inr ⟨p,Finset.mem_insert_of_mem hp,hp0,by simpa using And.intro ha hm⟩
    · refine .inr ⟨i,Finset.mem_insert_self _ _,h0,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [div_self h0]; exact Subring.one_mem _
      · have e : v j / v p * (v p / v i) = v j / v i := by field_simp
        exact e ▸ (ints k K).mul_mem (hm j hj) hb
    · exact False.elim (hp0 hz)

set_option maxHeartbeats 3800000 in
theorem integral_central (v : Fin m → K) (hz : pairing σ v v = 0)
    (h : ∀ i : Fin m, i.rev ≠ i → v i ∈ ints k K) (i : Fin m) : v i ∈ ints k K := by
  by_cases hi : i.rev = i
  · apply integral_of_prod hdeg σ hσ
    unfold pairing at hz
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi] at hz
    rw [eq_neg_of_add_eq_zero_left hz]
    apply (ints k K).neg_mem
    apply (ints k K).sum_mem
    intro j hj
    have ne := (Finset.mem_erase.mp hj).1
    have hn : j.rev ≠ j := fun e => ne (fixed_unique e hi)
    exact (ints k K).mul_mem (conjugate_integral σ (h j hn))
      (h j.rev (fun e => hn (Fin.rev_injective e)))
  · exact h i hi

set_option maxHeartbeats 3800000 in
theorem primitive_column (v : Fin (n+2) → K) (hz : pairing σ v v = 0) (hn : ∃ i, v i ≠ 0) :
    ∃ g ∈ bigK σ n, ∃ a : K, a ≠ 0 ∧ ∀ i, v i = g.val.val i 0 * a := by
  let S := Finset.univ.filter (fun i : Fin (n+2) => i.rev ≠ i)
  obtain ⟨j,hj,hj0⟩ := noncentral_nonzero v hz hn
  have hS (i : Fin (n+2)) : i ∈ S ↔ i.rev ≠ i := by simp [S]
  obtain ⟨p,hp,hp0,hmax⟩ := (max_pivot hdeg hσ v S).resolve_left
    (fun h => hj0 (h j ((hS j).mpr hj)))
  let w := fun i => v i / v p
  have hw : pairing σ w w = 0 := by
    simp only [pairing, w, map_div₀, div_mul_div_comm, ← Finset.sum_div]
    unfold pairing at hz
    rw [hz, zero_div]
  have hi := integral_central hdeg hσ w hw (fun i h => hmax i ((hS i).mpr h))
  obtain ⟨g,hg,he⟩ := first_unitary (aut_involutive hdeg σ) w p ((hS p).mp hp)
    (div_self hp0) hw hi
  exact ⟨g,hg,v p,hp0,fun i => by rw [he]; exact (div_mul_cancel₀ _ hp0).symm⟩

set_option maxHeartbeats 3800000 in
theorem iwasawa (g : bigU σ n) :
    ∃ p ∈ parabolic σ n, ∃ h ∈ bigK σ n, g = p * h := by
  apply iwasawa_of_reduction
  intro x
  have hnz : (0 : Fin (n+2)).rev ≠ 0 := by simp [Fin.ext_iff]
  have hg := gram_big x
  let v := fun i => x.val.val i 0
  have hz : pairing σ v v = 0 := (hg 0 0).trans (ite_eq_right hnz)
  have hn : ∃ i, v i ≠ 0 := by
    by_contra! h
    have hx : pairing σ v (fun i => x.val.val i (0 : Fin (n+2)).rev) = 1 :=
      (hg 0 _).trans (pin_same _)
    simp [pairing, h] at hx
  obtain ⟨a,ha,c,_,he⟩ := primitive_column hdeg hσ v hz hn
  refine ⟨a⁻¹, (bigK σ n).inv_mem ha, Subgroup.subset_closure ?_⟩
  intro i hi
  change ((a⁻¹).val.val * x.val.val) i 0 = 0
  have he' (j) : x.val.val j 0 = a.val.val j 0 * c := he j
  have hinv : (a⁻¹).val.val * a.val.val = 1 := a.val.inv_val
  rw [Matrix.mul_apply]
  simp only [he', ← mul_assoc, ← Finset.sum_mul, ← Matrix.mul_apply, hinv,
    Matrix.one_apply_ne (show i ≠ 0 from fun h => by subst i; exact Nat.lt_irrefl 0 hi),
    zero_mul]

end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

abbrev far (n : ℕ) : Fin (n+2) := Fin.last (n+1)

@[simp] theorem mid_ne_zero (i : Fin n) : mid n i ≠ 0 := by simp [mid, Fin.ext_iff]
@[simp] theorem zero_ne_mid (i : Fin n) : 0 ≠ mid n i := (mid_ne_zero i).symm
@[simp] theorem mid_ne_far (i : Fin n) : mid n i ≠ far n := by
  intro h
  have he : i.val + 1 = n+1 := congrArg Fin.val h
  omega
@[simp] theorem far_ne_mid (i : Fin n) : far n ≠ mid n i := (mid_ne_far i).symm
@[simp] theorem far_ne_zero (n : ℕ) : far n ≠ 0 := by simp [far, Fin.ext_iff]
@[simp] theorem zero_ne_far (n : ℕ) : 0 ≠ far n := (far_ne_zero n).symm
@[simp] theorem mid_inj {i j : Fin n} : mid n i = mid n j ↔ i = j := by
  simp [mid, Fin.ext_iff]
@[simp] theorem mid_rev (i : Fin n) : (mid n i).rev = mid n i.rev := by
  simp only [mid, Fin.ext_iff, Fin.val_rev]
  omega
set_option maxHeartbeats 3800000 in
theorem zero_rev (n : ℕ) : (0 : Fin (n+2)).rev = far n := by
  simp [far]
set_option maxHeartbeats 3800000 in
theorem far_rev (n : ℕ) : (far n).rev = 0 := by rw [← zero_rev, Fin.rev_rev]

set_option maxHeartbeats 3800000 in
theorem cases3 (i : Fin (n+2)) : i = 0 ∨ i = far n ∨ ∃ j, i = mid n j := by
  by_cases h : i.val = 0
  · exact .inl (Fin.ext h)
  by_cases e : i.val = n+1
  · exact .inr (.inl (Fin.ext e))
  exact .inr (.inr ⟨⟨i.val-1,by omega⟩,Fin.ext (by simp only [mid]; omega)⟩)

set_option maxHeartbeats 3800000 in
theorem sum3 (f : Fin (n+2) → K) :
    ∑ i, f i = (f 0 + ∑ i : Fin n, f (mid n i)) + f (far n) := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]; rfl

abbrev innerBlock (A : Matrix (Fin (n+2)) (Fin (n+2)) K) :=
  A.submatrix (mid n) (mid n)

set_option maxHeartbeats 3800000 in
theorem pair3 (σ : K ≃ₐ[LaurentSeries k] K) (v w : Fin (n+2) → K) :
    pairing σ v w = (σ (v 0) * w (far n) +
      pairing σ (fun i => v (mid n i)) (fun i => w (mid n i))) + σ (v (far n)) * w 0 := by
  rw [pairing, sum3]
  simp only [zero_rev, far_rev, mid_rev, pairing]

variable {g : bigU σ n}

set_option maxHeartbeats 3800000 in
theorem last_rule (hg : g ∈ parabolic σ n) (j : Fin (n+2)) :
    σ (g.val.val 0 0) * g.val.val (far n) j = pin (far n) j := by
  have h := gram_big g 0 j
  rw [pairing, Finset.sum_eq_single 0, zero_rev] at h
  · exact h
  · intro i _ hi
    rw [parabolic_col hg i (Nat.pos_of_ne_zero (fun e => hi (Fin.ext e))), map_zero, zero_mul]
  · simp

set_option maxHeartbeats 3800000 in
theorem corners (hg : g ∈ parabolic σ n) :
    σ (g.val.val 0 0) * g.val.val (far n) (far n) = 1 :=
  (last_rule hg _).trans (pin_same _)

set_option maxHeartbeats 3800000 in
theorem last_off (hg : g ∈ parabolic σ n) {j : Fin (n+2)} (hj : j ≠ far n) :
    g.val.val (far n) j = 0 := by
  have e := (last_rule hg j).trans (show (pin (far n) j : K) = 0 from ite_eq_right hj.symm)
  exact (mul_eq_zero.mp e).resolve_left (left_ne_zero_of_mul ((corners hg).trans_ne one_ne_zero))

set_option maxHeartbeats 3800000 in
theorem blockGram (hg : g ∈ parabolic σ n) :
    Gram σ (innerBlock g.val.val) := by
  intro i j
  have h := gram_big g (mid n i) (mid n j)
  rw [pair3] at h
  simpa only [last_off hg (mid_ne_far _), map_zero, zero_mul, mul_zero, zero_add, add_zero,
    mid_rev, pin, mid_inj, innerBlock, Matrix.submatrix_apply] using h

set_option maxHeartbeats 3800000 in
def isolate (A : Matrix (Fin (n+2)) (Fin (n+2)) K) :=
  Matrix.of fun i j : Fin (n+2) => if i ≠ j ∧ (i = 0 ∨ j = 0 ∨ i = far n ∨ j = far n) then 0 else A i j

set_option maxHeartbeats 3800000 in
theorem isolate_gram (hσ : Function.Involutive σ) (hg : g ∈ parabolic σ n) :
    Gram σ (isolate g.val.val) := by
  have e := corners hg
  have e' := congrArg σ e
  rw [map_mul, hσ _, map_one, mul_comm] at e'
  intro i j
  rw [pair3]
  rcases cases3 i with rfl | rfl | ⟨i,rfl⟩ <;>
    rcases cases3 j with rfl | rfl | ⟨j,rfl⟩ <;>
    simp only [pairing, isolate, Matrix.of_apply, pin, zero_rev, far_rev, mid_rev, mid_inj,
      mid_ne_zero, mid_ne_far, zero_ne_mid, far_ne_mid, far_ne_zero, zero_ne_far,
      ne_eq, not_false_eq_true, not_true_eq_false, or_false, false_or, true_or, or_true,
      and_false, false_and, true_and, and_true, ↓reduceIte, map_zero, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, e, e']
  exact blockGram hg i j

set_option maxHeartbeats 3800000 in
theorem parabolic_block_mul {h : bigU σ n} (hg : g ∈ parabolic σ n) (hh : h ∈ parabolic σ n) :
    innerBlock (g * h).val.val = innerBlock g.val.val * innerBlock h.val.val := by
  ext i j
  change (g.val.val * h.val.val) (mid n i) (mid n j) = _
  rw [Matrix.mul_apply, sum3, parabolic_col hg _ (Nat.succ_pos _),
      last_off hh (mid_ne_far _), zero_mul, mul_zero, zero_add, add_zero]
  simp only [Matrix.mul_apply,innerBlock,Matrix.submatrix_apply]

end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

set_option maxHeartbeats 3800000 in
theorem isolate_levi {g m₀ : bigU σ n} {h : smallGroup σ n} {a : Kˣ}
    (ha : (a : K) = g.val.val 0 0) (hg : g ∈ parabolic σ n)
    (hm : m₀.val.val = isolate g.val.val)
    (hh : h.val.val = innerBlock g.val.val) : Levi m₀ a h := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [hm, ha]; simp [isolate]
  · change m₀.val.val (far n) (far n) = _
    rw [hm, ha]
    simpa [isolate] using eq_inv_of_mul_eq_one_right (corners hg)
  · intro i j
    rw [hm,hh]
    simp [isolate,innerBlock]
  · intro i j hbad
    rw [hm, isolate, Matrix.of_apply]
    refine ite_eq_left ⟨?_,?_⟩
    · intro e
      subst j
      omega
    · simp only [Fin.ext_iff, Fin.val_zero, far, Fin.val_last]
      omega

set_option maxHeartbeats 3800000 in
theorem levi_in_P {m₀ : bigU σ n} {h : smallGroup σ n} {a : Kˣ} (hL : Levi m₀ a h) :
    m₀ ∈ parabolic σ n := by
  apply Subgroup.subset_closure
  intro i hi
  exact hL.2.2.2 i 0 (.inr (.inl ⟨hi.ne', rfl⟩))

set_option maxHeartbeats 3800000 in
theorem levi_unit_remainder {g m₀ : bigU σ n} {h : smallGroup σ n} {a : Kˣ}
    (ha : (a : K) = g.val.val 0 0) (hg : g ∈ parabolic σ n)
    (hL : Levi m₀ a h) (hh : h.val.val = innerBlock g.val.val) :
    ∃ u ∈ unip σ n, g = m₀ * u := by
  have hm := levi_in_P hL
  let u := m₀⁻¹ * g
  have hu := (parabolic σ n).mul_mem ((parabolic σ n).inv_mem hm) hg
  have he : g = m₀ * u := (mul_inv_cancel_left m₀ g).symm
  have hu0 : u.val.val 0 0 = 1 := by
    have hc := mul_first m₀ u (parabolic_col hu) 0
    rw [← he,hL.1,← ha] at hc
    exact mul_left_cancel₀ a.ne_zero (hc.symm.trans (mul_one _).symm)
  have huL := corners hu
  rw [hu0,map_one,one_mul] at huL
  have huB : innerBlock u.val.val = 1 := by
    have hB : innerBlock m₀.val.val = h.val.val := Matrix.ext (hL.2.2.1)
    have e := parabolic_block_mul hm hu
    rw [← he, hB, ← hh] at e
    have eq := congrArg (fun A => h.val.inv * A) e
    rw [← Matrix.mul_assoc, h.val.inv_val, Matrix.one_mul] at eq
    exact eq.symm
  refine ⟨u, Subgroup.subset_closure ?_, he⟩
  refine ⟨hu,?_,?_⟩
  · intro i
    rcases cases3 i with rfl | rfl | ⟨j,rfl⟩
    · exact hu0
    · exact huL
    · change innerBlock u.val.val j j = 1
      rw [huB, Matrix.one_apply_eq]
  · intro i j hij
    change innerBlock u.val.val i j = 0
    rw [huB, Matrix.one_apply_ne hij]

set_option maxHeartbeats 3800000 in
theorem split_parabolic (hi : Function.Involutive σ) {g : bigU σ n}
    (hg : g ∈ parabolic σ n) :
    ∃ (m₀ : bigU σ n) (a : Kˣ) (h : smallGroup σ n), Levi m₀ a h ∧
      ∃ u ∈ unip σ n, g = m₀ * u := by
  have hm := isolate_gram hi hg
  let A := isolate g.val.val
  let M : Matrix.GeneralLinearGroup (Fin (n+2)) K :=
    ⟨A, reflection σ A, mul_eq_one_comm.mp (gram_inv hm), gram_inv hm⟩
  let m₀ : bigU σ n := ⟨M, Subgroup.subset_closure ((gram_iff σ _ form_apply _).mpr hm)⟩
  have ha := σ.map_ne_zero_iff.mp (left_ne_zero_of_mul ((corners hg).trans_ne one_ne_zero))
  let a : Kˣ := Units.mk0 _ ha
  obtain ⟨h,hh⟩ := small_of_gram (blockGram hg)
  have hL : Levi m₀ a h := isolate_levi rfl hg rfl hh
  exact ⟨m₀, a, h, hL, levi_unit_remainder rfl hg hL hh⟩

set_option maxHeartbeats 3800000 in
theorem iwasawa_levi [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl) (g : bigU σ n) :
    ∃ (m₀ : bigU σ n) (a : Kˣ) (h : smallGroup σ n), Levi m₀ a h ∧
      ∃ u ∈ unip σ n, ∃ v ∈ bigK σ n, g = m₀ * u * v := by
  obtain ⟨p,hp,v,hv,rfl⟩ := iwasawa hdeg hσ g
  obtain ⟨m₀,a,h,hL,u,hu,rfl⟩ := split_parabolic (aut_involutive hdeg σ) hp
  exact ⟨m₀,a,h,hL,u,hu,v,hv,rfl⟩

end UnitaryV4

/- Adapted from p1W_r101/audit/OpenTail.lean. The parabolic and compact
   decomposition now follows from the degree and involution assumptions. -/

namespace HigherRank
open Submodule

variable {G V ι : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (H : Subgroup G → Prop) (τ : G →* (V ≃ₗ[ℂ] V))

set_option maxHeartbeats 3800000 in
def Smooth (φ : V →ₗ[ℂ] ℂ) : Prop :=
  ∃ L : Subgroup G, H L ∧
    ∀ h ∈ L, ∀ w : V, φ (τ h w) = φ w

set_option maxHeartbeats 3800000 in
def SmoothRep : Prop :=
  ∀ v : V, ∃ L : Subgroup G, H L ∧
    ∀ h ∈ L, τ h v = v

set_option maxHeartbeats 3800000 in
def Admissible : Prop :=
  ∀ L : Subgroup G, H L →
    Module.Finite ℂ (↥((⨅ h : L, LinearMap.ker ((τ h.1).toLinearMap - LinearMap.id)) :
      Submodule ℂ V))

variable {H τ} (B : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (pos : ∀ v, v ≠ 0 → 0 < (B v v).re)
    (inv : ∀ h : G, ∀ v w : V, B (τ h v) (τ h w) = B v w)
    (sm : SmoothRep H τ)

include sm inv in
set_option maxHeartbeats 3800000 in
theorem test_smooth (v : V) : Smooth H τ (B.flip v) := by
  obtain ⟨L, hl, hv⟩ := sm v
  refine ⟨L, hl, fun h hh w => ?_⟩
  change B (τ h w) v = B w v
  exact (congrArg (B (τ h w)) (hv h hh).symm).trans (inv h w v)

include pos sm inv in
set_option maxHeartbeats 3800000 in
theorem smooth_separates {x y : V}
    (h : ∀ φ, Smooth H τ φ → φ x = φ y) : x = y := by
  by_contra hne
  have hp := pos (x - y) (sub_ne_zero.mpr hne)
  have hz : B (x - y) (x - y) = 0 := by
    change (B.flip (x - y)) (x - y) = 0
    rw [map_sub, h _ (test_smooth B inv sm _), sub_self]
  rw [hz] at hp
  exact lt_irrefl _ hp

include pos sm inv in
set_option maxHeartbeats 3800000 in
theorem finite_tests (W : Submodule ℂ V) [Module.Finite ℂ W] :
    ∃ T : Finset (V →ₗ[ℂ] ℂ), (∀ φ ∈ T, Smooth H τ φ) ∧
      ∀ x ∈ W, ∀ y ∈ W, (∀ φ ∈ T, φ x = φ y) → x = y := by
  classical
  let b := Module.finBasis ℂ W
  let tests := fun i => B.flip (b i).val
  refine ⟨Finset.univ.image tests, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hφ
    exact test_smooth B inv sm _
  intro x hx y hy h
  by_contra hne
  let z : W := ⟨x - y, W.sub_mem hx hy⟩
  have vanish (i) : B (x - y) (b i).val = 0 := by
    change tests i (x - y) = 0
    rw [map_sub, h (tests i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), sub_self]
  have he : ∑ i, b.repr z i • (b i).val = x - y := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      congrArg W.subtype (b.sum_repr z)
  have hp := pos (x-y) (sub_ne_zero.mpr hne)
  have hz : B (x-y) (x-y) = 0 := by
    exact (congrArg (B (x-y)) he.symm).trans (by simp only [map_sum, map_smulₛₗ, vanish, smul_zero, Finset.sum_const_zero])
  rw [hz] at hp
  exact lt_irrefl _ hp

include pos sm inv in
set_option maxHeartbeats 3800000 in
theorem uniform_cut (W : Submodule ℂ V) [Module.Finite ℂ W] (D : ℂ → ι → V)
    (cuts : ∀ b : Finset ι, ∃ t : Finset ι, b ⊆ t ∧ ∀ s, ∑ i ∈ t, D s i ∈ W)
    (weak : ∀ φ, Smooth H τ φ → ∃ b : Finset ι, ∀ s i, i ∉ b → φ (D s i) = 0) :
    ∃ t : Finset ι, (∀ s, ∑ i ∈ t, D s i ∈ W) ∧
      ∀ φ, Smooth H τ φ → ∃ u : Finset ι, (∀ s i, i ∉ u → φ (D s i) = 0) ∧
        ∀ s, ∑ i ∈ u, D s i = ∑ i ∈ t, D s i := by
  classical
  obtain ⟨T, ht, sep⟩ := finite_tests B pos inv sm W
  choose a ha using weak
  let b := T.attach.biUnion (fun φ => a φ.val (ht φ.val φ.property))
  obtain ⟨t, hbt, hwt⟩ := cuts b
  refine ⟨t, hwt, fun φ hφ => ?_⟩
  obtain ⟨u, hu, hwu⟩ := cuts (t ∪ a φ hφ)
  have htu : t ⊆ u := Finset.subset_union_left.trans hu
  refine ⟨u, fun s i hi => ha φ hφ s i (fun hh => hi (hu (Finset.mem_union_right _ hh))), ?_⟩
  intro s
  apply sep _ (hwu s) _ (hwt s)
  intro ψ hψ
  rw [map_sum, map_sum]
  refine (Finset.sum_subset htu ?_).symm
  intro i _ hi
  exact ha ψ (ht ψ hψ) s i fun he => hi (hbt (Finset.mem_biUnion.mpr
    ⟨⟨ψ, hψ⟩, Finset.mem_attach _ _, he⟩))

end HigherRank

-- Rank independent parts of Conjectures.Langlands.LocalRamifiedUnitaryIntertwiningRationalityV2.Structure
-- Verified module, lines 973 to 1019 and 2293 to 2544.
namespace HigherRank
section Denominator

open Polynomial

set_option maxHeartbeats 3800000 in
noncomputable def factor (a : ℂ) : Polynomial ℂ := 1 - C a * X ^ 4

set_option maxHeartbeats 3800000 in
theorem factor_ne_zero (a : ℂ) : factor a ≠ 0 := by
  intro h
  have e := congrArg (Polynomial.eval 0) h
  simp [factor] at e

set_option maxHeartbeats 3800000 in
theorem factor_simple (a z : ℂ) : (factor a).rootMultiplicity z ≤ 1 := by
  by_contra! h
  have hr := Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity
    (show 0 < (factor a).rootMultiplicity z by omega)
  have hd := Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity h
  have he : 1 - a * z ^ 4 = 0 := by simpa [factor, IsRoot.def] using hr
  have ha : a ≠ 0 := by intro ha; simp [ha] at he
  have hz : z ≠ 0 := by intro hz; simp [hz] at he
  norm_num [IsRoot.def, factor, ha, hz] at hd

/- The two geometric factors share a root only if their coefficients agree. -/
set_option maxHeartbeats 3800000 in
theorem common_denominator (a b : ℂ) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ factor a ∣ Q ∧ factor b ∣ Q ∧
      ∀ (z : ℂ) (P : Polynomial ℂ), Q.rootMultiplicity z ≤ P.rootMultiplicity z + 1 := by
  by_cases hab : a = b
  · subst b
    exact ⟨factor a, factor_ne_zero a, dvd_refl _, dvd_refl _,
      fun z _ => (factor_simple a z).trans (Nat.le_add_left _ _)⟩
  have hn := mul_ne_zero (factor_ne_zero a) (factor_ne_zero b)
  refine ⟨factor a * factor b, hn, dvd_mul_right _ _, dvd_mul_left _ _, ?_⟩
  intro z P
  rw [Polynomial.rootMultiplicity_mul hn]
  apply le_trans _ (Nat.le_add_left 1 (P.rootMultiplicity z))
  by_cases h : (factor a).IsRoot z
  · have h' : ¬ (factor b).IsRoot z := by
      intro hb
      simp only [factor, IsRoot.def, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X,
        sub_eq_zero] at h hb
      have hz : z ≠ 0 := by intro hz; simp [hz] at h
      exact hab (mul_right_cancel₀ (pow_ne_zero 4 hz) (h.symm.trans hb))
    rw [rootMultiplicity_eq_zero h', Nat.add_zero]
    exact factor_simple a z
  · rw [rootMultiplicity_eq_zero h, Nat.zero_add]
    exact factor_simple b z

end Denominator

section Series

variable {ι : Type} {p : ι → ι} {d : ℕ}

/- A finite set of classes may always be enlarged to one closed under
contraction, since each orbit eventually reaches the central class. -/
set_option maxHeartbeats 3800000 in
theorem contraction_hull {o : ι} (ho : p o = o)
    (hp : ∀ x, ∃ n : ℕ, p^[n] x = o) (s : Finset ι) :
    ∃ t : Finset ι, s ⊆ t ∧ ∀ x ∈ t, p x ∈ t := by
  classical
  have horbit (x : ι) : ∃ t : Finset ι, x ∈ t ∧ ∀ y ∈ t, p y ∈ t := by
    obtain ⟨n, hn⟩ := hp x
    refine ⟨(Finset.range (n+1)).image (fun m => p^[m] x), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    · intro y hy
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
      have hle := Finset.mem_range.mp hm
      by_cases he : m = n
      · subst m
        exact Finset.mem_image.mpr ⟨n, hm, by rw [hn, ho]⟩
      · exact Finset.mem_image.mpr ⟨m+1, Finset.mem_range.mpr (by omega),
          Function.iterate_succ_apply' p m x⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Finset.empty_subset _, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨t, ht, ht'⟩ := ih
    obtain ⟨u, hu, hu'⟩ := horbit x
    refine ⟨u ∪ t, Finset.insert_subset (Finset.mem_union_left _ hu)
      (ht.trans Finset.subset_union_right), ?_⟩
    intro y hy
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hy).imp (hu' y) (ht' y))

set_option maxHeartbeats 3800000 in
theorem contraction_bound (e : ι ≃ ι × Fin d) (he : ∀ i, (e i).1 = p i)
    (f : ι → ℂ) (t : Finset ι) (ht : ∀ x ∈ t, p x ∈ t) :
    ∑ i ∈ t, ‖f (p i)‖ ≤ (d : ℝ) * ∑ i ∈ t, ‖f i‖ := by
  classical
  have hi : t.image e ⊆ t ×ˢ (Finset.univ : Finset (Fin d)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_product.mpr ⟨by rw [he]; exact ht x hx, Finset.mem_univ _⟩
  calc
    _ = ∑ y ∈ t.image e, ‖f y.1‖ := by rw [Finset.sum_image e.injective.injOn]; simp_rw [he]
    _ ≤ ∑ y ∈ t ×ˢ (Finset.univ : Finset (Fin d)), ‖f y.1‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => norm_nonneg _)
    _ = _ := by simp [Finset.sum_product_right]

set_option maxHeartbeats 3800000 in
theorem contraction_summable (e : ι ≃ ι × Fin d) (he : ∀ i, (e i).1 = p i)
    {o : ι} (ho : p o = o) (hp : ∀ x, ∃ n : ℕ, p^[n] x = o)
    (f : ι → ℂ) (a : ℂ) (ha : ‖a‖ * d < 1)
    (s : Finset ι) (hs : ∀ i ∉ s, f i = a * f (p i)) : Summable f := by
  classical
  let b := fun i => f i - a * f (p i)
  have hb (i : ι) (hi : i ∉ s) : b i = 0 := sub_eq_zero.mpr (hs i hi)
  apply Summable.of_norm
  refine summable_of_sum_le (c := (∑ i ∈ s, ‖b i‖) / (1 - ‖a‖ * d))
    (fun i => norm_nonneg _) ?_
  intro u
  obtain ⟨t, hut, hpt⟩ := contraction_hull ho hp (u ∪ s)
  have hst : s ⊆ t := Finset.subset_union_right.trans hut
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left.trans hut)
    (fun _ _ _ => norm_nonneg _)).trans ?_
  have heq : ∑ i ∈ s, ‖b i‖ = ∑ i ∈ t, ‖b i‖ :=
    Finset.sum_subset hst fun i _ hi => by rw [hb i hi, norm_zero]
  have hh : ∑ i ∈ t, ‖f i‖ ≤ ∑ i ∈ t, (‖b i‖ + ‖a‖ * ‖f (p i)‖) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h := norm_add_le (b i) (a * f (p i))
    rw [norm_mul, show b i + a * f (p i) = f i from sub_add_cancel _ _] at h
    exact h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  rw [le_div_iff₀ (sub_pos.mpr ha), heq]
  have h' := mul_le_mul_of_nonneg_left (contraction_bound e he f t hpt) (norm_nonneg a)
  linarith

set_option maxHeartbeats 3800000 in
theorem repeated_sum (e : ι ≃ ι × Fin d) (he : ∀ i, (e i).1 = p i)
    {f : ι → ℂ} (hf : Summable f) :
    HasSum (fun i => f (p i)) ((d : ℂ) * ∑' i, f i) := by
  let F : ι × Fin d → ℂ := fun y => f y.1
  have hF : Summable F := by
    have h := (summable_norm_iff.mpr hf).mul_of_nonneg
      (hasSum_fintype (fun _ : Fin d => (1 : ℝ))).summable (fun _ => norm_nonneg _)
      (fun _ => zero_le_one)
    apply Summable.of_norm
    simpa only [F, mul_one] using h
  have hs : HasSum F ((d : ℂ) * ∑' i, f i) := by
    convert hF.hasSum using 1
    rw [hF.tsum_prod]
    simp [F, tsum_fintype, tsum_mul_left]
  convert e.hasSum_iff.mpr hs using 1
  funext i
  simp only [Function.comp_apply, F, he]

/- Sum the annuli using the first difference under contraction. This
telescopes the entire tail without any choice of coset representatives. -/
set_option maxHeartbeats 3800000 in
theorem geometric_defect (e : ι ≃ ι × Fin d) (he : ∀ i, (e i).1 = p i)
    {o : ι} (ho : p o = o) (hp : ∀ x, ∃ n : ℕ, p^[n] x = o)
    (f : ι → ℂ) (a : ℂ) (ha : ‖a‖ * d < 1)
    (s : Finset ι) (hs : ∀ i ∉ s, f i = a * f (p i)) :
    HasSum f ((∑ i ∈ s, (f i - a * f (p i))) / (1 - a * d)) := by
  have hf := contraction_summable e he ho hp f a ha s hs
  have hh := hf.hasSum.sub ((repeated_sum e he hf).mul_left a)
  have hb : HasSum (fun i => f i - a * f (p i)) (∑ i ∈ s, (f i - a * f (p i))) :=
    hasSum_sum_of_ne_finset_zero fun i hi => sub_eq_zero.mpr (hs i hi)
  have hne : 1 - a * (d : ℂ) ≠ 0 := by
    intro hx
    have h := congrArg norm (sub_eq_zero.mp hx)
    rw [norm_mul, norm_one, Complex.norm_natCast] at h
    exact ha.ne h.symm
  rw [← hh.unique hb, show (∑' i, f i) - a * (d * ∑' i, f i) =
    (∑' i, f i) * (1 - a * d) by ring, mul_div_cancel_right₀ _ hne]
  exact hf.hasSum

end Series

section Rational

open Polynomial

set_option maxHeartbeats 3800000 in
noncomputable def parameter (q : ℕ) (s : ℂ) : ℂ := (q : ℂ) ^ (-s)

set_option maxHeartbeats 3800000 in
theorem parameter_ne {q : ℕ} (hq : 1 < q) (s : ℂ) : parameter q s ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (show q ≠ 0 by omega)))

set_option maxHeartbeats 3800000 in
theorem parameter_lt {q : ℕ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    ‖parameter q s‖ < 1 := by
  have hr : (1 : ℝ) < q := by exact_mod_cast hq
  rw [parameter, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hr), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hr (neg_neg_of_pos hs)

set_option maxHeartbeats 3800000 in
theorem parameter_zpow {q : ℕ} (hq : 1 < q) (j : ℤ) (s : ℂ) :
    (((q : ℝ)^(-j) : ℝ) : ℂ) ^ s = parameter q s ^ j := by
  have ha : (q : ℂ).arg = 0 := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (by positivity)]
  rw [Complex.ofReal_zpow, Complex.ofReal_natCast,
    ← Complex.cpow_int_mul' (x := (q:ℂ)) (n := -j)
      (by rw [ha, mul_zero]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [ha, mul_zero]; exact Real.pi_pos.le), Int.cast_neg, neg_mul, ← mul_neg,
    Complex.cpow_int_mul]
  rfl

set_option maxHeartbeats 3800000 in
def Laurent (q : ℕ) (F : ℂ → ℂ) : Prop :=
  ∃ (j : ℤ) (P : Polynomial ℂ), ∀ s, F s = parameter q s ^ j * P.eval (parameter q s)

namespace Laurent

variable {q : ℕ} {F G : ℂ → ℂ}

set_option maxHeartbeats 3800000 in
theorem const (q : ℕ) (a : ℂ) : Laurent q (fun _ => a) :=
  ⟨0, C a, by simp⟩

set_option maxHeartbeats 3800000 in
theorem power (q : ℕ) (j : ℤ) : Laurent q (fun s => parameter q s ^ j) :=
  ⟨j, 1, by simp⟩

set_option maxHeartbeats 3800000 in
theorem mul (hF : Laurent q F) (hG : Laurent q G) (hq : 1 < q) :
    Laurent q (fun s => F s * G s) := by
  obtain ⟨j, P, hP⟩ := hF
  obtain ⟨l, Q, hQ⟩ := hG
  exact ⟨j+l, P*Q, fun s => by dsimp only; rw [hP, hQ, eval_mul, zpow_add₀ (parameter_ne hq s)]; ring⟩

set_option maxHeartbeats 3800000 in
theorem shift (hF : Laurent q F) (hq : 1 < q) :
    ∃ j : ℤ, ∀ l : ℤ, l ≤ j → ∃ P : Polynomial ℂ, ∀ s,
      F s = parameter q s ^ l * P.eval (parameter q s) := by
  obtain ⟨j, P, hP⟩ := hF
  refine ⟨j, fun l hl => ⟨X ^ (j-l).toNat * P, ?_⟩⟩
  intro s
  rw [hP, eval_mul, eval_pow, eval_X, ← mul_assoc,
    ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hl),
    ← zpow_add₀ (parameter_ne hq s), add_sub_cancel]

set_option maxHeartbeats 3800000 in
theorem add (hF : Laurent q F) (hG : Laurent q G) (hq : 1 < q) :
    Laurent q (fun s => F s + G s) := by
  obtain ⟨j, hj⟩ := hF.shift hq
  obtain ⟨l, hl⟩ := hG.shift hq
  obtain ⟨P, hP⟩ := hj _ (min_le_left j l)
  obtain ⟨Q, hQ⟩ := hl _ (min_le_right j l)
  exact ⟨min j l, P+Q, fun s => by dsimp only; rw [hP, hQ, eval_add, mul_add]⟩

set_option maxHeartbeats 3800000 in
theorem sub (hF : Laurent q F) (hG : Laurent q G) (hq : 1 < q) :
    Laurent q (fun s => F s - G s) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hF.add ((const q (-1)).mul hG hq) hq

set_option maxHeartbeats 3800000 in
theorem sum {ι : Type} (t : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i, Laurent q (f i)) (hq : 1 < q) :
    Laurent q (fun s => ∑ i ∈ t, f i s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const q 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih hq

set_option maxHeartbeats 3800000 in
theorem divide (hF : Laurent q F) {D Q : Polynomial ℂ} (hd : D ∣ Q) :
    ∃ (j : ℤ) (P : Polynomial ℂ), ∀ s, Q.eval (parameter q s) ≠ 0 →
      F s / D.eval (parameter q s) =
        parameter q s ^ j * (P.eval (parameter q s) / Q.eval (parameter q s)) := by
  obtain ⟨j, P, hP⟩ := hF
  obtain ⟨R, rfl⟩ := hd
  refine ⟨j, P*R, ?_⟩
  intro s hs
  rw [eval_mul] at hs
  rw [hP, eval_mul, eval_mul, mul_div_mul_right _ _ (right_ne_zero_of_mul hs), mul_div_assoc]

end Laurent

variable {ι V : Type} [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 3800000 in
noncomputable def annularValue (q d : ℕ) (a : ℂ) (p : ι → ι) (t : Finset ι)
    (F : ℂ → ι → V) (s : ℂ) : V :=
  ((factor a).eval (parameter q s))⁻¹ •
    ∑ i ∈ t, (F s i - (a * parameter q s ^ 4 / d) • F s (p i))

set_option maxHeartbeats 3800000 in
theorem annular_apply (q d : ℕ) (a : ℂ) (p : ι → ι) (t : Finset ι)
    (F : ℂ → ι → V) (s : ℂ) (φ : V →ₗ[ℂ] ℂ) :
    φ (annularValue q d a p t F s) =
      (∑ i ∈ t, (φ (F s i) - (a * parameter q s ^ 4 / d) * φ (F s (p i)))) /
        (factor a).eval (parameter q s) := by
  simp only [annularValue, map_smul, map_sum, map_sub, smul_eq_mul, div_eq_mul_inv]
  rw [mul_comm]

set_option maxHeartbeats 3800000 in
theorem annular_rational {q d : ℕ} (hq : 1 < q) (a : ℂ)
    (p : ι → ι) (t : Finset ι) (F : ℂ → ι → V) (φ : V →ₗ[ℂ] ℂ)
    (hF : ∀ i, Laurent q fun s => φ (F s i)) {Q : Polynomial ℂ} (hQ : factor a ∣ Q) :
    ∃ (j : ℤ) (P : Polynomial ℂ), ∀ s, Q.eval (parameter q s) ≠ 0 →
      φ (annularValue q d a p t F s) =
        parameter q s ^ j * (P.eval (parameter q s) / Q.eval (parameter q s)) := by
  have hr : Laurent q (fun s => a * parameter q s ^ 4 / d) := by
    simpa only [zpow_ofNat, div_eq_mul_inv] using
      ((Laurent.const q a).mul (Laurent.power q 4) hq).mul (Laurent.const q (d : ℂ)⁻¹) hq
  simp_rw [annular_apply]
  exact (Laurent.sum t (fun i s => φ (F s i) - (a * parameter q s ^ 4 / d) * φ (F s (p i)))
    (fun i => (hF i).sub (hr.mul (hF (p i)) hq) hq) hq).divide hQ

set_option maxHeartbeats 3800000 in
theorem annular_hasSum {q d : ℕ} (hq : 1 < q) (hd : 0 < d)
    {a : ℂ} (ha : ‖a‖ = 1) {p : ι → ι}
    (e : ι ≃ ι × Fin d) (he : ∀ i, (e i).1 = p i)
    {o : ι} (ho : p o = o) (hp : ∀ x, ∃ n : ℕ, p^[n] x = o)
    (t : Finset ι) (F : ℂ → ι → V) (s : ℂ) (hs : 0 < s.re)
    (ht : ∀ i ∉ t, F s i = (a * parameter q s ^ 4 / d) • F s (p i))
    (φ : V →ₗ[ℂ] ℂ) :
    HasSum (fun i => φ (F s i)) (φ (annularValue q d a p t F s)) := by
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc : ‖a * parameter q s ^ 4 / d‖ * d < 1 := by
    rw [norm_div, Complex.norm_natCast, div_mul_cancel₀ _ hdr, norm_mul, norm_pow, ha, one_mul]
    exact pow_lt_one₀ (norm_nonneg _) (parameter_lt hq hs) (by decide)
  have H := geometric_defect e he ho hp (fun i => φ (F s i)) _ hc t
    (fun i hi => by rw [ht i hi, map_smul, smul_eq_mul])
  rw [div_mul_cancel₀ _ hdc] at H
  rw [annular_apply, factor, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
  exact H

end Rational
end HigherRank

namespace HigherRank
open Polynomial

variable {G V ι : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {H : Subgroup G → Prop} {τ : G →* (V ≃ₗ[ℂ] V)}
    (B : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (pos : ∀ v, v ≠ 0 → 0 < (B v v).re)
    (inv : ∀ h : G, ∀ v w : V, B (τ h v) (τ h w) = B v w)
    (sm : SmoothRep H τ) (adm : Admissible H τ)

set_option maxHeartbeats 3800000 in
noncomputable def defect (q d : ℕ) (a : ℂ) (p : ι → ι) (F : ℂ → ι → V)
    (s : ℂ) (i : ι) : V := F s i - (a * parameter q s ^ 4 / d) • F s (p i)

set_option maxHeartbeats 3800000 in
def FixedCuts (H : Subgroup G → Prop) (τ : G →* (V ≃ₗ[ℂ] V)) (D : ℂ → ι → V) : Prop :=
  ∃ L : Subgroup G, H L ∧
    ∀ b : Finset ι, ∃ t : Finset ι, b ⊆ t ∧ ∀ s, ∀ h ∈ L,
      τ h (∑ i ∈ t, D s i) = ∑ i ∈ t, D s i

set_option maxHeartbeats 3800000 in
def WeakTail (H : Subgroup G → Prop) (τ : G →* (V ≃ₗ[ℂ] V)) (q : ℕ) (a : ℂ)
    (F : ℂ → ι → V) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ (p : ι → ι) (e : ι ≃ ι × Fin d), (∀ i, (e i).1 = p i) ∧
    ∃ o, p o = o ∧ (∀ i, ∃ j : ℕ, p^[j] i = o) ∧
    FixedCuts H τ (defect q d a p F) ∧
    ∀ φ, Smooth H τ φ → ∃ b : Finset ι, ∀ s i, i ∉ b → φ (defect q d a p F s i) = 0

include pos inv sm adm in
set_option maxHeartbeats 3800000 in
theorem admissible_cut (D : ℂ → ι → V) (fix : FixedCuts H τ D)
    (weak : ∀ φ, Smooth H τ φ → ∃ b : Finset ι, ∀ s i, i ∉ b → φ (D s i) = 0) :
    ∃ t : Finset ι, ∀ φ, Smooth H τ φ → ∃ u : Finset ι,
      (∀ s i, i ∉ u → φ (D s i) = 0) ∧ ∀ s, ∑ i ∈ u, D s i = ∑ i ∈ t, D s i := by
  obtain ⟨L, hl, cuts⟩ := fix
  let W : Submodule ℂ V := ⨅ h : L, LinearMap.ker ((τ h.1).toLinearMap - LinearMap.id)
  let : Module.Finite ℂ W := adm L hl
  have hw : ∀ b : Finset ι, ∃ t : Finset ι, b ⊆ t ∧ ∀ s, ∑ i ∈ t, D s i ∈ W := by
    intro b
    obtain ⟨t, hb, ht⟩ := cuts b
    refine ⟨t, hb, fun s => (Submodule.mem_iInf _).mpr fun h => LinearMap.mem_ker.mpr ?_⟩
    exact sub_eq_zero.mpr (ht s h.1 h.2)
  obtain ⟨t, _, ht⟩ := uniform_cut B pos inv sm W D hw weak
  exact ⟨t, ht⟩

include pos inv sm adm in
set_option maxHeartbeats 3800000 in
theorem continue_weak {q : ℕ} (hq : 1 < q) {a : ℂ} (ha : ‖a‖ = 1)
    {Q : Polynomial ℂ} (hdvd : factor a ∣ Q)
    (F : ℂ → ι → V) (tail : WeakTail H τ q a F)
    (hf : ∀ i, ∀ φ, Smooth H τ φ → Laurent q (fun s => φ (F s i))) :
    ∃ A : ℂ → V,
      (∀ s : ℂ, 0 < s.re → ∀ φ, Smooth H τ φ →
        HasSum (fun i => φ (F s i)) (φ (A s))) ∧
      ∀ φ, Smooth H τ φ → ∃ (j : ℤ) (P : Polynomial ℂ),
        ∀ s, Q.eval (parameter q s) ≠ 0 →
          φ (A s) = parameter q s ^ j * (P.eval (parameter q s) / Q.eval (parameter q s)) := by
  obtain ⟨d, hd, p, e, he, o, ho, hp, fix, weak⟩ := tail
  obtain ⟨t, ht⟩ := admissible_cut B pos inv sm adm _ fix weak
  refine ⟨annularValue q d a p t F, ?_, fun φ hφ =>
    annular_rational hq a p t F φ (fun i => hf i φ hφ) hdvd⟩
  intro s hs φ hφ
  obtain ⟨u, hu, heq⟩ := ht φ hφ
  have hr (i : ι) (hi : i ∉ u) :
      φ (F s i) = (a * parameter q s ^ 4 / d) • φ (F s (p i)) := by
    have h := hu s i hi
    rw [defect, map_sub, map_smul] at h
    exact sub_eq_zero.mp h
  have hequiv : annularValue q d a p u F s = annularValue q d a p t F s :=
    congrArg (fun v : V => ((factor a).eval (parameter q s))⁻¹ • v) (heq s)
  rw [← hequiv]
  have h := annular_hasSum hq hd ha e he ho hp u
    (fun z i => φ (F z i)) s hs hr (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  simpa only [LinearMap.id_apply, annularValue, map_smul, map_sum, map_sub] using h

end HigherRank

namespace HigherRank
open Polynomial

variable {G V U : Type} [Group G] [Group U] [AddCommGroup V] [Module ℂ V]
    {H : Subgroup G → Prop} {τ : G →* (V ≃ₗ[ℂ] V)}
    (B : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (pos : ∀ v, v ≠ 0 → 0 < (B v v).re)
    (inv : ∀ h : G, ∀ v w : V, B (τ h v) (τ h w) = B v w)
    (sm : SmoothRep H τ) (adm : Admissible H τ)

abbrev fiber (N L : Subgroup U) (g : U) : Subgroup N :=
  (L.map (MulAut.conj g).toMonoidHom).comap N.subtype

set_option maxHeartbeats 3800000 in
noncomputable def weight (C N L : Subgroup U) (g : U) : ℂ :=
  let N₀ := C.comap N.subtype
  let D := fiber N L g
  (Nat.card (D ⧸ (N₀.subgroupOf D)) : ℂ) / (Nat.card (N₀ ⧸ (D.subgroupOf N₀)) : ℂ)

set_option maxHeartbeats 3800000 in
noncomputable def integrand (C N L : Subgroup U) (w g : U)
    (f : ℂ → U → V) (s : ℂ) (i : N ⧸ fiber N L g) : V :=
  weight C N L g • f s (w * (Quotient.out i).val * g)

set_option maxHeartbeats 3800000 in
def Input (H : Subgroup G → Prop) (τ : G →* (V ≃ₗ[ℂ] V)) (q : ℕ) (a : ℂ)
    (R : Subgroup U → Prop) (C N : Subgroup U) (w : U) (flat : (ℂ → U → V) → Prop) : Prop :=
  ∀ f, flat f →
    (∀ x, ∀ φ, Smooth H τ φ → Laurent q (fun s => φ (f s x))) ∧
    ∃ L : Subgroup U, R L ∧
      (∀ s g, ∀ h ∈ L, f s (g*h) = f s g) ∧
      ∀ g, WeakTail H τ q a (integrand C N L w g f)

set_option maxHeartbeats 3800000 in
def Intertwines (H : Subgroup G → Prop) (τ : G →* (V ≃ₗ[ℂ] V)) (q : ℕ)
    (R : Subgroup U → Prop) (C N : Subgroup U) (w : U) (flat : (ℂ → U → V) → Prop)
    (Q : Polynomial ℂ) (M : (ℂ → U → V) → ℂ → U → V) : Prop :=
  ∀ f, flat f →
    (∃ L : Subgroup U, R L ∧
      (∀ s g, ∀ l ∈ L, f s (g*l) = f s g) ∧
      ∃ s₀ : ℝ, ∀ s : ℂ, s₀ < s.re → ∀ g : U,
        let D := fiber N L g
        let vol := weight C N L g
        ∀ φ, Smooth H τ φ →
          Summable (fun i : N ⧸ D => vol * φ (f s (w * (Quotient.out i).val * g))) ∧
          φ (M f s g) = ∑' i : N ⧸ D, vol * φ (f s (w * (Quotient.out i).val * g))) ∧
    (∀ g : U, ∀ φ, Smooth H τ φ →
      ∃ (j : ℤ) (P : Polynomial ℂ),
        (∀ s : ℂ, Q.eval (parameter q s) ≠ 0 →
          φ (M f s g) = parameter q s ^ j *
            (P.eval (parameter q s) / Q.eval (parameter q s))) ∧
        (∀ s₀ : ℂ, s₀.re = 0 → Q.rootMultiplicity (parameter q s₀) ≤
          P.rootMultiplicity (parameter q s₀) + 1))

include pos inv sm adm in
set_option maxHeartbeats 3800000 in
theorem construct {q : ℕ} (hq : 1 < q) {a : ℂ} (ha : ‖a‖ = 1)
    {R : Subgroup U → Prop} {C N : Subgroup U} {w : U} {flat : (ℂ → U → V) → Prop}
    (input : Input H τ q a R C N w flat)
    {Q : Polynomial ℂ} (hd : factor a ∣ Q)
    (hsimple : ∀ (z : ℂ) (P : Polynomial ℂ), Q.rootMultiplicity z ≤ P.rootMultiplicity z + 1) :
    ∃ M, Intertwines H τ q R C N w flat Q M := by
  classical
  have hex (f) (hf : flat f) := (input f hf).2
  choose L hL hfix tail using hex
  have hp (f) (hf : flat f) (g : U) :=
    continue_weak B pos inv sm adm hq ha hd _ (tail f hf g) (by
      intro i φ hφ
      simp only [integrand, map_smul, smul_eq_mul]
      exact (Laurent.const _ _).mul ((input f hf).1 _ φ hφ) hq)
  choose A hA hP using hp
  let M := fun f s g => if hf : flat f then A f hf g s else 0
  refine ⟨M, ?_⟩
  intro f hf
  constructor
  · refine ⟨L f hf, hL f hf, hfix f hf, 0, ?_⟩
    intro s hs g D vol φ hφ
    have h := hA f hf g s hs φ hφ
    simp only [integrand, map_smul, smul_eq_mul] at h
    simp only [M, dite_eq_left hf]
    exact ⟨h.summable, h.tsum_eq.symm⟩
  · intro g φ hφ
    obtain ⟨j, P, he⟩ := hP f hf g φ hφ
    exact ⟨j, P, by simpa only [M, dite_eq_left hf] using he, fun _ _ => hsimple _ _⟩

include pos inv sm adm in
set_option maxHeartbeats 3800000 in
theorem construct_pair {q : ℕ} (hq : 1 < q) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {R : Subgroup U → Prop} {C N : Subgroup U} {w : U} {flat dual : (ℂ → U → V) → Prop}
    (input : Input H τ q a R C N w flat) (other : Input H τ q b R C N w dual) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∃ M Mdual,
      Intertwines H τ q R C N w flat Q M ∧ Intertwines H τ q R C N w dual Q Mdual := by
  obtain ⟨Q, hQ, hl, hr, simple⟩ := common_denominator a b
  obtain ⟨M, hM⟩ := construct B pos inv sm adm hq ha input hl simple
  obtain ⟨D, hD⟩ := construct B pos inv sm adm hq hb other hr simple
  exact ⟨Q, hQ, M, D, hM, hD⟩

end HigherRank

namespace HigherRank

variable {G V ι : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {H : Subgroup G → Prop} {τ : G →* (V ≃ₗ[ℂ] V)}

set_option maxHeartbeats 3800000 in
def CompactCoefficients (A₀ : Subgroup G) (H : Subgroup G → Prop) (τ : G →* (V ≃ₗ[ℂ] V)) : Prop :=
  ∀ v, ∀ φ, Smooth H τ φ →
    Set.Finite {c : G ⧸ A₀ | φ (τ (Quotient.out c) v) ≠ 0}

set_option maxHeartbeats 3800000 in
theorem rep_mul (a b : G) (v : V) :
    τ a (τ b v) = τ (a * b) v := by rw [map_mul]; rfl

set_option maxHeartbeats 3800000 in
theorem orbit_finite {A₀ : Subgroup G} (hfi : ∀ L : Subgroup G, H L → (L.subgroupOf A₀).FiniteIndex)
    (sm : SmoothRep H τ) (v : V) :
    Set.Finite (Set.range (fun h : A₀ => τ h.val v)) := by
  obtain ⟨L, ho, hl⟩ := sm v
  have hf := hfi L ho
  let D := L.subgroupOf A₀
  let r := fun c : A₀ ⧸ D => τ (Quotient.out c).val v
  have : Finite (A₀ ⧸ D) := Subgroup.finiteIndex_iff_finite_quotient.mp hf
  apply (Set.finite_range r).subset
  rintro _ ⟨h,rfl⟩
  let c : A₀ ⧸ D := h
  have he : ((Quotient.out c : A₀) : A₀ ⧸ D) = h := Quotient.out_eq c
  have hh := QuotientGroup.eq.mp he
  have hh' : (Quotient.out c).val⁻¹ * h.val ∈ L := hh
  refine ⟨c, ?_⟩
  change τ (Quotient.out c).val v = τ h.val v
  have heq := congrArg (τ (Quotient.out c).val) (hl _ hh')
  rw [rep_mul, mul_inv_cancel_left] at heq
  exact heq.symm

set_option maxHeartbeats 3800000 in
theorem compact_all_representatives {A₀ : Subgroup G} (hfi : ∀ L : Subgroup G, H L → (L.subgroupOf A₀).FiniteIndex)
    (sm : SmoothRep H τ) (cpt : CompactCoefficients A₀ H τ)
    (v : V) (φ : V →ₗ[ℂ] ℂ) (hφ : Smooth H τ φ) :
    ∃ S : Set (G ⧸ A₀), S.Finite ∧ ∀ g : G, φ (τ g v) ≠ 0 → (g : G ⧸ A₀) ∈ S := by
  let A := Set.range (fun h : A₀ => τ h.val v)
  let B := fun w : V => {c : G ⧸ A₀ | φ (τ (Quotient.out c) w) ≠ 0}
  refine ⟨⋃ w ∈ A, B w, (orbit_finite hfi sm v).biUnion (fun w _ => cpt w φ hφ), ?_⟩
  intro g hg
  let c : G ⧸ A₀ := g
  have he : ((Quotient.out c : G) : G ⧸ A₀) = g := Quotient.out_eq c
  let h : A₀ := ⟨(Quotient.out c)⁻¹ * g, QuotientGroup.eq.mp he⟩
  refine Set.mem_iUnion₂.mpr ⟨τ h.val v, ⟨h,rfl⟩, ?_⟩
  change φ (τ (Quotient.out c) (τ ((Quotient.out c)⁻¹ * g) v)) ≠ 0
  rw [rep_mul, mul_inv_cancel_left]
  exact hg

set_option maxHeartbeats 3800000 in
theorem finite_defect {A₀ : Subgroup G} (hfi : ∀ L : Subgroup G, H L → (L.subgroupOf A₀).FiniteIndex)
    (sm : SmoothRep H τ) (cpt : CompactCoefficients A₀ H τ)
    (D : ℂ → ι → V) (A : Set V) (ha : A.Finite) (g : ι → G)
    (escape : ∀ c : G ⧸ A₀, {i | (g i : G ⧸ A₀) = c}.Finite)
    (t : Finset ι) (geometry : ∀ s i, i ∉ t → ∃ v ∈ A, ∃ z : ℂ, D s i = z • τ (g i) v) :
    ∀ φ, Smooth H τ φ → ∃ b : Finset ι, ∀ s i, i ∉ b → φ (D s i) = 0 := by
  classical
  intro φ hφ
  choose S hs hmem using fun v => compact_all_representatives hfi sm cpt v φ hφ
  have e := (ha.biUnion (fun v _ => hs v)).biUnion fun c _ => escape c
  refine ⟨t ∪ e.toFinset, ?_⟩
  intro s i hi
  obtain ⟨v,hv,z,he⟩ := geometry s i (fun h => hi (Finset.mem_union_left _ h))
  have hz : φ (τ (g i) v) = 0 := by
    by_contra h
    apply hi
    apply Finset.mem_union_right
    rw [Set.Finite.mem_toFinset]
    exact Set.mem_iUnion₂.mpr ⟨(g i : G ⧸ A₀), Set.mem_iUnion₂.mpr ⟨v,hv,hmem v _ h⟩,rfl⟩
  rw [he, map_smul, hz, smul_zero]

end HigherRank

namespace HigherRank
open Polynomial

variable {G V U ι : Type} [Group G] [Group U] [AddCommGroup V] [Module ℂ V]
    {H : Subgroup G → Prop} {τ : G →* (V ≃ₗ[ℂ] V)}

set_option maxHeartbeats 3800000 in
theorem cuts_of_level (D : ℂ → ι → V) (level : ι → ℕ)
    (finite : ∀ n, {i | level i ≤ n}.Finite)
    (L : Subgroup G) (hl : H L)
    (equiv : ∀ h ∈ L, ∃ e : ι ≃ ι, (∀ i, level (e i) = level i) ∧
      ∀ s i, τ h (D s i) = D s (e i)) : FixedCuts H τ D := by
  classical
  refine ⟨L, hl, fun b => ?_⟩
  let t := (finite (b.sup level)).toFinset
  have mem (i : ι) : i ∈ t ↔ level i ≤ b.sup level := (finite (b.sup level)).mem_toFinset
  refine ⟨t, fun i hi => (mem i).mpr (Finset.le_sup (f := level) hi), ?_⟩
  intro s h hh
  obtain ⟨e, he, hd⟩ := equiv h hh
  rw [map_sum]
  exact Finset.sum_equiv e (fun i => by rw [mem, mem, he]) (fun i _ => hd s i)

set_option maxHeartbeats 3800000 in
theorem weak_tail_of_geometry {A₀ : Subgroup G} (hfi : ∀ L : Subgroup G, H L → (L.subgroupOf A₀).FiniteIndex)
    (sm : SmoothRep H τ) (cpt : CompactCoefficients A₀ H τ)
    {q d : ℕ} {a : ℂ} {F : ℂ → ι → V} (hd : 0 < d) (p : ι → ι)
    (e : ι ≃ ι × Fin d) (he : ∀ i, (e i).1 = p i)
    (o : ι) (ho : p o = o) (hp : ∀ i, ∃ j : ℕ, p^[j] i = o)
    (fix : FixedCuts H τ (defect q d a p F))
    (A : Set V) (ha : A.Finite) (g : ι → G)
    (escape : ∀ c : G ⧸ A₀, {i | (g i : G ⧸ A₀) = c}.Finite)
    (t : Finset ι)
    (geometry : ∀ s i, i ∉ t → ∃ v ∈ A, ∃ z : ℂ, defect q d a p F s i = z • τ (g i) v) :
    WeakTail H τ q a F :=
  ⟨d, hd, p, e, he, o, ho, hp, fix, finite_defect hfi sm cpt _ A ha g escape t geometry⟩

set_option maxHeartbeats 3800000 in
theorem section_laurent {q : ℕ} (hq : 1 < q) (f : ℂ → V)
    (j : ℤ) (z b : ℂ) (v : V)
    (rule : ∀ s : ℂ, f s = (z * (((q : ℝ) ^ (-j) : ℝ) : ℂ) ^ (s+b)) • v)
    (φ : V →ₗ[ℂ] ℂ) : Laurent q (fun s => φ (f s)) := by
  let r : ℂ := (((q : ℝ) ^ (-j) : ℝ) : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨j, C (z * r ^ b * φ v), ?_⟩
  intro s
  dsimp only
  rw [rule s, map_smul, smul_eq_mul, Complex.cpow_add _ _ hr, parameter_zpow hq j s, eval_C]
  unfold r
  ring

set_option maxHeartbeats 3800000 in
def Composition (q : ℕ) (C : Subgroup U)
    (flat dual : (ℂ → U → V) → Prop) (Q : Polynomial ℂ)
    (M D : (ℂ → U → V) → ℂ → U → V) : Prop :=
  ∃ (k : ℤ) (P R : Polynomial ℂ), P ≠ 0 ∧ R ≠ 0 ∧
    ∀ f, flat f → ∀ s : ℂ, Q.eval (parameter q s) ≠ 0 → Q.eval ((q : ℂ)^s) ≠ 0 →
      R.eval (parameter q s) ≠ 0 →
      ∀ f', dual f' → (∀ h ∈ C, f' (-s) h = M f s h) →
      ∀ g, D f' (-s) g = (parameter q s ^ k * (P.eval (parameter q s) /
        R.eval (parameter q s))) • f s g

set_option maxHeartbeats 3800000 in
theorem composition_of_tests
    (B : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (pos : ∀ v, v ≠ 0 → 0 < (B v v).re)
    (inv : ∀ h : G, ∀ v w : V, B (τ h v) (τ h w) = B v w)
    (sm : SmoothRep H τ)
    {q : ℕ} {C : Subgroup U} {flat dual : (ℂ → U → V) → Prop}
    {Q : Polynomial ℂ} {M D : (ℂ → U → V) → ℂ → U → V}
    (k : ℤ) (P R : Polynomial ℂ) (hP : P ≠ 0) (hR : R ≠ 0)
    (formula : ∀ f, flat f → ∀ s : ℂ, Q.eval (parameter q s) ≠ 0 → Q.eval ((q : ℂ)^s) ≠ 0 →
      R.eval (parameter q s) ≠ 0 → ∀ f', dual f' → (∀ h ∈ C, f' (-s) h = M f s h) →
      ∀ g, ∀ φ, Smooth H τ φ → φ (D f' (-s) g) = parameter q s ^ k *
        (P.eval (parameter q s) / R.eval (parameter q s)) * φ (f s g)) :
    Composition q C flat dual Q M D := by
  refine ⟨k, P, R, hP, hR, ?_⟩
  intro f hf s hs ht hu f' hf' agree g
  apply smooth_separates B pos inv sm
  intro φ hφ
  rw [map_smul, smul_eq_mul]
  exact formula f hf s hs ht hu f' hf' agree g φ hφ

end HigherRank

namespace HigherRank
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul

-- Adapted from the verified LocalRamifiedUnitaryIntertwiningRationalityV2.Structure
-- with a general matrix subgroup in place of the ambient group.
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

noncomputable abbrev ints (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K] :=
  (integralClosure (LaurentSeries.powerSeries_as_subring k) K).toSubring

set_option maxHeartbeats 3800000 in
theorem base_integral {a : LaurentSeries k} (ha : Valued.v a ≤ 1) :
    algebraMap (LaurentSeries k) K a ∈ ints k K := by
  obtain ⟨f, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe k a).mp ha
  exact (integralClosure (LaurentSeries.powerSeries_as_subring k) K).algebraMap_mem
    (LaurentSeries.powerSeriesEquivSubring k f)

set_option maxHeartbeats 3800000 in
noncomputable def tpow (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K]
    (m : ℕ) := algebraMap (LaurentSeries k) K (HahnSeries.single (m : ℤ) (1 : k))

set_option maxHeartbeats 3800000 in
theorem tpow_ne (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K]
    (m : ℕ) : tpow k K m ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap (LaurentSeries k) K).injective).mpr
    (HahnSeries.single_ne_zero one_ne_zero)

set_option maxHeartbeats 3800000 in
theorem tpow_mem (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K]
    (m : ℕ) : tpow k K m ∈ ints k K := by
  apply base_integral
  apply (LaurentSeries.val_le_one_iff_eq_coe k _).mpr
  exact ⟨PowerSeries.X ^ m, by simp [HahnSeries.ofPowerSeries_X, HahnSeries.single_pow]⟩


set_option maxHeartbeats 3800000 in
theorem finite_base_quotients (k : Type) [Field k] [Fintype k] :
    Ring.HasFiniteQuotients (LaurentSeries.powerSeries_as_subring k) := by
  let e := LaurentSeries.powerSeriesEquivSubring k
  have : Finite (IsLocalRing.ResidueField (PowerSeries k)) :=
    Finite.of_injective _ (PowerSeries.residueFieldOfPowerSeries (k := k)).injective
  constructor
  intro I hI
  let J := Ideal.comap e.toRingHom I
  have hIJ : I = Ideal.map e.toRingHom J :=
    (Ideal.map_comap_of_surjective e.toRingHom e.surjective I).symm
  have hJ : J ≠ ⊥ := by
    intro h
    rw [h, Ideal.map_bot] at hIJ
    exact hI hIJ
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal (PowerSeries k)
    (by rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance) J hJ
  have : Finite (PowerSeries k ⧸ J) := by rw [hn]; infer_instance
  exact Finite.of_surjective _ (Ideal.quotientEquiv J I e hIJ).surjective

set_option maxHeartbeats 3800000 in
theorem finite_integer_quotients (k K : Type) [Field k] [Fintype k] [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K] : Ring.HasFiniteQuotients (ints k K) := by
  let R := LaurentSeries.powerSeries_as_subring k
  let e := LaurentSeries.powerSeriesEquivSubring k
  let S := integralClosure R K
  have : Ring.HasFiniteQuotients R := finite_base_quotients k
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv e
  have : IsFractionRing R (LaurentSeries k) :=
    IsFractionRing.of_ringEquiv_left e.symm (by
      intro x
      exact congrArg (fun a : R => (a : LaurentSeries k)) (e.apply_symm_apply x).symm)
  have : Module.Finite R S := IsIntegralClosure.finite R (LaurentSeries k) K S
  exact Ring.HasFiniteQuotients.of_module_finite R S


set_option maxHeartbeats 3800000 in
def Deep (k : Type) [Field k] {K : Type} [Field K] [Algebra (LaurentSeries k) K]
    (d x : K) : Prop := ∃ y ∈ ints k K, x = d * y

namespace Deep
variable {d x y : K}
set_option maxHeartbeats 3800000 in
theorem self (d : K) : Deep k d d := ⟨1, Subring.one_mem _, (mul_one d).symm⟩
set_option maxHeartbeats 3800000 in
theorem zero (d : K) : Deep k d 0 := ⟨0, Subring.zero_mem _, (mul_zero d).symm⟩
set_option maxHeartbeats 3800000 in
theorem mem (hx : Deep k d x) (hd : d ∈ ints k K) : x ∈ ints k K := by
  obtain ⟨x', hx', rfl⟩ := hx
  exact (ints k K).mul_mem hd hx'
set_option maxHeartbeats 3800000 in
theorem mul (hx : Deep k d x) (hy : y ∈ ints k K) : Deep k d (x * y) := by
  obtain ⟨x', hx', rfl⟩ := hx
  exact ⟨x' * y, (ints k K).mul_mem hx' hy, mul_assoc _ _ _⟩
set_option maxHeartbeats 3800000 in
theorem mul' (hx : Deep k d x) (hy : y ∈ ints k K) : Deep k d (y * x) := by
  rw [mul_comm]
  exact hx.mul hy
set_option maxHeartbeats 3800000 in
theorem neg (hx : Deep k d x) : Deep k d (-x) := by
  obtain ⟨x', hx', rfl⟩ := hx
  exact ⟨-x', (ints k K).neg_mem hx', (mul_neg _ _).symm⟩
set_option maxHeartbeats 3800000 in
theorem sub (hx : Deep k d x) (hy : Deep k d y) : Deep k d (x - y) := by
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  exact ⟨x' - y', (ints k K).sub_mem hx' hy', (mul_sub _ _ _).symm⟩
set_option maxHeartbeats 3800000 in
theorem trans (hx : Deep k d x) (hy : Deep k x y) : Deep k d y := by
  obtain ⟨z, hz, rfl⟩ := hy
  exact hx.mul hz

end Deep

variable {r : K}
set_option maxHeartbeats 3800000 in
theorem Deep.add {x y : K} (hx : Deep k r x) (hy : Deep k r y) : Deep k r (x+y) := by
  rw [← sub_neg_eq_add]; exact hx.sub hy.neg

set_option maxHeartbeats 3800000 in
theorem deep_sum {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, Deep k r (f i)) : Deep k r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Deep.zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf _ (Finset.mem_insert_self _ _)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))


variable {m : ℕ}

noncomputable abbrev lattice (k : Type) [Field k] {K : Type} [Field K] [Algebra (LaurentSeries k) K]
    {m : ℕ} (A : Subgroup (Matrix.GeneralLinearGroup (Fin m) K)) : Subgroup A :=
  ((Matrix.GeneralLinearGroup.map (ints k K).subtype).range).comap A.subtype

variable {A : Subgroup (Matrix.GeneralLinearGroup (Fin m) K)}

set_option maxHeartbeats 3800000 in
def AtLevel (k : Type) [Field k] {K : Type} [Field K] [Algebra (LaurentSeries k) K]
    {m : ℕ} {A : Subgroup (Matrix.GeneralLinearGroup (Fin m) K)} (l : ℕ) (g : A) : Prop :=
  ∀ i j, Deep k (tpow k K l) (g.val.val i j - (if i = j then 1 else 0))

set_option maxHeartbeats 3800000 in
def OpenAt (k : Type) [Field k] {K : Type} [Field K] [Algebra (LaurentSeries k) K]
    {m : ℕ} (A : Subgroup (Matrix.GeneralLinearGroup (Fin m) K)) (L : Subgroup A) : Prop :=
  L ≤ lattice k A ∧ ∃ l : ℕ, 1 ≤ l ∧ ∀ h : A, h ∈ lattice k A → AtLevel k l h → h ∈ L

set_option maxHeartbeats 3800000 in
theorem integral_entries {g : A} (hg : g ∈ lattice k A) (i j : Fin m) :
    g.val.val i j ∈ ints k K := by
  obtain ⟨T, hT⟩ := hg
  change Matrix.GeneralLinearGroup.map (ints k K).subtype T = g.val at hT
  rw [← hT]
  exact (T.val i j).property

set_option maxHeartbeats 3800000 in
theorem relative_congruence {l : ℕ} (g h : lattice k A)
    (hd : ∀ i j, Deep k (tpow k K l) (h.val.val.val i j - g.val.val.val i j)) :
    AtLevel k l (g.val⁻¹ * h.val) := by
  intro i j
  rw [← show (1 : Matrix (Fin m) (Fin m) K) i j = (if i = j then 1 else 0) by rw [Matrix.one_apply]]
  change Deep k (tpow k K l) (((g.val⁻¹).val.val * h.val.val.val - 1) i j)
  rw [show (g.val⁻¹).val.val * h.val.val.val - 1 =
      (g.val⁻¹).val.val * (h.val.val.val - g.val.val.val) by
      rw [mul_sub, show (g.val⁻¹).val.val * g.val.val.val = 1 from g.val.val.inv_val],
    Matrix.mul_apply]
  exact deep_sum _ _ fun a _ =>
    (hd a j).mul' (integral_entries ((lattice k A).inv_mem g.property) i a)

set_option maxHeartbeats 3800000 in
theorem open_index [Fintype k] [Module.Finite (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K]
    (L : Subgroup A) (hl : OpenAt k A L) : (L.subgroupOf (lattice k A)).FiniteIndex := by
  obtain ⟨_, l, _, hopen⟩ := hl
  let R := ints k K
  let z : R := ⟨tpow k K l, tpow_mem k K l⟩
  let I := Ideal.span ({z} : Set R)
  have hz : z ≠ 0 := fun h => tpow_ne k K l (congrArg Subtype.val h)
  have : Ring.HasFiniteQuotients R := finite_integer_quotients k K
  have : Finite (R ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient
    (mt Ideal.span_singleton_eq_bot.mp hz)
  let D := L.subgroupOf (lattice k A)
  let code (g : lattice k A) (i j : Fin m) :=
    Ideal.Quotient.mk I (⟨_, integral_entries g.property i j⟩ : R)
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  refine Finite.of_injective (fun x : lattice k A ⧸ D => code x.out) ?_
  intro x y he
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq]
  apply hopen _ (x.out⁻¹ * y.out).property
  apply relative_congruence x.out y.out
  intro i j
  have hd : code y.out i j = code x.out i j := congrFun (congrFun he.symm i) j
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hd)
  exact ⟨v, v.property, congrArg Subtype.val hv⟩

end HigherRank

namespace HigherRank

variable {G V ι U : Type} [Group G] [Group U] [AddCommGroup V] [Module ℂ V]
  {H : Subgroup G → Prop} {τ : G →* (V ≃ₗ[ℂ] V)} {A₀ : Subgroup G}

/- The difference can contain several summands with different Levi parts.
All that matters is that, outside each finite set, the parts that remain
escape in the quotient by the maximal compact subgroup. -/
set_option maxHeartbeats 3800000 in
def Escapes (A₀ : Subgroup G) (τ : G →* (V ≃ₗ[ℂ] V)) (D : ℂ → ι → V) : Prop :=
  ∃ B : Set V, B.Finite ∧ ∀ S : Set (G ⧸ A₀), S.Finite →
    ∃ t : Finset ι, ∀ s i, i ∉ t →
      D s i ∈ Submodule.span ℂ {w | ∃ v ∈ B, ∃ h : G, (h : G ⧸ A₀) ∉ S ∧ w = τ h v}

set_option maxHeartbeats 3800000 in
theorem weak_of_escapes (hfi : ∀ L : Subgroup G, H L → (L.subgroupOf A₀).FiniteIndex)
    (sm : SmoothRep H τ) (cpt : CompactCoefficients A₀ H τ)
    {D : ℂ → ι → V} (hd : Escapes A₀ τ D) (φ : V →ₗ[ℂ] ℂ) (hφ : Smooth H τ φ) :
    ∃ t : Finset ι, ∀ s i, i ∉ t → φ (D s i) = 0 := by
  obtain ⟨B,hB,escape⟩ := hd
  choose S hs hmem using fun v => compact_all_representatives hfi sm cpt v φ hφ
  obtain ⟨t, ht⟩ := escape (⋃ v ∈ B, S v) (hB.biUnion fun v _ => hs v)
  refine ⟨t, fun s i hi => LinearMap.mem_ker.mp ?_⟩
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ
    {w | ∃ v ∈ B, ∃ h : G, (h : G ⧸ A₀) ∉ (⋃ v ∈ B, S v) ∧ w = τ h v} ≤
      LinearMap.ker φ) (ht s i hi)
  rintro _ ⟨v,hv,h,hn,rfl⟩
  exact LinearMap.mem_ker.mpr (by
    by_contra hne
    exact hn (Set.mem_iUnion₂.mpr ⟨v, hv, hmem v h hne⟩))

set_option maxHeartbeats 3800000 in
def Dilation (A₀ : Subgroup G) (H : Subgroup G → Prop) (τ : G →* (V ≃ₗ[ℂ] V))
    (q : ℕ) (a : ℂ) (F : ℂ → ι → V) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ (p : ι → ι) (e : ι ≃ ι × Fin d), (∀ i, (e i).1 = p i) ∧
    ∃ o, p o = o ∧ (∀ i, ∃ j : ℕ, p^[j] i = o) ∧
      FixedCuts H τ (defect q d a p F) ∧ Escapes A₀ τ (defect q d a p F)

set_option maxHeartbeats 3800000 in
theorem Dilation.weak (hfi : ∀ L : Subgroup G, H L → (L.subgroupOf A₀).FiniteIndex)
    (sm : SmoothRep H τ) (cpt : CompactCoefficients A₀ H τ)
    {q : ℕ} {a : ℂ} {F : ℂ → ι → V} (dil : Dilation A₀ H τ q a F) :
    WeakTail H τ q a F := by
  obtain ⟨d,hd,p,e,he,o,ho,hp,fix,esc⟩ := dil
  exact ⟨d,hd,p,e,he,o,ho,hp,fix,weak_of_escapes hfi sm cpt esc⟩

set_option maxHeartbeats 3800000 in
theorem finite_values {C L : Subgroup U} (hi : (L.subgroupOf C).FiniteIndex)
    (F : U → V) (hf : ∀ g, ∀ h ∈ L, F (g*h) = F g) : (F '' (C : Set U)).Finite := by
  let D := L.subgroupOf C
  let : Finite (C ⧸ D) := Subgroup.finiteIndex_iff_finite_quotient.mp hi
  refine (Set.finite_range (fun x : C ⧸ D => F x.out.val)).subset ?_
  rintro _ ⟨u,hu,rfl⟩
  let g : C := ⟨u,hu⟩
  let x : C ⧸ D := g
  have he : (x.out : C ⧸ D) = g := Quotient.out_eq x
  have hd := QuotientGroup.eq.mp he
  have hh : x.out.val⁻¹ * g.val ∈ L := hd
  refine ⟨x, ?_⟩
  simpa only [mul_inv_cancel_left] using (hf x.out.val _ hh).symm

end HigherRank

namespace HigherRank

variable {G V X : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup X] [Module ℂ X]
    {H : Subgroup G → Prop} {τ : G →* (V ≃ₗ[ℂ] V)}

set_option maxHeartbeats 3800000 in
def Simple (τ : G →* (V ≃ₗ[ℂ] V)) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V,
    (∀ h : G, ∀ v ∈ W, τ h v ∈ W) → W = ⊥ ∨ W = ⊤

set_option maxHeartbeats 3800000 in
theorem scalar_commutant (sm : SmoothRep H τ) (adm : Admissible H τ) (irr : Simple τ)
    (T : V →ₗ[ℂ] V) (comm : ∀ h : G, ∀ v, T (τ h v) = τ h (T v)) :
    ∃ z : ℂ, ∀ v, T v = z • v := by
  let : Nontrivial V := irr.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨L, hl, hfix⟩ := sm v
  let W : Submodule ℂ V := ⨅ h : L, LinearMap.ker ((τ h.1).toLinearMap - LinearMap.id)
  let : Module.Finite ℂ W := adm L hl
  have fixed (x : V) : x ∈ W ↔ ∀ h ∈ L, τ h x = x := by
    constructor
    · intro hx h hh
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx ⟨h, hh⟩))
    · intro hx
      exact (Submodule.mem_iInf _).mpr fun h => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hx _ h.2))
  have : Nontrivial W := ⟨⟨⟨v, (fixed v).mpr hfix⟩, 0, fun he => hv (congrArg Subtype.val he)⟩⟩
  have stable : ∀ x ∈ W, T x ∈ W := by
    intro x hx
    apply (fixed _).mpr
    intro h hh
    rw [← comm, (fixed x).mp hx h hh]
  let S : Module.End ℂ W := T.restrict stable
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue S
  obtain ⟨u,hu⟩ := hz.exists_hasEigenvector
  have he : T u.val = z • u.val := congrArg Subtype.val hu.apply_eq_smul
  have hinv : ∀ h : G, ∀ x ∈ Module.End.eigenspace T z, τ h x ∈ Module.End.eigenspace T z := by
    intro h x hx
    rw [Module.End.mem_eigenspace_iff, comm, Module.End.mem_eigenspace_iff.mp hx, map_smul]
  rcases irr.2 _ hinv with bot | top
  · have h : u.val ∈ Module.End.eigenspace T z := Module.End.mem_eigenspace_iff.mpr he
    rw [bot, Submodule.mem_bot] at h
    exact (hu.2 (Subtype.ext h)).elim
  · exact ⟨z, fun x => Module.End.mem_eigenspace_iff.mp (by rw [top]; exact Submodule.mem_top)⟩

set_option maxHeartbeats 3800000 in
theorem scalar_descent (sm : SmoothRep H τ) (adm : Admissible H τ) (irr : Simple τ)
    (E D : X →ₗ[ℂ] V) (vanish : ∀ x, E x = 0 → D x = 0)
    (translate : ∀ h : G, ∀ x, ∃ y, E y = τ h (E x) ∧ D y = τ h (D x)) :
    ∃ z : ℂ, ∀ x, D x = z • E x := by
  have inv : ∀ h : G, ∀ v ∈ LinearMap.range E, τ h v ∈ LinearMap.range E := by
    rintro h _ ⟨x,rfl⟩
    obtain ⟨y,hy,_⟩ := translate h x
    exact ⟨y,hy⟩
  rcases irr.2 _ inv with bot | top
  · refine ⟨0, fun x => ?_⟩
    rw [zero_smul]
    apply vanish
    have hx : E x ∈ LinearMap.range E := ⟨x,rfl⟩
    rw [bot, Submodule.mem_bot] at hx
    exact hx
  obtain ⟨s, hs⟩ := E.exists_rightInverse_of_surjective top
  have right (v : V) : E (s v) = v := LinearMap.congr_fun hs v
  let T := D.comp s
  have via (x) : T (E x) = D x := by
    have he := vanish (s (E x) - x) (by rw [map_sub, right, sub_self])
    rw [map_sub] at he
    exact sub_eq_zero.mp he
  have equiv (h : G) (v : V) : T (τ h v) = τ h (T v) := by
    obtain ⟨y, hy, hd⟩ := translate h (s v)
    rw [right] at hy
    rw [← hy, via]
    exact hd
  obtain ⟨z,hz⟩ := scalar_commutant sm adm irr T equiv
  exact ⟨z,fun x => (via x).symm.trans (hz (E x))⟩

end HigherRank

namespace HigherRank
-- Rank-independent identities from the verified LocalRamifiedUnitaryIntertwiningRationalityV2
-- Rationality and Plancherel modules, with the same local definitions.
section ClearDenominator
open Polynomial
variable {q : ℕ} {Q : Polynomial ℂ} {F : ℂ → ℂ}

set_option maxHeartbeats 3800000 in
def WithDen (q : ℕ) (Q : Polynomial ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ A : ℂ → ℂ, Laurent q A ∧ ∀ s, Q.eval (parameter q s) ≠ 0 →
    F s = A s / Q.eval (parameter q s)

set_option maxHeartbeats 3800000 in
theorem WithDen.of_eval {j : ℤ} {P : Polynomial ℂ}
    (h : ∀ s, Q.eval (parameter q s) ≠ 0 → F s =
      parameter q s ^ j * (P.eval (parameter q s) / Q.eval (parameter q s))) :
    WithDen q Q F := by
  refine ⟨_, ⟨j, P, fun s => rfl⟩, ?_⟩
  intro s hs
  rw [h s hs, mul_div_assoc]

end ClearDenominator

section DualAnnulus

open Polynomial

variable {q : ℕ} {Q : Polynomial ℂ} {ι V : Type} [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 3800000 in
theorem parameter_neg (q : ℕ) (s : ℂ) : parameter q (-s) = (parameter q s)⁻¹ := by
  rw [parameter, parameter, Complex.cpow_neg]

set_option maxHeartbeats 3800000 in
theorem div_regular {R Q : Polynomial ℂ} (hd : R ∣ Q) {x : ℂ} (hx : Q.eval x ≠ 0) :
    R.eval x ≠ 0 := by
  obtain ⟨B,rfl⟩ := hd
  rw [eval_mul] at hx
  exact left_ne_zero_of_mul hx

set_option maxHeartbeats 3800000 in
theorem dual_annulus (hq : 1 < q) (d : ℕ) (a : ℂ) (p : ι → ι) (t : Finset ι)
    (F : ℂ → ι → V) (φ : V →ₗ[ℂ] ℂ)
    (hF : ∀ i, WithDen q Q (fun s => φ (F s i))) :
    ∃ (j : ℤ) (P : Polynomial ℂ), ∀ s, Q.eval (parameter q s) ≠ 0 →
      (factor a).eval (parameter q (-s)) ≠ 0 →
      φ (annularValue q d a p t (fun z => F (-z)) (-s)) =
        parameter q s ^ j * (P.eval (parameter q s) /
          (Q * (X^4 - C a)).eval (parameter q s)) := by
  choose A hA he using hF
  have hp : Laurent q (fun s => parameter q s ^ 4) := by
    simpa only [zpow_ofNat] using Laurent.power q 4
  have hb := Laurent.sum t (fun i s => parameter q s ^ 4 * A i s - (a / d) * A (p i) s)
    (fun i => (hp.mul (hA i) hq).sub ((Laurent.const _ _).mul (hA (p i)) hq) hq) hq
  obtain ⟨j,P,hP⟩ := hb
  refine ⟨j,P,?_⟩
  intro s hs hs'
  rw [annular_apply, neg_neg, ← mul_div_assoc, ← hP, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
  have hx := parameter_ne hq s
  rw [factor, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, parameter_neg, inv_pow] at hs'
  have h₁ : parameter q s ^ 4 - a ≠ 0 := by
    intro h
    apply hs'
    rw [← sub_eq_zero.mp h, mul_inv_cancel₀ (pow_ne_zero 4 hx), sub_self]
  rw [factor, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, parameter_neg,
    inv_pow, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only at he
  rw [he i s hs, he (p i) s hs]
  have he' : 1 - a * (parameter q s ^ 4)⁻¹ = (parameter q s ^ 4 - a) / parameter q s ^ 4 := by
    rw [sub_div, div_self (pow_ne_zero 4 hx), div_eq_mul_inv]
  rw [he']
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

end DualAnnulus

end HigherRank

namespace HigherRank
open Polynomial

variable {G V U : Type} [Group G] [Group U] [AddCommGroup V] [Module ℂ V]
    {H : Subgroup G → Prop} {τ : G →* (V ≃ₗ[ℂ] V)}
    {q : ℕ} {C₀ N : Subgroup U} {R : Subgroup U → Prop} {w : U}
    {flat dual : (ℂ → U → V) → Prop} {Q : Polynomial ℂ}
    {M D : (ℂ → U → V) → ℂ → U → V}

set_option maxHeartbeats 3800000 in
theorem graph_scalar (sm : SmoothRep H τ) (adm : Admissible H τ) (irr : Simple τ)
    (W : Submodule ℂ (V × V)) (kernel : ∀ v : V, (0,v) ∈ W → v = 0)
    (equiv : ∀ h : G, ∀ x y : V, (x,y) ∈ W → (τ h x, τ h y) ∈ W) :
    ∃ z : ℂ, ∀ x y : V, (x,y) ∈ W → y = z • x := by
  let E : W →ₗ[ℂ] V := (LinearMap.fst ℂ V V).comp W.subtype
  let A : W →ₗ[ℂ] V := (LinearMap.snd ℂ V V).comp W.subtype
  have hz (x : W) (hx : E x = 0) : A x = 0 := by
    apply kernel
    rw [← hx]
    exact x.property
  have ht (h : G) (x : W) : ∃ y, E y = τ h (E x) ∧ A y = τ h (A x) :=
    ⟨⟨(τ h (E x),τ h (A x)), equiv h _ _ x.property⟩,rfl,rfl⟩
  obtain ⟨z, he⟩ := scalar_descent sm adm irr E A hz ht
  exact ⟨z,fun x y h => he ⟨(x,y),h⟩⟩

set_option maxHeartbeats 3800000 in
def Matched (C₀ : Subgroup U) (flat dual : (ℂ → U → V) → Prop)
    (M : (ℂ → U → V) → ℂ → U → V) (s : ℂ) (f t : ℂ → U → V) : Prop :=
  flat f ∧ dual t ∧ ∀ h ∈ C₀, t (-s) h = M f s h

set_option maxHeartbeats 3800000 in
def Regular (q : ℕ) (Q : Polynomial ℂ) (s : ℂ) : Prop :=
  Q.eval (parameter q s) ≠ 0 ∧ Q.eval (parameter q (-s)) ≠ 0

set_option maxHeartbeats 3800000 in
def InvariantGraph (τ : G →* (V ≃ₗ[ℂ] V)) (q : ℕ) (C₀ : Subgroup U)
    (flat dual : (ℂ → U → V) → Prop) (Q : Polynomial ℂ)
    (M D : (ℂ → U → V) → ℂ → U → V) : Prop :=
  ∀ s, Regular q Q s → ∃ W : Submodule ℂ (V × V),
    (∀ v : V, (0,v) ∈ W → v = 0) ∧
    (∀ h : G, ∀ x y : V, (x,y) ∈ W → (τ h x, τ h y) ∈ W) ∧
    ∀ f t, Matched C₀ flat dual M s f t → ∀ g : U, (f s g, D t (-s) g) ∈ W

/- One normalized section whose lifted image has a common annular cutoff.
The final nonvanishing test is allowed to use a different section. -/
set_option maxHeartbeats 3800000 in
def TestCut (H : Subgroup G → Prop) (τ : G →* (V ≃ₗ[ℂ] V))
    (q : ℕ) (b : ℂ) (C₀ : Subgroup U) (flat dual : (ℂ → U → V) → Prop)
    (Q : Polynomial ℂ) (M D : (ℂ → U → V) → ℂ → U → V) : Prop :=
  (∃ (ι : Type) (d : ℕ) (p : ι → ι) (t : Finset ι) (u : ι → U) (c : ι → ℂ)
      (f : ℂ → U → V) (φ : V →ₗ[ℂ] ℂ) (w : U),
      flat f ∧ Smooth H τ φ ∧ (∀ s, φ (f s w) = 1) ∧
      ∀ s, Regular q Q s → ∃ f', Matched C₀ flat dual M s f f' ∧
        D f' (-s) w = annularValue q d b p t (fun z i => c i • M f (-z) (u i)) (-s)) ∧
  (∃ s, Regular q Q s ∧ ∃ f t, Matched C₀ flat dual M s f t ∧ ∃ x, D t (-s) x ≠ 0)

set_option maxHeartbeats 3800000 in
theorem composition_of_graph (hq : 1 < q) (sm : SmoothRep H τ) (adm : Admissible H τ)
    (irr : Simple τ) (hQ : Q ≠ 0) {b : ℂ} (hb : ‖b‖ = 1) (hd : factor b ∣ Q)
    (hm : Intertwines H τ q R C₀ N w flat Q M)
    (graph : InvariantGraph τ q C₀ flat dual Q M D)
    (test : TestCut H τ q b C₀ flat dual Q M D) :
    Composition q C₀ flat dual Q M D := by
  obtain ⟨⟨ι,d,p,t,u,c,f,φ,x,hf,hφ,normed,lift⟩,s₀,h₀,F,T,hFT,y,hy⟩ := test
  let A := fun s i => c i • M f s (u i)
  have hA (i) : WithDen q Q (fun s => φ (A s i)) := by
    obtain ⟨j,P,hP,_⟩ := (hm f hf).2 (u i) φ hφ
    refine WithDen.of_eval (j := j) (P := C (c i) * P) ?_
    intro s hs
    dsimp only [A]
    rw [map_smul, smul_eq_mul, hP s hs, eval_mul, eval_C]
    ring
  obtain ⟨k,P,hP⟩ := dual_annulus hq d b p t A φ hA
  let J := Q * (X^4 - C b)
  have hJ : J ≠ 0 := by
    refine mul_ne_zero hQ ?_
    intro he
    have h := congrArg (eval 0) he
    have bn : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
    simp [bn] at h
  let z := fun s => parameter q s ^ k * (P.eval (parameter q s) / J.eval (parameter q s))
  have law (s) (hs : Regular q Q s) (f₁ f₂) (hm₁ : Matched C₀ flat dual M s f₁ f₂)
      (g : U) : D f₂ (-s) g = z s • f₁ s g := by
    obtain ⟨W,hker,stable,contains⟩ := graph s hs
    obtain ⟨a,ha⟩ := graph_scalar sm adm irr W hker stable
    obtain ⟨f',hf',he⟩ := lift s hs
    have ec : φ (D f' (-s) x) = z s := by
      rw [he]
      exact hP s hs.1 (div_regular hd hs.2)
    rw [ha _ _ (contains f f' hf' x), map_smul, smul_eq_mul, normed s, mul_one] at ec
    exact (ha _ _ (contains f₁ f₂ hm₁ g)).trans (congrArg (fun a : ℂ => a • f₁ s g) ec)
  refine ⟨k,P,J,?_,hJ,?_⟩
  · intro he
    apply hy
    rw [law s₀ h₀ F T hFT y]
    simp [z,he]
  · intro f₁ hf₁ s hs ht _ f₂ hf₂ he g
    exact law s ⟨hs,by rw [parameter, neg_neg]; exact ht⟩ f₁ f₂ ⟨hf₁,hf₂,he⟩ g

end HigherRank

namespace HigherRank

-- The additional premises, between the frozen definitions and conclusion,
-- isolate the local geometric arguments that are still required in rank ≥ 2.
set_option maxHeartbeats 3800000 in
theorem higher_rank_after_iwasawa : (
∀ (k : Type) [Field k] [Fintype k] (hodd : Fintype.card k % 2 = 1)
  (K : Type) [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K]
  (hdeg : Module.finrank (LaurentSeries k) K = 2) [Algebra.IsSeparable (LaurentSeries k) K]
  (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) (n : ℕ) (hn2 : 2 ≤ n),
let F := LaurentSeries k
let q : ℕ := Fintype.card k
let O_F : Subring F := LaurentSeries.powerSeries_as_subring k
let O_K : Subring K := (integralClosure O_F K).toSubring
let J : Matrix (Fin (n + 2)) (Fin (n + 2)) K := Matrix.of (fun i j => if i.1 + j.1 = n + 1 then (1 : K) else 0)
let U : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 2)) K) :=
  Subgroup.closure { g | (g.val.map σ).transpose * J * g.val = J }
let K0 : Subgroup U := ((Matrix.GeneralLinearGroup.map O_K.subtype).range).comap U.subtype
let Jn : Matrix (Fin n) (Fin n) K := Matrix.of (fun i j => if i.1 + j.1 + 1 = n then (1 : K) else 0)
let Un : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) :=
  Subgroup.closure { g | (g.val.map σ).transpose * Jn * g.val = Jn }
let Un0 : Subgroup Un := ((Matrix.GeneralLinearGroup.map O_K.subtype).range).comap Un.subtype
let IsOpenUn : Subgroup Un → Prop := fun L =>
  L ≤ Un0 ∧ ∃ r : ℕ, 1 ≤ r ∧ ∀ h : Un, h ∈ Un0 →
    (∀ i j : Fin n, ∃ y ∈ O_K, h.1.val i j - (if i = j then 1 else 0) = (algebraMap F K (HahnSeries.single (r : ℤ) (1 : k))) * y) → h ∈ L
let IsOpenU : Subgroup U → Prop := fun Kf =>
  Kf ≤ K0 ∧ ∃ r : ℕ, 1 ≤ r ∧ ∀ h : U, h ∈ K0 →
    (∀ i j : Fin (n + 2), ∃ y ∈ O_K, h.1.val i j - (if i = j then 1 else 0) = (algebraMap F K (HahnSeries.single (r : ℤ) (1 : k))) * y) → h ∈ Kf
let P : Subgroup U := Subgroup.closure { g : U | ∀ i : Fin (n + 2), 0 < i.1 → g.1.val i ⟨0, Nat.zero_lt_succ _⟩ = 0 }
let midIdx : Fin n → Fin (n + 2) := fun i => ⟨i.1 + 1, Nat.lt_trans (Nat.add_lt_add_right i.2 1) (Nat.lt_succ_self (n + 1))⟩
let N : Subgroup U := Subgroup.closure { g : U | g ∈ P ∧ (∀ i : Fin (n + 2), g.1.val i i = 1) ∧
  (∀ i j : Fin n, i ≠ j → g.1.val (midIdx i) (midIdx j) = 0) }
let N0 : Subgroup N := K0.comap N.subtype
let normK : Kˣ → ℝ := fun a =>
  let x : F := Algebra.norm F (a : K)
  (q : ℝ) ^ (-(WithTop.untop (HahnSeries.orderTop x) (HahnSeries.orderTop_ne_top.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero))))
let isLevi : U → Kˣ → Un → Prop := fun m a h =>
  m.1.val ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ = (a : K) ∧
  m.1.val ⟨n + 1, Nat.lt_succ_self _⟩ ⟨n + 1, Nat.lt_succ_self _⟩ = (σ (a : K))⁻¹ ∧
  (∀ i j : Fin n, m.1.val (midIdx i) (midIdx j) = h.1.val i j) ∧
  (∀ i j : Fin (n + 2), (i.1 = 0 ∧ j.1 ≠ 0) ∨ (i.1 ≠ 0 ∧ j.1 = 0) ∨ (i.1 = n + 1 ∧ j.1 ≠ n + 1) ∨ (i.1 ≠ n + 1 ∧ j.1 = n + 1) → m.1.val i j = 0)
let isW0 : U → Prop := fun w =>
  ∀ i j : Fin (n + 2), w.1.val i j =
    if (i.1 = 0 ∧ j.1 = n + 1) ∨ (i.1 = n + 1 ∧ j.1 = 0) ∨ (0 < i.1 ∧ i.1 < n + 1 ∧ i = j) then 1 else 0
∀ (χ : Kˣ →* ℂˣ),
  (∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1) →
  (∃ r : ℕ, 1 ≤ r ∧ ∀ a : Kˣ, (∃ y ∈ O_K, (a : K) = 1 + (algebraMap F K (HahnSeries.single (r : ℤ) (1 : k))) * y) → χ a = 1) →
∀ (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Un →* (V ≃ₗ[ℂ] V)),
  let IsSmoothDual : (V →ₗ[ℂ] ℂ) → Prop := fun φ =>
    ∃ L : Subgroup Un, IsOpenUn L ∧ ∀ h ∈ L, ∀ w : V, φ (τ h w) = φ w
  (∀ v : V, ∃ L : Subgroup Un, IsOpenUn L ∧ ∀ h ∈ L, τ h v = v) →
  (∀ L : Subgroup Un, IsOpenUn L →
    Module.Finite ℂ (↥((⨅ h : L, LinearMap.ker ((τ h.1).toLinearMap - LinearMap.id)) : Submodule ℂ V))) →
  (Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ h : Un, ∀ v ∈ W, τ h v ∈ W) → W = ⊥ ∨ W = ⊤) →
  (∃ B : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ), (∀ v : V, v ≠ 0 → 0 < (B v v).re ∧ (B v v).im = 0) ∧
    (∀ h : Un, ∀ v w : V, B (τ h v) (τ h w) = B v w)) →
  (∀ (v : V) (φ : V →ₗ[ℂ] ℂ), IsSmoothDual φ → Set.Finite { c : Un ⧸ Un0 | φ (τ (Quotient.out c) v) ≠ 0 }) →
∀ (w0 : U), isW0 w0 →
let FlatSec : (Kˣ →* ℂˣ) → (ℂ → U → V) → Prop := fun ψ f =>
  (∃ Kf : Subgroup U, IsOpenU Kf ∧ ∀ s : ℂ, ∀ g : U, ∀ h ∈ Kf, f s (g * h) = f s g) ∧
  (∀ s : ℂ, ∀ (m : U) (a : Kˣ) (h : Un), isLevi m a h → ∀ u ∈ N, ∀ g : U,
    f s (m * u * g) = ((ψ a : ℂ) * ((normK a : ℂ) ^ (s + (((n + 1 : ℕ) : ℂ) / 2)))) • τ h (f s g)) ∧
  (∀ s₁ s₂ : ℂ, ∀ h ∈ K0, f s₁ h = f s₂ h)
let χdual : Kˣ →* ℂˣ :=
  { toFun := fun a => (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹
    map_one' := by simp
    map_mul' := fun a b => by simp [mul_comm] }
let IsIntertwiner : (Kˣ →* ℂˣ) → Polynomial ℂ → ((ℂ → U → V) → (ℂ → U → V)) → Prop := fun ψ Q M =>
  ∀ f : ℂ → U → V, FlatSec ψ f →
    (∃ Kf : Subgroup U, IsOpenU Kf ∧ (∀ s g, ∀ h ∈ Kf, f s (g * h) = f s g) ∧
      ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → ∀ g : U,
        let Ng : Subgroup N := (Kf.map (MulAut.conj g).toMonoidHom).comap N.subtype
        let vol : ℂ := ((Nat.card (Ng ⧸ (N0.subgroupOf Ng)) : ℂ) / (Nat.card (N0 ⧸ (Ng.subgroupOf N0)) : ℂ))
        ∀ φ : V →ₗ[ℂ] ℂ, IsSmoothDual φ →
          Summable (fun u : N ⧸ Ng => vol * φ (f s (w0 * (Quotient.out u).1 * g))) ∧
          φ (M f s g) = ∑' u : N ⧸ Ng, vol * φ (f s (w0 * (Quotient.out u).1 * g))) ∧
    (∀ g : U, ∀ φ : V →ₗ[ℂ] ℂ, IsSmoothDual φ →
      ∃ (kfg : ℤ) (Pfg : Polynomial ℂ),
        (∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 →
          φ (M f s g) = ((q : ℂ) ^ (-s)) ^ kfg * (Polynomial.eval ((q : ℂ) ^ (-s)) Pfg / Polynomial.eval ((q : ℂ) ^ (-s)) Q)) ∧
        (∀ s₀ : ℂ, s₀.re = 0 →
          Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Q ≤ Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Pfg + 1))
∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 →
(∀ (ψ : Kˣ →* ℂˣ) (z : ℂ), ((ψ = χ ∧ z = a) ∨ (ψ = χdual ∧ z = b)) →
  ∀ f, FlatSec ψ f → (f 0 '' (K0 : Set U)).Finite →
    ∃ L : Subgroup U, IsOpenU L ∧ (∀ s g, ∀ h ∈ L, f s (g*h) = f s g) ∧
      ∀ x, Dilation Un0 IsOpenUn τ q z (integrand K0 N L w0 x f)) →
(∀ Q M D, Q ≠ 0 → factor a ∣ Q → factor b ∣ Q →
  IsIntertwiner χ Q M → IsIntertwiner χdual Q D →
  InvariantGraph τ q K0 (FlatSec χ) (FlatSec χdual) Q M D ∧
    TestCut IsOpenUn τ q b K0 (FlatSec χ) (FlatSec χdual) Q M D) →
∃ (Q : Polynomial ℂ) (M Mdual : (ℂ → U → V) → (ℂ → U → V)) (kγ : ℤ) (Pγ Qγ : Polynomial ℂ),
  Q ≠ 0 ∧ Pγ ≠ 0 ∧ Qγ ≠ 0 ∧
  IsIntertwiner χ Q M ∧
  IsIntertwiner χdual Q Mdual ∧
  (∀ f : ℂ → U → V, FlatSec χ f →
    ∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 →
      Polynomial.eval ((q : ℂ) ^ s) Q ≠ 0 → Polynomial.eval ((q : ℂ) ^ (-s)) Qγ ≠ 0 →
      ∀ f' : ℂ → U → V, FlatSec χdual f' → (∀ h ∈ K0, f' (-s) h = M f s h) →
        ∀ g : U, Mdual f' (-s) g =
          (((q : ℂ) ^ (-s)) ^ kγ * (Polynomial.eval ((q : ℂ) ^ (-s)) Pγ / Polynomial.eval ((q : ℂ) ^ (-s)) Qγ)) • f s g)) := by
  intro k _ _ hodd K _ _ _ hdeg _ σ hσ n hn F q O_F O_K J U K0 Jn Un Un0
    IsOpenUn IsOpenU P midIdx N N0 normK isLevi isW0 χ hχ hχs V _ _ τ
    IsSmoothDual sm adm irr hB cpt w0 hw FlatSec χdual IsIntertwiner
    a b ha hb geom composite
  have iwasawa : ∀ x : U, ∃ m a h, isLevi m a h ∧ ∃ u ∈ N, ∃ y ∈ K0, x = m * u * y :=
    fun x => UnitaryV4.iwasawa_levi hdeg hσ x
  obtain ⟨B, hp, inv⟩ := hB
  have pos : ∀ v, v ≠ 0 → 0 < (B v v).re := fun v hv => (hp v hv).1
  have hq : 1 < q := Fintype.one_lt_card
  have fi : ∀ L : Subgroup Un, IsOpenUn L → (L.subgroupOf Un0).FiniteIndex :=
    fun L hl => open_index (k := k) (A := Un) L hl
  have fin : ∀ L : Subgroup U, IsOpenU L → (L.subgroupOf K0).FiniteIndex :=
    fun L hl => open_index (k := k) (A := U) L hl
  have inputs (ψ : Kˣ →* ℂˣ) (z : ℂ)
      (hz : (ψ = χ ∧ z = a) ∨ (ψ = χdual ∧ z = b)) :
      Input IsOpenUn τ q z IsOpenU K0 N w0 (FlatSec ψ) := by
    intro f hf
    constructor
    · intro x φ _
      obtain ⟨m,c,h,hm,u,hu,y,hy,rfl⟩ := iwasawa x
      let j : ℤ := WithTop.untop (HahnSeries.orderTop (Algebra.norm F (c : K)))
        (HahnSeries.orderTop_ne_top.mpr (Algebra.norm_ne_zero_iff.mpr c.ne_zero))
      refine section_laurent hq (fun s => f s (m * u * y)) j (ψ c : ℂ)
        (((n + 1 : ℕ) : ℂ) / 2) (τ h (f 0 y)) ?_ φ
      intro s
      exact (hf.2.1 s m c h hm u hu y).trans (congrArg
        (fun v : V => ((ψ c : ℂ) * ((normK c : ℂ) ^ (s + (((n + 1 : ℕ) : ℂ) / 2)))) • τ h v)
        (hf.2.2 s 0 y hy))
    · obtain ⟨L,hl,hfix⟩ := hf.1
      have hvalues := finite_values (fin L hl) (f 0) (hfix 0)
      obtain ⟨D,hd,hr,ht⟩ := geom ψ z hz f hf hvalues
      exact ⟨D,hd,hr,fun x => Dilation.weak fi sm cpt (ht x)⟩
  obtain ⟨Q,hQ,dl,dr,simple⟩ := common_denominator a b
  obtain ⟨M,hM⟩ := construct B pos inv sm adm hq ha (inputs χ a (.inl ⟨rfl,rfl⟩)) dl simple
  obtain ⟨D,hD⟩ := construct B pos inv sm adm hq hb (inputs χdual b (.inr ⟨rfl,rfl⟩)) dr simple
  obtain ⟨graph,test⟩ := composite Q M D hQ dl dr hM hD
  obtain ⟨j,Pγ,Qγ,hp,hqγ,law⟩ :=
    composition_of_graph hq sm adm irr hQ hb dr hM graph test
  exact ⟨Q,M,D,j,Pγ,Qγ,hQ,hp,hqγ,hM,hD,law⟩

end HigherRank
