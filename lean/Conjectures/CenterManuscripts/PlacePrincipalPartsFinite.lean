import Mathlib

open scoped Polynomial nonZeroDivisors

namespace Conjectures.CenterManuscripts.PlacePrincipalPartsFiniteAux

private abbrev VSub (F : Type) [Field F] [Algebra ℚ F] :=
  {v : Subalgebra ℚ F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}

private abbrev ASub (F : Type) [Field F] [Algebra ℚ F] : Submodule ℚ (VSub F → F) :=
  Submodule.span ℚ {f : VSub F → F | {v | f v ∉ v.1}.Finite}

private abbrev BSub (F : Type) [Field F] [Algebra ℚ F] : Submodule ℚ (VSub F → F) :=
  Submodule.span ℚ {f : VSub F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}

private lemma mem_ASub_iff {F : Type} [Field F] [Algebra ℚ F] {f : VSub F → F} :
    f ∈ ASub F ↔ {v : VSub F | f v ∉ v.1}.Finite := by
  constructor
  · intro hf
    refine Submodule.span_induction (p := fun g _ => {v : VSub F | g v ∉ v.1}.Finite)
      (fun _ hg => hg) ?_ ?_ ?_ hf
    · have hemp : {v : VSub F | (0 : VSub F → F) v ∉ v.1} = ∅ :=
        Set.eq_empty_of_forall_notMem fun v hv => hv v.1.zero_mem
      rw [hemp]
      exact Set.finite_empty
    · intro g₁ g₂ _ _ hg₁ hg₂
      refine (hg₁.union hg₂).subset fun v hv => ?_
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hv (v.1.add_mem h.1 h.2)
    · intro q g _ hg
      refine hg.subset fun v hv hgv => hv ?_
      have hmul : algebraMap ℚ F q * g v ∈ v.1 := v.1.mul_mem (v.1.algebraMap_mem q) hgv
      simpa [Algebra.smul_def] using hmul
  · exact fun hf => Submodule.subset_span hf

private lemma mem_BSub_iff {F : Type} [Field F] [Algebra ℚ F] {f : VSub F → F} :
    f ∈ BSub F ↔ ∃ c : F, ∀ v : VSub F, f v - c ∈ v.1 := by
  constructor
  · intro hf
    refine Submodule.span_induction (p := fun g _ => ∃ c : F, ∀ v : VSub F, g v - c ∈ v.1)
      (fun _ hg => hg) ?_ ?_ ?_ hf
    · exact ⟨0, fun v => by simp [v.1.zero_mem]⟩
    · rintro g₁ g₂ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
      refine ⟨c₁ + c₂, fun v => ?_⟩
      have : (g₁ v - c₁) + (g₂ v - c₂) ∈ v.1 := v.1.add_mem (hc₁ v) (hc₂ v)
      have hEq : (g₁ + g₂) v - (c₁ + c₂) = (g₁ v - c₁) + (g₂ v - c₂) := by
        change g₁ v + g₂ v - (c₁ + c₂) = _; ring
      rwa [hEq]
    · rintro q g _ ⟨c, hc⟩
      refine ⟨q • c, fun v => ?_⟩
      have : algebraMap ℚ F q * (g v - c) ∈ v.1 := v.1.mul_mem (v.1.algebraMap_mem q) (hc v)
      have hEq : (q • g) v - q • c = algebraMap ℚ F q * (g v - c) := by
        change q • g v - q • c = _; simp [Algebra.smul_def, mul_sub]
      rwa [hEq]
  · exact fun hf => Submodule.subset_span hf

private lemma pow_split {α : Type*} [Monoid α] (a : α) {n k : ℕ} (h : k ≤ n) :
    a ^ n = a ^ k * a ^ (n - k) := by
  rw [← pow_add, Nat.add_sub_cancel' h]

private lemma mem_of_isIntegral_algHom {F : Type} {R : Type*} [Field F] [Algebra ℚ F] [CommRing R]
    [Algebra R F] (v : VSub F) (hR : ∀ r : R, algebraMap R F r ∈ v.1) {x : F}
    (hx : IsIntegral R x) : x ∈ v.1 := by
  by_contra hxv
  have hxinv : x⁻¹ ∈ v.1 := (v.2.2 x).resolve_left hxv
  have hx0 : x ≠ 0 := fun h0 => hxv (h0 ▸ v.1.zero_mem)
  obtain ⟨p, hpmonic, hpeval⟩ := hx
  set n := p.natDegree
  have hn : n ≠ 0 := by
    intro h0
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hpmonic h0
    rw [hp1, Polynomial.eval₂_one] at hpeval
    exact one_ne_zero hpeval
  have hsum : x ^ n + ∑ i ∈ Finset.range n, algebraMap R F (p.coeff i) * x ^ i = 0 := by
    rw [← hpeval, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
    congr 1
    rw [show p.coeff n = 1 from hpmonic.coeff_natDegree, map_one, one_mul]
  have hxn : x ^ n = -(∑ i ∈ Finset.range n, algebraMap R F (p.coeff i) * x ^ i) :=
    eq_neg_of_add_eq_zero_left hsum
  have hxeq : x = -(∑ i ∈ Finset.range n, algebraMap R F (p.coeff i) * (x⁻¹) ^ (n - 1 - i)) := by
    have hmul := congrArg (fun t => t * (x⁻¹) ^ (n - 1)) hxn
    have hlhs : x ^ n * (x⁻¹) ^ (n - 1) = x := by
      have h1 : x ^ n = x ^ 1 * x ^ (n - 1) := pow_split x (Nat.pos_of_ne_zero hn)
      rw [h1, pow_one, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, mul_one]
    rw [hlhs, neg_mul, Finset.sum_mul] at hmul
    calc
      x = -(∑ i ∈ Finset.range n, algebraMap R F (p.coeff i) * x ^ i * (x⁻¹) ^ (n - 1)) := hmul
      _ = -(∑ i ∈ Finset.range n, algebraMap R F (p.coeff i) * (x⁻¹) ^ (n - 1 - i)) := by
        rw [neg_inj]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
        rw [mul_assoc]
        congr 1
        rw [pow_split x⁻¹ hi', ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, one_mul]
  exact hxv (hxeq ▸ v.1.neg_mem (v.1.sum_mem fun i _ => v.1.mul_mem (hR _) (v.1.pow_mem hxinv _)))

private lemma nonunit_add_mem {F : Type} [Field F] [Algebra ℚ F] (v : VSub F) {a b : F}
    (ha : a ∈ v.1) (hb : b ∈ v.1) (han : a = 0 ∨ a⁻¹ ∉ v.1) (hbn : b = 0 ∨ b⁻¹ ∉ v.1) :
    a + b = 0 ∨ (a + b)⁻¹ ∉ v.1 := by
  by_cases h0 : a + b = 0
  · exact Or.inl h0
  right
  intro habinv
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_add] at habinv h0
    exact (hbn.resolve_left h0) habinv
  by_cases hb0 : b = 0
  · subst hb0
    simp only [add_zero] at habinv h0
    exact (han.resolve_left h0) habinv
  have han' : a⁻¹ ∉ v.1 := han.resolve_left ha0
  have hbn' : b⁻¹ ∉ v.1 := hbn.resolve_left hb0
  rcases v.2.2 (b * a⁻¹) with hba | hba
  · apply han'
    have hEq : a⁻¹ = (1 + b * a⁻¹) * (a + b)⁻¹ := by field_simp [ha0, h0]
    rw [hEq]
    exact v.1.mul_mem (v.1.add_mem v.1.one_mem hba) habinv
  · apply hbn'
    have hab : a * b⁻¹ ∈ v.1 := by simpa [mul_inv_rev, inv_inv, mul_comm] using hba
    have hEq : b⁻¹ = (1 + a * b⁻¹) * (a + b)⁻¹ := by field_simp [hb0, h0]; ring
    rw [hEq]
    exact v.1.mul_mem (v.1.add_mem v.1.one_mem hab) habinv

private lemma nonunit_mul_mem {F : Type} [Field F] [Algebra ℚ F] (v : VSub F) {a b : F}
    (ha : a ∈ v.1) (hbn : b = 0 ∨ b⁻¹ ∉ v.1) : a * b = 0 ∨ (a * b)⁻¹ ∉ v.1 := by
  by_cases h0 : a * b = 0
  · exact Or.inl h0
  right
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h0
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h0
  intro habinv
  apply hbn.resolve_left hb0
  have hEq : b⁻¹ = a * (a * b)⁻¹ := by field_simp [ha0, hb0]
  rw [hEq]
  exact v.1.mul_mem ha habinv

private def pullbackPrime {F R : Type} [Field F] [Algebra ℚ F] [CommRing R] [Algebra R F]
    (v : VSub F) (hR : ∀ r : R, algebraMap R F r ∈ v.1) : Ideal R :=
  { carrier := {r : R | algebraMap R F r = 0 ∨ (algebraMap R F r)⁻¹ ∉ v.1}
    zero_mem' := Or.inl (map_zero _), add_mem' := fun {a b} ha hb => by
      change algebraMap R F (a + b) = 0 ∨ (algebraMap R F (a + b))⁻¹ ∉ v.1
      rw [map_add]
      exact nonunit_add_mem v (hR a) (hR b) ha hb
    smul_mem' := fun r {a} ha => by
      change algebraMap R F (r * a) = 0 ∨ (algebraMap R F (r * a))⁻¹ ∉ v.1
      rw [map_mul]
      exact nonunit_mul_mem v (hR r) ha }

private instance pullbackPrime_isPrime {F R : Type} [Field F] [Algebra ℚ F] [CommRing R]
    [Algebra R F] (v : VSub F) (hR : ∀ r : R, algebraMap R F r ∈ v.1) :
    (pullbackPrime v hR).IsPrime := by
  constructor
  · intro htop
    have h1 : (1 : R) ∈ pullbackPrime v hR := htop.symm ▸ Submodule.mem_top
    simp [pullbackPrime, v.1.one_mem] at h1
  · intro a b hab
    by_contra h
    push Not at h
    rcases h with ⟨ha, hb⟩
    change ¬(algebraMap R F a = 0 ∨ (algebraMap R F a)⁻¹ ∉ v.1) at ha
    change ¬(algebraMap R F b = 0 ∨ (algebraMap R F b)⁻¹ ∉ v.1) at hb
    push Not at ha hb
    have h0 : algebraMap R F (a * b) ≠ 0 := by rw [map_mul]; exact mul_ne_zero ha.1 hb.1
    have hinv : (algebraMap R F (a * b))⁻¹ ∈ v.1 := by
      rw [map_mul, mul_inv_rev]; exact v.1.mul_mem hb.2 ha.2
    rcases hab with h | h
    · exact h0 h
    · exact h hinv

private lemma ratFunc_C_eq_algebraMap (q : ℚ) :
    RatFunc.C q = algebraMap ℚ (RatFunc ℚ) q := by
  rw [show RatFunc.C q = (q : RatFunc ℚ) from map_ratCast RatFunc.C q,
    show algebraMap ℚ (RatFunc ℚ) q = (q : RatFunc ℚ) from map_ratCast _ q]

private lemma mem_poly_of_X_mem {F : Type} [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F]
    [IsScalarTower ℚ (RatFunc ℚ) F] (v : VSub F)
    (hX : algebraMap (RatFunc ℚ) F RatFunc.X ∈ v.1) (r : ℚ[X]) :
    algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) r) ∈ v.1 := by
  refine Polynomial.induction_on' r
    (fun a b ha hb => by simp only [map_add]; exact v.1.add_mem ha hb) ?_
  intro n a
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
  have hC : algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C a)) ∈ v.1 := by
    rw [RatFunc.algebraMap_C, ratFunc_C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply ℚ (RatFunc ℚ) F]
    exact v.1.algebraMap_mem a
  have hXn : algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X) ∈ v.1 := by
    rwa [RatFunc.algebraMap_X]
  exact v.1.mul_mem hC (v.1.pow_mem hXn n)

private lemma mem_rat_div_of_not_dvd {F : Type} [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F]
    [IsScalarTower ℚ (RatFunc ℚ) F] (v : VSub F)
    (hX : algebraMap (RatFunc ℚ) F RatFunc.X ∈ v.1) {π : ℚ[X]} (hπirr : Irreducible π)
    (hπ : (algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) π))⁻¹ ∉ v.1)
    (p q : ℚ[X]) (hq : ¬ π ∣ q) :
    algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) ∈
      v.1 := by
  let : Algebra ℚ[X] F :=
    RingHom.toAlgebra ((algebraMap (RatFunc ℚ) F).comp (algebraMap ℚ[X] (RatFunc ℚ)))
  have hpoly : ∀ r : ℚ[X], algebraMap ℚ[X] F r ∈ v.1 := fun r => mem_poly_of_X_mem v hX r
  obtain ⟨u, w, huw⟩ := hπirr.coprime_iff_not_dvd.mpr hq
  have hqinv : (algebraMap ℚ[X] F q)⁻¹ ∈ v.1 := by
    by_contra hqni
    have h1I : (1 : ℚ[X]) ∈ pullbackPrime v hpoly := by
      rw [← huw]
      exact (pullbackPrime v hpoly).add_mem
        ((pullbackPrime v hpoly).mul_mem_left u (Or.inr hπ))
        ((pullbackPrime v hpoly).mul_mem_left w (Or.inr hqni))
    simp [pullbackPrime, v.1.one_mem] at h1I
  rw [map_div₀, div_eq_mul_inv]
  exact v.1.mul_mem (hpoly p) hqinv

private lemma mem_rat_div_of_X_not_mem {F : Type} [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F]
    [IsScalarTower ℚ (RatFunc ℚ) F] (v : VSub F)
    (hX : algebraMap (RatFunc ℚ) F RatFunc.X ∉ v.1)
    {p q : ℚ[X]} (hq : q ≠ 0) (hdeg : p.natDegree ≤ q.natDegree) :
    algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) ∈
      v.1 := by
  set x : F := algebraMap (RatFunc ℚ) F RatFunc.X
  have hxinv : x⁻¹ ∈ v.1 := (v.2.2 x).resolve_left hX
  have hx0 : x ≠ 0 := fun h0 => hX (h0 ▸ v.1.zero_mem)
  set n := q.natDegree
  have hterm : ∀ r : ℚ[X], r.natDegree ≤ n →
      algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) r) * (x⁻¹) ^ n =
        ∑ i ∈ Finset.range (n + 1), algebraMap ℚ F (r.coeff i) * (x⁻¹) ^ (n - i) := by
    intro r hr
    conv_lhs => rw [Polynomial.as_sum_range' r (n + 1) (Nat.lt_succ_of_le hr)]
    simp only [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
      RatFunc.algebraMap_C, ratFunc_C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply ℚ (RatFunc ℚ) F,
      RatFunc.algebraMap_X, mul_assoc]
    congr 1
    have hpow : x ^ i * (x⁻¹) ^ n = (x⁻¹) ^ (n - i) := by
      rw [pow_split x⁻¹ hin, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, one_mul]
    exact hpow
  have hnum_mem : algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) p) * (x⁻¹) ^ n ∈ v.1 := by
    rw [hterm p hdeg]
    exact v.1.sum_mem fun i _ => v.1.mul_mem (v.1.algebraMap_mem _) (v.1.pow_mem hxinv _)
  set den : F := algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) q) * (x⁻¹) ^ n
  have hden_eq : den = algebraMap ℚ F q.leadingCoeff +
      x⁻¹ * ∑ i ∈ Finset.range n, algebraMap ℚ F (q.coeff i) * (x⁻¹) ^ (n - 1 - i) := by
    dsimp only [den]
    rw [hterm q le_rfl, Finset.sum_range_succ, add_comm,
      show n - n = 0 from Nat.sub_self n, pow_zero, mul_one,
      show q.coeff n = q.leadingCoeff from rfl]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < n := Finset.mem_range.mp hi
    have hpow : n - i = (n - 1 - i) + 1 := by omega
    rw [hpow, pow_succ]
    ring
  have hden_mem : den ∈ v.1 := by
    dsimp only [den]
    rw [hterm q le_rfl]
    exact v.1.sum_mem fun i _ => v.1.mul_mem (v.1.algebraMap_mem _) (v.1.pow_mem hxinv _)
  have hden_inv : den⁻¹ ∈ v.1 := by
    by_contra hni
    set s := ∑ i ∈ Finset.range n, algebraMap ℚ F (q.coeff i) * (x⁻¹) ^ (n - 1 - i)
    have hs_mem : s ∈ v.1 :=
      v.1.sum_mem fun i _ => v.1.mul_mem (v.1.algebraMap_mem _) (v.1.pow_mem hxinv _)
    have hxinv_nu : x⁻¹ = 0 ∨ (x⁻¹)⁻¹ ∉ v.1 := Or.inr (by rwa [inv_inv])
    have h1 : s * x⁻¹ = 0 ∨ (s * x⁻¹)⁻¹ ∉ v.1 := nonunit_mul_mem v hs_mem hxinv_nu
    have h2 : (-1 : F) * (s * x⁻¹) = 0 ∨ ((-1 : F) * (s * x⁻¹))⁻¹ ∉ v.1 :=
      nonunit_mul_mem v (v.1.neg_mem v.1.one_mem) h1
    have htail_nu : -(x⁻¹ * s) = 0 ∨ (-(x⁻¹ * s))⁻¹ ∉ v.1 := by
      have : (-1 : F) * (s * x⁻¹) = -(x⁻¹ * s) := by ring
      rwa [this] at h2
    have hlead_nu := nonunit_add_mem v hden_mem
      (v.1.neg_mem (v.1.mul_mem hxinv hs_mem)) (Or.inr hni) htail_nu
    have hlead_eq : den + -(x⁻¹ * s) = algebraMap ℚ F q.leadingCoeff := by rw [hden_eq]; ring
    rw [hlead_eq] at hlead_nu
    have hlc0 : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    have hmap0 : algebraMap ℚ F q.leadingCoeff ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℚ F).injective).mpr hlc0
    apply hlead_nu.resolve_left hmap0
    rw [← map_inv₀]
    exact v.1.algebraMap_mem _
  have hfrac : algebraMap (RatFunc ℚ) F
      (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) =
      (algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) p) * (x⁻¹) ^ n) * den⁻¹ := by
    rw [map_div₀]
    have hq0 : algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) q) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (RatFunc ℚ) F).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hq)
    dsimp only [den]
    field_simp [hq0, hx0]
  rw [hfrac]
  exact v.1.mul_mem hnum_mem hden_inv

/-- Key local DVR lemma: for a Dedekind domain `B` with fraction field `F` contained in a
valuation subalgebra `v` of `F`, if `P` is the pullback of the nonunits of `v` and `πB ∈ P \ {0}`,
then `v` is exactly the localization `B_P`, and `πB` scales every element of `F` into `v` while
high powers of `P` land in `πB^N * v`. -/
private lemma dvr_properties_of_dedekind {F B : Type} [Field F] [Algebra ℚ F]
    [CommRing B] [IsDedekindDomain B] [Algebra B F] [IsFractionRing B F]
    (v : VSub F) (hB : ∀ b : B, algebraMap B F b ∈ v.1)
    (P : Ideal B) [P.IsPrime] (hP : P = pullbackPrime v hB) (hPne : P ≠ ⊥)
    {πB : B} (hπB_mem : πB ∈ P) (hπB_ne : πB ≠ 0) :
    (∀ x : F, x ∈ v.1 ↔ ∃ a s : B, s ∉ P ∧ x = algebraMap B F a / algebraMap B F s) ∧
    (∃ e : ℕ, 1 ≤ e ∧
      (∀ z : F, ∃ N_z : ℕ, ∀ N : ℕ, N_z ≤ N → (algebraMap B F πB) ^ N * z ∈ v.1) ∧
      (∀ N : ℕ, ∀ w ∈ P ^ (e * N), ∀ s : B, s ∉ P →
        (algebraMap B F w / algebraMap B F s) / (algebraMap B F πB) ^ N ∈ v.1)) := by
  let R := Localization.AtPrime P
  have hmemP : ∀ b : B, b ∈ P ↔ algebraMap B F b = 0 ∨ (algebraMap B F b)⁻¹ ∉ v.1 := fun b => by
    rw [hP]; rfl
  have hunit : ∀ y : P.primeCompl, IsUnit (algebraMap B F y) := fun y =>
    isUnit_iff_ne_zero.mpr fun h0 => y.2 ((hmemP y).mpr (Or.inl h0))
  let φ : R →+* F := IsLocalization.lift hunit
  have hφ_eq : ∀ b : B, φ (algebraMap B R b) = algebraMap B F b := IsLocalization.lift_eq hunit
  have hmk' : ∀ (a : B) (s : P.primeCompl),
      φ (IsLocalization.mk' R a s) = algebraMap B F a / algebraMap B F s := fun a s => by
    refine (IsLocalization.lift_mk'_spec hunit a _ s).mpr ?_
    have hs0 : algebraMap B F s ≠ 0 := fun h0 => s.2 ((hmemP s).mpr (Or.inl h0))
    field_simp [hs0]
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl r
    rw [← hs, hmk'] at hr
    have hs0 : algebraMap B F s ≠ 0 := fun h0 => s.2 ((hmemP s).mpr (Or.inl h0))
    have ha0 : a = 0 := IsFractionRing.injective B F (by
      have := (div_eq_zero_iff.mp hr).resolve_right hs0
      simpa using this)
    dsimp only at hs
    rw [← hs, ha0, IsLocalization.mk'_zero]
  have hrange_mem : ∀ r : R, φ r ∈ v.1 := by
    intro r
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl r
    rw [← hs, hmk', div_eq_mul_inv]
    have hsinv : (algebraMap B F s)⁻¹ ∈ v.1 := by
      by_contra hni; exact s.2 ((hmemP s).mpr (Or.inr hni))
    exact v.1.mul_mem (hB a) hsinv
  have hfracR : ∀ z : F, ∃ r s : R, s ≠ 0 ∧ z = φ r / φ s := by
    intro z
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective B⁰ z
    have hzb : z * algebraMap B F b = algebraMap B F a := by
      have := IsLocalization.mk'_spec' (M := B⁰) F a b
      dsimp only at hab
      rw [mul_comm, ← hab]
      exact this
    have hb0 : algebraMap B F b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective B F)).mpr (nonZeroDivisors.ne_zero b.2)
    refine ⟨algebraMap B R a, algebraMap B R b, ?_, ?_⟩
    · intro h0
      apply hb0
      rw [← hφ_eq b, h0, map_zero]
    · rw [hφ_eq, hφ_eq]
      exact eq_div_of_mul_eq hb0 hzb
  have hDVR : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hPne R
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ_ne : φ ϖ ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr hϖ.ne_zero
  have hloc_iff : ∀ x : F, x ∈ v.1 ↔ x ∈ Set.range φ := by
    intro x
    constructor
    · intro hxv
      by_contra hnot
      obtain ⟨r, s, hs0, hx_eq⟩ := hfracR x
      have hr0 : r ≠ 0 := fun h0 => hnot ⟨0, by rw [map_zero, hx_eq, h0, map_zero, zero_div]⟩
      obtain ⟨m, u, hm⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hϖ
      obtain ⟨n, w, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0 hϖ
      have hu0 : φ (u : R) ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr u.ne_zero
      have hw0 : φ (w : R) ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr w.ne_zero
      have hlt : m < n := by
        by_contra hge
        have hnm : n ≤ m := Nat.le_of_not_lt hge
        apply hnot
        refine ⟨(u : R) * ((w⁻¹ : Rˣ) : R) * ϖ ^ (m - n), ?_⟩
        rw [hx_eq, hm, hn, pow_split ϖ hnm]
        simp only [map_mul, map_pow, map_units_inv]
        field_simp [hw0, hϖ_ne]
      have hϖinv : (φ ϖ)⁻¹ ∈ v.1 := by
        have hEq : (φ ϖ)⁻¹ = x * φ ((w : R) * ((u⁻¹ : Rˣ) : R) * ϖ ^ (n - m - 1)) := by
          rw [hx_eq, hm, hn, pow_split ϖ (show m + 1 ≤ n by omega), pow_add, pow_one,
            show n - (m + 1) = n - m - 1 by omega]
          simp only [map_mul, map_pow, map_units_inv]
          field_simp [hu0, hw0, hϖ_ne]
        rw [hEq]
        exact v.1.mul_mem hxv (hrange_mem _)
      apply v.2.1
      ext y
      simp only [Algebra.mem_top, iff_true]
      by_cases hy0 : y = 0
      · exact hy0 ▸ v.1.zero_mem
      obtain ⟨r', s', hs'0, hy_eq⟩ := hfracR y
      have hr'0 : r' ≠ 0 := fun h0 => hy0 (by rw [hy_eq, h0, map_zero, zero_div])
      obtain ⟨m', u', hm'⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr'0 hϖ
      obtain ⟨n', w', hn'⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs'0 hϖ
      have hw'0 : φ (w' : R) ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr w'.ne_zero
      by_cases hnm' : n' ≤ m'
      · have : y = φ ((u' : R) * ((w'⁻¹ : Rˣ) : R) * ϖ ^ (m' - n')) := by
          rw [hy_eq, hm', hn', pow_split ϖ hnm']
          simp only [map_mul, map_pow, map_units_inv]
          field_simp [hw'0, hϖ_ne]
        rw [this]
        exact hrange_mem _
      · have hlt' : m' < n' := Nat.lt_of_not_le hnm'
        have : y = φ ((u' : R) * ((w'⁻¹ : Rˣ) : R)) * (φ ϖ)⁻¹ ^ (n' - m') := by
          rw [hy_eq, hm', hn', pow_split ϖ hlt'.le]
          simp only [map_mul, map_pow, map_units_inv, inv_pow]
          field_simp [hw'0, hϖ_ne]
        rw [this]
        exact v.1.mul_mem (hrange_mem _) (v.1.pow_mem hϖinv _)
    · rintro ⟨r, rfl⟩
      exact hrange_mem r
  have hmem_div : ∀ x : F, x ∈ v.1 ↔ ∃ a s : B, s ∉ P ∧ x = algebraMap B F a / algebraMap B F s := by
    intro x
    rw [hloc_iff]
    constructor
    · rintro ⟨r, rfl⟩
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl r
      exact ⟨a, s, s.2, by rw [← hs, hmk']⟩
    · rintro ⟨a, s, hs, rfl⟩
      exact ⟨IsLocalization.mk' R a ⟨s, hs⟩, hmk' a ⟨s, hs⟩⟩
  have hπR_ne : algebraMap B R πB ≠ 0 :=
    (map_ne_zero_iff (algebraMap B R)
      (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors)).mpr hπB_ne
  obtain ⟨e, uπ, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hπR_ne hϖ
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero, mul_one] at he
    have hmem_max : algebraMap B R πB ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R P πB).mpr hπB_mem
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hmem_max (he ▸ uπ.isUnit))
  have hπF : algebraMap B F πB = φ (uπ : R) * (φ ϖ) ^ e := by
    rw [← hφ_eq πB, he, map_mul, map_pow]
  have huπ0 : φ (uπ : R) ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr uπ.ne_zero
  refine ⟨hmem_div, e, he_pos, ?_, ?_⟩
  · intro z
    by_cases hz0 : z = 0
    · exact ⟨0, fun N _ => by rw [hz0, mul_zero]; exact v.1.zero_mem⟩
    obtain ⟨r, s, hs0, hz_eq⟩ := hfracR z
    have hr0 : r ≠ 0 := fun h0 => hz0 (by rw [hz_eq, h0, map_zero, zero_div])
    obtain ⟨mr, ur, hmr⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hϖ
    obtain ⟨ns, us, hns⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0 hϖ
    have hus0 : φ (us : R) ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr us.ne_zero
    refine ⟨ns, fun N hN => ?_⟩
    rw [hloc_iff]
    have hle : ns ≤ e * N + mr := by nlinarith
    refine ⟨(uπ : R) ^ N * (ur : R) * ((us⁻¹ : Rˣ) : R) * ϖ ^ (e * N + mr - ns), ?_⟩
    rw [hπF, hz_eq, hmr, hns]
    simp only [map_mul, map_pow, map_units_inv, mul_pow, ← pow_mul]
    have hpow : e * N + mr = ns + (e * N + mr - ns) := (Nat.add_sub_cancel' hle).symm
    calc
      φ (uπ : R) ^ N * φ (ur : R) * (φ (us : R))⁻¹ * φ ϖ ^ (e * N + mr - ns)
        = (φ (uπ : R) ^ N * φ (ur : R) * (φ (us : R))⁻¹) *
            (φ ϖ ^ (e * N + mr - ns) * φ ϖ ^ ns / φ ϖ ^ ns) := by field_simp [hϖ_ne]
      _ = (φ (uπ : R) ^ N * φ ϖ ^ (e * N)) *
            (φ (ur : R) * φ ϖ ^ mr / (φ (us : R) * φ ϖ ^ ns)) := by
          rw [← pow_add, add_comm (e * N + mr - ns) ns, ← hpow, pow_add]
          field_simp [hus0, hϖ_ne]
  · intro N w hw s hs
    rw [hloc_iff]
    have hw_max : algebraMap B R w ∈ (IsLocalRing.maximalIdeal R) ^ (e * N) := by
      have hmap : Ideal.map (algebraMap B R) P ≤ IsLocalRing.maximalIdeal R := by
        rw [Ideal.map_le_iff_le_comap]
        intro b hb
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R P b).mpr hb
      have hw' : algebraMap B R w ∈ Ideal.map (algebraMap B R) (P ^ (e * N)) :=
        Ideal.mem_map_of_mem _ hw
      rw [Ideal.map_pow] at hw'
      exact Ideal.pow_right_mono hmap _ hw'
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hw_max
    obtain ⟨t, ht⟩ := hw_max
    let s' : P.primeCompl := ⟨s, hs⟩
    refine ⟨t * ((uπ⁻¹ : Rˣ) : R) ^ N * IsLocalization.mk' R (1 : B) s', ?_⟩
    have hsF_ne : algebraMap B F s ≠ 0 := fun h0 => hs ((hmemP s).mpr (Or.inl h0))
    have hwF : algebraMap B F w = φ t * (φ ϖ) ^ (e * N) := by
      rw [← hφ_eq w, ← ht, map_mul, map_pow]
    have hsinvF : φ (IsLocalization.mk' R (1 : B) s') = (algebraMap B F s)⁻¹ := by
      rw [hmk', map_one, one_div]
    simp only [map_mul, map_pow, map_units_inv]
    rw [hsinvF, hwF, hπF, mul_pow, ← pow_mul]
    field_simp [huπ0, hϖ_ne, hsF_ne]
    simp [huπ0]

private lemma finite_and_crt_over_prime
    (F : Type) [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F]
    [IsScalarTower ℚ (RatFunc ℚ) F] [FiniteDimensional (RatFunc ℚ) F]
    (π : ℚ[X]) (hπ : Irreducible π) :
    let S : Set (VSub F) :=
      {v | algebraMap (RatFunc ℚ) F RatFunc.X ∈ v.1 ∧
        (algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) π))⁻¹ ∉ v.1}
    S.Finite ∧ ∀ f : VSub F → F, ∃ g : F, ∀ v ∈ S, f v - g ∈ v.1 := by
  intro S
  let : Algebra ℚ[X] F :=
    RingHom.toAlgebra ((algebraMap (RatFunc ℚ) F).comp (algebraMap ℚ[X] (RatFunc ℚ)))
  have : IsScalarTower ℚ[X] (RatFunc ℚ) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero (RatFunc ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (RatFunc ℚ)).injective
  have : Algebra.IsSeparable (RatFunc ℚ) F := inferInstance
  let B := integralClosure ℚ[X] F
  have : IsDedekindDomain B := integralClosure.isDedekindDomain ℚ[X] (RatFunc ℚ) F
  have : IsFractionRing B F := integralClosure.isFractionRing_of_finite_extension (RatFunc ℚ) F
  have halg_inj : Function.Injective (algebraMap ℚ[X] F) :=
    (algebraMap (RatFunc ℚ) F).injective.comp (IsFractionRing.injective ℚ[X] (RatFunc ℚ))
  let πB : B := algebraMap ℚ[X] B π
  have hπB_val : algebraMap B F πB = algebraMap ℚ[X] F π := by
    simp [πB, ← IsScalarTower.algebraMap_apply ℚ[X] B F]
  have hπB_ne : πB ≠ 0 := fun h0 =>
    hπ.ne_zero (halg_inj (by rw [← hπB_val, h0, map_zero, map_zero]))
  have hB_mem : ∀ (v : S) (b : B), algebraMap B F b ∈ v.1.1 := fun v b =>
    mem_of_isIntegral_algHom v.1 (fun r => mem_poly_of_X_mem v.1 v.2.1 r) b.2
  let P_of : S → Ideal B := fun v => pullbackPrime v.1 (hB_mem v)
  have hP_prime : ∀ v : S, (P_of v).IsPrime := fun v => pullbackPrime_isPrime v.1 (hB_mem v)
  have hπB_mem : ∀ v : S, πB ∈ P_of v := fun v => Or.inr (by
    change ((algebraMap B F πB)⁻¹ ∉ v.1.1)
    rw [hπB_val]
    exact v.2.2)
  have hP_ne_bot : ∀ v : S, P_of v ≠ ⊥ := fun v hbot =>
    hπB_ne ((Submodule.mem_bot B).mp (hbot ▸ hπB_mem v))
  have hdvr : ∀ v : S,
      (∀ x : F, x ∈ v.1.1 ↔ ∃ a s : B, s ∉ P_of v ∧ x = algebraMap B F a / algebraMap B F s) ∧
      (∃ e : ℕ, 1 ≤ e ∧
        (∀ z : F, ∃ N_z : ℕ, ∀ N : ℕ, N_z ≤ N → (algebraMap B F πB) ^ N * z ∈ v.1.1) ∧
        (∀ N : ℕ, ∀ w ∈ (P_of v) ^ (e * N), ∀ s : B, s ∉ P_of v →
          (algebraMap B F w / algebraMap B F s) / (algebraMap B F πB) ^ N ∈ v.1.1)) :=
    fun v => dvr_properties_of_dedekind v.1 (hB_mem v) (P_of v) rfl (hP_ne_bot v)
      (hπB_mem v) hπB_ne
  have hP_inj : Function.Injective P_of := by
    intro v w hvw
    apply Subtype.ext; apply Subtype.ext; ext x
    rw [(hdvr v).1 x, (hdvr w).1 x, hvw]
  have hI0 : Ideal.span ({πB} : Set B) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hπB_ne
  have hP_in_factors : ∀ v : S,
      P_of v ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({πB} : Set B)) := by
    intro v
    rw [Ideal.mem_normalizedFactors_iff hI0]
    exact ⟨hP_prime v, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hπB_mem v))⟩
  have hSfin : S.Finite := by
    have hfin_range : (Set.range P_of).Finite :=
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({πB} : Set B))).finite_toSet.subset
        (by rintro _ ⟨v, rfl⟩; exact hP_in_factors v)
    have hfin_S : (Set.univ : Set S).Finite :=
      Set.Finite.of_finite_image (hfin_range.subset (by simp)) hP_inj.injOn
    exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp hfin_S)
  refine ⟨hSfin, fun f => ?_⟩
  classical
  let : Fintype S := hSfin.fintype
  have hscale : ∀ v : S, ∃ (N_v e_v : ℕ), 1 ≤ e_v ∧
      (∀ N : ℕ, N_v ≤ N → (algebraMap B F πB) ^ N * f v ∈ v.1.1) ∧
      (∀ N : ℕ, ∀ w ∈ (P_of v) ^ (e_v * N), ∀ s : B, s ∉ P_of v →
        (algebraMap B F w / algebraMap B F s) / (algebraMap B F πB) ^ N ∈ v.1.1) := by
    intro v
    obtain ⟨e, he, hN, hdiv⟩ := (hdvr v).2
    obtain ⟨N_v, hNv⟩ := hN (f v)
    exact ⟨N_v, e, he, hNv, hdiv⟩
  choose N_fn e_fn _ hN_mem hpow_div using hscale
  let N : ℕ := Finset.univ.sup N_fn
  let I_fn : S → Ideal B := fun v => (P_of v) ^ (e_fn v * N)
  have happrox : ∀ v : S, ∃ c : B,
      (algebraMap B F c - (algebraMap B F πB) ^ N * f v) / (algebraMap B F πB) ^ N ∈ v.1.1 := by
    intro v
    have hmem : (algebraMap B F πB) ^ N * f v ∈ v.1.1 :=
      hN_mem v N (Finset.le_sup (Finset.mem_univ v))
    obtain ⟨a, s, hs, hfrac⟩ := ((hdvr v).1 _).mp hmem
    have hmax : (P_of v).IsMaximal :=
      Ring.DimensionLEOne.maximalOfPrime (hP_ne_bot v) (hP_prime v)
    have hcop1 : IsCoprime (Ideal.span ({s} : Set B)) (P_of v) := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      have heq : P_of v = Ideal.span ({s} : Set B) ⊔ P_of v := hmax.eq_of_le hne le_sup_right
      exact hs (heq.symm ▸ Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton s)))
    have hcop : IsCoprime (Ideal.span ({s} : Set B)) (I_fn v) := hcop1.pow_right
    rw [Ideal.isCoprime_iff_sup_eq] at hcop
    have h1 : (1 : B) ∈ Ideal.span ({s} : Set B) ⊔ I_fn v := hcop.symm ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at h1
    obtain ⟨x, hx, y, hy, hxy⟩ := h1
    rw [Ideal.mem_span_singleton'] at hx
    obtain ⟨b, rfl⟩ := hx
    refine ⟨a * b, ?_⟩
    have hs0 : algebraMap B F s ≠ 0 := fun h0 => hs (Or.inl h0)
    have hxyF : algebraMap B F b * algebraMap B F s + algebraMap B F y = 1 := by
      have := congrArg (algebraMap B F) hxy
      simpa [map_add, map_mul, map_one] using this
    have hdiff : algebraMap B F (a * b) - (algebraMap B F πB) ^ N * f v =
        algebraMap B F (-(a * y)) / algebraMap B F s := by
      rw [hfrac, map_mul, map_neg, map_mul]
      field_simp [hs0]
      linear_combination algebraMap B F a * hxyF
    rw [hdiff]
    exact hpow_div v N (-(a * y)) ((I_fn v).neg_mem ((I_fn v).mul_mem_left a hy)) s hs
  choose c_fn hc_fn using happrox
  have hpair : Pairwise (Function.onFun IsCoprime I_fn) := by
    intro v w hvw
    have hPne : P_of v ≠ P_of w := fun h => hvw (hP_inj h)
    have hmv : (P_of v).IsMaximal := Ring.DimensionLEOne.maximalOfPrime (hP_ne_bot v) (hP_prime v)
    have hmw : (P_of w).IsMaximal := Ring.DimensionLEOne.maximalOfPrime (hP_ne_bot w) (hP_prime w)
    have hcop1 : IsCoprime (P_of v) (P_of w) := by
      rw [Ideal.isCoprime_iff_sup_eq]
      exact hmv.coprime_of_ne hmw hPne
    exact hcop1.pow
  let eCRT := Ideal.quotientInfRingEquivPiQuotient I_fn hpair
  obtain ⟨qh, hqh⟩ := eCRT.surjective (fun v => Ideal.Quotient.mk (I_fn v) (c_fn v))
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective qh
  refine ⟨algebraMap B F h / (algebraMap B F πB) ^ N, fun v hv => ?_⟩
  let vs : S := ⟨v, hv⟩
  have hmod : Ideal.Quotient.mk (I_fn vs) h = Ideal.Quotient.mk (I_fn vs) (c_fn vs) := by
    have := congrFun hqh vs
    simpa [eCRT, Ideal.quotientInfRingEquivPiQuotient_mk_apply] using this
  have hsub : h - c_fn vs ∈ I_fn vs := Ideal.Quotient.eq.mp hmod
  have h1 : (algebraMap B F (h - c_fn vs) / algebraMap B F (1 : B)) / (algebraMap B F πB) ^ N ∈
      vs.1.1 :=
    hpow_div vs N (h - c_fn vs) hsub 1 (fun h1m =>
      (hP_prime vs).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one))
  have h2 := hc_fn vs
  have hπF_ne : algebraMap B F πB ≠ 0 :=
    (map_ne_zero_iff (algebraMap B F) (IsFractionRing.injective B F)).mpr hπB_ne
  have hsum : (algebraMap B F h / (algebraMap B F πB) ^ N) - f vs.1 ∈ vs.1.1 := by
    have hEq : (algebraMap B F h / (algebraMap B F πB) ^ N) - f vs.1 =
        (algebraMap B F (h - c_fn vs) / algebraMap B F (1 : B)) / (algebraMap B F πB) ^ N +
        (algebraMap B F (c_fn vs) - (algebraMap B F πB) ^ N * f vs.1) / (algebraMap B F πB) ^ N := by
      rw [map_sub, map_one, div_one]
      field_simp [hπF_ne]
      ring
    rw [hEq]
    exact vs.1.1.add_mem h1 h2
  have := vs.1.1.neg_mem hsum
  simpa using this

private lemma invPolyHom_ne_zero {p : ℚ[X]} (hp : p ≠ 0) :
    Polynomial.aeval (RatFunc.X⁻¹ : RatFunc ℚ) p ≠ 0 := by
  set d := p.natDegree
  have hX0 : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  let rev : ℚ[X] := ∑ i ∈ Finset.range (d + 1), Polynomial.monomial (d - i) (p.coeff i)
  have hmul : (RatFunc.X : RatFunc ℚ) ^ d * Polynomial.aeval (RatFunc.X⁻¹ : RatFunc ℚ) p =
      algebraMap ℚ[X] (RatFunc ℚ) rev := by
    conv_lhs => rw [Polynomial.as_sum_range' p (d + 1) (Nat.lt_succ_of_le le_rfl)]
    simp only [rev, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul, map_pow, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      RatFunc.algebraMap_C, ratFunc_C_eq_algebraMap, RatFunc.algebraMap_X, mul_left_comm]
    congr 1
    have hpow : (RatFunc.X : RatFunc ℚ) ^ d * (RatFunc.X : RatFunc ℚ)⁻¹ ^ i =
        (RatFunc.X : RatFunc ℚ) ^ (d - i) := by
      have hd_eq : (RatFunc.X : RatFunc ℚ) ^ d =
          (RatFunc.X : RatFunc ℚ) ^ i * (RatFunc.X : RatFunc ℚ) ^ (d - i) :=
        pow_split RatFunc.X hid
      rw [hd_eq, mul_comm ((RatFunc.X : RatFunc ℚ) ^ i), mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hX0, one_pow, mul_one]
    exact hpow
  have hrev_ne : rev ≠ 0 := by
    intro h0
    have hc : rev.coeff 0 = 0 := by rw [h0]; simp
    have hcoeff : rev.coeff 0 = p.coeff d := by
      change (Polynomial.lcoeff ℚ 0) rev = p.coeff d
      rw [show rev = ∑ i ∈ Finset.range (d + 1), Polynomial.monomial (d - i) (p.coeff i) from rfl,
        map_sum, Finset.sum_eq_single d]
      · simp [Polynomial.lcoeff_apply]
      · intro i hi hne
        have hid : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
        exact Finsupp.single_eq_of_ne (by omega)
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self d)))
    rw [hcoeff] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr hp hc
  intro h0
  rw [h0, mul_zero] at hmul
  exact hrev_ne (IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by simpa using hmul.symm))

private lemma invPolyHom_nzd :
    ℚ[X]⁰ ≤ (RatFunc ℚ)⁰.comap (Polynomial.aeval (RatFunc.X⁻¹ : RatFunc ℚ)).toRingHom := by
  intro p hp
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  exact invPolyHom_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hp)

private noncomputable def invRatFuncAlgHom : RatFunc ℚ →ₐ[ℚ] RatFunc ℚ :=
  { RatFunc.liftRingHom (Polynomial.aeval (RatFunc.X⁻¹ : RatFunc ℚ)).toRingHom invPolyHom_nzd with
    commutes' := fun q => by
      let f := RatFunc.liftRingHom (Polynomial.aeval (RatFunc.X⁻¹ : RatFunc ℚ)).toRingHom invPolyHom_nzd
      change f (algebraMap ℚ (RatFunc ℚ) q) = algebraMap ℚ (RatFunc ℚ) q
      rw [eq_ratCast (algebraMap ℚ (RatFunc ℚ)) q, map_ratCast f q] }

private lemma invRatFuncAlgHom_X : invRatFuncAlgHom RatFunc.X = RatFunc.X⁻¹ := by
  have h := RatFunc.liftRingHom_apply_div'
    (Polynomial.aeval (RatFunc.X⁻¹ : RatFunc ℚ)).toRingHom invPolyHom_nzd Polynomial.X 1
  change invRatFuncAlgHom (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X) /
    invRatFuncAlgHom (algebraMap ℚ[X] (RatFunc ℚ) 1) = _ at h
  rw [RatFunc.algebraMap_X, map_one, map_one, div_one] at h
  simpa [Polynomial.aeval_X] using h

private lemma invRatFuncAlgHom_C (q : ℚ) :
    invRatFuncAlgHom (algebraMap ℚ (RatFunc ℚ) q) = algebraMap ℚ (RatFunc ℚ) q :=
  invRatFuncAlgHom.commutes q

private lemma invRatFuncAlgHom_comp_self (x : RatFunc ℚ) :
    invRatFuncAlgHom (invRatFuncAlgHom x) = x := by
  have hpoly : ∀ p : ℚ[X],
      invRatFuncAlgHom (invRatFuncAlgHom (algebraMap ℚ[X] (RatFunc ℚ) p)) =
        algebraMap ℚ[X] (RatFunc ℚ) p := by
    intro p
    refine Polynomial.induction_on' p (fun a b ha hb => by simp only [map_add, ha, hb]) ?_
    intro n a
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
      RatFunc.algebraMap_C, ratFunc_C_eq_algebraMap, RatFunc.algebraMap_X,
      invRatFuncAlgHom_C, invRatFuncAlgHom_C,
      invRatFuncAlgHom_X, map_inv₀, invRatFuncAlgHom_X, inv_inv]
  rw [← RatFunc.num_div_denom x, map_div₀, map_div₀, hpoly, hpoly]

private noncomputable def invRatFuncAlgEquiv : RatFunc ℚ ≃ₐ[ℚ] RatFunc ℚ :=
  AlgEquiv.ofAlgHom invRatFuncAlgHom invRatFuncAlgHom
    (AlgHom.ext invRatFuncAlgHom_comp_self) (AlgHom.ext invRatFuncAlgHom_comp_self)

private structure InfTwist (F : Type) where
  val : F

private def infEquiv (F : Type) : InfTwist F ≃ F :=
  ⟨InfTwist.val, InfTwist.mk, fun _ => rfl, fun _ => rfl⟩

private noncomputable instance instFieldInfTwist (F : Type) [Field F] : Field (InfTwist F) :=
  (infEquiv F).field

private noncomputable def infRingEquiv (F : Type) [Field F] : InfTwist F ≃+* F :=
  (infEquiv F).ringEquiv

private noncomputable instance instAlgebraQInfTwist (F : Type) [Field F] [Algebra ℚ F] :
    Algebra ℚ (InfTwist F) :=
  RingHom.toAlgebra ((infRingEquiv F).symm.toRingHom.comp (algebraMap ℚ F))

private noncomputable instance instAlgebraRFInfTwist (F : Type) [Field F] [Algebra (RatFunc ℚ) F] :
    Algebra (RatFunc ℚ) (InfTwist F) :=
  RingHom.toAlgebra ((infRingEquiv F).symm.toRingHom.comp
    ((algebraMap (RatFunc ℚ) F).comp invRatFuncAlgEquiv.toRingHom))

private instance instTowerInfTwist (F : Type) [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F]
    [IsScalarTower ℚ (RatFunc ℚ) F] : IsScalarTower ℚ (RatFunc ℚ) (InfTwist F) where
  smul_assoc q x y := by
    have hq : algebraMap (RatFunc ℚ) (InfTwist F) (RatFunc.C q) = algebraMap ℚ (InfTwist F) q := by
      rw [ratFunc_C_eq_algebraMap, eq_ratCast (algebraMap ℚ (RatFunc ℚ)) q,
        map_ratCast (algebraMap (RatFunc ℚ) (InfTwist F)) q,
        eq_ratCast (algebraMap ℚ (InfTwist F)) q]
    have h1 : q • x = RatFunc.C q * x := by
      have hs := (RatFunc.instAlgebraOfPolynomial ℚ ℚ).smul_def' q x
      change q • x = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C q) * x at hs
      simpa [RatFunc.algebraMap_C] using hs
    rw [h1, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, hq, mul_assoc]

private instance instFinDimInfTwist (F : Type) [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F]
    [IsScalarTower ℚ (RatFunc ℚ) F] [FiniteDimensional (RatFunc ℚ) F] :
    FiniteDimensional (RatFunc ℚ) (InfTwist F) := by
  classical
  let b := Module.finBasis (RatFunc ℚ) F
  let gen : Fin (Module.finrank (RatFunc ℚ) F) → InfTwist F := fun i => (infEquiv F).symm (b i)
  refine Module.Finite.of_fg_top ⟨Finset.univ.image gen, ?_⟩
  refine top_unique fun x _ => ?_
  have hx : x = ∑ i : Fin (Module.finrank (RatFunc ℚ) F),
      invRatFuncAlgEquiv (b.repr x.val i) • gen i := by
    apply (infRingEquiv F).injective
    have hval : (infRingEquiv F) x = x.val := rfl
    rw [hval, map_sum]
    have hrepr := (b.sum_repr x.val).symm
    conv_lhs => rw [hrepr]
    refine Finset.sum_congr rfl fun i _ => ?_
    change b.repr x.val i • b i =
      (infRingEquiv F) (algebraMap (RatFunc ℚ) (InfTwist F) (invRatFuncAlgEquiv (b.repr x.val i)) * gen i)
    rw [map_mul, Algebra.smul_def]
    congr 1
    change algebraMap (RatFunc ℚ) F (b.repr x.val i) =
      algebraMap (RatFunc ℚ) F (invRatFuncAlgHom (invRatFuncAlgHom (b.repr x.val i)))
    rw [invRatFuncAlgHom_comp_self]
  rw [hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem gen (Finset.mem_univ i))))

private noncomputable def infAlgEquiv (F : Type) [Field F] [Algebra ℚ F] : InfTwist F ≃ₐ[ℚ] F :=
  { infRingEquiv F with
    commutes' := fun q => by
      change (infRingEquiv F) ((infRingEquiv F).symm (algebraMap ℚ F q)) = algebraMap ℚ F q
      exact (infRingEquiv F).apply_symm_apply _ }

private noncomputable def mapVSubInf {F : Type} [Field F] [Algebra ℚ F] (v : VSub F) :
    VSub (InfTwist F) :=
  ⟨v.1.comap (infAlgEquiv F).toAlgHom,
    ⟨fun htop => v.2.1 (by
      ext y
      simp only [Algebra.mem_top, iff_true]
      have : (infAlgEquiv F).symm y ∈ v.1.comap (infAlgEquiv F).toAlgHom :=
        htop.symm ▸ Algebra.mem_top
      simpa using this),
     fun x => by
      rcases v.2.2 (infAlgEquiv F x) with h | h
      · exact Or.inl h
      · exact Or.inr (by change (infAlgEquiv F x⁻¹) ∈ v.1; rw [map_inv₀]; exact h)⟩⟩

private lemma mapVSubInf_injective {F : Type} [Field F] [Algebra ℚ F] :
    Function.Injective (mapVSubInf (F := F)) := by
  intro v w hvw
  apply Subtype.ext; ext y
  have := congrArg (fun u : VSub (InfTwist F) => (infAlgEquiv F).symm y ∈ u.1) hvw
  simpa [mapVSubInf] using this

private lemma finite_and_crt_at_inf
    (F : Type) [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F]
    [IsScalarTower ℚ (RatFunc ℚ) F] [FiniteDimensional (RatFunc ℚ) F] :
    let S : Set (VSub F) := {v | algebraMap (RatFunc ℚ) F RatFunc.X ∉ v.1}
    S.Finite ∧ ∀ f : VSub F → F, ∃ g : F, ∀ v ∈ S, f v - g ∈ v.1 := by
  intro S
  have hres := finite_and_crt_over_prime (InfTwist F) Polynomial.X Polynomial.irreducible_X
  let S' : Set (VSub (InfTwist F)) :=
    {v | algebraMap (RatFunc ℚ) (InfTwist F) RatFunc.X ∈ v.1 ∧
      (algebraMap (RatFunc ℚ) (InfTwist F) (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X))⁻¹ ∉ v.1}
  have hXval : (infAlgEquiv F) (algebraMap (RatFunc ℚ) (InfTwist F) RatFunc.X) =
      (algebraMap (RatFunc ℚ) F RatFunc.X)⁻¹ := by
    change (infRingEquiv F) ((infRingEquiv F).symm
      (algebraMap (RatFunc ℚ) F (invRatFuncAlgEquiv RatFunc.X))) = _
    rw [(infRingEquiv F).apply_symm_apply,
      show invRatFuncAlgEquiv RatFunc.X = RatFunc.X⁻¹ from invRatFuncAlgHom_X, map_inv₀]
  have hS_map : ∀ v ∈ S, mapVSubInf v ∈ S' := by
    intro v hv
    refine ⟨?_, ?_⟩
    · change (infAlgEquiv F) (algebraMap (RatFunc ℚ) (InfTwist F) RatFunc.X) ∈ v.1
      rw [hXval]
      exact (v.2.2 _).resolve_left hv
    · change (infAlgEquiv F) ((algebraMap (RatFunc ℚ) (InfTwist F)
        (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X))⁻¹) ∉ v.1
      rw [map_inv₀, RatFunc.algebraMap_X, hXval, inv_inv]
      exact hv
  have hSfin : S.Finite :=
    Set.Finite.of_finite_image (hres.1.subset (by rintro _ ⟨v, hv, rfl⟩; exact hS_map v hv))
      mapVSubInf_injective.injOn
  refine ⟨hSfin, fun f => ?_⟩
  let backVSub : VSub (InfTwist F) → VSub F := fun u =>
    ⟨u.1.map (infAlgEquiv F).toAlgHom,
      ⟨fun htop => u.2.1 (by
        ext y; simp only [Algebra.mem_top, iff_true]
        have : (infAlgEquiv F) y ∈ u.1.map (infAlgEquiv F).toAlgHom := htop.symm ▸ Algebra.mem_top
        obtain ⟨z, hz, hzy⟩ := this
        rwa [← (infAlgEquiv F).injective hzy]),
       fun y => by
        rcases u.2.2 ((infAlgEquiv F).symm y) with h | h
        · exact Or.inl ⟨_, h, (infAlgEquiv F).apply_symm_apply y⟩
        · exact Or.inr ⟨_, h, by
            change (infAlgEquiv F) ((infAlgEquiv F).symm y)⁻¹ = y⁻¹
            rw [map_inv₀, (infAlgEquiv F).apply_symm_apply]⟩⟩⟩
  obtain ⟨g', hg'⟩ := hres.2 (fun u => (infAlgEquiv F).symm (f (backVSub u)))
  refine ⟨infAlgEquiv F g', fun v hv => ?_⟩
  have h1 := hg' (mapVSubInf v) (hS_map v hv)
  have hback : backVSub (mapVSubInf v) = v := by
    apply Subtype.ext; ext y
    simp only [backVSub, mapVSubInf, Subalgebra.mem_map, Subalgebra.mem_comap, AlgEquiv.coe_toAlgHom]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy; exact ⟨(infAlgEquiv F).symm y, by simpa using hy, (infAlgEquiv F).apply_symm_apply y⟩
  change (infAlgEquiv F) ((infAlgEquiv F).symm (f (backVSub (mapVSubInf v))) - g') ∈ v.1 at h1
  rw [hback, map_sub, (infAlgEquiv F).apply_symm_apply] at h1
  exact h1

private lemma exists_monic_irreducible_of_X_mem {F : Type} [Field F] [Algebra ℚ F]
    [Algebra (RatFunc ℚ) F] [IsScalarTower ℚ (RatFunc ℚ) F] [FiniteDimensional (RatFunc ℚ) F]
    (v : VSub F) (hX : algebraMap (RatFunc ℚ) F RatFunc.X ∈ v.1) :
    ∃ π : {p : ℚ[X] // p.Monic ∧ Irreducible p},
      (algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) π.1))⁻¹ ∉ v.1 := by
  let : Algebra ℚ[X] F :=
    RingHom.toAlgebra ((algebraMap (RatFunc ℚ) F).comp (algebraMap ℚ[X] (RatFunc ℚ)))
  have hpoly : ∀ r : ℚ[X], algebraMap ℚ[X] F r ∈ v.1 := fun r => mem_poly_of_X_mem v hX r
  let I : Ideal ℚ[X] := pullbackPrime v hpoly
  have hI_prime : I.IsPrime := pullbackPrime_isPrime v hpoly
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    apply v.2.1
    ext y
    simp only [Algebra.mem_top, iff_true]
    refine mem_of_isIntegral_algHom v (R := RatFunc ℚ) ?_ (Algebra.IsIntegral.isIntegral y)
    intro r
    rw [← RatFunc.num_div_denom r, map_div₀, div_eq_mul_inv]
    refine v.1.mul_mem (hpoly r.num) ?_
    have hd_not : r.denom ∉ I := by rw [hbot, Submodule.mem_bot]; exact RatFunc.denom_ne_zero r
    by_contra hni
    exact hd_not (Or.inr hni)
  obtain ⟨π₀, hπ₀⟩ := (IsPrincipalIdealRing.principal I).principal
  have hπ₀_ne : π₀ ≠ 0 := by
    intro h0; apply hI_ne_bot; rw [hπ₀, h0]; simp
  have hπ₀_prime : Prime π₀ := by
    have : (Ideal.span ({π₀} : Set ℚ[X])).IsPrime := by
      have hspan : Ideal.span ({π₀} : Set ℚ[X]) = I := hπ₀.symm
      rwa [hspan]
    exact (Ideal.span_singleton_prime hπ₀_ne).mp this
  let π : ℚ[X] := normalize π₀
  have hπ_monic : π.Monic := Polynomial.monic_normalize hπ₀_ne
  have hπ_irr : Irreducible π := (normalize_associated π₀).irreducible_iff.mpr hπ₀_prime.irreducible
  have hπ_mem : π ∈ I := by
    have hspan : I = Ideal.span ({π₀} : Set ℚ[X]) := hπ₀
    rw [hspan, Ideal.mem_span_singleton]
    exact (normalize_associated π₀).symm.dvd
  have hπ_ne_F : algebraMap ℚ[X] F π ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc ℚ) F).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hπ_irr.ne_zero)
  exact ⟨⟨π, hπ_monic, hπ_irr⟩, hπ_mem.resolve_left hπ_ne_F⟩

private lemma exists_pow_mul_not_dvd {π d : ℚ[X]} (hπ : Irreducible π) (hd : d ≠ 0) :
    ∃ (M : ℕ) (d' : ℚ[X]), d = π ^ M * d' ∧ ¬ π ∣ d' := by
  have hπpos : 1 ≤ π.natDegree := Nat.pos_of_ne_zero fun h0 => by
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc0 : π.coeff 0 ≠ 0 := fun hc => hπ.ne_zero (by rw [hC, hc, map_zero])
    exact hπ.1 (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
  suffices h : ∀ n : ℕ, ∀ q : ℚ[X], q ≠ 0 → q.natDegree ≤ n →
      ∃ (M : ℕ) (d' : ℚ[X]), q = π ^ M * d' ∧ ¬ π ∣ d' from h d.natDegree d hd le_rfl
  intro n
  induction n with
  | zero =>
    intro q hq hdeg
    refine ⟨0, q, by simp, fun hdvd => ?_⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd hq
    omega
  | succ k ih =>
    intro q hq hdeg
    by_cases hdvd : π ∣ q
    · obtain ⟨q', rfl⟩ := hdvd
      have hq'0 : q' ≠ 0 := right_ne_zero_of_mul hq
      have hq'deg : q'.natDegree ≤ k := by
        have := Polynomial.natDegree_mul hπ.ne_zero hq'0
        omega
      obtain ⟨M, d', hd', hnd⟩ := ih q' hq'0 hq'deg
      exact ⟨M + 1, d', by rw [hd', pow_succ']; ring, hnd⟩
    · exact ⟨0, q, by simp, hdvd⟩

private lemma partial_fraction_at_prime (π : ℚ[X]) (hπ : Irreducible π) (g : RatFunc ℚ) :
    ∃ (M : ℕ) (a : ℚ[X]),
      ∃ p q : ℚ[X], ¬ π ∣ q ∧
        g - algebraMap ℚ[X] (RatFunc ℚ) a / (algebraMap ℚ[X] (RatFunc ℚ) π) ^ M =
          algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q := by
  set gn : ℚ[X] := g.num
  set gd : ℚ[X] := g.denom
  have hd_ne : gd ≠ 0 := RatFunc.denom_ne_zero g
  obtain ⟨M, d', hd', hndvd⟩ := exists_pow_mul_not_dvd hπ hd_ne
  obtain ⟨v, u, hvu⟩ := (hπ.coprime_iff_not_dvd.mpr hndvd).pow_left (m := M)
  refine ⟨M, gn * u, gn * v, d', hndvd, ?_⟩
  have hnd : g = algebraMap ℚ[X] (RatFunc ℚ) gn / algebraMap ℚ[X] (RatFunc ℚ) gd :=
    (RatFunc.num_div_denom g).symm
  have hden_eq : algebraMap ℚ[X] (RatFunc ℚ) gd =
      (algebraMap ℚ[X] (RatFunc ℚ) π) ^ M * algebraMap ℚ[X] (RatFunc ℚ) d' := by
    rw [hd', map_mul, map_pow]
  have hπ0 : algebraMap ℚ[X] (RatFunc ℚ) π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hπ.ne_zero
  have hd'0 : algebraMap ℚ[X] (RatFunc ℚ) d' ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr
      fun h0 => hd_ne (by rw [hd', h0, mul_zero])
  have hvu' : algebraMap ℚ[X] (RatFunc ℚ) v * (algebraMap ℚ[X] (RatFunc ℚ) π) ^ M +
      algebraMap ℚ[X] (RatFunc ℚ) u * algebraMap ℚ[X] (RatFunc ℚ) d' = 1 := by
    have := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hvu
    simpa [map_add, map_mul, map_pow, map_one] using this
  calc
    g - algebraMap ℚ[X] (RatFunc ℚ) (gn * u) / (algebraMap ℚ[X] (RatFunc ℚ) π) ^ M
      = algebraMap ℚ[X] (RatFunc ℚ) gn / algebraMap ℚ[X] (RatFunc ℚ) gd -
          algebraMap ℚ[X] (RatFunc ℚ) (gn * u) / (algebraMap ℚ[X] (RatFunc ℚ) π) ^ M := by
            rw [hnd]
    _ = algebraMap ℚ[X] (RatFunc ℚ) gn /
          ((algebraMap ℚ[X] (RatFunc ℚ) π) ^ M * algebraMap ℚ[X] (RatFunc ℚ) d') -
          (algebraMap ℚ[X] (RatFunc ℚ) gn * algebraMap ℚ[X] (RatFunc ℚ) u) /
            (algebraMap ℚ[X] (RatFunc ℚ) π) ^ M := by
            rw [hden_eq, map_mul]
    _ = algebraMap ℚ[X] (RatFunc ℚ) (gn * v) / algebraMap ℚ[X] (RatFunc ℚ) d' := by
            rw [map_mul]
            field_simp [hπ0, hd'0]
            linear_combination algebraMap ℚ[X] (RatFunc ℚ) gn * hvu'.symm

private lemma split_at_inf (N₀ : ℕ) (g : RatFunc ℚ) :
    ∃ (p : ℚ[X]) (s : Fin N₀ → ℚ) (num den : ℚ[X]),
      den ≠ 0 ∧ num.natDegree ≤ den.natDegree ∧
      g = algebraMap ℚ[X] (RatFunc ℚ) p +
        (∑ k : Fin N₀, algebraMap ℚ (RatFunc ℚ) (s k) *
          (RatFunc.X : RatFunc ℚ) ^ (k : ℕ) * ((RatFunc.X : RatFunc ℚ) ^ N₀)⁻¹) +
        (algebraMap ℚ[X] (RatFunc ℚ) num / algebraMap ℚ[X] (RatFunc ℚ) den) *
          ((RatFunc.X : RatFunc ℚ) ^ N₀)⁻¹ := by
  have hX0 : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  set y : RatFunc ℚ := (RatFunc.X : RatFunc ℚ) ^ N₀ * g
  set dPoly : ℚ[X] := y.denom with hdPoly
  set nPoly : ℚ[X] := y.num with hnPoly
  have hden0 : dPoly ≠ 0 := RatFunc.denom_ne_zero y
  set q : ℚ[X] := nPoly / dPoly
  set r : ℚ[X] := nPoly % dPoly
  have hqr : nPoly = dPoly * q + r := (EuclideanDomain.div_add_mod nPoly dPoly).symm
  have hrdeg : r.natDegree ≤ dPoly.natDegree := by
    by_cases hr0 : r = 0
    · simp [hr0]
    exact le_of_lt (Polynomial.natDegree_lt_natDegree hr0 (EuclideanDomain.mod_lt nPoly hden0))
  set XN : ℚ[X] := Polynomial.X ^ N₀
  have hXN0 : XN ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  set p : ℚ[X] := q / XN
  set sPoly : ℚ[X] := q % XN
  have hps : q = XN * p + sPoly := (EuclideanDomain.div_add_mod q XN).symm
  refine ⟨p, fun k => sPoly.coeff k, r, dPoly, hden0, hrdeg, ?_⟩
  have hden_ne : algebraMap ℚ[X] (RatFunc ℚ) dPoly ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hden0
  have hy_eq : y = algebraMap ℚ[X] (RatFunc ℚ) q +
      algebraMap ℚ[X] (RatFunc ℚ) r / algebraMap ℚ[X] (RatFunc ℚ) dPoly := by
    have hnd : y = algebraMap ℚ[X] (RatFunc ℚ) nPoly / algebraMap ℚ[X] (RatFunc ℚ) dPoly :=
      (RatFunc.num_div_denom y).symm
    have hstep : algebraMap ℚ[X] (RatFunc ℚ) nPoly / algebraMap ℚ[X] (RatFunc ℚ) dPoly =
        algebraMap ℚ[X] (RatFunc ℚ) q +
        algebraMap ℚ[X] (RatFunc ℚ) r / algebraMap ℚ[X] (RatFunc ℚ) dPoly := by
      rw [hqr, map_add, map_mul]
      field_simp [hden_ne]
    exact hnd.trans hstep
  have hs_eq : algebraMap ℚ[X] (RatFunc ℚ) sPoly =
      ∑ k : Fin N₀, algebraMap ℚ (RatFunc ℚ) (sPoly.coeff k) *
        (RatFunc.X : RatFunc ℚ) ^ (k : ℕ) := by
    by_cases hN0 : N₀ = 0
    · subst hN0
      have hs0 : sPoly = 0 := by simp [sPoly, XN]
      simp [hs0]
    have hsdeg : sPoly.natDegree < N₀ := by
      by_cases hs0 : sPoly = 0
      · rw [hs0, Polynomial.natDegree_zero]; omega
      have hlt := EuclideanDomain.mod_lt q hXN0
      have hlt' : sPoly.natDegree < XN.natDegree := Polynomial.natDegree_lt_natDegree hs0 hlt
      simpa [XN, Polynomial.natDegree_X_pow] using hlt'
    conv_lhs => rw [Polynomial.as_sum_range' sPoly N₀ hsdeg]
    rw [map_sum, Fin.sum_univ_eq_sum_range
      (fun k => algebraMap ℚ (RatFunc ℚ) (sPoly.coeff k) * (RatFunc.X : RatFunc ℚ) ^ k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      RatFunc.algebraMap_C, ratFunc_C_eq_algebraMap, RatFunc.algebraMap_X]
  have hq_eq : algebraMap ℚ[X] (RatFunc ℚ) q =
      (RatFunc.X : RatFunc ℚ) ^ N₀ * algebraMap ℚ[X] (RatFunc ℚ) p +
      algebraMap ℚ[X] (RatFunc ℚ) sPoly := by
    rw [hps, map_add, map_mul]
    congr 1
    dsimp only [XN]
    rw [map_pow, RatFunc.algebraMap_X]
  have hg_eq : g = y * ((RatFunc.X : RatFunc ℚ) ^ N₀)⁻¹ := by
    dsimp only [y]; field_simp [hX0]
  calc
    g = y * ((RatFunc.X : RatFunc ℚ) ^ N₀)⁻¹ := hg_eq
    _ = (algebraMap ℚ[X] (RatFunc ℚ) q +
          algebraMap ℚ[X] (RatFunc ℚ) r / algebraMap ℚ[X] (RatFunc ℚ) dPoly) *
          ((RatFunc.X : RatFunc ℚ) ^ N₀)⁻¹ := by rw [hy_eq]
    _ = ((RatFunc.X : RatFunc ℚ) ^ N₀ * algebraMap ℚ[X] (RatFunc ℚ) p +
          ∑ k : Fin N₀, algebraMap ℚ (RatFunc ℚ) (sPoly.coeff k) *
            (RatFunc.X : RatFunc ℚ) ^ (k : ℕ) +
          algebraMap ℚ[X] (RatFunc ℚ) r / algebraMap ℚ[X] (RatFunc ℚ) dPoly) *
          ((RatFunc.X : RatFunc ℚ) ^ N₀)⁻¹ := by rw [hq_eq, hs_eq]
    _ = algebraMap ℚ[X] (RatFunc ℚ) p +
          (∑ k : Fin N₀, algebraMap ℚ (RatFunc ℚ) (sPoly.coeff k) *
            (RatFunc.X : RatFunc ℚ) ^ (k : ℕ) * ((RatFunc.X : RatFunc ℚ) ^ N₀)⁻¹) +
          (algebraMap ℚ[X] (RatFunc ℚ) r / algebraMap ℚ[X] (RatFunc ℚ) dPoly) *
            ((RatFunc.X : RatFunc ℚ) ^ N₀)⁻¹ := by
          rw [add_mul, add_mul, Finset.sum_mul, mul_comm ((RatFunc.X : RatFunc ℚ) ^ N₀),
            mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hX0), mul_one]

private lemma placePrincipalPartsFinite_aux
    (F : Type) [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F]
    [IsScalarTower ℚ (RatFunc ℚ) F] [FiniteDimensional (RatFunc ℚ) F] :
    FiniteDimensional ℚ (ASub F ⧸ (BSub F).comap (ASub F).subtype) := by
  classical
  -- Step 1: pick a RatFunc ℚ-basis of F consisting of elements integral over ℚ[X]
  let : Algebra ℚ[X] F :=
    RingHom.toAlgebra ((algebraMap (RatFunc ℚ) F).comp (algebraMap ℚ[X] (RatFunc ℚ)))
  have : IsScalarTower ℚ[X] (RatFunc ℚ) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ιSet, b, hb_int⟩ := FiniteDimensional.exists_is_basis_integral ℚ[X] (RatFunc ℚ) F
  have he_mem_fin : ∀ (v : VSub F) (i : ιSet),
      algebraMap (RatFunc ℚ) F RatFunc.X ∈ v.1 → b i ∈ v.1 := fun v i hX =>
    mem_of_isIntegral_algHom v (fun r => mem_poly_of_X_mem v hX r) (hb_int i)
  -- Step 2: finiteness and CRT at ∞
  let S_inf : Set (VSub F) := {v | algebraMap (RatFunc ℚ) F RatFunc.X ∉ v.1}
  obtain ⟨hSinf_fin, hSinf_crt⟩ := finite_and_crt_at_inf F
  -- Step 3: pick a single N₀ so that X^(-N₀) * b i ∈ v for all v ∈ S_inf and all i
  set xF : F := algebraMap (RatFunc ℚ) F RatFunc.X
  have hxF_inv_mem : ∀ v ∈ S_inf, xF⁻¹ ∈ v.1 := fun v hv => (v.2.2 xF).resolve_left hv
  have hxF_ne : xF ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc ℚ) F).injective).mpr RatFunc.X_ne_zero
  have hexN₀ : ∃ N₀ : ℕ, ∀ v ∈ S_inf, ∀ i : ιSet, (xF ^ N₀)⁻¹ * b i ∈ v.1 := by
    let : Fintype S_inf := hSinf_fin.fintype
    have hsingle : ∀ p : S_inf × ιSet, ∃ n : ℕ, (xF ^ n)⁻¹ * b p.2 ∈ p.1.1.1 := by
      rintro ⟨⟨v, hv⟩, i⟩
      let : Algebra ℚ[X] (InfTwist F) :=
        RingHom.toAlgebra ((algebraMap (RatFunc ℚ) (InfTwist F)).comp (algebraMap ℚ[X] (RatFunc ℚ)))
      have : IsScalarTower ℚ[X] (RatFunc ℚ) (InfTwist F) :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : CharZero (RatFunc ℚ) :=
        charZero_of_injective_algebraMap (algebraMap ℚ (RatFunc ℚ)).injective
      have : Algebra.IsSeparable (RatFunc ℚ) (InfTwist F) := inferInstance
      let Binf := integralClosure ℚ[X] (InfTwist F)
      have : IsDedekindDomain Binf :=
        integralClosure.isDedekindDomain ℚ[X] (RatFunc ℚ) (InfTwist F)
      have : IsFractionRing Binf (InfTwist F) :=
        integralClosure.isFractionRing_of_finite_extension (RatFunc ℚ) (InfTwist F)
      let v' : VSub (InfTwist F) := mapVSubInf v
      have hXinf : (infAlgEquiv F) (algebraMap (RatFunc ℚ) (InfTwist F) RatFunc.X) = xF⁻¹ := by
        change (infRingEquiv F) ((infRingEquiv F).symm
          (algebraMap (RatFunc ℚ) F (invRatFuncAlgEquiv RatFunc.X))) = _
        rw [(infRingEquiv F).apply_symm_apply,
          show invRatFuncAlgEquiv RatFunc.X = RatFunc.X⁻¹ from invRatFuncAlgHom_X, map_inv₀]
      have hvinf : algebraMap (RatFunc ℚ) (InfTwist F) RatFunc.X ∈ v'.1 := by
        change (infAlgEquiv F) (algebraMap (RatFunc ℚ) (InfTwist F) RatFunc.X) ∈ v.1
        rw [hXinf]; exact (v.2.2 xF).resolve_left hv
      have hB_mem : ∀ z : Binf, algebraMap Binf (InfTwist F) z ∈ v'.1 := fun z =>
        mem_of_isIntegral_algHom v' (fun r => mem_poly_of_X_mem v' hvinf r) z.2
      let P : Ideal Binf := pullbackPrime v' hB_mem
      have : P.IsPrime := pullbackPrime_isPrime v' hB_mem
      let tB : Binf := algebraMap ℚ[X] Binf Polynomial.X
      have htB_val : (infAlgEquiv F) (algebraMap Binf (InfTwist F) tB) = xF⁻¹ := by
        have h1 : algebraMap Binf (InfTwist F) tB =
            algebraMap (RatFunc ℚ) (InfTwist F) RatFunc.X := by
          dsimp only [tB]
          rw [← IsScalarTower.algebraMap_apply ℚ[X] Binf (InfTwist F),
            IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (InfTwist F),
            RatFunc.algebraMap_X]
        rw [h1, hXinf]
      have htB_ne : tB ≠ 0 := fun h0 => by
        apply inv_ne_zero hxF_ne
        rw [← htB_val, h0, map_zero, map_zero]
      have htB_mem : tB ∈ P := Or.inr (by
        change (infAlgEquiv F) ((algebraMap Binf (InfTwist F) tB)⁻¹) ∉ v.1
        rw [map_inv₀, htB_val, inv_inv]
        exact hv)
      have hP_ne_bot : P ≠ ⊥ := fun hbot => htB_ne ((Submodule.mem_bot Binf).mp (hbot ▸ htB_mem))
      obtain ⟨_, _, _, hN, _⟩ :=
        dvr_properties_of_dedekind v' hB_mem P rfl hP_ne_bot htB_mem htB_ne
      obtain ⟨n, hn⟩ := hN ((infAlgEquiv F).symm (b i))
      refine ⟨n, ?_⟩
      have hmem := hn n le_rfl
      change (infAlgEquiv F) ((algebraMap Binf (InfTwist F) tB) ^ n * (infAlgEquiv F).symm (b i)) ∈
        v.1 at hmem
      rwa [map_mul, map_pow, htB_val, inv_pow, (infAlgEquiv F).apply_symm_apply] at hmem
    choose n_fn hn_fn using hsingle
    let N₀ : ℕ := Finset.univ.sup n_fn
    refine ⟨N₀, fun v hv i => ?_⟩
    let idx : S_inf × ιSet := (⟨v, hv⟩, i)
    have hle : n_fn idx ≤ N₀ := Finset.le_sup (Finset.mem_univ idx)
    have hEq : (xF ^ N₀)⁻¹ * b i =
        (xF⁻¹) ^ (N₀ - n_fn idx) * ((xF ^ n_fn idx)⁻¹ * b i) := by
      have h1 : N₀ = n_fn idx + (N₀ - n_fn idx) := (Nat.add_sub_cancel' hle).symm
      conv_lhs => rw [h1]
      rw [pow_add, mul_inv_rev, inv_pow]
      ring
    rw [hEq]
    exact v.1.mul_mem (v.1.pow_mem (hxF_inv_mem v hv) _) (hn_fn idx)
  obtain ⟨N₀, hN₀⟩ := hexN₀
  -- Step 4: finite-dimensional subspace W₀ supported on S_inf
  let gen : ιSet × Fin N₀ → ASub F := fun ⟨i, k⟩ =>
    ⟨fun v => if v ∈ S_inf then xF ^ (k : ℕ) * (xF ^ N₀)⁻¹ * b i else 0, by
      rw [mem_ASub_iff]
      refine hSinf_fin.subset fun v hv => ?_
      by_contra hnot
      change (if v ∈ S_inf then xF ^ (k : ℕ) * (xF ^ N₀)⁻¹ * b i else 0) ∉ v.1 at hv
      rw [ite_eq_right hnot] at hv
      exact hv v.1.zero_mem⟩
  let W₀ : Submodule ℚ (ASub F) := Submodule.span ℚ (Set.range gen)
  have : FiniteDimensional ℚ W₀ := Module.Finite.span_of_finite ℚ (Set.finite_range gen)
  let ψ : W₀ →ₗ[ℚ] (ASub F ⧸ (BSub F).comap (ASub F).subtype) :=
    ((BSub F).comap (ASub F).subtype).mkQ.comp W₀.subtype
  refine Module.Finite.of_surjective ψ ?_
  rintro ⟨f, hf⟩
  -- Step 5: collect finite primes above which f has a pole
  have hf_fin : {v : VSub F | f v ∉ v.1}.Finite := mem_ASub_iff.mp hf
  have hmono_eq : ∀ {π₁ π₂ : {p : ℚ[X] // p.Monic ∧ Irreducible p}},
      π₁.1 ∣ π₂.1 → π₁ = π₂ := fun {π₁ π₂} hdvd =>
    Subtype.ext (Polynomial.eq_of_monic_of_associated π₁.2.1 π₂.2.1
      (π₁.2.2.associated_of_dvd π₂.2.2 hdvd))
  let P_fin_poles : Set {p : ℚ[X] // p.Monic ∧ Irreducible p} :=
    {π | ∃ v : VSub F, f v ∉ v.1 ∧ v ∉ S_inf ∧
      (algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) π.1))⁻¹ ∉ v.1}
  have hP_poles_fin : P_fin_poles.Finite := by
    have huniq : ∀ v : VSub F, ∀ π₁ π₂ : {p : ℚ[X] // p.Monic ∧ Irreducible p},
        (algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) π₁.1))⁻¹ ∉ v.1 →
        (algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) π₂.1))⁻¹ ∉ v.1 →
        xF ∈ v.1 → π₁ = π₂ := by
      intro v π₁ π₂ h1 h2 hX
      by_contra hne
      have hndvd : ¬ π₁.1 ∣ π₂.1 := fun hdvd => hne (hmono_eq hdvd)
      obtain ⟨u, w, huw⟩ := π₁.2.2.coprime_iff_not_dvd.mpr hndvd
      let : Algebra ℚ[X] F :=
        RingHom.toAlgebra ((algebraMap (RatFunc ℚ) F).comp (algebraMap ℚ[X] (RatFunc ℚ)))
      have hpoly : ∀ r : ℚ[X], algebraMap ℚ[X] F r ∈ v.1 := fun r => mem_poly_of_X_mem v hX r
      have h1I : (1 : ℚ[X]) ∈ pullbackPrime v hpoly := by
        rw [← huw]
        exact (pullbackPrime v hpoly).add_mem
          ((pullbackPrime v hpoly).mul_mem_left u (Or.inr h1))
          ((pullbackPrime v hpoly).mul_mem_left w (Or.inr h2))
      simp [pullbackPrime, v.1.one_mem] at h1I
    let T_fin : Set (VSub F) := {v | f v ∉ v.1 ∧ v ∉ S_inf}
    have hT_fin : T_fin.Finite := hf_fin.subset fun _ h => h.1
    let φπ : T_fin → {p : ℚ[X] // p.Monic ∧ Irreducible p} := fun v =>
      (exists_monic_irreducible_of_X_mem v.1 (by simpa [S_inf] using v.2.2)).choose
    have hφπ : ∀ v : T_fin,
        (algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) (φπ v).1))⁻¹ ∉ v.1.1 := fun v =>
      (exists_monic_irreducible_of_X_mem v.1 (by simpa [S_inf] using v.2.2)).choose_spec
    have : Finite T_fin := hT_fin.to_subtype
    refine (Set.finite_range φπ).subset ?_
    rintro π ⟨v, hv1, hv2, hv3⟩
    exact ⟨⟨v, hv1, hv2⟩, huniq v (φπ ⟨v, hv1, hv2⟩) π (hφπ ⟨v, hv1, hv2⟩) hv3
      (by simpa [S_inf] using hv2)⟩
  -- Step 6: for each π ∈ P_fin_poles, build a principal-part element c_π ∈ F
  let Tπ : Finset {p : ℚ[X] // p.Monic ∧ Irreducible p} := hP_poles_fin.toFinset
  have hcπ_exists : ∀ π : {p : ℚ[X] // p.Monic ∧ Irreducible p}, ∃ cπ : F,
      (∀ v : VSub F, xF ∈ v.1 →
        (algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) π.1))⁻¹ ∉ v.1 →
        f v - cπ ∈ v.1) ∧
      (∀ (q : {p : ℚ[X] // p.Monic ∧ Irreducible p}), q ≠ π → ∀ v : VSub F, xF ∈ v.1 →
        (algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) q.1))⁻¹ ∉ v.1 →
        cπ ∈ v.1) := by
    intro π
    obtain ⟨_, hcrt⟩ := finite_and_crt_over_prime F π.1 π.2.2
    obtain ⟨gπ, hgπ⟩ := hcrt f
    have hpf : ∀ i : ιSet, ∃ (M : ℕ) (a : ℚ[X]),
        ∃ p q : ℚ[X], ¬ π.1 ∣ q ∧
          b.repr gπ i - algebraMap ℚ[X] (RatFunc ℚ) a / (algebraMap ℚ[X] (RatFunc ℚ) π.1) ^ M =
            algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q := fun i =>
      partial_fraction_at_prime π.1 π.2.2 (b.repr gπ i)
    choose M_i a_i p_i q_i hq_ndvd hdiff_i using hpf
    let c_i : ιSet → RatFunc ℚ := fun i =>
      algebraMap ℚ[X] (RatFunc ℚ) (a_i i) / (algebraMap ℚ[X] (RatFunc ℚ) π.1) ^ (M_i i)
    refine ⟨∑ i : ιSet, algebraMap (RatFunc ℚ) F (c_i i) * b i, ?_, ?_⟩
    · intro v hX hπv
      have h1 : f v - gπ ∈ v.1 := hgπ v ⟨hX, hπv⟩
      have hg_exp : gπ = ∑ i : ιSet, algebraMap (RatFunc ℚ) F (b.repr gπ i) * b i := by
        simpa [Algebra.smul_def] using (b.sum_repr gπ).symm
      have h2 : gπ - ∑ i : ιSet, algebraMap (RatFunc ℚ) F (c_i i) * b i ∈ v.1 := by
        rw [hg_exp, ← Finset.sum_sub_distrib]
        refine v.1.sum_mem fun i _ => ?_
        rw [← sub_mul, ← map_sub, hdiff_i i]
        exact v.1.mul_mem (mem_rat_div_of_not_dvd v hX π.2.2 hπv _ _ (hq_ndvd i))
          (he_mem_fin v i hX)
      simpa [sub_eq_add_neg, add_assoc] using v.1.add_mem h1 h2
    · intro q hqne v hX hqv
      refine v.1.sum_mem fun i _ => ?_
      have hndvd : ¬ q.1 ∣ π.1 ^ M_i i := fun hdvd =>
        hqne (hmono_eq (q.2.2.prime.dvd_of_dvd_pow hdvd))
      have hc_mem : algebraMap (RatFunc ℚ) F (c_i i) ∈ v.1 := by
        dsimp only [c_i]
        rw [← map_pow]
        exact mem_rat_div_of_not_dvd v hX q.2.2 hqv _ _ hndvd
      exact v.1.mul_mem hc_mem (he_mem_fin v i hX)
  choose cπ hcπ_self hcπ_other using hcπ_exists
  let c₁ : F := ∑ π ∈ Tπ, cπ π
  -- Step 7: f₁ := f - c₁ has no finite poles
  have hf₁_fin : ∀ v : VSub F, v ∉ S_inf → f v - c₁ ∈ v.1 := by
    intro v hv
    have hX : xF ∈ v.1 := by simpa [S_inf] using hv
    obtain ⟨π, hπv⟩ := exists_monic_irreducible_of_X_mem v hX
    have huniq_q : ∀ q ∈ Tπ, q ≠ π → cπ q ∈ v.1 := fun q _ hne =>
      hcπ_other q π hne.symm v hX hπv
    by_cases hmem : π ∈ Tπ
    · have hsum_split : c₁ = cπ π + ∑ q ∈ Tπ.erase π, cπ q :=
        (Finset.add_sum_erase Tπ cπ hmem).symm
      rw [hsum_split, show f v - (cπ π + ∑ q ∈ Tπ.erase π, cπ q) =
          (f v - cπ π) - ∑ q ∈ Tπ.erase π, cπ q by ring]
      exact v.1.sub_mem (hcπ_self π v hX hπv)
        (v.1.sum_mem fun q hq => huniq_q q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq))
    · have hfv : f v ∈ v.1 := by
        by_contra hni
        exact hmem (hP_poles_fin.mem_toFinset.mpr ⟨v, hni, hv, hπv⟩)
      exact v.1.sub_mem hfv
        (v.1.sum_mem fun q hq => huniq_q q hq (fun heq => hmem (heq ▸ hq)))
  -- Step 8: kill poles of f₁ at S_inf using c₂ = ∑ p_i * b i, leaving a remainder in W₀
  obtain ⟨g_inf, hg_inf⟩ := hSinf_crt (fun v => f v - c₁)
  have hsplit : ∀ i : ιSet, ∃ (p : ℚ[X]) (s : Fin N₀ → ℚ) (num den : ℚ[X]),
      den ≠ 0 ∧ num.natDegree ≤ den.natDegree ∧
      b.repr g_inf i = algebraMap ℚ[X] (RatFunc ℚ) p +
        (∑ k : Fin N₀, algebraMap ℚ (RatFunc ℚ) (s k) *
          (RatFunc.X : RatFunc ℚ) ^ (k : ℕ) * ((RatFunc.X : RatFunc ℚ) ^ N₀)⁻¹) +
        (algebraMap ℚ[X] (RatFunc ℚ) num / algebraMap ℚ[X] (RatFunc ℚ) den) *
          ((RatFunc.X : RatFunc ℚ) ^ N₀)⁻¹ := fun i =>
    split_at_inf N₀ (b.repr g_inf i)
  choose p_i s_i num_i den_i hden_ne hdeg_i hsplit_i using hsplit
  let c₂ : F := ∑ i : ιSet, algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) (p_i i)) * b i
  let w : ASub F := ∑ i : ιSet, ∑ k : Fin N₀, s_i i k • gen (i, k)
  have hw_mem : w ∈ W₀ :=
    W₀.sum_mem fun i _ => W₀.sum_mem fun k _ =>
      W₀.smul_mem _ (Submodule.subset_span (Set.mem_range_self (i, k)))
  have hw_val_eq : ∀ v : VSub F,
      w.1 v = ∑ i : ιSet, ∑ k : Fin N₀,
        if v ∈ S_inf then algebraMap ℚ F (s_i i k) * (xF ^ (k : ℕ) * (xF ^ N₀)⁻¹ * b i) else 0 := by
    intro v
    have hcoe : (w : VSub F → F) =
        ∑ i : ιSet, ∑ k : Fin N₀, s_i i k • (gen (i, k)).1 := by
      dsimp only [w]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun k _ => rfl
    rw [hcoe, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    change s_i i k • (if v ∈ S_inf then xF ^ (k : ℕ) * (xF ^ N₀)⁻¹ * b i else 0) = _
    by_cases hv : v ∈ S_inf
    · rw [ite_eq_left hv, ite_eq_left hv, Algebra.smul_def]
    · rw [ite_eq_right hv, ite_eq_right hv]; simp [Algebra.smul_def]
  refine ⟨⟨w, hw_mem⟩, ?_⟩
  change Submodule.Quotient.mk (p := (BSub F).comap (ASub F).subtype) w =
    Submodule.Quotient.mk (p := (BSub F).comap (ASub F).subtype) ⟨f, hf⟩
  rw [Submodule.Quotient.eq]
  change (w - ⟨f, hf⟩ : ASub F).1 ∈ BSub F
  rw [mem_BSub_iff]
  refine ⟨-(c₁ + c₂), fun v => ?_⟩
  have hval_sub : ((w - ⟨f, hf⟩ : ASub F).1 v) - (-(c₁ + c₂)) =
      -((f v - c₁) - c₂ - w.1 v) := by
    change w.1 v - f v - (-(c₁ + c₂)) = -((f v - c₁) - c₂ - w.1 v); ring
  rw [hval_sub]
  refine v.1.neg_mem ?_
  by_cases hv : v ∈ S_inf
  · have hw_val : w.1 v = ∑ i : ιSet, ∑ k : Fin N₀,
        algebraMap ℚ F (s_i i k) * (xF ^ (k : ℕ) * (xF ^ N₀)⁻¹ * b i) := by
      rw [hw_val_eq v]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ite_eq_left hv
    have hg_exp : g_inf = ∑ i : ιSet, algebraMap (RatFunc ℚ) F (b.repr g_inf i) * b i := by
      simpa [Algebra.smul_def] using (b.sum_repr g_inf).symm
    have hrem_eq : g_inf - c₂ - w.1 v = ∑ i : ιSet,
        algebraMap (RatFunc ℚ) F
          (algebraMap ℚ[X] (RatFunc ℚ) (num_i i) / algebraMap ℚ[X] (RatFunc ℚ) (den_i i)) *
          ((xF ^ N₀)⁻¹ * b i) := by
      rw [hg_exp, hw_val]
      dsimp only [c₂]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsplit_i i]
      simp only [map_add, map_sum, map_mul, map_inv₀, map_pow, add_mul, Finset.sum_mul]
      have hsum_eq : ∑ k : Fin N₀,
          algebraMap (RatFunc ℚ) F (algebraMap ℚ (RatFunc ℚ) (s_i i k)) *
            xF ^ (k : ℕ) * (xF ^ N₀)⁻¹ * b i =
          ∑ k : Fin N₀, algebraMap ℚ F (s_i i k) * (xF ^ (k : ℕ) * (xF ^ N₀)⁻¹ * b i) :=
        Finset.sum_congr rfl fun k _ => by
          rw [← IsScalarTower.algebraMap_apply ℚ (RatFunc ℚ) F]; ring
      rw [hsum_eq]
      ring
    have h1 : (f v - c₁) - g_inf ∈ v.1 := hg_inf v hv
    have h2 : g_inf - c₂ - w.1 v ∈ v.1 := by
      rw [hrem_eq]
      refine v.1.sum_mem fun i _ => v.1.mul_mem ?_ (hN₀ v hv i)
      exact mem_rat_div_of_X_not_mem v hv (hden_ne i) (hdeg_i i)
    have hcomb : ((f v - c₁) - g_inf) + (g_inf - c₂ - w.1 v) = (f v - c₁) - c₂ - w.1 v := by ring
    rw [← hcomb]
    exact v.1.add_mem h1 h2
  · have hX : xF ∈ v.1 := by simpa [S_inf] using hv
    have hw_val : w.1 v = 0 := by
      rw [hw_val_eq v]
      simp only [ite_eq_right hv, Finset.sum_const_zero]
    rw [hw_val, sub_zero]
    have hc₂_mem : c₂ ∈ v.1 :=
      v.1.sum_mem fun i _ => v.1.mul_mem (mem_poly_of_X_mem v hX (p_i i)) (he_mem_fin v i hX)
    exact v.1.sub_mem (hf₁_fin v hv) hc₂_mem

end Conjectures.CenterManuscripts.PlacePrincipalPartsFiniteAux

theorem Conjectures.CenterManuscripts.PlacePrincipalPartsFinite : (by
  classical
  exact let V := fun (F : Type) [Field F] [Algebra ℚ F] => {v : Subalgebra ℚ F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (F : Type) [Field F] [Algebra ℚ F] => {v : V F | Nonempty (↥v.1 →ₐ[ℚ] ℚ)}; let genus := fun (F : Type) [Field F] [Algebra ℚ F] => let A := Submodule.span ℚ {f : V F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span ℚ {f : V F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank ℚ (A ⧸ B.comap A.subtype); ∀ (F : Type) [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F] [IsScalarTower ℚ (RatFunc ℚ) F] [FiniteDimensional (RatFunc ℚ) F], let A := Submodule.span ℚ {f : V F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span ℚ {f : V F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; FiniteDimensional ℚ (A ⧸ B.comap A.subtype)) := by
  dsimp only
  intro F _ _ _ _ _
  exact Conjectures.CenterManuscripts.PlacePrincipalPartsFiniteAux.placePrincipalPartsFinite_aux F
