import Mathlib

-- 59069df5ee / PlaneHighDecision.FinitePlaces
section



namespace Conjectures.CenterManuscripts.PlaneHighAux

open IsDedekindDomain

variable (A : Type*) [CommRing A] {M : Type*} [Field M] [Algebra A M]

def clearIdeal (x : M) : Ideal A :=
  { add_mem' := by
      rintro d e ⟨m, hm⟩ ⟨n, hn⟩
      exact ⟨m + n, by rw [map_add, mul_add, hm, hn, map_add]⟩
    carrier := {d | ∃ n : A, x * algebraMap A M d = algebraMap A M n}
    zero_mem' := ⟨0, by simp⟩
    smul_mem' := by
      rintro a d ⟨m, hm⟩
      exact ⟨a * m, by rw [smul_eq_mul, map_mul, mul_left_comm, hm, map_mul]⟩ }

variable [IsDedekindDomain A] [IsFractionRing A M]

theorem clearIdeal_sup (hA : ¬IsField A) (x : M) :
    clearIdeal A x ⊔ clearIdeal A x⁻¹ = ⊤ := by
  by_contra hne
  obtain ⟨v, hv⟩ := (HeightOneSpectrum.ideal_ne_top_iff_exists hA _).mp hne
  obtain ⟨n, d, he | he⟩ := v.exists_primeCompl_mul_eq_or_mul_eq x
  · exact d.prop (hv ((show clearIdeal A x ≤ clearIdeal A x ⊔ clearIdeal A x⁻¹ from le_sup_left) ⟨n, he⟩))
  · by_cases hx : x = 0
    · exact d.prop (hv ((show clearIdeal A x ≤ clearIdeal A x ⊔ clearIdeal A x⁻¹ from le_sup_left) ⟨0, by simp [hx]⟩))
    · have hd : d.val ∈ clearIdeal A x⁻¹ :=
        ⟨n, by rw [← he, inv_mul_cancel_left₀ hx]⟩
      exact d.prop (hv ((show clearIdeal A x⁻¹ ≤ clearIdeal A x ⊔ clearIdeal A x⁻¹ from
        le_sup_right) hd))

theorem clear_pair (hA : ¬IsField A) (x : M) :
    ∃ c d a b : A, c + d = 1 ∧
      x * algebraMap A M c = algebraMap A M a ∧
      x⁻¹ * algebraMap A M d = algebraMap A M b := by
  have h : (1 : A) ∈ clearIdeal A x ⊔ clearIdeal A x⁻¹ := by
    rw [clearIdeal_sup A hA]
    exact Submodule.mem_top
  obtain ⟨c, ⟨a, ha⟩, d, ⟨b, hb⟩, he⟩ := Submodule.mem_sup.mp h
  exact ⟨c, d, a, b, he, ha, hb⟩

def finiteRegular (t z : M) : Prop :=
  ∀ V : ValuationSubring M, (∀ a : A, algebraMap A M a ∈ V) → t ∈ V → z ∈ V

theorem split_finite (hA : ¬IsField A) {t z : M} (ht : t ≠ 0) (n : ℕ)
    (h₀ : finiteRegular A t (t ^ n * z))
    (h₁ : finiteRegular A t⁻¹ ((t ^ n)⁻¹ * z)) :
    ∃ a b : M, finiteRegular A t a ∧ finiteRegular A t⁻¹ b ∧ z = a + b := by
  obtain ⟨c, d, r, s, hcd, hc, hd⟩ := clear_pair A hA (t ^ n)
  have hn := pow_ne_zero n ht
  refine ⟨algebraMap A M d * z, algebraMap A M c * z, ?_, ?_, ?_⟩
  · intro V hV htV
    have he : algebraMap A M d * z = algebraMap A M s * (t ^ n * z) := by
      rw [← hd, ← mul_assoc, mul_right_comm (t ^ n)⁻¹ _ (t ^ n), inv_mul_cancel₀ hn, one_mul]
    rw [he]
    exact V.mul_mem _ _ (hV s) (h₀ V hV htV)
  · intro V hV htV
    have he : algebraMap A M c * z = algebraMap A M r * ((t ^ n)⁻¹ * z) := by
      rw [← hc, ← mul_assoc, mul_right_comm (t ^ n) _ (t ^ n)⁻¹, mul_inv_cancel₀ hn, one_mul]
    rw [he]
    exact V.mul_mem _ _ (hV r) (h₁ V hV htV)
  · rw [← add_mul, add_comm, ← map_add, hcd, map_one, one_mul]

end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.Infinity
section







namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

structure CubicData (K M : Type*) [Field K] [Field M] [Algebra K M] where
  u : M
  w : M
  f : K[X]
  deg : f.natDegree = 3
  eqn : w ^ 2 = aeval u f
  tr : Transcendental K u
  repr : ∀ z : M, ∃ p q d : K[X], d ≠ 0 ∧
    z = (aeval u p + aeval u q * w) / aeval u d

namespace CubicData

variable (C : CubicData K M)

def overInfinity (V : ValuationSubring M) : Prop :=
  (∀ k : K, algebraMap K M k ∈ V) ∧ C.u ∉ V

theorem pow_value (V : ValuationSubring M) (h : C.overInfinity V)
    {p : K[X]} (hp : p ≠ 0) :
    V.valuation (aeval C.u p) = V.valuation C.u ^ p.natDegree := by
  have : V.valuation.IsTrivialOn K := .of_le_one _ fun k =>
    (V.valuation_le_one_iff _).mpr (h.1 k)
  exact valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _
    (lt_of_not_ge fun he => h.2 ((V.valuation_le_one_iff _).mp he)) hp

theorem w_value (V : ValuationSubring M) (h : C.overInfinity V) :
    V.valuation C.w ^ 2 = V.valuation C.u ^ 3 := by
  have hf : C.f ≠ 0 := by
    intro he
    have := C.deg
    simp [he] at this
  rw [← map_pow, C.eqn, C.pow_value V h hf, C.deg]

theorem mem_criterion (V : ValuationSubring M) (h : C.overInfinity V)
    (p q d : K[X]) (hd : d ≠ 0) :
    (aeval C.u p + aeval C.u q * C.w) / aeval C.u d ∈ V ↔
      (p = 0 ∨ p.natDegree ≤ d.natDegree) ∧
      (q = 0 ∨ 2 * q.natDegree + 3 ≤ 2 * d.natDegree) := by
  have hu : 1 < V.valuation C.u :=
    lt_of_not_ge fun he => h.2 ((V.valuation_le_one_iff _).mp he)
  have hu0 := zero_lt_one.trans hu
  have hs : V.valuation (aeval C.u p + aeval C.u q * C.w) =
      max (V.valuation (aeval C.u p)) (V.valuation (aeval C.u q * C.w)) := by
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    apply Valuation.map_add_of_distinct_val
    intro he
    have he' := congrArg (fun a => a ^ 2) he
    rw [C.pow_value V h hp, map_mul, C.pow_value V h hq, mul_pow, C.w_value V h,
      ← pow_mul, ← pow_mul, ← pow_add] at he'
    have := (pow_right_strictMono₀ hu).injective he'
    omega
  rw [← V.valuation_le_one_iff, map_div₀, hs, C.pow_value V h hd,
    div_le_one₀ (pow_pos hu0 _), max_le_iff]
  apply and_congr
  · by_cases hp : p = 0
    · simp [hp]
    rw [C.pow_value V h hp, pow_le_pow_iff_right₀ hu, or_iff_right hp]
  · by_cases hq : q = 0
    · simp [hq]
    rw [or_iff_right hq, ← pow_le_pow_iff_left₀ zero_le zero_le (show 2 ≠ 0 by decide),
      map_mul, C.pow_value V h hq, mul_pow, C.w_value V h, ← pow_mul, ← pow_mul,
      ← pow_add, pow_le_pow_iff_right₀ hu]
    omega

theorem uniform_side (t : M) :
    (∀ V, C.overInfinity V → t ∈ V) ∨ (∀ V, C.overInfinity V → t⁻¹ ∈ V) := by
  obtain ⟨p, q, d, hd, rfl⟩ := C.repr t
  by_cases ha : (p = 0 ∨ p.natDegree ≤ d.natDegree) ∧
      (q = 0 ∨ 2 * q.natDegree + 3 ≤ 2 * d.natDegree)
  · exact Or.inl fun V hv => (C.mem_criterion V hv p q d hd).mpr ha
  · exact Or.inr fun V hv => (V.mem_or_inv_mem _).resolve_left
      (fun hm => ha ((C.mem_criterion V hv p q d hd).mp hm))

theorem remove_poles (z : M) :
    ∃ (a b : K[X]) (c : K) (r : M),
      z = aeval C.u a + aeval C.u b * C.w + c • (C.w / C.u) + r ∧
      ∀ V, C.overInfinity V → r ∈ V := by
  obtain ⟨p, q, d, hd, rfl⟩ := C.repr z
  let l := (X * q) / d
  let r := p % d
  let s := (X * q) % d
  have hud : C.u ≠ 0 := C.tr.ne_zero
  have hdd : aeval C.u d ≠ 0 := fun he => C.tr ⟨d, hd, he⟩
  refine ⟨p / d, l.divX, l.coeff 0,
    (aeval C.u (X * r) + aeval C.u s * C.w) / aeval C.u (X * d), ?_, ?_⟩
  · have hp : aeval C.u d * aeval C.u (p / d) + aeval C.u r = aeval C.u p := by
      rw [← map_mul, ← map_add, show d * (p / d) + r = p from EuclideanDomain.div_add_mod p d]
    have hq : aeval C.u d *
        (C.u * aeval C.u l.divX + algebraMap K M (l.coeff 0)) + aeval C.u s =
        C.u * aeval C.u q := by
      have he : d * (X * l.divX + Polynomial.C (l.coeff 0)) + s = X * q := by
        rw [X_mul_divX_add]
        exact EuclideanDomain.div_add_mod (X * q) d
      simpa only [map_mul, map_add, aeval_X, aeval_C] using congrArg (aeval C.u) he
    rw [map_mul, map_mul, aeval_X, Algebra.smul_def, ← hp,
      show aeval C.u s = C.u * aeval C.u q - aeval C.u d *
        (C.u * aeval C.u l.divX + algebraMap K M (l.coeff 0)) from
        eq_sub_of_add_eq' hq]
    field_simp
    ring
  · intro V hv
    apply (C.mem_criterion V hv _ _ _ (mul_ne_zero X_ne_zero hd)).mpr
    rw [natDegree_mul X_ne_zero hd, natDegree_X]
    constructor
    · by_cases hr : r = 0
      · exact Or.inl (by rw [hr, mul_zero])
      · have hl : r.natDegree < d.natDegree := natDegree_lt_natDegree hr (degree_mod_lt p hd)
        right
        rw [natDegree_mul X_ne_zero hr, natDegree_X]
        omega
    · by_cases hs : s = 0
      · exact Or.inl hs
      · have hl : s.natDegree < d.natDegree :=
          natDegree_lt_natDegree hs (degree_mod_lt (X * q) hd)
        right
        omega

end CubicData
end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.Trace
section



namespace Conjectures.CenterManuscripts.PlaneHighAux

variable (R S : Type*) [CommRing R] [CommRing S]
variable {F : Type*} [Field F] [Algebra R F] [Algebra S F]

def decomposes (z : F) : Prop :=
  ∃ a b : F, IsIntegral R a ∧ IsIntegral S b ∧ z = a + b

def independentClasses (K : Type*) [Field K] [Algebra K F] (z w : F) : Prop :=
  ∀ c d : K, decomposes R S (c • z + d • w) → c = 0 ∧ d = 0

variable {M : Type*} [Field M] [Algebra F M]
variable [Algebra R M] [Algebra S M] [IsScalarTower R F M] [IsScalarTower S F M]

theorem decomposes_map {z : F} (h : decomposes R S z) :
    decomposes R S (algebraMap F M z) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ⟨_, _, ha.algebraMap, hb.algebraMap, map_add _ _ _⟩

variable [FiniteDimensional F M]

theorem decomposes_trace {z : M} (h : decomposes R S z) :
    decomposes R S (Algebra.trace F M z) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ⟨_, _, Algebra.isIntegral_trace ha, Algebra.isIntegral_trace hb, map_add _ _ _⟩

variable (K : Type*) [Field K] [CharZero K] [Algebra K F] [Algebra K M] [IsScalarTower K F M]

theorem independentClasses_map {z w : F} (h : independentClasses R S K z w) :
    independentClasses R S K (algebraMap F M z) (algebraMap F M w) := by
  intro c d hcd
  have hm : decomposes R S (algebraMap F M (c • z + d • w)) := by
    let f := IsScalarTower.toAlgHom K F M
    change decomposes R S (f (c • z + d • w))
    rw [map_add, map_smul, map_smul]
    exact hcd
  have ht := decomposes_trace R S (F := F) hm
  rw [Algebra.trace_algebraMap, smul_add, ← smul_assoc, ← smul_assoc,
    nsmul_eq_mul, nsmul_eq_mul] at ht
  have hn : (Module.finrank F M : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  obtain ⟨hc, hd⟩ := h _ _ ht
  exact ⟨(mul_eq_zero.mp hc).resolve_left hn, (mul_eq_zero.mp hd).resolve_left hn⟩

end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.Patching
section




namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial

variable (K : Type*) [Field K] {M : Type*} [Field M] [Algebra K M]

def chart (t : M) : Subring M :=
  Subring.closure (insert t (Set.range (algebraMap K M)))

def regular (t z : M) : Prop :=
  ∀ V : ValuationSubring M, (∀ k : K, algebraMap K M k ∈ V) → t ∈ V → z ∈ V

theorem regular_iff (t z : M) : regular K t z ↔ IsIntegral (chart K t) z := by
  change regular K t z ↔ z ∈ (integralClosure
    (Subring.closure (insert t (Set.range (algebraMap K M)))) M).toSubring
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
  constructor
  · intro h V
    exact h V.val (fun k => V.prop (Set.mem_insert_of_mem _ ⟨k, rfl⟩))
      (V.prop (Set.mem_insert _ _))
  · intro h V hK ht
    refine h ⟨V, ?_⟩
    rintro x (rfl | ⟨k, rfl⟩)
    · exact ht
    · exact hK k

def overlap (t z : M) : Prop :=
  ∃ n : ℕ, regular K t (t ^ n * z) ∧ regular K t⁻¹ ((t ^ n)⁻¹ * z)

variable {K}

theorem cancel_pair (c d : K) :
    ∃ i j : K, (i ≠ 0 ∨ j ≠ 0) ∧ i * c + j * d = 0 := by
  by_cases hc : c = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hc]⟩
  · exact ⟨d, -c, Or.inr (neg_ne_zero.mpr hc), by ring⟩

theorem combo_mem {V : ValuationSubring M} (hK : ∀ k : K, algebraMap K M k ∈ V)
    (i j : K) {a b : M} (ha : a ∈ V) (hb : b ∈ V) : i • a + j • b ∈ V := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact V.add_mem _ _ (V.mul_mem _ _ (hK _) ha) (V.mul_mem _ _ (hK _) hb)

namespace CubicData

variable (C : CubicData K M)

abbrev integers := integralClosure (chart K C.u) M

def finiteAt (t z : M) : Prop :=
  ∀ V : ValuationSubring M, (∀ k : K, algebraMap K M k ∈ V) → C.u ∈ V → t ∈ V → z ∈ V

theorem global_poly (V : ValuationSubring M) (hK : ∀ k : K, algebraMap K M k ∈ V)
    (hu : C.u ∈ V) (p : K[X]) : aeval C.u p ∈ V := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact V.add_mem _ _ hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
    exact V.mul_mem _ _ (hK a) (V.toSubring.pow_mem hu n)

theorem global_w (V : ValuationSubring M) (hK : ∀ k : K, algebraMap K M k ∈ V)
    (hu : C.u ∈ V) : C.w ∈ V := by
  have hw := C.global_poly V hK hu C.f
  rw [← C.eqn, ← V.valuation_le_one_iff, map_pow] at hw
  rw [← V.valuation_le_one_iff]
  exact le_of_pow_le_pow_left₀ (show 2 ≠ 0 by decide) zero_le (by simpa using hw)

section Local

variable [IsDedekindDomain C.integers] [IsFractionRing C.integers M]

theorem finite_split (hA : ¬IsField C.integers) {t z : M} (ht : t ≠ 0)
    (hz : overlap K t z) :
    ∃ a b : M, C.finiteAt t a ∧ C.finiteAt t⁻¹ b ∧ z = a + b := by
  obtain ⟨n, h₀, h₁⟩ := hz
  have hsub (k : K) : algebraMap K M k ∈ C.integers :=
    (regular_iff K _ _).mp fun _ hK _ => hK k
  have lift (s w : M) (hw : regular K s w) : finiteRegular C.integers s w :=
    fun V hV hs => hw V (fun k => hV ⟨_, hsub k⟩) hs
  have lower (s w : M) (hw : finiteRegular C.integers s w) : C.finiteAt s w :=
    fun V hK hu hs => hw V (fun a => (regular_iff K _ _).mpr a.prop V hK hu) hs
  obtain ⟨a, b, ha, hb, he⟩ := split_finite C.integers hA ht n (lift _ _ h₀) (lift _ _ h₁)
  exact ⟨a, b, lower _ _ ha, lower _ _ hb, he⟩

end Local

theorem patch_one {x y z : M}
    (hs : ∃ a b : M, C.finiteAt x a ∧ C.finiteAt y b ∧ z = a + b) :
    ∃ (a b : M) (c : K), z = a + b ∧ C.finiteAt x a ∧ C.finiteAt y b ∧
      ∀ V, C.overInfinity V → a - c • (C.w / C.u) ∈ V := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hs
  obtain ⟨p, q, c, r, he, hr⟩ := C.remove_poles a
  let m := aeval C.u p + aeval C.u q * C.w
  have hm (V : ValuationSubring M) (hK : ∀ k : K, algebraMap K M k ∈ V)
      (hu : C.u ∈ V) : m ∈ V :=
    V.add_mem _ _ (C.global_poly V hK hu p)
      (V.mul_mem _ _ (C.global_poly V hK hu q) (C.global_w V hK hu))
  refine ⟨a - m, b + m, c, by ring, ?_, ?_, ?_⟩
  · intro V hK hu hx
    exact V.toSubring.sub_mem (ha V hK hu hx) (hm V hK hu)
  · intro V hK hu hy
    exact V.add_mem _ _ (hb V hK hu hy) (hm V hK hu)
  · intro V hv
    change a = m + c • (C.w / C.u) + r at he
    rw [he, show m + c • (C.w / C.u) + r - m - c • (C.w / C.u) = r by abel]
    exact hr V hv

theorem patch_pair {x y z w : M}
    (hz : ∀ V, C.overInfinity V → y ∈ V → z ∈ V)
    (hw : ∀ V, C.overInfinity V → y ∈ V → w ∈ V)
    (hs : ∃ a b : M, C.finiteAt x a ∧ C.finiteAt y b ∧ z = a + b)
    (ht : ∃ a b : M, C.finiteAt x a ∧ C.finiteAt y b ∧ w = a + b) :
    ∃ i j : K, (i ≠ 0 ∨ j ≠ 0) ∧
      decomposes (chart K x) (chart K y) (i • z + j • w) := by
  obtain ⟨a, b, c, he, ha, hb, hc⟩ := C.patch_one hs
  obtain ⟨f, g, d, he', hf, hg, hd⟩ := C.patch_one ht
  obtain ⟨i, j, hij, hcd⟩ := cancel_pair c d
  have hinf (V : ValuationSubring M) (hv : C.overInfinity V) :
      i • a + j • f ∈ V := by
    have hr := combo_mem hv.1 i j (hc V hv) (hd V hv)
    rw [smul_sub, smul_sub, smul_smul, smul_smul, sub_add_sub_comm,
      ← add_smul, hcd, zero_smul, sub_zero] at hr
    exact hr
  refine ⟨i, j, hij, i • a + j • f, i • b + j • g, (regular_iff K _ _).mp ?_,
    (regular_iff K _ _).mp ?_, ?_⟩
  · intro V hK hx
    by_cases hu : C.u ∈ V
    · exact combo_mem hK i j (ha V hK hu hx) (hf V hK hu hx)
    · exact hinf V ⟨hK, hu⟩
  · intro V hK hy
    by_cases hu : C.u ∈ V
    · exact combo_mem hK i j (hb V hK hu hy) (hg V hK hu hy)
    · have hv : C.overInfinity V := ⟨hK, hu⟩
      have hr := combo_mem hK i j (hz V hv hy) (hw V hv hy)
      rw [he, he', smul_add, smul_add, add_add_add_comm] at hr
      have hh := V.toSubring.sub_mem hr (hinf V hv)
      rw [add_sub_cancel_left] at hh
      exact hh
  · rw [he, he', smul_add, smul_add, add_add_add_comm]

theorem unit_regular {t z : M} (hz : overlap K t z) (V : ValuationSubring M)
    (hK : ∀ k : K, algebraMap K M k ∈ V) (ht : t ∈ V) (hi : t⁻¹ ∈ V) (hne : t ≠ 0) :
    z ∈ V := by
  obtain ⟨n, h, _⟩ := hz
  have hh := V.mul_mem _ _ (V.toSubring.pow_mem hi n) (h V hK ht)
  rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero n hne)] at hh
  exact hh

variable [IsDedekindDomain C.integers] [IsFractionRing C.integers M]

theorem no_pair (hA : ¬IsField C.integers) {t z w : M} (ht : t ≠ 0)
    (hz : overlap K t z) (hw : overlap K t w) :
    ¬ independentClasses (chart K t) (chart K t⁻¹) K z w := by
  intro h
  have hs := C.finite_split hA ht hz
  have hr := C.finite_split hA ht hw
  rcases C.uniform_side t with hu | hu
  · obtain ⟨i, j, hij, hd⟩ := C.patch_pair
      (fun V hv hy => unit_regular hz V hv.1 (hu V hv) hy ht)
      (fun V hv hy => unit_regular hw V hv.1 (hu V hv) hy ht) hs hr
    exact hij.elim (fun hi => hi (h i j hd).1) (fun hj => hj (h i j hd).2)
  · have swap (v : M) (hh : ∃ a b : M, C.finiteAt t a ∧ C.finiteAt t⁻¹ b ∧ v = a + b) :
        ∃ a b : M, C.finiteAt t⁻¹ a ∧ C.finiteAt t b ∧ v = a + b := by
      obtain ⟨a, b, ha, hb, he⟩ := hh
      exact ⟨b, a, hb, ha, he.trans (add_comm _ _)⟩
    obtain ⟨i, j, hij, a, b, ha, hb, he⟩ := C.patch_pair
      (fun V hv hy => unit_regular hz V hv.1 hy (hu V hv) ht)
      (fun V hv hy => unit_regular hw V hv.1 hy (hu V hv) ht) (swap _ hs) (swap _ hr)
    have hh := h i j ⟨b, a, hb, ha, he.trans (add_comm _ _)⟩
    exact hij.elim (fun hi => hi hh.1) (fun hj => hj hh.2)

end CubicData
end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.Cubic
section






namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

theorem chart_eval (u : M) (p : K[X]) : aeval u p ∈ chart K u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (chart K u).add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
    exact (chart K u).mul_mem (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨a, rfl⟩))
      ((chart K u).pow_mem (Subring.subset_closure (Set.mem_insert _ _)) _)

noncomputable def chartEquiv (u : M) (hu : Transcendental K u) : K[X] ≃+* chart K u := by
  let g := (aeval (R := K) u).toRingHom
  let h : K[X] →+* chart K u := g.codRestrict (chart K u) (chart_eval u)
  apply RingEquiv.ofBijective h
  constructor
  · intro p q he
    exact (transcendental_iff_injective.mp hu) (congrArg Subtype.val he)
  · have hr : chart K u ≤ g.range := by
      apply Subring.closure_le.mpr
      rintro x (rfl | ⟨k, rfl⟩)
      · exact ⟨X, aeval_X _⟩
      · exact ⟨C k, aeval_C _ _⟩
    intro a
    obtain ⟨p, hp⟩ := hr a.prop
    exact ⟨p, Subtype.ext hp⟩

namespace CubicData

variable (C : CubicData K M)

theorem finite_over (D : Type*) [Field D] [Algebra D M]
    (hd : ∀ p : K[X], ∃ a : D, algebraMap D M a = aeval C.u p) :
    FiniteDimensional D M := by
  let f : D × D →ₗ[D] M :=
    { toFun := fun x => x.1 • (1 : M) + x.2 • C.w
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        exact add_add_add_comm _ _ _ _
      map_smul' := by
        intro a x
        simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_assoc, RingHom.id_apply] }
  apply FiniteDimensional.of_surjective f
  intro z
  obtain ⟨p, q, d, h, he⟩ := C.repr z
  obtain ⟨a, ha⟩ := hd p
  obtain ⟨b, hb⟩ := hd q
  obtain ⟨e, hv⟩ := hd d
  refine ⟨(a / e, b / e), ?_⟩
  change (a / e) • (1 : M) + (b / e) • C.w = z
  rw [Algebra.smul_def, Algebra.smul_def, map_div₀, map_div₀, ha, hb, hv, he]
  ring

theorem notField : ¬IsField C.integers := by
  let A := chart K C.u
  have hf : Function.Injective (algebraMap A C.integers) := by
    intro a b hab
    exact Subtype.ext (congrArg (fun x : C.integers => (x : M)) hab)
  intro h
  have hn := isField_of_isIntegral_of_isField hf h
  exact Polynomial.not_isField K ((chartEquiv _ C.tr).toMulEquiv.isField_congr.mpr hn)

include C in
theorem obstruction [CharZero M] {t z w : M} (ht : t ≠ 0)
    (hz : overlap K t z) (hw : overlap K t w) :
    ¬ independentClasses (chart K t) (chart K t⁻¹) K z w := by
  let A := chart K C.u
  let D := FractionRing A
  have hi : Function.Injective (algebraMap A M) := Subtype.val_injective
  let g : D →+* M := IsFractionRing.lift hi
  let : Algebra D M := g.toAlgebra
  have : IsScalarTower A D M := IsScalarTower.of_algebraMap_eq fun a =>
    (IsFractionRing.lift_algebraMap hi a).symm
  have : IsPrincipalIdealRing A :=
    IsPrincipalIdealRing.of_surjective (chartEquiv _ C.tr) (chartEquiv _ C.tr).surjective
  have : FiniteDimensional D M := C.finite_over D fun p =>
    ⟨algebraMap A D ⟨_, chart_eval C.u p⟩, IsFractionRing.lift_algebraMap hi _⟩
  have : IsFractionRing C.integers M := integralClosure.isFractionRing_of_finite_extension D M
  have : IsDedekindDomain C.integers := integralClosure.isDedekindDomain A D M
  exact C.no_pair C.notField ht hz hw

end CubicData
end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.Weierstrass
section





namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate nonZeroDivisors

noncomputable section

variable {K : Type*} [Field K] (E : Affine K)

def embedP : K[X] →ₐ[K] E.FunctionField :=
  (IsScalarTower.toAlgHom K E.CoordinateRing E.FunctionField).comp
    (IsScalarTower.toAlgHom K K[X] E.CoordinateRing)

def U : E.FunctionField := embedP E X

def V : E.FunctionField :=
  algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.mk E Y)

theorem evalU : aeval (R := K) (U E) = embedP E := by
  ext
  exact aeval_X _

theorem trU : Transcendental K (U E) := by
  rw [transcendental_iff_injective, evalU]
  exact (IsFractionRing.injective E.CoordinateRing E.FunctionField).comp
    (FaithfulSMul.algebraMap_injective K[X] E.CoordinateRing)

theorem eval_pair (p q : K[X]) :
    algebraMap E.CoordinateRing E.FunctionField
      (p • (1 : E.CoordinateRing) + q • CoordinateRing.mk E Y) =
        aeval (U E) p + aeval (U E) q * V E := by
  rw [evalU, Algebra.smul_def, Algebra.smul_def, mul_one, map_add, map_mul]
  rfl

theorem pair_rel :
    V E ^ 2 = aeval (U E) (X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆) -
      aeval (U E) (C E.a₁ * X + C E.a₃) * V E := by
  have h := congrArg (algebraMap E.CoordinateRing E.FunctionField)
    (CoordinateRing.smul_basis_mul_Y (W' := E) 0 1)
  rw [map_mul, eval_pair, eval_pair] at h
  change (_ + _ * V E) * V E = _ at h
  simpa only [map_zero, map_one, one_mul, zero_add, zero_sub, map_neg, neg_mul,
    sub_eq_add_neg, sq] using h

theorem clear_denom (b : E.CoordinateRing) (hb : b ≠ 0) :
    ∃ d : K[X], d ≠ 0 ∧ ∃ r : E.CoordinateRing, algebraMap K[X] E.CoordinateRing d = b * r := by
  have : Module.Finite K[X] E.CoordinateRing :=
    Module.Finite.of_basis (CoordinateRing.basis E)
  refine ⟨Algebra.norm K[X] b, Algebra.norm_ne_zero_iff.mpr hb, ?_⟩
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq b
  refine ⟨CoordinateRing.mk E (C p + C q * (-(Y : K[X][Y]) - C (C E.a₁ * X + C E.a₃))), ?_⟩
  exact (CoordinateRing.coe_norm_smul_basis (W' := E) p q).trans (by
    rw [map_mul, map_add, map_mul, CoordinateRing.smul, CoordinateRing.smul, mul_one])

theorem represent (z : E.FunctionField) :
    ∃ p q d : K[X], d ≠ 0 ∧ z =
      (aeval (U E) p + aeval (U E) q * V E) / aeval (U E) d := by
  obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj E.CoordinateRing⁰ z
  obtain ⟨d, hd, r, hr⟩ := clear_denom E b (nonZeroDivisors.ne_zero b.prop)
  obtain ⟨p, q, hp⟩ := CoordinateRing.exists_smul_basis_eq (a * r)
  have hn : aeval (U E) d ≠ 0 := fun h => trU E ⟨d, hd, h⟩
  refine ⟨p, q, d, hd, (eq_div_iff hn).mpr ?_⟩
  rw [← eval_pair, hp, evalU]
  change z * algebraMap E.CoordinateRing E.FunctionField
    (algebraMap K[X] E.CoordinateRing d) = _
  rw [hr, map_mul, ← mul_assoc, he, map_mul]

def completedY := 2 * V E + aeval (U E) (C E.a₁ * X + C E.a₃)

def cubicPoly : K[X] := Cubic.toPoly ⟨4, E.b₂, 2 * E.b₄, E.b₆⟩

theorem completedY_sq : completedY E ^ 2 = aeval (U E) (cubicPoly E) := by
  have h := pair_rel E
  simp only [completedY, cubicPoly, Cubic.toPoly, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at h ⊢
  rw [add_sq, mul_pow, h]
  ring

variable [CharZero K]

def cubicModel : CubicData K E.FunctionField where
  u := U E
  w := completedY E
  f := cubicPoly E
  deg := Cubic.natDegree_of_a_ne_zero' (by norm_num)
  eqn := completedY_sq E
  tr := trU E
  repr := by
    intro z
    have : CharZero E.FunctionField := charZero_of_injective_algebraMap (algebraMap K _).injective
    obtain ⟨p, q, d, hd, he⟩ := represent E z
    refine ⟨2 * p - q * (C E.a₁ * X + C E.a₃), q, 2 * d,
      mul_ne_zero (by norm_num) hd, ?_⟩
    rw [he, map_sub, map_mul, map_mul, map_mul, map_ofNat, completedY]
    have hn : aeval (U E) d ≠ 0 := fun h => trU E ⟨d, hd, h⟩
    field_simp
    ring

theorem elliptic_obstruction {t z w : E.FunctionField} (ht : t ≠ 0)
    (hz : overlap K t z) (hw : overlap K t w) :
    ¬ independentClasses (chart K t) (chart K t⁻¹) K z w :=
  have : CharZero E.FunctionField := charZero_of_injective_algebraMap (algebraMap K _).injective
  (cubicModel E).obstruction ht hz hw

end
end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.Descent
section



namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial WeierstrassCurve IntermediateField

variable {K F M : Type*} [Field K] [Field F] [Field M] [Algebra K F] [Algebra K M]

theorem chart_image (e : F →ₐ[K] M) (t : F) :
    (chart K t).map e.toRingHom = chart K (e t) := by
  unfold chart
  rw [RingHom.map_closure, Set.image_insert_eq, ← Set.range_comp]
  have he : e.toRingHom ∘ (algebraMap K F) = algebraMap K M :=
    funext fun k => e.commutes k
  rw [he]
  rfl

theorem regular_map (e : F →ₐ[K] M) {t z : F} (hz : regular K t z) :
    regular K (e t) (e z) := by
  intro V hK ht
  exact hz (V.comap e.toRingHom) (fun k => show e (algebraMap K F k) ∈ V by
    rw [e.commutes]; exact hK k) ht

theorem overlap_map (e : F →ₐ[K] M) {t z : F} (hz : overlap K t z) :
    overlap K (e t) (e z) := by
  obtain ⟨n, h, g⟩ := hz
  refine ⟨n, ?_, ?_⟩
  · simpa only [map_mul, map_pow] using regular_map e h
  · simpa only [map_inv₀, map_mul, map_pow] using regular_map e g

section Extension

variable [Algebra F M] [IsScalarTower K F M]

theorem pull_integral (t : F) [Algebra (chart K t) M] [IsScalarTower (chart K t) F M]
    {a : M} (ha : IsIntegral (chart K (algebraMap F M t)) a) :
    IsIntegral (chart K t) a := by
  let e := IsScalarTower.toAlgHom K F M
  change IsIntegral (chart K (e t)) a at ha
  rw [← chart_image e] at ha
  let j := (chart K t).equivMapOfInjective e.toRingHom e.injective
  have he : (algebraMap (chart K t) M).comp j.symm.toRingHom =
      (RingHom.id M).comp (algebraMap ((chart K t).map e.toRingHom) M) := by
    apply RingHom.ext
    intro x
    change algebraMap (chart K t) M (j.symm x) = x.val
    rw [IsScalarTower.algebraMap_apply (chart K t) F M]
    exact congrArg Subtype.val (j.apply_symm_apply x)
  exact IsIntegral.map_of_comp_eq _ _ he ha

theorem independent_image [CharZero K] [FiniteDimensional F M] {t z w : F}
    (h : independentClasses (chart K t) (chart K t⁻¹) K z w) :
    independentClasses (chart K (algebraMap F M t)) (chart K (algebraMap F M t)⁻¹)
      K (algebraMap F M z) (algebraMap F M w) := by
  let : Algebra (chart K t) M :=
    ((algebraMap F M).comp (algebraMap (chart K t) F)).toAlgebra
  let : Algebra (chart K t⁻¹) M :=
    ((algebraMap F M).comp (algebraMap (chart K t⁻¹) F)).toAlgebra
  have : IsScalarTower (chart K t) F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (chart K t⁻¹) F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro i j hij
  obtain ⟨a, b, ha, hb, he⟩ := hij
  rw [← map_inv₀] at hb
  exact independentClasses_map (chart K t) (chart K t⁻¹) K (M := M) h i j
    ⟨a, b, pull_integral t ha, pull_integral t⁻¹ hb, he⟩

end Extension

theorem finite_image (C : CubicData K M) [Algebra F M] [IsScalarTower K F M]
    {t : F} (ht : Transcendental K t) : FiniteDimensional F M := by
  let e := IsScalarTower.toAlgHom K F M
  let g : RatFunc K →ₐ[K] M := IsFractionRing.liftAlgHom
    (transcendental_iff_injective.mp C.tr)
  let : Algebra (RatFunc K) M := g.toRingHom.toAlgebra
  have : IsScalarTower K (RatFunc K) M :=
    IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  have : FunctionField K M := C.finite_over (RatFunc K) fun p =>
    ⟨algebraMap K[X] (RatFunc K) p, IsFractionRing.lift_algebraMap
      (g := (aeval (R := K) C.u).toRingHom) (transcendental_iff_injective.mp C.tr) _⟩
  have htr : Transcendental K (e t) :=
    (transcendental_algebraMap_iff (algebraMap F M).injective).mpr ht
  let D := IntermediateField.adjoin K ({e t} : Set M)
  have hf : FiniteDimensional D M := FunctionField.finiteDimensional_of_adjoin_transcendental htr
  have hle : D ≤ e.fieldRange := IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr ⟨t, rfl⟩)
  let j := e.equivFieldRange
  let k := j.symm.toAlgHom.comp (IntermediateField.inclusion hle)
  have he : (algebraMap F M).comp k.toRingHom = algebraMap D M := by
    apply RingHom.ext
    intro a
    exact congrArg Subtype.val (j.apply_symm_apply (IntermediateField.inclusion hle a))
  have hf' : ((algebraMap F M).comp k.toRingHom).Finite := by
    rw [he]
    exact hf
  exact RingHom.finite_algebraMap.mp (RingHom.Finite.of_comp_finite hf')

theorem exclude [CharZero K] {t z w : F} (ht : Transcendental K t)
    (hz : overlap K t z) (hw : overlap K t w)
    (hi : independentClasses (chart K t) (chart K t⁻¹) K z w)
    (E : Affine K) (e : F →ₐ[K] E.FunctionField) : False := by
  let : Algebra F E.FunctionField := e.toRingHom.toAlgebra
  have : IsScalarTower K F E.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun k => (e.commutes k).symm
  have : FiniteDimensional F E.FunctionField := finite_image (cubicModel E) ht
  exact elliptic_obstruction E (show e t ≠ 0 from (map_ne_zero e).mpr ht.ne_zero)
    (overlap_map e hz) (overlap_map e hw) (independent_image (M := E.FunctionField) hi)

end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.Plane
section









namespace Conjectures.CenterManuscripts.PlaneHighAux

open MvPolynomial

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

abbrev PlaneRing (K : Type*) [Field K] := MvPolynomial (Fin 2) K

theorem maximal_over {I J : Ideal (PlaneRing K)} [I.IsPrime] [J.IsPrime]
    (hI : I ≠ ⊥) (hIJ : I < J) : J.IsMaximal := by
  obtain ⟨P, hp, hle⟩ := Ideal.exists_le_maximal J (Ideal.IsPrime.ne_top inferInstance)
  have he : J = P := by
    by_contra hn
    have hh : (3 : ℕ∞) ≤ P.height := by
      have h₁ := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hI)
      have h₂ := Ideal.height_add_one_le_of_lt_of_isPrime hIJ
      have h₃ := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle hn)
      have h : (1 : ℕ∞) ≤ I.height := le_trans (le_add_self) h₁
      have k := (add_le_add_left h 1).trans h₂
      exact (add_le_add_left k 1).trans h₃
    have hk := P.height_le_ringKrullDim_of_isPrime
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at hk
    have bad : (3 : ℕ∞) ≤ 2 := hh.trans (WithBot.coe_le_coe.mp hk)
    exact (by norm_num : ¬(3 : ℕ∞) ≤ 2) bad
  exact he.symm ▸ hp

theorem eval_kernel [IsAlgClosed K] (I : Ideal (PlaneRing K)) [I.IsPrime] (hI : I ≠ ⊥)
    (x y : M) (h : I ≤ RingHom.ker (aeval (R := K) ![x,y]))
    (hnt : ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)) :
    RingHom.ker (aeval (R := K) ![x,y]) = I := by
  by_contra he
  have : (RingHom.ker (aeval (R := K) ![x,y])).IsPrime := RingHom.ker_isPrime _
  have hm := maximal_over hI (lt_of_le_of_ne h (Ne.symm he))
  obtain ⟨v, hv⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hm
  have hc (i : Fin 2) : IsAlgebraic K (![x,y] i) := by
    have hmem : X i - C (v i) ∈ RingHom.ker (aeval (R := K) ![x,y]) := by
      rw [hv, mem_vanishingIdeal_singleton_iff]
      simp
    rw [RingHom.mem_ker, map_sub, aeval_X, aeval_C, sub_eq_zero] at hmem
    rw [hmem]
    exact isAlgebraic_algebraMap _
  exact hnt ⟨hc 0, hc 1⟩

theorem plane_embedding [IsAlgClosed K] (I : Ideal (PlaneRing K)) [I.IsPrime] (hI : I ≠ ⊥)
    (x y : M) (h : I ≤ RingHom.ker (aeval (R := K) ![x,y]))
    (hnt : ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)) :
    Nonempty (FractionRing (PlaneRing K ⧸ I) →ₐ[K] M) := by
  let g := aeval (R := K) ![x,y]
  have hv : ∀ a, a ∈ I → g a = 0 := fun a ha => h ha
  let f := Ideal.Quotient.liftₐ I g hv
  have hf : Function.Injective f :=
    (Ideal.injective_lift_iff (f := g.toRingHom) hv).mpr (eval_kernel I hI x y h hnt)
  exact ⟨IsFractionRing.liftAlgHom hf⟩

def obstructionCert (K F : Type*) [Field K] [Field F] [Algebra K F] : Prop :=
  ∃ t z w : F, Transcendental K t ∧ overlap K t z ∧ overlap K t w ∧
    independentClasses (chart K t) (chart K t⁻¹) K z w

theorem high_of_cert [IsAlgClosed K] [CharZero K] (p : MvPolynomial (Fin 2) ℤ)
    (I : Ideal (PlaneRing K)) [I.IsPrime] (hI : I ≠ ⊥)
    (he : I = Ideal.span {MvPolynomial.map (Int.castRingHom K) p})
    (hc : obstructionCert K (FractionRing (PlaneRing K ⧸ I)))
    (E : WeierstrassCurve K) (x y : E.toAffine.FunctionField)
    (hz : aeval ![x,y] p = 0) : IsAlgebraic K x ∧ IsAlgebraic K y := by
  by_contra hn
  have h : I ≤ RingHom.ker (aeval (R := K) ![x,y]) := by
    rw [he, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, aeval_eq_eval₂Hom,
      eval₂Hom_map_hom]
    rw [aeval_eq_eval₂Hom] at hz
    exact (Subsingleton.elim ((algebraMap K E.toAffine.FunctionField).comp (Int.castRingHom K))
      (algebraMap ℤ E.toAffine.FunctionField)).symm ▸ hz
  obtain ⟨e⟩ := plane_embedding I hI x y h hn
  obtain ⟨t, z, w, ht, h₁, h₂, hi⟩ := hc
  exact exclude ht h₁ h₂ hi E e

end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.ThreeParts
section


namespace Conjectures.CenterManuscripts.PlaneHighAux

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def correctable (K : Type*) [Field K] [Algebra K F] (t z : F) : Prop :=
  ∃ b : F, regular K t⁻¹ b ∧ regular K t (z - b)

theorem correctable_iff (K : Type*) [Field K] [Algebra K F] (t z : F) :
    correctable K t z ↔ decomposes (chart K t) (chart K t⁻¹) z := by
  constructor
  · rintro ⟨b, hb, ha⟩
    exact ⟨z - b, b, (regular_iff K _ _).mp ha, (regular_iff K _ _).mp hb,
      (sub_add_cancel _ _).symm⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨b, (regular_iff K _ _).mpr hb, by simpa using (regular_iff K _ _).mpr ha⟩

theorem correctable_smul {t z : F} (h : correctable K t z) (c : K) :
    correctable K t (c • z) := by
  obtain ⟨b, hb, ha⟩ := h
  refine ⟨c • b, ?_, ?_⟩
  · intro V hK ht
    rw [Algebra.smul_def]
    exact V.mul_mem _ _ (hK c) (hb V hK ht)
  · intro V hK ht
    rw [← smul_sub, Algebra.smul_def]
    exact V.mul_mem _ _ (hK c) (ha V hK ht)

theorem second_part {t z w : F} (hz : ¬correctable K t z)
    (h : ¬independentClasses (chart K t) (chart K t⁻¹) K z w) :
    ∃ c : K, correctable K t (c • z + w) := by
  by_contra hn
  apply h
  intro c d hcd
  have hs := (correctable_iff K _ _).mpr hcd
  by_cases hd : d = 0
  · refine ⟨?_, hd⟩
    by_contra hc
    have he := correctable_smul hs c⁻¹
    rw [hd, zero_smul, add_zero, inv_smul_smul₀ hc] at he
    exact hz he
  · have he := correctable_smul hs d⁻¹
    rw [smul_add, inv_smul_smul₀ hd, smul_smul] at he
    exact (hn ⟨_, he⟩).elim

theorem three_parts {t z₁ z₂ z₃ : F} (ht : Transcendental K t)
    (h₁ : overlap K t z₁) (h₂ : overlap K t z₂) (h₃ : overlap K t z₃)
    (hn : ¬obstructionCert K F) :
    correctable K t z₁ ∨
      ∃ c d : K, correctable K t (c • z₁ + z₂) ∧ correctable K t (d • z₁ + z₃) := by
  by_cases h : correctable K t z₁
  · exact Or.inl h
  · obtain ⟨c, hc⟩ := second_part h (w := z₂) fun hi => hn ⟨_, _, _, ht, h₁, h₂, hi⟩
    obtain ⟨d, hd⟩ := second_part h (w := z₃) fun hi => hn ⟨_, _, _, ht, h₁, h₃, hi⟩
    exact Or.inr ⟨c, d, hc, hd⟩

end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.PrincipalParts
section



namespace Conjectures.CenterManuscripts.PlaneHighAux

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

set_option maxHeartbeats 900000 in
theorem constant_of_regular [IsAlgClosed K] {t z : F}
    (ha : regular K t z) (hb : regular K t⁻¹ z) :
    ∃ c : K, algebraMap K F c = z := by
  let f := algebraMap K F
  have he : chart K (0 : F) = f.range := by
    unfold chart
    rw [Set.insert_eq_of_mem (show (0 : F) ∈ Set.range (algebraMap K F) from ⟨0, map_zero _⟩)]
    exact Subring.closure_eq f.range
  have hi : IsIntegral f.range z := by
    rw [← he, ← regular_iff]
    intro V hK _
    exact (V.mem_or_inv_mem t).elim (ha V hK) (hb V hK)
  let e := RingEquiv.ofBijective f.rangeRestrict
    (show Function.Bijective f.rangeRestrict from
      ⟨fun _ _ h => f.injective (congrArg Subtype.val h), fun a => by
        obtain ⟨b, hb'⟩ := a.prop
        exact ⟨b, Subtype.ext hb'⟩⟩)
  have hmap : (algebraMap K F).comp e.symm.toRingHom =
      (RingHom.id F).comp (algebraMap f.range F) := by
    apply RingHom.ext
    intro a
    exact congrArg Subtype.val (e.apply_symm_apply a)
  have hal : IsIntegral K z := IsIntegral.map_of_comp_eq _ _ hmap hi
  have hm := mem_algebraicClosure_iff.mpr hal.isAlgebraic
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K F)] at hm
  exact IntermediateField.mem_bot.mp hm

def chartAlgebra (K : Type*) [Field K] [Algebra K F] (t : F) : Subalgebra K F :=
  { add_mem' := fun {a b} ha hb V hK ht => V.add_mem a b (ha V hK ht) (hb V hK ht)
    carrier := {z | regular K t z}
    algebraMap_mem' c := fun _ hK _ => hK c
    zero_mem' := fun V _ _ => V.zero_mem
    one_mem' := fun V _ _ => V.one_mem
    mul_mem' := fun {a b} ha hb V hK ht => V.mul_mem a b (ha V hK ht) (hb V hK ht) }

structure SimplePole (K F : Type*) [Field K] [Field F] [Algebra K F] where
  t : F
  h : F
  tr : Transcendental K t
  singular : ¬regular K t h
  bound : overlap K t h
  residue : ∀ a ∈ chartAlgebra K t, ∃ c : K, (a - algebraMap K F c) * h ∈ chartAlgebra K t

namespace SimplePole

variable (P : SimplePole K F)

abbrev R := chartAlgebra K P.t
abbrev S := chartAlgebra K P.t⁻¹

def limit : ℕ → F → Prop
  | 0, z => z ∈ P.R
  | n + 1, z => ∃ w : F, limit n w ∧ z - w * P.h ∈ P.R

theorem zero (n : ℕ) : P.limit n 0 := by
  induction n with
  | zero => exact P.R.zero_mem
  | succ n ih => exact ⟨0, ih, by simp⟩

theorem base {a : F} (ha : a ∈ P.R) (n : ℕ) : P.limit n a := by
  cases n with
  | zero => exact ha
  | succ n => exact ⟨0, P.zero n, by simpa using ha⟩

theorem plus {n : ℕ} {a b : F} (ha : P.limit n a) (hb : P.limit n b) : P.limit n (a + b) := by
  induction n generalizing a b with
  | zero => exact P.R.add_mem ha hb
  | succ n ih =>
    obtain ⟨c, hc, hd⟩ := ha
    obtain ⟨e, he, hf⟩ := hb
    exact ⟨c + e, ih hc he, by rw [add_mul, add_sub_add_comm]; exact P.R.add_mem hd hf⟩

theorem times_base {n : ℕ} {a b : F} (ha : P.limit n a) (hb : b ∈ P.R) :
    P.limit n (a * b) := by
  induction n generalizing a with
  | zero => exact P.R.mul_mem ha hb
  | succ n ih =>
    obtain ⟨c, hc, he⟩ := ha
    refine ⟨c * b, ih hc, ?_⟩
    rw [mul_right_comm c b, ← sub_mul]
    exact P.R.mul_mem he hb

theorem minus {n : ℕ} {a b : F} (ha : P.limit n a) (hb : P.limit n b) : P.limit n (a - b) := by
  rw [sub_eq_add_neg]
  exact P.plus ha (by simpa using P.times_base hb (P.R.neg_mem P.R.one_mem))

theorem times_h {n : ℕ} {a : F} (ha : P.limit n a) : P.limit (n + 1) (a * P.h) :=
  ⟨a, ha, by simp⟩

theorem step {n : ℕ} {a : F} (ha : P.limit n a) : P.limit (n + 1) a := by
  induction n generalizing a with
  | zero => exact P.base ha _
  | succ n ih =>
    obtain ⟨c, hc, he⟩ := ha
    exact ⟨c, ih hc, he⟩

theorem up {n : ℕ} {a : F} (ha : P.limit n a) (m : ℕ) : P.limit (n + m) a := by
  induction m with
  | zero => exact ha
  | succ m ih => exact P.step ih

theorem times {n m : ℕ} {a b : F} (ha : P.limit n a) (hb : P.limit m b) :
    P.limit (n + m) (a * b) := by
  induction m generalizing b with
  | zero => exact P.times_base ha hb
  | succ m ih =>
    obtain ⟨c, hc, he⟩ := hb
    have h₂ := P.times_h (ih hc)
    have hf := P.up (P.times_base ha he) m
    rw [show a * b = a * (b - c * P.h) + a * c * P.h by ring]
    exact P.plus (P.step hf) h₂

theorem lead {n : ℕ} {a : F} (ha : P.limit (n + 1) a) :
    ∃ c : K, P.limit n (a - algebraMap K F c * P.h ^ (n + 1)) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨b, hb, h⟩ := ha
    obtain ⟨c, hc⟩ := P.residue b hb
    refine ⟨c, ?_⟩
    rw [pow_one, show a - algebraMap K F c * P.h =
      a - b * P.h + (b - algebraMap K F c) * P.h by ring]
    exact P.R.add_mem h hc
  | succ n ih =>
    obtain ⟨b, hb, h⟩ := ha
    obtain ⟨c, hc⟩ := ih hb
    refine ⟨c, _, hc, ?_⟩
    rw [pow_succ _ (n + 1), ← mul_assoc, sub_mul, sub_sub_sub_cancel_right]
    exact h

end SimplePole
end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.Orders
section


namespace Conjectures.CenterManuscripts.PlaneHighAux

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem overlap_pow {t h : F} (ha : overlap K t h) (m : ℕ) : overlap K t (h ^ m) := by
  obtain ⟨n, h₀, h₁⟩ := ha
  refine ⟨n * m, ?_, ?_⟩
  · intro V hK ht
    rw [pow_mul, ← mul_pow]
    exact V.toSubring.pow_mem (h₀ V hK ht) _
  · intro V hK ht
    rw [pow_mul, ← inv_pow, ← mul_pow]
    exact V.toSubring.pow_mem (h₁ V hK ht) _

namespace SimplePole

variable (P : SimplePole K F)

def leading (n : ℕ) (x : F) : Prop :=
  x ∈ P.S ∧ P.limit n (x - P.h ^ (n + 1))

theorem power (n : ℕ) : P.limit n (P.h ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact P.R.one_mem
  | succ n ih => rw [pow_succ]; exact P.times_h ih

theorem bound_of_leading {n : ℕ} {x : F} (hx : P.leading n x) : P.limit (n + 1) x := by
  simpa only [sub_add_cancel] using P.plus (P.step hx.2) (P.power (n + 1))

theorem product {n m : ℕ} {x y : F} (hx : P.leading n x) (hy : P.leading m y) :
    P.leading (n + m + 1) (x * y) := by
  refine ⟨P.S.mul_mem hx.1 hy.1, ?_⟩
  have ha := P.times hx.2 (P.bound_of_leading hy)
  have hb := P.times (P.power (n + 1)) hy.2
  rw [show n + 1 + m = n + m + 1 by omega] at hb
  rw [show x * y - P.h ^ (n + m + 1 + 1) =
      (x - P.h ^ (n + 1)) * y + P.h ^ (n + 1) * (y - P.h ^ (m + 1)) by
      rw [show n + m + 1 + 1 = n + 1 + (m + 1) by omega, pow_add]
      ring]
  exact P.plus ha hb

theorem lower {n : ℕ} {x z : F} (hx : P.leading n x) (hz : P.limit (n + 1) z)
    (hs : z ∈ P.S) : ∃ c : K, z - algebraMap K F c * x ∈ P.S ∧
      P.limit n (z - algebraMap K F c * x) := by
  obtain ⟨c, hc⟩ := P.lead hz
  refine ⟨c, P.S.sub_mem hs (P.S.mul_mem (P.S.algebraMap_mem c) hx.1), ?_⟩
  have hh := P.times_base hx.2 (P.R.algebraMap_mem c)
  rw [mul_comm, mul_sub] at hh
  simpa only [sub_sub_sub_cancel_right] using P.minus hc hh

theorem simple_iff : correctable K P.t P.h ↔ ∃ x, P.leading 0 x := by
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, by rw [pow_one, ← neg_sub]; exact P.R.neg_mem hy⟩
  · rintro ⟨x, hx, hy⟩
    rw [pow_one] at hy
    exact ⟨x, hx, by rw [← neg_sub]; exact P.R.neg_mem hy⟩

theorem raised {n : ℕ} (hn : 0 < n) (c : K)
    (hc : correctable K P.t (c • P.h + P.h ^ (n + 1))) : ∃ x, P.leading n x := by
  obtain ⟨x, hx, ha⟩ := hc
  have hh : P.limit n P.h := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hm, Nat.succ_eq_add_one, add_comm, ← pow_one P.h]
    exact P.up (P.power 1) m
  have hb := P.times_base hh (P.R.algebraMap_mem c)
  rw [mul_comm, ← Algebra.smul_def] at hb
  refine ⟨x, hx, ?_⟩
  have he := P.minus hb (P.base ha n)
  rw [show x - P.h ^ (n + 1) = c • P.h - (c • P.h + P.h ^ (n + 1) - x) by abel]
  exact he

theorem pole_cases (hn : ¬obstructionCert K F) :
    (∃ x, P.leading 0 x) ∨ ∃ x y, P.leading 1 x ∧ P.leading 2 y := by
  rcases three_parts P.tr P.bound (overlap_pow P.bound 2) (overlap_pow P.bound 3) hn with
    h | ⟨c, d, hc, hd⟩
  · exact Or.inl (P.simple_iff.mp h)
  · obtain ⟨x, hx⟩ := P.raised (n := 1) (by decide) c hc
    obtain ⟨y, hy⟩ := P.raised (n := 2) (by decide) d hd
    exact Or.inr ⟨x, y, hx, hy⟩

theorem first_gap [IsAlgClosed K] (hg : ¬∃ x, P.leading 0 x)
    {z : F} (hz : z ∈ P.S) (hl : P.limit 1 z) : ∃ c : K, algebraMap K F c = z := by
  obtain ⟨c, hc⟩ := P.lead hl
  rw [pow_one] at hc
  by_cases he : c = 0
  · rw [he, map_zero, zero_mul, sub_zero] at hc
    exact constant_of_regular hc hz
  · exfalso
    apply hg
    refine ⟨algebraMap K F c⁻¹ * z, P.S.mul_mem (P.S.algebraMap_mem _) hz, ?_⟩
    have hm := P.R.mul_mem (P.R.algebraMap_mem c⁻¹) hc
    rw [mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ he, map_one, one_mul] at hm
    rw [pow_one]
    exact hm

end SimplePole
end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.Model
section



namespace Conjectures.CenterManuscripts.PlaneHighAux.SimplePole

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (P : SimplePole K F)

theorem perturb {n : ℕ} {x a : F} (hx : P.leading n x) (ha : a ∈ P.S) (hh : P.limit n a) :
    P.leading n (x + a) := by
  refine ⟨P.S.add_mem hx.1 ha, ?_⟩
  rw [add_sub_right_comm]
  exact P.plus hx.2 hh

theorem translate {n : ℕ} {x : F} (hx : P.leading n x) (c : K) :
    P.leading n (x + algebraMap K F c) :=
  P.perturb hx (P.S.algebraMap_mem _) (P.base (P.R.algebraMap_mem _) _)

theorem relation [IsAlgClosed K] (hg : ¬∃ x, P.leading 0 x)
    {x y : F} (hx : P.leading 1 x) (hy : P.leading 2 y) :
    ∃ a b c d e : K, y ^ 2 = x ^ 3 + algebraMap K F a * (x * y) +
      algebraMap K F b * x ^ 2 + algebraMap K F c * y +
      algebraMap K F d * x + algebraMap K F e := by
  have hxx : P.leading 3 (x ^ 2) := by rw [sq]; exact P.product hx hx
  have hxy := P.product hx hy
  have hxxx : P.leading 5 (x ^ 3) := by rw [pow_succ]; exact P.product hxx hx
  have hyy : P.leading 5 (y ^ 2) := by rw [sq]; exact P.product hy hy
  have hh := P.minus hyy.2 hxxx.2
  rw [sub_sub_sub_cancel_right] at hh
  obtain ⟨a, ha, h₁⟩ := P.lower hxy hh (P.S.sub_mem hyy.1 hxxx.1)
  obtain ⟨b, hb, h₂⟩ := P.lower hxx h₁ ha
  obtain ⟨c, hc, h₃⟩ := P.lower hy h₂ hb
  obtain ⟨d, hd, h₄⟩ := P.lower hx h₃ hc
  obtain ⟨e, he⟩ := P.first_gap hg hd h₄
  exact ⟨a, b, c, d, e, by rw [he]; ring⟩

theorem short_model [IsAlgClosed K] [CharZero K] (hg : ¬∃ x, P.leading 0 x)
    {x y : F} (hx : P.leading 1 x) (hy : P.leading 2 y) :
    ∃ (X Y : F) (p q : K), P.leading 1 X ∧ P.leading 2 Y ∧
      Y ^ 2 = X ^ 3 + algebraMap K F p * X + algebraMap K F q := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨a, b, c, d, e, he⟩ := P.relation hg hx hy
  let r := (b + a ^ 2 / 4) / 3
  let s := d + a * c / 2 - 3 * r ^ 2
  let u := e + c ^ 2 / 4 - r ^ 3 - s * r
  let Y := y + (x * algebraMap K F (-a / 2) + algebraMap K F (-c / 2))
  refine ⟨_, Y, s, u, P.translate hx r, P.perturb hy ?_ ?_, ?_⟩
  · exact P.S.add_mem (P.S.mul_mem hx.1 (P.S.algebraMap_mem _)) (P.S.algebraMap_mem _)
  · exact P.plus (P.times_base (P.bound_of_leading hx) (P.R.algebraMap_mem _))
      (P.base (P.R.algebraMap_mem _) _)
  · simp only [Y, u, s, r, map_add, map_div₀, map_mul, map_sub, map_neg, map_pow, map_ofNat]
    linear_combination he

theorem bound_value (V : ValuationSubring F) (hK : ∀ k : K, algebraMap K F k ∈ V)
    (ht : P.t ∈ V) (hv : 1 < V.valuation P.h) {n : ℕ} {z : F} (hz : P.limit n z) :
    V.valuation z ≤ V.valuation P.h ^ n := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero]
    have he : regular K P.t z := hz
    exact (V.valuation_le_one_iff _).mpr (he V hK ht)
  | succ n ih =>
    obtain ⟨w, hw, he⟩ := hz
    have hh : regular K P.t (z - w * P.h) := he
    have ha : V.valuation (z - w * P.h) ≤ 1 :=
      (V.valuation_le_one_iff _).mpr (hh V hK ht)
    conv_lhs => rw [← sub_add_cancel z (w * P.h)]
    apply V.valuation.map_add_le (ha.trans (one_le_pow₀ hv.le))
    rw [map_mul, pow_succ]
    exact mul_le_mul_of_nonneg_right (ih hw) zero_le

theorem pole_value (V : ValuationSubring F) (hK : ∀ k : K, algebraMap K F k ∈ V)
    (ht : P.t ∈ V) (hv : 1 < V.valuation P.h) {n : ℕ} {z : F} (hz : P.leading n z) :
    V.valuation z = V.valuation P.h ^ (n + 1) := by
  have hh := P.bound_value V hK ht hv hz.2
  have hl : V.valuation (z - P.h ^ (n + 1)) < V.valuation (P.h ^ (n + 1)) := by
    rw [map_pow]
    exact hh.trans_lt (pow_lt_pow_right₀ hv (Nat.lt_succ_self n))
  have he := V.valuation.map_add_eq_of_lt_right hl
  rwa [sub_add_cancel, map_pow] at he

theorem leading_transcendental {n : ℕ} {x : F} (hx : P.leading n x) :
    Transcendental K x := by
  have hn := P.singular
  unfold regular at hn
  push Not at hn
  obtain ⟨V, hK, ht, hh⟩ := hn
  have hv : 1 < V.valuation P.h := lt_of_not_ge (fun he => hh ((V.valuation_le_one_iff _).mp he))
  have : V.valuation.IsTrivialOn K :=
    .of_le_one _ fun c => (V.valuation_le_one_iff _).mpr (hK c)
  have hl : 1 < V.valuation x := by
    rw [P.pole_value V hK ht hv hx]
    exact one_lt_pow₀ hv (Nat.succ_ne_zero n)
  have hx0 : x ≠ 0 := fun he => by simp [he] at hl
  exact Valuation.transcendental_of_ne_one K x hx0 hl.ne'

end Conjectures.CenterManuscripts.PlaneHighAux.SimplePole

end

-- 59069df5ee / PlaneHighDecision.Smooth
section



namespace Conjectures.CenterManuscripts.PlaneHighAux.SimplePole

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (P : SimplePole K F)

theorem square_mem (V : ValuationSubring F) {z : F} (h : z ^ 2 ∈ V) : z ∈ V := by
  rw [← V.valuation_le_one_iff, map_pow] at h
  rw [← V.valuation_le_one_iff]
  exact le_of_pow_le_pow_left₀ (show 2 ≠ 0 by decide) zero_le (by simpa using h)

theorem quotient_simple {x y : F} (hx : P.leading 1 x) (hy : P.leading 2 y)
    (c : K) (he : (y / x) ^ 2 = x + algebraMap K F c) :
    P.leading 0 (y / x) := by
  have hs := P.translate hx c
  refine ⟨?_, ?_⟩
  · change regular K P.t⁻¹ (y / x)
    intro V hK ht
    apply square_mem V
    rw [he]
    exact (show regular K P.t⁻¹ _ from hs.1) V hK ht
  · rw [pow_one]
    change regular K P.t (y / x - P.h)
    intro V hK ht
    by_cases hh : P.h ∈ V
    · have hm (n : ℕ) (z : F) (hz : P.limit n z) : z ∈ V := by
        induction n generalizing z with
        | zero => exact (show regular K P.t z from hz) V hK ht
        | succ n ih =>
          obtain ⟨w, hw, hd⟩ := hz
          have h := (show regular K P.t _ from hd) V hK ht
          simpa using V.add_mem _ _ h (V.mul_mem _ _ (ih _ hw) hh)
      apply V.toSubring.sub_mem _ hh
      apply square_mem V
      rw [he]
      exact hm _ _ (P.bound_of_leading hs)
    · have hv : 1 < V.valuation P.h :=
        lt_of_not_ge (fun h => hh ((V.valuation_le_one_iff _).mp h))
      have hd : P.limit 2 (y - x * P.h) := by
        have hb := P.times_h hx.2
        rw [sub_mul, ← pow_succ] at hb
        simpa only [sub_sub_sub_cancel_right] using P.minus hy.2 hb
      have hx0 := (P.leading_transcendental hx).ne_zero
      rw [show y / x - P.h = (y - x * P.h) / x by field_simp, ← V.valuation_le_one_iff,
        map_div₀, P.pole_value V hK ht hv hx]
      exact div_le_one_of_le₀ (P.bound_value V hK ht hv hd) zero_le

theorem double_root [CharZero K] (p q : K) (h : 4 * p ^ 3 + 27 * q ^ 2 = 0) :
    ∃ r : K, p = -3 * r ^ 2 ∧ q = 2 * r ^ 3 := by
  by_cases hp : p = 0
  · rw [hp, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_add] at h
    have hq := (mul_eq_zero.mp h).resolve_left (by norm_num)
    exact ⟨0, by simp [hp], by simp [sq_eq_zero_iff.mp hq]⟩
  · refine ⟨-3 * q / (2 * p), ?_, ?_⟩
    · field_simp
      linear_combination h
    · field_simp
      linear_combination q * h

def shortCurve (p q : K) : WeierstrassCurve K := ⟨0, 0, 0, p, q⟩

theorem smooth [CharZero K] (hg : ¬∃ x, P.leading 0 x)
    {x y : F} {p q : K} (hx : P.leading 1 x) (hy : P.leading 2 y)
    (h : y ^ 2 = x ^ 3 + algebraMap K F p * x + algebraMap K F q) :
    (shortCurve p q).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have he : (shortCurve p q).Δ = -16 * (4 * p ^ 3 + 27 * q ^ 2) := by
    simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [he]
  apply mul_ne_zero (by norm_num)
  intro hd
  obtain ⟨r, hp, hq⟩ := double_root p q hd
  have hx' := P.translate hx (-r)
  have hn := (P.leading_transcendental hx').ne_zero
  apply hg
  refine ⟨_, P.quotient_simple hx' hy (3 * r) ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hn), h, hp, hq]
  simp only [map_neg, map_mul, map_pow, map_ofNat]
  ring

end Conjectures.CenterManuscripts.PlaneHighAux.SimplePole

end

-- 59069df5ee / PlaneHighDecision.Generation
section



namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial IntermediateField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def dimensionOne (K F : Type*) [Field K] [Field F] [Algebra K F] : Prop :=
  ∀ x : F, Transcendental K x → ∀ z : F, IsAlgebraic K⟮x⟯ z

theorem regular_adjoin (K : Type*) [Field K] [Algebra K F] (t z : F) :
    regular K t z ↔ IsIntegral (Algebra.adjoin K ({t} : Set F)) z := by
  have he : chart K t = (Algebra.adjoin K ({t} : Set F)).toSubring := by
    rw [Algebra.adjoin_eq_ring_closure, Set.union_comm, Set.singleton_union]
    rfl
  rw [regular_iff, he]
  rfl

theorem clear_over (h : dimensionOne K F) {x : F} (hx : Transcendental K x) (z : F) :
    ∃ p : K[X], aeval x p ≠ 0 ∧ regular K x (aeval x p * z) := by
  obtain ⟨q, hq, he⟩ := IntermediateField.isAlgebraic_adjoin_iff.mp (h x hx z)
  have hi := isIntegral_leadingCoeff_smul q z he
  obtain ⟨p, hp⟩ := Algebra.adjoin_eq_exists_aeval K x q.leadingCoeff
  refine ⟨p, ?_, ?_⟩
  · rw [hp]
    exact fun hz => leadingCoeff_ne_zero.mpr hq (Subtype.ext hz)
  · rw [hp, regular_adjoin]
    exact hi

namespace SimplePole

variable (P : SimplePole K F)

theorem covers_of_leading [IsAlgClosed K] (L : IntermediateField K F)
    (hzero : ∀ z ∈ P.S, P.limit 1 z → z ∈ L)
    (hgen : ∀ n : ℕ, 0 < n → ∃ x ∈ L, P.leading n x)
    (n : ℕ) {z : F} (hs : z ∈ P.S) (hz : P.limit n z) : z ∈ L := by
  induction n generalizing z with
  | zero =>
    obtain ⟨c, rfl⟩ := constant_of_regular (show regular K P.t z from hz) hs
    exact L.algebraMap_mem c
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact hzero _ hs hz
    obtain ⟨x, hx, hx'⟩ := hgen n (Nat.pos_of_ne_zero hn)
    obtain ⟨c, hc, hh⟩ := P.lower hx' hz hs
    simpa only [sub_add_cancel] using L.add_mem (ih hc hh) (L.mul_mem (L.algebraMap_mem c) hx)

theorem powers_mem {x : F} {n : ℕ} (hx : P.leading n x) (p : K[X]) :
    ∃ m : ℕ, P.limit m (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [aeval_C]
    exact ⟨0, P.R.algebraMap_mem c⟩
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨k, hk⟩ := hq
    rw [map_add]
    refine ⟨m + k, P.plus (P.up hm k) ?_⟩
    rw [add_comm]
    exact P.up hk m
  | monomial n c ih =>
    obtain ⟨m, hm⟩ := ih
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact ⟨_, P.times hm (P.bound_of_leading hx)⟩

theorem generates (h : dimensionOne K F) {x : F} {n : ℕ} (hx : P.leading n x)
    (L : IntermediateField K F) (hxL : x ∈ L)
    (hgen : ∀ m : ℕ, ∀ z ∈ P.S, P.limit m z → z ∈ L) :
    L = ⊤ := by
  have mem_eval (v : F) (hv : v ∈ L) (p : K[X]) : aeval v p ∈ L :=
    (show Algebra.adjoin K ({v} : Set F) ≤ L.toSubalgebra from
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hv)) (aeval_mem_adjoin_singleton K v)
  have ha (a : F) (hr : regular K P.t a) : a ∈ L := by
    obtain ⟨p, hp, he⟩ := clear_over h (P.leading_transcendental hx) a
    obtain ⟨m, hm⟩ := P.powers_mem hx p
    have hs : aeval x p * a ∈ P.S := by
      intro V hK ht
      exact he V hK ((show regular K P.t⁻¹ x from hx.1) V hK ht)
    have hh := hgen m _ hs (P.times_base hm hr)
    simpa only [mul_div_cancel_left₀ _ hp] using L.div_mem hh (mem_eval _ hxL p)
  apply top_unique
  intro a _
  obtain ⟨q, hq, he⟩ := clear_over h P.tr a
  have htL := ha P.t (fun _ _ ht => ht)
  simpa only [mul_div_cancel_left₀ _ hq] using L.div_mem (ha _ he) (mem_eval _ htL q)

theorem generates_one [IsAlgClosed K] (h : dimensionOne K F) {x : F} (hx : P.leading 0 x)
    (L : IntermediateField K F) (hl : x ∈ L) : L = ⊤ := by
  apply P.generates h hx L hl
  intro m z hs hz
  apply P.covers_of_leading L _ _ m hs hz
  · intro a ha hh
    obtain ⟨c, hc, he⟩ := P.lower hx hh ha
    obtain ⟨d, hd⟩ := constant_of_regular (show regular K P.t _ from he) hc
    rw [show a = algebraMap K F d + algebraMap K F c * x by rw [hd, sub_add_cancel]]
    exact L.add_mem (L.algebraMap_mem _) (L.mul_mem (L.algebraMap_mem _) hl)
  · intro n hn
    clear hn
    induction n with
    | zero => exact ⟨x, hl, hx⟩
    | succ n ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      exact ⟨y * x, L.mul_mem hy hl, P.product hy' hx⟩

theorem generates_two [IsAlgClosed K] (h : dimensionOne K F) (hg : ¬∃ x, P.leading 0 x)
    {x y : F} (hx : P.leading 1 x) (hy : P.leading 2 y)
    (L : IntermediateField K F) (hl : x ∈ L) (hk : y ∈ L) : L = ⊤ := by
  apply P.generates h hx L hl
  intro m z hs hz
  apply P.covers_of_leading L _ _ m hs hz
  · intro a ha hh
    obtain ⟨c, rfl⟩ := P.first_gap hg ha hh
    exact L.algebraMap_mem c
  · intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases h₁ : n = 1
      · subst n
        exact ⟨_, hl, hx⟩
      by_cases h₂ : n = 2
      · subst n
        exact ⟨_, hk, hy⟩
      obtain ⟨v, hv, hv'⟩ := ih (n - 2) (by omega) (by omega)
      refine ⟨v * x, L.mul_mem hv hl, ?_⟩
      convert P.product hv' hx using 1
      omega

end SimplePole
end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.Overlap
section


namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem regular_eval (x : F) (p : K[X]) : regular K x (aeval x p) := by
  rw [regular_adjoin]
  exact isIntegral_algebraMap (x := (⟨_, aeval_mem_adjoin_singleton K x⟩ :
    Algebra.adjoin K ({x} : Set F)))

theorem eval_unit {t : F} (p : K[X]) (hp : p.coeff 0 ≠ 0)
    (V : ValuationSubring F) (hK : ∀ k : K, algebraMap K F k ∈ V) (ht : t ∉ V) :
    V.valuation (aeval t⁻¹ p) = 1 := by
  have hu := (V.mem_or_inv_mem t).resolve_left ht
  have hl : V.valuation t⁻¹ < 1 :=
    (V.valuation.val_le_one_or_val_inv_lt_one t).resolve_left
      (fun he => ht ((V.valuation_le_one_iff t).mp he))
  have hb := (V.valuation_le_one_iff _).mpr (regular_eval _ p.divX V hK hu)
  have h₀ : V.valuation (algebraMap K F (p.coeff 0)) = 1 :=
    (Valuation.IsTrivialOn.of_le_one V.valuation
      (fun k => (V.valuation_le_one_iff _).mpr (hK k))).eq_one _ hp
  have hh : V.valuation (t⁻¹ * aeval t⁻¹ p.divX) <
      V.valuation (algebraMap K F (p.coeff 0)) := by
    rw [map_mul, h₀]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb zero_le) (by simpa using hl)
  conv_lhs => rw [← p.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C]
  exact (V.valuation.map_add_eq_of_lt_right hh).trans h₀

theorem simple_overlap (hd : dimensionOne K F) {t z : F} (ht : Transcendental K t)
    (hz : regular K t (t * z)) : overlap K t z := by
  have hu : Transcendental K t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  obtain ⟨p, hp, h⟩ := clear_over hd hu z
  have hp0 : p ≠ 0 := fun he => hp (by rw [he, map_zero])
  obtain ⟨q, hq, hq0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  rw [map_zero, sub_zero] at hq hq0
  let n := p.rootMultiplicity 0
  have hc : q.coeff 0 ≠ 0 := fun he => hq0 (X_dvd_iff.mpr he)
  refine ⟨n + 1, ?_, ?_⟩
  · intro V hK htv
    rw [pow_succ, mul_assoc]
    exact V.mul_mem _ _ (V.toSubring.pow_mem htv _) (hz V hK htv)
  · intro V hK huv
    rw [← inv_pow, pow_succ', mul_assoc]
    refine V.mul_mem _ _ huv ?_
    by_cases htv : t ∈ V
    · have hm := V.mul_mem _ _ huv (hz V hK htv)
      rw [inv_mul_cancel_left₀ ht.ne_zero] at hm
      exact V.mul_mem _ _ (V.toSubring.pow_mem huv _) hm
    · have he := h V hK huv
      rw [hq, map_mul, map_pow, aeval_X, mul_right_comm, ← V.valuation_le_one_iff,
        map_mul, eval_unit q hc V hK htv, mul_one] at he
      exact (V.valuation_le_one_iff _).mp he

end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.Pole
section




namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial IntermediateField FractionalIdeal
open scoped nonZeroDivisors algebraAdjoinAdjoin

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem inverse_witness (A : Type*) [CommRing A] [IsDedekindDomain A]
    (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    (I : Ideal A) (h₀ : I ≠ ⊥) (h₁ : I ≠ ⊤) :
    ∃ h : F, h ∉ (algebraMap A F).range ∧
      ∀ a ∈ I, algebraMap A F a * h ∈ (algebraMap A F).range := by
  let J : FractionalIdeal A⁰ F := I
  have hj : J ≠ 0 := coeIdeal_ne_zero.mpr h₀
  have hle : J ≤ 1 := coeIdeal_le_one
  have hlt : ¬J⁻¹ ≤ 1 := by
    intro he
    have hl : 1 ≤ J⁻¹ := by simpa using inv_anti_mono hj hle
    have hm : J⁻¹ = 1 := le_antisymm he hl
    have hu : J = 1 := by simpa using congrArg Inv.inv hm
    exact h₁ ((coeIdeal_eq_one.mp hu).trans Ideal.one_eq_top)
  obtain ⟨h, hh, hn⟩ := Set.not_subset.mp
    (show ¬(↑(J⁻¹) : Set F) ⊆ ((1 : FractionalIdeal A⁰ F) : Set F) from hlt)
  refine ⟨h, fun hr => hn ((mem_one_iff A⁰).mpr hr), ?_⟩
  intro a ha
  rw [mul_comm]
  exact (mem_one_iff A⁰).mp ((mem_inv_iff hj).mp hh _ (mem_coeIdeal_of_mem A⁰ ha))

theorem residue_exists (K : Type*) [Field K] [IsAlgClosed K] {A : Type*} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (I : Ideal A) [I.IsMaximal] (a : A) :
    ∃ c : K, a - algebraMap K A c ∈ I := by
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ I)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)
    (K := A ⧸ I)).2 (Ideal.Quotient.mk I a)
  exact ⟨c, Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub]; exact sub_eq_zero.mpr hc.symm)⟩

theorem pole_from_ring [IsAlgClosed K] (hd : dimensionOne K F) {t : F}
    (ht : Transcendental K t) (A : Type*) [CommRing A] [IsDedekindDomain A]
    [Algebra K A] [Algebra.FiniteType K A] [Algebra A F] [IsFractionRing A F]
    [IsScalarTower K A F] (a : A) (ha : algebraMap A F a = t) (hu : ¬IsUnit a)
    (hr : ∀ z : F, z ∈ (algebraMap A F).range ↔ regular K t z) :
    Nonempty (SimplePole K F) := by
  obtain ⟨I, hi, hle⟩ := Ideal.exists_le_maximal (Ideal.span {a}) (by
    exact fun he => hu (Ideal.span_singleton_eq_top.mp he))
  have hai : a ∈ I := hle (Ideal.subset_span rfl)
  have h₀ : I ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hai
    exact ht.ne_zero (ha.symm.trans (by rw [hai, map_zero]))
  obtain ⟨h, hn, hm⟩ := inverse_witness A F I h₀ hi.ne_top
  have hb := (hr _).mp (hm a hai)
  rw [ha] at hb
  refine ⟨⟨t, h, ht, fun he => hn ((hr _).mpr he), simple_overlap hd ht hb, ?_⟩⟩
  intro b hh
  obtain ⟨r, rfl⟩ := (hr b).mpr hh
  obtain ⟨c, hc⟩ := residue_exists K I r
  refine ⟨c, (hr _).mp ?_⟩
  rw [IsScalarTower.algebraMap_apply K A F, ← map_sub]
  exact hm _ hc

set_option maxHeartbeats 1200000 in
theorem pole_exists [IsAlgClosed K] [CharZero K] (hd : dimensionOne K F)
    {t : F} (ht : Transcendental K t) [FiniteDimensional K⟮t⟯ F] :
    Nonempty (SimplePole K F) := by
  let B := Algebra.adjoin K ({t} : Set F)
  let A := integralClosure B F
  let f := Polynomial.algEquivOfTranscendental K t ht
  have : IsPrincipalIdealRing B := IsPrincipalIdealRing.of_surjective f f.surjective
  have : Module.Finite B A := IsIntegralClosure.finite B K⟮t⟯ F A
  have : Algebra.FiniteType K A := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K B) (inferInstance : Algebra.FiniteType B A)
  have : IsDedekindDomain A := integralClosure.isDedekindDomain B K⟮t⟯ F
  have : IsFractionRing A F := integralClosure.isFractionRing_of_finite_extension K⟮t⟯ F
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr
    (fun _ _ he => Subtype.ext (congrArg (fun a : A => (a : F)) he))
  refine pole_from_ring hd ht A (algebraMap B A (f X)) ?_ ?_ ?_
  · change (f X : F) = t
    rw [show f X = (⟨t, Algebra.subset_adjoin rfl⟩ : B) from
      Polynomial.algEquivOfTranscendental_apply_X t ht]
  · intro hu
    have hx := isUnit_of_map_unit (algebraMap B A) (f X) hu
    exact not_isUnit_X (by simpa using hx.map f.symm)
  · intro z
    rw [regular_adjoin]
    constructor
    · rintro ⟨a, rfl⟩
      exact a.prop
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩

end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.ModelMap
section


namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
open scoped Polynomial.Bivariate

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem inverse_model (E : Affine K) (x y : F) (hx : Transcendental K x)
    (he : E.polynomial.eval₂ (aeval (R := K) x).toRingHom y = 0)
    (hg : ∀ L : IntermediateField K F, x ∈ L → y ∈ L → L = ⊤) :
    ∃ f : F →ₐ[K] E.FunctionField, ∃ u, f u = U E := by
  let g : E.CoordinateRing →ₐ[K] F := AdjoinRoot.liftAlgHom E.polynomial (aeval x) y he
  have hpoly (p : K[X]) : g (algebraMap K[X] E.CoordinateRing p) = aeval x p :=
    AdjoinRoot.liftAlgHom_of _ _ _ _ _
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro b hb
    by_contra hn
    obtain ⟨d, hd, r, hr⟩ := clear_denom E b hn
    exact hx ⟨d, hd, by rw [← hpoly, hr, map_mul, hb, zero_mul]⟩
  let f : E.FunctionField →ₐ[K] F := IsFractionRing.liftAlgHom hi
  have hf (a : E.CoordinateRing) : f (algebraMap E.CoordinateRing E.FunctionField a) = g a :=
    IsFractionRing.lift_algebraMap (g := g.toRingHom) hi a
  have ht : f.fieldRange = ⊤ := by
    apply hg
    · exact ⟨_, (hf (algebraMap K[X] E.CoordinateRing X)).trans
        ((hpoly X).trans (aeval_X _))⟩
    · exact ⟨_, (hf (AdjoinRoot.root E.polynomial)).trans (AdjoinRoot.liftAlgHom_root _ _ _ _)⟩
  let b := AlgEquiv.ofBijective f ⟨f.injective, AlgHom.fieldRange_eq_top.mp ht⟩
  exact ⟨b.symm.toAlgHom, b (U E), b.symm_apply_apply _⟩

namespace SimplePole

variable [IsAlgClosed K] [CharZero K] (P : SimplePole K F)

include P in
theorem low_cover (h : dimensionOne K F) (hn : ¬obstructionCert K F) :
    ∃ a b : K, let E := (shortCurve a b).toAffine
      E.IsElliptic ∧ ∃ f : F →ₐ[K] E.FunctionField, ∃ u, f u = U E := by
  by_cases hg : ∃ x, P.leading 0 x
  · obtain ⟨x, hx⟩ := hg
    let E := (shortCurve (-1 : K) 0).toAffine
    have hE : E.IsElliptic := by
      refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
      simp only [E, shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      norm_num
    have ht := P.generates_one h hx K⟮x⟯ (mem_adjoin_simple_self _ _)
    let e := (RatFunc.algEquivOfTranscendental x (P.leading_transcendental hx)).trans
      ((IntermediateField.equivOfEq ht).trans IntermediateField.topEquiv)
    let f : RatFunc K →ₐ[K] E.FunctionField :=
      IsFractionRing.liftAlgHom (transcendental_iff_injective.mp (trU E))
    refine ⟨-1, 0, hE, f.comp e.symm.toAlgHom, e (algebraMap K[X] (RatFunc K) X), ?_⟩
    change f (e.symm (e _)) = U E
    rw [e.symm_apply_apply]
    exact (IsFractionRing.lift_algebraMap (g := (aeval (R := K) (U E)).toRingHom)
      (transcendental_iff_injective.mp (trU E)) X).trans (aeval_X _)
  · obtain ⟨x, y, hx, hy⟩ := (P.pole_cases hn).resolve_left hg
    obtain ⟨u, v, p, q, hu, hv, he⟩ := P.short_model hg hx hy
    refine ⟨p, q, P.smooth hg hu hv he, inverse_model _ u v (P.leading_transcendental hu)
      ?_ (P.generates_two h hg hu hv)⟩
    simp only [Affine.polynomial, shortCurve, eval₂_sub, eval₂_add, eval₂_pow, eval₂_mul,
      eval₂_C, eval₂_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add, map_mul,
      map_pow, aeval_X, aeval_C, map_zero, zero_mul, add_zero, sub_eq_zero]
    exact he

include P in
theorem low_model (h : dimensionOne K F) (hn : ¬obstructionCert K F) :
    ∃ E : Affine K, E.IsElliptic ∧ Nonempty (F →ₐ[K] E.FunctionField) := by
  obtain ⟨a, b, he, f, _⟩ := P.low_cover h hn
  exact ⟨_, he, ⟨f⟩⟩

end SimplePole
end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.PlaneField
section





namespace Conjectures.CenterManuscripts.PlaneHighAux

open MvPolynomial IntermediateField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem linear_irred (a : K) : Irreducible (X (0 : Fin 2) - C a : PlaneRing K) := by
  apply irreducible_of_totalDegree_eq_one
  · rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt (by simp)]
    simp
  · intro r hr
    by_contra hn
    have hz : r = 0 := not_not.mp (fun h => hn (isUnit_iff_ne_zero.mpr h))
    have h := hr (Finsupp.single 0 1)
    have hnz : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro he
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) he
      simp at this
    simp [hz, coeff_X, coeff_C, hnz] at h

theorem no_two_constants (p : PlaneRing K) (hp : Irreducible p) (a b : K)
    (h₀ : p ∣ X 0 - C a) (h₁ : p ∣ X 1 - C b) : False := by
  have h := (Irreducible.dvd_irreducible_iff_associated hp (linear_irred a)).mp h₀
  obtain ⟨q, hq⟩ := h.symm.dvd.trans h₁
  have he := congrArg (eval ![a,b+1]) hq
  simp at he

theorem two_dependent (v : Fin 2 → F) (hn : ¬AlgebraicIndependent K v)
    {i j : Fin 2} (hne : i ≠ j) (hi : Transcendental K (v i)) :
    IsAlgebraic K⟮v i⟯ (v j) := by
  rw [IntermediateField.isAlgebraic_adjoin_iff]
  by_contra h
  apply hn
  apply (AlgebraicIndependent.iff_transcendental_adjoin_image j).mpr
  have hall : ∀ k : Fin 2, k ≠ j → k = i := by
    intro k hk
    omega
  constructor
  · let : Unique {k : Fin 2 // k ≠ j} :=
      ⟨⟨⟨i, hne⟩⟩, fun k => Subtype.ext (hall _ k.prop)⟩
    exact algebraicIndependent_unique_type_iff.mpr hi
  · have he : v '' ({j} : Set (Fin 2))ᶜ = {v i} := by
      ext u
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact congrArg v (hall k hk)
      · rintro rfl
        exact ⟨i, hne, rfl⟩
    rw [he]
    exact h

theorem dim_of_finite {t : F} (ht : Transcendental K t) [FiniteDimensional K⟮t⟯ F] :
    dimensionOne K F := by
  let g : RatFunc K →ₐ[K] F := IsFractionRing.liftAlgHom (transcendental_iff_injective.mp ht)
  let : Algebra (RatFunc K) F := g.toRingHom.toAlgebra
  have : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  let e := RatFunc.algEquivOfTranscendental t ht
  have he : algebraMap (RatFunc K) F =
      (algebraMap K⟮t⟯ F).comp e.toAlgHom.toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K))
    apply RingHom.ext
    intro p
    change g (algebraMap (Polynomial K) (RatFunc K) p) = (e (algebraMap _ _ p) : F)
    rw [show g (algebraMap (Polynomial K) (RatFunc K) p) = Polynomial.aeval t p from
      IsFractionRing.lift_algebraMap (g := (Polynomial.aeval (R := K) t).toRingHom)
        (transcendental_iff_injective.mp ht) p]
    rw [show e (algebraMap (Polynomial K) (RatFunc K) p) =
      Polynomial.aeval (AdjoinSimple.gen K t) p from
      RatFunc.algEquivOfTranscendental_algebraMap t ht p]
    exact Polynomial.aeval_algebraMap_apply F (AdjoinSimple.gen K t) p
  have : FunctionField K F := by
    apply RingHom.finite_algebraMap.mp
    rw [he]
    exact (RingHom.finite_algebraMap.mpr inferInstance).comp e.toRingEquiv.finite
  intro x hx z
  have := FunctionField.finiteDimensional_of_adjoin_transcendental hx
  exact IsAlgebraic.of_finite _ _

theorem finite_of_generators (v : Fin 2 → F) (hn : ¬AlgebraicIndependent K v)
    (hg : ∀ L : IntermediateField K F, (∀ i, v i ∈ L) → L = ⊤)
    (i : Fin 2) (hi : Transcendental K (v i)) : FiniteDimensional K⟮v i⟯ F := by
  have ha (j : Fin 2) : IsIntegral K⟮v i⟯ (v j) := by
    by_cases h : i = j
    · subst j
      exact isIntegral_algebraMap (x := (⟨_, mem_adjoin_simple_self K (v i)⟩ : K⟮v i⟯))
    · exact isAlgebraic_iff_isIntegral.mp (two_dependent v hn h hi)
  let L := IntermediateField.adjoin K⟮v i⟯ (Set.range v)
  have hf : FiniteDimensional K⟮v i⟯ L := finiteDimensional_adjoin (by
    rintro _ ⟨j, rfl⟩
    exact ha j)
  have he : L = ⊤ := by
    have hr := hg (L.restrictScalars K) (fun j => subset_adjoin _ _ ⟨j, rfl⟩)
    exact top_unique fun x _ => show x ∈ L.restrictScalars K by rw [hr]; trivial
  rw [he] at hf
  exact FiniteDimensional.of_surjective IntermediateField.topEquiv.toLinearMap
    IntermediateField.topEquiv.surjective

end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.FractionTest
section



namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K]

structure FracData (K : Type*) [Field K] where
  p : K[X]
  q : K[X]
  d : K[X]

namespace FracData

variable (a : FracData K) (E : Affine K)

noncomputable def value : E.FunctionField :=
  (aeval (U E) a.p + aeval (U E) a.q * V E) / aeval (U E) a.d

def varying : Prop :=
  a.q ≠ 0 ∨ ∃ i j, a.p.coeff i * a.d.coeff j ≠ a.p.coeff j * a.d.coeff i

theorem exists_rep (z : E.FunctionField) :
    ∃ b : FracData K, b.d ≠ 0 ∧ b.value E = z := by
  obtain ⟨p, q, d, hd, he⟩ := represent E z
  exact ⟨⟨p, q, d⟩, hd, he.symm⟩

theorem denominator_ne (hd : a.d ≠ 0) : aeval (U E) a.d ≠ 0 :=
  fun he => trU E ⟨a.d, hd, he⟩

theorem constant_iff (hd : a.d ≠ 0) (c : K) :
    a.value E = algebraMap K E.FunctionField c ↔ a.p = C c * a.d ∧ a.q = 0 := by
  rw [value, div_eq_iff (a.denominator_ne E hd)]
  constructor
  · intro he
    have hzero : (a.p - C c * a.d) • (1 : E.CoordinateRing) +
        a.q • CoordinateRing.mk E Y = 0 := by
      apply IsFractionRing.injective E.CoordinateRing E.FunctionField
      rw [eval_pair, map_zero, map_sub, map_mul, aeval_C, sub_add_eq_add_sub, he, sub_self]
    obtain ⟨hp, hq⟩ := CoordinateRing.smul_basis_eq_zero hzero
    exact ⟨sub_eq_zero.mp hp, hq⟩
  · rintro ⟨hp, hq⟩
    rw [hp, hq, map_zero, zero_mul, add_zero, map_mul, aeval_C]

theorem fixed_iff (hd : a.d ≠ 0) :
    ¬a.varying ↔ ∃ c : K, a.p = C c * a.d ∧ a.q = 0 := by
  constructor
  · intro h
    have hj := leadingCoeff_ne_zero.mpr hd
    refine ⟨a.p.coeff a.d.natDegree / a.d.leadingCoeff, ?_,
      not_not.mp (fun hn => h (Or.inl hn))⟩
    ext i
    rw [coeff_C_mul, div_mul_eq_mul_div, eq_div_iff hj, leadingCoeff]
    exact not_not.mp fun hn => h (Or.inr ⟨_, _, hn⟩)
  · rintro ⟨c, hp, hq⟩ (hn | ⟨i, j, hn⟩)
    · exact hn hq
    · apply hn
      rw [hp, coeff_C_mul, coeff_C_mul]
      ring

theorem varying_iff [IsAlgClosed K] (hd : a.d ≠ 0) :
    a.varying ↔ ¬IsAlgebraic K (a.value E) := by
  have he : IsAlgebraic K (a.value E) ↔ ¬a.varying := by
    rw [fixed_iff a hd]
    constructor
    · intro h
      have hm := mem_algebraicClosure_iff.mpr h
      rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E.FunctionField)] at hm
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
      exact ⟨c, (a.constant_iff E hd c).mp hc.symm⟩
    · rintro ⟨c, hc⟩
      rw [(a.constant_iff E hd c).mpr hc]
      exact isAlgebraic_algebraMap _
  rw [he, not_not]

end FracData
end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.Negative
section



namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

abbrev Input := List (ℤ × ℕ × ℕ)

noncomputable def sparse (l : Input) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 *
    MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

variable {K : Type*} [Field K]

noncomputable def coord (E : Affine K) : K[X][Y] →+* E.FunctionField :=
  (algebraMap E.CoordinateRing E.FunctionField).comp (CoordinateRing.mk E)

theorem coord_C (E : Affine K) (p : K[X]) :
    coord E (C p) = aeval (U E) p := by
  rw [evalU]
  rfl

theorem coord_zero (E : Affine K) (p : K[X][Y]) :
    coord E p = 0 ↔ E.polynomial ∣ p := by
  rw [coord, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact AdjoinRoot.mk_eq_zero

namespace FracData

variable (a b : FracData K) (E : Affine K)

noncomputable def num : K[X][Y] := C a.p + C a.q * Y

noncomputable def termNum (t : ℤ × ℕ × ℕ) : K[X][Y] :=
  t.1 * a.num ^ t.2.1 * b.num ^ t.2.2

noncomputable def termDen (t : ℤ × ℕ × ℕ) : K[X][Y] :=
  C a.d ^ t.2.1 * C b.d ^ t.2.2

noncomputable def den (l : Input) : K[X][Y] := (l.map (a.termDen b)).prod

noncomputable def clear : Input → K[X][Y]
  | [] => 0
  | t :: l => a.termNum b t * a.den b l + clear l * a.termDen b t

theorem num_coord : coord E a.num = aeval (U E) a.p + aeval (U E) a.q * V E := by
  rw [num, map_add, map_mul, coord_C, coord_C]
  rfl

theorem termDen_ne (ha : a.d ≠ 0) (hb : b.d ≠ 0) (t : ℤ × ℕ × ℕ) :
    coord E (a.termDen b t) ≠ 0 := by
  rw [termDen, map_mul, map_pow, map_pow, coord_C, coord_C]
  exact mul_ne_zero (pow_ne_zero _ (a.denominator_ne E ha)) (pow_ne_zero _ (b.denominator_ne E hb))

theorem den_ne (ha : a.d ≠ 0) (hb : b.d ≠ 0) (l : Input) :
    coord E (a.den b l) ≠ 0 := by
  induction l with
  | nil => simp [den]
  | cons t l ih =>
    rw [show a.den b (t :: l) = a.termDen b t * a.den b l by simp [den], map_mul]
    exact mul_ne_zero (a.termDen_ne b E ha hb t) ih

theorem term_identity (ha : a.d ≠ 0) (hb : b.d ≠ 0) (t : ℤ × ℕ × ℕ) :
    coord E (a.termNum b t) =
      (t.1 : E.FunctionField) * a.value E ^ t.2.1 * b.value E ^ t.2.2 *
        coord E (a.termDen b t) := by
  have hd := a.denominator_ne E ha
  have he := b.denominator_ne E hb
  simp only [termNum, termDen, map_mul, map_pow, map_intCast, num_coord, coord_C, value, div_pow]
  field_simp

theorem clear_identity (ha : a.d ≠ 0) (hb : b.d ≠ 0) (l : Input) :
    coord E (a.clear b l) =
      MvPolynomial.aeval ![a.value E,b.value E] (sparse l) * coord E (a.den b l) := by
  induction l with
  | nil => simp [clear, sparse]
  | cons t l ih =>
    rw [clear, map_add, map_mul, map_mul, a.term_identity b E ha hb, ih,
      show a.den b (t :: l) = a.termDen b t * a.den b l by simp [den], map_mul]
    have hs : sparse (t :: l) = MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 *
        MvPolynomial.X 1 ^ t.2.2 + sparse l := by simp [sparse]
    rw [hs, map_add, map_mul, map_mul, map_pow, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show algebraMap ℤ E.FunctionField t.1 = (t.1 : E.FunctionField) by
      rw [Subsingleton.elim (algebraMap ℤ E.FunctionField) (Int.castRingHom E.FunctionField)]
      rfl]
    ring

theorem test (ha : a.d ≠ 0) (hb : b.d ≠ 0) (l : Input) :
    E.polynomial ∣ a.clear b l ↔
      MvPolynomial.aeval ![a.value E,b.value E] (sparse l) = 0 := by
  rw [← coord_zero, a.clear_identity b E ha hb, mul_eq_zero,
    or_iff_left (a.den_ne b E ha hb l)]

end FracData

def negative (K : Type*) [Field K] (l : Input) : Prop :=
  ∃ (E : Affine K) (a b : FracData K), E.Δ ≠ 0 ∧ a.d ≠ 0 ∧ b.d ≠ 0 ∧
    (a.varying ∨ b.varying) ∧ E.polynomial ∣ a.clear b l

def exclusion (K : Type*) [Field K] (l : Input) : Prop :=
  ∀ E : WeierstrassCurve K, ∀ [_h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField,
    MvPolynomial.aeval ![x,y] (sparse l) = 0 → IsAlgebraic K x ∧ IsAlgebraic K y

theorem negative_iff [IsAlgClosed K] (l : Input) : negative K l ↔ ¬exclusion K l := by
  constructor
  · rintro ⟨E, a, b, hE, ha, hb, hv, ht⟩ hh
    have : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hE⟩
    obtain ⟨hx, hy⟩ := hh E _ _ ((a.test b E ha hb l).mp ht)
    exact hv.elim (fun h => (a.varying_iff E ha).mp h hx)
      (fun h => (b.varying_iff E hb).mp h hy)
  · intro hn
    by_contra hc
    apply hn
    intro E hE x y he
    by_contra hxy
    obtain ⟨a, ha, rfl⟩ := FracData.exists_rep E x
    obtain ⟨b, hb, rfl⟩ := FracData.exists_rep E y
    refine hc ⟨E, a, b, E.isUnit_Δ.ne_zero, ha, hb, ?_, (a.test b E ha hb l).mpr he⟩
    rw [a.varying_iff E ha, b.varying_iff E hb]
    exact not_and_or.mp hxy

end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.Search
section


namespace Conjectures.CenterManuscripts.PlaneHighAux

variable {α : Type} [Primcodable α]

theorem searchBoth (base : α → Bool) (yes no : α × ℕ → Bool) (p : α → Prop)
    (hb : Computable base) (hy : Computable yes) (hn : Computable no)
    (hbase : ∀ a, p a → base a = true)
    (hySpec : ∀ a, base a = true → ((∃ i, yes (a, i) = true) ↔ p a))
    (hnSpec : ∀ a, base a = true → ((∃ i, no (a, i) = true) ↔ ¬ p a)) :
    ∃ f : α → Bool, Computable f ∧ ∀ a, (f a = true ↔ p a) := by
  let stop : α × ℕ → Bool :=
    fun u => cond (base u.1) (yes u || no u) true
  have hc : Computable stop :=
    (hb.comp Computable.fst).cond (Primrec.or.to_comp.comp hy hn) (Computable.const true)
  have hp : ComputablePred (fun u : α × ℕ => stop (u.1, u.2) = true) :=
    ComputablePred.computable_iff.mpr ⟨stop, hc, rfl⟩
  have ht : ∀ a, ∃ i, stop (a, i) = true := by
    intro a
    cases h : base a with
    | false => exact ⟨0, by simp [stop, h]⟩
    | true =>
      by_cases hpa : p a
      · obtain ⟨i, hi⟩ := (hySpec a h).mpr hpa
        exact ⟨i, by simp [stop, h, hi]⟩
      · obtain ⟨i, hi⟩ := (hnSpec a h).mpr hpa
        exact ⟨i, by simp [stop, h, hi]⟩
  let time := fun a => Nat.find (ht a)
  have htime : Computable time :=
    Computable.find (P := fun a i => stop (a, i) = true) hp ht
  refine ⟨fun a => cond (base a) (yes (a, time a)) false,
    hb.cond (hy.comp (Computable.id.pair htime)) (Computable.const false), ?_⟩
  intro a
  cases h : base a with
  | false =>
    have hnp : ¬p a := fun hpa => by simpa [h] using hbase a hpa
    simp [h, hnp]
  | true =>
    simp only [h, Bool.cond_true]
    refine ⟨fun hi => (hySpec a h).mp ⟨_, hi⟩, fun hpa => ?_⟩
    have hi : stop (a, time a) = true := Nat.find_spec (ht a)
    simp only [stop, h, Bool.cond_true, Bool.or_eq_true] at hi
    exact hi.resolve_right fun hno => (hnSpec a h).mp ⟨_, hno⟩ hpa

end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.Reduction
section



namespace Conjectures.CenterManuscripts.PlaneHighAux

abbrev Ground := AlgebraicClosure ℚ

def absolute (l : Input) : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom Ground) (sparse l))

def positive (l : Input) : Prop :=
  ∃ (I : Ideal (PlaneRing Ground)) (_h : I.IsPrime), I ≠ ⊥ ∧
    I = Ideal.span {MvPolynomial.map (Int.castRingHom Ground) (sparse l)} ∧
    obstructionCert Ground (FractionRing (PlaneRing Ground ⧸ I))

theorem positive_sound {l : Input} (h : positive l) : exclusion Ground l := by
  obtain ⟨I, hI, hn, he, hc⟩ := h
  intro E _ x y hz
  exact high_of_cert _ I hn he hc E x y hz

theorem disjoint_checks {l : Input} (h : positive l) : ¬negative Ground l :=
  fun hn => (negative_iff l).mp hn (positive_sound h)

theorem decide_of_checks
    (base : ∃ b : Input → Bool, Computable b ∧ ∀ l, (b l = true ↔ absolute l))
    (yes no : Input × ℕ → Bool) (hy : Computable yes) (hn : Computable no)
    (ys : ∀ l, absolute l → ((∃ i, yes (l, i) = true) ↔ positive l))
    (ns : ∀ l, absolute l → ((∃ i, no (l, i) = true) ↔ negative Ground l))
    (cover : ∀ l, absolute l → exclusion Ground l → positive l) :
    ∃ f : Input → Bool, Computable f ∧ ∀ l, (f l = true ↔ absolute l ∧ exclusion Ground l) := by
  obtain ⟨b, hb, bs⟩ := base
  apply searchBoth b yes no _ hb hy hn (fun l h => (bs l).mpr h.1)
  · intro l hl
    have ha := (bs l).mp hl
    rw [ys l ha]
    exact ⟨fun h => ⟨ha, positive_sound h⟩, fun h => cover l ha h.2⟩
  · intro l hl
    have ha := (bs l).mp hl
    rw [ns l ha, negative_iff, and_iff_right ha]

end Conjectures.CenterManuscripts.PlaneHighAux

end

-- 59069df5ee / PlaneHighDecision.Cover
section




namespace Conjectures.CenterManuscripts.PlaneHighAux

open MvPolynomial IntermediateField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem variable_transcendental [IsAlgClosed K] (p : PlaneRing K) (hp : Irreducible p)
    (v : Fin 2 → F) (hk : RingHom.ker (aeval (R := K) v) = Ideal.span {p}) :
    ∃ i, Transcendental K (v i) := by
  by_contra hn
  have hh (i : Fin 2) : ∃ c : K, p ∣ X i - C c := by
    have ha : IsAlgebraic K (v i) := not_not.mp (fun h => hn ⟨i, h⟩)
    have hb := mem_algebraicClosure_iff.mpr ha
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K F)] at hb
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hb
    refine ⟨c, ?_⟩
    rw [← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker, map_sub, aeval_X,
      aeval_C, sub_eq_zero]
    exact hc.symm
  obtain ⟨a, ha⟩ := hh 0
  obtain ⟨b, hb⟩ := hh 1
  exact no_two_constants p hp a b ha hb

theorem field_cover [IsAlgClosed K] [CharZero K] (p : PlaneRing K) (hp : Irreducible p)
    (v : Fin 2 → F) (hk : RingHom.ker (aeval (R := K) v) = Ideal.span {p})
    (hg : ∀ L : IntermediateField K F, (∀ i, v i ∈ L) → L = ⊤)
    (hn : ¬obstructionCert K F) :
    ∃ (E : WeierstrassCurve K), E.IsElliptic ∧
      ∃ w : Fin 2 → E.toAffine.FunctionField, aeval w p = 0 ∧ ∃ i, Transcendental K (w i) := by
  obtain ⟨i, hi⟩ := variable_transcendental p hp v hk
  have he : aeval v p = 0 := by
    change p ∈ RingHom.ker (aeval (R := K) v)
    rw [hk]
    exact Ideal.subset_span rfl
  have hdep : ¬AlgebraicIndependent K v := by
    intro h
    exact hp.ne_zero ((algebraicIndependent_iff_injective_aeval.mp h)
      (he.trans (map_zero _).symm))
  have : FiniteDimensional K⟮v i⟯ F := finite_of_generators v hdep hg i hi
  have hd := dim_of_finite hi
  obtain ⟨P⟩ := pole_exists hd hi
  obtain ⟨E, hell, ⟨g⟩⟩ := P.low_model hd hn
  refine ⟨E, hell, fun j => g (v j), ?_, i, ?_⟩
  · have hh : (aeval (R := K) (fun j => g (v j))) = g.comp (aeval v) := by
      ext j
      simp
    rw [hh, AlgHom.comp_apply, he, map_zero]
  · exact fun ha => hi ((isAlgebraic_algHom_iff g g.injective).mp ha)

theorem quotient_cover [IsAlgClosed K] [CharZero K] (p : PlaneRing K) (hp : Irreducible p)
    (I : Ideal (PlaneRing K)) [I.IsPrime] (he : I = Ideal.span {p})
    (hn : ¬obstructionCert K (FractionRing (PlaneRing K ⧸ I))) :
    ∃ (E : WeierstrassCurve K), E.IsElliptic ∧
      ∃ w : Fin 2 → E.toAffine.FunctionField, aeval w p = 0 ∧ ∃ i, Transcendental K (w i) := by
  let A := PlaneRing K ⧸ I
  let M := FractionRing A
  let g : PlaneRing K →ₐ[K] M :=
    (IsScalarTower.toAlgHom K A M).comp (Ideal.Quotient.mkₐ K I)
  let v : Fin 2 → M := fun i => g (X i)
  have hv : aeval v = g := by ext i; simp [v]
  apply field_cover p hp v _ _ hn
  · rw [hv, ← he]
    ext a
    rw [RingHom.mem_ker]
    change algebraMap A M (Ideal.Quotient.mk I a) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  · intro L hl
    have ha (a : A) : algebraMap A M a ∈ L := by
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
      change g q ∈ L
      induction q using MvPolynomial.induction_on with
      | C c =>
        rw [← hv, aeval_C]
        exact L.algebraMap_mem c
      | add p q ha hb => rw [map_add]; exact L.add_mem ha hb
      | mul_X p i ha => rw [map_mul]; exact L.mul_mem ha (hl i)
    apply top_unique
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A x
    exact L.div_mem (ha a) (ha b)

theorem positive_complete (l : Input) (ha : absolute l) (he : exclusion Ground l) :
    positive l := by
  let p := MvPolynomial.map (Int.castRingHom Ground) (sparse l)
  have hp : Irreducible p := ha
  let I := Ideal.span ({p} : Set (PlaneRing Ground))
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  refine ⟨I, hI, fun h => hp.ne_zero (Ideal.span_singleton_eq_bot.mp h), rfl, ?_⟩
  by_contra hn
  obtain ⟨E, hell, w, hw, i, hi⟩ := quotient_cover p hp I rfl hn
  have hz : aeval w (sparse l) = 0 := by
    unfold p at hw
    rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom] at hw
    rw [aeval_eq_eval₂Hom, Subsingleton.elim (algebraMap ℤ E.toAffine.FunctionField)
      ((algebraMap Ground E.toAffine.FunctionField).comp (Int.castRingHom Ground))]
    exact hw
  have hw' : ![w 0,w 1] = w := by funext j; fin_cases j <;> rfl
  have h := he E (w 0) (w 1) (by rw [hw']; exact hz)
  fin_cases i
  · exact hi h.1
  · exact hi h.2

theorem dichotomy (l : Input) (ha : absolute l) : positive l ↔ ¬negative Ground l := by
  rw [negative_iff, not_not]
  exact ⟨positive_sound, positive_complete l ha⟩

end Conjectures.CenterManuscripts.PlaneHighAux

end
