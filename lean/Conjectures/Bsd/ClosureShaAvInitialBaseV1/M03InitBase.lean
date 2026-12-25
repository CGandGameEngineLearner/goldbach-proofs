import Conjectures.Bsd.ClosureShaAvInitialBaseV1.M02InitBase

/-!
ClosureShaAvInitialBaseV1 part 3/7 (10 spec modules).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvInitialBaseV1

-- === BEGIN OAI.NumberTheory.Transcendence.Arith.Place.Value ===
section
/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}

namespace FinPlace

variable (v : FinPlace K)

/-- Inverse norm of a uniformizer, i.e. the smallest value > 1. -/
def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹

lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))

lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step

lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'

lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]

lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step

/-- Translate a valuation into a normalized absolute value. -/
def valToReal : ℤᵐ⁰ → ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z : ℝ≥0)

lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _

lemma valToReal_strictMono : StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h

private lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  simp [WithZero.exp, NNReal.coe_zpow, WithZero.log]

@[simp] lemma valToReal_zero : v.valToReal 0 = 0 := rfl

@[simp] lemma valToReal_one : v.valToReal 1 = 1 := by simp [valToReal]

@[simp] lemma valToReal_exp (n : ℤ) : v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n

lemma abv_eq_val (x : K) : v.abv x = v.valToReal (v.valuation K x) := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg, mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz : z = 0
  · simp [hz, zero_pow v.deg_pos.ne']
  rw [← exp_log hz, toNNReal_exp, valToReal_exp, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, step_pow_deg, NNReal.coe_natCast]

lemma abv_eq_step {x : K} (hx : x ≠ 0) :
    v.abv x = v.step ^ log (v.valuation K x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]

lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]

lemma abv_le_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]

lemma exists_abv_eq_step_zpow (n : ℤ) : ∃ x, v.abv x = v.step ^ n := by
  simp_rw [abv_eq_step_zpow_iff]
  exact v.valuation_surjective K _

lemma abv_le_iff (x y : K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val, abv_eq_val, v.valToReal_strictMono.le_iff_le]

lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using v.abv_le_iff x 1

lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)

lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, (v.abv_le_one x).ge_iff_eq]

lemma mem_pow_iff (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]

lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property

lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e : ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp), he]

lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, zpow_neg, zpow_natCast, step_pow_e]

lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)

lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩

end FinPlace

lemma abv_le_one_of_isIntegral {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  let u : Valuation R ℝ≥0 :=
    { toFun := fun x => ⟨w x, w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top

namespace FinPlace

variable (v : FinPlace K)

lemma isEquiv_iff {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, ?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rw [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
    exact hx
  have bw : w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  have aw := (h _).mp ha
  rw [← e, map_mul, bw, mul_one] at aw
  exact aw

lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))

lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)

lemma exists_equiv {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) (hn : w.IsNontrivial) :
    ∃ v : FinPlace K, v.abv.IsEquiv w := by
  have hle (x : 𝓞 K) := abv_le_one_of_isIntegral hw x.property
  let I : Ideal (𝓞 K) :=
    { carrier := {x | w x < 1}
      zero_mem' := by simp, add_mem' := by
        intro x y hx hy
        change w _ < 1
        exact (hw x y).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro a x hx
        change w (↑a * ↑x) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.nonneg _) (hle a)).trans_lt hx }
  have prime : I.IsPrime := by
    constructor
    · exact ((Ideal.eq_top_iff_one I).not).mpr (show ¬w ((1:𝓞 K) : K) < 1 by simp)
    · intro x y h
      change w (↑x * ↑y) < 1 at h
      rw [map_mul] at h
      by_contra! e
      exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))
  have bot : I ≠ ⊥ := by
    intro he
    have aux (x : 𝓞 K) (hx : x ≠ 0) : w x = 1 := by
      refine (hle x).antisymm (not_lt.mp ?_)
      change x ∉ I
      rwa [he, Ideal.mem_bot]
    obtain ⟨z, hz, wz⟩ := hn
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
    rw [map_div₀, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      aux, aux, div_one] at wz
    · exact wz rfl
    · rintro rfl; simp at hz
    · rintro rfl; simp at hz
  let v : FinPlace K := ⟨I, prime, bot⟩
  exact ⟨v, (v.isEquiv_iff hw).mpr fun _ => Iff.rfl⟩

lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x

@[simp] lemma abv_comap (f : K →+* L) (w : FinPlace L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  let u := w.abv.comp f.injective
  have hu : IsNonarchimedean u := by
    intro x y
    change w.abv (f (x+y)) ≤ _
    rw [map_add]
    exact w.isNonarchimedean ..
  have e : (w.comap f).abv = u := by
    apply abv_eq_of_equiv
    · rw [isEquiv_iff _ hu]
      intro y
      rw [mem_comap_asIdeal, ← abv_lt_one_iff]
      rfl
    · rw [resPrime_comap]
      change w.abv (f _) = _
      rw [map_natCast, abv_resPrime]
  rw [e]
  rfl

end FinPlace

namespace PPlace

lemma abv_p (v : PPlace K p) : v.val.abv p = (p : ℝ)⁻¹ := by
  simpa only [v.property] using v.val.abv_resPrime

@[simp] lemma abv_comap (f : K →+* L) (w : PPlace L p) (x : K) :
    (w.comap f).val.abv x = w.val.abv (f x) :=
  FinPlace.abv_comap ..

lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v, hv⟩ := FinPlace.exists_equiv hw ⟨p, by exact_mod_cast h.ne_zero, hl.ne⟩
  have e : v.resPrime.val = p := by
    rw [← v.prime_mem_iff p h, ← FinPlace.abv_lt_one_iff, hv.lt_one_iff]
    simpa
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩

lemma abv_injective :
    Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective

end PPlace

lemma FinPlace.rat_resPrime_injective : Function.Injective (resPrime (K := ℚ)) := by
  intro v w h
  apply HeightOneSpectrum.ext
  refine Ideal.ext fun x => ?_
  let n := Rat.ringOfIntegersEquiv x
  have e : x = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)
  rw [e, intCast_mem, intCast_mem, h]

instance : Subsingleton (PPlace ℚ p) :=
  ⟨fun v w => Subtype.ext (FinPlace.rat_resPrime_injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩

namespace Place

variable (v : Place K)

@[simp] lemma abv_comap (f : K →+* L) (w : Place L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  cases w with
  | inf _ => rfl
  | fin _ => exact FinPlace.abv_comap ..

lemma isNontrivial : v.abv.IsNontrivial := by
  obtain ⟨x, hx⟩ := v.exists_one_lt_abv
  exact ⟨x, v.abv.pos_iff.mp (zero_lt_one.trans hx), hx.ne'⟩

lemma not_isEquiv_fin_inf (w : FinPlace K) (z : InfinitePlace K) :
    ¬w.abv.IsEquiv z.val := by
  intro h
  have hp : z w.resPrime.val < 1 := h.lt_one_iff.mp w.abv_resPrime_lt_one
  rw [InfinitePlace.map_natCast] at hp
  exact hp.not_ge (by exact_mod_cast w.resPrime.property.one_lt.le)

lemma isEquiv_iff_eq (w : Place K) : v.abv.IsEquiv w.abv ↔ v = w := by
  refine ⟨fun h => ?_, by rintro rfl; exact AbsoluteValue.IsEquiv.rfl⟩
  cases v <;> cases w
  · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
  · exact False.elim (not_isEquiv_fin_inf _ _ h.symm)
  · exact False.elim (not_isEquiv_fin_inf _ _ h)
  · exact congrArg fin (FinPlace.eq_of_equiv h)

lemma abv_injective : Function.Injective (abv (K := K)) :=
  fun v w h => (v.isEquiv_iff_eq w).mp (h ▸ AbsoluteValue.IsEquiv.rfl)

lemma ext {v w : Place K} (h : ∀ x, v.abv x = w.abv x) : v = w :=
  abv_injective (AbsoluteValue.ext h)

@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  ext (by simp)

lemma comap_comp {M : Type*} [Field M] [NumberField M]
    (f : L →+* K) (g : M →+* L) : v.comap (f.comp g) = (v.comap f).comap g :=
  ext (by simp)

lemma rat_base_injective : Function.Injective (base (K := ℚ)) := by
  intro v w h
  cases v <;> cases w <;> simp at h
  · exact congrArg inf (Subsingleton.elim ..)
  · exact congrArg fin (FinPlace.rat_resPrime_injective h)

lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply (Set.finite_range (inf (K := K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)

open Filter

lemma eventually_not_isInf : ∀ᶠ v : Place K in cofinite, ¬v.IsInf := by
  simpa [eventually_cofinite] using finite_isInf (K := K)

lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩

lemma eventually_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in cofinite, w.mathlib x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w : FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]

lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)

lemma eventually_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le

lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]

lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)

end Place

lemma FinPlace.abv_lt_step_iff (v : FinPlace K) (x : K) :
    v.abv x < v.step ↔ v.abv x ≤ 1 := by
  refine ⟨?_, fun h => h.trans_lt v.one_lt_step⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [v.abv_eq_step hx]
  generalize log (v.valuation K x) = n
  intro h
  rw [← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step]
  exact Int.le_of_lt_add_one ((zpow_lt_zpow_iff_right₀ v.one_lt_step).mp (by simpa using h))

lemma FinPlace.finite_resPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    {v : FinPlace K | v.resPrime.val = p}.Finite := by
  by_cases h : p.Prime
  · have hf := Place.eventually_iff_fin.mp
      (Place.eventually_one (x := (p : K)) (by exact_mod_cast h.ne_zero))
    apply (Filter.eventually_cofinite.mp hf).subset
    rintro v rfl
    exact v.abv_resPrime_lt_one.ne
  · apply Set.finite_empty.subset
    rintro v rfl
    exact (h v.resPrime.property).elim

instance : Fintype (PPlace K p) :=
  (FinPlace.finite_resPrime K p).fintype

lemma Place.finite_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    {v : Place K | v.base = b}.Finite := by
  cases b with
  | none => exact finite_isInf
  | some p =>
    apply ((FinPlace.finite_resPrime K p.val).image fin).subset
    rintro (_ | w) h
    · cases h
    · exact ⟨w, congrArg Subtype.val (Option.some.inj h), rfl⟩

instance (b : Option Nat.Primes) : Finite {v : Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype

lemma Place.finite_comap (f : K →+* L) (v : Place K) :
    {w : Place L | w.comap f = v}.Finite := by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm

instance : Countable (Place K) :=
  Countable.of_equiv _ (Equiv.sigmaFiberEquiv Place.base)

end OAI.NumberTheory.Transcendence.Arith
end
end
end
-- === END OAI.NumberTheory.Transcendence.Arith.Place.Value ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Modular.Comparison ===
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

variable {S X Y : Type}

/-- Entry is dyadic, of magnitude at most 2^k and denominator dividing
2^k. -/
def Small (k : ℕ) (x : ℚ) : Prop :=
  |x| ≤ 2 ^ k ∧ ∃ a : ℤ, x * 2 ^ k = a

/-- Tensor supplied by local multipliers (one per site), dyadic with
controlled height. -/
def Pure (k : ℕ) (L : Layout S X) (t : X → ℚ) : Prop :=
  ∃ f : S → X → ℚ, (∀ s, L.At s (f s)) ∧ (∀ s x, Small k (f s x)) ∧
    ∀ x, t x = ∏ᶠ s, f s x

/-- Sum of at most 2^r pure tensors. For an output-input *kernel*, this
means summing over r broadcast bits (padding with zeros as necessary)
and using local matrices depending on the broadcast index. Equivalently,
apply local maps to copies of the input tensor in disjoint blocks at each
site (a direct sum of copies). -/
def Mixture (k r : ℕ) (L : Layout S X) (t : X → ℚ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (z : I → X → ℚ),
    Fintype.card I ≤ 2 ^ r ∧ (∀ i, Pure k L (z i)) ∧
      ∀ x, t x = ∑ i, z i x

/-- e belongs to `2^b ℤ + [-2⁻ᵇ,2⁻ᵇ]`. -/
def Error (b : ℕ) (e : ℚ) : Prop :=
  ∃ z : ℤ, |e - 2 ^ b * z| ≤ (2 ^ b)⁻¹

/-- Kernel application (output index first). -/
def applyK (f : X × Y → ℚ) (u : Y → ℚ) (x : X) : ℚ :=
  ∑ᶠ y, f (x,y) * u y

/-- t can be obtained approximately from u via a mixture. -/
def Approx (b k r : ℕ) (L : Layout S X) (t : X → ℚ)
    (M : Layout S Y) (u : Y → ℚ) : Prop :=
  ∃ f : X × Y → ℚ, Mixture k r (L.prod M) f ∧
    ∀ x, Error b (t x - applyK f u x)

/-- Modular comparison, `t ≼ u`.

Simultaneously increase requested error bit rate and decrease broadcast bit
rate via a single parameter, cofinally; use of integer parts in the exponent
doesn't affect the relation.

On integral tensors, this is directly the comparison in the synthesis. We
define it also on rational tensors for convenience (we will prove compatibility
with rational restriction equivalence, in particular with scaling to integral
representatives).
-/
def Comparison (L : Layout S X) (t : X → ℚ)
    (M : Layout S Y) (u : Y → ℚ) : Prop :=
  ∀ c : ℕ, 0 < c → ∃ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
    Approx (c * n) (k * n) (n / c) (L.pow n) (tpow t n) (M.pow n) (tpow u n)

end OAI.NumberTheory.RankCircuits.Modular
end
end
end
-- === END OAI.NumberTheory.RankCircuits.Modular.Comparison ===

-- === BEGIN OAI.NumberTheory.Transcendence.Tensor.Layout.Basic ===
section
/-! # Layout operations, locality and product decomposition -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' S'' X Y Z I K : Type}
variable {A : I → Type}
variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))

/-! ## Supports -/

theorem supp_atom (s : S) (X : Type) : (atom s X).supp ⊆ {s} := by
  rintro t ⟨x,y,h⟩
  change t = s
  exact Classical.byContradiction fun h' => h fun e => (h' e).elim

theorem supp_prod : (L.prod M).supp ⊆ L.supp ∪ M.supp := by
  rintro s ⟨x,y,h⟩
  by_cases h1 : L.rel s x.1 y.1
  · exact Or.inr ⟨x.2, y.2, fun h2 => h ⟨h1,h2⟩⟩
  · exact Or.inl ⟨x.1, y.1, h1⟩

theorem supp_pi : (pi D).supp ⊆ ⋃ i, (D i).supp := by
  rintro s ⟨x,y,h⟩
  rw [rel_pi] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Set.mem_iUnion.mpr ⟨i, x i, y i, hi⟩

theorem supp_pow (n : ℕ) : (L.pow n).supp ⊆ L.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.rfl)

@[simp]
theorem supp_comap (e : Y ≃ X) : (L.comap e).supp = L.supp := by
  ext s
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨e.symm x, e.symm y, by simpa⟩

@[simp]
theorem supp_map (f : S → S') : (L.map f).supp = f '' L.supp := by
  ext t
  constructor
  · rintro ⟨x,y,h⟩
    rw [rel_map] at h
    obtain ⟨s,hs⟩ := not_forall.mp h
    obtain ⟨he, hn⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x,y,hn⟩, he⟩
  · rintro ⟨s,⟨x,y,h⟩,rfl⟩
    exact ⟨x,y, fun h' => h (h' s rfl)⟩

theorem subsingleton_of_supp {L : Layout S X} (h : L.supp = ∅) : Subsingleton X :=
  ⟨fun x y => L.separate fun _ => L.rel_of_notMem (by simp [h]) x y⟩

/-- Support sites can be told apart by their agreement tests. -/
theorem injOn_rel : Set.InjOn L.rel L.supp := by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  obtain ⟨z,hz⟩ := L.glue x fun i => if i = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have ht : L.rel s z y := by rw [e]; simpa [Ne.symm hne] using hz t
  exact h (L.trans (L.symm hs) ht)

theorem finite_supp [Finite X] : L.supp.Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _) L.injOn_rel

/-! ## Map identities -/

@[simp] theorem map_id : L.map id = L := by
  apply Layout.ext; intro s x y
  simp

theorem map_comp (f : S → S') (g : S' → S'') : L.map (g ∘ f) = (L.map f).map g := by
  apply Layout.ext; intro s x y
  constructor
  · intro h t ht u hu
    exact h u ((congrArg g hu).trans ht)
  · intro h u hu
    exact h (f u) hu u rfl

@[simp]
theorem map_atom (s : S) (X : Type) (f : S → S') :
    (atom s X).map f = atom (f s) X := by
  apply Layout.ext; intro t x y
  constructor
  · exact fun h e => h s e.symm rfl
  · intro h u e e'
    exact h (e.symm.trans (congrArg f e'))

@[simp]
theorem map_prod (f : S → S') :
    (L.prod M).map f = (L.map f).prod (M.map f) := by
  apply Layout.ext; intro s x y
  exact ⟨fun h => ⟨fun t e => (h t e).1, fun t e => (h t e).2⟩,
    fun h t e => ⟨h.1 t e, h.2 t e⟩⟩

@[simp]
theorem map_pi (f : S → S') :
    (pi D).map f = pi (fun i => (D i).map f) := by
  apply Layout.ext; intro s x y
  exact ⟨fun h i t e => h t e i, fun h t e i => h i t e⟩

@[simp]
theorem map_comap (f : S → S') (e : Y ≃ X) :
    (L.comap e).map f = (L.map f).comap e := by
  apply Layout.ext; intro _ _ _; exact Iff.rfl

theorem map_congr {f g : S → S'} (h : Set.EqOn f g L.supp) : L.map f = L.map g := by
  apply Layout.ext; intro s x y
  constructor
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).trans e)
    · exact L.rel_of_notMem ht x y
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).symm.trans e)
    · exact L.rel_of_notMem ht x y

theorem rel_map_of_injective (f : S → S') (hf : Function.Injective f) (s : S) (x y : X) :
    (L.map f).rel (f s) x y ↔ L.rel s x y :=
  ⟨fun h => h s rfl, fun h _ e => (hf e).symm ▸ h⟩

/-! ## Local maps -/

theorem local_id : L.Local L id := fun _ _ _ => id

theorem local_const (y : Y) : L.Local M (fun _ => y) := fun s _ _ _ => M.refl s y

theorem local_fst : (L.prod M).Local L Prod.fst := fun _ _ _ h => h.1

theorem local_snd : (L.prod M).Local M Prod.snd := fun _ _ _ h => h.2

theorem local_eval (i : I) : (pi D).Local (D i) (fun x => x i) := fun _ _ _ h => h i

theorem local_comap (e : Y ≃ X) : (L.comap e).Local L e := fun _ _ _ => id

theorem local_comap_symm (e : Y ≃ X) : L.Local (L.comap e) e.symm := by
  intro s x y h
  simpa

theorem local_atom_iff (s : S) (f : X → Y) : L.Local (atom s Y) f ↔ L.At s f := by
  constructor
  · exact fun h x y e => h s e rfl
  · rintro h _ _ _ e rfl
    exact h _ _ e

theorem at_atom (s : S) (f : X → Y) : (atom s X).At s f :=
  fun _ _ e => congrArg f (e rfl)

section
variable {L M N D}

theorem At.local_atom {s : S} {f : X → Y} (h : L.At s f) : L.Local (atom s Y) f :=
  (L.local_atom_iff s f).mpr h

theorem Local.comp {g : Y → Z} {f : X → Y} (hg : M.Local N g) (hf : L.Local M f) :
    L.Local N (fun x => g (f x)) :=
  fun s _ _ e => hg s (hf s e)

theorem At.pull {s : S} {g : Y → K} {f : X → Y} (hg : M.At s g) (hf : L.Local M f) :
    L.At s (fun x => g (f x)) :=
  fun _ _ e => hg _ _ (hf s e)

theorem At.then_apply {s : S} {f : X → Y} (hf : L.At s f) (g : Y → Z) :
    L.At s (fun x => g (f x)) := fun _ _ e => congrArg g (hf _ _ e)

theorem Local.prod {f : X → Y} {g : X → Z} (hf : L.Local M f) (hg : L.Local N g) :
    L.Local (M.prod N) (fun x => (f x, g x)) :=
  fun s _ _ e => ⟨hf s e, hg s e⟩

theorem local_pi {f : X → ∀ i, A i} (h : ∀ i, L.Local (D i) (fun x => f x i)) :
    L.Local (pi D) f :=
  fun s _ _ e i => h i s e

theorem Local.map {f : X → Y} (h : L.Local M f) (g : S → S') :
    (L.map g).Local (M.map g) f := fun _ _ _ e s es => h s (e s es)

theorem At.map {s : S} {f : X → K} (h : L.At s f) (g : S → S') :
    (L.map g).At (g s) f := fun _ _ e => h _ _ (e s rfl)

/-- An injective local function also reflects agreement at each site. -/
theorem Local.rel_iff {f : X → Y} (h : L.Local M f) (hf : Function.Injective f)
    (s : S) (x y : X) :
    M.rel s (f x) (f y) ↔ L.rel s x y := by
  refine ⟨?_, fun e => h s e⟩
  intro e
  classical
  obtain ⟨z,hz⟩ := L.glue x fun t => if t = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have he : f z = f y := by
    apply M.separate
    intro t
    by_cases et : t = s
    · subst t
      exact M.trans (h s hs) e
    · apply h t
      simpa [et] using hz t
  rw [← hf he]
  exact L.symm hs

theorem Local.symm {e : X ≃ Y} (h : L.Local M e) : M.Local L e.symm := by
  intro s x y he
  simpa [← h.rel_iff e.injective]

theorem local_equiv_iff (e : X ≃ Y) : L.Local M e ↔ L = M.comap e := by
  constructor
  · intro h
    apply Layout.ext; intro s x y
    exact (h.rel_iff e.injective s x y).symm
  · rintro rfl
    exact M.local_comap e

end

/-! ## Decomposition into site indices -/

def setoid (s : S) : Setoid X := ⟨_, L.equivalence s⟩

/-- The actual index at one site: quotient by agreement there. -/
abbrev Leg (s : S) := Quotient (L.setoid s)

def coord (s : S) (x : X) : L.Leg s := Quotient.mk _ x

@[simp]
theorem coord_eq_iff (s : S) (x y : X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩

theorem coord_surjective (s : S) : Function.Surjective (L.coord s) :=
  Quotient.mk_surjective

theorem at_coord (s : S) : L.At s (L.coord s) := fun x y => (L.coord_eq_iff s x y).mpr

variable {L} in
def At.lift {s : S} {f : X → K} (h : L.At s f) : L.Leg s → K :=
  Quotient.lift f h

variable {L} in
@[simp]
theorem At.lift_coord {s : S} {f : X → K} (h : L.At s f) (x : X) :
    h.lift (L.coord s x) = f x := rfl

theorem coord_out (s : S) (x : L.Leg s) : L.coord s x.out = x :=
  Quotient.out_eq _

instance [Nonempty X] (s : S) : Nonempty (L.Leg s) :=
  ⟨L.coord s (Classical.arbitrary X)⟩

/-- Product decomposition, explicit when the format is nonempty. -/
def legEquiv [Nonempty X] : X ≃ ∀ s, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    constructor
    · intro x y e
      exact L.separate fun s => (L.coord_eq_iff s x y).mp (congrFun e s)
    · intro f
      obtain ⟨x,hx⟩ := L.glue (Classical.arbitrary X) fun s => (f s).out
      exact ⟨x, funext fun s =>
        ((L.coord_eq_iff s ..).mpr (hx s)).trans (L.coord_out s _)⟩)

@[simp] theorem legEquiv_apply [Nonempty X] (x : X) (s : S) :
    L.legEquiv x s = L.coord s x := rfl

/-- Decomposition over a site subset containing the support. -/
def legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    X ≃ ∀ s : B, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    classical
    constructor
    · intro x y e
      apply L.separate
      intro s
      by_cases hs : s ∈ L.supp
      · exact (L.coord_eq_iff s x y).mp (congrFun e ⟨s,hB hs⟩)
      · exact L.rel_of_notMem hs x y
    · intro f
      let g (s : S) : L.Leg s := if hs : s ∈ B then f ⟨s,hs⟩ else Classical.arbitrary _
      obtain ⟨x,e⟩ := L.legEquiv.surjective g
      exact ⟨x, funext fun s => by simpa [g, s.property] using congrFun e s.val⟩)

@[simp] theorem legEquivOn_apply [Nonempty X] (B : Set S) (hB : L.supp ⊆ B)
    (x : X) (s : B) :
    L.legEquivOn B hB x s = L.coord s x := rfl

theorem local_legEquiv [Nonempty X] :
    L.Local (pi fun s => atom s (L.Leg s)) L.legEquiv :=
  local_pi (fun s => (L.at_coord s).local_atom)

theorem local_legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    L.Local (pi fun s : B => atom (s:S) (L.Leg s)) (L.legEquivOn B hB) :=
  local_pi (fun s => (L.at_coord s).local_atom)

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end
-- === END OAI.NumberTheory.Transcendence.Tensor.Layout.Basic ===

-- === BEGIN OAI.NumberTheory.Transcendence.Tensor.Price ===
section
/-!
# Tensor price bounds

We use a **synthetic supply** predicate `TP` for tensor price upper bounds,
rather than committing to a particular dual price function.

Roughly, `TP L T p` means that tensor powers can be supplied by short sums of
wire networks at asymptotic cost at most `p` per copy. This is deliberately a
weak requirement. Each summand can have its own wires, cost allocation,
auxiliary sites and local tensors. Restrictions are exact but the magnitudes
and fields of definition of coefficients are not controlled.

This module defines the predicate and associated data. Rules (including
sharp sum bounds) and obstructions are developed separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {S X : Type}

/-- Format size in bits. For empty (or infinite) types this defaults to 0. -/
def bits (X : Type) : ℝ := Real.logb 2 (Nat.card X)

/-- Half the perimeter. -/
def perim3 [Dist S] (a b c : S) := (dist a b + dist b c + dist c a)/2

structure Wires (S : Type) where
  E : Type
  [finE : Fintype E]
  src : E → S
  dst : E → S
  alphabet : E → Type
  [finA : ∀ i, Fintype (alphabet i)]
  [nonempty : ∀ i, Nonempty (alphabet i)]

instance instWiresFinE {S : Type} (W : Wires S) : Fintype W.E := W.finE
instance instWiresFinA {S : Type} (W : Wires S) (i : W.E) : Fintype (W.alphabet i) := W.finA i
instance instWiresNonempty {S : Type} (W : Wires S) (i : W.E) : Nonempty (W.alphabet i) := W.nonempty i

namespace Wires

variable (W : Wires S)

abbrev Index := ∀ i, W.alphabet i × W.alphabet i

def layout : Layout S W.Index :=
  Layout.pi fun i => Layout.wire (W.src i) (W.dst i) (W.alphabet i)

def tensor (K : Type) [CommSemiring K] : W.Index → K :=
  tpi fun i => wire (W.alphabet i) K

def cost [Dist S] : ℝ :=
  ∑ i, dist (W.src i) (W.dst i) * bits (W.alphabet i)

end Wires

variable [Dist S]

/-- Exact restriction of wires costing at most `p`. -/
def Supply (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∃ W : Wires S, W.cost ≤ p ∧ W.layout.Res (W.tensor ℂ) L T

/-- Short sum of exact supplies; `r` is the log-cardinality budget (bits). -/
def ShortSupply (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (U : I → X → ℂ),
    (Fintype.card I : ℝ) ≤ (2 : ℝ)^r ∧ (∀ i, Supply L (U i) p) ∧ T = ∑ i, U i

/-- Tensor price upper bound, via asymptotic supply. -/
def TP (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ShortSupply (L.pow n) (tpow T n) ((p + ε) * n) (ε * n)

/-- Upper bound on price per bit to share a label among sites in `A`. -/
structure Width (A : Set S) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  tp {I : Type} [Finite I] (f : I → S) (hf : ∀ i, f i ∈ A)
    (X : Type) [Finite X] :
    TP (Layout.shared f X) (shared I X ℂ) (w * bits X)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end
-- === END OAI.NumberTheory.Transcendence.Tensor.Price ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Prism ===
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField IsLocalRing
variable {K : Type} [Field K] [NumberField K]
  {p : Nat.Primes} {J : ℤ} {v : FinEmb K p}

abbrev WPrism.Shift (J : ℤ) := {j : ℤ // j ≤ J}
abbrev WPrism.Node (K : Type) [Field K] [NumberField K] (J : ℤ) :=
  Shift J × Gal(K/ℚ)

open WPrism
structure PrismRaw (v : FinEmb K p) (J : ℤ) where
  R : Type
  [ring : CommRing R]
  [isDomain : IsDomain R]
  [localRing : IsLocalRing R]
  u : R
  μ : ℝ
  map : R →+* Ainf p
  e : WPrism.Shift J → ℕ
  Xi : WPrism.Shift J → R
  β : WPrism.Node K J → Over K R
  c : WPrism.Node K J → WPrism.Node K J → ℕ

namespace PrismRaw

instance instPrismRing (P : PrismRaw v J) : CommRing P.R := P.ring
instance instPrismDom (P : PrismRaw v J) : IsDomain P.R := P.isDomain
instance instPrismLoc (P : PrismRaw v J) : IsLocalRing P.R := P.localRing

variable (P : PrismRaw v J)
abbrev T := Over K P.R
abbrev U : P.T := Over.ofL K P.u
def q := Nat.card (P.R ⧸ maximalIdeal P.R)


def ζ (j : Shift J) : P.R →+* Cp p := (W.ghost j.val).comp P.map

def changeColor (v : FinEmb K p) (σ : Gal(K/ℚ)) : FinEmb K p :=
  v.comp σ.toAlgHom.toRingHom

def eval (i : Node K J) : P.T →+* Cp p :=
  Over.lift (P.ζ i.1) ((changeColor v i.2).comp (algebraMap _ _))

@[simp] lemma eval_ofL (i : Node K J) (x : P.R) :
    P.eval i (Over.ofL K x) = P.ζ i.1 x := Over.lift_ofL ..

@[simp] lemma eval_ofR (i : Node K J) (x : 𝓞 K) :
    P.eval i (Over.ofR _ x) = v (i.2 x) := Over.lift_ofR ..

end PrismRaw

structure WPrism (v : FinEmb K p) (J : ℤ) extends PrismRaw v J where
  q_gt : 1 < toPrismRaw.q
  p_prime : Prime (p.val : toPrismRaw.R)
  u_prime : Prime toPrismRaw.u
  p_ndvd : ¬ (p.val : toPrismRaw.R) ∣ toPrismRaw.u
  u_ndvd : ¬ toPrismRaw.u ∣ (p.val : toPrismRaw.R)
  maximal : maximalIdeal toPrismRaw.R = Ideal.span {(p.val : toPrismRaw.R), toPrismRaw.u}
  μ_pos : 0 < toPrismRaw.μ
  teich : W.IsTeich (toPrismRaw.map toPrismRaw.u)
  teich_norm : ‖W.ghost 0 (toPrismRaw.map toPrismRaw.u)‖ = Real.exp (-toPrismRaw.μ)
  e_pos (j) : 0 < toPrismRaw.e j
  e_mul (j) : toPrismRaw.e j * toPrismRaw.μ = (p.val : ℝ) ^ (-j.val) * Real.log p.val

  ζ_lifts (j : Shift J) (x : K) (hx : ‖v x‖ ≤ 1) : ∃ r, toPrismRaw.ζ j r = v x
  /-- Exact equation. -/
  Xi_eq (j) : ∃ a b : R, IsUnit a ∧ IsUnit b ∧
    Xi j = p.val * a - u ^ e j * b
  prod_beta (j) : ∏ σ, β (j,σ) = Over.ofL K (Xi j)
  beta_reg (i) : IsRegular (β i)
  beta_dvd (i x) : β i ∣ x ↔ toPrismRaw.eval i x = 0
  U_not (i) : ¬ β i ∣ toPrismRaw.U
  p_not (i) : ¬ β i ∣ (p.val : toPrismRaw.T)
  beta_unit (i x) (h : ‖toPrismRaw.eval i x‖ = 1) :
    ∃ y, β i ∣ x*y - 1
  beta_card (i) : Nat.card (toPrismRaw.T ⧸ Ideal.span {β i, toPrismRaw.U}) = toPrismRaw.q
  c_eq {i k} (hne : i ≠ k) : ∃ a : R, IsUnit a ∧
    β i ∣ β k - toPrismRaw.U ^ c i k * Over.ofL K a
  c_symm (i k) : c i k = c k i
  c_self (i) : c i i = 0
  c_sum (j σ) : (∑ τ, (c (j,σ) (j,τ) : ℝ)) * μ =
    (p.val : ℝ) ^ (-j.val) * diffLog K p
  c_sum_ne (j σ j') (hne : j ≠ j') :
    ∑ τ, c (j,σ) (j',τ) = e (max j j')

  /-- Colliding branches couple via arithmetic Frobenius. -/
  c_residue {i k} (h : 0 < c i k) (m : ℕ) (hm : k.1.val = i.1.val + m)
    (x : K) (hx : ‖v (i.2 x)‖ ≤ 1) :
    ‖v (k.2 x) - v (i.2 x) ^ (p.val ^ m)‖ < 1
  c_norm {i k} (h : 0 < c i k) (x : K) : ‖v (k.2 x)‖ = ‖v (i.2 x)‖
  c_frob (hu : Unram K p) {i k} (h : 0 < c i k) (m : ℕ) (hm : k.1.val = i.1.val + m) :
    k.2 = frobeniusAt v ^ m * i.2
  /-- Positive different is not too tiny. -/
  ram_lb (h : ¬ Unram K p) : Real.log p.val / 2 ≤ diffLog K p

/-- Existence goals. -/
class PrismAPI : Prop where
  fine {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
    (v : FinEmb K p) (J : ℤ) (ε : ℝ) (h : 0 < ε) :
    ∃ P : WPrism v J, P.μ < ε
  local_frac {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) (x : K) (hx : ‖v x‖ ≤ 1) :
    ∃ a b : 𝓞 K, ‖v a‖ = 1 ∧ (a : K) * x = b


namespace WPrism
variable (P : WPrism v J)

lemma beta_prime (i) : Prime (P.β i) := by
  have : Nontrivial P.T := (P.eval i).domain_nontrivial
  refine ⟨(P.beta_reg i).ne_zero, ?_, ?_⟩
  · intro h; exact P.p_not i (h.dvd)
  · intro a b; simp [P.beta_dvd]

lemma eval_beta_ne_zero {i k} (hne : i ≠ k) : P.eval i (P.β k) ≠ 0 := by
  obtain ⟨a,ha,h⟩ := P.c_eq hne
  rw [P.beta_dvd, map_sub, sub_eq_zero] at h
  rw [h, map_mul, map_pow]
  exact mul_ne_zero (pow_ne_zero _ ((P.beta_dvd ..).not.mp (P.U_not _)))
    ((ha.map _).map _).ne_zero

lemma beta_ndvd {i k} (hne : i ≠ k) : ¬ P.β i ∣ P.β k :=
  (P.beta_dvd ..).not.mpr (P.eval_beta_ne_zero hne)


lemma nat_unit (n : ℕ) (h : ¬ p.val ∣ n) : IsUnit (n : P.R) := by
  rw [← notMem_maximalIdeal]
  intro hn
  have hp : (p.val : P.R) ∈ maximalIdeal P.R := not_not.mp (mt notMem_maximalIdeal.mp P.p_prime.not_isUnit)
  have hc := (p.prop.coprime_iff_not_dvd.mpr h).isCoprime.map (Int.castRingHom P.R)
  simp only [map_natCast] at hc
  obtain ⟨a,b,h⟩ := hc
  exact (notMem_maximalIdeal.mpr isUnit_one) (h ▸ add_mem (Ideal.mul_mem_left _ _ hp)
    (Ideal.mul_mem_left _ _ hn))

lemma c_unram (hu : Unram K p) (j : Shift J) (σ τ : Gal(K/ℚ)) :
    P.c (j,σ) (j,τ) = 0 := by
  by_contra! h
  have eq := P.c_frob hu (Nat.pos_of_ne_zero h) 0 (by simp)
  have : τ = σ := by simpa using eq
  exact h (by rw [this, P.c_self])

lemma c_unram_lt (hu : Unram K p) {j j' : Shift J} (hlt : j < j')
    (m : ℕ) (hm : j'.val = j.val + m) (σ : Gal(K/ℚ)) :
    P.c (j,σ) (j',frobeniusAt v ^ m * σ) = P.e j' := by
  have h := P.c_sum_ne j σ j' hlt.ne
  rw [max_eq_right hlt.le, Finset.sum_eq_single (frobeniusAt v ^ m * σ)] at h
  · exact h
  · intro τ _ hn
    by_contra! hc
    exact hn (P.c_frob hu (Nat.pos_of_ne_zero hc) m hm)
  · simp

end WPrism
end OAI.NumberTheory.RankCircuits
end
end
end
-- === END OAI.NumberTheory.RankCircuits.Prism ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Config.Cost ===
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Config

open NumberField

/-- Which cost. -/
inductive Flavor (K : Type) [Field K] where
  | cold
  | fin (v : FinPlace K)
  | arch (σ : Arch K)

variable {K : Type} [Field K]

/-- Nonarchimedean (cold or finite). -/
inductive Flavor.NA : Flavor K → Prop where
  | cold : NA .cold
  | fin {v} : NA (.fin v)

/-- A bound for arch excesses, additive in sensors.
`fee` depends only on band and read function. -/
structure Fees (K : Type) [Field K] where
  fee {α : Type} [Finite α] [Nonempty α] (b : Band) (x : α → 𝓞 K) : ℝ
  nonneg {α : Type} [Finite α] [Nonempty α] (b : Band) (x : α → 𝓞 K) : 0 ≤ fee b x

def Fees.total {S : Scene} {α : Type} [Finite α] [Nonempty α] (f : Fees K)
    (x : Config S K α) : ℝ :=
  (x.sensors.map (fun z => f.fee z.band z.read)).sum

/-- Exponential-law expectation with rate a. -/
def expAvg (a : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioi (0:ℝ), a * Real.exp (-a*x) * g x


open Filter

section Cluster
variable {α B I : Type} [Fintype I]

/-- Sensor cluster (and behind record at −s). -/
def cluster (S : Scene) (b : I → Band) (z : I → α → 𝓞 K) (s : ℝ) : Config S K α :=
  record 0 id + record (S.core (-s)) id + ∑ i, mask (b i) (z i) 0 s

def Gauge (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Set.Ici 0) ∧ ∃ C : ℝ, ∀ x ≥ 0, |g x| ≤ C*(1+x)

/-- Arch cluster certificate. -/
structure Cert (b : I → Band) (z : I → α → 𝓞 K)
    (u : α → B) (σ : Arch K) (d : ℝ) where
  reach : ℝ
  theta : ℝ
  g : I → ℝ → ℝ
  h : I → ℝ → ℝ
  gauge_g (i) : Gauge (g i)
  gauge_h (i) : Gauge (h i)
  factor (M : ℝ) (ε : ℝ) (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∃ (C : I → α → ℕ → ℕ → ℂ)
      (L : I → B → ℕ → ℕ → ℂ) (R : I → α → ℕ → ℕ → ℂ),
      (∀ i x (j k : ℕ),
        (j.choose k : ℂ) * σ (z i x) ^ (j - k) =
        ∑ p ∈ Finset.range (j+1), ∑ q ∈ Finset.range (k+1),
          C i x p q * L i (u x) j p * R i x k q) ∧

      (∀ x (p q : I → ℕ), (∀ i, p i ≤ M*t) → (∀ i, q i ≤ M*t) →
        ‖∏ i, C i x (p i) (q i)‖ ≤ Real.exp (t*(theta + ε))) ∧
      (∀ i x (j p : ℕ), p ≤ j → j ≤ M*t →
        ‖L i (u x) j p‖ ≤ Real.exp (d*(b i).a*(j-p) + t*(g i (j/t) + ε))) ∧
      (∀ i x (k q : ℕ), q ≤ k → k ≤ M*t →
        ‖R i x k q‖ ≤ Real.exp (reach*(k-q) + t*(h i (k/t) + ε)))

def Cert.bound {b : I → Band} {z : I → α → 𝓞 K} {u : α → B}
    {σ : Arch K} {d : ℝ} (c : Cert b z u σ d) : ℝ :=
  c.theta + ∑ i, (expAvg (b i).a (c.g i) + expAvg (b i).b (c.h i))

end Cluster

/-- Log cardinality of readings. -/
def rangeLog {α : Type} {B : Type*} (f : α → B) : ℝ := Real.log (Nat.card (Set.range f))

/-- Configuration costs. -/
structure Costs (S : Scene) (K : Type) [Field K] [NumberField K] where
  cost {α : Type} [Finite α] [Nonempty α] (v : Flavor K) (x : Config S K α) : ℝ
  nonneg {α : Type} [Finite α] [Nonempty α] (v) {x : Config S K α} (hx : x.Valid) :
    0 ≤ cost v x
  prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (v) {x : Config S K α} {y : Config S K β} (hx : x.Valid) (hy : y.Valid) :
    cost v (x.prod y) = cost v x + cost v y
  pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (v) {x : Config S K α} (hx : x.Valid) (e : β ≃ α) :
    cost v (Config.pull e x) = cost v x
  mono {α : Type} [Finite α] [Nonempty α] (v) {x y : Config S K α}
    (hx : x.Valid) (hy : y.Good) :
    cost v x ≤ cost v (x + y)
  free {α : Type} [Finite α] [Nonempty α] (v) {x : Config S K α} (hx : x.Valid)
    {p : S.Site} {B : Type} {f : α → B} (h : x.Holds p f) :
    cost v (x + record p f) = cost v x

  shift {α : Type} [Finite α] [Nonempty α] (v) {x : Config S K α} (hx : x.Valid) (c : ℝ) :
    cost v (Config.shift c x) = cost v x
  convex {α : Type} [Finite α] [Nonempty α] (v) {x y z : Config S K α}
    (hx : x.Valid) (hy : y.Valid) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hz : Mix t x y z) :
    cost v z ≤ (1-t)*cost v x + t*cost v y
  move {α : Type} [Finite α] [Nonempty α] (v) {x : Config S K α}
    {p q : S.Site} {d} (h : Scene.Step p q d) {B : Type} {f : α → B}
    (hx : (x + record p f).Valid) :
    cost v (x + record q f) ≤ cost v (x + record p f) + d * rangeLog f
  diag {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v) (α : Type) [Finite α] [Nonempty α] (a : S.Apt E)
    {s : Finset (FloorSpace E)} (hs : s.Nonempty) :
    cost v (∑ p ∈ s, record (a.site p) (@id α)) = gwidth s * Real.log (Nat.card α)
  pair (v) (α : Type) [Finite α] [Nonempty α] {p q : S.Site} {d} (h : Scene.Step p q d) :
    cost v (record p (@id α) + record q id) = d * Real.log (Nat.card α)

  copy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {α : Type} [Finite α] [Nonempty α]
    {v : Flavor K} (hv : v.NA) {x : Config S K α} (hx : x.Valid) (a : S.Apt E)
    {s r : Finset (FloorSpace E)} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ p ∈ s, x.Holds (a.site p) f) :
    cost v (x + ∑ p ∈ r, record (a.site p) f)
      ≤ cost v x + (gwidth r - gwidth s) * rangeLog f
  held_sensor {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : Config S K α} (hx : x.Valid) {z : Sensor K α} (hz : 0 ≤ z.size)
    (h : x.Holds (S.core z.plus) z.read) :
    cost v (x + sensor z) = cost v x
  mask_zero {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : Config S K α} (hx : x.Valid) (b f c) :
    cost v (x + mask b f c 0) = cost v (x + record (S.core c) f)
  scale {α : Type} [Finite α] [Nonempty α] {x : Config S K α} (hx : x.Valid)
    {t : ℝ} (ht : 0 ≤ t) : cost .cold (Config.scale t x) = t * cost .cold x
  arch_held {α : Type} [Finite α] [Nonempty α] {x : Config S K α} (hx : x.Valid)
    {z : Sensor K α} (hz : 0 ≤ z.size) (h : x.Holds (S.core z.plus) z.read)
    {σ : Arch K} {β : ℝ} (hβ : 1 ≤ β)
    (hb : ∀ i, β + Real.log (max 1 ‖σ (z.read i)‖) ≤ z.size * z.band.a) :
    cost (.arch σ) (x + sensor z) ≤ cost (.arch σ) x + 100 * Real.exp (-β) / z.band.a
  fees : Fees K
  fin_le {α : Type} [Finite α] [Nonempty α] {x : Config S K α}
    (hx : x.Valid) (v : FinPlace K) : cost (.fin v) x ≤ cost .cold x
  arch_le {α : Type} [Finite α] [Nonempty α] {x : Config S K α}
    (hx : x.Valid) (σ : Arch K) : cost (.arch σ) x ≤ cost .cold x + fees.total x
  pf {α : Type} [Finite α] [Nonempty α] {x : Config S K α} (hx : x.Valid)
    (s : Finset (FinPlace K)) :
    ∑ v ∈ s, (cost .cold x - cost (.fin v) x) ≤ ∑ σ, (cost (.arch σ) x - cost .cold x)
  cert {α B I : Type} [Finite α] [Nonempty α] [Fintype I]
    {b : I → Band} {z : I → α → 𝓞 K} {u : α → B} {σ : Arch K} {d : ℝ}
    (hd : 0 < d) (c : Cert b z u σ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop,
      cost (.arch σ) (cluster S b z s + record (S.core d) u)
        ≤ s * (Real.log (Nat.card α) + ∑ i, (b i).rate) + d * rangeLog u + c.bound + ε

end OAI.NumberTheory.RankCircuits.Config
end
end
end
-- === END OAI.NumberTheory.RankCircuits.Config.Cost ===

-- === BEGIN OAI.NumberTheory.EllipticRank.Star.Hub ===
section
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

/-- A star of rays with directions `ρ`. -/
structure Hub (ρ : Type) [Zero ρ] where
  radius : ℝ
  dir : ρ
  radius_nonneg : 0 ≤ radius
  dir_zero : radius = 0 → dir = 0

namespace Hub

lemma ext {ρ : Type} [Zero ρ] {x y : Hub ρ} (h1 : x.radius = y.radius) (h2 : x.dir = y.dir) : x = y := by cases x; cases y; congr

variable {ρ : Type} [Zero ρ]

instance : Zero (Hub ρ) := ⟨⟨0, 0, le_rfl, fun _ => rfl⟩⟩

@[simp] theorem radius_zero : (0 : Hub ρ).radius = 0 := rfl

theorem radius_eq_zero {x : Hub ρ} : x.radius = 0 ↔ x = 0 :=
  ⟨fun h => Hub.ext h (x.dir_zero h), fun h => by rw [h, radius_zero]⟩

theorem radius_pos {x : Hub ρ} (h : x ≠ 0) : 0 < x.radius :=
  x.radius_nonneg.lt_of_ne (Ne.symm (mt radius_eq_zero.mp h))

/-- Clamp nonpositive argument to 0. -/
def ray (r : ρ) (t : ℝ) : Hub ρ :=
  if h : 0 < t then ⟨t, r, h.le, fun g => False.elim (h.ne' g)⟩ else 0

@[simp] theorem ray_zero (r : ρ) : ray r 0 = 0 := by simp [ray]

theorem radius_ray (r : ρ) {t : ℝ} (h : 0 ≤ t) : (ray r t).radius = t := by
  rcases h.eq_or_lt with e|e
  · subst t; simp
  simp [ray, e]

theorem dir_ray (r : ρ) {t : ℝ} (h : 0 < t) : (ray r t).dir = r := by simp [ray, h]

@[simp] theorem ray_radius (x : Hub ρ) : ray x.dir x.radius = x := by
  by_cases h : x = 0
  · simp [h]
  exact Hub.ext (radius_ray _ x.radius_nonneg) (dir_ray _ (radius_pos h))

instance : SMul ℝ (Hub ρ) := ⟨fun t x => ray x.dir (t * x.radius)⟩

@[simp] theorem smul_zero (t : ℝ) : t • (0 : Hub ρ) = 0 :=
  show ray _ (t * 0) = 0 by simp

instance : SMulZeroClass ℝ (Hub ρ) where smul_zero := smul_zero

theorem smul_ray (a : ℝ) (r : ρ) {t : ℝ} (ht : 0 ≤ t) :
    a • ray r t = ray r (a * t) := by
  rcases ht.eq_or_lt with e|e
  · subst t; simp
  show ray (ray r t).dir (a * (ray r t).radius) = _
  rw [dir_ray _ e, radius_ray _ e.le]

open scoped Classical in
instance : Dist (Hub ρ) :=
  ⟨fun x y => if x.dir = y.dir then |x.radius - y.radius| else x.radius + y.radius⟩

open scoped Classical in
theorem dist_eq (x y : Hub ρ) :
    dist x y = if x.dir = y.dir then |x.radius - y.radius| else x.radius + y.radius := rfl

theorem dist_zero (x : Hub ρ) : dist x 0 = x.radius := by
  simp [dist_eq, abs_of_nonneg x.radius_nonneg]

theorem dist_swap (x y : Hub ρ) : dist x y = dist y x := by
  rw [dist_eq, dist_eq]
  split_ifs with h h' h'
  · exact abs_sub_comm _ _
  · exact (h' h.symm).elim
  · exact (h h'.symm).elim
  · exact add_comm _ _

theorem abs_le_dist (x y : Hub ρ) : |x.radius - y.radius| ≤ dist x y := by
  rw [dist_eq]; split
  · exact le_rfl
  · rw [abs_le]
    constructor <;> linarith [x.radius_nonneg, y.radius_nonneg]

instance : MetricSpace (Hub ρ) where
  dist_comm := dist_swap
  dist_self x := by simp [dist_eq]
  dist_triangle x y z := by
    rw [dist_eq x z]; split
    · exact (abs_sub_le _ y.radius _).trans (add_le_add (abs_le_dist ..) (abs_le_dist ..))
    rename_i hz
    by_cases h : x.dir = y.dir
    · have f : y.dir ≠ z.dir := h ▸ hz
      rw [dist_eq y z, ite_eq_right f]
      linarith [(abs_le.mp (abs_le_dist x y)).2]
    · rw [dist_eq x y, ite_eq_right h]
      linarith [(abs_le.mp (abs_le_dist y z)).1]
  eq_of_dist_eq_zero {x y} := by
    rw [dist_eq]; split
    · rename_i h
      exact fun e => Hub.ext (sub_eq_zero.mp (abs_eq_zero.mp e)) h
    · intro e
      obtain ⟨h,g⟩ := (add_eq_zero_iff_of_nonneg x.radius_nonneg y.radius_nonneg).mp e
      rw [radius_eq_zero.mp h, radius_eq_zero.mp g]

theorem dist_ray (r : ρ) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (ray r t) (ray r u) = |t - u| := by
  rcases ht.eq_or_lt with e|a
  · subst t; rw [dist_comm]; simp [dist_zero, radius_ray _ hu, abs_of_nonneg hu]
  rcases hu.eq_or_lt with e|b
  · subst u; simp [dist_zero, radius_ray _ ht, abs_of_nonneg ht]
  simp [dist_eq, dir_ray _ a, dir_ray _ b, radius_ray _ ht, radius_ray _ hu]

theorem dist_ray_ne {r s : ρ} (h : r ≠ s) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (ray r t) (ray s u) = t + u := by
  rcases ht.eq_or_lt with e|a
  · subst t; rw [dist_comm]; simp [dist_zero, radius_ray _ hu]
  rcases hu.eq_or_lt with e|b
  · subst u; simp [dist_zero, radius_ray _ ht]
  simp [dist_eq, dir_ray _ a, dir_ray _ b, radius_ray _ ht, radius_ray _ hu, h]

/-- Apartment line positive ray r, negative s. Isometric if r ≠ s. -/
def line (r s : ρ) (t : ℝ) : Hub ρ := if 0 ≤ t then ray r t else ray s (-t)

theorem line_nonneg (r s : ρ) {t : ℝ} (ht : 0 ≤ t) : line r s t = ray r t := ite_eq_left ht

@[simp] theorem line_zero (r s : ρ) : line r s 0 = 0 := by simp [line]

theorem line_nonpos (r s : ρ) {t : ℝ} (ht : t ≤ 0) : line r s t = ray s (-t) := by
  rcases ht.eq_or_lt with e|a
  · simp [e]
  exact ite_eq_right a.not_ge

theorem line_neg (r s : ρ) (t : ℝ) : line r s (-t) = line s r t := by
  rcases le_total 0 t with h|h
  · rw [line_nonpos _ _ (neg_nonpos.mpr h), line_nonneg _ _ h, neg_neg]
  · rw [line_nonneg _ _ (neg_nonneg.mpr h), line_nonpos _ _ h]

theorem smul_line {a : ℝ} (ha : 0 ≤ a) (r s : ρ) (t : ℝ) :
    a • line r s t = line r s (a * t) := by
  rcases le_total 0 t with h|h
  · rw [line_nonneg _ _ h, line_nonneg _ _ (mul_nonneg ha h), smul_ray _ _ h]
  · rw [line_nonpos _ _ h, line_nonpos _ _ (mul_nonpos_of_nonneg_of_nonpos ha h),
      smul_ray _ _ (neg_nonneg.mpr h), mul_neg]

theorem isometry_line {r s : ρ} (h : r ≠ s) : Isometry (line r s) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [Real.dist_eq]
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [line_nonneg _ _ hx, line_nonneg _ _ hy, dist_ray _ hx hy]
  · rw [line_nonneg _ _ hx, line_nonpos _ _ hy, dist_ray_ne h hx (by simpa using hy),
      abs_of_nonneg (by linarith)]
    ring
  · rw [line_nonpos _ _ hx, line_nonneg _ _ hy, dist_ray_ne h.symm (by simpa using hx) hy,
      abs_of_nonpos (by linarith)]
    ring
  · rw [line_nonpos _ _ hx, line_nonpos _ _ hy,
      dist_ray _ (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)]
    rw [show -x - -y = -(x-y) by ring, abs_neg]

/-- Any pair lies in one such line. -/
theorem pair_line [Nontrivial ρ] (x y : Hub ρ) :
    ∃ r s : ρ, r ≠ s ∧ (∃ t, line r s t = x) ∧ ∃ t, line r s t = y := by
  have hx (s : ρ) : ∃ t, line x.dir s t = x :=
    ⟨x.radius, by rw [line_nonneg _ _ x.radius_nonneg, ray_radius]⟩
  by_cases h : x.dir = y.dir
  · obtain ⟨s,hs⟩ := exists_ne x.dir
    refine ⟨_,_,hs.symm,hx s,y.radius,?_⟩
    rw [line_nonneg _ _ y.radius_nonneg, h, ray_radius]
  refine ⟨_,_,h,hx _,-y.radius,?_⟩
  rw [line_neg, line_nonneg _ _ y.radius_nonneg, ray_radius]

end Hub

abbrev Ray := Fin 3
abbrev Tripod := Hub Ray

end OAI.NumberTheory.EllipticRank.Star
end
end
end
-- === END OAI.NumberTheory.EllipticRank.Star.Hub ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Sharp.Tripods ===
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum

/-- Axes for the gates. -/
abbrev Axis := Fin 7

/-- Ray data: line apartments for each ray pair and compatibility
between any choices on *distinct* axes. -/
structure Tripods (S : Scene) where
  ray : Axis → Fin 3 → S.Y
  line : ∀ (i : Axis) (r s : Fin 3), r ≠ s →
    ∃ a : S.Apt ℝ, a.y 1 = ray i r ∧ a.y (-1) = ray i s
  pair : ∀ (i j : Axis), i ≠ j → ∀ (r s r' s' : Fin 3), r ≠ s → r' ≠ s' →
    ∃ (G : Frame S) (x y : G.E), x ≠ 0 ∧ y ≠ 0 ∧
      G.apt.y x = ray i r ∧ G.apt.y (-x) = ray i s ∧
      G.apt.y y = ray j r' ∧ G.apt.y (-y) = ray j s'

end OAI.NumberTheory.RankCircuits.Sharp
end
end
end
-- === END OAI.NumberTheory.RankCircuits.Sharp.Tripods ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Spectrum.Model ===
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectrum

/-- A complete nonarchimedean normed model of the projection laws. -/
structure Model (S : Scene) (K : Type) [NormedField K] where
  A : Type*
  [normed : NormedCommRing A]
  [complete : CompleteSpace A]
  [ultra : IsUltrametricDist A]
  [algebra : NormedAlgebra K A]
  unit : ‖(1 : A)‖ ≤ 1
  power (a : A) (n : ℕ) (hn : 0 < n) : ‖a ^ n‖ = ‖a‖ ^ n
  act : Action S K A
  contraction (F : Frame S) {U : Set F.M} (h : IsCell U) (a : A) :
    ‖act.e F U a‖ ≤ ‖a‖

instance instModelNormed {S : Scene} {K : Type} [NormedField K] (M : Model S K) : NormedCommRing M.A := M.normed
instance instModelComplete {S : Scene} {K : Type} [NormedField K] (M : Model S K) : CompleteSpace M.A := M.complete
instance instModelUltra {S : Scene} {K : Type} [NormedField K] (M : Model S K) : IsUltrametricDist M.A := M.ultra
instance instModelAlgebra {S : Scene} {K : Type} [NormedField K] (M : Model S K) : NormedAlgebra K M.A := M.algebra

/-- A word on alphabet α. -/
inductive Word (S : Scene) (K : Type) (α : Type)
| leaf (f : α → K)
| add : Word S K α → Word S K α → Word S K α
| mul : Word S K α → Word S K α → Word S K α
| cut (F : Frame S) (U : Set F.M) (h : IsCell U) : Word S K α → Word S K α

universe u

variable {S : Scene} {K α β γ : Type}
namespace Word

def map (x : α → β) : Word S K β → Word S K α
| .leaf f => .leaf (f ∘ x)
| .add v w => .add (v.map x) (w.map x)
| .mul v w => .mul (v.map x) (w.map x)
| .cut F U h w => .cut F U h (w.map x)

lemma map_map (x : α → β) (y : β → γ) (w : Word S K γ) :
    (w.map y).map x = w.map (y ∘ x) := by
  induction w <;> simp [map, *, Function.comp_assoc]

@[simp] lemma map_id (w : Word S K α) : w.map id = w := by
  induction w <;> simp [map, *]

/-- Leaf-wise condition. -/
def All (p : (α → K) → Prop) : Word S K α → Prop
| .leaf f => p f
| .add v w => v.All p ∧ w.All p
| .mul v w => v.All p ∧ w.All p
| .cut _ _ _ w => w.All p

lemma all_map (p) (x : α → β) (w : Word S K β) :
    (w.map x).All p ↔ w.All (fun f => p (f ∘ x)) := by
  induction w <;> simp [map, All, *]

lemma all_of_forall {p} (h : ∀ f, p f) (w : Word S K α) : w.All p := by
  induction w <;> simp [All, *]

end Word

variable [NormedField K]

/-- Realization of a symbol x : α, by idempotents in A. -/
structure Model.Symbol (M : Model S K) (α : Type) where
  val : (α → K) →ₐ[K] M.A
  bound (f) {c} (hc : 0 ≤ c) (hf : ∀ a, ‖f a‖ ≤ c) : ‖val f‖ ≤ c

namespace Model.Symbol
variable {M : Model S K} (x : M.Symbol α)

def eval (x : M.Symbol α) : Word S K α → M.A
| .leaf f => x.val f
| .add v w => x.eval v + x.eval w
| .mul v w => x.eval v * x.eval w
| .cut F U _ w => M.act.e F U (x.eval w)

def map (f : α → β) : M.Symbol β where
  val := x.val.comp (AlgHom.pi fun a => Pi.evalAlgHom _ _ (f a))
  bound g _ hc h := x.bound (g ∘ f) hc fun _ => h _

lemma val_map (f : α → β) (g) : (x.map f).val g = x.val (g ∘ f) := rfl

lemma eval_map (f : α → β) (w) : (x.map f).eval w = x.eval (w.map f) := by
  induction w <;> simp only [eval, *, Word.map, val_map]

end Model.Symbol

/-- A realizable word norm profile, the interface between physical
and algebraic tests. Models in `Type u`. -/
def Realizable (N : Word S K α → ℝ) : Prop :=
  ∃ (M : Model.{u} S K) (x : M.Symbol α), ∀ w, ‖x.eval w‖ = N w

lemma Realizable.map {N : Word S K α → ℝ} (h : Realizable.{u} N) (f : α → β) :
    Realizable.{u} (N ∘ Word.map f) := by
  obtain ⟨M,x,h⟩ := h
  exact ⟨M,x.map f,fun w => by rw [Model.Symbol.eval_map, h, Function.comp_apply]⟩

/-- Word compactness property used for taking outer limits. -/
def ModelCompact (S : Scene) (K : Type) [NormedField K] : Prop :=
  ∀ (α : Type) [Finite α],
    IsCompact {N : Word S K α → ℝ | Realizable.{1} N}

end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end
-- === END OAI.NumberTheory.RankCircuits.Spectrum.Model ===

-- === BEGIN OAI.NumberTheory.Transcendence.Arith.Place.Below ===
section
/-!
# Sets of places above finite primes
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]
variable {L : Type*} [Field L] [NumberField L]

/-- Finite places over `p`. -/
def pPlaces (p : ℕ) : Finset (FinPlace K) :=
  (FinPlace.finite_resPrime K p).toFinset

variable {K}

@[simp] lemma mem_pPlaces {v : FinPlace K} {p : ℕ} :
    v ∈ pPlaces K p ↔ v.resPrime.val = p :=
  Set.Finite.mem_toFinset _

/-- Finite places over a finite set of finite places. -/
def overPlaces (f : K →+* L) (S : Finset (FinPlace K)) : Finset (FinPlace L) :=
  (S.biUnion fun v => pPlaces L v.resPrime.val).filter fun w => w.comap f ∈ S

@[simp] lemma mem_overPlaces {f : K →+* L} {S : Finset (FinPlace K)} {w : FinPlace L} :
    w ∈ overPlaces f S ↔ w.comap f ∈ S := by
  rw [overPlaces, Finset.mem_filter, Finset.mem_biUnion]
  exact and_iff_right_of_imp fun h => ⟨_, h, by simp⟩

lemma overPlaces_mono (f : K →+* L) : Monotone (overPlaces f) := by
  intro S T h w
  rw [mem_overPlaces, mem_overPlaces]
  exact fun hw => h hw

@[simp] lemma overPlaces_pPlaces (f : K →+* L) (p : ℕ) :
    overPlaces f (pPlaces K p) = pPlaces L p := by
  ext
  simp

end OAI.NumberTheory.Transcendence.Arith
end
end
end
-- === END OAI.NumberTheory.Transcendence.Arith.Place.Below ===

end Conjectures.Bsd.ShaAvInitialBaseV1
