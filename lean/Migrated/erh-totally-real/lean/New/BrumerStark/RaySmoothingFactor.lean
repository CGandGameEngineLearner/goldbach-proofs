import New.BrumerStark.EisensteinSmoothing
import New.Reduction.Zeros.RayClassGenerators
import DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.TotallyPositiveResidueRepresentatives
import ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassIdealModulusProjectionSurjective

/-!
# The integral smoothing factor at an added ray prime

For coprime `q, 𝔫` the kernel of the narrow ray projection from modulus
`q * 𝔫` to modulus `𝔫` has order dividing `N(q) - 1`. Thus the
inertia-normalized factor in the one-prime modified Eisenstein family
exists already over the integers, also at dyadic coefficient primes.
-/

noncomputable section

namespace New.BrumerStark

open scoped NumberField Classical nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient DedekindZetaZeroFree.LargeSieve

variable {F : Type} [Field F] [NumberField F] {𝔫 : Ideal (𝓞 F)} {h𝔫 : 𝔫 ≠ 0}

private theorem isUnit_mk_iff {A : Type*} [CommRing A] (n : Ideal A) (a : A) :
    IsUnit (Ideal.Quotient.mk n a) ↔ Ideal.span {a} ⊔ n = ⊤ := by
  rw [← Ideal.span_singleton_eq_top, ← Set.image_singleton, ← Ideal.map_span,
    ← Ideal.comap_eq_top_iff (f := Ideal.Quotient.mk n),
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]

/-- A totally positive lift of a residue unit and the class of its principal ideal. -/
private def Represents (u : (𝓞 F ⧸ 𝔫)ˣ) (g : RayIdealClass F 𝔫 h𝔫) : Prop :=
  ∃ a : 𝓞 F, a ≠ 0 ∧ Ideal.Quotient.mk 𝔫 a = u ∧ (∀ φ : F →+* ℝ, 0 < φ (a : F)) ∧
    rayIdealClass F 𝔫 h𝔫 (Ideal.span {a}) = some g

private theorem represents_exists (u : (𝓞 F ⧸ 𝔫)ˣ) : ∃ g, Represents (h𝔫 := h𝔫) u g := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 F ⧸ 𝔫)
  obtain ⟨a,ha,hax,hpos⟩ := exists_totallyPositive_residue F 𝔫 h𝔫 x
  have hau : Ideal.Quotient.mk 𝔫 a = u := (Ideal.Quotient.eq.mpr hax).trans hx
  have hcop := (isUnit_mk_iff 𝔫 a).mp (hau ▸ u.isUnit)
  exact ⟨_, a,ha,hau,hpos,rayIdealClass_eq_some F 𝔫 h𝔫 _ (mt Ideal.span_singleton_eq_bot.mp ha) hcop⟩

private theorem Represents.mul {u v : (𝓞 F ⧸ 𝔫)ˣ} {g h : RayIdealClass F 𝔫 h𝔫}
    (hu : Represents u g) (hv : Represents v h) : Represents (u*v) (g*h) := by
  obtain ⟨a,ha,hau,hap,haC⟩ := hu
  obtain ⟨b,hb,hbv,hbp,hbC⟩ := hv
  refine ⟨a*b, mul_ne_zero ha hb, by simp [hau,hbv], fun φ ↦ ?_, ?_⟩
  · simpa using mul_pos (hap φ) (hbp φ)
  · rw [← Ideal.span_singleton_mul_span_singleton, rayIdealClass_mul, haC, hbC]
    rfl

private theorem Represents.one {g : RayIdealClass F 𝔫 h𝔫} (h : Represents 1 g) : g = 1 := by
  obtain ⟨a,ha,h1,hp,hg⟩ := h
  exact Option.some.inj (hg.symm.trans (rayIdealClass_span F 𝔫 h𝔫 a ha
    ((Ideal.Quotient.mk_eq_one_iff_sub_mem a).mp h1) hp))

private theorem Represents.unique {u : (𝓞 F ⧸ 𝔫)ˣ} {g h : RayIdealClass F 𝔫 h𝔫}
    (hg : Represents u g) (hh : Represents u h) : g = h := by
  obtain ⟨v,hv⟩ := represents_exists (h𝔫 := h𝔫) u⁻¹
  have hg' : Represents 1 (g*v) := by simpa using hg.mul hv
  have hh' : Represents 1 (h*v) := by simpa using hh.mul hv
  exact mul_right_cancel (hg'.one.trans hh'.one.symm)

/-- Send a residue unit to the narrow ray class of any totally positive
integral lift. -/
def residuePrincipalClass (𝔫 : Ideal (𝓞 F)) (h𝔫 : 𝔫 ≠ 0) :
    (𝓞 F ⧸ 𝔫)ˣ →* RayIdealClass F 𝔫 h𝔫 where
  toFun u := (represents_exists (h𝔫 := h𝔫) u).choose
  map_one' := (represents_exists (h𝔫 := h𝔫) 1).choose_spec.one
  map_mul' u v := (represents_exists (h𝔫 := h𝔫) (u*v)).choose_spec.unique
    ((represents_exists u).choose_spec.mul (represents_exists v).choose_spec)

private abbrev reduceUnits (q n : Ideal (𝓞 F)) :
    (𝓞 F ⧸ q*n)ˣ →* (𝓞 F ⧸ n)ˣ :=
  Units.map (Ideal.Quotient.factor (Ideal.mul_le_right : q*n ≤ n)).toMonoidHom

private lemma projection_idealClass {q : Ideal (𝓞 F)} (hq : q ≠ 0) {a : Ideal (𝓞 F)}
    (ha : a ≠ 0) (hac : a ⊔ q*𝔫 = ⊤) {c : RayIdealClass F (q * 𝔫) (mul_ne_zero hq h𝔫)}
    (hc : rayIdealClass F _ _ a = some c) :
    rayIdealClass F 𝔫 h𝔫 a = some (rayProjection q hq 𝔫 h𝔫 c) := by
  have hac' : a ⊔ 𝔫 = ⊤ := top_unique (hac ▸ sup_le_sup_left Ideal.mul_le_right a)
  rw [rayIdealClass_eq_some F _ _ a ha hac] at hc
  rw [← Option.some.inj hc, rayIdealClass_eq_some F _ _ a ha hac']
  rfl

private lemma ker_rayProjection_le {q : Ideal (𝓞 F)} (hq : q ≠ 0) :
    (rayProjection q hq 𝔫 h𝔫).ker ≤
      (reduceUnits q 𝔫).ker.map (residuePrincipalClass (q*𝔫) (mul_ne_zero hq h𝔫)) := by
  intro c hc
  obtain ⟨a,ha,hac,hclass⟩ := exists_integral_inverse_rayIdealClass F (q*𝔫) (mul_ne_zero hq h𝔫) c⁻¹
  rw [inv_inv] at hclass
  have hdet := projection_idealClass (h𝔫 := h𝔫) hq ha hac hclass
  rw [MonoidHom.mem_ker.mp hc] at hdet
  obtain ⟨x,hx,hxa,hxn,hpos⟩ := New.exists_generator_of_rayIdealClass_eq_one F 𝔫 h𝔫 a hdet
  subst a
  obtain ⟨u,hu⟩ := (isUnit_mk_iff (q*𝔫) x).mpr hac
  refine ⟨u, ?_, (represents_exists u).choose_spec.unique ⟨x,hx,hu.symm,hpos,hclass⟩⟩
  apply Units.ext
  change Ideal.Quotient.factor Ideal.mul_le_right (u : 𝓞 F ⧸ q * 𝔫) = 1
  rw [hu, Ideal.Quotient.factor_mk]
  exact (Ideal.Quotient.mk_eq_one_iff_sub_mem x).mpr hxn

omit [NumberField F] in
private lemma card_ker_reduceUnits_dvd (q n : Ideal (𝓞 F)) (hcop : IsCoprime q n) :
    Nat.card (reduceUnits q n).ker ∣ Nat.card (𝓞 F ⧸ q)ˣ := by
  let f := (Units.map (Ideal.Quotient.factor (Ideal.mul_le_left : q*n ≤ q)).toMonoidHom).comp
    (reduceUnits q n).ker.subtype
  apply Subgroup.card_dvd_of_injective f
  intro a b h
  apply Subtype.ext
  apply Units.ext
  apply (Ideal.quotientMulEquivQuotientProd q n hcop).injective
  apply Prod.ext
  · rw [Ideal.quotientMulEquivQuotientProd_fst, Ideal.quotientMulEquivQuotientProd_fst]
    exact congrArg Units.val h
  · have ha := congrArg Units.val (MonoidHom.mem_ker.mp a.property)
    have hb := congrArg Units.val (MonoidHom.mem_ker.mp b.property)
    rw [Ideal.quotientMulEquivQuotientProd_snd, Ideal.quotientMulEquivQuotientProd_snd]
    exact ha.trans hb.symm

/-- For any coprime extra modulus, the narrow ray kernel has order
dividing the order of the added residue unit group. -/
theorem card_ker_rayProjection_dvd_residue {a : Ideal (𝓞 F)} (ha : a ≠ 0)
    (hcop : IsCoprime a 𝔫) :
    Nat.card (rayProjection a ha 𝔫 h𝔫).ker ∣ Nat.card (𝓞 F ⧸ a)ˣ :=
  (Subgroup.card_dvd_of_le (ker_rayProjection_le (h𝔫 := h𝔫) ha)).trans
    ((Subgroup.card_map_dvd _ _).trans (card_ker_reduceUnits_dvd a 𝔫 hcop))

private theorem card_prime_residue_units {q : Ideal (𝓞 F)} (hq : Prime q) :
    Nat.card (𝓞 F ⧸ q)ˣ = q.absNorm - 1 := by
  let : q.IsMaximal := (Ideal.isPrime_of_prime hq).isMaximal hq.ne_zero
  let : Field (𝓞 F ⧸ q) := Ideal.Quotient.field q
  rw [Nat.card_units, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]

/-- The inertia order at a new ray prime divides the order of the residue
multiplicative group, with no condition on the real embeddings of `F`. -/
theorem card_ker_rayProjection_dvd {q : Ideal (𝓞 F)} (hq : Prime q) (hcop : IsCoprime q 𝔫) :
    Nat.card (rayProjection q hq.ne_zero 𝔫 h𝔫).ker ∣ q.absNorm - 1 := by
  rw [← card_prime_residue_units hq]
  exact card_ker_rayProjection_dvd_residue hq.ne_zero hcop

private theorem primes_coprime {q r : Ideal (𝓞 F)} (hq : Prime q) (hr : Prime r) (hne : q ≠ r) :
    IsCoprime q r := by
  let : q.IsMaximal := (Ideal.isPrime_of_prime hq).isMaximal hq.ne_zero
  let : r.IsMaximal := (Ideal.isPrime_of_prime hr).isMaximal hr.ne_zero
  exact Ideal.isCoprime_of_isMaximal hne

/-- Chinese remainder formula for the residue units of the squarefree
modulus in a summand of Dasgupta–Kakde (102). -/
theorem card_squarefree_residue_units (T : Finset (Ideal (𝓞 F))) (hT : ∀ q ∈ T, Prime q) :
    Nat.card (𝓞 F ⧸ ∏ q ∈ T, q)ˣ = ∏ q ∈ T, (q.absNorm - 1) := by
  induction T using Finset.induction_on with
  | empty =>
    have h : (∏ q ∈ (∅ : Finset (Ideal (𝓞 F))), q) = ⊤ :=
      Finset.prod_empty.trans Ideal.one_eq_top
    rw [h, Finset.prod_empty]
    let : Subsingleton (𝓞 F ⧸ (⊤ : Ideal (𝓞 F))) := subsingleton_of_zero_eq_one <|
      Ideal.Quotient.eq.mpr (Submodule.mem_top : (0 : 𝓞 F) - 1 ∈ (⊤ : Ideal (𝓞 F)))
    exact Nat.card_unique
  | insert q T hqT ih =>
    have hq := hT q (Finset.mem_insert_self q T)
    have hrest (r) (hr : r ∈ T) := hT r (Finset.mem_insert_of_mem hr)
    have hc : IsCoprime q (∏ r ∈ T, r) := IsCoprime.prod_right fun r hr ↦
      primes_coprime hq (hrest r hr) (fun e ↦ hqT (e ▸ hr))
    rw [Finset.prod_insert hqT, Finset.prod_insert hqT]
    let e := (Units.mapEquiv (Ideal.quotientMulEquivQuotientProd _ _ hc).toMulEquiv).trans
      MulEquiv.prodUnits
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, card_prime_residue_units hq, ih hrest]

/-- Produce the joint integer multiplier in a squarefree summand even
when the local inertia groups have nontrivial intersections. -/
theorem exists_squarefreeRaySmoothingFactor (T : Finset (Ideal (𝓞 F)))
    (hT : ∀ q ∈ T, Prime q) (hc : ∀ q ∈ T, IsCoprime q 𝔫) (k : ℕ) :
    ∃ b : ℤ, b * Nat.card (rayProjection (∏ q ∈ T, q)
      (Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hT q hq).ne_zero) 𝔫 h𝔫).ker =
      ∏ q ∈ T, (1 - (q.absNorm : ℤ)^k) := by
  have h := card_ker_rayProjection_dvd_residue (h𝔫 := h𝔫)
    (Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hT q hq).ne_zero) (IsCoprime.prod_left hc)
  rw [card_squarefree_residue_units T hT] at h
  have hh := Int.natCast_dvd_natCast.mpr h
  rw [Nat.cast_prod] at hh
  have hd (q : Ideal (𝓞 F)) (hq : q ∈ T) : ((q.absNorm - 1 : ℕ) : ℤ) ∣ 1 - (q.absNorm : ℤ)^k := by
    have hn := Ideal.absNorm_pos_of_nonZeroDivisors
      (⟨q, mem_nonZeroDivisors_of_ne_zero (hT q hq).ne_zero⟩ : (Ideal (𝓞 F))⁰)
    rw [Nat.cast_sub hn, Nat.cast_one, ← neg_sub 1, neg_dvd]
    exact one_sub_dvd_one_sub_pow _ _
  obtain ⟨b,hb⟩ := hh.trans (Finset.prod_dvd_prod_of_dvd _ _ hd)
  exact ⟨b, (mul_comm _ _).trans hb.symm⟩

/-- Integral value of the factor `(1 - N(q)^k) / #I_q` in (102). -/
theorem exists_raySmoothingFactor {q : Ideal (𝓞 F)} (hq : Prime q) (hcop : IsCoprime q 𝔫)
    (k : ℕ) : ∃ b : ℤ, b * Nat.card (rayProjection q hq.ne_zero 𝔫 h𝔫).ker =
      1 - (q.absNorm : ℤ)^k := by
  have hn := Ideal.absNorm_pos_of_nonZeroDivisors
    (⟨q, mem_nonZeroDivisors_of_ne_zero hq.ne_zero⟩ : (Ideal (𝓞 F))⁰)
  obtain ⟨d,hd⟩ := card_ker_rayProjection_dvd (h𝔫 := h𝔫) hq hcop
  have H := congrArg (Nat.cast : ℕ → ℤ) hd
  simp only [Nat.cast_sub hn, Nat.cast_one, Nat.cast_mul] at H
  obtain ⟨e,he⟩ := one_sub_dvd_one_sub_pow (q.absNorm : ℤ) k
  exact ⟨-(d : ℤ)*e, by linear_combination e * H - he⟩

private theorem rayProjection_surj {q : Ideal (𝓞 F)} (hq : q ≠ 0) :
    Function.Surjective (rayProjection q hq 𝔫 h𝔫) :=
  ClassFieldTheory.rayClassIdealModulusProjection_surjective F _

/-- The modified Fourier coefficient over the integral group ring of the
actual enlarged narrow ray group, for one squarefree smoothing prime. -/
def raySmoothedCoeff {q : Ideal (𝓞 F)} (hq : Prime q) (hcop : IsCoprime q 𝔫)
    (h𝔫 : 𝔫 ≠ 0) (k : ℕ) (m : Ideal (𝓞 F)) :
    MonoidAlgebra ℤ (RayIdealClass F (q*𝔫) (mul_ne_zero hq.ne_zero h𝔫)) :=
  letI : Fintype (rayProjection q hq.ne_zero 𝔫 h𝔫).ker := Fintype.ofFinite _
  smoothedEisensteinCoeff q hq k (rayProjection q hq.ne_zero 𝔫 h𝔫) (rayProjection_surj _)
    (exists_raySmoothingFactor (h𝔫 := h𝔫) hq hcop k).choose (.id _) (.id _) m

theorem raySmoothedCoeff_ramified {L : Type*} [CommRing L] [IsDomain L] {q : Ideal (𝓞 F)}
    (hq : Prime q) (hcop : IsCoprime q 𝔫) (χ : RayIdealClass F (q*𝔫) (mul_ne_zero hq.ne_zero h𝔫) →* L)
    (hχ : χ.comp (rayProjection q hq.ne_zero 𝔫 h𝔫).ker.subtype ≠ 1) (k : ℕ) (m : Ideal (𝓞 F)) :
    MonoidAlgebra.lift ℤ L _ χ (raySmoothedCoeff hq hcop h𝔫 k m) = eisensteinCoeff χ k m := by
  let π := rayProjection q hq.ne_zero 𝔫 h𝔫
  let : Fintype π.ker := Fintype.ofFinite _
  let b : ℤ := (exists_raySmoothingFactor (h𝔫 := h𝔫) hq hcop k).choose
  exact smoothedEisensteinCoeff_ramified (𝔫 := 𝔫) (h𝔫 := h𝔫) q hq k π
    (rayProjection_surj (h𝔫 := h𝔫) hq.ne_zero) b (.id _) (.id _) χ hχ m

theorem raySmoothedCoeff_unramified {L : Type*} [CommRing L] {q : Ideal (𝓞 F)}
    (hq : Prime q) (hcop : IsCoprime q 𝔫) (χ : RayIdealClass F 𝔫 h𝔫 →* L) (k : ℕ) {m : Ideal (𝓞 F)}
    (hm : m ≠ 0) :
    MonoidAlgebra.lift ℤ L _ (χ.comp (rayProjection q hq.ne_zero 𝔫 h𝔫))
        (raySmoothedCoeff hq hcop h𝔫 k m) =
      eisensteinCoeff χ k m - (q.absNorm : L)^k * rayWeight χ q * levelShift q (eisensteinCoeff χ k) m := by
  let π := rayProjection q hq.ne_zero 𝔫 h𝔫
  let : Fintype π.ker := Fintype.ofFinite _
  let b : ℤ := (exists_raySmoothingFactor (h𝔫 := h𝔫) hq hcop k).choose
  have hb : b * (Fintype.card π.ker : ℤ) = 1 - (q.absNorm : ℤ)^k :=
    (congrArg (fun n : ℕ ↦ b * (n : ℤ)) (Nat.card_eq_fintype_card (α := π.ker)).symm).trans
      (exists_raySmoothingFactor (h𝔫 := h𝔫) hq hcop k).choose_spec
  exact smoothedEisensteinCoeff_unramified (𝔫 := 𝔫) (h𝔫 := h𝔫) q hq k π
    (rayProjection_surj (h𝔫 := h𝔫) hq.ne_zero) b hb (.id _) (.id _) rfl χ hm

end New.BrumerStark
