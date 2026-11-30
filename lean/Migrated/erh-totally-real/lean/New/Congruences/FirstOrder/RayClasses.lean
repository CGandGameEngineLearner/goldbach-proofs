import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import New.Congruences.FirstOrder.ShintaniSums

/-!
# Narrow ray classes of a totally real field, from the class group

For the cited input `ERH.DeligneRibetInput` (`New/Congruences/FirstOrder/OddClasses.lean`), on the
elementary route of Shintani and Cassou-Noguès
(`erh/designs/formalisation-split-odd-class-inputs-erh-27.md`, prerequisite DR-4, the part about
ideals). `F` is a totally real number field and `𝔪` an ideal of `𝓞 F`.

Two ideals `I`, `J` are in the same narrow ray class modulo `𝔪` (`RayEquiv 𝔪 I J`) when
`(α) * I = (β) * J` for totally positive `α, β ∈ 𝓞 F` congruent to `1` modulo `𝔪`. Everything is
stated with integral ideals and elements of `𝓞 F`; no fractional ideal and no quotient group
occurs.

* `New.OddPart.Shintani.rayEquiv_of_mul_eq_span`: if `I * 𝔟 = (γ)` and `I₀ * 𝔟 = (γ₀)` with
  `γ ≡ γ₀` modulo `𝔪 * 𝔟` and `γ`, `γ₀` of the same sign at every place, and `I₀` is prime to `𝔪`,
  then `I` and `I₀` are in the same narrow ray class.
* `New.OddPart.Shintani.exists_ray_representatives`: finitely many nonzero ideals prime to `𝔪`
  such that every nonzero ideal prime to `𝔪` is in the narrow ray class of exactly one of them
  (finiteness of the narrow ray class group, from the finiteness of the class group).
* `New.OddPart.Shintani.rayUnits`, `rayUnits_finiteIndex`: the totally positive units congruent to
  `1` modulo `𝔪`, of finite index in the units.
* `New.OddPart.Shintani.rayEquiv_iff_exists_gen`: for `𝔞` prime to `𝔪` and `𝔞 * 𝔟 = (N)` with `N`
  totally positive, the ideals of the narrow ray class of `𝔞` are the `I` with
  `(N) * I = (γ) * 𝔞`, `γ` totally positive in the coset `N + 𝔪 * 𝔟`;
  `exists_rayUnit_mul_eq`: such a `γ` is unique up to `rayUnits 𝔪`; `exists_ideal_of_gen`: every
  `γ` of the coset occurs; `absNorm_mul_prod_eq`: `N(I) * ∏ σ(N) = ∏ σ(γ) * N(𝔞)`.
-/

open NumberField Finset
open scoped nonZeroDivisors

namespace New.OddPart.Shintani

variable {F : Type*} [Field F] [NumberField F] [IsTotallyReal F]

/-- The real embedding at a place, on the integers of `F`. -/
noncomputable def sigO (w : InfinitePlace F) : 𝓞 F →+* ℝ := (sig w).comp (algebraMap (𝓞 F) F)

omit [NumberField F] in
lemma sigO_ne_zero (w : InfinitePlace F) {α : 𝓞 F} (hα : α ≠ 0) : sigO w α ≠ 0 := by
  intro h
  have h1 : (sig w) ((algebraMap (𝓞 F) F) α) = (sig w) 0 := by rw [map_zero]; exact h
  exact hα (RingOfIntegers.coe_injective ((sig w).injective h1))

/-- `α ∈ 𝓞 F` is totally positive and congruent to `1` modulo `𝔪`. -/
def PosOne (𝔪 : Ideal (𝓞 F)) (α : 𝓞 F) : Prop := α - 1 ∈ 𝔪 ∧ ∀ w : InfinitePlace F, 0 < sigO w α

omit [NumberField F] in
lemma PosOne.mul {𝔪 : Ideal (𝓞 F)} {α β : 𝓞 F} (hα : PosOne 𝔪 α) (hβ : PosOne 𝔪 β) :
    PosOne 𝔪 (α * β) := by
  refine ⟨?_, fun w ↦ by rw [map_mul]; exact mul_pos (hα.2 w) (hβ.2 w)⟩
  have : α * β - 1 = α * (β - 1) + (α - 1) := by ring
  rw [this]
  exact 𝔪.add_mem (𝔪.mul_mem_left _ hβ.1) hα.1

lemma PosOne.ne_zero {𝔪 : Ideal (𝓞 F)} {α : 𝓞 F} (hα : PosOne 𝔪 α) : α ≠ 0 := by
  rintro rfl
  have := hα.2 (Classical.arbitrary _)
  simp at this

omit [NumberField F] in
/-- The square of a nonzero element congruent to `1` is totally positive and congruent to `1`. -/
lemma posOne_sq {𝔪 : Ideal (𝓞 F)} {a : 𝓞 F} (ha : a ≠ 0) (h : a - 1 ∈ 𝔪) : PosOne 𝔪 (a ^ 2) := by
  refine ⟨?_, fun w ↦ ?_⟩
  · have : a ^ 2 - 1 = (a + 1) * (a - 1) := by ring
    rw [this]
    exact 𝔪.mul_mem_left _ h
  · rw [map_pow]
    have := sigO_ne_zero w ha
    positivity

omit [NumberField F] in
/-- An ideal prime to `𝔪` contains a totally positive element congruent to `1` modulo `𝔪`. -/
lemma exists_posOne_mem {𝔪 I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (hcop : I ⊔ 𝔪 = ⊤) :
    ∃ α ∈ I, PosOne 𝔪 α := by
  obtain ⟨i, hi, m, hm, him⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hcop)
  by_cases hi0 : i = 0
  · -- then `1 ∈ 𝔪`
    have h1 : (1 : 𝓞 F) ∈ 𝔪 := by rw [← him, hi0, zero_add]; exact hm
    have htop : 𝔪 = ⊤ := (Ideal.eq_top_iff_one _).2 h1
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact ⟨a ^ 2, I.pow_mem_of_mem ha 2 two_pos, posOne_sq ha0 (by rw [htop]; trivial)⟩
  · refine ⟨i ^ 2, I.pow_mem_of_mem hi 2 two_pos, posOne_sq hi0 ?_⟩
    have : i - 1 = -m := by rw [← him]; ring
    rw [this]
    exact 𝔪.neg_mem hm

/-- Two ideals are in the same narrow ray class modulo `𝔪`. -/
def RayEquiv (𝔪 I J : Ideal (𝓞 F)) : Prop :=
  ∃ α β : 𝓞 F, PosOne 𝔪 α ∧ PosOne 𝔪 β ∧ Ideal.span {α} * I = Ideal.span {β} * J

omit [NumberField F] in
lemma posOne_one (𝔪 : Ideal (𝓞 F)) : PosOne 𝔪 (1 : 𝓞 F) :=
  ⟨by simp, fun w ↦ by rw [map_one]; exact one_pos⟩

omit [NumberField F] in
lemma RayEquiv.refl (𝔪 I : Ideal (𝓞 F)) : RayEquiv 𝔪 I I :=
  ⟨1, 1, posOne_one 𝔪, posOne_one 𝔪, rfl⟩

omit [NumberField F] in
lemma RayEquiv.symm {𝔪 I J : Ideal (𝓞 F)} (h : RayEquiv 𝔪 I J) : RayEquiv 𝔪 J I := by
  obtain ⟨α, β, hα, hβ, h⟩ := h
  exact ⟨β, α, hβ, hα, h.symm⟩

omit [NumberField F] in
lemma RayEquiv.trans {𝔪 I J K : Ideal (𝓞 F)} (h : RayEquiv 𝔪 I J) (h' : RayEquiv 𝔪 J K) :
    RayEquiv 𝔪 I K := by
  obtain ⟨α, β, hα, hβ, h⟩ := h
  obtain ⟨γ, δ, hγ, hδ, h'⟩ := h'
  refine ⟨γ * α, β * δ, hγ.mul hα, hβ.mul hδ, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    mul_assoc, h, mul_left_comm, h', mul_assoc]

/-- **Same generator class, same narrow ray class.** If `I * 𝔟 = (γ)` and `I₀ * 𝔟 = (γ₀)`, with
`γ - γ₀ ∈ 𝔪 * 𝔟` and `γ`, `γ₀` of the same sign at every place, and `I₀` is prime to `𝔪`, then
`I` and `I₀` are in the same narrow ray class modulo `𝔪`. -/
theorem rayEquiv_of_mul_eq_span {𝔪 I I₀ 𝔟 : Ideal (𝓞 F)} {γ γ₀ : 𝓞 F} (hI₀ : I₀ ≠ ⊥)
    (hcop : I₀ ⊔ 𝔪 = ⊤) (h : I * 𝔟 = Ideal.span {γ}) (h₀ : I₀ * 𝔟 = Ideal.span {γ₀})
    (hγ₀ : γ₀ ≠ 0) (hcong : γ - γ₀ ∈ 𝔪 * 𝔟) (hsign : ∀ w : InfinitePlace F,
      0 < sigO w γ * sigO w γ₀) : RayEquiv 𝔪 I I₀ := by
  obtain ⟨α, hαI, hα⟩ := exists_posOne_mem hI₀ hcop
  -- `α * (γ - γ₀) = μ * γ₀` with `μ ∈ 𝔪`
  have h1 : α * (γ - γ₀) ∈ 𝔪 * Ideal.span {γ₀} := by
    rw [← h₀, ← mul_assoc, mul_comm 𝔪 I₀, mul_assoc]
    exact Ideal.mul_mem_mul hαI hcong
  obtain ⟨μ, hμ, hμeq⟩ := Ideal.mem_mul_span_singleton.1 h1
  have hβγ : (α + μ) * γ₀ = α * γ := by rw [add_mul, hμeq]; ring
  have hβ : PosOne 𝔪 (α + μ) := by
    refine ⟨?_, fun w ↦ ?_⟩
    · have : α + μ - 1 = (α - 1) + μ := by ring
      rw [this]
      exact 𝔪.add_mem hα.1 hμ
    · have h2 : sigO w (α + μ) * sigO w γ₀ = sigO w α * sigO w γ := by
        rw [← map_mul, ← map_mul, hβγ]
      have h3 : 0 < sigO w (α + μ) * (sigO w γ₀ * sigO w γ₀) := by
        rw [← mul_assoc, h2, mul_assoc]
        exact mul_pos (hα.2 w) (hsign w)
      have h4 : 0 < sigO w γ₀ * sigO w γ₀ := mul_self_pos.2 (sigO_ne_zero w hγ₀)
      exact pos_of_mul_pos_left h3 h4.le
  refine ⟨α, α + μ, hα, hβ, ?_⟩
  have hspan : Ideal.span {γ₀} ≠ (⊥ : Ideal (𝓞 F)) := by
    simpa [Ideal.span_singleton_eq_bot] using hγ₀
  have hcross : Ideal.span {γ₀} * I = Ideal.span {γ} * I₀ := by
    rw [← h₀, ← h]
    ring
  refine mul_left_cancel₀ hspan ?_
  calc Ideal.span {γ₀} * (Ideal.span {α} * I)
      = Ideal.span {α} * (Ideal.span {γ₀} * I) := by ring
    _ = Ideal.span {α * γ} * I₀ := by
        rw [hcross, ← mul_assoc, Ideal.span_singleton_mul_span_singleton]
    _ = Ideal.span {γ₀} * (Ideal.span {α + μ} * I₀) := by
        rw [← hβγ, ← Ideal.span_singleton_mul_span_singleton]
        ring

omit [NumberField F] [IsTotallyReal F] in
lemma mul_pos_of_sign_eq {a b : ℝ} (h : SignType.sign a = SignType.sign b) (ha : a ≠ 0) :
    0 < a * b := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · have hb : b < 0 := sign_eq_neg_one_iff.1 (h.symm.trans (sign_neg ha))
    exact mul_pos_of_neg_of_neg ha hb
  · have hb : 0 < b := sign_eq_one_iff.1 (h.symm.trans (sign_pos ha))
    exact mul_pos ha hb

/-- Finitely many ideals prime to `𝔪` meet every narrow ray class modulo `𝔪`. -/
theorem exists_finite_ray_hitting (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) :
    ∃ 𝒜 : Set (Ideal (𝓞 F)), 𝒜.Finite ∧ ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ 𝔪 = ⊤ →
      ∃ 𝔞 ∈ 𝒜, 𝔞 ≠ ⊥ ∧ 𝔞 ⊔ 𝔪 = ⊤ ∧ RayEquiv 𝔪 I 𝔞 := by
  classical
  choose 𝔟 h𝔟 using ClassGroup.mk0_surjective (R := 𝓞 F)
  have h𝔟0 : ∀ c, (𝔟 c : Ideal (𝓞 F)) ≠ ⊥ := fun c ↦ nonZeroDivisors.coe_ne_zero (𝔟 c)
  have hfin : ∀ c : ClassGroup (𝓞 F), Finite (𝓞 F ⧸ (𝔪 * (𝔟 c : Ideal (𝓞 F)))) :=
    fun c ↦ Ideal.finiteQuotientOfFreeOfNeBot _ (mul_ne_zero h𝔪 (h𝔟0 c))
  let X : Type _ := Σ c : ClassGroup (𝓞 F),
    (𝓞 F ⧸ (𝔪 * (𝔟 c : Ideal (𝓞 F)))) × (InfinitePlace F → SignType)
  have : Finite X := inferInstance
  let P : X → Ideal (𝓞 F) → Prop := fun x I ↦ I ≠ ⊥ ∧ I ⊔ 𝔪 = ⊤ ∧
    ∃ γ : 𝓞 F, I * (𝔟 x.1 : Ideal (𝓞 F)) = Ideal.span {γ} ∧
      Ideal.Quotient.mk (𝔪 * (𝔟 x.1 : Ideal (𝓞 F))) γ = x.2.1 ∧
      ∀ w, SignType.sign (sigO w γ) = x.2.2 w
  let f : X → Ideal (𝓞 F) := fun x ↦ if h : ∃ I, P x I then h.choose else ⊤
  refine ⟨Set.range f, Set.finite_range f, fun I hI hcop ↦ ?_⟩
  have hI0 : I ∈ (Ideal (𝓞 F))⁰ := mem_nonZeroDivisors_iff_ne_zero.2 hI
  set c : ClassGroup (𝓞 F) := (ClassGroup.mk0 ⟨I, hI0⟩)⁻¹ with hc
  have hprod0 : I * (𝔟 c : Ideal (𝓞 F)) ∈ (Ideal (𝓞 F))⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.2 (mul_ne_zero hI (h𝔟0 c))
  have hprin : (I * (𝔟 c : Ideal (𝓞 F))).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff hprod0]
    have : (⟨I * (𝔟 c : Ideal (𝓞 F)), hprod0⟩ : (Ideal (𝓞 F))⁰) = ⟨I, hI0⟩ * 𝔟 c := rfl
    rw [this, map_mul, h𝔟 c, hc, mul_inv_cancel]
  obtain ⟨γ, hγ⟩ := hprin.principal
  have hγ' : I * (𝔟 c : Ideal (𝓞 F)) = Ideal.span {γ} := hγ
  let x : X := ⟨c, Ideal.Quotient.mk _ γ, fun w ↦ SignType.sign (sigO w γ)⟩
  have hPx : ∃ I, P x I := ⟨I, hI, hcop, γ, hγ', rfl, fun w ↦ rfl⟩
  have hfx : f x = hPx.choose := dite_eq_left_of_eq_true (eq_true hPx)
  obtain ⟨hI₀, hcop₀, γ₀, hγ₀, hmk, hsg⟩ := hPx.choose_spec
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.2 rfl] at hγ'
    exact mul_ne_zero hI (h𝔟0 c) hγ'
  have hγ₀0 : γ₀ ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.2 rfl] at hγ₀
    exact mul_ne_zero hI₀ (h𝔟0 c) hγ₀
  refine ⟨f x, Set.mem_range_self x, by rw [hfx]; exact hI₀, by rw [hfx]; exact hcop₀, ?_⟩
  rw [hfx]
  refine rayEquiv_of_mul_eq_span hI₀ hcop₀ hγ' hγ₀ hγ₀0 ?_ fun w ↦ ?_
  · have : Ideal.Quotient.mk (𝔪 * (𝔟 c : Ideal (𝓞 F))) γ = Ideal.Quotient.mk _ γ₀ := hmk.symm
    exact Ideal.Quotient.eq.1 this
  · exact mul_pos_of_sign_eq (hsg w).symm (sigO_ne_zero w hγ0)

/-- **Representatives of the narrow ray classes.** There are finitely many nonzero ideals prime to
`𝔪` such that every nonzero ideal prime to `𝔪` is in the narrow ray class modulo `𝔪` of exactly
one of them. -/
theorem exists_ray_representatives (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) :
    ∃ 𝒜 : Finset (Ideal (𝓞 F)), (∀ 𝔞 ∈ 𝒜, 𝔞 ≠ ⊥ ∧ 𝔞 ⊔ 𝔪 = ⊤) ∧
      ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ 𝔪 = ⊤ → ∃! 𝔞, 𝔞 ∈ 𝒜 ∧ RayEquiv 𝔪 I 𝔞 := by
  classical
  obtain ⟨𝒜', hfin, hhit⟩ := exists_finite_ray_hitting 𝔪 h𝔪
  let Y : Type _ := {𝔞 : Ideal (𝓞 F) // 𝔞 ∈ 𝒜' ∧ 𝔞 ≠ ⊥ ∧ 𝔞 ⊔ 𝔪 = ⊤}
  have : Finite Y :=
    (hfin.subset fun 𝔞 (h𝔞 : 𝔞 ∈ {𝔞 : Ideal (𝓞 F) | 𝔞 ∈ 𝒜' ∧ 𝔞 ≠ ⊥ ∧ 𝔞 ⊔ 𝔪 = ⊤}) ↦
      h𝔞.1).to_subtype
  let S : Setoid Y := ⟨fun a b ↦ RayEquiv 𝔪 a.1 b.1,
    fun a ↦ RayEquiv.refl 𝔪 a.1, fun h ↦ h.symm, fun h h' ↦ h.trans h'⟩
  have : Fintype (Quotient S) := Fintype.ofFinite _
  refine ⟨univ.image fun q : Quotient S ↦ (q.out : Y).1, fun 𝔞 h𝔞 ↦ ?_, fun I hI hcop ↦ ?_⟩
  · obtain ⟨q, -, rfl⟩ := mem_image.1 h𝔞
    exact q.out.2.2
  · obtain ⟨𝔞, h𝔞, h𝔞0, h𝔞cop, hI𝔞⟩ := hhit I hI hcop
    let y : Y := ⟨𝔞, h𝔞, h𝔞0, h𝔞cop⟩
    have hout : RayEquiv 𝔪 (Quotient.mk S y).out.1 𝔞 := Quotient.mk_out (s := S) y
    refine ⟨(Quotient.mk S y).out.1, ⟨mem_image_of_mem _ (mem_univ _), hI𝔞.trans hout.symm⟩, ?_⟩
    rintro 𝔞' ⟨h𝔞', hI𝔞'⟩
    obtain ⟨q, -, rfl⟩ := mem_image.1 h𝔞'
    have h1 : RayEquiv 𝔪 q.out.1 (Quotient.mk S y).out.1 :=
      hI𝔞'.symm.trans (hI𝔞.trans hout.symm)
    have h2 : q = Quotient.mk S y := by
      rw [← Quotient.out_eq q, ← Quotient.out_eq (Quotient.mk S y)]
      exact Quotient.sound h1
    rw [h2]

/-! ### The ideals of one class, by a generator -/

omit [NumberField F] in
/-- An ideal in the narrow ray class of an ideal prime to `𝔪` is prime to `𝔪`. -/
lemma RayEquiv.sup_eq_top {𝔪 I J : Ideal (𝓞 F)} (h : RayEquiv 𝔪 I J) (hJ : J ⊔ 𝔪 = ⊤) :
    I ⊔ 𝔪 = ⊤ := by
  obtain ⟨α, β, -, hβ, h⟩ := h
  rw [Ideal.eq_top_iff_one] at hJ ⊢
  obtain ⟨j, hj, m, hm, hjm⟩ := Submodule.mem_sup.1 hJ
  have h1 : β * j ∈ I := by
    have : β * j ∈ Ideal.span {α} * I := by
      rw [h]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self β) hj
    exact Ideal.mul_le_right this
  refine Submodule.mem_sup.2 ⟨β * j, h1, 1 - β * j, ?_, by ring⟩
  have : 1 - β * j = m - (β - 1) * j := by linear_combination (-1 : 𝓞 F) * hjm
  rw [this]
  exact 𝔪.sub_mem hm (𝔪.mul_mem_right _ hβ.1)

/-- The totally positive units congruent to `1` modulo `𝔪`. -/
def rayUnits (𝔪 : Ideal (𝓞 F)) : Subgroup (𝓞 F)ˣ where
  carrier := {u | PosOne 𝔪 (u : 𝓞 F)}
  mul_mem' := fun ha hb ↦ by simpa using PosOne.mul ha hb
  one_mem' := by simpa using posOne_one 𝔪
  inv_mem' := by
    intro u hu
    refine ⟨?_, fun w ↦ ?_⟩
    · have : ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 = -((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ((u : 𝓞 F) - 1) := by
        rw [neg_mul, mul_sub, Units.inv_mul, mul_one]
        ring
      rw [this]
      exact 𝔪.mul_mem_left _ hu.1
    · have h1 : sigO w ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * sigO w (u : 𝓞 F) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      exact pos_of_mul_pos_left (by rw [h1]; exact one_pos) (hu.2 w).le

omit [NumberField F] in
lemma mem_rayUnits {𝔪 : Ideal (𝓞 F)} {u : (𝓞 F)ˣ} : u ∈ rayUnits 𝔪 ↔ PosOne 𝔪 (u : 𝓞 F) :=
  Iff.rfl

/-- The totally positive units congruent to `1` modulo a nonzero ideal have finite index. -/
theorem rayUnits_finiteIndex {𝔪 : Ideal (𝓞 F)} (h𝔪 : 𝔪 ≠ ⊥) : (rayUnits 𝔪).FiniteIndex := by
  classical
  have : Finite (𝓞 F ⧸ 𝔪) := Ideal.finiteQuotientOfFreeOfNeBot _ h𝔪
  let φ : (𝓞 F)ˣ → (𝓞 F ⧸ 𝔪) × (InfinitePlace F → SignType) :=
    fun u ↦ (Ideal.Quotient.mk 𝔪 u, fun w ↦ SignType.sign (sigO w u))
  have key : ∀ u v : (𝓞 F)ˣ, φ u = φ v → u⁻¹ * v ∈ rayUnits 𝔪 := by
    intro u v h
    have h1 : (v : 𝓞 F) - u ∈ 𝔪 := Ideal.Quotient.eq.1 (congrArg Prod.fst h).symm
    refine ⟨?_, fun w ↦ ?_⟩
    · have : ((u⁻¹ * v : (𝓞 F)ˣ) : 𝓞 F) - 1 = ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ((v : 𝓞 F) - u) := by
        rw [Units.val_mul, mul_sub, Units.inv_mul]
      rw [this]
      exact 𝔪.mul_mem_left _ h1
    · have hs : SignType.sign (sigO w (u : 𝓞 F)) = SignType.sign (sigO w (v : 𝓞 F)) :=
        congrFun (congrArg Prod.snd h) w
      have hpos := mul_pos_of_sign_eq hs (sigO_ne_zero w u.ne_zero)
      have h2 : sigO w ((u⁻¹ * v : (𝓞 F)ˣ) : 𝓞 F) * (sigO w (u : 𝓞 F) * sigO w (u : 𝓞 F)) =
          sigO w (u : 𝓞 F) * sigO w (v : 𝓞 F) := by
        rw [← map_mul, ← map_mul, ← map_mul]
        congr 1
        rw [Units.val_mul]
        calc ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * v * (u * u) = (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * u) * (u * v) := by
              ring
          _ = u * v := by rw [Units.inv_mul, one_mul]
      exact pos_of_mul_pos_left (by rw [h2]; exact hpos) (mul_self_nonneg _)
  have : Finite ((𝓞 F)ˣ ⧸ rayUnits 𝔪) := by
    refine Finite.of_injective (fun q : (𝓞 F)ˣ ⧸ rayUnits 𝔪 ↦ φ q.out) fun q q' h ↦ ?_
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    exact QuotientGroup.eq.2 (key _ _ h)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **The ideals of a narrow ray class, by a generator.** Let `𝔞` be prime to `𝔪` and
`𝔞 * 𝔟 = (N)` with `N` totally positive. An ideal `I` is in the narrow ray class of `𝔞` exactly
when `(N) * I = (γ) * 𝔞` for a totally positive `γ` with `γ - N ∈ 𝔪 * 𝔟`. -/
theorem rayEquiv_iff_exists_gen {𝔪 𝔞 𝔟 : Ideal (𝓞 F)} {N : 𝓞 F} (h𝔞 : 𝔞 ≠ ⊥)
    (hcop : 𝔞 ⊔ 𝔪 = ⊤) (h𝔞𝔟 : 𝔞 * 𝔟 = Ideal.span {N}) (hN : ∀ w, 0 < sigO w N)
    (I : Ideal (𝓞 F)) :
    RayEquiv 𝔪 I 𝔞 ↔ ∃ γ : 𝓞 F, (∀ w, 0 < sigO w γ) ∧ γ - N ∈ 𝔪 * 𝔟 ∧
      Ideal.span {N} * I = Ideal.span {γ} * 𝔞 := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    have := hN (Classical.arbitrary _)
    simp at this
  have hspanN : Ideal.span {N} ≠ (⊥ : Ideal (𝓞 F)) := by
    simpa [Ideal.span_singleton_eq_bot] using hN0
  have hN𝔞 : N ∈ 𝔞 := Ideal.mul_le_left (h𝔞𝔟 ▸ Ideal.mem_span_singleton_self N)
  have hN𝔟 : N ∈ 𝔟 := Ideal.mul_le_right (h𝔞𝔟 ▸ Ideal.mem_span_singleton_self N)
  constructor
  · rintro ⟨α, β, hα, hβ, h⟩
    have hα0 : Ideal.span {α} ≠ (⊥ : Ideal (𝓞 F)) := by
      simpa [Ideal.span_singleton_eq_bot] using hα.ne_zero
    have h1 : β * N ∈ Ideal.span {α} * I := by
      rw [h]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self β) hN𝔞
    obtain ⟨γ, -, hγ⟩ := Ideal.mem_span_singleton_mul.1 h1
    have hmain : Ideal.span {N} * I = Ideal.span {γ} * 𝔞 := by
      refine mul_left_cancel₀ hα0 ?_
      calc Ideal.span {α} * (Ideal.span {N} * I) = Ideal.span {N} * (Ideal.span {α} * I) := by
            ring
        _ = Ideal.span {β * N} * 𝔞 := by
            rw [h, ← mul_assoc, Ideal.span_singleton_mul_span_singleton, mul_comm N β]
        _ = Ideal.span {α} * (Ideal.span {γ} * 𝔞) := by
            rw [← hγ, ← Ideal.span_singleton_mul_span_singleton, mul_assoc]
    refine ⟨γ, fun w ↦ ?_, ?_, hmain⟩
    · have h2 : sigO w α * sigO w γ = sigO w β * sigO w N := by rw [← map_mul, ← map_mul, hγ]
      exact pos_of_mul_pos_right (by rw [h2]; exact mul_pos (hβ.2 w) (hN w)) (hα.2 w).le
    · have hγ𝔟 : γ ∈ 𝔟 := by
        have h3 : 𝔞 * Ideal.span {γ} ≤ 𝔞 * 𝔟 := by
          rw [mul_comm 𝔞 (Ideal.span {γ}), ← hmain, h𝔞𝔟]
          exact Ideal.mul_le_left
        have h4 : 𝔟 ∣ Ideal.span {γ} :=
          (mul_dvd_mul_iff_left h𝔞).1 (Ideal.dvd_iff_le.2 h3)
        exact Ideal.dvd_iff_le.1 h4 (Ideal.mem_span_singleton_self γ)
      have h5 : α * (γ - N) ∈ 𝔪 * 𝔟 := by
        have : α * (γ - N) = (β - α) * N := by rw [mul_sub, hγ]; ring
        rw [this]
        have hβα : β - α ∈ 𝔪 := by
          have : β - α = (β - 1) - (α - 1) := by ring
          rw [this]
          exact 𝔪.sub_mem hβ.1 hα.1
        exact Ideal.mul_mem_mul hβα hN𝔟
      have h6 : (1 - α) * (γ - N) ∈ 𝔪 * 𝔟 := by
        refine Ideal.mul_mem_mul ?_ (𝔟.sub_mem hγ𝔟 hN𝔟)
        have : 1 - α = -(α - 1) := by ring
        rw [this]
        exact 𝔪.neg_mem hα.1
      have : γ - N = α * (γ - N) + (1 - α) * (γ - N) := by ring
      rw [this]
      exact (𝔪 * 𝔟).add_mem h5 h6
  · rintro ⟨γ, hγpos, hγcong, hmain⟩
    obtain ⟨α, hα𝔞, hα⟩ := exists_posOne_mem h𝔞 hcop
    have h1 : α * (γ - N) ∈ 𝔪 * Ideal.span {N} := by
      rw [← h𝔞𝔟, ← mul_assoc, mul_comm 𝔪 𝔞, mul_assoc]
      exact Ideal.mul_mem_mul hα𝔞 hγcong
    obtain ⟨μ, hμ, hμeq⟩ := Ideal.mem_mul_span_singleton.1 h1
    have hβN : (α + μ) * N = α * γ := by rw [add_mul, hμeq]; ring
    have hβ : PosOne 𝔪 (α + μ) := by
      refine ⟨?_, fun w ↦ ?_⟩
      · have : α + μ - 1 = (α - 1) + μ := by ring
        rw [this]
        exact 𝔪.add_mem hα.1 hμ
      · have h2 : sigO w (α + μ) * sigO w N = sigO w α * sigO w γ := by
          rw [← map_mul, ← map_mul, hβN]
        exact pos_of_mul_pos_left (by rw [h2]; exact mul_pos (hα.2 w) (hγpos w)) (hN w).le
    refine ⟨α, α + μ, hα, hβ, mul_left_cancel₀ hspanN ?_⟩
    calc Ideal.span {N} * (Ideal.span {α} * I) = Ideal.span {α} * (Ideal.span {N} * I) := by ring
      _ = Ideal.span {α * γ} * 𝔞 := by
          rw [hmain, ← mul_assoc, Ideal.span_singleton_mul_span_singleton]
      _ = Ideal.span {N} * (Ideal.span {α + μ} * 𝔞) := by
          rw [← hβN, ← Ideal.span_singleton_mul_span_singleton]
          ring

omit [IsTotallyReal F] in
/-- Every element of the coset `N + 𝔪 * 𝔟` gives an ideal. -/
lemma exists_ideal_of_gen {𝔪 𝔞 𝔟 : Ideal (𝓞 F)} {N γ : 𝓞 F} (h𝔞𝔟 : 𝔞 * 𝔟 = Ideal.span {N})
    (hγ : γ - N ∈ 𝔪 * 𝔟) : ∃ I : Ideal (𝓞 F), Ideal.span {N} * I = Ideal.span {γ} * 𝔞 := by
  have hN𝔟 : N ∈ 𝔟 := Ideal.mul_le_right (h𝔞𝔟 ▸ Ideal.mem_span_singleton_self N)
  have hγ𝔟 : γ ∈ 𝔟 := by
    have : γ = (γ - N) + N := by ring
    rw [this]
    exact 𝔟.add_mem (Ideal.mul_le_right hγ) hN𝔟
  have h1 : Ideal.span {γ} * 𝔞 ≤ Ideal.span {N} := by
    rw [← h𝔞𝔟, mul_comm 𝔞 𝔟]
    exact Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).2 hγ𝔟)
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 h1
  exact ⟨I, hI.symm⟩

/-- **The generator of an ideal of a narrow ray class is unique up to the units of the ray.** -/
theorem exists_rayUnit_mul_eq {𝔪 𝔞 𝔟 I : Ideal (𝓞 F)} {N γ γ' : 𝓞 F} (h𝔞 : 𝔞 ≠ ⊥)
    (hI : I ⊔ 𝔪 = ⊤) (h𝔞𝔟 : 𝔞 * 𝔟 = Ideal.span {N}) (hN0 : N ≠ 0)
    (hγpos : ∀ w, 0 < sigO w γ) (hγ'pos : ∀ w, 0 < sigO w γ')
    (hγ : γ - N ∈ 𝔪 * 𝔟) (hγ' : γ' - N ∈ 𝔪 * 𝔟)
    (h : Ideal.span {N} * I = Ideal.span {γ} * 𝔞) (h' : Ideal.span {N} * I = Ideal.span {γ'} * 𝔞) :
    ∃ u ∈ rayUnits 𝔪, γ' = (u : 𝓞 F) * γ := by
  have hspan : Ideal.span {γ} = Ideal.span {γ'} := mul_right_cancel₀ h𝔞 (h.symm.trans h')
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 hspan
  refine ⟨u, ⟨?_, fun w ↦ ?_⟩, by rw [← hu, mul_comm]⟩
  · -- `(u - 1) * I ⊆ 𝔪`
    have hsub : ∀ i ∈ I, ((u : 𝓞 F) - 1) * i ∈ 𝔪 := by
      intro i hi
      have h1 : N * i ∈ Ideal.span {γ} * 𝔞 := by
        rw [← h]
        exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self N) hi
      obtain ⟨a, ha, hγa⟩ := Ideal.mem_span_singleton_mul.1 h1
      have h2 : ((u : 𝓞 F) - 1) * i * N ∈ 𝔪 * Ideal.span {N} := by
        have : ((u : 𝓞 F) - 1) * i * N = (γ' - γ) * a := by
          rw [← hu]
          calc ((u : 𝓞 F) - 1) * i * N = ((u : 𝓞 F) - 1) * (N * i) := by ring
            _ = ((u : 𝓞 F) - 1) * (γ * a) := by rw [hγa]
            _ = (γ * u - γ) * a := by ring
        rw [this, ← h𝔞𝔟, mul_comm 𝔞 𝔟, ← mul_assoc]
        refine Ideal.mul_mem_mul ?_ ha
        have : γ' - γ = (γ' - N) - (γ - N) := by ring
        rw [this]
        exact (𝔪 * 𝔟).sub_mem hγ' hγ
      obtain ⟨μ, hμ, hμeq⟩ := Ideal.mem_mul_span_singleton.1 h2
      have : μ = ((u : 𝓞 F) - 1) * i := mul_right_cancel₀ hN0 hμeq
      rw [← this]
      exact hμ
    obtain ⟨i, hi, m, hm, him⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hI)
    have : (u : 𝓞 F) - 1 = ((u : 𝓞 F) - 1) * i + ((u : 𝓞 F) - 1) * m := by
      rw [← mul_add, him, mul_one]
    rw [this]
    exact 𝔪.add_mem (hsub i hi) (𝔪.mul_mem_left _ hm)
  · have h2 : sigO w γ * sigO w (u : 𝓞 F) = sigO w γ' := by rw [← map_mul, hu]
    exact pos_of_mul_pos_right (by rw [h2]; exact hγ'pos w) (hγpos w).le

/-- The norm of the principal ideal of a totally positive integer is the product of its real
embeddings. -/
lemma absNorm_span_singleton_eq_prod {α : 𝓞 F} (hα : ∀ w, 0 < sigO w α) :
    ((Ideal.absNorm (Ideal.span {α}) : ℕ) : ℝ) = ∏ w : InfinitePlace F, sigO w α := by
  have hα' : TotPos (α : F) := hα
  rw [Ideal.absNorm_span_singleton]
  have h1 : ((Algebra.norm ℤ α : ℤ) : ℚ) = Algebra.norm ℚ (α : F) := Algebra.coe_norm_int α
  have h2 : 0 < Algebra.norm ℤ α := by
    have := norm_pos_of_totPos hα'
    rw [← h1] at this
    exact_mod_cast this
  have h3 : ((Algebra.norm ℤ α).natAbs : ℤ) = Algebra.norm ℤ α := Int.natAbs_of_nonneg h2.le
  calc (((Algebra.norm ℤ α).natAbs : ℕ) : ℝ) = (((Algebra.norm ℤ α).natAbs : ℤ) : ℝ) := by
        rw [Int.cast_natCast]
    _ = ((Algebra.norm ℤ α : ℤ) : ℝ) := by rw [h3]
    _ = ((Algebra.norm ℚ (α : F) : ℚ) : ℝ) := by rw [← h1, Rat.cast_intCast]
    _ = ∏ w : InfinitePlace F, sigO w α := norm_eq_prod_sig hα'

/-- **The norm of an ideal of a narrow ray class, by its generator**:
`N(I) * ∏ σ(N) = ∏ σ(γ) * N(𝔞)` when `(N) * I = (γ) * 𝔞`. -/
theorem absNorm_mul_prod_eq {𝔞 I : Ideal (𝓞 F)} {N γ : 𝓞 F} (hN : ∀ w, 0 < sigO w N)
    (hγ : ∀ w, 0 < sigO w γ) (h : Ideal.span {N} * I = Ideal.span {γ} * 𝔞) :
    (Ideal.absNorm I : ℝ) * ∏ w : InfinitePlace F, sigO w N =
      (∏ w : InfinitePlace F, sigO w γ) * (Ideal.absNorm 𝔞 : ℝ) := by
  have := congrArg (fun J ↦ ((Ideal.absNorm J : ℕ) : ℝ)) h
  simp only [map_mul, Nat.cast_mul] at this
  rw [absNorm_span_singleton_eq_prod hN, absNorm_span_singleton_eq_prod hγ] at this
  linarith

end New.OddPart.Shintani
