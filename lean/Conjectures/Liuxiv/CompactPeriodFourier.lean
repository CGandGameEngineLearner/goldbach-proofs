import Mathlib

/-!
# Fourier inversion for locally constant periods

The Fourier step in Liu v2, Lemma 8.1, pp. 77–78. A locally constant function on
a compact abelian group is reconstructed at every point by a single finite
quotient. In the character-family applications only locally constant
characters need to be parametrized.
-/

noncomputable section
namespace Liuxiv.CompactPeriodFourier

open MeasureTheory

variable {G : Type*} [AddCommGroup G]

section Periods

variable {B : Type*} (f : G → B)

/-- Translations fixing the function everywhere. -/
def periods : AddSubgroup G :=
  AddSubgroup.ofSub {a | ∀ y, f (a + y) = f y}
    ⟨0, by intro y; rw [zero_add]⟩ fun a ha b hb y => by
      change ∀ y, f (a + y) = f y at ha
      change ∀ y, f (b + y) = f y at hb
      rw [add_assoc, ha, ← hb (-b + y), add_neg_cancel_left]

theorem mem_periods (a : G) : a ∈ periods f ↔ ∀ y, f (a + y) = f y := Iff.rfl

theorem eq_of_mk_eq {x y : G}
    (e : QuotientAddGroup.mk' (periods f) x = QuotientAddGroup.mk' (periods f) y) :
    f x = f y := by
  have hp : x - y ∈ periods f := QuotientAddGroup.eq_iff_sub_mem.mp e
  simpa only [sub_add_cancel] using (mem_periods f _).mp hp y

variable [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]

/-- Compactness makes the local constancy uniform over all translates. -/
theorem isOpen_periods (hf : IsLocallyConstant f) : IsOpen (periods f : Set G) := by
  have ho : IsOpen {p : G × G | f (p.1 + p.2) = f p.2} :=
    ((hf.comp_continuous (continuous_fst.add continuous_snd)).comp₂
      (hf.comp_continuous continuous_snd) Prod.mk) {z : B × B | z.1 = z.2}
  have hs : ({0} : Set G) ×ˢ Set.univ ⊆ {p : G × G | f (p.1 + p.2) = f p.2} := by
    rintro ⟨x, y⟩ ⟨hx, _⟩
    change x = 0 at hx
    change f (x + y) = f y
    rw [hx, zero_add]
  obtain ⟨u, w, hu, _, h0, hw, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho hs
  apply (periods f).isOpen_of_mem_nhds (g := 0)
  exact Filter.mem_of_superset (hu.mem_nhds (h0 rfl)) fun a ha y =>
    huv (a := (a, y)) ⟨ha, hw (Set.mem_univ y)⟩

theorem finite_quotient (hf : IsLocallyConstant f) : Finite (G ⧸ periods f) :=
  (periods f).quotient_finite_of_isOpen (isOpen_periods f hf)

theorem locallyConstant_quotient (hf : IsLocallyConstant f) :
    IsLocallyConstant (QuotientAddGroup.mk' (periods f)) := by
  have : DiscreteTopology (G ⧸ periods f) :=
    QuotientAddGroup.discreteTopology (isOpen_periods f hf)
  exact (IsLocallyConstant.of_discrete (id : G ⧸ periods f → G ⧸ periods f)).comp_continuous
    QuotientAddGroup.continuous_mk

end Periods

variable [MeasurableSpace G] (μ : Measure G) (f : G → ℂ)

/-- The convention uses the inverse character in the coefficient. -/
def coeff (χ : AddChar G ℂ) : ℂ := ∫ y, f y * χ (-y) ∂μ

section Translation

variable [MeasurableAdd G] [μ.IsAddLeftInvariant]

/-- Left translation multiplies the Fourier coefficient by the character value. -/
theorem coeff_translate (χ : AddChar G ℂ) (a : G) :
    coeff μ (fun y => f (a + y)) χ = χ a * coeff μ f χ := by
  unfold coeff
  rw [← integral_const_mul, ← integral_add_left_eq_self
    (μ := μ) (fun y => χ a * (f y * χ (-y))) a]
  apply integral_congr_ae
  filter_upwards with y
  rw [mul_left_comm (χ a), ← χ.map_add_eq_mul, neg_add_rev, add_comm (-y), add_neg_cancel_left]

/-- A coefficient outside the annihilator of the period subgroup vanishes. -/
theorem coeff_eq_zero_of_period (χ : AddChar G ℂ) (a : G)
    (ha : a ∈ periods f) (hne : χ a ≠ 1) : coeff μ f χ = 0 := by
  have ht := coeff_translate μ f χ a
  rw [show (fun y => f (a + y)) = f from funext ha] at ht
  by_contra h
  exact hne ((mul_eq_right₀ h).mp ht.symm)

variable [IsProbabilityMeasure μ]

/-- Orthogonality of each quotient character after pullback to the ambient group. -/
theorem integral_sub_char {Q : Type*} [AddCommGroup Q] (q : G →+ Q)
    (hq : Function.Surjective q) (x : G) (ψ : AddChar Q ℂ) [Decidable (ψ = 0)] :
    (∫ y, ψ (q x - q y) ∂μ) = if ψ = 0 then 1 else 0 := by
  split
  · rename_i h
    subst ψ
    simp [AddChar.zero_apply, Measure.real]
  · rename_i h
    by_contra hI
    apply h
    refine AddChar.ext _ _ fun z => ?_
    obtain ⟨a, rfl⟩ := hq z
    rw [AddChar.zero_apply]
    apply (mul_eq_right₀ hI).mp
    rw [← integral_const_mul]
    refine Eq.trans ?_ (integral_add_left_eq_self (μ := μ) (fun y => ψ (q x - q y)) (-a))
    apply integral_congr_ae
    filter_upwards with y
    rw [← ψ.map_add_eq_mul, map_add q, map_neg q]
    congr 1
    abel

end Translation

variable [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [BorelSpace G]
  [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

/-- Inversion works with any finite locally constant quotient through which the
function factors. The measure on the quotient is not an extra input. -/
theorem finite_inversion {Q : Type*} [AddCommGroup Q] [Finite Q] (q : G →+ Q)
    (hsur : Function.Surjective q) (hlc : IsLocallyConstant q)
    (hf : IsLocallyConstant f) (hdesc : ∀ x y, q x = q y → f x = f y) (x : G) :
    f x = ∑ ψ : AddChar Q ℂ, coeff μ f (ψ.compAddMonoidHom q) * ψ (q x) := by
  classical
  let _ := Fintype.ofFinite Q
  have hchar (ψ : AddChar Q ℂ) : Continuous fun y => ψ (q x - q y) :=
    (hlc.comp fun z => ψ (q x - z)).continuous
  have hsum : (∫ y, ∑ ψ : AddChar Q ℂ, ψ (q x - q y) ∂μ) = 1 := by
    rw [integral_finsetSum]
    · simp_rw [integral_sub_char μ q hsur]
      simp
    · intro ψ _
      exact (hchar ψ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    f x = ∫ y, f x * ∑ ψ : AddChar Q ℂ, ψ (q x - q y) ∂μ := by
      rw [integral_const_mul, hsum, mul_one]
    _ = ∫ y, ∑ ψ : AddChar Q ℂ, f y * ψ (q x - q y) ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
      split
      · rename_i he
        rw [hdesc x y (sub_eq_zero.mp he)]
      · rw [mul_zero, mul_zero]
    _ = ∑ ψ : AddChar Q ℂ, ∫ y, f y * ψ (q x - q y) ∂μ := by
      apply integral_finsetSum
      intro ψ _
      exact (hf.continuous.mul (hchar ψ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    _ = ∑ ψ : AddChar Q ℂ, coeff μ f (ψ.compAddMonoidHom q) * ψ (q x) := by
      apply Finset.sum_congr rfl
      intro ψ _
      rw [coeff, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with y
      rw [AddChar.compAddMonoidHom_apply, map_neg q, mul_assoc, ← ψ.map_add_eq_mul, add_comm (-(q y)), sub_eq_add_neg]

/-- Pointwise Fourier inversion on the canonical finite quotient by all periods. -/
theorem inversion (hf : IsLocallyConstant f) (x : G) :
    let _ : Finite (G ⧸ periods f) := finite_quotient f hf
    let q := QuotientAddGroup.mk' (periods f)
    f x = ∑ ψ : AddChar (G ⧸ periods f) ℂ, coeff μ f (ψ.compAddMonoidHom q) * ψ (q x) := by
  have : Finite (G ⧸ periods f) := finite_quotient f hf
  exact finite_inversion μ f (QuotientAddGroup.mk' (periods f))
    (QuotientAddGroup.mk'_surjective _) (locallyConstant_quotient f hf) hf
    (fun _ _ => eq_of_mk_eq f) x

variable {A : Type*} (χ : A → AddChar G ℂ)

/-- Only the locally constant characters need to occur in the given family. -/
theorem all_coeff_zero_iff (hf : IsLocallyConstant f)
    (hχ : ∀ ψ : AddChar G ℂ, IsLocallyConstant ψ → ∃ a, χ a = ψ) :
    (∀ a, coeff μ f (χ a) = 0) ↔ f = 0 := by
  constructor
  · intro hz
    funext x
    have : Finite (G ⧸ periods f) := finite_quotient f hf
    rw [inversion μ f hf x]
    apply Finset.sum_eq_zero
    intro ψ _
    let q := QuotientAddGroup.mk' (periods f)
    obtain ⟨a, ha⟩ := hχ (ψ.compAddMonoidHom q) ((locallyConstant_quotient f hf).comp ψ)
    change coeff μ f (ψ.compAddMonoidHom q) * ψ (q x) = 0
    rw [← ha, hz, zero_mul]
  · rintro rfl a
    simp [coeff]

/-- A nonzero value produces a nonvanishing Fourier coefficient in any such family. -/
theorem exists_coeff_ne_zero (hf : IsLocallyConstant f)
    (hχ : ∀ ψ : AddChar G ℂ, IsLocallyConstant ψ → ∃ a, χ a = ψ)
    (hne : f 0 ≠ 0) : ∃ a, coeff μ f (χ a) ≠ 0 := by
  by_contra! h
  exact hne (congrFun ((all_coeff_zero_iff μ f χ hf hχ).mp h) 0)

/-- A translated integrand representing each coefficient gives a nonzero period.
The translation identity can hold almost everywhere. -/
theorem exists_translated_period (hf : IsLocallyConstant f)
    (hχ : ∀ ψ : AddChar G ℂ, IsLocallyConstant ψ → ∃ a, χ a = ψ)
    (hne : f 0 ≠ 0) (P : A → G → ℂ) (t : A → G)
    (hP : ∀ a, ∀ᵐ y ∂μ, P a (t a + y) = f y * χ a (-y)) :
    ∃ a, (∫ y, P a y ∂μ) ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero μ f χ hf hχ hne
  refine ⟨a, ?_⟩
  rw [← integral_add_left_eq_self (μ := μ) (P a) (t a), integral_congr_ae (hP a)]
  exact ha

section Commutator

variable {H : Type*} [Group H] (N : Subgroup H) (η : N → ℂ)
  (l : A → H) (r : G → H) (w : G → ℂ) (F : H → ℂ)

/-- The extra weight is the inverse of the extended character on a lift of a
class. Neither family of lifts needs to be a homomorphism. -/
def periodFunction (g : H) (y : G) : ℂ := w y * F (r y * g)

omit [MeasurableSpace G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
  [BorelSpace G] in
/-- For the commutator convention in Liu v2, Lemma 8.1(i), the identity
`u * r * l = l * r` forces the inverse frequency in the translated integrand.
Here the two laws for `F` are the transformation laws (8.1). -/
theorem periodFunction_translate
    (he : ∀ (u : N) (z : H), F (u.val * z) = η u * F z)
    (hi : ∀ a z, F (l a * z) = F z)
    (hc : ∀ a y, ∃ u : N,
      u.val = l a * r y * (l a)⁻¹ * (r y)⁻¹ ∧ η u = χ a y)
    (a : A) (g : H) (y : G) :
    periodFunction r w F (l a * g) y = periodFunction r w F g y * χ a (-y) := by
  obtain ⟨u, hu, hχ⟩ := hc a y
  have hm : u.val * (r y * (l a * g)) = l a * (r y * g) := by
    rw [hu]
    group
  have ht := he u (r y * (l a * g))
  rw [hm, hi, hχ] at ht
  unfold periodFunction
  rw [ht, mul_assoc, mul_assoc, mul_comm (χ a y), mul_assoc, ← AddChar.map_add_eq_mul,
    neg_add_cancel, AddChar.map_zero_eq_one, mul_one]

omit [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [BorelSpace G]
  [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] in
/-- Translation in the ambient group realizes the coefficient exactly. -/
theorem coeff_eq_translated_period
    (he : ∀ (u : N) (z : H), F (u.val * z) = η u * F z)
    (hi : ∀ a z, F (l a * z) = F z)
    (hc : ∀ a y, ∃ u : N,
      u.val = l a * r y * (l a)⁻¹ * (r y)⁻¹ ∧ η u = χ a y)
    (a : A) (g : H) :
    coeff μ (periodFunction r w F g) (χ a) =
      ∫ y, periodFunction r w F (l a * g) y ∂μ := by
  apply integral_congr_ae
  filter_upwards with y
  exact (periodFunction_translate χ N η l r w F he hi hc a g y).symm

/-- The Fourier and commutator step of Lemma 8.1. The character parametrization,
the quotient integrand and the equivariance laws are inputs. -/
theorem exists_period_of_commutator
    (hχ : ∀ ψ : AddChar G ℂ, IsLocallyConstant ψ → ∃ a, χ a = ψ)
    (he : ∀ (u : N) (z : H), F (u.val * z) = η u * F z)
    (hi : ∀ a z, F (l a * z) = F z)
    (hc : ∀ a y, ∃ u : N,
      u.val = l a * r y * (l a)⁻¹ * (r y)⁻¹ ∧ η u = χ a y)
    (g : H) (hf : IsLocallyConstant (periodFunction r w F g))
    (hne : periodFunction r w F g 0 ≠ 0) :
    ∃ a : A, (∫ y, w y * F (r y * (l a * g)) ∂μ) ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero μ _ χ hf hχ hne
  rw [coeff_eq_translated_period μ χ N η l r w F he hi hc] at ha
  exact ⟨a, ha⟩

/-- Transfer once the two periods have been written as integrals of the same
inner function `F`. No choice of lift on either side is required to respect the
group law, and the parameter that witnesses the original period is retained. -/
theorem exists_y_period_of_x_period
    (hχ : ∀ ψ : AddChar G ℂ, IsLocallyConstant ψ → ∃ a, χ a = ψ)
    (he : ∀ (u : N) (z : H), F (u.val * z) = η u * F z)
    (hi : ∀ a z, F (l a * z) = F z)
    (hc : ∀ a y, ∃ u : N,
      u.val = l a * r y * (l a)⁻¹ * (r y)⁻¹ ∧ η u = χ a y)
    (hr : r 0 = 1) (hw : w 0 = 1)
    {X : Type*} [MeasurableSpace X] (ν : Measure X) (s : X → H) (b : X → ℂ)
    (g : H) (hf : ∀ x, IsLocallyConstant (periodFunction r w F (s x * g)))
    (hne : (∫ x, b x * F (s x * g) ∂ν) ≠ 0) :
    ∃ (x : X) (a : A), b x * F (s x * g) ≠ 0 ∧
      (∫ y, w y * F (r y * (l a * (s x * g))) ∂μ) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne_zero_of_integral_ne_zero hne
  have h0 : periodFunction r w F (s x * g) 0 ≠ 0 := by
    rw [periodFunction, hr, hw, one_mul, one_mul]
    intro h
    exact hx (by rw [h, mul_zero])
  obtain ⟨a, ha⟩ := exists_period_of_commutator μ χ N η l r w F hχ he hi hc _ (hf x) h0
  exact ⟨x, a, hx, ha⟩

end Commutator

end Liuxiv.CompactPeriodFourier
end
