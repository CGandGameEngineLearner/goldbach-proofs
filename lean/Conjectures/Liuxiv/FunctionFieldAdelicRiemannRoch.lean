import Conjectures.Liuxiv.FunctionFieldCharacterDivisor

/-!
# Riemann–Roch from adelic Fourier duality

Liu, 2612.0205v1, pp. 21 and 29 (effective representatives) and p. 62
(the conductor). The dualizing divisor is specified intrinsically by a
nonzero character of the additive adelic quotient. The constant is the
adelic obstruction dimension. No model of a curve is required.
-/

noncomputable section
namespace Liuxiv.FunctionFieldAdelicRiemannRoch

open FunctionFieldAdeleCocompact FunctionFieldAdeleObstruction FunctionFieldIdeleDegree
open FunctionFieldRiemannRochBounds FunctionFieldRiemannInequality FunctionFieldRationalDivisors
open FunctionFieldIdeleDivisor FunctionFieldAdeleDuality FunctionFieldAdeleFourier
open FunctionFieldCharacterDivisor PrincipalAdeleDiscreteness FunctionFieldPoleGrowth

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (χ φ : AddChar (FunctionFieldAdeleRing k F) ℂ)
    (D E : GlobalFunctionFieldPlace k F →₀ ℤ)

theorem mul_mem_box (u : (FunctionFieldAdeleRing k F)ˣ) (x : FunctionFieldAdeleRing k F) :
    u.val * x ∈ box h D ↔ x ∈ box h (D + divisor h u) := by
  apply forall_congr'
  intro w
  change (lift h D).val w * (u.val w * x w) ∈ w.localIntegers ↔
    (lift h (D + divisor h u)).val w * x w ∈ w.localIntegers
  by_cases he : x w = 0
  · rw [he,mul_zero,mul_zero,mul_zero]
  let y := Units.mk0 (x w) he
  let z := ideleGroupEquiv k F u w
  refine (local_bound_iff h D w (z * y)).trans (Iff.trans ?_
    (local_bound_iff h (D + divisor h u) w y).symm)
  rw [ordAt_mul,Finsupp.add_apply,divisor_apply,add_assoc]

theorem image_box (u : (FunctionFieldAdeleRing k F)ˣ) :
    (fun x => u.val * x) '' box h D = box h (D - divisor h u) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [mul_mem_box,sub_add_cancel]
  · intro hx
    refine ⟨u.inv * x,?_,by dsimp only; rw [← mul_assoc,Units.val_inv,one_mul]⟩
    change (u⁻¹).val * x ∈ box h D
    rwa [mul_mem_box,divisor_inv,← sub_eq_add_neg]

theorem kills_orbit (u : Fˣ) :
    kills h (orbit h χ u.val) E ↔ kills h χ (E - principalDivisor h u) := by
  unfold kills principalDivisor
  rw [← image_box,Set.forall_mem_image]
  rfl

theorem conductor_orbit (hd : conductor h χ D) (u : Fˣ) :
    conductor h (orbit h χ u.val) (D + principalDivisor h u) := by
  intro B
  rw [kills_orbit,hd,sub_le_iff_le_add]

theorem conductor_translate (hd : conductor h χ D) (u : Fˣ) :
    conductor h (orbit h χ u.val) E ↔ E = D + principalDivisor h u := by
  have he := conductor_orbit h χ D hd u
  exact ⟨fun hx => conductor_unique h _ E _ hx he,fun hx => hx.symm ▸ he⟩


theorem same_class (hn : χ ≠ 0) (hp : principalTrivial h χ)
    (hc : IsLocallyConstant χ) (hd : conductor h χ D)
    (hn' : φ ≠ 0) (hp' : principalTrivial h φ)
    (hc' : IsLocallyConstant φ) (he : conductor h φ E) :
    ∃ u : Fˣ, orbit h χ u.val = φ ∧ E = D + principalDivisor h u := by
  obtain ⟨a,ha,_⟩ := exists_unique_orbit h χ φ hn hp hp' hc hc'
  have hz : a ≠ 0 := by
    intro hz
    rw [hz,map_zero] at ha
    exact hn' ha.symm
  refine ⟨Units.mk0 a hz,ha,(conductor_translate h χ D E hd _).mp ?_⟩
  change conductor h (orbit h χ a) E
  rwa [ha]

variable (hn : χ ≠ 0) (hp : principalTrivial h χ) (hc : IsLocallyConstant χ)
    (hd : conductor h χ D)

include hd in
theorem frequency_iff (a : F) :
    frequency h χ hp a ∈ frequencies h E ↔ a ∈ space h (D-E) := by
  constructor
  · intro ha
    by_cases hz : a = 0
    · rw [hz]
      exact (space h (D-E)).zero_mem
    let u := Units.mk0 a hz
    have he : E ≤ D + principalDivisor h u :=
      (conductor_orbit h χ D hd u E).mp ((freq_iff h χ E hp a).mp ha)
    apply (mem_space_unit h (D-E) u).mpr
    intro w
    have hw := he w
    rw [Finsupp.add_apply,principalDivisor] at hw
    rw [Finsupp.sub_apply]
    omega
  · intro ha
    exact section_freq h χ D E hp ((hd D).mpr le_rfl) ⟨a,ha⟩

def sectionFrequency (hp : principalTrivial h χ) (hd : conductor h χ D) :
    space h (D-E) → frequencies h E :=
  fun a => ⟨frequency h χ hp a.val,(frequency_iff h χ D E hp hd a.val).mpr a.property⟩

include hn hc in
theorem section_bijective : Function.Bijective (sectionFrequency h χ D E hp hd) := by
  constructor
  · exact fun _ _ he => Subtype.ext (frequency_injective h χ hn hp (congrArg Subtype.val he))
  · intro ψ
    obtain ⟨a,ha,_⟩ := frequency_exhaustive h χ hn hp hc ψ.val (lc_of_mem h E ψ.property)
    have mem : frequency h χ hp a ∈ frequencies h E := ha.symm ▸ ψ.property
    exact ⟨⟨a,(frequency_iff h χ D E hp hd a).mp mem⟩,Subtype.ext ha⟩



def sectionEquiv (hn : χ ≠ 0) (hp : principalTrivial h χ) (hc : IsLocallyConstant χ)
    (hd : conductor h χ D) : space h (D-E) ≃ frequencies h E :=
  Equiv.ofBijective (sectionFrequency h χ D E hp hd) (section_bijective h χ D E hn hp hc hd)

theorem sectionEquiv_apply (a : space h (D-E)) :
    (sectionEquiv h χ D E hn hp hc hd a).val = frequency h χ hp a.val := rfl

include hn hp hc hd in
theorem card_eq : Nat.card (space h (D-E)) = Nat.card (frequencies h E) :=
  Nat.card_congr (sectionEquiv h χ D E hn hp hc hd)

include hn hp hc hd in
theorem dual_dimension : (ell h (D-E) : ℤ) = riemannConstant h - defect h E := by
  have : Finite k := h.1
  let := Fintype.ofFinite k
  have := space_finiteDimensional h (D-E)
  have he := card_eq h χ D E hn hp hc hd
  rw [frequencies_card,Module.natCard_eq_pow_finrank (K := k)] at he
  have hk : 1 < Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have he' : ell h (D-E) = (riemannConstant h - defect h E).toNat :=
    Nat.pow_right_injective hk he
  have := defect_le h E
  omega

include hn hp hc hd in
theorem riemann_roch :
    (ell h E : ℤ) - ell h (D-E) = 1 + weighted E - riemannConstant h := by
  have he := dual_dimension h χ D E hn hp hc hd
  unfold defect at he
  omega

include hn hp hc hd in
theorem conductor_ell : (ell h D : ℤ) = riemannConstant h := by
  simpa only [sub_zero,defect_zero] using dual_dimension h χ D 0 hn hp hc hd

include hn hp hc hd in
theorem conductor_degree : weighted D = 2 * riemannConstant h - 2 := by
  have he := riemann_roch h χ D D hn hp hc hd
  rw [sub_self,ell_zero] at he
  have := conductor_ell h χ D hn hp hc hd
  omega

include hn hp hc hd in
theorem cover_iff_zero : covers h E ↔ ell h (D-E) = 0 := by
  rw [covers_iff]
  have := dual_dimension h χ D E hn hp hc hd
  omega



def pullback : AddChar (Obstruction h E) ℂ ≃ frequencies h E :=
  Equiv.ofInjective _ (AddChar.compAddMonoidHom_injective_left _ (projection_surjective h E))

theorem pullback_symm_mk (ψ : frequencies h E) (x : FunctionFieldAdeleRing k F) :
    (pullback h E).symm ψ (obstruction h E x) = ψ.val (QuotientAddGroup.mk x) := by
  obtain ⟨φ,rfl⟩ := (pullback h E).surjective ψ
  rw [Equiv.symm_apply_apply]
  rfl

def duality (hn : χ ≠ 0) (hp : principalTrivial h χ) (hc : IsLocallyConstant χ)
    (hd : conductor h χ D) : space h (D-E) ≃+ AddChar (Obstruction h E) ℂ where
  toEquiv := (sectionEquiv h χ D E hn hp hc hd).trans (pullback h E).symm
  map_add' a b := by
    apply AddChar.ext
    intro y
    obtain ⟨x,rfl⟩ := obstruction_surjective h E y
    change (pullback h E).symm (sectionEquiv h χ D E hn hp hc hd (a+b)) (obstruction h E x) =
      (pullback h E).symm (sectionEquiv h χ D E hn hp hc hd a) (obstruction h E x) *
      (pullback h E).symm (sectionEquiv h χ D E hn hp hc hd b) (obstruction h E x)
    simp only [pullback_symm_mk,sectionEquiv_apply,frequency_mk,Submodule.coe_add,
      map_add,add_mul,AddChar.map_add_eq_mul]

theorem duality_eval (a : space h (D-E)) (x : FunctionFieldAdeleRing k F) :
    duality h χ D E hn hp hc hd a (obstruction h E x) = χ (diagonalEmbedding h a.val * x) :=
  pullback_symm_mk h E (sectionEquiv h χ D E hn hp hc hd a) x

include hn hp hc hd in
theorem approximation (x : FunctionFieldAdeleRing k F) :
    (∃ y : F, x - diagonalEmbedding h y ∈ box h E) ↔
      ∀ a ∈ space h (D-E), χ (diagonalEmbedding h a * x) = 1 := by
  rw [← approximation_iff]
  constructor
  · exact fun H a ha => H _ ((frequency_iff h χ D E hp hd a).mpr ha)
  · intro H ψ hψ
    obtain ⟨a,ha⟩ := (sectionEquiv h χ D E hn hp hc hd).surjective ⟨ψ,hψ⟩
    have he : frequency h χ hp a.val = ψ := congrArg Subtype.val ha
    rw [← he,frequency_mk]
    exact H a.val a.property


include hn hp hc hd in
theorem boundary (he : weighted E = 2 * riemannConstant h - 2) :
    ¬ covers h E ↔ ∃ u : Fˣ, D - E = principalDivisor h u := by
  have hdeg : weighted (D-E) = 0 := by
    rw [map_sub,conductor_degree h χ D hn hp hc hd,he,sub_self]
  rw [cover_iff_zero h χ D E hn hp hc hd,← ell_pos_degree_zero_iff _ h hdeg,
    Nat.pos_iff_ne_zero]

include hn hp hc hd in
theorem boundary_dimension (he : weighted E = 2 * riemannConstant h - 2) :
    (ell h E : ℤ) = riemannConstant h ↔ ∃ u : Fˣ, D - E = principalDivisor h u := by
  rw [← boundary h χ D E hn hp hc hd he,cover_iff_zero h χ D E hn hp hc hd]
  have hs := riemann_roch h χ D E hn hp hc hd
  have hu : (ell h (D-E) : ℤ) ≤ 1 := by
    by_cases hx : ell h (D-E) = 0
    · simp [hx]
    have hu := ell_upper _ h (Nat.pos_of_ne_zero hx)
    rw [map_sub,conductor_degree h χ D hn hp hc hd,he,sub_self,add_zero] at hu
    exact hu
  omega

theorem stable_range (he : 2 * riemannConstant h - 2 < weighted E) :
    covers h E ∧ (ell h E : ℤ) = 1 + weighted E - riemannConstant h := by
  obtain ⟨ψ,K,hψ,hp,hc,hK⟩ := exists_pair h
  have hz : ell h (K-E) = 0 := ell_zero_of_degree_neg _ h (by
    rw [map_sub,conductor_degree h ψ K hψ hp hc hK]
    exact sub_neg.mpr he)
  refine ⟨(cover_iff_zero h ψ K E hψ hp hc hK).mpr hz,?_⟩
  simpa only [hz,Nat.cast_zero,sub_zero] using riemann_roch h ψ K E hψ hp hc hK

theorem sharp_threshold :
    ∃ K : GlobalFunctionFieldPlace k F →₀ ℤ,
      weighted K = 2 * riemannConstant h - 2 ∧ ¬ covers h K ∧
      ∀ B, weighted K < weighted B → covers h B := by
  obtain ⟨ψ,K,hψ,hp,hc,hK⟩ := exists_pair h
  have hk := conductor_degree h ψ K hψ hp hc hK
  refine ⟨K,hk,?_,fun B hb => (stable_range h B (hk ▸ hb)).1⟩
  rw [cover_iff_zero h ψ K K hψ hp hc hK,sub_self,ell_zero]
  decide

theorem exists_dualizing_divisor :
    ∃ K : GlobalFunctionFieldPlace k F →₀ ℤ,
      weighted K = 2 * riemannConstant h - 2 ∧ (ell h K : ℤ) = riemannConstant h ∧
      ∀ B, (ell h B : ℤ) - ell h (K-B) = 1 + weighted B - riemannConstant h := by
  obtain ⟨ψ,K,hψ,hp,hc,hK⟩ := exists_pair h
  exact ⟨K,conductor_degree h ψ K hψ hp hc hK,conductor_ell h ψ K hψ hp hc hK,
    fun B => riemann_roch h ψ K B hψ hp hc hK⟩

end Liuxiv.FunctionFieldAdelicRiemannRoch
