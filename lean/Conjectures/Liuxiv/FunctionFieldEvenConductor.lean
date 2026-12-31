import Conjectures.Liuxiv.FunctionFieldCharacterDivisor

/-!
# A common additive character with even conductor in characteristic two

Liu, 2612.0205v1, p. 62. Instead of identifying a differential, use
rationality of the dual of the adelic class group to annihilate squares.
The residue field is perfect, so the last nontrivial local layer cannot
have even order. This gives a simultaneous square scaling at all places.
-/

noncomputable section
namespace Liuxiv.FunctionFieldEvenConductor

open FunctionFieldAdeleCocompact FunctionFieldAdeleDuality FunctionFieldCharacterDivisor
open FunctionFieldIdeleDivisor FunctionFieldRiemannInequality DiscreteValuationOrder
open IsLocalRing Filter

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (χ : AddChar (FunctionFieldAdeleRing k F) ℂ)
    (D : GlobalFunctionFieldPlace k F →₀ ℤ) (v : GlobalFunctionFieldPlace k F)

include h in
theorem exists_nonsquare :
    ∃ c : F, ∀ a : F, c ≠ a ^ 2 := by
  obtain ⟨w⟩ := nonempty_place h
  have := isDiscreteValuationRing w h
  obtain ⟨u,hu⟩ := exists_order_one w.valSubring.valuation
  refine ⟨u.val,fun a ha => ?_⟩
  have hz : a ≠ 0 := by
    rintro rfl
    exact u.ne_zero (ha.trans (by simp))
  let b := Units.mk0 a hz
  have he : u = b * b := Units.ext (by rw [ha,sq]; rfl)
  rw [he,ord_mul] at hu
  omega

theorem orbit_lc (hc : IsLocallyConstant χ) (a : F) :
    IsLocallyConstant (orbit h χ a) :=
  hc.comp_continuous (continuous_const.mul continuous_id)

theorem orbit_ne_zero (hn : χ ≠ 0) {a : F} (ha : a ≠ 0) : orbit h χ a ≠ 0 :=
  fun he => ha (orbit_injective h χ hn (he.trans (map_zero (orbit h χ)).symm))

variable [CharP F 2]

include h in
theorem adele_char : CharP (FunctionFieldAdeleRing k F) 2 := by
  have := (diagonalEmbedding_injective h).nontrivial
  exact CharP.of_ringHom_of_ne_zero (diagonalEmbedding h) 2 (by decide)

omit [Algebra (RatFunc k) F] in
theorem residue_char : CharP v.localResidueField 2 := by
  have := (algebraMap k F).charP (algebraMap k F).injective 2
  exact CharP.of_ringHom_of_ne_zero (algebraMap k v.localResidueField) 2 (by decide)

def onSquares : AddChar (FunctionFieldAdeleRing k F) ℂ :=
  letI := adele_char h
  χ.compAddMonoidHom (frobenius (FunctionFieldAdeleRing k F) 2).toAddMonoidHom

theorem onSquares_apply (x : FunctionFieldAdeleRing k F) :
    onSquares h χ x = χ (x ^ 2) := rfl

theorem square_principal (hp : principalTrivial h χ) : principalTrivial h (onSquares h χ) := by
  intro a
  rw [onSquares_apply,← map_pow]
  exact hp _

theorem square_lc (hc : IsLocallyConstant χ) : IsLocallyConstant (onSquares h χ) :=
  hc.comp_continuous (continuous_id.pow 2)

theorem onSquares_scale (a : F) :
    onSquares h (orbit h χ (a^2)) = orbit h (onSquares h χ) a := by
  apply AddChar.ext
  intro x
  rw [onSquares_apply,orbit_apply,orbit_apply,onSquares_apply,mul_pow,map_pow]

theorem onSquares_sub (φ : AddChar (FunctionFieldAdeleRing k F) ℂ) :
    onSquares h (χ-φ) = onSquares h χ - onSquares h φ := by
  apply AddChar.ext
  intro x
  simp only [onSquares_apply,AddChar.sub_apply']

theorem square_null_dilate (hn : χ ≠ 0) (hp : principalTrivial h χ) (hc : IsLocallyConstant χ) :
    ∃ d : F, d ≠ 0 ∧ onSquares h (orbit h χ d) = 0 := by
  obtain ⟨a,ha,_⟩ := exists_unique_orbit h χ (onSquares h χ) hn hp
    (square_principal h χ hp) hc (square_lc h χ hc)
  by_cases hz : a = 0
  · rw [hz,map_zero] at ha
    exact ⟨1,one_ne_zero,by rw [orbit_one,← ha]⟩
  obtain ⟨c,hc'⟩ := exists_nonsquare h
  obtain ⟨b,hb,_⟩ := exists_unique_orbit h χ (onSquares h (orbit h χ c)) hn hp
    (square_principal h _ (orbit_principal h χ hp c)) hc (square_lc h _ (orbit_lc h χ hc c))
  refine ⟨c - (b / a)^2,sub_ne_zero.mpr (hc' _),?_⟩
  rw [map_sub,onSquares_sub,onSquares_scale,← ha,orbit_mul,mul_div_cancel₀ _ hz,← hb,sub_self]

include h in
theorem exists_square_null :
    ∃ ψ : AddChar (FunctionFieldAdeleRing k F) ℂ,
      ψ ≠ 0 ∧ principalTrivial h ψ ∧ IsLocallyConstant ψ ∧
      ∀ x : FunctionFieldAdeleRing k F, ψ (x ^ 2) = 1 := by
  obtain ⟨ψ,hψ,hp,hc⟩ := exists_character h
  obtain ⟨d,hd,hs⟩ := square_null_dilate h ψ hψ hp hc
  refine ⟨orbit h ψ d,orbit_ne_zero h ψ hψ hd,orbit_principal h ψ hp d,orbit_lc h ψ hc d,?_⟩
  intro x
  rw [← onSquares_apply h,hs]
  rfl

include h in
theorem residue_square (z : v.localResidueField) :
    ∃ y : v.localResidueField, y ^ 2 = z := by
  have := v.localResidueField_finite h
  have := residue_char v
  exact Finite.surjective_of_injective (frobenius v.localResidueField 2).injective z

omit [CharP F 2] in
theorem lift_square {R : Type*} [CommRing R] [IsLocalRing R]
    (hR : ∀ z : ResidueField R, ∃ y : ResidueField R, y ^ 2 = z) (t : R) :
    ∃ y : R, t - y^2 ∈ maximalIdeal R := by
  obtain ⟨b,hb⟩ := hR (residue R t)
  obtain ⟨y,hy⟩ := residue_surjective b
  refine ⟨y,?_⟩
  rw [← residue_eq_zero_iff,map_sub,map_pow,hy,hb,sub_self]

omit [CharP F 2] in
theorem lift_valuation {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation L Γ)
    (hw : ∀ z : ResidueField w.valuationSubring, ∃ y : ResidueField w.valuationSubring, y^2 = z)
    (t : L) (ht : t ∈ w.valuationSubring) :
    ∃ y : L, y ∈ w.valuationSubring ∧ w (t - y ^ 2) < 1 := by
  obtain ⟨y,hy⟩ := lift_square hw ⟨t,ht⟩
  refine ⟨y.val,y.property,?_⟩
  exact (Valuation.mem_maximalIdeal_iff L w).mp hy

include h in
theorem approximate_square (t : v.localField) (ht : t ∈ v.localIntegers) :
    ∃ y : v.localField, y ∈ v.localIntegers ∧ valuationAt v (t - y ^ 2) < 1 :=
  lift_valuation (valuationAt v) (residue_square h v) t ht

omit [CharP F 2] [Algebra (RatFunc k) F] in
theorem single_sub (x y : v.localField) :
    atPlace v (x-y) = atPlace v x - atPlace v y := by
  apply RestrictedProduct.ext
  intro w
  change atPlace v (x-y) w = atPlace v x w - atPlace v y w
  by_cases he : w = v
  · subst w
    rw [atPlace_same,atPlace_same,atPlace_same]
  · rw [atPlace_of_ne v _ he,atPlace_of_ne v _ he,atPlace_of_ne v _ he,sub_zero]

omit [CharP F 2] [Algebra (RatFunc k) F] in
theorem single_square (x : v.localField) : atPlace v (x^2) = atPlace v x ^ 2 := by
  apply RestrictedProduct.ext
  intro w
  rw [sq,sq]
  change atPlace v (x*x) w = atPlace v x w * atPlace v x w
  by_cases he : w = v
  · subst w
    rw [atPlace_same,atPlace_same]
  · rw [atPlace_of_ne v _ he,atPlace_of_ne v _ he,mul_zero]

omit [CharP F 2] in
theorem next_layer (hd : conductor h χ D) (n : ℤ) (hn : -D v ≤ n+1)
    (z : v.localField) (hz : valuationAt v z < 1) :
    χ (atPlace v ((uniformizerAt h v ^ n).val * z)) = 1 := by
  have hm : localKernel χ v ((uniformizerAt h v ^ n).val * z) := by
    by_cases he : z = 0
    · rw [he,mul_zero]
      exact kernel_zero χ v
    let w := Units.mk0 z he
    have hw : 0 < ordAt h v w := (ordAt_pos_iff h v w).mpr hz
    apply (kernel_unit h χ D v hd (uniformizerAt h v ^ n * w)).mpr
    rw [ordAt_mul,ordAt_zpow,ordAt_uniformizerAt]
    omega
  simpa only [mul_one] using hm _ v.localIntegers.one_mem

theorem square_layer (hs : ∀ x : FunctionFieldAdeleRing k F, χ (x^2) = 1)
    (hd : conductor h χ D) (m : ℤ) (hm : -D v ≤ (m+m)+1) :
    localKernel χ v (uniformizerAt h v ^ (m+m)).val := by
  intro t ht
  obtain ⟨y,_,hy⟩ := approximate_square h v t ht
  have he := next_layer h χ D v hd (m+m) hm _ hy
  have hsq : (uniformizerAt h v ^ (m+m)).val * y^2 =
      ((uniformizerAt h v ^ m).val * y)^2 := by
    rw [mul_pow,zpow_add,Units.val_mul,sq,sq]
  rwa [mul_sub,hsq,single_sub,single_square,AddChar.map_sub_eq_div,hs,div_one] at he

theorem order_even (hs : ∀ x : FunctionFieldAdeleRing k F, χ (x^2) = 1)
    (hd : conductor h χ D) : Even (D v) := by
  by_cases he : D v % 2 = 0
  · exact ⟨D v / 2,by omega⟩
  let m := (-D v) / 2
  have hm := square_layer h χ D v hs hd m (by dsimp [m]; omega)
  have hn := (uniformizer_formula h χ D v hd (m+m)).mp hm
  dsimp [m] at hn
  omega

omit [CharP F 2] [Algebra (RatFunc k) F] in
theorem halve (he : ∀ w, Even (D w)) :
    ∃ B : GlobalFunctionFieldPlace k F →₀ ℤ, D = B+B := by
  refine ⟨D.mapRange (fun n => n / 2) (by decide),?_⟩
  ext w
  rw [Finsupp.add_apply,Finsupp.mapRange_apply]
  obtain ⟨n,hn⟩ := he w
  omega


theorem exists_even_conductor :
    ∃ (ψ : AddChar (FunctionFieldAdeleRing k F) ℂ) (B : GlobalFunctionFieldPlace k F →₀ ℤ),
      ψ ≠ 0 ∧ principalTrivial h ψ ∧ IsLocallyConstant ψ ∧
      (∀ x : FunctionFieldAdeleRing k F, ψ (x^2) = 1) ∧ conductor h ψ (B+B) := by
  obtain ⟨ψ,hn,hp,hc,hs⟩ := exists_square_null h
  obtain ⟨K,hK,_⟩ := exists_conductor h ψ hn hp hc
  obtain ⟨B,rfl⟩ := halve K (fun w => order_even h ψ K w hs hK)
  exact ⟨ψ,B,hn,hp,hc,hs,hK⟩

omit [CharP F 2] in
theorem scale_primitive (hd : conductor h χ (D+D)) (c : v.localField) :
    localKernel χ v ((ideleGroupEquiv k F (lift h D) v ^ 2).inv * c) ↔
      c ∈ v.localIntegers := by
  rw [even_conductor h χ (D+D) D v hd rfl,← mul_assoc,Units.val_inv,one_mul]

omit [CharP F 2] in
theorem almost_all_one :
    ∀ᶠ w in cofinite, ideleGroupEquiv k F (lift h D) w = 1 := by
  apply eventually_cofinite.mpr
  apply D.support.finite_toSet.subset
  intro w hw
  apply Finsupp.mem_support_iff.mpr
  intro he
  exact hw (by rw [lift_apply,he,zpow_zero])

theorem exists_square_scale :
    ∃ (ψ : AddChar (FunctionFieldAdeleRing k F) ℂ) (b : (FunctionFieldAdeleRing k F)ˣ),
      ψ ≠ 0 ∧ principalTrivial h ψ ∧ IsLocallyConstant ψ ∧
      (∀ x : FunctionFieldAdeleRing k F, ψ (x^2) = 1) ∧
      (∀ᶠ w in cofinite, ideleGroupEquiv k F b w = 1) ∧
      ∀ w : GlobalFunctionFieldPlace k F,
        (∃ t : w.localField, ψ (atPlace w t) ≠ 1) ∧
        ∀ c : w.localField,
          (localKernel ψ w c ↔ (ideleGroupEquiv k F b w ^ 2).val * c ∈ w.localIntegers) ∧
          (localKernel ψ w ((ideleGroupEquiv k F b w ^ 2).inv * c) ↔ c ∈ w.localIntegers) := by
  obtain ⟨ψ,B,hn,hp,hc,hs,hd⟩ := exists_even_conductor h
  refine ⟨ψ,lift h B,hn,hp,hc,hs,almost_all_one h B,fun w => ?_⟩
  exact ⟨local_nontrivial h ψ _ w hd,fun c =>
    ⟨even_conductor h ψ _ B w hd rfl c,scale_primitive h ψ B w hd c⟩⟩

end Liuxiv.FunctionFieldEvenConductor
