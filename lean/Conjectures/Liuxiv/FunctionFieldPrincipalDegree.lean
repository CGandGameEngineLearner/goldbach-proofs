import Conjectures.Liuxiv.FunctionFieldLocalDegreeBound
import Conjectures.Liuxiv.FunctionFieldRiemannRochBounds

/-!
# Principal degrees and unramified twists of the idele class group

Jihao Liu, liuxiv 2612.0205v2, Set-up 2.1(1),(7),(8), pp. 7 and 9.
Compare the lower growth of spaces of sections with the local degree
bound. This gives a one-sided estimate for every principal degree, which
becomes an equality by applying the same argument to the inverse.
-/

noncomputable section
namespace Liuxiv.FunctionFieldPrincipalDegree

open IntermediateField Module
open FunctionFieldIdeleDivisor FunctionFieldIdeleDegree FunctionFieldIdeleTopology
open FunctionFieldRiemannRochBounds FunctionFieldLocalDegreeBound

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
variable (h : IsGlobalFunctionField k F)

/- The rational function algebra is kept as a binder to match the public
signature. The argument itself only uses the field tower through k(x). -/
omit [Algebra (RatFunc k) F] in
theorem powers_independent [Algebra (RatFunc k) F] (x : Fˣ) (ht : Transcendental k x.val)
    {ι : Type*} (b : ι → F) (hb : LinearIndependent k⟮x.val⟯ b) (m : ℕ) :
    LinearIndependent k (fun p : Fin m × ι => x.val ^ p.1.val * b p.2) := by
  let t : k⟮x.val⟯ := ⟨x.val, mem_adjoin_simple_self _ _⟩
  have ht' : LinearIndependent k (fun i : Fin m => t ^ i.val) := by
    apply LinearIndependent.of_comp k⟮x.val⟯.val.toLinearMap
    let e := (Polynomial.aeval (R := k) x.val).toLinearMap
    have hinj : Function.Injective e := transcendental_iff_injective.mp ht
    have hli := ((Polynomial.basisMonomials k).linearIndependent.map' e
      (LinearMap.ker_eq_bot.mpr hinj)).comp (fun i : Fin m => i.val) Fin.val_injective
    convert hli using 1
    funext i
    change ((t ^ i.val : k⟮x.val⟯) : F) =
      Polynomial.aeval x.val (Polynomial.monomial i.val (1 : k))
    rw [IntermediateField.coe_pow, ← Polynomial.X_pow_eq_monomial, map_pow, Polynomial.aeval_X]
  exact linearIndependent_smul ht' hb

private theorem principal_pow (x : Fˣ) (m : ℕ) :
    divisor h (diagonalUnitsEmbedding h (x ^ m)) =
      m • divisor h (diagonalUnitsEmbedding h x) := by
  induction m with
  | zero => rw [pow_zero, map_one, divisor_one, zero_smul]
  | succ m ih => rw [pow_succ, map_mul, divisor_mul, ih, succ_nsmul]

/-- A single effective divisor bounds all basis vectors. Each new power of
the parameter adds a further independent block of sections. -/
theorem pole_growth (x : Fˣ) (ht : Transcendental k x.val) :
    ∃ D : GlobalFunctionFieldPlace k F →₀ ℤ, 0 ≤ D ∧ ∀ m : ℕ,
      m * finrank k⟮x.val⟯ F ≤
        ell h (D + m • (-divisor h (diagonalUnitsEmbedding h x) ⊔ 0)) := by
  classical
  have : FunctionField k F := h.2.2.1
  have : IsScalarTower k (RatFunc k) F := h.2.1
  have := FunctionField.finiteDimensional_of_adjoin_transcendental ht
  let N := finrank k⟮x.val⟯ F
  let b := finBasis k⟮x.val⟯ F
  let u : Fin N → Fˣ := fun i => Units.mk0 (b i) (b.ne_zero i)
  let A (i : Fin N) := -divisor h (diagonalUnitsEmbedding h (u i)) ⊔ 0
  let D := ∑ i, A i
  have ha (i : Fin N) : 0 ≤ A i := le_sup_right
  refine ⟨D, Finset.sum_nonneg (fun i _ => ha i), ?_⟩
  intro m
  let P := -divisor h (diagonalUnitsEmbedding h x) ⊔ 0
  let L := space h (D + m • P)
  have hm (p : Fin m × Fin N) : x.val ^ p.1.val * b p.2 ∈ L := by
    apply (mem_space_unit h _ (x ^ p.1.val * u p.2)).mpr
    intro v
    have hd : -divisor h (diagonalUnitsEmbedding h (u p.2)) ≤ D :=
      le_sup_left.trans (Finset.single_le_sum (f := A) (fun i _ => ha i) (Finset.mem_univ _))
    have h1 := hd v
    have h2 := (show -divisor h (diagonalUnitsEmbedding h x) ≤ P from le_sup_left) v
    have h3 := (show 0 ≤ P from le_sup_right) v
    have h4 : (p.1.val : ℤ) ≤ m := by exact_mod_cast p.1.isLt.le
    rw [map_mul, divisor_mul, principal_pow]
    simp only [Finsupp.neg_apply, Finsupp.zero_apply, Finsupp.add_apply, Finsupp.smul_apply,
      nsmul_eq_mul] at h1 h2 h3 ⊢
    have h5 := mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg p.1.val)
    have h6 := mul_le_mul_of_nonneg_right h4 h3
    linarith
  have hl : LinearIndependent k
      (fun p : Fin m × Fin N => (⟨x.val ^ p.1.val * b p.2, hm p⟩ : L)) :=
    LinearIndependent.of_comp L.subtype (powers_independent x ht b b.linearIndependent m)
  have : FiniteDimensional k L := space_finiteDimensional h _
  change m * N ≤ finrank k L
  simpa only [Fintype.card_prod, Fintype.card_fin] using hl.fintype_card_le_finrank

/-- Comparing the slopes needs only the finite test m = ℓ(D) + 1. -/
theorem pole_lower_bound (x : Fˣ) (ht : Transcendental k x.val) :
    (finrank k⟮x.val⟯ F : ℤ) ≤ weighted (-divisor h (diagonalUnitsEmbedding h x) ⊔ 0) := by
  obtain ⟨D, _, hg⟩ := pole_growth h x ht
  let m := ell h D + 1
  let P := -divisor h (diagonalUnitsEmbedding h x) ⊔ 0
  have hu := ell_add_effective_le h D (m • P)
    (smul_nonneg (Nat.zero_le _) (show 0 ≤ P from le_sup_right))
  rw [map_nsmul, nsmul_eq_mul] at hu
  have hl := (Nat.cast_le (α := ℤ)).mpr (hg m)
  rw [Nat.cast_mul] at hl
  have hle : (m : ℤ) * finrank k⟮x.val⟯ F ≤ (ell h D : ℤ) + m * weighted P :=
    hl.trans hu
  change (finrank k⟮x.val⟯ F : ℤ) ≤ weighted P
  by_contra! hs
  have hh := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hs) (Int.natCast_nonneg m)
  have hm : (m : ℤ) = (ell h D : ℤ) + 1 := by simp [m]
  linarith

/-- Use the support of the positive part, so every zero is counted. -/
theorem zero_upper_bound (x : Fˣ) (ht : Transcendental k x.val) :
    weighted (divisor h (diagonalUnitsEmbedding h x) ⊔ 0) ≤ (finrank k⟮x.val⟯ F : ℤ) := by
  let D := divisor h (diagonalUnitsEmbedding h x)
  have hpos (v) (hv : v ∈ (D ⊔ 0).support) : 0 ≤ D v := by
    have hh := Finsupp.mem_support_iff.mp hv
    rw [Finsupp.sup_apply, Finsupp.zero_apply] at hh
    exact le_of_not_ge fun he => hh (sup_eq_right.mpr he)
  rw [weighted_apply]
  refine le_trans (le_of_eq ?_) (zero_sum_le h x ht (D ⊔ 0).support hpos)
  refine Finset.sum_congr rfl fun v hv => ?_
  change (v.degree : ℤ) * (D ⊔ 0) v = (v.degree : ℤ) * D v
  rw [Finsupp.sup_apply, Finsupp.zero_apply, sup_eq_left.mpr (hpos v hv)]

private theorem degree_split (x : Fˣ) :
    degree h (diagonalUnitsEmbedding h x) =
      weighted (divisor h (diagonalUnitsEmbedding h x) ⊔ 0) -
      weighted (-divisor h (diagonalUnitsEmbedding h x) ⊔ 0) := by
  rw [degree, ← map_sub]
  congr 1
  ext v
  simp only [Finsupp.sub_apply, Finsupp.sup_apply, Finsupp.neg_apply,
    Finsupp.zero_apply]
  omega

private theorem degree_nonpos (x : Fˣ) :
    degree h (diagonalUnitsEmbedding h x) ≤ 0 := by
  by_cases ht : IsAlgebraic k x.val
  · obtain ⟨a, ha⟩ := h.2.2.2 x.val ht
    have ha0 : a ≠ 0 := by
      intro hz
      rw [hz, map_zero] at ha
      exact x.ne_zero ha.symm
    have : Finite k := h.1
    let f : kˣ →* Fˣ := Units.map (algebraMap k F).toMonoidHom
    have hx : f (Units.mk0 a ha0) = x := Units.ext ha
    let N := Nat.card kˣ
    have hn : 0 < N := Nat.card_pos
    have hpow : x ^ N = 1 := by
      rw [← hx, ← map_pow, pow_card_eq_one', map_one]
    have he := congrArg weighted (principal_pow h x N)
    rw [hpow, map_one, divisor_one, map_zero, map_nsmul, nsmul_eq_mul] at he
    exact ((mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast hn.ne')).le
  · rw [degree_split]
    exact sub_nonpos.mpr ((zero_upper_bound h x ht).trans (pole_lower_bound h x ht))

/-- The product formula, including all places and without a separability hypothesis. -/
theorem degree_principal (x : Fˣ) :
    degree h (diagonalUnitsEmbedding h x) = 0 := by
  have hn := degree_nonpos h x⁻¹
  rw [map_inv, degree_inv] at hn
  exact le_antisymm (degree_nonpos h x) (neg_nonpos.mp hn)

theorem exact_degrees (x : Fˣ) (ht : Transcendental k x.val) :
    weighted (divisor h (diagonalUnitsEmbedding h x) ⊔ 0) = (finrank k⟮x.val⟯ F : ℤ) ∧
    weighted (-divisor h (diagonalUnitsEmbedding h x) ⊔ 0) = (finrank k⟮x.val⟯ F : ℤ) := by
  have he := degree_principal h x
  rw [degree_split, sub_eq_zero] at he
  have hu := zero_upper_bound h x ht
  have hl := pole_lower_bound h x ht
  rw [← he] at hl ⊢
  exact ⟨le_antisymm hu hl, le_antisymm hu hl⟩

theorem defect_translate (D : GlobalFunctionFieldPlace k F →₀ ℤ) (x : Fˣ) :
    defect h (D + divisor h (diagonalUnitsEmbedding h x)) = defect h D := by
  rw [defect_principal_translate, degree_principal, add_zero]

/-- Descend the twist through the principal ideles, retaining local constancy. -/
theorem class_twist {C : Type*} [Group C] (c : C) :
    ∃! χ : ((FunctionFieldAdeleRing k F)ˣ ⧸ (diagonalUnitsEmbedding h).range) →* C,
      IsLocallyConstant χ ∧ ∀ a : (FunctionFieldAdeleRing k F)ˣ,
        χ (QuotientGroup.mk a) = twist h c a := by
  let H := (diagonalUnitsEmbedding h).range
  have hk : H ≤ (twist h c).ker := by
    rintro _ ⟨x, rfl⟩
    rw [MonoidHom.mem_ker, twist_apply, degree_principal, zpow_zero]
  let χ := QuotientGroup.lift H (twist h c) hk
  refine ⟨χ, ⟨?_, fun _ => rfl⟩, ?_⟩
  · intro s
    apply (QuotientGroup.isQuotientMap_mk H).isOpen_preimage.mp
    exact twist_locallyConstant h c s
  · intro ψ hψ
    apply MonoidHom.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | _ a => exact hψ.2 a

end Liuxiv.FunctionFieldPrincipalDegree
end
