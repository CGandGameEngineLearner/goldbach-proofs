import Lib.General.Groups.ProfiniteCharacters
import New.Congruences.FirstOrder.SelmerLayerFitting

/-! # Finite coefficients in the actual Pontryagin dual

Composition with `ZMod n → Q/Z`, x ↦ x/n, preserves anti-invariance
and precomposition. This is a proved dictionary, not a literature assumption.
For ray class groups the exponent is supplied by `SelmerLayer.fullModulus`.
-/

namespace ERH.LiteratureInputs

open New

variable {A : Type*} [AddCommGroup A]

/-- Anti-invariant characters, before coefficient localization. -/
def antiInvariantDual (C : Type*) [AddCommGroup C] (c : A →+ A) :
    AddSubgroup (A →+ C) where
  carrier := {f | f.comp c = -f}
  zero_mem' := by ext; simp
  add_mem' {f} {g} hf hg := by
    change f.comp c = -f at hf
    change g.comp c = -g at hg
    change (f + g).comp c = -(f + g)
    rw [AddMonoidHom.add_comp, hf, hg, neg_add]
  neg_mem' {f} hf := by
    change f.comp c = -f at hf
    change (-f).comp c = -(-f)
    rw [AddMonoidHom.neg_comp, hf]

/-- The actual finite-coefficient embedding into the Pontryagin dual. -/
noncomputable def finiteDualToQZ (n : ℕ) (c : A →+ A) :
    antiInvariantDual (ZMod n) c →+ antiInvariantDual QZ c where
  toFun f := ⟨(QZ.ofZMod n).comp f.val, by
    ext a
    change QZ.ofZMod n (f.val (c a)) = -QZ.ofZMod n (f.val a)
    have hf := DFunLike.congr_fun f.property a
    change f.val (c a) = -f.val a at hf
    rw [hf, map_neg]⟩
  map_zero' := by
    ext a
    change QZ.ofZMod n 0 = 0
    exact map_zero _
  map_add' f g := by
    ext a
    change QZ.ofZMod n (f.val a + g.val a) = _
    exact map_add _ _ _

/-- Every character is represented once the modulus kills the group. -/
noncomputable def finiteDualEquivQZ (n : ℕ) [NeZero n] (c : A →+ A)
    (hexp : ∀ a : A, n • a = 0) :
    antiInvariantDual (ZMod n) c ≃+ antiInvariantDual QZ c :=
  AddEquiv.ofBijective (finiteDualToQZ n c) (by
    constructor
    · intro f g h
      apply Subtype.ext
      ext a
      exact QZ.ofZMod_injective (congrArg (fun z ↦ z.val a) h)
    · intro f
      obtain ⟨g, hg⟩ := (QZ.bijective_ofZMod_comp hexp).surjective f.val
      have hminus : g.comp c = -g := by
        ext a
        apply QZ.ofZMod_injective
        have hga := DFunLike.congr_fun hg a
        have hgc := DFunLike.congr_fun hg (c a)
        have hf := DFunLike.congr_fun f.property a
        change f.val (c a) = -f.val a at hf
        change QZ.ofZMod n (g (c a)) = QZ.ofZMod n (-g a)
        rw [map_neg]
        exact hgc.trans (hf.trans (congrArg Neg.neg hga.symm))
      exact ⟨⟨g, hminus⟩, Subtype.ext hg⟩)

/-- In particular this preserves contragredient Galois action. -/
theorem finiteDualEquivQZ_precomp (n : ℕ) [NeZero n] (c : A →+ A)
    (hexp : ∀ a : A, n • a = 0) (g : A →+ A)
    (f f' : antiInvariantDual (ZMod n) c) (h : f'.val = f.val.comp g) :
    (finiteDualEquivQZ n c hexp f').val =
      (finiteDualEquivQZ n c hexp f).val.comp g := by
  ext a
  change QZ.ofZMod n (f'.val a) = QZ.ofZMod n (f.val (g a))
  exact congrArg (QZ.ofZMod n) (DFunLike.congr_fun h a)

open NumberField New.OddPart New.BrumerStark

/-- At cofinally large primary depth, the ACTUAL ray class dual of the layer
has finite coefficients of full modulus. The prime-to-primary factor is retained;
this is not a cardinality-only comparison and not an identification of the
ordinary class group with its dual. -/
theorem exists_layerRayClass_finiteDualEquivQZ
    {ℓ b : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω]
    (𝔮 : New.FinPlace (maximalRealSubfield E)) (B₀ : ℕ) :
    ∃ B ≥ B₀, ∃ t : ℕ, 0 < t ∧ (ℓ ^ B).Coprime t ∧
      let R := divisorsOff (layerField ℓ E b) (layerPlacesAbove ℓ E b 𝔮) ⧸
        principalDivisors (layerField ℓ E b) (layerPlacesAbove ℓ E b 𝔮)
      let c : R →+ R := (brumerStarkRayClassAut (twistAutLayerField b 1 true)
        (layerPlacesAbove_stable_twist b 1 true 𝔮)).toAddMonoidHom
      Nonempty (antiInvariantDual (ZMod (ℓ ^ B * t)) c ≃+
        antiInvariantDual QZ c) := by
  obtain ⟨B, hB, t, ht, hcop, hn⟩ :=
    SelmerLayer.fullModulus (finite_layerPlacesAbove (ℓ := ℓ) (E := E) b 𝔮)
      (Fact.out : Nat.Prime ℓ) B₀
  refine ⟨B, hB, t, ht, hcop, ?_⟩
  let : NeZero (ℓ ^ B * t) :=
    ⟨(Nat.mul_pos (pow_pos (Fact.out : Nat.Prime ℓ).pos B) ht).ne'⟩
  apply Nonempty.intro
  apply finiteDualEquivQZ
  intro a
  induction a using QuotientAddGroup.induction_on with
  | H d =>
    change (ℓ ^ B * t) • ((QuotientAddGroup.mk' (principalDivisors (layerField ℓ E b) (layerPlacesAbove ℓ E b 𝔮))) d) = 0
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 (hn d)

end ERH.LiteratureInputs
