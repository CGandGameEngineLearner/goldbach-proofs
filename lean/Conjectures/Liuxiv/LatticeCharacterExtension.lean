import Conjectures.Liuxiv.AbelianCharacterDescent
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Unramified characters on the degree lattice
Liu v2, p. 9, Set-up 2.1(7). The image of the degree map need not have finite index.
-/

namespace Liuxiv.LatticeCharacterExtension

noncomputable section

variable {k A B : Type*} [Field k] [Group A] [CommGroup B]

private theorem unitsBaer (k : Type*) [Field k] [IsAlgClosed k] :
    Module.Baer ℤ (Additive kˣ) := by
  have roots (a : Additive kˣ) (n : ℤ) (hn : n ≠ 0) : ∃ b : Additive kˣ, n • b = a := by
    obtain ⟨r, hr⟩ := AbelianCharacterDescent.units_divisible_of_isAlgClosed a.toMul
      (Int.natAbs_pos.mpr hn)
    rcases le_total 0 n with h | h
    · refine ⟨Additive.ofMul r, Additive.toMul.injective ?_⟩
      rw [toMul_zsmul, toMul_ofMul, show n = (n.natAbs : ℤ) by omega, zpow_natCast]
      exact hr
    · refine ⟨Additive.ofMul r⁻¹, Additive.toMul.injective ?_⟩
      rw [toMul_zsmul, toMul_ofMul, inv_zpow, ← zpow_neg,
        show -n = (n.natAbs : ℤ) by omega, zpow_natCast]
      exact hr
  let : DivisibleBy (Additive kˣ) ℤ :=
    { div := fun a n => if hn : n = 0 then 0 else (roots a n hn).choose
      div_zero := fun a => by simp
      div_cancel := fun {n} a hn => by
        rw [dite_eq_right hn]
        exact (roots a n hn).choose_spec }
  exact Module.Baer.of_divisible _

theorem units_injective (k : Type*) [Field k] [IsAlgClosed k] :
    Module.Injective ℤ (Additive kˣ) := (unitsBaer k).injective

theorem extend [IsAlgClosed k] (H : Subgroup B) (χ : H →* kˣ) :
    ∃ ψ : B →* kˣ, ∀ b : H, ψ b.val = χ b := by
  let i := MonoidHom.toAdditive H.subtype
  have hi : Function.Injective i := fun _ _ h => Additive.toMul.injective
    (Subtype.ext (congrArg Additive.toMul h))
  obtain ⟨f, hf⟩ := (unitsBaer k).extension_property_addMonoidHom i hi (MonoidHom.toAdditive χ)
  refine ⟨MonoidHom.toAdditive.symm f, fun b => ?_⟩
  exact congrArg Additive.toMul (DFunLike.congr_fun hf (Additive.ofMul b))

theorem factor_iff [IsAlgClosed k] (D : A →* B) (χ : A →* kˣ) :
    D.ker ≤ χ.ker ↔ ∃ ψ : B →* kˣ, ∀ a : A, χ a = ψ (D a) := by
  constructor
  · intro hk
    let e := MonoidHom.liftOfSurjective (G₃ := kˣ) D.rangeRestrict D.rangeRestrict_surjective
    have he : D.rangeRestrict.ker ≤ χ.ker := by rwa [MonoidHom.ker_rangeRestrict]
    let φ := e ⟨χ, he⟩
    have hφ : φ.comp D.rangeRestrict = χ :=
      congrArg Subtype.val (e.symm_apply_apply ⟨χ, he⟩)
    obtain ⟨ψ, hψ⟩ := extend D.range φ
    exact ⟨ψ, fun a => (DFunLike.congr_fun hφ a).symm.trans (hψ (D.rangeRestrict a)).symm⟩
  · rintro ⟨ψ, hp⟩ a ha
    rw [MonoidHom.mem_ker, hp, MonoidHom.mem_ker.mp ha, map_one]

variable {ι : Type*} [Fintype ι]

theorem coordinates (ψ : Multiplicative (ι → ℤ) →* kˣ) :
    ∃ c : ι → kˣ, ∀ z : Multiplicative (ι → ℤ), ψ z = ∏ i, c i ^ (z.toAdd i) := by
  classical
  let e (i : ι) : ι → ℤ := Pi.single i 1
  refine ⟨fun i => ψ (Multiplicative.ofAdd (e i)), fun z => ?_⟩
  have he : (∑ i, z.toAdd i • e i) = z.toAdd := by
    funext j
    simp [Finset.sum_apply, e, Pi.single_apply]
  have h := congrArg (fun a => ψ (Multiplicative.ofAdd a)) he
  simpa only [ofAdd_sum, ofAdd_zsmul, map_prod, map_zpow, ofAdd_toAdd] using h.symm

theorem character_iff [IsAlgClosed k] (D : A →* Multiplicative (ι → ℤ)) (χ : A →* kˣ) :
    D.ker ≤ χ.ker ↔ ∃ c : ι → kˣ, ∀ a : A, χ a = ∏ i, c i ^ ((D a).toAdd i) := by
  constructor
  · intro h
    obtain ⟨ψ, hp⟩ := (factor_iff D χ).mp h
    obtain ⟨c, hc⟩ := coordinates ψ
    exact ⟨c, fun a => (hp a).trans (hc (D a))⟩
  · rintro ⟨c, hc⟩ a ha
    rw [MonoidHom.mem_ker, hc, MonoidHom.mem_ker.mp ha, toAdd_one]
    simp

def fromConstants (D : A →* Multiplicative (ι → ℤ)) (c : ι → kˣ) : A →* kˣ where
  toFun a := ∏ i, c i ^ ((D a).toAdd i)
  map_one' := by simp
  map_mul' x y := by simp [zpow_add, Finset.prod_mul_distrib]

theorem fromConstants_apply (D : A →* Multiplicative (ι → ℤ)) (c : ι → kˣ) (a : A) :
    fromConstants D c a = ∏ i, c i ^ ((D a).toAdd i) := rfl

theorem ker_le_fromConstants (D : A →* Multiplicative (ι → ℤ)) (c : ι → kˣ) :
    D.ker ≤ (fromConstants D c).ker := by
  intro a ha
  rw [MonoidHom.mem_ker, fromConstants_apply, MonoidHom.mem_ker.mp ha, toAdd_one]
  simp

def quotientCharacter (D : A →* Multiplicative (ι → ℤ)) (c : ι → kˣ) :
    A ⧸ D.ker →* kˣ :=
  QuotientGroup.lift _ _ (ker_le_fromConstants D c)

theorem quotientCharacter_mk (D : A →* Multiplicative (ι → ℤ)) (c : ι → kˣ) (a : A) :
    quotientCharacter D c (QuotientGroup.mk' D.ker a) = ∏ i, c i ^ ((D a).toAdd i) := rfl

theorem quotientCharacter_surjective [IsAlgClosed k] (D : A →* Multiplicative (ι → ℤ)) :
    Function.Surjective (quotientCharacter (k := k) D) := by
  intro χ
  let q := QuotientGroup.mk' D.ker
  have h : D.ker ≤ (χ.comp q).ker := by
    intro a ha
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, show q a = 1 from
      (QuotientGroup.eq_one_iff a).mpr ha, map_one]
  obtain ⟨c, hc⟩ := (character_iff D _).mp h
  exact ⟨c, QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun a => (hc a).symm)⟩

theorem fromConstants_injective_of_surjective (D : A →* Multiplicative (ι → ℤ))
    (hD : Function.Surjective D) : Function.Injective (fromConstants (k := k) D) := by
  classical
  intro c d he
  funext i
  obtain ⟨a, ha⟩ := hD (Multiplicative.ofAdd (Pi.single i 1))
  simpa [fromConstants_apply, ha, Pi.single_apply] using DFunLike.congr_fun he a

end

end Liuxiv.LatticeCharacterExtension
