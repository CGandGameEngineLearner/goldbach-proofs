import Conjectures.Liuxiv.AbelianCharacterDescent
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic
set_option linter.style.haveILetI false


namespace Liuxiv.LatticeCharacterExtension

noncomputable section

variable {k A B : Type*} [Field k] [Group A] [CommGroup B]

/-- Algebraically closed coefficient fields have divisible unit groups, hence injective
as abelian groups and as integer modules. -/
theorem units_injective (k : Type*) [Field k] [IsAlgClosed k] :
    Module.Injective ℤ (Additive kˣ) := by
  haveI : RootableBy kˣ ℕ := rootableByOfPowLeftSurj (A := kˣ) (α := ℕ) (fun {n} hn x => by
    obtain ⟨r, hr⟩ := Liuxiv.AbelianCharacterDescent.units_divisible_of_isAlgClosed x (Nat.pos_of_ne_zero hn)
    exact ⟨r, hr⟩)
  haveI : DivisibleBy (Additive kˣ) ℕ :=
    { div := fun a n => Additive.ofMul (RootableBy.root (Additive.toMul a) n)
      div_zero := by
        intro a
        change Additive.ofMul (RootableBy.root (Additive.toMul a) 0) = Additive.ofMul 1
        rw [RootableBy.root_zero]
      div_cancel := by
        intro n a hn
        change (RootableBy.root (Additive.toMul a) n) ^ n = Additive.toMul a
        exact RootableBy.root_cancel _ hn }
  haveI : DivisibleBy (Additive kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat (Additive kˣ)
  exact (Module.Baer.of_divisible (Additive kˣ)).injective

theorem extend [IsAlgClosed k] (H : Subgroup B) (χ : H →* kˣ) :
    ∃ ψ : B →* kˣ, ∀ b : H, ψ b.val = χ b := by
  let i : Additive H →+ Additive B :=
    { toFun := fun b => b.1
      map_zero' := rfl
      map_add' := by intro x y; rfl
      }
  have hi : Function.Injective i := by
    intro x y h
    exact Subtype.ext h
  let f : Additive H →+ Additive kˣ :=
    { toFun := fun b => χ b
      map_zero' := by change χ (1 : H) = 1; simp
      map_add' := by
        intro x y
        change χ (Additive.toMul x * Additive.toMul y) = χ (Additive.toMul x) * χ (Additive.toMul y)
        simp }
  haveI : RootableBy kˣ ℕ := rootableByOfPowLeftSurj (A := kˣ) (α := ℕ) (fun {n} hn x => by
    exact Liuxiv.AbelianCharacterDescent.units_divisible_of_isAlgClosed x (Nat.pos_of_ne_zero hn))
  haveI : DivisibleBy (Additive kˣ) ℕ := by
    refine { div := fun a n => Additive.ofMul (RootableBy.root (Additive.toMul a) n), div_zero := ?_, div_cancel := ?_ }
    · intro a
      change Additive.ofMul (RootableBy.root (Additive.toMul a) 0) = Additive.ofMul 1
      rw [RootableBy.root_zero]
    · intro n a hn
      change (RootableBy.root (Additive.toMul a) n) ^ n = Additive.toMul a
      exact RootableBy.root_cancel _ hn
  haveI : DivisibleBy (Additive kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat (Additive kˣ)
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible (Additive kˣ)).extension_property_addMonoidHom i hi f
  let ψ : B →* kˣ :=
    { toFun := fun b => g b
      map_one' := by change g 0 = 0; simp
      map_mul' := by
        intro x y
        change g (Additive.ofMul (x * y)) = g (Additive.ofMul x) + g (Additive.ofMul y)
        exact g.map_add (Additive.ofMul x) (Additive.ofMul y) }
  refine ⟨ψ, ?_⟩
  intro b
  have h := DFunLike.congr_fun hg (b : Additive H)
  have h' : g (Additive.ofMul b.val) = Additive.ofMul (χ b) := by
    change g (i (b : Additive H)) = f (b : Additive H) at h
    change g (i (b : Additive H)) = f (b : Additive H)
    exact h
  change Additive.toMul (g (Additive.ofMul b.val)) = χ b
  exact congrArg (Additive.toMul : Additive kˣ → kˣ) h'

theorem factor_iff [IsAlgClosed k] (D : A →* B) (χ : A →* kˣ) :
    D.ker ≤ χ.ker ↔ ∃ ψ : B →* kˣ, ∀ a : A, χ a = ψ (D a) := by
  constructor
  · intro hker
    let q : A ⧸ D.ker →* kˣ := QuotientGroup.lift D.ker χ (by
      intro a ha
      exact MonoidHom.mem_ker.mp (hker ha))
    let e : A ⧸ D.ker ≃* MonoidHom.range D := QuotientGroup.quotientKerEquivRange D
    let χr : MonoidHom.range D →* kˣ := q.comp e.symm
    obtain ⟨ψ, hψ⟩ := extend (k := k) (B := B) (MonoidHom.range D) χr
    refine ⟨ψ, ?_⟩
    intro a
    have hχr : χr ⟨D a, ⟨a, rfl⟩⟩ = χ a := by
      have heq : e.symm ⟨D a, ⟨a, rfl⟩⟩ = QuotientGroup.mk' D.ker a := by
        apply e.injective
        simp only [e.apply_symm_apply]
        apply Subtype.ext
        rfl
      change q (e.symm ⟨D a, ⟨a, rfl⟩⟩) = χ a
      rw [heq]
      exact QuotientGroup.lift_mk' D.ker (show D.ker ≤ χ.ker from hker) a
    exact hχr.symm.trans (hψ ⟨D a, ⟨a, rfl⟩⟩).symm
  · rintro ⟨ψ, hψ⟩ x hx
    apply MonoidHom.mem_ker.mpr
    rw [hψ, MonoidHom.mem_ker.mp hx, map_one]

variable {ι : Type*} [Fintype ι]

theorem coordinates (ψ : Multiplicative (ι → ℤ) →* kˣ) :
    ∃ c : ι → kˣ, ∀ z : Multiplicative (ι → ℤ), ψ z = ∏ i, c i ^ (z.toAdd i) := by
  classical
  let c : ι → kˣ := fun i => ψ (Multiplicative.ofAdd (Pi.single i 1 : ι → ℤ))
  refine ⟨c, ?_⟩
  intro z
  have hz : z.toAdd = ∑ i, Pi.single i (z.toAdd i) := by
    ext i
    simp
  have hprod : z = ∏ i, Multiplicative.ofAdd (Pi.single i (z.toAdd i) : ι → ℤ) := by
    apply Multiplicative.ext
    change z.toAdd = ∑ i, Pi.single i (z.toAdd i)
    exact hz
  conv_lhs => rw [hprod]
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  have hpow : Multiplicative.ofAdd (Pi.single i (z.toAdd i) : ι → ℤ) =
      (Multiplicative.ofAdd (Pi.single i 1 : ι → ℤ)) ^ (z.toAdd i) := by
    apply Multiplicative.ext
    ext j
    by_cases hji : j = i <;> simp [hji]
  rw [hpow]
  simp [c, map_zpow]

def fromConstants (D : A →* Multiplicative (ι → ℤ)) (c : ι → kˣ) : A →* kˣ where
  toFun a := ∏ i, c i ^ ((D a).toAdd i)
  map_one' := by simp
  map_mul' x y := by
    classical
    rw [D.map_mul]
    change (∏ i, c i ^ ((D x).toAdd i + (D y).toAdd i)) =
      (∏ i, c i ^ (D x).toAdd i) * ∏ i, c i ^ (D y).toAdd i
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [zpow_add]

theorem fromConstants_apply (D : A →* Multiplicative (ι → ℤ)) (c : ι → kˣ) (a : A) :
    fromConstants D c a = ∏ i, c i ^ ((D a).toAdd i) := rfl

theorem character_iff [IsAlgClosed k] (D : A →* Multiplicative (ι → ℤ)) (χ : A →* kˣ) :
    D.ker ≤ χ.ker ↔ ∃ c : ι → kˣ, ∀ a : A, χ a = ∏ i, c i ^ ((D a).toAdd i) := by
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := (factor_iff (k := k) D χ).mp h
    obtain ⟨c, hc⟩ := coordinates (k := k) ψ
    refine ⟨c, ?_⟩
    intro a
    rw [hψ, hc]
  · rintro ⟨c, hc⟩
    apply (factor_iff (k := k) D χ).mpr
    let ψ : Multiplicative (ι → ℤ) →* kˣ :=
      { toFun := fun z => ∏ i, c i ^ z.toAdd i
        map_one' := by simp
        map_mul' := by
          intro x y
          change (∏ i, c i ^ (x.toAdd i + y.toAdd i)) =
            (∏ i, c i ^ x.toAdd i) * ∏ i, c i ^ y.toAdd i
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro i hi
          rw [zpow_add] }
    refine ⟨ψ, ?_⟩
    intro a
    exact hc a

theorem ker_le_fromConstants (D : A →* Multiplicative (ι → ℤ)) (c : ι → kˣ) :
    D.ker ≤ (fromConstants D c).ker := by
  intro a ha
  apply MonoidHom.mem_ker.mpr
  rw [fromConstants_apply]
  have hD : D a = 1 := MonoidHom.mem_ker.mp ha
  simp [hD]

def quotientCharacter (D : A →* Multiplicative (ι → ℤ)) (c : ι → kˣ) :
    A ⧸ D.ker →* kˣ :=
  QuotientGroup.lift D.ker (fromConstants D c) (ker_le_fromConstants D c)

theorem quotientCharacter_mk (D : A →* Multiplicative (ι → ℤ)) (c : ι → kˣ) (a : A) :
    quotientCharacter D c (QuotientGroup.mk' D.ker a) = ∏ i, c i ^ ((D a).toAdd i) := by
  change fromConstants D c a = _
  rfl

theorem quotientCharacter_surjective [IsAlgClosed k] (D : A →* Multiplicative (ι → ℤ)) :
    Function.Surjective (quotientCharacter (k := k) D) := by
  intro ψ
  let χ : A →* kˣ := ψ.comp (QuotientGroup.mk' D.ker)
  have hker : D.ker ≤ χ.ker := by
    intro a ha
    apply MonoidHom.mem_ker.mpr
    change ψ (QuotientGroup.mk' D.ker a) = 1
    have hm : QuotientGroup.mk' D.ker a = 1 := (QuotientGroup.eq_one_iff a).2 ha
    rw [hm, map_one]
  obtain ⟨c, hc⟩ := (character_iff (k := k) D χ).mp hker
  refine ⟨c, ?_⟩
  apply QuotientGroup.monoidHom_ext D.ker
  apply MonoidHom.ext
  intro a
  change quotientCharacter D c (QuotientGroup.mk' D.ker a) =
    ψ (QuotientGroup.mk' D.ker a)
  rw [quotientCharacter_mk]
  exact (hc a).symm.trans (by rfl)

theorem fromConstants_injective_of_surjective (D : A →* Multiplicative (ι → ℤ))
    (hD : Function.Surjective D) : Function.Injective (fromConstants (k := k) D) := by
  classical
  intro c₁ c₂ h
  funext i
  obtain ⟨a, ha⟩ := hD (Multiplicative.ofAdd (Pi.single i 1 : ι → ℤ))
  have h := congrArg (fun f : A →* kˣ => f a) h
  rw [fromConstants_apply, fromConstants_apply, ha] at h
  simpa [Pi.single_apply] using h

end

end Liuxiv.LatticeCharacterExtension


