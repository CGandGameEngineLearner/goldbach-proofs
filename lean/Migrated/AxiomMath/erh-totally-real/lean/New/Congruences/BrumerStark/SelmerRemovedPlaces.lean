import New.Congruences.BrumerStark.SelmerAction

/-!
# The removed places in the Selmer module

For `Σ₀ ⊆ Σ` the kernel of `Sel_Σ^{Σ′}(H) → Sel_{Σ₀}^{Σ′}(H)` is the image of the free group on the
primes of `Σ ∖ (Σ₀ ∪ Σ′)`, by `w ↦ ord_w` (the module `Y_{H, Σ ∖ Σ₀}` of Lemma 3.1 of
Dasgupta–Kakde, *Ann. of Math.* 197 (2023)); the map is injective for finite `Σ′` and commutes
with the contragredient action, which permutes the primes. For `ERH.DasguptaKakdeOddInput`: the
`places` submodule of the layer presentation of the minus Selmer module (the primes over `ℓ` that
the statement depletes beyond the source's `Σ`), each generator being killed by its Euler factor.

* `Sel.removedPlaceMap`, `Sel.range_removedPlaceMap`, `Sel.removedPlaceMap_injective`;
* `Sel.shrink_smul_of_subset`, `Sel.smul_removedPlaceMap`.

Written by erh-3 as a checker file (`erh/audit/erh-3/SelmerShrinkingPlaces.lean`) and taken over
by erh-28 on lead-e's instruction (board thread 1891, item 6), 27 November 2026.
-/

open IsDedekindDomain NumberField

namespace New.BrumerStark

variable (H : Type) [Field H] [NumberField H]

/-- Extend a coefficient family on removed places by zero, then pass to the Selmer quotient. -/
noncomputable def Sel.removedPlaceMap (S₀ S S' : Set (HeightOneSpectrum (𝓞 H))) :
    (↥(S \ (S₀ ∪ S')) → ℤ) →+ Sel H S S' := by
  classical
  exact ((Sel.mk H S S').comp (ordSum H S')).comp
    { toFun := fun a w ↦ if hw : w ∈ S \ (S₀ ∪ S') then a ⟨w, hw⟩ else 0
      map_zero' := by ext w; split <;> rfl
      map_add' := by
        intro a b
        funext w
        by_cases hw : w ∈ S \ (S₀ ∪ S') <;> simp only [Pi.add_apply, hw, ↓reduceDIte, add_zero] }

/-- On finite prime sets the first arrow has one integral coefficient per removed place.
The proof also gives the product-indexed formula for arbitrary prime sets. -/
theorem Sel.range_removedPlaceMap {S₀ S : Set (HeightOneSpectrum (𝓞 H))}
    (h : S₀ ⊆ S) (S' : Set (HeightOneSpectrum (𝓞 H))) :
    (Sel.removedPlaceMap H S₀ S S').range = (Sel.shrink (H := H) h S').ker := by
  classical
  rw [Sel.ker_shrink h S']
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    let v (w : HeightOneSpectrum (𝓞 H)) : ℤ :=
      if hw : w ∈ S \ (S₀ ∪ S') then a ⟨w, hw⟩ else 0
    refine ⟨ordSum H S' v, ⟨v, ?_, rfl⟩, rfl⟩
    intro w hw
    have hnot : w ∉ S \ (S₀ ∪ S') := fun hx ↦ hx.2 hw
    simp only [v, hnot, ↓reduceDIte]
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    let a (w : ↥(S \ (S₀ ∪ S'))) := v w.1
    let v' (w : HeightOneSpectrum (𝓞 H)) : ℤ :=
      if hw : w ∈ S \ (S₀ ∪ S') then a ⟨w, hw⟩ else 0
    refine ⟨a, ?_⟩
    change Sel.mk H S S' (ordSum H S' v') = Sel.mk H S S' (ordSum H S' v)
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).2
    refine ⟨v' - v, ?_, rfl⟩
    intro w hw
    by_cases hz : w ∈ S₀ ∪ S'
    · have hnot : w ∉ S \ (S₀ ∪ S') := fun hx ↦ hx.2 hz
      simp only [v', hnot, Pi.sub_apply, ↓reduceDIte, show v w = 0 from hv w hz, sub_self]
    · have hmem : w ∈ S \ (S₀ ∪ S') :=
        ⟨hw.elim id (fun hs ↦ False.elim (hz (Or.inr hs))), hz⟩
      simp only [v', hmem, a, Pi.sub_apply, ↓reduceDIte, sub_self]

/-- The single-place smooth units of M1 detect every removed-place coefficient. -/
theorem Sel.removedPlaceMap_injective (S₀ S S' : Set (HeightOneSpectrum (𝓞 H)))
    (hS' : S'.Finite) : Function.Injective (Sel.removedPlaceMap H S₀ S S') := by
  classical
  apply (injective_iff_map_eq_zero _).2
  intro a ha
  let v (w : HeightOneSpectrum (𝓞 H)) : ℤ :=
    if hw : w ∈ S \ (S₀ ∪ S') then a ⟨w, hw⟩ else 0
  have hmem : ordSum H S' v ∈ divisorFunctionals H S S' :=
    (QuotientAddGroup.eq_zero_iff _).1 ha
  have hv := eq_zero_of_ordSum_mem_divisorFunctionals (H := H) hS'
    (x := v) (S := S)
    (fun w hw ↦ by
      have hnot : w ∉ S \ (S₀ ∪ S') := fun hx ↦ hw hx.1
      simp only [v, hnot, ↓reduceDIte])
    (fun w hw ↦ by
      have hnot : w ∉ S \ (S₀ ∪ S') := fun hx ↦ hx.2 (Or.inr hw)
      simp only [v, hnot, ↓reduceDIte]) hmem
  funext w
  simpa only [v, w.property, ↓reduceDIte, Pi.zero_apply] using congrFun hv w.1

variable {G : Type*} [Group G] [MulSemiringAction G H]
  {S₀ S S' : Set (HeightOneSpectrum (𝓞 H))}
  [StablePrimes G S₀] [StablePrimes G S] [StablePrimes G S']

/-- The projection in the shrinking exact sequence commutes with the contragredient action. -/
theorem Sel.shrink_smul_of_subset (h : S₀ ⊆ S) (g : G) (y : Sel H S S') :
    Sel.shrink h S' (g • y) = g • Sel.shrink h S' y := by
  obtain ⟨φ, rfl⟩ := Sel.mk_surjective S S' y
  rfl

omit [NumberField H] in
private theorem primeAct_removed_iff (g : G) (w : HeightOneSpectrum (𝓞 H)) :
    primeAct g w ∈ S \ (S₀ ∪ S') ↔ w ∈ S \ (S₀ ∪ S') := by
  have stable (A : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G A] :
      primeAct g w ∈ A ↔ w ∈ A :=
    ⟨fun h ↦ by simpa only [primeAct_inv_apply] using StablePrimes.mem g⁻¹ _ h,
     StablePrimes.mem g w⟩
  simp only [Set.mem_sdiff, Set.mem_union, stable]

/-- The injection uses inverse permutation of the coefficients at the removed primes. -/
theorem Sel.smul_removedPlaceMap (g : G) (a : ↥(S \ (S₀ ∪ S')) → ℤ) :
    g • Sel.removedPlaceMap H S₀ S S' a =
      Sel.removedPlaceMap H S₀ S S'
        (fun w ↦ a ⟨primeAct g⁻¹ w.1, (primeAct_removed_iff H g⁻¹ w.1).2 w.2⟩) := by
  classical
  unfold Sel.removedPlaceMap
  simp only [AddMonoidHom.comp_apply, smul_mk, homAct_ordSum]
  apply congrArg (Sel.mk H S S')
  apply congrArg (ordSum H S')
  funext w
  change (if h : primeAct g⁻¹ w ∈ S \ (S₀ ∪ S') then a ⟨_, h⟩ else 0) =
    (if h : w ∈ S \ (S₀ ∪ S') then a ⟨_, (primeAct_removed_iff H g⁻¹ w).2 h⟩ else 0)
  by_cases h : w ∈ S \ (S₀ ∪ S')
  · rw [dite_eq_left h, dite_eq_left ((primeAct_removed_iff H g⁻¹ w).2 h)]
  · rw [dite_eq_right h, dite_eq_right (mt (primeAct_removed_iff H g⁻¹ w).1 h)]

end New.BrumerStark
