import New.Congruences.BrumerStark.SelmerCokernel
import New.Congruences.BrumerStark.BurnsSequence

/-!
# The Selmer module in terms of `S′`-units

Display (12) of Dasgupta–Kakde (*Ann. of Math.* 197 (2023), §3.1; Burns–Kurihara–Sano, equation
(12)), used in the appendix of the source to identify the Selmer module with the transpose of the
Ritter–Weiss module (Lemma A.4, the last step of its proof). For `ERH.DasguptaKakdeOddInput`:
node "`Sel ≅ ∇^tr`", Selmer side.

Let `U` be a set of primes of `H` containing `Σ_H` (the source's `S′_H`; here `S'` is `Σ′_H`) such
that the class group `Cl_U^{Σ′}(H)` is trivial: every prime `w ∉ U ∪ Σ′_H` is generated, modulo
primes of `U`, by an element of `H_{Σ′}^×` (`hcl`: an element of order `1` at `w` and `0` at the
other primes outside `U`). Let `𝒪_{H,U,Σ′}^×` (`sUnits H U S'`) be the
group of the elements of `H_{Σ′}^×` that are units outside `U`. Then restriction of functionals
induces an isomorphism

`Sel_Σ^{Σ′}(H) ≅ Hom(𝒪_{H,U,Σ′}^×, ℤ) / ⟨ord_w : w ∈ U ∖ (Σ_H ∪ Σ′_H)⟩`.

* `sUnits H U S'`; `Sel.toSUnits`: the map;
* `Sel.toSUnits_surjective`, `Sel.toSUnits_injective`: it is bijective.

Proof: the elements `a_w` with divisor `w` modulo `U` split `H_{Σ′}^×` as `𝒪_{H,U,Σ′}^× ⊕` (the
free group on the primes outside `U ∪ Σ′_H`); a functional that vanishes on the first summand is a
combination `∑ y_w ord_w` over the primes outside `U ∪ Σ′_H`.
-/

open IsDedekindDomain NumberField

namespace New.BrumerStark

variable {H : Type*} [Field H] [NumberField H]

variable (H) in
/-- `𝒪_{H,U,Σ′}^×`: the elements of `H_{Σ′}^×` that are units at every prime outside `U`. -/
def sUnits (U S' : Set (HeightOneSpectrum (𝓞 H))) : AddSubgroup (Additive (smoothUnits H S')) where
  carrier := {α | ∀ w, w ∉ U → ordOn H S' w α = 0}
  zero_mem' := fun w _ ↦ map_zero _
  add_mem' := fun ha hb w hw ↦ by rw [map_add, ha w hw, hb w hw, add_zero]
  neg_mem' := fun ha w hw ↦ by rw [map_neg, ha w hw, neg_zero]

/-- The image in `Hom(𝒪_{H,U,Σ′}^×, ℤ)` of the functionals `∑ x_w ord_w`, `x` vanishing on
`Σ_H ∪ Σ′_H` (it is spanned by the `ord_w`, `w ∈ U ∖ (Σ_H ∪ Σ′_H)`). -/
noncomputable def sUnitsDivisorFunctionals (S U S' : Set (HeightOneSpectrum (𝓞 H))) :
    AddSubgroup (sUnits H U S' →+ ℤ) :=
  (divisorFunctionals H S S').map (AddMonoidHom.compHom' (sUnits H U S').subtype)

/-- **The Selmer module in terms of `S′`-units**: restriction of functionals to
`𝒪_{H,U,Σ′}^×`. -/
noncomputable def Sel.toSUnits (S U S' : Set (HeightOneSpectrum (𝓞 H))) :
    Sel H S S' →+ (sUnits H U S' →+ ℤ) ⧸ sUnitsDivisorFunctionals S U S' :=
  QuotientAddGroup.map _ _ (AddMonoidHom.compHom' (sUnits H U S').subtype)
    fun _ hφ ↦ AddSubgroup.mem_comap.2 ⟨_, hφ, rfl⟩

section Splitting

variable {U S' : Set (HeightOneSpectrum (𝓞 H))} (a : HeightOneSpectrum (𝓞 H) → smoothUnits H S')

open Classical in
/-- The correction `β ↦ ∑_{w ∉ U ∪ Σ′} ord_w(β) a_w`. -/
noncomputable def unitsCorr : Additive (smoothUnits H S') →+ Additive (smoothUnits H S') where
  toFun β := (divMap H S' β).sum fun w n ↦ if w ∈ U ∪ S' then 0 else n • Additive.ofMul (a w)
  map_zero' := by simp
  map_add' β γ := by
    rw [map_add]
    refine Finsupp.sum_add_index' (fun w ↦ ?_) fun w m n ↦ ?_
    · by_cases hw : w ∈ U ∪ S' <;> simp [hw]
    · by_cases hw : w ∈ U ∪ S' <;> simp [hw, add_smul]

variable (ha : ∀ w, w ∉ U → w ∉ S' →
  ordAt H w (Additive.ofMul ((a w : smoothUnits H S') : Hˣ)) = 1 ∧ ∀ w', w' ∉ U → w' ≠ w →
    ordAt H w' (Additive.ofMul ((a w : smoothUnits H S') : Hˣ)) = 0)

include ha in
/-- The orders outside `U` of the correction are those of the element. -/
lemma ordOn_unitsCorr (β : Additive (smoothUnits H S')) {w' : HeightOneSpectrum (𝓞 H)}
    (hw' : w' ∉ U) : ordOn H S' w' (unitsCorr (U := U) a β) = ordOn H S' w' β := by
  classical
  change ordOn H S' w' ((divMap H S' β).sum
    fun w n ↦ if w ∈ U ∪ S' then 0 else n • Additive.ofMul (a w)) = _
  rw [Finsupp.sum, map_sum, Finset.sum_eq_single w']
  · by_cases hS' : w' ∈ S'
    · have h0 : ordOn H S' w' β = 0 := ordAt_eq_zero_of_mem (Additive.toMul β) hS'
      simp only [Set.mem_union, hS', or_true, ↓reduceIte, map_zero, h0]
    · have hnot : w' ∉ U ∪ S' := fun h ↦ h.elim hw' hS'
      simp only [hnot, ↓reduceIte, map_zsmul]
      have h1 : ordOn H S' w' (Additive.ofMul (a w')) = 1 := (ha w' hw' hS').1
      rw [h1, smul_eq_mul, mul_one]
      rfl
  · intro w _ hne
    by_cases hw : w ∈ U ∪ S'
    · simp only [hw, ↓reduceIte, map_zero]
    · simp only [hw, ↓reduceIte, map_zsmul]
      have h1 : ordOn H S' w' (Additive.ofMul (a w)) = 0 :=
        (ha w (fun h ↦ hw (Or.inl h)) (fun h ↦ hw (Or.inr h))).2 w' hw' (Ne.symm hne)
      rw [h1, smul_zero]
  · intro hnotin
    have h0 : divMap H S' β w' = 0 := Finsupp.notMem_support_iff.1 hnotin
    by_cases hw : w' ∈ U ∪ S'
    · simp only [hw, ↓reduceIte, map_zero]
    · simp only [hw, ↓reduceIte, h0, zero_smul, map_zero]

/-- The correction of an element of `𝒪_{H,U,Σ′}^×` vanishes. -/
lemma unitsCorr_eq_zero_of_mem {β : Additive (smoothUnits H S')} (hβ : β ∈ sUnits H U S') :
    unitsCorr (U := U) a β = 0 := by
  classical
  change (divMap H S' β).sum (fun w n ↦ if w ∈ U ∪ S' then 0 else n • Additive.ofMul (a w)) = 0
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases hw : w ∈ U ∪ S'
  · simp only [hw, ↓reduceIte]
  · have h0 : divMap H S' β w = 0 := hβ w fun h ↦ hw (Or.inl h)
    simp only [hw, ↓reduceIte, h0, zero_smul]

include ha in
/-- The retraction `β ↦ β - ∑ ord_w(β) a_w` of `H_{Σ′}^×` onto `𝒪_{H,U,Σ′}^×`. -/
lemma sub_unitsCorr_mem (β : Additive (smoothUnits H S')) :
    β - unitsCorr (U := U) a β ∈ sUnits H U S' := fun w hw ↦ by
  rw [map_sub, ordOn_unitsCorr a ha β hw, sub_self]

/-- A functional applied to the correction is a combination of the orders outside `U ∪ Σ′`. -/
lemma apply_unitsCorr (φ : Additive (smoothUnits H S') →+ ℤ) (β : Additive (smoothUnits H S')) :
    φ (unitsCorr (U := U) a β) =
      ordSum H S' (fun w ↦ open Classical in
        if w ∈ U ∪ S' then 0 else φ (Additive.ofMul (a w))) β := by
  classical
  rw [ordSum_eq_evalDiv_comp]
  change φ ((divMap H S' β).sum fun w n ↦ if w ∈ U ∪ S' then 0 else n • Additive.ofMul (a w)) =
    (divMap H S' β).sum fun w m ↦ (if w ∈ U ∪ S' then 0 else φ (Additive.ofMul (a w))) * m
  rw [Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w ∈ U ∪ S'
  · simp only [hw, ↓reduceIte, map_zero, zero_mul]
  · simp only [hw, ↓reduceIte, map_zsmul, smul_eq_mul, mul_comm]

end Splitting

variable {S U S' : Set (HeightOneSpectrum (𝓞 H))}

/-- **Surjectivity**: every functional on `𝒪_{H,U,Σ′}^×` extends to `H_{Σ′}^×` when
`Cl_U^{Σ′}(H)` is trivial. -/
theorem Sel.toSUnits_surjective
    (hcl : ∀ w, w ∉ U → w ∉ S' → ∃ α : smoothUnits H S',
      ordAt H w (Additive.ofMul (α : Hˣ)) = 1 ∧ ∀ w', w' ∉ U → w' ≠ w →
        ordAt H w' (Additive.ofMul (α : Hˣ)) = 0) :
    Function.Surjective (Sel.toSUnits S U S') := by
  classical
  have hex : ∀ w, ∃ α : smoothUnits H S', w ∉ U → w ∉ S' →
      ordAt H w (Additive.ofMul (α : Hˣ)) = 1 ∧ ∀ w', w' ∉ U → w' ≠ w →
        ordAt H w' (Additive.ofMul (α : Hˣ)) = 0 := fun w ↦ by
    by_cases hw : w ∉ U ∧ w ∉ S'
    · obtain ⟨α, hα⟩ := hcl w hw.1 hw.2
      exact ⟨α, fun _ _ ↦ hα⟩
    · exact ⟨1, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hw⟩
  choose a ha using hex
  intro y
  obtain ⟨ψ, rfl⟩ := QuotientAddGroup.mk_surjective y
  let r : Additive (smoothUnits H S') →+ sUnits H U S' :=
    (AddMonoidHom.id _ - unitsCorr (U := U) a).codRestrict _ (sub_unitsCorr_mem a ha)
  refine ⟨Sel.mk H S S' (ψ.comp r), ?_⟩
  change QuotientAddGroup.mk ((ψ.comp r).comp (sUnits H U S').subtype) = QuotientAddGroup.mk ψ
  congr 1
  refine AddMonoidHom.ext fun β ↦ ?_
  change ψ (r (β : Additive (smoothUnits H S'))) = ψ β
  congr 1
  refine Subtype.ext ?_
  change (β : Additive (smoothUnits H S')) - unitsCorr (U := U) a β = β
  rw [unitsCorr_eq_zero_of_mem a β.2, sub_zero]

/-- **Injectivity**: a functional whose restriction to `𝒪_{H,U,Σ′}^×` is a combination of the
`ord_w`, `w ∉ Σ_H ∪ Σ′_H`, is such a combination, when `Σ_H ⊆ U` and `Cl_U^{Σ′}(H)` is trivial. -/
theorem Sel.toSUnits_injective (hSU : S ⊆ U)
    (hcl : ∀ w, w ∉ U → w ∉ S' → ∃ α : smoothUnits H S',
      ordAt H w (Additive.ofMul (α : Hˣ)) = 1 ∧ ∀ w', w' ∉ U → w' ≠ w →
        ordAt H w' (Additive.ofMul (α : Hˣ)) = 0) :
    Function.Injective (Sel.toSUnits S U S') := by
  classical
  have hex : ∀ w, ∃ α : smoothUnits H S', w ∉ U → w ∉ S' →
      ordAt H w (Additive.ofMul (α : Hˣ)) = 1 ∧ ∀ w', w' ∉ U → w' ≠ w →
        ordAt H w' (Additive.ofMul (α : Hˣ)) = 0 := fun w ↦ by
    by_cases hw : w ∉ U ∧ w ∉ S'
    · obtain ⟨α, hα⟩ := hcl w hw.1 hw.2
      exact ⟨α, fun _ _ ↦ hα⟩
    · exact ⟨1, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hw⟩
  choose a ha using hex
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨φ, rfl⟩ := Sel.mk_surjective S S' y
  have hmem : φ.comp (sUnits H U S').subtype ∈ sUnitsDivisorFunctionals S U S' :=
    (QuotientAddGroup.eq_zero_iff _).1 hy
  obtain ⟨_, ⟨x, hx, rfl⟩, hxφ⟩ := hmem
  -- `φ' = φ - ∑ x_w ord_w` vanishes on `𝒪_{H,U,Σ′}^×`
  set φ' : Additive (smoothUnits H S') →+ ℤ := φ - ordSum H S' x with hφ'
  have hkill : ∀ β ∈ sUnits H U S', φ' β = 0 := by
    intro β hβ
    have h1 := congrArg (fun ψ : sUnits H U S' →+ ℤ ↦ ψ ⟨β, hβ⟩) hxφ
    rw [hφ', AddMonoidHom.sub_apply, sub_eq_zero]
    exact h1.symm
  have hφ'eq : φ' = ordSum H S' (fun w ↦ if w ∈ U ∪ S' then 0 else φ' (Additive.ofMul (a w))) := by
    refine AddMonoidHom.ext fun β ↦ ?_
    rw [← apply_unitsCorr a φ' β]
    have h0 := hkill _ (sub_unitsCorr_mem a ha β)
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  refine (QuotientAddGroup.eq_zero_iff _).2
    ⟨x + fun w ↦ if w ∈ U ∪ S' then 0 else φ' (Additive.ofMul (a w)), fun w hw ↦ ?_, ?_⟩
  · have hwU : w ∈ U ∪ S' := hw.imp (fun h ↦ hSU h) id
    change x w + (if w ∈ U ∪ S' then 0 else φ' (Additive.ofMul (a w))) = 0
    rw [hx w hw, zero_add]
    simp only [hwU, ↓reduceIte]
  · rw [map_add, ← hφ'eq, hφ']
    abel

end New.BrumerStark
