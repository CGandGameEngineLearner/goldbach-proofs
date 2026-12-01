import New.Congruences.BrumerStark.MinusPart

/-!
# The projection of the Selmer module onto the dual of the ray class group

Node M6 of `erh/designs/brumer-stark-dependency-map-erh-11.md` (Lemma 3.1 of Dasgupta–Kakde,
*Ann. of Math.* 197 (2023), on minus parts), for `ERH.DasguptaKakdeOddInput`, in the form the
proof of Corollary 3.6 of the source uses: a `G`-equivariant map from `Sel_{S_∞}^{Σ′}(H)` to the
dual of the ray class group that is `1 - c` on that dual. After tensoring with `ℤ_ℓ`, `ℓ` odd,
and passing to the quotient by `1 + c` it is the surjection
`Sel_{S_∞}^{Σ′}(H)⁻ ↠ Cl^{Σ′}(H)^{∨,-}` (on the minus part `1 - c` is multiplication by `2`).

Let `n > 0` be such that `n • d` is principal for every divisor `d` prime to `Σ′`, and let `c`
act as complex conjugation in every complex embedding of `H`. The dual of the ray class group is
the group of the characters `χ : divisorsOff H S' →+ ZMod n` that vanish on the principal
divisors.

* `divOffAct`, `prinAct`, `charAct`: the action of `G` on the divisors prime to `Σ′`, on the
  principal divisors, and the contragredient action on the characters;
* `extChar_eq_iff_mk_eq`: two functionals on the principal divisors have the same character
  exactly when they have the same class in the Selmer module;
* `classProj n hn0 hn c hc : Sel H ∅ S' →+ (divisorsOff H S' →+ ZMod n)`: `y ↦ extChar φ`, where
  `y - c • y` is the class of `φ ∘ div` (`exists_sub_smul_eq_mk_comp_divP`, Kronecker's theorem);
* `classProj_apply_of_mem`: its values are characters of the ray class group;
* `classProj_smul`: it commutes with every `g` that commutes with `c`;
* `classProj_mk_comp_divP`, `exists_classProj_eq`: on the class of `φ ∘ div`, with character
  `χ`, its value is `χ - c χ`; hence every `χ - c χ`, `χ` a character of the ray class group, is
  a value;
* `charAct_classProj`, `exists_classProj_eq_of_minus`: the values satisfy `c χ = -χ`, and every
  character of the ray class group with `c χ = -χ` on which `2` is invertible is a value: the
  projection is onto the odd part of `Cl^{Σ′}(H)^{∨,-}`.
-/

open IsDedekindDomain NumberField

namespace New.BrumerStark

variable {H : Type*} [Field H] [NumberField H] {G : Type*} [Group G] [MulSemiringAction G H]

/-- The action of `g` on the divisors prime to `S'`. -/
noncomputable def divOffAct (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] (g : G) :
    divisorsOff H S' →+ divisorsOff H S' :=
  ((divAct (H := H) g).toAddMonoidHom.comp (divisorsOff H S').subtype).codRestrict _
    fun d ↦ divAct_mem_divisorsOff S' g d.2

lemma divOffAct_mem_principalDivisors (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S']
    (g : G) {d : divisorsOff H S'} (hd : d ∈ principalDivisors H S') :
    divOffAct S' g d ∈ principalDivisors H S' := by
  obtain ⟨q, hq⟩ := divAct_mem_principalDivisors S' g ⟨d, hd⟩
  have h : (q : divisorsOff H S') = divOffAct S' g d := Subtype.ext hq
  rw [← h]
  exact q.2

/-- The action of `g` on the principal divisors. -/
noncomputable def prinAct (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] (g : G) :
    principalDivisors H S' →+ principalDivisors H S' :=
  ((divOffAct S' g).comp (principalDivisors H S').subtype).codRestrict _
    fun p ↦ divOffAct_mem_principalDivisors S' g p.2

/-- The contragredient action on the characters of the divisors: `(g χ) d = χ (g⁻¹ d)`. -/
noncomputable def charAct (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] {n : ℕ}
    (g : G) : (divisorsOff H S' →+ ZMod n) →+ (divisorsOff H S' →+ ZMod n) :=
  AddMonoidHom.compHom' (divOffAct S' g⁻¹)

omit [NumberField H] in
lemma charAct_apply (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] {n : ℕ} (g : G)
    (χ : divisorsOff H S' →+ ZMod n) (d : divisorsOff H S') :
    charAct S' g χ d = χ (divOffAct S' g⁻¹ d) := rfl

/-- The divisor map is equivariant. -/
lemma divP_smoothAct (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] (g : G)
    (α : smoothUnits H S') :
    divP H S' (Additive.ofMul (smoothAct S' g α)) = prinAct S' g (divP H S' (Additive.ofMul α)) :=
  Subtype.ext (Subtype.ext (divMap_smoothAct S' g α))

/-- The action on the functionals that factor through the divisor map. -/
lemma homAct_comp_divP (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] (g : G)
    (φ : principalDivisors H S' →+ ℤ) :
    homAct S' g (φ.comp (divP H S')) = (φ.comp (prinAct S' g⁻¹)).comp (divP H S') := by
  refine AddMonoidHom.ext fun α ↦ ?_
  have h := homAct_apply S' g (φ.comp (divP H S')) (Additive.toMul α)
  rw [AddMonoidHom.comp_apply, divP_smoothAct] at h
  exact h

variable {S' : Set (HeightOneSpectrum (𝓞 H))} {n : ℕ}

/-- The character of the transported functional. -/
lemma extChar_comp_prinAct [StablePrimes G S']
    (hn : ∀ d : divisorsOff H S', n • d ∈ principalDivisors H S') (g : G)
    (φ : principalDivisors H S' →+ ℤ) :
    extChar (principalDivisors H S') hn (φ.comp (prinAct S' g⁻¹)) =
      charAct S' g (extChar (principalDivisors H S') hn φ) := by
  refine AddMonoidHom.ext fun d ↦ ?_
  rw [charAct_apply, extChar_apply, extChar_apply, AddMonoidHom.comp_apply]
  congr 2
  exact Subtype.ext (map_nsmul (divOffAct S' g⁻¹) n d)

omit [NumberField H] in
lemma extChar_add' {D : Type*} [AddCommGroup D] (P : AddSubgroup D) {m : ℕ}
    (hm : ∀ d : D, m • d ∈ P) (φ φ' : P →+ ℤ) :
    extChar P hm (φ + φ') = extChar P hm φ + extChar P hm φ' := by
  refine AddMonoidHom.ext fun d ↦ ?_
  simp [extChar_apply]

/-- **Two functionals on the principal divisors have the same character exactly when they have
the same class in the Selmer module.** -/
theorem extChar_eq_iff_mk_eq (hn0 : 0 < n)
    (hn : ∀ d : divisorsOff H S', n • d ∈ principalDivisors H S')
    (φ φ' : principalDivisors H S' →+ ℤ) :
    extChar (principalDivisors H S') hn φ = extChar (principalDivisors H S') hn φ' ↔
      Sel.mk H ∅ S' (φ.comp (divP H S')) = Sel.mk H ∅ S' (φ'.comp (divP H S')) := by
  rw [← sub_eq_zero, ← extChar_sub, extChar_eq_zero_iff _ hn hn0,
    ← mk_comp_divP_eq_zero_iff, ← sub_eq_zero (a := Sel.mk H ∅ S' (φ.comp (divP H S'))),
    ← map_sub]
  rfl

/-- Every character of the ray class group is the character of a functional on the principal
divisors. -/
theorem exists_extChar_eq_of_principal (hn0 : 0 < n)
    (hn : ∀ d : divisorsOff H S', n • d ∈ principalDivisors H S')
    (χ : divisorsOff H S' →+ ZMod n) (hχ : ∀ p ∈ principalDivisors H S', χ p = 0) :
    ∃ φ : principalDivisors H S' →+ ℤ, extChar (principalDivisors H S') hn φ = χ := by
  have : NeZero n := ⟨hn0.ne'⟩
  obtain ⟨ψ, hψ⟩ := exists_int_lift S' χ
  exact exists_extChar_eq_of_lift _ hn hn0 χ hχ ψ hψ

variable [StablePrimes G S']

/-- **The projection of the Selmer module onto the dual of the ray class group**:
`y ↦ extChar φ`, where `y - c • y = [φ ∘ div]`. -/
noncomputable def classProj (hn0 : 0 < n)
    (hn : ∀ d : divisorsOff H S', n • d ∈ principalDivisors H S') (c : G)
    (hc : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = starRingEnd ℂ (φ x)) :
    Sel H ∅ S' →+ (divisorsOff H S' →+ ZMod n) :=
  AddMonoidHom.mk'
    (fun y ↦ extChar (principalDivisors H S') hn
      (Classical.choose (exists_sub_smul_eq_mk_comp_divP S' c hc y)))
    fun y y' ↦ by
      have h := Classical.choose_spec (exists_sub_smul_eq_mk_comp_divP S' c hc y)
      have h' := Classical.choose_spec (exists_sub_smul_eq_mk_comp_divP S' c hc y')
      have h'' := Classical.choose_spec (exists_sub_smul_eq_mk_comp_divP S' c hc (y + y'))
      rw [← extChar_add', extChar_eq_iff_mk_eq hn0 hn, ← h'', AddMonoidHom.add_comp, map_add,
        ← h, ← h', smul_add]
      abel

/-- The value of the projection, from any functional representing `y - c • y`. -/
theorem classProj_eq (hn0 : 0 < n)
    (hn : ∀ d : divisorsOff H S', n • d ∈ principalDivisors H S') (c : G)
    (hc : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = starRingEnd ℂ (φ x)) (y : Sel H ∅ S')
    (φ : principalDivisors H S' →+ ℤ) (h : y - c • y = Sel.mk H ∅ S' (φ.comp (divP H S'))) :
    classProj hn0 hn c hc y = extChar (principalDivisors H S') hn φ := by
  have h' := Classical.choose_spec (exists_sub_smul_eq_mk_comp_divP S' c hc y)
  exact (extChar_eq_iff_mk_eq hn0 hn _ _).2 (h'.symm.trans h)

/-- The values of the projection are characters of the ray class group. -/
theorem classProj_apply_of_mem (hn0 : 0 < n)
    (hn : ∀ d : divisorsOff H S', n • d ∈ principalDivisors H S') (c : G)
    (hc : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = starRingEnd ℂ (φ x)) (y : Sel H ∅ S')
    {p : divisorsOff H S'} (hp : p ∈ principalDivisors H S') :
    classProj hn0 hn c hc y p = 0 :=
  extChar_apply_of_mem _ hn _ hp

/-- **The projection commutes with the action of every `g` that commutes with `c`.** -/
theorem classProj_smul (hn0 : 0 < n)
    (hn : ∀ d : divisorsOff H S', n • d ∈ principalDivisors H S') (c : G)
    (hc : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = starRingEnd ℂ (φ x))
    (g : G) (hg : g * c = c * g) (y : Sel H ∅ S') :
    classProj hn0 hn c hc (g • y) = charAct S' g (classProj hn0 hn c hc y) := by
  obtain ⟨φ, hφ⟩ := exists_sub_smul_eq_mk_comp_divP S' c hc y
  rw [classProj_eq hn0 hn c hc y φ hφ, ← extChar_comp_prinAct hn g φ]
  refine classProj_eq hn0 hn c hc (g • y) _ ?_
  rw [← homAct_comp_divP, ← smul_mk, ← hφ, smul_sub, ← mul_smul, ← mul_smul, hg]

/-- **On the dual of the ray class group the projection is `1 - c`.** -/
theorem classProj_mk_comp_divP (hn0 : 0 < n)
    (hn : ∀ d : divisorsOff H S', n • d ∈ principalDivisors H S') (c : G)
    (hc : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = starRingEnd ℂ (φ x))
    (φ : principalDivisors H S' →+ ℤ) :
    classProj hn0 hn c hc (Sel.mk H ∅ S' (φ.comp (divP H S'))) =
      extChar (principalDivisors H S') hn φ -
        charAct S' c (extChar (principalDivisors H S') hn φ) := by
  rw [← extChar_comp_prinAct hn c φ, ← extChar_sub]
  refine classProj_eq hn0 hn c hc _ _ ?_
  rw [smul_mk, homAct_comp_divP, ← map_sub]
  rfl

/-- **Every `χ - c χ`, `χ` a character of the ray class group, is a value of the projection.** -/
theorem exists_classProj_eq (hn0 : 0 < n)
    (hn : ∀ d : divisorsOff H S', n • d ∈ principalDivisors H S') (c : G)
    (hc : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = starRingEnd ℂ (φ x))
    (χ : divisorsOff H S' →+ ZMod n) (hχ : ∀ p ∈ principalDivisors H S', χ p = 0) :
    ∃ y : Sel H ∅ S', classProj hn0 hn c hc y = χ - charAct S' c χ := by
  obtain ⟨φ, rfl⟩ := exists_extChar_eq_of_principal hn0 hn χ hχ
  exact ⟨_, classProj_mk_comp_divP hn0 hn c hc φ⟩

/-- `c` acts as `-1` on the values of the projection: `classProj (c • y) = - classProj y`. -/
theorem classProj_conj (hn0 : 0 < n)
    (hn : ∀ d : divisorsOff H S', n • d ∈ principalDivisors H S') (c : G)
    (hc : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = starRingEnd ℂ (φ x)) (hc2 : c * c = 1)
    (y : Sel H ∅ S') : classProj hn0 hn c hc (c • y) = -classProj hn0 hn c hc y := by
  rw [eq_neg_iff_add_eq_zero, ← map_add]
  have h : (c • y + y) - c • (c • y + y) =
      Sel.mk H ∅ S' ((0 : principalDivisors H S' →+ ℤ).comp (divP H S')) := by
    rw [smul_add, ← mul_smul, hc2, one_smul, AddMonoidHom.zero_comp, map_zero]
    abel
  rw [classProj_eq hn0 hn c hc _ 0 h]
  refine AddMonoidHom.ext fun d ↦ ?_
  simp [extChar_apply]

/-- **The values of the projection are in the minus part of the dual of the ray class group.** -/
theorem charAct_classProj (hn0 : 0 < n)
    (hn : ∀ d : divisorsOff H S', n • d ∈ principalDivisors H S') (c : G)
    (hc : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = starRingEnd ℂ (φ x)) (hc2 : c * c = 1)
    (y : Sel H ∅ S') :
    charAct S' c (classProj hn0 hn c hc y) = -classProj hn0 hn c hc y := by
  rw [← classProj_smul hn0 hn c hc c rfl, classProj_conj hn0 hn c hc hc2]

/-- **The projection is onto the odd part of the minus part of the dual of the ray class group**:
a character `χ` of the ray class group with `c χ = -χ` on which `2` is invertible (`2 u χ = χ`)
is a value. (Lemma 3.1 of the source on minus parts, with `2` inverted.) -/
theorem exists_classProj_eq_of_minus (hn0 : 0 < n)
    (hn : ∀ d : divisorsOff H S', n • d ∈ principalDivisors H S') (c : G)
    (hc : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = starRingEnd ℂ (φ x))
    (χ : divisorsOff H S' →+ ZMod n) (hχ : ∀ p ∈ principalDivisors H S', χ p = 0)
    (hminus : charAct S' c χ = -χ) (u : ℕ) (hu : (2 * u) • χ = χ) :
    ∃ y : Sel H ∅ S', classProj hn0 hn c hc y = χ := by
  obtain ⟨y, hy⟩ := exists_classProj_eq hn0 hn c hc (u • χ) fun p hp ↦ by
    rw [AddMonoidHom.nsmul_apply, hχ p hp, smul_zero]
  refine ⟨y, ?_⟩
  rw [hy, map_nsmul, hminus, smul_neg, sub_neg_eq_add, ← two_nsmul, ← mul_nsmul', hu]

end New.BrumerStark
