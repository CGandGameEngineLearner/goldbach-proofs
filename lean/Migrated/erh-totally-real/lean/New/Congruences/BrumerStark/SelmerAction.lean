import New.Congruences.BrumerStark.SelmerModule

/-!
# The action of a group of automorphisms on the Selmer module

Node M1 (second part) of `erh/designs/brumer-stark-dependency-map-erh-11.md`, for
`ERH.DasguptaKakdeOddInput`. A group `G` acting on the number field `H` by field automorphisms
(in the source: `G = Gal(H/F)`) acts on the primes of `H` and on `Hˣ`, and the order at a prime is
equivariant:

* `New.BrumerStark.primeAct g`: the action on the primes of `H`;
* `New.BrumerStark.valuation_primeAct`, `ordAt_primeAct`:
  `ord_{g w} (g x) = ord_w x`.

* `StablePrimes G S`, `homAct`, and the instance `DistribMulAction G (Sel H S S')`: the
  contragredient action `(g φ) x = φ (g⁻¹ x)` on `Sel_Σ^{Σ′}(H)` for `Σ`, `Σ′` stable under `G`
  (the `ℤ[G]`-module structure of §3.1 of the source); `homAct_ordSum`:
  `g (∑ x_w • ord_w) = ∑ x_{g⁻¹ w} • ord_w`.

Next consumer: the statement S1.
-/

open IsDedekindDomain NumberField

namespace New.BrumerStark

variable {H : Type*} [Field H] {G : Type*} [Group G] [MulSemiringAction G H]

/-- The automorphism of the ring of integers induced by `g`. -/
noncomputable def intEquiv (g : G) : 𝓞 H ≃+* 𝓞 H :=
  RingOfIntegers.mapRingEquiv (MulSemiringAction.toRingEquiv G H g)

lemma coe_intEquiv (g : G) (x : 𝓞 H) : ((intEquiv g x : 𝓞 H) : H) = g • (x : H) :=
  RingOfIntegers.mapRingEquiv_apply _ _

lemma coe_intEquiv_symm (g : G) (x : 𝓞 H) : (((intEquiv g).symm x : 𝓞 H) : H) = g⁻¹ • (x : H) := by
  have h := coe_intEquiv g ((intEquiv g).symm x)
  rw [RingEquiv.apply_symm_apply] at h
  rw [h, inv_smul_smul]

/-- The action of `g` on the primes of `H`: `g w = {g x | x ∈ w}`. -/
noncomputable def primeAct (g : G) : HeightOneSpectrum (𝓞 H) ≃ HeightOneSpectrum (𝓞 H) :=
  HeightOneSpectrum.equivOfRingEquiv (intEquiv g)

lemma mem_primeAct (g : G) (w : HeightOneSpectrum (𝓞 H)) (x : 𝓞 H) :
    x ∈ (primeAct g w).asIdeal ↔ (intEquiv g).symm x ∈ w.asIdeal :=
  Iff.rfl

lemma primeAct_asIdeal (g : G) (w : HeightOneSpectrum (𝓞 H)) :
    (primeAct g w).asIdeal = Ideal.map (intEquiv g) w.asIdeal := by
  ext x
  rw [mem_primeAct, Ideal.mem_map_of_equiv]
  constructor
  · intro h
    exact ⟨_, h, RingEquiv.apply_symm_apply _ _⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [RingEquiv.symm_apply_apply]

lemma mem_primeAct_pow (g : G) (w : HeightOneSpectrum (𝓞 H)) (n : ℕ) (r : 𝓞 H) :
    intEquiv g r ∈ (primeAct g w).asIdeal ^ n ↔ r ∈ w.asIdeal ^ n := by
  rw [primeAct_asIdeal, ← Ideal.map_pow, Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨y, hy, hyr⟩
    rwa [← (intEquiv g).injective hyr]
  · intro h
    exact ⟨r, h, rfl⟩

lemma primeAct_one (w : HeightOneSpectrum (𝓞 H)) : primeAct (1 : G) w = w := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_)
  rw [mem_primeAct]
  have : (intEquiv (1 : G)).symm x = x := by
    apply RingOfIntegers.coe_injective
    exact (coe_intEquiv_symm (1 : G) x).trans (by rw [inv_one, one_smul])
  rw [this]

lemma primeAct_mul (g h : G) (w : HeightOneSpectrum (𝓞 H)) :
    primeAct (g * h) w = primeAct g (primeAct h w) := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_)
  rw [mem_primeAct, mem_primeAct, mem_primeAct]
  have : (intEquiv (g * h)).symm x = (intEquiv h).symm ((intEquiv g).symm x) := by
    apply RingOfIntegers.coe_injective
    have e1 := coe_intEquiv_symm (g * h) x
    have e2 := coe_intEquiv_symm g x
    have e3 := coe_intEquiv_symm h ((intEquiv g).symm x)
    rw [e2] at e3
    exact e1.trans ((by rw [mul_inv_rev, mul_smul] : (g * h)⁻¹ • (x : H) = h⁻¹ • g⁻¹ • (x : H)).trans
      e3.symm)
  rw [this]

lemma primeAct_inv_apply (g : G) (w : HeightOneSpectrum (𝓞 H)) :
    primeAct g⁻¹ (primeAct g w) = w := by
  rw [← primeAct_mul, inv_mul_cancel, primeAct_one]

lemma primeAct_apply_inv (g : G) (w : HeightOneSpectrum (𝓞 H)) :
    primeAct g (primeAct g⁻¹ w) = w := by
  rw [← primeAct_mul, mul_inv_cancel, primeAct_one]

variable [NumberField H]

/-- The valuation of an integer is equivariant. -/
lemma intValuation_primeAct (g : G) (w : HeightOneSpectrum (𝓞 H)) (r : 𝓞 H) :
    (primeAct g w).intValuation (intEquiv g r) = w.intValuation r := by
  by_cases hr : r = 0
  · rw [hr, map_zero, map_zero, map_zero]
  have hr' : intEquiv g r ≠ 0 := (map_ne_zero_iff _ (intEquiv g).injective).2 hr
  have key : ∀ n : ℕ, (primeAct g w).intValuation (intEquiv g r) ≤ WithZero.exp (-(n : ℤ)) ↔
      w.intValuation r ≤ WithZero.exp (-(n : ℤ)) := fun n ↦ by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem,
      mem_primeAct_pow]
  simp only [HeightOneSpectrum.intValuation_def, hr, hr', ↓reduceIte] at key ⊢
  set k := (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {r})).factors
  set k' := (Associates.mk (primeAct g w).asIdeal).count
    (Associates.mk (Ideal.span {intEquiv g r})).factors
  have h1 : ∀ n : ℕ, n ≤ k' ↔ n ≤ k := fun n ↦ by
    have := key n
    rwa [WithZero.exp_le_exp, WithZero.exp_le_exp, neg_le_neg_iff, neg_le_neg_iff, Nat.cast_le,
      Nat.cast_le] at this
  have h2 : k' = k := le_antisymm ((h1 k').1 le_rfl) ((h1 k).2 le_rfl)
  rw [h2]

/-- The valuation is equivariant: `v_{g w} (g x) = v_w x`. -/
lemma valuation_primeAct (g : G) (w : HeightOneSpectrum (𝓞 H)) (x : H) :
    (primeAct g w).valuation H (g • x) = w.valuation H x := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 H) x
  have ha : (algebraMap (𝓞 H) H) (intEquiv g a) = g • (algebraMap (𝓞 H) H) a := coe_intEquiv g a
  have hb : (algebraMap (𝓞 H) H) (intEquiv g b) = g • (algebraMap (𝓞 H) H) b := coe_intEquiv g b
  have h1 : g • ((algebraMap (𝓞 H) H) a / (algebraMap (𝓞 H) H) b) =
      (algebraMap (𝓞 H) H) (intEquiv g a) / (algebraMap (𝓞 H) H) (intEquiv g b) := by
    rw [ha, hb]
    exact map_div₀ (MulSemiringAction.toRingHom G H g) _ _
  rw [h1, map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, intValuation_primeAct, intValuation_primeAct]

/-- The action of `g` on the nonzero elements of `H`. -/
noncomputable def unitAct (g : G) : Hˣ ≃* Hˣ :=
  Units.mapEquiv (MulSemiringAction.toRingEquiv G H g).toMulEquiv

omit [NumberField H] in
lemma coe_unitAct (g : G) (x : Hˣ) : ((unitAct g x : Hˣ) : H) = g • (x : H) := rfl

/-- **The order is equivariant**: `ord_{g w} (g x) = ord_w x`. -/
lemma ordAt_primeAct (g : G) (w : HeightOneSpectrum (𝓞 H)) (x : Hˣ) :
    ordAt H (primeAct g w) (Additive.ofMul (unitAct g x)) = ordAt H w (Additive.ofMul x) := by
  have h : (primeAct g w).valuationOfNeZero (unitAct g x) = w.valuationOfNeZero x := by
    apply WithZero.coe_injective
    rw [HeightOneSpectrum.valuationOfNeZero_eq, HeightOneSpectrum.valuationOfNeZero_eq,
      coe_unitAct, valuation_primeAct]
  have h1 : ∀ (v : HeightOneSpectrum (𝓞 H)) (y : Hˣ), ordAt H v (Additive.ofMul y) =
      -Multiplicative.toAdd (v.valuationOfNeZero y) := fun _ _ ↦ rfl
  rw [h1, h1, h]

/-! ### The contragredient action on the Selmer module -/

/-- A set of primes of `H` stable under the action of `G`. -/
class StablePrimes (G : Type*) [Group G] [MulSemiringAction G H]
    (S : Set (HeightOneSpectrum (𝓞 H))) : Prop where
  /-- The image of a prime of the set under `g` is in the set. -/
  mem : ∀ (g : G) (w : HeightOneSpectrum (𝓞 H)), w ∈ S → primeAct g w ∈ S

lemma unitAct_mem_smoothUnits {S' : Set (HeightOneSpectrum (𝓞 H))} [StablePrimes G S'] (g : G)
    {x : Hˣ} (hx : x ∈ smoothUnits H S') : unitAct g x ∈ smoothUnits H S' := by
  intro w hw
  have h1 : ((unitAct g x : Hˣ) : H) - 1 = g • ((x : H) - 1) := by
    rw [coe_unitAct, smul_sub, smul_one]
  have h2 := valuation_primeAct g (primeAct g⁻¹ w) ((x : H) - 1)
  rw [primeAct_apply_inv] at h2
  rw [h1, h2]
  exact hx _ (StablePrimes.mem g⁻¹ w hw)

/-- The action of `g` on `H_{Σ′}^×`. -/
noncomputable def smoothAct (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] (g : G) :
    smoothUnits H S' →* smoothUnits H S' :=
  ((unitAct g).toMonoidHom.comp (smoothUnits H S').subtype).codRestrict _
    fun x ↦ unitAct_mem_smoothUnits g x.2

omit [NumberField H] in
lemma unitAct_mul (g h : G) (x : Hˣ) : unitAct (g * h) x = unitAct g (unitAct h x) :=
  Units.ext (mul_smul g h (x : H))

omit [NumberField H] in
lemma unitAct_one (x : Hˣ) : unitAct (1 : G) x = x := Units.ext (one_smul G (x : H))

/-- The contragredient action on the functionals: `(g φ) x = φ (g⁻¹ x)`. -/
noncomputable def homAct (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] (g : G) :
    (Additive (smoothUnits H S') →+ ℤ) →+ (Additive (smoothUnits H S') →+ ℤ) :=
  AddMonoidHom.compHom' (MonoidHom.toAdditive (smoothAct S' g⁻¹))

lemma homAct_apply (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] (g : G)
    (φ : Additive (smoothUnits H S') →+ ℤ) (x : smoothUnits H S') :
    homAct S' g φ (Additive.ofMul x) = φ (Additive.ofMul (smoothAct S' g⁻¹ x)) := rfl

/-- The action on a divisor functional: `g (∑ x_w • ord_w) = ∑ x_{g⁻¹ w} • ord_w`. -/
lemma homAct_ordSum (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] (g : G)
    (x : HeightOneSpectrum (𝓞 H) → ℤ) :
    homAct S' g (ordSum H S' x) = ordSum H S' fun w ↦ x (primeAct g⁻¹ w) := by
  refine AddMonoidHom.ext fun α ↦ ?_
  change ∑ᶠ w, x w * ordAt H w (Additive.ofMul ((smoothAct S' g⁻¹ (Additive.toMul α) :
      smoothUnits H S') : Hˣ)) =
    ∑ᶠ w, x (primeAct g⁻¹ w) * ordAt H w (Additive.ofMul ((Additive.toMul α : smoothUnits H S') : Hˣ))
  refine Eq.trans (finsum_congr fun w ↦ ?_) (finsum_comp_equiv (primeAct (H := H) g)
    (f := fun w ↦ x (primeAct g⁻¹ w) *
      ordAt H w (Additive.ofMul ((Additive.toMul α : smoothUnits H S') : Hˣ))))
  rw [primeAct_inv_apply]
  congr 1
  have h := ordAt_primeAct g w (unitAct g⁻¹ ((Additive.toMul α : smoothUnits H S') : Hˣ))
  rw [← unitAct_mul, mul_inv_cancel, unitAct_one] at h
  exact h.symm

lemma homAct_mem_divisorFunctionals (S S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S]
    [StablePrimes G S'] (g : G) {φ : Additive (smoothUnits H S') →+ ℤ}
    (hφ : φ ∈ divisorFunctionals H S S') : homAct S' g φ ∈ divisorFunctionals H S S' := by
  obtain ⟨x, hx, rfl⟩ := hφ
  refine ⟨fun w ↦ x (primeAct g⁻¹ w), fun w hw ↦ hx _ ?_, (homAct_ordSum S' g x).symm⟩
  rcases hw with hw | hw
  · exact Or.inl (StablePrimes.mem g⁻¹ w hw)
  · exact Or.inr (StablePrimes.mem g⁻¹ w hw)

lemma smoothAct_one (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S']
    (y : smoothUnits H S') : smoothAct S' (1 : G) y = y :=
  Subtype.ext (unitAct_one _)

lemma smoothAct_mul (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] (g h : G)
    (y : smoothUnits H S') : smoothAct S' (g * h) y = smoothAct S' g (smoothAct S' h y) :=
  Subtype.ext (unitAct_mul g h _)

lemma homAct_one (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S']
    (φ : Additive (smoothUnits H S') →+ ℤ) : homAct S' (1 : G) φ = φ := by
  refine AddMonoidHom.ext fun α ↦ ?_
  have h := homAct_apply S' (1 : G) φ (Additive.toMul α)
  rw [inv_one, smoothAct_one] at h
  exact h

lemma homAct_mul (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] (g h : G)
    (φ : Additive (smoothUnits H S') →+ ℤ) :
    homAct S' (g * h) φ = homAct S' g (homAct S' h φ) := by
  refine AddMonoidHom.ext fun α ↦ ?_
  have h1 := homAct_apply S' (g * h) φ (Additive.toMul α)
  have h2 := homAct_apply S' g (homAct S' h φ) (Additive.toMul α)
  have h3 := homAct_apply S' h φ (smoothAct S' g⁻¹ (Additive.toMul α))
  rw [mul_inv_rev, smoothAct_mul] at h1
  exact h1.trans (h3.symm.trans h2.symm)

/-- The action of `g` on the Selmer module, as an additive map. -/
noncomputable def Sel.act (S S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S]
    [StablePrimes G S'] (g : G) : Sel H S S' →+ Sel H S S' :=
  QuotientAddGroup.map _ _ (homAct S' g)
    fun _ hφ ↦ AddSubgroup.mem_comap.2 (homAct_mem_divisorFunctionals S S' g hφ)

/-- **The Selmer module is a `G`-module** (contragredient action, §3.1 of the source), for `Σ`
and `Σ′` stable under `G`. -/
noncomputable instance (S S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S]
    [StablePrimes G S'] : DistribMulAction G (Sel H S S') where
  smul g := Sel.act S S' g
  one_smul y := by
    obtain ⟨φ, rfl⟩ := Sel.mk_surjective S S' y
    change Sel.mk H S S' (homAct S' (1 : G) φ) = _
    rw [homAct_one]
  mul_smul g h y := by
    obtain ⟨φ, rfl⟩ := Sel.mk_surjective S S' y
    change Sel.mk H S S' (homAct S' (g * h) φ) = Sel.mk H S S' (homAct S' g (homAct S' h φ))
    rw [homAct_mul]
  smul_zero g := map_zero (Sel.act S S' g)
  smul_add g := map_add (Sel.act S S' g)

lemma smul_mk (S S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S] [StablePrimes G S']
    (g : G) (φ : Additive (smoothUnits H S') →+ ℤ) :
    g • Sel.mk H S S' φ = Sel.mk H S S' (homAct S' g φ) := rfl

end New.BrumerStark
