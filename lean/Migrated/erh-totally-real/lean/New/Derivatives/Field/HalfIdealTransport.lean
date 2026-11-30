import New.Derivatives.Field.HalfIdeal
import Lib.Weil.Construction.CrossWeilData

/-!
# The dictionary lattice depends only on the valuations of the idele

For a CM field `E` with Weil data, the dictionary lattice is `idealLattice E n = (E ∩ α Ô) ^ n`,
with `α` the finite idele of the Weil data. This file shows that the lattice and the valuations of
`α` determine each other, and records the consequences for a change of Weil data.

* `mem_idealLattice_unit_iff_valuation_le_alpha`: `x` is in the lattice iff `v_w(x) ≤ v_w(α)` for
  all finite places `w`;
* `valuation_mul_star_eq_one`: a finite adele `b` that is a unit at every place has
  `v_w(b * b̄) = 1` at every place;
* `valuation_inv_mul_eq_one`: two ideles with the same valuations differ by a unit of `Ô`;
* `idealLattice_eq_of_valuation_alpha_eq`: Weil data whose ideles have the same valuations have the
  same lattice;
* `exists_mem_idealLattice_valuation_eq_alpha`, `valuation_alpha_eq_of_idealLattice_eq`: the
  lattice determines the valuations of the idele;
* `WeilDataChange.mem_idealLattice_iff`: for a change of Weil data `α₁ u = r α₂` with `u` a unit at
  every place, the lattices correspond under multiplication by `r`;
* `New.Parameters.mem_idealLattice_iff_valuation_le_of_alpha_eq_mul`: on `E_s`, the lattice of a
  Weil datum with idele `f * P.α s` is the half-ideal transported by `f`.
-/

noncomputable section

section HalfIdealTransport

open NumberField IsDedekindDomain.HeightOneSpectrum

namespace New

variable {E : Type} [Field E] [CMType E]

/-! ### Valuations of finite ideles -/

/-- At every finite place `w`, the valuations of a finite idele `a` and of its inverse multiply
to `1`. -/
lemma valuation_units_mul_inv (a : (𝔸f E)ˣ) (w : FinPlace E) :
    Valued.v (a.val w) * Valued.v (a⁻¹.val w) = 1 := by
  have h1 : a.val w * a⁻¹.val w = 1 := congrArg (fun x : 𝔸f E ↦ x w) a.mul_inv
  rw [← map_mul, h1, map_one]

/-- At every finite place `w`, the valuation of the inverse of a finite idele `a` is the inverse
of the valuation of `a`. -/
lemma valuation_units_inv (a : (𝔸f E)ˣ) (w : FinPlace E) :
    Valued.v (a⁻¹.val w) = (Valued.v (a.val w))⁻¹ :=
  eq_inv_of_mul_eq_one_right (valuation_units_mul_inv a w)

/-- At every finite place `w`, the valuation of a finite idele is nonzero. -/
lemma valuation_units_ne_zero (a : (𝔸f E)ˣ) (w : FinPlace E) : Valued.v (a.val w) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (valuation_units_mul_inv a w)

/-- The valuation at `w` of the component at `w` of an element `x` of `E`, seen as a finite adele,
is the `w`-adic valuation of `x`. -/
lemma valuation_algebraMap_finAdele_apply (x : E) (w : FinPlace E) :
    Valued.v (algebraMap E (𝔸f E) x w) = w.valuation E x := by
  change Valued.v (algebraMap E (LocField w) x) = _
  rw [v_algebraMap_eq_valuation]

/-! ### The lattice in terms of the valuations of the idele -/

/-- An element `x` of `E` lies in the dictionary lattice `E ∩ α Ô` if and only if, at every finite
place `w`, its valuation is at most that of the idele `α` of the Weil data. -/
theorem mem_idealLattice_unit_iff_valuation_le_alpha [WeilData E] (x : E) :
    (fun _ : Unit ↦ x) ∈ idealLattice E Unit ↔
      ∀ w : FinPlace E, Valued.v (algebraMap E (𝔸f E) x w) ≤
        Valued.v ((WeilData.α : (𝔸f E)ˣ).val w) := by
  have h_mem : (fun _ : Unit ↦ x) ∈ idealLattice E Unit ↔
      (WeilData.α : (𝔸f E)ˣ)⁻¹.val * algebraMap E (𝔸f E) x ∈ Ô E :=
    ⟨fun h ↦ h (), fun h _ ↦ h⟩
  rw [h_mem, mem_Ô]
  refine forall_congr' fun w ↦ ?_
  rw [finAdele_mul_apply, map_mul, valuation_units_inv,
    inv_mul_le_iff₀ (zero_lt_iff.2 (valuation_units_ne_zero _ w)), mul_one]

/-- A vector `γ` of `E ^ n` lies in the dictionary lattice `(E ∩ α Ô) ^ n` if and only if every
coordinate has, at every finite place `w`, valuation at most that of the idele `α` of the Weil
data. -/
theorem mem_idealLattice_iff_forall_valuation_le_alpha [WeilData E] {n : Type} (γ : n → E) :
    γ ∈ idealLattice E n ↔
      ∀ i, ∀ w : FinPlace E, Valued.v (algebraMap E (𝔸f E) (γ i) w) ≤
        Valued.v ((WeilData.α : (𝔸f E)ˣ).val w) := by
  have h_coord : γ ∈ idealLattice E n ↔ ∀ i, (fun _ : Unit ↦ γ i) ∈ idealLattice E Unit :=
    ⟨fun h i _ ↦ h i, fun h i ↦ h i ()⟩
  rw [h_coord]
  exact forall_congr' fun i ↦ mem_idealLattice_unit_iff_valuation_le_alpha (γ i)

/-! ### Unit multipliers -/

/-- If a finite adele `b` has valuation `1` at every finite place, then so has `b * b̄`. -/
theorem valuation_mul_star_eq_one (b : 𝔸f E) (hb : ∀ w : FinPlace E, Valued.v (b w) = 1) :
    ∀ w : FinPlace E, Valued.v ((b * star b) w) = 1 := by
  intro w
  rw [finAdele_mul_apply, map_mul, v_star_apply, hb, hb, one_mul]

/-- If two finite ideles `a`, `a'` have the same valuation at every finite place, then their
quotient `a⁻¹ a'` has valuation `1` at every finite place. -/
theorem valuation_inv_mul_eq_one (a a' : (𝔸f E)ˣ)
    (h : ∀ w : FinPlace E, Valued.v (a.val w) = Valued.v (a'.val w)) :
    ∀ w : FinPlace E, Valued.v ((a⁻¹ * a').val w) = 1 := by
  intro w
  rw [Units.val_mul, finAdele_mul_apply, map_mul, valuation_units_inv, h w,
    inv_mul_cancel₀ (valuation_units_ne_zero a' w)]

/-- If two finite ideles `a`, `a'` have the same valuation at every finite place, then `a⁻¹ a'` is
an integral finite adele. -/
theorem inv_mul_mem_Ô_of_valuation_eq (a a' : (𝔸f E)ˣ)
    (h : ∀ w : FinPlace E, Valued.v (a.val w) = Valued.v (a'.val w)) :
    (a⁻¹ * a').val ∈ Ô E :=
  mem_Ô.2 fun w ↦ (valuation_inv_mul_eq_one a a' h w).le

/-- If two finite ideles `a`, `a'` have the same valuation at every finite place, then `a'⁻¹ a` is
an integral finite adele. -/
theorem inv_mul_mem_Ô_of_valuation_eq' (a a' : (𝔸f E)ˣ)
    (h : ∀ w : FinPlace E, Valued.v (a.val w) = Valued.v (a'.val w)) :
    (a'⁻¹ * a).val ∈ Ô E :=
  inv_mul_mem_Ô_of_valuation_eq a' a fun w ↦ (h w).symm

/-- If two finite ideles `a`, `a'` have the same valuation at every finite place, then the
quotient `b = a⁻¹ a'` satisfies `v_w(b * b̄) = 1` at every finite place `w`. -/
theorem valuation_inv_mul_mul_star_eq_one (a a' : (𝔸f E)ˣ)
    (h : ∀ w : FinPlace E, Valued.v (a.val w) = Valued.v (a'.val w)) :
    ∀ w : FinPlace E, Valued.v (((a⁻¹ * a').val * star (a⁻¹ * a').val) w) = 1 :=
  valuation_mul_star_eq_one _ (valuation_inv_mul_eq_one a a' h)

/-! ### The lattice and the valuations of the idele determine each other -/

/-- Two Weil data on the same field whose ideles have the same valuation at every finite place
have the same dictionary lattice, in any number of coordinates. -/
theorem idealLattice_eq_of_valuation_alpha_eq (W W' : WeilData E)
    (h : ∀ w : FinPlace E, Valued.v ((@WeilData.α E _ _ W).val w) =
      Valued.v ((@WeilData.α E _ _ W').val w)) (n : Type) :
    @idealLattice E n _ _ W = @idealLattice E n _ _ W' := by
  refine AddSubgroup.ext fun γ ↦ ?_
  rw [@mem_idealLattice_iff_forall_valuation_le_alpha E _ _ W n γ,
    @mem_idealLattice_iff_forall_valuation_le_alpha E _ _ W' n γ]
  exact forall₂_congr fun i w ↦ by rw [h w]

/-- The dictionary lattice attains the valuation of the idele at each place: for every finite
place `w` there is an element `x` of the lattice `E ∩ α Ô` with `v_w(x) = v_w(α)`. The proof
approximates `α` by an element of `E`, which is dense in the finite adeles. -/
theorem exists_mem_idealLattice_valuation_eq_alpha [WeilData E] (w : FinPlace E) :
    ∃ x : E, (fun _ : Unit ↦ x) ∈ idealLattice E Unit ∧
      Valued.v (algebraMap E (𝔸f E) x w) = Valued.v ((WeilData.α : (𝔸f E)ˣ).val w) := by
  set a : (𝔸f E)ˣ := WeilData.α with ha
  -- the adeles `z` with `a⁻¹ z` integral, and a unit at `w`, form an open set containing `a`
  let U : Set (𝔸f E) := (fun z : 𝔸f E ↦ a⁻¹.val * z) ⁻¹' (Ô E : Set (𝔸f E)) ∩
    (fun z : 𝔸f E ↦ evalAt w (a⁻¹.val * z)) ⁻¹' {y : LocField w | Valued.v.restrict y = 1}
  have hU_open : IsOpen U :=
    (isOpen_Ô.preimage (by fun_prop)).inter
      ((Valued.isOpen_sphere _ one_ne_zero).preimage (by fun_prop))
  have h_inv_mul : a⁻¹.val * a.val = 1 := a.inv_mul
  have ha_mem : a.val ∈ U := by
    refine ⟨?_, ?_⟩
    · change a⁻¹.val * a.val ∈ Ô E
      rw [h_inv_mul]
      exact one_mem _
    · change Valued.v.restrict (evalAt w (a⁻¹.val * a.val)) = 1
      rw [h_inv_mul, map_one, map_one]
  obtain ⟨x, hx⟩ := denseRange_algebraMap_finAdele.exists_mem_open hU_open ⟨a.val, ha_mem⟩
  have hx1 : a⁻¹.val * algebraMap E (𝔸f E) x ∈ Ô E := hx.1
  have hx2 : Valued.v ((a⁻¹.val * algebraMap E (𝔸f E) x) w) = 1 :=
    (Valuation.restrict_eq_one_iff _).1 hx.2
  refine ⟨x, fun _ ↦ hx1, ?_⟩
  rw [finAdele_mul_apply, map_mul, valuation_units_inv] at hx2
  exact ((inv_mul_eq_one₀ (valuation_units_ne_zero a w)).1 hx2).symm

/-- The dictionary lattice determines the valuations of the idele: if two Weil data on the same
field have the same one-coordinate lattice, then their ideles have the same valuation at every
finite place. -/
theorem valuation_alpha_eq_of_idealLattice_eq (W W' : WeilData E)
    (h : @idealLattice E Unit _ _ W = @idealLattice E Unit _ _ W') :
    ∀ w : FinPlace E, Valued.v ((@WeilData.α E _ _ W).val w) =
      Valued.v ((@WeilData.α E _ _ W').val w) := by
  intro w
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, hv⟩ := @exists_mem_idealLattice_valuation_eq_alpha E _ _ W w
    rw [h] at hx
    rw [← hv]
    exact (@mem_idealLattice_unit_iff_valuation_le_alpha E _ _ W' x).1 hx w
  · obtain ⟨x, hx, hv⟩ := @exists_mem_idealLattice_valuation_eq_alpha E _ _ W' w
    rw [← h] at hx
    rw [← hv]
    exact (@mem_idealLattice_unit_iff_valuation_le_alpha E _ _ W x).1 hx w

/-- Two Weil data on the same field have the same one-coordinate dictionary lattice if and only if
their ideles have the same valuation at every finite place. -/
theorem idealLattice_eq_iff_valuation_alpha_eq (W W' : WeilData E) :
    @idealLattice E Unit _ _ W = @idealLattice E Unit _ _ W' ↔
      ∀ w : FinPlace E, Valued.v ((@WeilData.α E _ _ W).val w) =
        Valued.v ((@WeilData.α E _ _ W').val w) :=
  ⟨valuation_alpha_eq_of_idealLattice_eq W W',
    fun h ↦ idealLattice_eq_of_valuation_alpha_eq W W' h Unit⟩

/-! ### Change of Weil data -/

namespace WeilDataChange

variable {W₁ W₂ : WeilData E} {r : Eˣ}

/-- For a change of Weil data `α₁ u = r α₂`, the valuations at every finite place `w` satisfy
`v_w(α₁) v_w(u) = v_w(r) v_w(α₂)`. -/
theorem valuation_alpha_eq (D : WeilDataChange W₁ W₂ r) (w : FinPlace E) :
    Valued.v (W₁.α.val w) * Valued.v ((D.u : 𝔸f E) w) =
      Valued.v (algebraMap E (𝔸f E) (r : E) w) * Valued.v (W₂.α.val w) := by
  rw [← map_mul, ← map_mul, ← finAdele_mul_apply, ← finAdele_mul_apply, D.alpha_eq]

/-- For a change of Weil data `α₁ u = r α₂` whose unitary multiplier `u` has valuation `1` at
every finite place, the two dictionary lattices correspond under multiplication by `r`: `x` lies
in the lattice of the first datum if and only if `r⁻¹ x` lies in the lattice of the second. -/
theorem mem_idealLattice_iff (D : WeilDataChange W₁ W₂ r)
    (hu : ∀ w : FinPlace E, Valued.v ((D.u : 𝔸f E) w) = 1) (x : E) :
    (fun _ : Unit ↦ x) ∈ @idealLattice E Unit _ _ W₁ ↔
      (fun _ : Unit ↦ (r : E)⁻¹ * x) ∈ @idealLattice E Unit _ _ W₂ := by
  rw [@mem_idealLattice_unit_iff_valuation_le_alpha E _ _ W₁ x,
    @mem_idealLattice_unit_iff_valuation_le_alpha E _ _ W₂ ((r : E)⁻¹ * x)]
  refine forall_congr' fun w ↦ ?_
  have h_alpha := D.valuation_alpha_eq w
  rw [hu w, mul_one] at h_alpha
  have h_r : w.valuation E (r : E) ≠ 0 := (map_ne_zero _).2 r.ne_zero
  rw [h_alpha, valuation_algebraMap_finAdele_apply, valuation_algebraMap_finAdele_apply,
    valuation_algebraMap_finAdele_apply, map_mul, map_inv₀,
    inv_mul_le_iff₀ (zero_lt_iff.2 h_r)]

/-- The unit multiplier: for a change of Weil data `α₁ u = r α₂`, the unitary multiplier `u` has
valuation `1` at every finite place (it is a unit of `Ô`) if and only if the two dictionary lattices
correspond under multiplication by `r`, that is `x` lies in the lattice of the first datum exactly
when `r⁻¹ x` lies in the lattice of the second. -/
theorem valuation_u_eq_one_iff (D : WeilDataChange W₁ W₂ r) :
    (∀ w : FinPlace E, Valued.v ((D.u : 𝔸f E) w) = 1) ↔
      ∀ x : E, (fun _ : Unit ↦ x) ∈ @idealLattice E Unit _ _ W₁ ↔
        (fun _ : Unit ↦ (r : E)⁻¹ * x) ∈ @idealLattice E Unit _ _ W₂ := by
  refine ⟨fun hu x ↦ D.mem_idealLattice_iff hu x, fun h w ↦ ?_⟩
  have h_alpha := D.valuation_alpha_eq w
  have h_r : w.valuation E (r : E) ≠ 0 := (map_ne_zero _).2 r.ne_zero
  have h_a₁ : 0 < Valued.v (W₁.α.val w) := zero_lt_iff.2 (valuation_units_ne_zero W₁.α w)
  rw [valuation_algebraMap_finAdele_apply] at h_alpha
  refine le_antisymm ?_ ?_
  · -- An element `y` of the second lattice of exact order at `w`: `r y` lies in the first lattice.
    obtain ⟨y, hy, hy_val⟩ := @exists_mem_idealLattice_valuation_eq_alpha E _ _ W₂ w
    have hy' : (fun _ : Unit ↦ (r : E)⁻¹ * ((r : E) * y)) ∈ @idealLattice E Unit _ _ W₂ := by
      rwa [inv_mul_cancel_left₀ r.ne_zero]
    have h1 := (@mem_idealLattice_unit_iff_valuation_le_alpha E _ _ W₁ ((r : E) * y)).1
      ((h ((r : E) * y)).2 hy') w
    rw [valuation_algebraMap_finAdele_apply, map_mul, ← valuation_algebraMap_finAdele_apply y w,
      hy_val, ← h_alpha] at h1
    exact le_of_mul_le_mul_left (by rwa [mul_one]) h_a₁
  · -- An element `x` of the first lattice of exact order at `w`: `r⁻¹ x` lies in the second.
    obtain ⟨x, hx, hx_val⟩ := @exists_mem_idealLattice_valuation_eq_alpha E _ _ W₁ w
    have h2 := (@mem_idealLattice_unit_iff_valuation_le_alpha E _ _ W₂ ((r : E)⁻¹ * x)).1
      ((h x).1 hx) w
    rw [valuation_algebraMap_finAdele_apply, map_mul, map_inv₀,
      inv_mul_le_iff₀ (zero_lt_iff.2 h_r), ← valuation_algebraMap_finAdele_apply x w, hx_val,
      ← h_alpha] at h2
    exact le_of_mul_le_mul_left (by rwa [mul_one]) h_a₁

end WeilDataChange

end New

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable {P : Parameters k} {s : ℕ}

/-- The dictionary lattice of a transported datum is the transported half-ideal: if a Weil datum
`W` on `E_s` has idele `f * α`, with `α = P.α s` the idele of the standard datum, then `x` lies in
the dictionary lattice of `W` if and only if `v_w(x) ≤ v_w(f) * exp (mult_w I)` at every finite
place `w`, where `I = P.halfIdealDenom s`. -/
theorem mem_idealLattice_iff_valuation_le_of_alpha_eq_mul (W : WeilData (P.E s))
    (f : (𝔸f (P.E s))ˣ) (hα : @WeilData.α (P.E s) _ _ W = f * P.α s) (x : P.E s) :
    (fun _ : Unit ↦ x) ∈ @idealLattice (P.E s) Unit _ _ W ↔
      ∀ w : FinPlace (P.E s), Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) x w) ≤
        Valued.v (f.val w) *
          WithZero.exp (multiplicity w.asIdeal (P.halfIdealDenom s) : ℤ) := by
  classical
  rw [@mem_idealLattice_unit_iff_valuation_le_alpha (P.E s) _ _ W x]
  refine forall_congr' fun w ↦ ?_
  rw [hα, Units.val_mul, finAdele_mul_apply, map_mul, v_alpha_apply, multiplicity_halfIdealDenom]
  split_ifs
  · rfl
  · rw [Nat.cast_zero, WithZero.exp_zero]

end New.Parameters

end HalfIdealTransport
