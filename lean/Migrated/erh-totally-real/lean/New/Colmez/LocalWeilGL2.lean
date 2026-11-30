import New.Colmez.LocalWeilSimilitude

/-!
# Waldspurger's extension of the local Weil representation to similitudes

For a Weil datum `D` at a finite place `w` (form `q` on `K_w^n`, `n = 2m`), the space
`simSpace K w n` consists of the functions `Φ(x, u)` on `K_w^n × K_w^×` all of whose slices
`Φ(·, u)` are Schwartz–Bruhat functions. On it

* `RS h` (`h ∈ SL₂(K_w)`): `(RS h Φ)(x, u) = (r_u(h) Φ(·, u))(x)`, `r_u` the Weil representation of
  the form `u q` (`(D.scale u).weilRep`);
* `RD a` (`a ∈ K_w^×`): `(RD a Φ)(x, u) = |a|^{-m/2} Φ(x, a⁻¹ u)` — the action of
  `d(a) = diag(1, a)`;

and these satisfy `RS (h h') = RS h * RS h'`, `RD (a a') = RD a * RD a'` and the semidirect
product law `RD a * RS h = RS (d(a) h d(a)⁻¹) * RD a` (`RD_mul_RS`). Hence
`simRep (h, a) = RS h * RD a` satisfies

`simRep (h, a) * simRep (h', a') = simRep (h · d(a) h' d(a)⁻¹, a a')`   (`simRep_mul`),

the multiplication of `GL₂(K_w) = SL₂(K_w) ⋊ {d(a)}` (`g = h d(a)`, `a = det g`).

Source: the Weil representation `r` of `GL₂(F_v)` on `S(V(F_v) × F_v^×)` of Yuan–Zhang §6.1
(YZZ §2.1.3, after Waldspurger). Not included: the action of `GO(V)`, and the smoothness and
support conditions in the variable `u`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField Matrix

section SimSpace

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K) (n : Type*) [Fintype n]

/-- Functions `Φ(x, u)` on `K_w^n × K_w^×` whose slices `Φ(·, u)` are Schwartz–Bruhat. -/
def simSpace : Submodule ℂ ((n → LocField w) × (LocField w)ˣ → ℂ) where
  carrier := {Φ | ∀ u : (LocField w)ˣ, (fun x ↦ Φ (x, u)) ∈ schwartzSpace K w n}
  add_mem' h1 h2 u := (schwartzSpace K w n).add_mem (h1 u) (h2 u)
  zero_mem' _ := (schwartzSpace K w n).zero_mem
  smul_mem' c _ h u := (schwartzSpace K w n).smul_mem c (h u)

variable {K w n}

/-- The slice of `Φ` at `u`. -/
def simSlice (Φ : simSpace K w n) (u : (LocField w)ˣ) : schwartzSpace K w n :=
  ⟨fun x ↦ (Φ : (n → LocField w) × (LocField w)ˣ → ℂ) (x, u), Φ.2 u⟩

lemma simSlice_add (Φ Φ' : simSpace K w n) (u : (LocField w)ˣ) :
    simSlice (Φ + Φ') u = simSlice Φ u + simSlice Φ' u := rfl

lemma simSlice_smul (c : ℂ) (Φ : simSpace K w n) (u : (LocField w)ˣ) :
    simSlice (c • Φ) u = c • simSlice Φ u := rfl

/-- Two elements with the same slices are equal. -/
lemma simSlice_ext {Φ Φ' : simSpace K w n} (h : ∀ u, simSlice Φ u = simSlice Φ' u) : Φ = Φ' := by
  refine Subtype.ext (funext fun p ↦ ?_)
  have h1 := congrArg (fun φ : schwartzSpace K w n ↦ (φ : (n → LocField w) → ℂ) p.1) (h p.2)
  exact h1

end SimSpace

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]
  (D : WeilDatum K w n)

/-- The action of `SL₂(K_w)`: on the slice at `u`, the Weil representation of `u q`. -/
def RS (h : SpecialLinearGroup (Fin 2) (LocField w)) : Module.End ℂ (simSpace K w n) where
  toFun Φ := ⟨fun p ↦ ((D.scale p.2).weilRep h (simSlice Φ p.2) : (n → LocField w) → ℂ) p.1,
    fun u ↦ ((D.scale u).weilRep h (simSlice Φ u)).2⟩
  map_add' Φ Φ' := Subtype.ext (by
    funext p
    change ((D.scale p.2).weilRep h (simSlice (Φ + Φ') p.2) : (n → LocField w) → ℂ) p.1 =
      ((D.scale p.2).weilRep h (simSlice Φ p.2) : (n → LocField w) → ℂ) p.1 +
        ((D.scale p.2).weilRep h (simSlice Φ' p.2) : (n → LocField w) → ℂ) p.1
    rw [simSlice_add, map_add]
    rfl)
  map_smul' c Φ := Subtype.ext (by
    funext p
    change ((D.scale p.2).weilRep h (simSlice (c • Φ) p.2) : (n → LocField w) → ℂ) p.1 =
      c * ((D.scale p.2).weilRep h (simSlice Φ p.2) : (n → LocField w) → ℂ) p.1
    rw [simSlice_smul, map_smul]
    rfl)

lemma slice_RS (h : SpecialLinearGroup (Fin 2) (LocField w)) (Φ : simSpace K w n)
    (u : (LocField w)ˣ) : simSlice (D.RS h Φ) u = (D.scale u).weilRep h (simSlice Φ u) := rfl

lemma RS_mul (h h' : SpecialLinearGroup (Fin 2) (LocField w)) :
    D.RS (h * h') = D.RS h * D.RS h' := by
  refine LinearMap.ext fun Φ ↦ simSlice_ext fun u ↦ ?_
  change simSlice (D.RS (h * h') Φ) u = simSlice (D.RS h (D.RS h' Φ)) u
  rw [slice_RS, slice_RS, slice_RS, map_mul]
  rfl

lemma RS_one : D.RS 1 = 1 := by
  refine LinearMap.ext fun Φ ↦ simSlice_ext fun u ↦ ?_
  change simSlice (D.RS 1 Φ) u = simSlice Φ u
  rw [slice_RS, map_one]
  rfl

/-- The scalar `|a|^{-m/2}` of `r(d(a))`. -/
def simScalar (a : (LocField w)ˣ) : ℂ := ((haarMod K w a ^ (-(D.m : ℝ) / 2) : ℝ) : ℂ)

lemma simScalar_mul (a a' : (LocField w)ˣ) :
    D.simScalar (a * a') = D.simScalar a * D.simScalar a' := by
  unfold simScalar
  rw [haarMod_mul, Real.mul_rpow (haarMod_pos K w a).le (haarMod_pos K w a').le]
  push_cast
  rfl

lemma simScalar_one : D.simScalar (1 : (LocField w)ˣ) = 1 := by
  unfold simScalar
  rw [haarMod_one, Real.one_rpow]
  norm_num

/-- The action of `d(a) = diag(1, a)`: `Φ(x, u) ↦ |a|^{-m/2} Φ(x, a⁻¹ u)`. -/
def RD (a : (LocField w)ˣ) : Module.End ℂ (simSpace K w n) where
  toFun Φ := ⟨fun p ↦ D.simScalar a * (Φ : (n → LocField w) × (LocField w)ˣ → ℂ) (p.1, a⁻¹ * p.2),
    fun u ↦ (schwartzSpace K w n).smul_mem (D.simScalar a) (Φ.2 (a⁻¹ * u))⟩
  map_add' Φ Φ' := Subtype.ext (by
    funext p
    change D.simScalar a * ((Φ : (n → LocField w) × (LocField w)ˣ → ℂ) (p.1, a⁻¹ * p.2) +
      (Φ' : (n → LocField w) × (LocField w)ˣ → ℂ) (p.1, a⁻¹ * p.2)) = _
    rw [mul_add]
    rfl)
  map_smul' c Φ := Subtype.ext (by
    funext p
    change D.simScalar a * (c * (Φ : (n → LocField w) × (LocField w)ˣ → ℂ) (p.1, a⁻¹ * p.2)) =
      c * (D.simScalar a * (Φ : (n → LocField w) × (LocField w)ˣ → ℂ) (p.1, a⁻¹ * p.2))
    ring)

lemma slice_RD (a : (LocField w)ˣ) (Φ : simSpace K w n) (u : (LocField w)ˣ) :
    simSlice (D.RD a Φ) u = D.simScalar a • simSlice Φ (a⁻¹ * u) := rfl

lemma RD_mul (a a' : (LocField w)ˣ) : D.RD (a * a') = D.RD a * D.RD a' := by
  refine LinearMap.ext fun Φ ↦ simSlice_ext fun u ↦ ?_
  change simSlice (D.RD (a * a') Φ) u = simSlice (D.RD a (D.RD a' Φ)) u
  rw [slice_RD, slice_RD, slice_RD, smul_smul, simScalar_mul, _root_.mul_inv_rev, mul_assoc]

lemma RD_one : D.RD 1 = 1 := by
  refine LinearMap.ext fun Φ ↦ simSlice_ext fun u ↦ ?_
  change simSlice (D.RD 1 Φ) u = simSlice Φ u
  rw [slice_RD, simScalar_one, one_smul, inv_one, one_mul]

/-- **The semidirect product law**: `r(d(a)) r(h) = r(d(a) h d(a)⁻¹) r(d(a))`. -/
theorem RD_mul_RS (a : (LocField w)ˣ) (h : SpecialLinearGroup (Fin 2) (LocField w)) :
    D.RD a * D.RS h = D.RS (sl2ConjD a h) * D.RD a := by
  refine LinearMap.ext fun Φ ↦ simSlice_ext fun u ↦ ?_
  change simSlice (D.RD a (D.RS h Φ)) u = simSlice (D.RS (sl2ConjD a h) (D.RD a Φ)) u
  rw [slice_RD, slice_RS, slice_RS, slice_RD, map_smul, ← D.weilRep_scale_conj u a h]

/-- The operator of the pair `(h, a)`, i.e. of `g = h d(a) ∈ GL₂(K_w)`. -/
def simRep (p : SpecialLinearGroup (Fin 2) (LocField w) × (LocField w)ˣ) :
    Module.End ℂ (simSpace K w n) := D.RS p.1 * D.RD p.2

/-- **Waldspurger's extension is multiplicative** for the product of
`GL₂(K_w) = SL₂(K_w) ⋊ {d(a)}`. -/
theorem simRep_mul (h h' : SpecialLinearGroup (Fin 2) (LocField w)) (a a' : (LocField w)ˣ) :
    D.simRep (h, a) * D.simRep (h', a') = D.simRep (h * sl2ConjD a h', a * a') := by
  unfold simRep
  rw [RS_mul, RD_mul, mul_assoc, ← mul_assoc (D.RD a), RD_mul_RS, mul_assoc, mul_assoc]

lemma simRep_one : D.simRep (1, 1) = 1 := by
  unfold simRep
  rw [RS_one, RD_one, one_mul]

end WeilDatum

end ERH.Colmez
