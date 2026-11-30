import New.Colmez.LocalWeilHom

/-!
# The similitude parameter of the local Weil representation

For a Weil datum `D` at a finite place `w` (form `q`, even dimension `2m`, quadratic character
`χ`) and `u ∈ K_w^×`:

* `WeilDatum.scale D u` is the Weil datum of the form `u q` (same character, same dimension);
* `sl2ConjD a` is the automorphism `g ↦ d(a) g d(a)⁻¹` of `SL₂(F)`, `d(a) = diag(1, a)`;
* `sl2_hom_ext`: two homomorphisms from `SL₂(F)` that agree on `n(b)`, `m(t)`, `w` are equal;
* **`WeilDatum.weilRep_scale_conj`**:
  `(D.scale (a⁻¹ u)).weilRep g = (D.scale u).weilRep (d(a) g d(a)⁻¹)`.

The last identity is what makes Waldspurger's extension of the Weil representation to `GL₂(K_w)`
on functions `φ(x, u)` of `V(K_w) × K_w^×` a representation (Yuan–Zhang §6.1; YZZ §2.1.3:
`r(g) φ(x, u) = r_u(g) φ(·, u)(x)` for `g ∈ SL₂`, with `r_u` the Weil representation of `u q`, and
`r(d(a)) φ(x, u) = |a|^{-m/2} φ(x, a⁻¹ u)`): conjugating `r_u(g)` by `r(d(a))` gives
`r_{a⁻¹u}(g)`, which must be `r_u(d(a) g d(a)⁻¹)`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField Matrix

section SL2

variable {F : Type*} [Field F]

lemma sl2_mul_apply (g g' : SpecialLinearGroup (Fin 2) F) (i j : Fin 2) :
    (g * g').1 i j = g.1 i 0 * g'.1 0 j + g.1 i 1 * g'.1 1 j := by
  change (g.1 * g'.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- The underlying map of conjugation by `d(a) = diag(1, a)`:
`(p q; r s) ↦ (p, a⁻¹ q; a r, s)`. -/
def sl2ConjDFun (a : Fˣ) (g : SpecialLinearGroup (Fin 2) F) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![g.1 0 0, ((a⁻¹ : Fˣ) : F) * g.1 0 1; (a : F) * g.1 1 0, g.1 1 1], by
    have h := g.2
    rw [det_fin_two] at h
    rw [det_fin_two_of]
    have h1 : ((a⁻¹ : Fˣ) : F) * g.1 0 1 * ((a : F) * g.1 1 0) = g.1 0 1 * g.1 1 0 := by
      rw [mul_mul_mul_comm, Units.inv_mul, one_mul]
    rw [h1]
    exact h⟩

lemma sl2ConjDFun_00 (a : Fˣ) (g : SpecialLinearGroup (Fin 2) F) :
    (sl2ConjDFun a g).1 0 0 = g.1 0 0 := rfl

lemma sl2ConjDFun_01 (a : Fˣ) (g : SpecialLinearGroup (Fin 2) F) :
    (sl2ConjDFun a g).1 0 1 = ((a⁻¹ : Fˣ) : F) * g.1 0 1 := rfl

lemma sl2ConjDFun_10 (a : Fˣ) (g : SpecialLinearGroup (Fin 2) F) :
    (sl2ConjDFun a g).1 1 0 = (a : F) * g.1 1 0 := rfl

lemma sl2ConjDFun_11 (a : Fˣ) (g : SpecialLinearGroup (Fin 2) F) :
    (sl2ConjDFun a g).1 1 1 = g.1 1 1 := rfl

/-- Conjugation by `d(a) = diag(1, a)` on `SL₂(F)`. -/
def sl2ConjD (a : Fˣ) : SpecialLinearGroup (Fin 2) F →* SpecialLinearGroup (Fin 2) F where
  toFun := sl2ConjDFun a
  map_one' := by
    refine sl2_ext ?_ ?_ ?_ ?_ <;>
      simp [sl2ConjDFun_00, sl2ConjDFun_01, sl2ConjDFun_10, sl2ConjDFun_11]
  map_mul' g g' := by
    have ha : (a : F) * ((a⁻¹ : Fˣ) : F) = 1 := Units.mul_inv a
    refine sl2_ext ?_ ?_ ?_ ?_
    · simp only [sl2_mul_apply, sl2ConjDFun_00, sl2ConjDFun_01, sl2ConjDFun_10]
      linear_combination (-(g.1 0 1 * g'.1 1 0)) * ha
    · simp only [sl2_mul_apply, sl2ConjDFun_00, sl2ConjDFun_01, sl2ConjDFun_11]
      ring
    · simp only [sl2_mul_apply, sl2ConjDFun_00, sl2ConjDFun_10, sl2ConjDFun_11]
      ring
    · simp only [sl2_mul_apply, sl2ConjDFun_01, sl2ConjDFun_10, sl2ConjDFun_11]
      linear_combination (-(g.1 1 0 * g'.1 0 1)) * ha

lemma sl2ConjD_apply (a : Fˣ) (g : SpecialLinearGroup (Fin 2) F) :
    sl2ConjD a g = sl2ConjDFun a g := rfl

lemma sl2ConjD_sl2N (a : Fˣ) (b : F) : sl2ConjD a (sl2N b) = sl2N (((a⁻¹ : Fˣ) : F) * b) := by
  rw [sl2ConjD_apply]
  refine sl2_ext ?_ ?_ ?_ ?_ <;>
    simp [sl2ConjDFun_00, sl2ConjDFun_01, sl2ConjDFun_10, sl2ConjDFun_11, sl2N_val]

lemma sl2ConjD_sl2M (a t : Fˣ) : sl2ConjD a (sl2M t) = sl2M t := by
  rw [sl2ConjD_apply]
  refine sl2_ext ?_ ?_ ?_ ?_ <;>
    simp [sl2ConjDFun_00, sl2ConjDFun_01, sl2ConjDFun_10, sl2ConjDFun_11, sl2M_val]

lemma sl2ConjD_sl2W (a : Fˣ) :
    sl2ConjD a (sl2W : SpecialLinearGroup (Fin 2) F) = sl2M a⁻¹ * sl2W := by
  rw [sl2ConjD_apply]
  refine sl2_ext ?_ ?_ ?_ ?_ <;>
    simp [sl2_mul_apply, sl2ConjDFun_00, sl2ConjDFun_01, sl2ConjDFun_10, sl2ConjDFun_11, sl2M_val,
      sl2W_val]

/-- Two homomorphisms from `SL₂(F)` that agree on the generators are equal. -/
theorem sl2_hom_ext {H : Type*} [Monoid H] {f₁ f₂ : SpecialLinearGroup (Fin 2) F →* H}
    (hN : ∀ b : F, f₁ (sl2N b) = f₂ (sl2N b)) (hM : ∀ t : Fˣ, f₁ (sl2M t) = f₂ (sl2M t))
    (hW : f₁ sl2W = f₂ sl2W) : f₁ = f₂ := by
  refine MonoidHom.ext fun g ↦ ?_
  rcases exists_sl2_normal_form g with ⟨x, y, rfl⟩ | ⟨x, y, z, rfl⟩
  · rw [map_mul, map_mul, hN, hM]
  · rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hN, hM, hW, hN]

end SL2

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]
  (D : WeilDatum K w n)

/-- The Weil datum of the form `u q`. -/
def scale (u : (LocField w)ˣ) : WeilDatum K w n where
  s i := u * D.s i
  d := D.d
  hd := D.hd
  χ := D.χ
  m := D.m
  card := D.card
  scal t := by
    have h1 := D.scal (t * u)
    have h2 := D.scal u
    simp_rw [← mul_assoc]
    rw [h1, h2, map_mul, haarMod_mul, Units.val_mul]
    push_cast
    ring

lemma scale_gam (u : (LocField w)ˣ) :
    (D.scale u).gam = D.chiC u * (modC u)⁻¹ ^ D.m * D.gam :=
  D.scal' u

lemma scale_chiC (u t : (LocField w)ˣ) : (D.scale u).chiC t = D.chiC t := rfl

/-- `r_u(n(b))` for the form `u q` is `r(n(b u))` for `q`. -/
lemma scale_rN (u : (LocField w)ˣ) (b : LocField w) : (D.scale u).rN b = D.rN (b * u) := by
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  funext x
  change localAddCharC K w (∑ i, b * ((u * D.s i : (LocField w)ˣ) : LocField w) * x i * x i) *
    (φ : (n → LocField w) → ℂ) x =
    localAddCharC K w (∑ i, b * u * (D.s i : LocField w) * x i * x i) *
      (φ : (n → LocField w) → ℂ) x
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Units.val_mul]
  ring

lemma scale_rM (u t : (LocField w)ˣ) : (D.scale u).rM t = D.rM t := rfl

/-- `r_{a⁻¹u}(w) = r_u(m(a⁻¹)) r_u(w)`. -/
lemma scale_rW (u a : (LocField w)ˣ) :
    (D.scale (a⁻¹ * u)).rW = (D.scale u).rM a⁻¹ * (D.scale u).rW := by
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  funext x
  have hg := D.gam_ne_zero
  have hμa := modC_ne_zero (K := K) a
  have hμu := modC_ne_zero (K := K) u
  have hχa := D.chiC_mul_self a
  have hχu := D.chiC_mul_self u
  have hkap : (D.scale (a⁻¹ * u)).kap = D.chiC a⁻¹ * modC a⁻¹ ^ D.m * (D.scale u).kap := by
    rw [kap, kap, scale_gam, scale_gam, scale_chiC, scale_chiC, chiC_mul, chiC_inv, modC_mul,
      modC_inv]
    have e : ((modC (K := K) a)⁻¹ * modC u)⁻¹ ^ D.m = modC a ^ D.m * (modC u)⁻¹ ^ D.m := by
      rw [mul_inv, inv_inv, mul_pow]
    rw [e]
    simp only [inv_pow]
    have hpa : modC (K := K) a ^ D.m ≠ 0 := pow_ne_zero _ hμa
    have hpu : modC (K := K) u ^ D.m ≠ 0 := pow_ne_zero _ hμu
    have hcu : D.chiC u ≠ 0 := fun h ↦ by simp [h] at hχu
    have hca : D.chiC a ≠ 0 := fun h ↦ by simp [h] at hχa
    field_simp
    grind
  change (D.scale (a⁻¹ * u)).kap * fourierPi K w (φ : (n → LocField w) → ℂ)
      (fun i ↦ ((twoUnit K w * (a⁻¹ * u * D.s i) : (LocField w)ˣ) : LocField w) * x i) =
    D.chiC a⁻¹ * modC a⁻¹ ^ D.m * ((D.scale u).kap * fourierPi K w (φ : (n → LocField w) → ℂ)
      (fun i ↦ ((twoUnit K w * (u * D.s i) : (LocField w)ˣ) : LocField w) *
        (((a⁻¹ : (LocField w)ˣ) : LocField w) * x i)))
  have harg : (fun i ↦ ((twoUnit K w * (a⁻¹ * u * D.s i) : (LocField w)ˣ) : LocField w) * x i) =
      fun i ↦ ((twoUnit K w * (u * D.s i) : (LocField w)ˣ) : LocField w) *
        (((a⁻¹ : (LocField w)ˣ) : LocField w) * x i) := by
    funext i
    simp only [Units.val_mul]
    ring
  rw [harg, hkap]
  ring

/-- **Conjugation by `d(a)` changes the similitude parameter**:
`r_{a⁻¹u}(g) = r_u(d(a) g d(a)⁻¹)` for every `g ∈ SL₂(K_w)`. -/
theorem weilRep_scale_conj (u a : (LocField w)ˣ)
    (g : SpecialLinearGroup (Fin 2) (LocField w)) :
    (D.scale (a⁻¹ * u)).weilRep g = (D.scale u).weilRep (sl2ConjD a g) := by
  have h : (D.scale (a⁻¹ * u)).weilRep = (D.scale u).weilRep.comp (sl2ConjD a) := by
    refine sl2_hom_ext (fun b ↦ ?_) (fun t ↦ ?_) ?_
    · rw [MonoidHom.comp_apply, sl2ConjD_sl2N, weilRep_sl2N, weilRep_sl2N, scale_rN, scale_rN]
      congr 1
      rw [Units.val_mul]
      ring
    · rw [MonoidHom.comp_apply, sl2ConjD_sl2M, weilRep_sl2M, weilRep_sl2M, scale_rM, scale_rM]
    · rw [MonoidHom.comp_apply, sl2ConjD_sl2W, map_mul, weilRep_sl2W, weilRep_sl2M, weilRep_sl2W,
        scale_rW]
  rw [h]
  rfl

end WeilDatum

end ERH.Colmez
