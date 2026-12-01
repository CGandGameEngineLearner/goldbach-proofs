import New.Colmez.LocalWeilRep
import New.Colmez.WeilHilbertSymbol

/-!
# The operators of the local Weil representation as endomorphisms; Weil data of global forms

* `WeilDatum.rN`, `WeilDatum.rM`, `WeilDatum.rW`: the operators `r(n(b))`, `r(m(a))`, `r(w)` of a
  Weil datum as `ℂ`-linear endomorphisms of the Schwartz–Bruhat space `schwartzSpace K w n`, with
  the relations of `SL₂(K_w)` as identities in `Module.End ℂ (schwartzSpace K w n)`
  (`rN_add`, `rM_mul`, `rM_rN`, `rW_rM`, `rW_rW`, `rW_rN_rW`).
* `WeilDatum.ofPair w s₁ s₂`: the Weil datum of the binary form `s₁ x² + s₂ z²` with `s₁, s₂ ∈ K^×`
  at a finite place `w` (its character is the Hilbert symbol `(-s₂/s₁, ·)_w`;
  `ERH.Colmez.exists_quadChar_weilGauss`).
* `WeilDatum.sum`: the orthogonal sum of two Weil data (same dual generator).

Source: Yuan–Zhang §6.1 (the Weil representation on `S(V(F_v))`; formulas YZZ §2.1.3), finite
places, `SL₂` part.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory

namespace WeilDatum

section Operators

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]
  (D : WeilDatum K w n)

/-- `r(n(b))` on the Schwartz–Bruhat space. -/
def rN (b : LocField w) : Module.End ℂ (schwartzSpace K w n) where
  toFun φ := ⟨D.opN b φ, D.opN_mem b φ.2⟩
  map_add' φ φ' := Subtype.ext (by
    funext x
    change localAddCharC K w _ * ((φ : (n → LocField w) → ℂ) x + (φ' : (n → LocField w) → ℂ) x) =
      localAddCharC K w _ * (φ : (n → LocField w) → ℂ) x +
        localAddCharC K w _ * (φ' : (n → LocField w) → ℂ) x
    rw [mul_add])
  map_smul' c φ := Subtype.ext (by
    funext x
    change localAddCharC K w _ * (c * (φ : (n → LocField w) → ℂ) x) =
      c * (localAddCharC K w _ * (φ : (n → LocField w) → ℂ) x)
    ring)

/-- `r(m(a))` on the Schwartz–Bruhat space. -/
def rM (a : (LocField w)ˣ) : Module.End ℂ (schwartzSpace K w n) where
  toFun φ := ⟨D.opM a φ, D.opM_mem a φ.2⟩
  map_add' φ φ' := Subtype.ext (by
    funext x
    change D.chiC a * modC a ^ D.m * ((φ : (n → LocField w) → ℂ) _ +
      (φ' : (n → LocField w) → ℂ) _) = D.chiC a * modC a ^ D.m * (φ : (n → LocField w) → ℂ) _ +
        D.chiC a * modC a ^ D.m * (φ' : (n → LocField w) → ℂ) _
    rw [mul_add])
  map_smul' c φ := Subtype.ext (by
    funext x
    change D.chiC a * modC a ^ D.m * (c * (φ : (n → LocField w) → ℂ) _) =
      c * (D.chiC a * modC a ^ D.m * (φ : (n → LocField w) → ℂ) _)
    ring)

/-- `r(w)` on the Schwartz–Bruhat space. -/
def rW : Module.End ℂ (schwartzSpace K w n) where
  toFun φ := ⟨D.opW φ, D.opW_mem φ.2⟩
  map_add' φ φ' := Subtype.ext (by
    funext x
    change D.kap * fourierPi K w ((φ : (n → LocField w) → ℂ) + (φ' : (n → LocField w) → ℂ)) _ =
      D.kap * fourierPi K w (φ : (n → LocField w) → ℂ) _ +
        D.kap * fourierPi K w (φ' : (n → LocField w) → ℂ) _
    rw [fourierPi_add φ.2 φ'.2, Pi.add_apply, mul_add])
  map_smul' c φ := Subtype.ext (by
    funext x
    change D.kap * fourierPi K w (c • (φ : (n → LocField w) → ℂ)) _ =
      c * (D.kap * fourierPi K w (φ : (n → LocField w) → ℂ) _)
    rw [fourierPi_smul, Pi.smul_apply, smul_eq_mul]
    ring)

lemma rN_zero : D.rN 0 = 1 :=
  LinearMap.ext fun φ ↦ Subtype.ext (D.opN_zero φ.1)

lemma rN_add (b b' : LocField w) : D.rN (b + b') = D.rN b * D.rN b' :=
  LinearMap.ext fun φ ↦ Subtype.ext (D.opN_add b b' φ.1)

lemma rM_one : D.rM 1 = 1 :=
  LinearMap.ext fun φ ↦ Subtype.ext (D.opM_one φ.1)

lemma rM_mul (a a' : (LocField w)ˣ) : D.rM (a * a') = D.rM a * D.rM a' :=
  LinearMap.ext fun φ ↦ Subtype.ext (D.opM_mul a a' φ.1)

lemma rM_rN (a : (LocField w)ˣ) (b : LocField w) :
    D.rM a * D.rN b = D.rN ((a : LocField w) * a * b) * D.rM a :=
  LinearMap.ext fun φ ↦ Subtype.ext (D.opM_opN a b φ.1)

lemma rW_rM (a : (LocField w)ˣ) : D.rW * D.rM a = D.rM a⁻¹ * D.rW :=
  LinearMap.ext fun φ ↦ Subtype.ext (D.opW_opM a φ.1)

lemma rW_rW : D.rW * D.rW = D.rM (-1) :=
  LinearMap.ext fun φ ↦ Subtype.ext (D.opW_opW φ.2)

lemma rW_rN_rW (b : (LocField w)ˣ) :
    D.rW * D.rN (b : LocField w) * D.rW =
      D.rM (-b⁻¹) * D.rN (-(b : LocField w)) * D.rW *
        D.rN (-((b⁻¹ : (LocField w)ˣ) : LocField w)) :=
  LinearMap.ext fun φ ↦ Subtype.ext (D.opW_opN_opW b φ.2)

/-- The orthogonal sum of two Weil data with the same generator of the dual lattice. -/
def sum {n' : Type*} [Fintype n'] (D' : WeilDatum K w n') (h : D'.d = D.d) :
    WeilDatum K w (n ⊕ n') where
  s := Sum.elim D.s D'.s
  d := D.d
  hd := D.hd
  χ := D.χ * D'.χ
  m := D.m + D'.m
  card := by rw [Fintype.card_sum, D.card, D'.card, mul_add]
  scal t := by
    have h1 := D.scal t
    have h2 := D'.scal t
    rw [h] at h2
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, h1, h2, MonoidHom.mul_apply,
      Units.val_mul]
    push_cast
    ring

end Operators

/-- **The Weil datum of a binary form `s₁ x² + s₂ z²` with coefficients in `K`** at a finite
place `w`, for a generator `d` of the dual lattice. -/
def ofPair {K : Type} [Field K] [NumberField K] (w : FinPlace K) (s₁ s₂ : Kˣ)
    (d : (LocField w)ˣ) (hd : IsDualGen K w d) : WeilDatum K w (Fin 2) where
  s := ![locUnit w s₁, locUnit w s₂]
  d := d
  hd := hd
  χ := (exists_quadChar_weilGauss w s₁ s₂).choose
  m := 1
  card := by simp
  scal t := by
    have h := (exists_quadChar_weilGauss w s₁ s₂).choose_spec d hd t
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one]
    rw [h]

end WeilDatum

end ERH.Colmez
