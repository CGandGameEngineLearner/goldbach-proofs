import New.Colmez.LocalWeilHom
import New.Colmez.SchwartzTensor

/-!
# The Weil representation of an orthogonal sum, and the comparison of `r_V` with `r_{V₁}`

For Weil data `D` on `K_w^n` (the space `V₁`) and `D'` on `K_w^{n'}` (the space `V₂`) at a finite
place `w`, with the same generator of the dual lattice, and `D.sum D' h` on `K_w^{n ⊕ n'}`
(`V = V₁ ⊕ V₂`):

* `weilRep_tensor`: `r_V(g)(φ ⊗ φ') = r_{V₁}(g) φ ⊗ r_{V₂}(g) φ'` for every `g ∈ SL₂(K_w)`;
* `IsUnramified.weilRep_stdVec_zero`: for `D'` unramified and `g = n(b) m(a) k`, `k ∈ SL₂(O_w)`,
  `(r_{V₂}(g) φ⁰)(0) = χ_{V₂}(a) |a|^{m₂}`;
* **`weilRep_tensor_std_restrict`**: hence for `x ∈ V₁`,
  `r_V(g)(φ ⊗ φ⁰)(x, 0) = χ_{V₂}(a) |a|^{m₂} · r_{V₁}(g) φ (x)`.

The last statement is the identity (6.2.1) of Yuan–Zhang §6.2 at an unramified finite place, for
`g ∈ SL₂(K_w)` in Iwasawa form — with the quadratic character `χ_{V₂} = χ_V χ_{V₁}` of the
complement, which the printed identity omits (`|a|^{m₂} = δ_w(g)^{(d - d₁)/2}`). Consumer: the
key lemma in the form `ERH.Colmez.keyLemma_of_approximation`, which is stated with these signs.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory Matrix

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n n' : Type*} [Fintype n]
  [Fintype n'] (D : WeilDatum K w n) (D' : WeilDatum K w n') (h : D'.d = D.d)

lemma sum_chiC (t : (LocField w)ˣ) : (D.sum D' h).chiC t = D.chiC t * D'.chiC t := by
  change (((D.χ t * D'.χ t : ℤˣ) : ℤ) : ℂ) = _
  rw [Units.val_mul]
  push_cast
  rfl

lemma sum_gam : (D.sum D' h).gam = D.gam * D'.gam := by
  change ∏ k, weilGauss K w D.d (Sum.elim D.s D'.s k) = _
  rw [Fintype.prod_sum_type, gam, gam, h]
  rfl

lemma sum_kap : (D.sum D' h).kap = D.kap * D'.kap := by
  rw [kap, kap, kap, sum_chiC, sum_gam, mul_inv]
  ring

lemma sum_s : (D.sum D' h).s = Sum.elim D.s D'.s := rfl

lemma sum_opN (b : LocField w) (φ : (n → LocField w) → ℂ) (φ' : (n' → LocField w) → ℂ) :
    (D.sum D' h).opN b (tensorFn K w φ φ') = tensorFn K w (D.opN b φ) (D'.opN b φ') := by
  funext x
  simp only [opN, tensorFn, sum_s]
  rw [Fintype.sum_sum_type, AddChar.map_add_eq_mul]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

lemma sum_opM (a : (LocField w)ˣ) (φ : (n → LocField w) → ℂ) (φ' : (n' → LocField w) → ℂ) :
    (D.sum D' h).opM a (tensorFn K w φ φ') = tensorFn K w (D.opM a φ) (D'.opM a φ') := by
  funext x
  change (D.sum D' h).chiC a * modC a ^ (D.m + D'.m) *
    (φ (fun i ↦ (a : LocField w) * x (Sum.inl i)) * φ' (fun j ↦ (a : LocField w) * x (Sum.inr j))) =
    D.chiC a * modC a ^ D.m * φ (fun i ↦ (a : LocField w) * x (Sum.inl i)) *
      (D'.chiC a * modC a ^ D'.m * φ' (fun j ↦ (a : LocField w) * x (Sum.inr j)))
  rw [sum_chiC, pow_add]
  ring

lemma sum_opW (φ : (n → LocField w) → ℂ) (φ' : (n' → LocField w) → ℂ) :
    (D.sum D' h).opW (tensorFn K w φ φ') = tensorFn K w (D.opW φ) (D'.opW φ') := by
  funext x
  change (D.sum D' h).kap * fourierPi K w (tensorFn K w φ φ')
      (fun k ↦ ((twoUnit K w * Sum.elim D.s D'.s k : (LocField w)ˣ) : LocField w) * x k) =
    D.kap * fourierPi K w φ
        (fun i ↦ ((twoUnit K w * D.s i : (LocField w)ˣ) : LocField w) * x (Sum.inl i)) *
      (D'.kap * fourierPi K w φ'
        (fun j ↦ ((twoUnit K w * D'.s j : (LocField w)ˣ) : LocField w) * x (Sum.inr j)))
  rw [fourierPi_tensorFn, sum_kap]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

/-- The tensor product of two Schwartz–Bruhat functions as an element of the space. -/
def tvec (φ : schwartzSpace K w n) (φ' : schwartzSpace K w n') : schwartzSpace K w (n ⊕ n') :=
  ⟨tensorFn K w (φ : (n → LocField w) → ℂ) (φ' : (n' → LocField w) → ℂ), tensorFn_mem φ.2 φ'.2⟩

/-- **The Weil representation of an orthogonal sum on a tensor product.** -/
theorem weilRep_tensor (g : SpecialLinearGroup (Fin 2) (LocField w)) (φ : schwartzSpace K w n)
    (φ' : schwartzSpace K w n') :
    (D.sum D' h).weilRep g (tvec φ φ') = tvec (D.weilRep g φ) (D'.weilRep g φ') := by
  have hN : ∀ (b : LocField w) (φ : schwartzSpace K w n) (φ' : schwartzSpace K w n'),
      (D.sum D' h).weilRep (sl2N b) (tvec φ φ') =
        tvec (D.weilRep (sl2N b) φ) (D'.weilRep (sl2N b) φ') := by
    intro b φ φ'
    rw [weilRep_sl2N, weilRep_sl2N, weilRep_sl2N]
    exact Subtype.ext (D.sum_opN D' h b φ.1 φ'.1)
  have hM : ∀ (a : (LocField w)ˣ) (φ : schwartzSpace K w n) (φ' : schwartzSpace K w n'),
      (D.sum D' h).weilRep (sl2M a) (tvec φ φ') =
        tvec (D.weilRep (sl2M a) φ) (D'.weilRep (sl2M a) φ') := by
    intro a φ φ'
    rw [weilRep_sl2M, weilRep_sl2M, weilRep_sl2M]
    exact Subtype.ext (D.sum_opM D' h a φ.1 φ'.1)
  have hW : ∀ (φ : schwartzSpace K w n) (φ' : schwartzSpace K w n'),
      (D.sum D' h).weilRep sl2W (tvec φ φ') =
        tvec (D.weilRep sl2W φ) (D'.weilRep sl2W φ') := by
    intro φ φ'
    rw [weilRep_sl2W, weilRep_sl2W, weilRep_sl2W]
    exact Subtype.ext (D.sum_opW D' h φ.1 φ'.1)
  have hmul : ∀ g₁ g₂ : SpecialLinearGroup (Fin 2) (LocField w),
      (∀ (φ : schwartzSpace K w n) (φ' : schwartzSpace K w n'),
        (D.sum D' h).weilRep g₁ (tvec φ φ') = tvec (D.weilRep g₁ φ) (D'.weilRep g₁ φ')) →
      (∀ (φ : schwartzSpace K w n) (φ' : schwartzSpace K w n'),
        (D.sum D' h).weilRep g₂ (tvec φ φ') = tvec (D.weilRep g₂ φ) (D'.weilRep g₂ φ')) →
      ∀ (φ : schwartzSpace K w n) (φ' : schwartzSpace K w n'),
        (D.sum D' h).weilRep (g₁ * g₂) (tvec φ φ') =
          tvec (D.weilRep (g₁ * g₂) φ) (D'.weilRep (g₁ * g₂) φ') := by
    intro g₁ g₂ h1 h2 φ φ'
    rw [map_mul, map_mul, map_mul]
    change (D.sum D' h).weilRep g₁ ((D.sum D' h).weilRep g₂ (tvec φ φ')) =
      tvec (D.weilRep g₁ (D.weilRep g₂ φ)) (D'.weilRep g₁ (D'.weilRep g₂ φ'))
    rw [h2, h1]
  rcases exists_sl2_normal_form g with ⟨x, y, rfl⟩ | ⟨x, y, z, rfl⟩
  · exact hmul _ _ (hN x) (hM y) φ φ'
  · exact hmul _ _ (hmul _ _ (hmul _ _ (hN x) (hM y)) hW) (hN z) φ φ'

variable {D'}

/-- For an unramified datum and `g = n(b) m(a) k` with `k ∈ SL₂(O_w)`:
`(r(g) φ⁰)(0) = χ(a) |a|^m`. -/
theorem IsUnramified.weilRep_stdVec_zero (hu : D'.IsUnramified) (b : LocField w)
    (a : (LocField w)ˣ) (k : SpecialLinearGroup (Fin 2) (LocField w))
    (hk : ∀ i j, k i j ∈ LocInt w) :
    (D'.weilRep (sl2N b * sl2M a * k) (stdVec K w n') : (n' → LocField w) → ℂ) 0 =
      D'.chiC a * modC a ^ D'.m := by
  rw [map_mul, map_mul, weilRep_sl2N, weilRep_sl2M]
  change (D'.rN b (D'.rM a (D'.weilRep k (stdVec K w n'))) : (n' → LocField w) → ℂ) 0 = _
  rw [hu.weilRep_stdVec k hk]
  change localAddCharC K w (∑ i, b * (D'.s i : LocField w) * (0 : n' → LocField w) i *
      (0 : n' → LocField w) i) *
    (D'.chiC a * modC a ^ D'.m * stdSchwartz K w n' (fun i ↦ (a : LocField w) *
      (0 : n' → LocField w) i)) = _
  have h0 : (fun i : n' ↦ (a : LocField w) * (0 : n' → LocField w) i) = 0 := by
    funext i
    simp
  rw [h0, stdSchwartz_of_mem (x := (0 : n' → LocField w)) (fun i ↦ zero_mem _)]
  simp

/-- **The comparison of `r_V` and `r_{V₁}` on `φ ⊗ φ⁰`** (identity (6.2.1) at an unramified
place, with the character of the complement): for `g = n(b) m(a) k`, `k ∈ SL₂(O_w)`, and `x ∈ V₁`,
`r_V(g)(φ ⊗ φ⁰)(x, 0) = χ_{V₂}(a) |a|^{m₂} · r_{V₁}(g) φ (x)`. -/
theorem weilRep_tensor_std_restrict (hu : D'.IsUnramified) (b : LocField w) (a : (LocField w)ˣ)
    (k : SpecialLinearGroup (Fin 2) (LocField w)) (hk : ∀ i j, k i j ∈ LocInt w)
    (φ : schwartzSpace K w n) (x : n → LocField w) :
    ((D.sum D' h).weilRep (sl2N b * sl2M a * k) (tvec φ (stdVec K w n')) :
        (n ⊕ n' → LocField w) → ℂ) (Sum.elim x 0) =
      D'.chiC a * modC a ^ D'.m *
        (D.weilRep (sl2N b * sl2M a * k) φ : (n → LocField w) → ℂ) x := by
  rw [D.weilRep_tensor D' h]
  change (D.weilRep (sl2N b * sl2M a * k) φ : (n → LocField w) → ℂ)
      (fun i ↦ Sum.elim x (0 : n' → LocField w) (Sum.inl i)) *
    (D'.weilRep (sl2N b * sl2M a * k) (stdVec K w n') : (n' → LocField w) → ℂ)
      (fun j ↦ Sum.elim x (0 : n' → LocField w) (Sum.inr j)) = _
  have h1 : (fun j : n' ↦ Sum.elim x (0 : n' → LocField w) (Sum.inr j)) = 0 := rfl
  have h2 : (fun i : n ↦ Sum.elim x (0 : n' → LocField w) (Sum.inl i)) = x := rfl
  rw [h1, h2, hu.weilRep_stdVec_zero b a k hk]
  ring

end WeilDatum

end ERH.Colmez
