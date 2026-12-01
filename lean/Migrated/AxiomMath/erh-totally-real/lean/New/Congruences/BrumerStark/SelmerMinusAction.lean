import New.Congruences.BrumerStark.SelmerToClassDual

/-!
# The action on the minus part of the Selmer module: composition and finite order

For the layer presentation of `ℤ_ℓ ⊗ Sel_Σ^T(H)⁻` (`ERH.DasguptaKakdeOddInput`,
`New.OddPart.SelmerFittingStatement`): the module is over `O[X]` with `X` acting as `1 ⊗ g`, and
the presentation is over `O[X] ⧸ (X ^ m - 1)`, `m` the order of `g` on `H`. This file proves that
`X ^ m - 1` kills the module.

* `Sel.minusAct_mk`, `Sel.minusAct_one`, `Sel.minusAct_mul`, `Sel.minusAct_pow`;
* `tensorEnd_id`, `tensorEnd_iterate`;
* `X_pow_sub_one_smul_selMinus`: if `g ^ m = 1` then `(X ^ m - 1) • n = 0` for every `n` in
  `AEval' (tensorEnd O (Sel.minusAct S S' c g hg))`.
-/

open Polynomial TensorProduct IsDedekindDomain NumberField

namespace New.BrumerStark

variable {H : Type*} [Field H] [NumberField H] {G : Type*} [Group G] [MulSemiringAction G H]
  (S S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S] [StablePrimes G S']

lemma Sel.minusAct_mk (c g : G) (hg : g * c = c * g) (y : Sel H S S') :
    Sel.minusAct S S' c g hg (QuotientAddGroup.mk y) = QuotientAddGroup.mk (g • y) := rfl

lemma Sel.minusAct_one (c : G) (h1 : (1 : G) * c = c * 1) :
    Sel.minusAct S S' c 1 h1 = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun a ↦ ?_
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [Sel.minusAct_mk, one_smul]
  rfl

lemma Sel.minusAct_mul (c g h : G) (hg : g * c = c * g) (hh : h * c = c * h)
    (hgh : g * h * c = c * (g * h)) :
    Sel.minusAct S S' c (g * h) hgh =
      (Sel.minusAct S S' c g hg).comp (Sel.minusAct S S' c h hh) := by
  refine AddMonoidHom.ext fun a ↦ ?_
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [Sel.minusAct_mk, AddMonoidHom.comp_apply, Sel.minusAct_mk, Sel.minusAct_mk, mul_smul]

lemma Sel.minusAct_pow (c g : G) (hg : g * c = c * g) (k : ℕ) (hk : g ^ k * c = c * g ^ k)
    (a : Sel.Minus S S' c) :
    Sel.minusAct S S' c (g ^ k) hk a = (Sel.minusAct S S' c g hg)^[k] a := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [Sel.minusAct_mk]
  induction k with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ k ih =>
    have hk' : g ^ k * c = c * g ^ k := by
      have := (Commute.pow_left (show Commute g c from hg) k)
      exact this
    rw [Function.iterate_succ_apply', ← ih hk', Sel.minusAct_mk, pow_succ', mul_smul]

variable {S S'}

lemma tensorEnd_id (O : Type) [CommRing O] (A : Type*) [AddCommGroup A] :
    tensorEnd O (AddMonoidHom.id A) = LinearMap.id := by
  refine TensorProduct.AlgebraTensorModule.ext fun r a ↦ ?_
  rw [LinearMap.baseChange_tmul]
  rfl

lemma tensorEnd_iterate (O : Type) [CommRing O] {A : Type*} [AddCommGroup A] (γ : A →+ A)
    (k : ℕ) (r : O) (a : A) :
    (tensorEnd O γ)^[k] (r ⊗ₜ[ℤ] a) = r ⊗ₜ[ℤ] γ^[k] a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h : tensorEnd O γ (r ⊗ₜ[ℤ] a) = r ⊗ₜ[ℤ] γ a := LinearMap.baseChange_tmul _ _ _
    rw [h, ih]

omit [NumberField H] in
lemma end_pow_apply {O : Type} [CommRing O] {M : Type*} [AddCommGroup M] [Module O M]
    (φ : M →ₗ[O] M) (k : ℕ) (x : M) : (φ ^ k) x = φ^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Function.iterate_succ_apply]
    exact ih (φ x)

/-- **`X ^ m - 1` kills `O ⊗ Sel⁻`** when `g ^ m = 1`. -/
theorem X_pow_sub_one_smul_selMinus (O : Type) [CommRing O] (c g : G) (hg : g * c = c * g)
    {m : ℕ} (hm : g ^ m = 1) (n : Module.AEval' (tensorEnd O (Sel.minusAct S S' c g hg))) :
    (X ^ m - 1 : O[X]) • n = 0 := by
  obtain ⟨x, rfl⟩ := (Module.AEval'.of (tensorEnd O (Sel.minusAct S S' c g hg))).surjective n
  rw [sub_smul, one_smul, Module.AEval'.X_pow_smul_of, sub_eq_zero]
  congr 1
  change (tensorEnd O (Sel.minusAct S S' c g hg) ^ m) x = x
  rw [end_pow_apply]
  have hk : g ^ m * c = c * g ^ m := by rw [hm, one_mul, mul_one]
  have hid : ∀ a : Sel.Minus S S' c, (Sel.minusAct S S' c g hg)^[m] a = a := fun a ↦ by
    rw [← Sel.minusAct_pow S S' c g hg m hk a]
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective a
    rw [Sel.minusAct_mk]
    congr 1
    rw [hm, one_smul]
  induction x using TensorProduct.inductionOn with
  | tmul r a => rw [tensorEnd_iterate, hid]
  | add x y hx hy =>
    have hadd : ∀ (k : ℕ) (u v : O ⊗[ℤ] Sel.Minus S S' c),
        (tensorEnd O (Sel.minusAct S S' c g hg))^[k] (u + v) =
          (tensorEnd O (Sel.minusAct S S' c g hg))^[k] u +
            (tensorEnd O (Sel.minusAct S S' c g hg))^[k] v := fun k ↦ by
      induction k with
      | zero => exact fun _ _ ↦ rfl
      | succ k ih =>
        intro u v
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          Function.iterate_succ_apply, map_add, ih]
    rw [hadd, hx, hy]

end New.BrumerStark
