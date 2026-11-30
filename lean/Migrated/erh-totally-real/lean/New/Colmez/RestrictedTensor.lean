import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.Cofinite

/-!
# Restricted tensor products of function spaces, and operators acting at one place

For a family of sets `X v` (the local variable spaces, `v` running over the places), local spaces
of functions `S v ⊆ (X v → ℂ)` and distinguished vectors `e v ∈ S v`, the *restricted tensor
product* is realised as a space of functions on `∏ v, X v`:

* `pureTensor φ x = ∏ v, φ v (x v)` (when all but finitely many factors are `1`; `0` otherwise);
* `globalSpace S e` is the span of the pure tensors `⊗ φ v` with `φ v ∈ S v` for all `v` and
  `φ v = e v` for all but finitely many `v`.

An endomorphism `T` of one local space `S w` acts on the global space through the `w`-slices
(`sliceHom w`): `sliceHom w T (⊗ φ) = ⊗ φ'` with `φ' w = T (φ w)` and `φ' v = φ v` otherwise
(`sliceHom_pt`).  There is no well-definedness problem with the linear relations between pure
tensors, because the operator is defined on functions, slice by slice.  Operators at different
places commute (`sliceHom_commute`), and every vector of the global space is fixed, at all but
finitely many places `v`, by every operator fixing `e v` (`finite_not_fixedAt`).

This is the algebra behind the adelic Weil representation of Yuan–Zhang §6.1 (YZZ §2.1.3): the
local spaces are the Schwartz–Bruhat spaces, `e v` the standard functions.
-/

noncomputable section

namespace ERH.Colmez.RestrictedTensor

open Function Set Filter

open scoped Classical

variable {ι : Type*} {X : ι → Type*}

/-- The pure tensor `x ↦ ∏ v, φ v (x v)`; it is `0` when infinitely many factors differ
from `1`. -/
def pureTensor (φ : ∀ v, X v → ℂ) (x : ∀ v, X v) : ℂ :=
  if (mulSupport fun v ↦ φ v (x v)).Finite then ∏ᶠ v, φ v (x v) else 0

/-- The pure tensor with the factor at `w` left out. -/
def rest (φ : ∀ v, X v → ℂ) (w : ι) (x : ∀ v, X v) : ℂ :=
  if (mulSupport fun v ↦ φ v (x v)).Finite then ∏ᶠ (v) (_ : v ≠ w), φ v (x v) else 0

lemma pureTensor_eq_mul_rest (φ : ∀ v, X v → ℂ) (w : ι) (x : ∀ v, X v) :
    pureTensor φ x = φ w (x w) * rest φ w x := by
  unfold pureTensor rest
  split_ifs with h
  · exact (mul_finprod_cond_ne (f := fun v ↦ φ v (x v)) w h).symm
  · simp

lemma finite_mulSupport_congr {f g : ι → ℂ} (w : ι) (h : ∀ v, v ≠ w → f v = g v) :
    (mulSupport f).Finite → (mulSupport g).Finite := fun hf ↦
  (hf.insert w).subset fun v hv ↦ by
    by_cases hvw : v = w
    · exact Or.inl hvw
    · exact Or.inr (by rwa [mem_mulSupport, h v hvw])

lemma rest_congr {φ φ' : ∀ v, X v → ℂ} {w : ι} {x x' : ∀ v, X v}
    (h : ∀ v, v ≠ w → φ v (x v) = φ' v (x' v)) : rest φ w x = rest φ' w x' := by
  unfold rest
  have hiff : (mulSupport fun v ↦ φ v (x v)).Finite ↔ (mulSupport fun v ↦ φ' v (x' v)).Finite :=
    ⟨finite_mulSupport_congr w h, finite_mulSupport_congr w fun v hv ↦ (h v hv).symm⟩
  by_cases hf : (mulSupport fun v ↦ φ v (x v)).Finite
  · have hf' := hiff.1 hf
    simp only [hf, hf', ↓reduceIte]
    exact finprod_congr fun v ↦ finprod_congr fun hv ↦ h v hv
  · have hf' : ¬ (mulSupport fun v ↦ φ' v (x' v)).Finite := fun h' ↦ hf (hiff.2 h')
    simp only [hf, hf', ↓reduceIte]

lemma rest_update (φ : ∀ v, X v → ℂ) (w : ι) (x : ∀ v, X v) (y : X w) :
    rest φ w (update x w y) = rest φ w x :=
  rest_congr fun v hv ↦ by rw [update_of_ne hv]

lemma rest_update_left (φ : ∀ v, X v → ℂ) (w : ι) (ψ : X w → ℂ) (x : ∀ v, X v) :
    rest (update φ w ψ) w x = rest φ w x :=
  rest_congr fun v hv ↦ by rw [update_of_ne hv]

lemma pureTensor_update (φ : ∀ v, X v → ℂ) (w : ι) (x : ∀ v, X v) (y : X w) :
    pureTensor φ (update x w y) = φ w y * rest φ w x := by
  rw [pureTensor_eq_mul_rest φ w, update_self, rest_update]

lemma pureTensor_update_left (φ : ∀ v, X v → ℂ) (w : ι) (ψ : X w → ℂ) (x : ∀ v, X v) :
    pureTensor (update φ w ψ) x = ψ (x w) * rest φ w x := by
  rw [pureTensor_eq_mul_rest _ w, update_self, rest_update_left]

/-- If the factors of two pure tensors, at the points `x'` and `x`, differ by scalars `c v` with
`∏ v, c v = 1` (almost all equal to `1`), the pure tensors have the same value. -/
lemma pureTensor_eq_of_mul' {φ φ' : ∀ v, X v → ℂ} {x x' : ∀ v, X v} (c : ι → ℂ)
    (h : ∀ v, φ' v (x' v) = c v * φ v (x v)) (hc : (mulSupport c).Finite)
    (hprod : ∏ᶠ v, c v = 1) : pureTensor φ' x' = pureTensor φ x := by
  unfold pureTensor
  have hfun : (fun v ↦ φ' v (x' v)) = fun v ↦ c v * φ v (x v) := funext h
  by_cases hf : (mulSupport fun v ↦ φ v (x v)).Finite
  · have hf' : (mulSupport fun v ↦ φ' v (x' v)).Finite := by
      rw [hfun]
      exact (hc.union hf).subset (mulSupport_mul c fun v ↦ φ v (x v))
    simp only [hf, hf', ↓reduceIte]
    rw [hfun, finprod_mul_distrib hc hf, hprod, one_mul]
  · have hf' : ¬ (mulSupport fun v ↦ φ' v (x' v)).Finite := fun hf' ↦ hf <| by
      refine (hc.union hf').subset fun v hv ↦ ?_
      by_cases hcv : c v = 1
      · right
        rw [mem_mulSupport, h v, hcv, one_mul]
        exact hv
      · left
        exact hcv
    simp only [hf, hf', ↓reduceIte]

/-- If the factors of two pure tensors at the point `x` differ by scalars `c v` with
`∏ v, c v = 1` (almost all equal to `1`), the pure tensors have the same value at `x`. -/
lemma pureTensor_eq_of_mul {φ φ' : ∀ v, X v → ℂ} {x : ∀ v, X v} (c : ι → ℂ)
    (h : ∀ v, φ' v (x v) = c v * φ v (x v)) (hc : (mulSupport c).Finite)
    (hprod : ∏ᶠ v, c v = 1) : pureTensor φ' x = pureTensor φ x :=
  pureTensor_eq_of_mul' c h hc hprod

/-- The `w`-slice of a function on the product through the point `x`. -/
def slice (Φ : (∀ v, X v) → ℂ) (w : ι) (x : ∀ v, X v) : X w → ℂ := fun y ↦ Φ (update x w y)

lemma slice_update (Φ : (∀ v, X v) → ℂ) (w : ι) (x : ∀ v, X v) (y : X w) :
    slice Φ w (update x w y) = slice Φ w x := by
  funext y'
  simp [slice]

lemma slice_self (Φ : (∀ v, X v) → ℂ) (w : ι) (x : ∀ v, X v) : slice Φ w x (x w) = Φ x := by
  simp [slice]

lemma slice_pureTensor (φ : ∀ v, X v → ℂ) (w : ι) (x : ∀ v, X v) :
    slice (pureTensor φ) w x = rest φ w x • φ w := by
  funext y
  simp [slice, pureTensor_update, mul_comm]

variable (S : ∀ v, Submodule ℂ (X v → ℂ)) (e : ∀ v, S v)

/-- The pure tensor of a family of vectors of the local spaces. -/
def pt (φ : ∀ v, S v) : (∀ v, X v) → ℂ := pureTensor fun v ↦ (φ v : X v → ℂ)

variable {S} in
lemma pt_update (φ : ∀ v, S v) (w : ι) (ψ : S w) :
    pt S (update φ w ψ) = pureTensor (update (fun v ↦ (φ v : X v → ℂ)) w ψ) := by
  unfold pt
  congr 1
  funext v
  exact apply_update (fun v (a : S v) ↦ (a : X v → ℂ)) φ w ψ v

/-- The restricted tensor product of the local spaces `S v` with respect to the vectors `e v`,
as a space of functions on the product of the local variable spaces. -/
def globalSpace : Submodule ℂ ((∀ v, X v) → ℂ) :=
  Submodule.span ℂ {Φ | ∃ φ : ∀ v, S v, (∀ᶠ v in cofinite, φ v = e v) ∧ Φ = pt S φ}

variable {S e} in
lemma pt_mem {φ : ∀ v, S v} (hφ : ∀ᶠ v in cofinite, φ v = e v) : pt S φ ∈ globalSpace S e :=
  Submodule.subset_span ⟨φ, hφ, rfl⟩

/-- The functions all of whose `w`-slices are in the local space `S w`. -/
def sliceSpace (w : ι) : Submodule ℂ ((∀ v, X v) → ℂ) where
  carrier := {Φ | ∀ x, slice Φ w x ∈ S w}
  add_mem' {Φ Φ'} h h' x := by
    have : slice (Φ + Φ') w x = slice Φ w x + slice Φ' w x := rfl
    rw [this]
    exact (S w).add_mem (h x) (h' x)
  zero_mem' x := by
    have : slice (0 : (∀ v, X v) → ℂ) w x = 0 := rfl
    rw [this]
    exact (S w).zero_mem
  smul_mem' c Φ h x := by
    have : slice (c • Φ) w x = c • slice Φ w x := rfl
    rw [this]
    exact (S w).smul_mem c (h x)

lemma globalSpace_le_sliceSpace (w : ι) : globalSpace S e ≤ sliceSpace S w := by
  refine Submodule.span_le.2 ?_
  rintro Φ ⟨φ, -, rfl⟩ x
  rw [pt, slice_pureTensor]
  exact (S w).smul_mem _ (φ w).2

variable {S}

/-- An endomorphism of the local space at `w` applied to the `w`-slices of a function on the
product (`0` where a slice is not in the local space). -/
def sliceOp (w : ι) (T : Module.End ℂ (S w)) (Φ : (∀ v, X v) → ℂ) : (∀ v, X v) → ℂ := fun x ↦
  if h : slice Φ w x ∈ S w then (T ⟨slice Φ w x, h⟩ : X w → ℂ) (x w) else 0

lemma sliceOp_apply {w : ι} (T : Module.End ℂ (S w)) {Φ : (∀ v, X v) → ℂ}
    (hΦ : Φ ∈ sliceSpace S w) (x : ∀ v, X v) :
    sliceOp w T Φ x = (T ⟨slice Φ w x, hΦ x⟩ : X w → ℂ) (x w) := by
  unfold sliceOp
  split_ifs with h
  · rfl
  · exact absurd (hΦ x) h

lemma slice_sliceOp {w : ι} (T : Module.End ℂ (S w)) {Φ : (∀ v, X v) → ℂ}
    (hΦ : Φ ∈ sliceSpace S w) (x : ∀ v, X v) :
    slice (sliceOp w T Φ) w x = (T ⟨slice Φ w x, hΦ x⟩ : X w → ℂ) := by
  funext y
  have h1 : slice (sliceOp w T Φ) w x y = sliceOp w T Φ (update x w y) := rfl
  have h2 : (⟨slice Φ w (update x w y), hΦ _⟩ : S w) = ⟨slice Φ w x, hΦ x⟩ :=
    Subtype.ext (slice_update Φ w x y)
  rw [h1, sliceOp_apply T hΦ, update_self, h2]

lemma sliceOp_mem_sliceSpace {w : ι} (T : Module.End ℂ (S w)) {Φ : (∀ v, X v) → ℂ}
    (hΦ : Φ ∈ sliceSpace S w) : sliceOp w T Φ ∈ sliceSpace S w := fun x ↦ by
  rw [slice_sliceOp T hΦ]
  exact (T _).2

lemma sliceOp_add {w : ι} (T : Module.End ℂ (S w)) {Φ Φ' : (∀ v, X v) → ℂ}
    (hΦ : Φ ∈ sliceSpace S w) (hΦ' : Φ' ∈ sliceSpace S w) :
    sliceOp w T (Φ + Φ') = sliceOp w T Φ + sliceOp w T Φ' := by
  funext x
  rw [Pi.add_apply, sliceOp_apply T ((sliceSpace S w).add_mem hΦ hΦ'), sliceOp_apply T hΦ,
    sliceOp_apply T hΦ']
  have : (⟨slice (Φ + Φ') w x, (sliceSpace S w).add_mem hΦ hΦ' x⟩ : S w) =
      ⟨slice Φ w x, hΦ x⟩ + ⟨slice Φ' w x, hΦ' x⟩ := rfl
  rw [this, map_add]
  rfl

lemma sliceOp_smul {w : ι} (T : Module.End ℂ (S w)) (c : ℂ) {Φ : (∀ v, X v) → ℂ}
    (hΦ : Φ ∈ sliceSpace S w) : sliceOp w T (c • Φ) = c • sliceOp w T Φ := by
  funext x
  rw [Pi.smul_apply, sliceOp_apply T ((sliceSpace S w).smul_mem c hΦ), sliceOp_apply T hΦ]
  have : (⟨slice (c • Φ) w x, (sliceSpace S w).smul_mem c hΦ x⟩ : S w) =
      c • ⟨slice Φ w x, hΦ x⟩ := rfl
  rw [this, map_smul]
  rfl

/-- On a pure tensor the slice operator at `w` acts on the factor at `w`. -/
theorem sliceOp_pt (w : ι) (T : Module.End ℂ (S w)) (φ : ∀ v, S v) :
    sliceOp w T (pt S φ) = pt S (update φ w (T (φ w))) := by
  funext x
  have hmem : pt S φ ∈ sliceSpace S w := fun x ↦ by
    rw [pt, slice_pureTensor]
    exact (S w).smul_mem _ (φ w).2
  rw [sliceOp_apply T hmem, pt_update, pureTensor_update_left]
  have : (⟨slice (pt S φ) w x, hmem x⟩ : S w) =
      rest (fun v ↦ (φ v : X v → ℂ)) w x • φ w := by
    apply Subtype.ext
    rw [Submodule.coe_smul]
    exact slice_pureTensor _ w x
  rw [this, map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

variable {e}

lemma sliceOp_mem_globalSpace (w : ι) (T : Module.End ℂ (S w)) {Φ : (∀ v, X v) → ℂ}
    (hΦ : Φ ∈ globalSpace S e) : sliceOp w T Φ ∈ globalSpace S e := by
  have key : ∀ Ψ ∈ globalSpace S e, Ψ ∈ sliceSpace S w ∧ sliceOp w T Ψ ∈ globalSpace S e := by
    intro Ψ hΨ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hΨ
    · rintro Ψ ⟨φ, hφ, rfl⟩
      refine ⟨globalSpace_le_sliceSpace S e w (pt_mem hφ), ?_⟩
      rw [sliceOp_pt]
      refine pt_mem ?_
      have hw : ∀ᶠ v in cofinite, v ≠ w := (Set.finite_singleton w).compl_mem_cofinite
      filter_upwards [hφ, hw] with v hv hvw
      rw [update_of_ne hvw, hv]
    · refine ⟨(sliceSpace S w).zero_mem, ?_⟩
      have : sliceOp w T (0 : (∀ v, X v) → ℂ) = 0 := by
        have h := sliceOp_smul T (0 : ℂ) ((sliceSpace S w).zero_mem (R := ℂ))
        simpa using h
      rw [this]
      exact (globalSpace S e).zero_mem
    · rintro Ψ Ψ' - - ⟨h1, h2⟩ ⟨h1', h2'⟩
      refine ⟨(sliceSpace S w).add_mem h1 h1', ?_⟩
      rw [sliceOp_add T h1 h1']
      exact (globalSpace S e).add_mem h2 h2'
    · rintro c Ψ - ⟨h1, h2⟩
      refine ⟨(sliceSpace S w).smul_mem c h1, ?_⟩
      rw [sliceOp_smul T c h1]
      exact (globalSpace S e).smul_mem c h2
  exact (key Φ hΦ).2

variable (e) in
/-- The slice operator at `w` as an endomorphism of the restricted tensor product. -/
def sliceEnd (w : ι) (T : Module.End ℂ (S w)) : Module.End ℂ (globalSpace S e) where
  toFun Φ := ⟨sliceOp w T Φ, sliceOp_mem_globalSpace w T Φ.2⟩
  map_add' Φ Φ' := Subtype.ext
    (sliceOp_add T (globalSpace_le_sliceSpace S e w Φ.2) (globalSpace_le_sliceSpace S e w Φ'.2))
  map_smul' c Φ := Subtype.ext (sliceOp_smul T c (globalSpace_le_sliceSpace S e w Φ.2))

lemma sliceEnd_coe (w : ι) (T : Module.End ℂ (S w)) (Φ : globalSpace S e) :
    (sliceEnd e w T Φ : (∀ v, X v) → ℂ) = sliceOp w T Φ := rfl

variable (e) in
/-- The action of the endomorphisms of the local space at `w` on the restricted tensor
product. -/
def sliceHom (w : ι) : Module.End ℂ (S w) →* Module.End ℂ (globalSpace S e) where
  toFun := sliceEnd e w
  map_one' := by
    refine LinearMap.ext fun Φ ↦ Subtype.ext ?_
    funext x
    rw [sliceEnd_coe, sliceOp_apply _ (globalSpace_le_sliceSpace S e w Φ.2)]
    exact slice_self _ w x
  map_mul' T T' := by
    refine LinearMap.ext fun Φ ↦ Subtype.ext ?_
    funext x
    have hΦ := globalSpace_le_sliceSpace S e w Φ.2
    have hΦ' := sliceOp_mem_sliceSpace T' hΦ
    rw [mul_apply_eq_comp, sliceEnd_coe, sliceEnd_coe, sliceEnd_coe, sliceOp_apply _ hΦ,
      sliceOp_apply _ hΦ']
    have : (⟨slice (sliceOp w T' Φ) w x, hΦ' x⟩ : S w) = T' ⟨slice Φ w x, hΦ x⟩ :=
      Subtype.ext (slice_sliceOp T' hΦ x)
    rw [this]
    rfl

/-- The pure tensor as an element of the restricted tensor product. -/
def ptVec {φ : ∀ v, S v} (hφ : ∀ᶠ v in cofinite, φ v = e v) : globalSpace S e :=
  ⟨pt S φ, pt_mem hφ⟩

lemma eventually_update {φ : ∀ v, S v} (hφ : ∀ᶠ v in cofinite, φ v = e v) (w : ι) (ψ : S w) :
    ∀ᶠ v in cofinite, update φ w ψ v = e v := by
  have hw : ∀ᶠ v in cofinite, v ≠ w := (Set.finite_singleton w).compl_mem_cofinite
  filter_upwards [hφ, hw] with v hv hvw
  rw [update_of_ne hvw, hv]

/-- On a pure tensor the slice operator at `w` acts on the factor at `w`. -/
theorem sliceHom_pt (w : ι) (T : Module.End ℂ (S w)) {φ : ∀ v, S v}
    (hφ : ∀ᶠ v in cofinite, φ v = e v) :
    sliceHom e w T (ptVec hφ) = ptVec (eventually_update hφ w (T (φ w))) :=
  Subtype.ext (sliceOp_pt w T φ)

/-- Two endomorphisms of the restricted tensor product that agree on the pure tensors are
equal. -/
theorem end_ext {A B : Module.End ℂ (globalSpace S e)}
    (h : ∀ (φ : ∀ v, S v) (hφ : ∀ᶠ v in cofinite, φ v = e v), A (ptVec hφ) = B (ptVec hφ)) :
    A = B := by
  refine LinearMap.ext_on Submodule.span_span_coe_preimage ?_
  rintro ⟨Φ, hΦ⟩ ⟨φ, hφ, rfl⟩
  exact h φ hφ

/-- Operators at different places commute. -/
theorem sliceHom_commute {v w : ι} (hvw : v ≠ w) (T : Module.End ℂ (S v))
    (T' : Module.End ℂ (S w)) : Commute (sliceHom e v T) (sliceHom e w T') := by
  refine end_ext fun φ hφ ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, sliceHom_pt, sliceHom_pt, sliceHom_pt,
    sliceHom_pt]
  apply Subtype.ext
  change pt S _ = pt S _
  rw [update_of_ne hvw, update_of_ne hvw.symm, update_comm hvw]

/-- A vector of the restricted tensor product is *fixed at `v`* if every local operator at `v`
fixing the distinguished vector `e v` fixes it. -/
def FixedAt (Φ : globalSpace S e) (v : ι) : Prop :=
  ∀ T : Module.End ℂ (S v), T (e v) = e v → sliceHom e v T Φ = Φ

lemma fixedAt_ptVec {φ : ∀ v, S v} (hφ : ∀ᶠ v in cofinite, φ v = e v) {v : ι}
    (hv : φ v = e v) : FixedAt (ptVec hφ) v := fun T hT ↦ by
  rw [sliceHom_pt]
  apply Subtype.ext
  change pt S _ = pt S _
  rw [hv, hT, ← hv, update_eq_self]

/-- Every vector of the restricted tensor product is fixed at all but finitely many places. -/
theorem finite_not_fixedAt (Φ : globalSpace S e) : {v | ¬ FixedAt Φ v}.Finite := by
  obtain ⟨Φ, hΦ⟩ := Φ
  refine Submodule.span_induction (p := fun Ψ hΨ ↦
    {v | ¬ FixedAt (⟨Ψ, hΨ⟩ : globalSpace S e) v}.Finite) ?_ ?_ ?_ ?_ hΦ
  · rintro Ψ ⟨φ, hφ, rfl⟩
    refine (hφ : {v | ¬ φ v = e v}.Finite).subset fun v hv hv' ↦ hv ?_
    exact fixedAt_ptVec hφ hv'
  · refine (Set.finite_empty).subset fun v hv ↦ hv fun T _ ↦ ?_
    exact map_zero (sliceHom e v T)
  · intro Ψ Ψ' hΨ hΨ' h h'
    refine (h.union h').subset fun v hv ↦ ?_
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
    refine hv fun T hT ↦ ?_
    have : (⟨Ψ + Ψ', (globalSpace S e).add_mem hΨ hΨ'⟩ : globalSpace S e) =
        ⟨Ψ, hΨ⟩ + ⟨Ψ', hΨ'⟩ := rfl
    rw [this, map_add, hcon.1 T hT, hcon.2 T hT]
  · intro c Ψ hΨ h
    refine h.subset fun v hv hv' ↦ hv fun T hT ↦ ?_
    have : (⟨c • Ψ, (globalSpace S e).smul_mem c hΨ⟩ : globalSpace S e) = c • ⟨Ψ, hΨ⟩ := rfl
    rw [this, map_smul, hv' T hT]

end ERH.Colmez.RestrictedTensor
