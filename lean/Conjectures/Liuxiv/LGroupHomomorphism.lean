import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group

/-!
# Homomorphisms of semidirect products over the Weil group

Jihao Liu, liuxiv:2612.0205v1, Theorem 3.1, pp. 9–10.
We use only the group laws. Continuity, algebraicity and semisimplicity
are separate conditions on the homomorphisms considered here.
-/

namespace Liuxiv.LGroupHomomorphism

open SemidirectProduct

variable {G H W : Type*} [Group G] [Group H] [Group W]
  {φG : W →* MulAut G} {φH : W →* MulAut H}

/-- The two restrictions of a homomorphism over `W` and their compatibility. -/
structure WeilCocycleData (φG : W →* MulAut G) (φH : W →* MulAut H) where
  f : G →* H
  a : W → H
  cocycle : ∀ w u : W, a (w * u) = a w * φH w (a u)
  intertwine : ∀ w g, f (φG w g) = a w * φH w (f g) * (a w)⁻¹

/-- The two restrictions determine the data independently of the compatibility proofs. -/
theorem WeilCocycleData.ext {x y : WeilCocycleData φG φH}
    (hf : x.f = y.f) (ha : x.a = y.a) : x = y := by
  cases x
  cases y
  cases hf
  cases ha
  rfl

/-- Homomorphisms inducing the identity on the common quotient. -/
abbrev OverWeil (φG : W →* MulAut G) (φH : W →* MulAut H) :=
  {r : (G ⋊[φG] W) →* (H ⋊[φH] W) // rightHom.comp r = rightHom}

variable (d : WeilCocycleData φG φH)

theorem cocycle_one : d.a 1 = 1 := by
  have h : d.a 1 * 1 = d.a 1 * d.a 1 := by simpa using d.cocycle 1 1
  exact (mul_left_cancel h).symm

/-- Reassemble the restrictions by multiplying in the order `inl g * inr w`. -/
def toLHom : OverWeil φG φH where
  val := {
    toFun := fun x => ⟨d.f x.left * d.a x.right, x.right⟩
    map_one' := SemidirectProduct.ext (by simp [cocycle_one]) rfl
    map_mul' := by
      intro x y
      refine SemidirectProduct.ext ?_ rfl
      simp only [mul_left, mul_right, map_mul, d.cocycle, d.intertwine]
      group }
  property := MonoidHom.ext fun _ => rfl

variable (r : OverWeil φG φH)

theorem over_right (x) : (r.val x).right = x.right :=
  DFunLike.congr_fun r.property x

/-- Restrict to the dual group and the Weil section. The section of the source
conjugates the first factor through `φG`. -/
def fromLHom : WeilCocycleData φG φH where
  f := {
    toFun := fun g => (r.val (inl g)).left
    map_one' := by simp
    map_mul' := by
      intro g h
      rw [map_mul, map_mul, mul_left, over_right, right_inl, map_one, MulAut.one_apply] }
  a := fun w => (r.val (inr w)).left
  cocycle := by
    intro w u
    rw [map_mul, map_mul, mul_left, over_right, right_inr]
  intertwine := by
    intro w g
    change (r.val (inl (φG w g))).left = _
    have he : (inl (φG w g) : G ⋊[φG] W) * inr w = inr w * inl g := by
      rw [inl_aut, map_inv, inv_mul_cancel_right]
    have hl := congrArg (fun x => (r.val x).left) he
    simp only [map_mul, mul_left, over_right, right_inl, right_inr, map_one, MulAut.one_apply] at hl
    exact eq_mul_inv_iff_mul_eq.mpr hl

/-- Restriction and reassembly are inverse for arbitrary actions. -/
def lHomEquiv : WeilCocycleData φG φH ≃ OverWeil φG φH where
  toFun := toLHom
  invFun := fromLHom
  left_inv c := by
    apply WeilCocycleData.ext
    · ext g
      change c.f g * c.a 1 = c.f g
      rw [cocycle_one, mul_one]
    · funext w
      change c.f 1 * c.a w = c.a w
      rw [map_one, one_mul]
  right_inv t := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    refine SemidirectProduct.ext ?_ (over_right t x).symm
    change (t.val (inl x.left)).left * (t.val (inr x.right)).left = (t.val x).left
    have he := congrArg (fun z => (t.val z).left) (inl_left_mul_inr_right x)
    simpa only [map_mul, mul_left, over_right, right_inl, map_one, MulAut.one_apply] using he

theorem lHomEquiv_apply (g : G) (w : W) :
    (lHomEquiv d).1 ⟨g, w⟩ = ⟨d.f g * d.a w, w⟩ := rfl

theorem lHomEquiv_symm_f (g : G) :
    (lHomEquiv.symm r).f g = (r.val (inl g)).left := rfl

theorem lHomEquiv_symm_a (w : W) :
    (lHomEquiv.symm r).a w = (r.val (inr w)).left := rfl

/-- Twisted conjugation in the fibre over a fixed Weil element. -/
def TwistedConj (φ : W →* MulAut G) (w : W) (x y : G) : Prop :=
  ∃ g, y = g * x * (φ w g)⁻¹

theorem twistedConj_equivalence (φ : W →* MulAut G) (w : W) :
    Equivalence (TwistedConj φ w) where
  refl x := ⟨1, by simp⟩
  symm := by
    rintro x _ ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    rw [map_inv]
    group
  trans := by
    rintro x _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
    refine ⟨h * g, ?_⟩
    rw [map_mul, mul_inv_rev]
    group

/-- The dual coordinate on the target fibre. -/
def cosetMap (w : W) (t : G) := d.f t * d.a w

theorem cosetMap_twistedConj (w : W) {x y : G} (h : TwistedConj φG w x y) :
    TwistedConj φH w (cosetMap d w x) (cosetMap d w y) := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨d.f g, ?_⟩
  unfold cosetMap
  rw [map_mul, map_mul, map_inv, d.intertwine]
  group

/-- The transported target coordinate differs by conjugation by `a u`. -/
theorem cosetMap_conj_transport_eq (u w : W) (t : G) :
    cosetMap d (u * w * u⁻¹) (φG u t) =
      d.a u * φH u (cosetMap d w t) * (φH (u * w * u⁻¹) (d.a u))⁻¹ := by
  unfold cosetMap
  have h : d.a (u * w * u⁻¹) = d.a u * φH u (d.a w) * (φH (u * w * u⁻¹) (d.a u))⁻¹ := by
    apply eq_mul_inv_iff_mul_eq.mpr
    rw [← d.cocycle, mul_assoc, inv_mul_cancel, mul_one, d.cocycle]
  rw [d.intertwine, h, map_mul (φH u)]
  group

theorem cosetMap_conj_transport (u w : W) (t : G) :
    TwistedConj φH (u * w * u⁻¹) (φH u (cosetMap d w t))
      (cosetMap d (u * w * u⁻¹) (φG u t)) :=
  ⟨d.a u, cosetMap_conj_transport_eq d u w t⟩

/-- The power lies over `w ^ m`, even if the image of the action has smaller order. -/
theorem toLHom_pow (m : ℕ) (t : G) (w : W) :
    ((lHomEquiv d).val ⟨t, w⟩) ^ m =
      ⟨d.f ((⟨t, w⟩ : G ⋊[φG] W) ^ m).left * d.a (w ^ m), w ^ m⟩ := by
  let s : G ⋊[φG] W := ⟨t, w⟩
  have hp : (s ^ m).right = w ^ m := map_pow rightHom s m
  rw [← map_pow]
  change (⟨d.f (s ^ m).left * d.a (s ^ m).right, (s ^ m).right⟩ : H ⋊[φH] W) = _
  rw [hp]

/-- When both actions are killed by the power, the cocycle centralizes the image of `f`. -/
theorem cocycle_pow_comm (m : ℕ) (w : W) (hg : φG (w ^ m) = 1) (hh : φH (w ^ m) = 1) (g : G) :
    d.a (w ^ m) * d.f g = d.f g * d.a (w ^ m) := by
  have h := d.intertwine (w ^ m) g
  rw [hg, hh, MulAut.one_apply, MulAut.one_apply] at h
  exact (eq_mul_inv_iff_mul_eq.mp h).symm

/-- Conjugation on the source and the trivial target action are intertwined
by the identity cocycle on the permutation group of three letters. -/
def permutationData :
    WeilCocycleData (MulAut.conj : Equiv.Perm (Fin 3) →* _)
      (1 : Equiv.Perm (Fin 3) →* MulAut (Equiv.Perm (Fin 3))) where
  f := MonoidHom.id _
  a := id
  cocycle _ _ := rfl
  intertwine _ _ := rfl

theorem permutationData_nontrivial :
    ∃ u t : Equiv.Perm (Fin 3), permutationData.a u ≠ 1 ∧ MulAut.conj u t ≠ t := by
  let u := Equiv.swap (0 : Fin 3) 1
  let t := Equiv.swap (1 : Fin 3) 2
  refine ⟨u, t, ?_, ?_⟩
  · intro h
    have he := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
    simp [permutationData, u] at he
  · intro h
    have he := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
    simp [MulAut.conj_apply, Equiv.Perm.mul_apply, u, t, Equiv.swap_apply_def] at he

end Liuxiv.LGroupHomomorphism
