import Mathlib
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Words
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Orbit

namespace GTable
open ExcLabel
variable {k P : Type} [Field k] [Group P] {n : ℕ}

theorem good_of_red (H : Subgroup (M k n)ˣ) {ι : Type} (x : ι → H)
    (hx : red n (alg H n (r H) (Set.range x))) :
    let R := Algebra.adjoin k (Set.range (fun i => r H (x i)))
    ∀ a ∈ R, (∀ b ∈ R, Matrix.trace (a*b) = 0) → a = 0 := by
  intro R
  let L := alg H n (r H) (Set.range x)
  have e : R.toSubmodule = L := by
    dsimp only [L,R,alg]
    rw [Algebra.adjoin_eq_span]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro a ha
      change a ∈ Submonoid.closure _ at ha
      change a ∈ L
      induction ha using Submonoid.closure_induction with
      | mem b hb =>
        obtain ⟨i,rfl⟩ := hb
        exact Submodule.subset_span ⟨x i,Set.mem_range_self i,rfl⟩
      | one => exact hx.1
      | mul u v _ _ hu hv => exact hx.2.1 _ hu _ hv
    rw [← Set.range_comp]
    exact Submodule.span_mono Submonoid.subset_closure
  have h := hx.2.2
  rw [← show R.toSubmodule = alg H n (r H) (Set.range x) from e] at h
  exact h

def HasPoints (H : Subgroup (M k n)ˣ) (p : H →* P)
    (I : ∀ m, Subalgebra k ((Fin m → H) → k)) : Prop :=
  ∀ l (φ : I l →ₐ[k] k), ∃ x : Fin l → H, Good (r H) x ∧
    (∀ f : I l, φ f = f.val x) ∧
    ∀ y, Good (r H) y → (∀ f : I l, φ f = f.val y) →
      ∃ g ∈ p.ker, ∀ i, g * x i * g⁻¹ = y i

theorem sep (H : Subgroup (M k n)ˣ) (p : H →* P)
    (I : ∀ m, Subalgebra k ((Fin m → H) → k)) (hχ : HasPoints H p I) :
    ∀ l (x y : Fin l → H),
      red n (alg H n (r H) (Set.range x)) → red n (alg H n (r H) (Set.range y)) →
      (∀ u ∈ (I l : Set ((Fin l → H) → k)), u x = u y) →
      ∃ g ∈ p.ker, ∀ j, g * x j * g⁻¹ = y j := by
  intro l x y hx hy he
  let ev : I l →ₐ[k] k :=
    { toFun := fun f => f.val x
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  obtain ⟨z,_,_,hu⟩ := hχ l ev
  obtain ⟨g,hg,eg⟩ := hu x (good_of_red H x hx) (fun _ => rfl)
  obtain ⟨v,hv,eh⟩ := hu y (good_of_red H y hy) (fun f => he _ f.property)
  refine ⟨v * g⁻¹,p.ker.mul_mem hv (p.ker.inv_mem hg),fun j => ?_⟩
  rw [← eg,← eh]
  group

theorem represent (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ)
    (H : Subgroup (M k n)ˣ)
    (hc : ∀ g : (M k n)ˣ, (∀ q : MvPolynomial (Fin n × Fin n) k,
      (∀ h : H, MvPolynomial.eval (fun t => h.val.val t.1 t.2) q = 0) →
      MvPolynomial.eval (fun t => g.val t.1 t.2) q = 0) → g ∈ H)
    (hr : ∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥)
    (K : Subgroup (M k n)ˣ) (le : K ≤ H) (hn : (K.subgroupOf H).Normal)
    (fi : (K.subgroupOf H).FiniteIndex)
    (kc : ∀ g : (M k n)ˣ, (∀ q : MvPolynomial (Fin n × Fin n) k,
      (∀ h : K, MvPolynomial.eval (fun t => h.val.val t.1 t.2) q = 0) →
      MvPolynomial.eval (fun t => g.val t.1 t.2) q = 0) → g ∈ K)
    (p : H →* P) (hp : ∀ h : H, p h = 1 ↔ h.val ∈ K)
    (I : ∀ m, Subalgebra k ((Fin m → H) → k)) (hI : Keep H p I) :
    HasPoints H p I := by
  intro l
  obtain ⟨J,hJ,hall⟩ := Exc1198.answer k n l H hc hr K le hn fi kc
  have e : J = I l := by
    ext f
    rw [hJ,hI]
    refine and_congr Iff.rfl ⟨?_,?_⟩
    · intro hi g hg x
      exact hi ⟨g.val,(hp g).mp hg⟩ x _ (fun _ => rfl)
    intro hi g x y hy
    let u : H := ⟨g.val,le g.property⟩
    have ey : y = fun j => u * x j * u⁻¹ := funext (fun j => Subtype.ext (hy j))
    rw [ey]
    exact hi u ((hp u).mpr g.property) x
  subst J
  intro φ
  obtain ⟨x,hx,hf,un⟩ := hall φ
  refine ⟨x,hx,hf,?_⟩
  intro y hy ey
  obtain ⟨g,eg⟩ := un y hy ey
  let u : H := ⟨g.val,le g.property⟩
  exact ⟨u,(hp u).mpr g.property,fun j => Subtype.ext (eg j).symm⟩

end GTable
