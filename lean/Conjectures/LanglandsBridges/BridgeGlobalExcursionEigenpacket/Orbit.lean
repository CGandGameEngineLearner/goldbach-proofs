import Mathlib
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.MinimalOrbit
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Representation
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Reynolds
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Characters

import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Descent

namespace Exc1198

theorem answer : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ H : Subgroup Mˣ,
    let val := fun (g : Mˣ) (p : MvPolynomial (Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => g.val t.1 t.2) p
    (∀ g : Mˣ, (∀ p, (∀ h : H, val h.val p = 0) → val g p = 0) → g ∈ H) →
    (∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥) →
    ∀ K : Subgroup Mˣ, K ≤ H → (K.subgroupOf H).Normal →
      (K.subgroupOf H).FiniteIndex →
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
    let X := Fin m → H
    let act := fun (g : K) (x : X) (i : Fin m) =>
      g.val * (x i).val * g.val⁻¹
    let regular := fun f : X → k =>
      ∃ p : MvPolynomial (Bool × Fin m × Fin n × Fin n) k,
        ∀ x : X, f x = MvPolynomial.eval (fun t =>
          (if t.1 then (x t.2.1).val.val else (↑((x t.2.1).val⁻¹) : M)) t.2.2.1 t.2.2.2) p
    let invariant := fun f : X → k => ∀ (g : K) (x y : X),
      (∀ i, (y i).val = act g x i) → f y = f x
    let good := fun x : X =>
      let R := Algebra.adjoin k (Set.range (fun i => (x i).val.val))
      ∀ a ∈ R, (∀ b ∈ R, Matrix.trace (a*b) = 0) → a = 0
    ∃ I : Subalgebra k (X → k), (∀ f, f ∈ I ↔ regular f ∧ invariant f) ∧
      ∀ χ : I →ₐ[k] k, ∃ x : X, good x ∧ (∀ f : I, χ f = f.val x) ∧
        ∀ y : X, good y → (∀ f : I, χ f = f.val y) → ∃ g : K, ∀ i, (y i).val = act g x i) := by
  classical
  intro k _ _ _ n m M H val hc hr K le norm fi kc X act regular invariant good
  obtain ⟨E,h1,mul,pres⟩ := reynolds H m K norm (hsplit H m hc hr)
  have spec (f : X → k) : f ∈ I H m K ↔ regular f ∧ invariant f := by
    rw [mem_I]
    refine and_congr (mem_A f) ⟨?_,?_⟩
    · intro hi g x y hy
      let u : K.subgroupOf H := ⟨⟨g.val,le g.property⟩,g.property⟩
      have e : y = (fun i => (u⁻¹).val⁻¹ * x i * (u⁻¹).val) := by
        funext i
        rw [Subgroup.coe_inv,inv_inv]
        exact Subtype.ext (hy i)
      rw [e]
      exact congrFun (hi u⁻¹) x
    · intro hi u
      funext x
      exact hi ⟨(u⁻¹).val.val,(u⁻¹).property⟩ x (fun i => u.val⁻¹ * x i * u.val)
        (by intro i; simp [act])
  refine ⟨I H m K,spec,?_⟩
  intro χ
  obtain ⟨x,hx⟩ := character H m K hc E h1 mul χ
  obtain ⟨y,gy,agree⟩ := ExcMinimal.minimal k n m H hc hr K le norm fi kc x
  have hy (f : I H m K) : χ f = f.val y := by
    obtain ⟨reg,inv⟩ := (spec f).mp f.property
    exact (hx f).trans (agree f reg inv).symm
  refine ⟨y,gy,hy,?_⟩
  intro z gz hz
  have cl (w : X) (gw : good w) : Closed H m K w := by
    obtain ⟨a,b⟩ := Crit1197.all AscGlue.ascent ODesc.descent
      k n m H hc hr w K le norm fi kc
    exact a.mpr (b.mpr gw)
  obtain ⟨u,hu⟩ := unique H m K le E h1 pres y z (cl y gy) (cl z gz)
    (fun f => (hy f).symm.trans (hz f))
  exact ⟨⟨u.val.val,u.property⟩,fun i => congrArg Subtype.val (hu i)⟩

end Exc1198
