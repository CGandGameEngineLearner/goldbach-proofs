import Mathlib
open Filter Topology

set_option maxHeartbeats 400000 in
theorem AC.finiteGeom : (by
  classical
  exact
    ∀ (p l n : ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι : k ≃+* ℂ),
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let I := Fin n
    let M := Matrix I I k
    let c := fun x : B => ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x
    let geom := {g : Γ | ∀ x, c x → g x = x}
    let W := {g : Γ | ∃ d : ℕ, (∀ x, c x → g x = x ^ (p ^ d)) ∨
      (∀ x, c x → (g⁻¹) x = x ^ (p ^ d))}
    let D := Γ →* Equiv.Perm I
    let act := fun (d : D) (g : Γ) (x : M) =>
      Matrix.of fun i j => x (d g⁻¹ i) (d g⁻¹ j)
    let coord := fun (x : Mˣ) (i : Bool × I × I) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    let closed := fun (H : Subgroup Mˣ) =>
      ∀ x : Mˣ, (∀ f : MvPolynomial (Bool × I × I) k,
        (∀ y ∈ H, MvPolynomial.eval (coord y) f = 0) →
          MvPolynomial.eval (coord x) f = 0) → x ∈ H
    let action := fun (H : Subgroup Mˣ) (d : D) =>
      IsOpen (d.ker : Set Γ) ∧ ∀ g : Γ, ∀ x ∈ H, ∃ y ∈ H, y.val = act d g x.val
    let ss := fun x : M => ∃ b : Mˣ, ∀ i j, i ≠ j → (b.val * x * b.inv) i j = 0
    let twistSS := fun (d : D) (g : Γ) (x : M) =>
      ∃ m : ℕ, 0 < m ∧ d (g^m) = 1 ∧
        ss (((List.range m).map fun i => act d (g^i) x).prod)
    let cocycle := fun (H : Subgroup Mˣ) (d : D) (r : Γ → H) =>
      ∀ g ∈ W, ∀ h ∈ W, (r (g*h)).val.val = (r g).val.val * act d g (r h).val.val
    ∀ (H : Subgroup Mˣ) (τ : D) (a : Γ → H) (L : Subgroup Γ),
    cocycle H τ a → IsOpen (L : Set Γ) → (∀ g ∈ L, g ∈ geom → a g = 1) →
    Set.Finite (a '' geom) ∧ ContinuousOn a geom) := by
  classical
  intro p l n _ _ F k _ _ _ _ _ _ _ ι B Γ P I M c geom W D act coord closed action ss twistSS cocycle H τ a L ha ho hL
  have w (g : Γ) (hg : g ∈ geom) : g ∈ W :=
    ⟨0, Or.inl (fun x hx => by simpa using hg x hx)⟩
  have eq (g h : Γ) (hg : g ∈ geom) (hh : h ∈ geom) (he : g⁻¹ * h ∈ L) :
      a g = a h := by
    have hd : g⁻¹ * h ∈ geom := by
      intro x hx
      change g.symm (h x) = x
      exact g.symm_apply_eq.mpr ((hh x hx).trans (hg x hx).symm)
    have ha' := ha g (w g hg) _ (w _ hd)
    rw [mul_inv_cancel_left, hL _ he hd] at ha'
    have ho' : act τ g (1 : M) = 1 := by
      ext i j
      change (1 : Matrix I I k) (τ g⁻¹ i) (τ g⁻¹ j) = (1 : Matrix I I k) i j
      simp [Matrix.one_apply]
    change (a h).val.val = (a g).val.val * act τ g (1 : M) at ha'
    rw [ho', mul_one] at ha'
    exact Subtype.ext (Units.ext ha'.symm)
  constructor
  · obtain ⟨E,hE,inc⟩ := (krullTopology_mem_nhds_one_iff F B L).mp (ho.mem_nhds L.one_mem)
    have out (z : a '' geom) : ∃ g : Γ, g ∈ geom ∧ a g = z.val := z.property
    choose b hb hb' using out
    let r : (a '' geom) → (E →ₐ[F] B) := fun z => (b z).toAlgHom.comp E.val
    have hi : Function.Injective r := by
      intro x y hxy
      apply Subtype.ext
      rw [← hb' x, ← hb' y]
      apply eq _ _ (hb _) (hb _)
      apply inc
      apply (IntermediateField.mem_fixingSubgroup_iff E _).mpr
      intro t ht
      change (b x).symm (b y t) = t
      exact (b x).symm_apply_eq.mpr (DFunLike.congr_fun hxy.symm ⟨t,ht⟩)
    exact Finite.of_injective r hi
  · intro g hg
    have hop := ho.preimage (continuous_const.mul continuous_id : Continuous fun h : Γ => g⁻¹ * h)
    apply (continuousWithinAt_const (b := a g)).congr_of_eventuallyEq _ rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hop.mem_nhds (x := g) (by simp)), self_mem_nhdsWithin] with h he hh
    exact (eq g h hg hh he).symm
