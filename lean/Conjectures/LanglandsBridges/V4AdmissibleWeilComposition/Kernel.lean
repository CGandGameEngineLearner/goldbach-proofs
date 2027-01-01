import Conjectures.LanglandsBridges.DanusComplexSmallSubgroups

open scoped Topology Matrix.Norms.Operator
namespace AC

set_option maxHeartbeats 400000 in
theorem geomKernel : (by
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
    ∀ (H : Subgroup Mˣ) (τ : D) (a : Γ → H),
      IsOpen (τ.ker : Set Γ) → cocycle H τ a →
      (∀ i j, ContinuousOn (fun g => ι ((a g).val.val i j)) geom) →
      ∃ L : Subgroup Γ, IsOpen (L : Set Γ) ∧ L ≤ τ.ker ∧
        ∀ g ∈ L, g ∈ geom → a g = 1) := by
  classical
  intro p l n _ _ F k _ _ _ _ _ _ _ ι B Γ P I M c geom W D act coord closed action ss twistSS
    cocycle H τ a hτ ha cont
  let T : Subgroup Γ := {
    carrier := geom
    one_mem' := fun _ _ => rfl
    mul_mem' := by
      intro g h hg hh x hx
      change g (h x) = x
      rw [hh x hx, hg x hx]
    inv_mem' := by
      intro g hg x hx
      apply g.injective
      exact (AlgEquiv.apply_symm_apply g x).trans (hg x hx).symm }
  have hw (g : Γ) (hg : g ∈ T) : g ∈ W :=
    ⟨0, Or.inl (fun x hx => by simpa using (show g x = x from hg x hx))⟩
  have mul (g : Γ) (hg : g ∈ T) (hker : g ∈ τ.ker) (h : Γ) (hh : h ∈ T) :
      a (g*h) = a g * a h := by
    apply Subtype.ext
    apply Units.ext
    have e := ha g (hw _ hg) h (hw _ hh)
    have en : act τ g (a h).val.val = (a h).val.val := by
      change τ g = 1 at hker
      ext i j
      simp only [act, map_inv, hker, inv_one]
      rfl
    rw [en] at e
    exact e
  have hone : a 1 = 1 := by
    have e := mul 1 T.one_mem τ.ker.one_mem 1 T.one_mem
    rw [one_mul] at e
    exact mul_left_cancel (e.symm.trans (mul_one (a 1)).symm)
  let R := Matrix I I ℂ
  let e : M ≃+* R := ι.mapMatrix
  let φ : H →* Rˣ := (Units.map e.toRingHom.toMonoidHom).comp H.subtype
  have hi : Function.Injective φ :=
    (Units.map_injective (f := e.toRingHom.toMonoidHom) e.injective).comp Subtype.val_injective
  have hc : ContinuousOn (fun g => (φ (a g)).val) geom := by
    apply continuousOn_iff_continuous_restrict.mpr
    exact continuous_matrix (fun i j => continuousOn_iff_continuous_restrict.mp (cont i j))
  let O' := {x : R | ‖x - 1‖ < (1/2 : ℝ)}
  have hopen : IsOpen O' := isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  have hmem : (φ (a 1)).val ∈ O' := by
    rw [hone, map_one]
    change ‖(1 : R) - 1‖ < (1/2 : ℝ)
    norm_num
  obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((hc 1 (show (1 : Γ) ∈ geom from T.one_mem)).preimage_mem_nhdsWithin (hopen.mem_nhds hmem))
  obtain ⟨L, hL, hinc⟩ := (krullTopology_mem_nhds_one_iff F B U).mp hU
  let J := (L.fixingSubgroup ⊓ τ.ker) ⊓ T
  let b : J →* H := {
    toFun := fun g => a g.val
    map_one' := hone
    map_mul' := fun g h => mul _ g.property.2 g.property.1.2 _ h.property.2 }
  obtain ⟨_,_,small⟩ := Conjectures.LanglandsBridges.DanusComplexSmallSubgroups
    (Rˣ) R (Units.coeHom R) Units.continuous_val Units.val_injective
  have hb : (φ.comp b).range = ⊥ := small _ (by
    rintro _ ⟨g,rfl⟩
    exact hsub ⟨hinc g.property.1.1, g.property.2⟩)
  refine ⟨L.fixingSubgroup ⊓ τ.ker, L.fixingSubgroup_isOpen.inter hτ, inf_le_right, ?_⟩
  intro g hg ht
  apply hi
  rw [map_one]
  have hm : φ (a g) ∈ (φ.comp b).range := ⟨⟨g,hg,ht⟩,rfl⟩
  rw [hb] at hm
  exact hm

end AC
