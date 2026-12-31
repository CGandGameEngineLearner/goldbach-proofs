import Mathlib
import Conjectures.LanglandsBridges.BridgeReductiveOrbitAscent
import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent
import Conjectures.LanglandsBridges.BridgeComponentOrbitClosed
import Conjectures.LanglandsBridges.BridgeSemisimpleWordTrace
import Conjectures.LanglandsBridges.BridgeClosedTupleComplement

set_option maxHeartbeats 2800000 in
theorem Conjectures.LanglandsBridges.BridgeAssembleComponentCriterion : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ H : Subgroup Mˣ,
    let val := fun (g : Mˣ) (p : MvPolynomial (Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => g.val t.1 t.2) p
    (∀ g : Mˣ, (∀ p, (∀ h : H, val h.val p = 0) → val g p = 0) → g ∈ H) →
    (∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥) →
    ∀ A : Fin m → H,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * (A i).val.val * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    let cl := fun (K : Subgroup Mˣ) (B : Fin m → M) =>
      ∀ f, (∀ g : K, ev (conj g.val) f = 0) → ev B f = 0
    let closedOrb := fun K : Subgroup Mˣ => ∀ B, cl K B → ∃ g : K, conj g.val = B
    ∀ K : Subgroup Mˣ, K ≤ H → (K.subgroupOf H).Normal →
      (K.subgroupOf H).FiniteIndex →
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
    (closedOrb K ↔ closedOrb ⊤) ∧
    (closedOrb ⊤ ↔
    (let R := Algebra.adjoin k (Set.range (fun i => (A i).val.val))
    ∀ x ∈ R, (∀ y ∈ R, Matrix.trace (x * y) = 0) → x = 0))) := by
  classical
  intro k _ _ _ n m M H val hc hr A conj ev cl co K hle hn hi hkc
  let a : Fin m → M := fun i => (A i).val.val
  let R := Algebra.adjoin k (Set.range a)
  refine ⟨(Conjectures.LanglandsBridges.BridgeComponentOrbitClosed k n m H hc A
    K hle hn hi hkc).trans ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Conjectures.LanglandsBridges.BridgeReductiveOrbitAscent k n m H hc hr A
  · exact Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent k n m H hc hr A
  · intro ht
    apply Conjectures.LanglandsBridges.BridgeSemisimpleWordTrace k n R
    intro W hw
    have h : ∀ B : Fin m → M, (∀ f, (∀ g : Mˣ, ev (conj g) f = 0) → ev B f = 0) →
        ∃ g : Mˣ, conj g = B := by
      intro B hb
      obtain ⟨g,hg⟩ := ht B (fun f hf => hb f fun g => hf ⟨g,Subgroup.mem_top _⟩)
      exact ⟨g.val,hg⟩
    obtain ⟨U,hu,he⟩ := Conjectures.LanglandsBridges.BridgeClosedTupleComplement k n m a h
      W (fun i => hw (a i) (Algebra.subset_adjoin (Set.mem_range_self i)))
    exact ⟨U,AscGlue.stable a U hu,he⟩
  · intro hnd B hb
    have hartinian : IsArtinianRing R := IsArtinianRing.of_finite k R
    have hsemisimple : IsSemisimpleRing R := by
      apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
      apply eq_bot_iff.mpr
      intro x hx
      apply Ideal.mem_bot.mpr
      apply Subtype.ext
      apply hnd x.val x.property
      intro y hy
      let b : R := ⟨y,hy⟩
      have hnil : IsNilpotent (b*x) := by
        obtain ⟨d,hd⟩ := IsArtinianRing.isNilpotent_jacobson R
        have hpow := Ideal.pow_mem_pow ((Ring.jacobson R).mul_mem_left b hx) d
        rw [hd] at hpow
        exact ⟨d,Ideal.mem_bot.mp hpow⟩
      rw [Matrix.trace_mul_comm]
      exact isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent
        (hnil.map R.val))
    let V := Fin n → k
    let ρ : R →ₐ[k] Module.End k V :=
      (Matrix.toLinAlgEquiv' : M ≃ₐ[k] Module.End k V).toAlgHom.comp R.val
    let rvModule : Module R V := Module.compHom V ρ.toRingHom
    have rtower : IsScalarTower k R V := IsScalarTower.of_algebraMap_smul (by
      intro c x
      change ρ (algebraMap k R c) x = c • x
      rw [ρ.commutes]
      rfl)
    have hsplit (W : Submodule k V) (hw : ∀ i, ∀ x ∈ W, (a i).mulVec x ∈ W) :
        ∃ U : Submodule k V, (∀ i, ∀ x ∈ U, (a i).mulVec x ∈ U) ∧ IsCompl W U := by
      let T : Submodule R V := Submodule.ofLinearComb (W : Set V) ⟨0,W.zero_mem⟩ (by
        intro x hx y hy b c
        exact W.add_mem (AscGlue.stable a W hw b.val b.property x hx)
          (AscGlue.stable a W hw c.val c.property y hy))
      obtain ⟨U,hU⟩ := exists_isCompl T
      let U' : Submodule k V := @Submodule.restrictScalars k R V _ _ _ _ rvModule _ rtower U
      refine ⟨U',fun i x hx => U.smul_mem
        (⟨a i,Algebra.subset_adjoin (Set.mem_range_self i)⟩ : R) hx, ?_⟩
      rw [isCompl_iff,disjoint_iff,codisjoint_iff]
      constructor
      · apply eq_bot_iff.mpr
        intro x hx
        have ht : x ∈ T ⊓ U := hx
        rw [hU.inf_eq_bot] at ht
        exact ht
      · apply top_unique
        intro x _
        have ht : x ∈ T ⊔ U := by rw [hU.sup_eq_top]; exact Submodule.mem_top
        obtain ⟨b,hb,c,hc,e⟩ := Submodule.mem_sup.mp ht
        exact Submodule.mem_sup.mpr ⟨b,hb,c,hc,e⟩
    obtain ⟨g,hg⟩ := SemTrace.closed_of_split k n m a hsplit B (by
      intro f hf
      exact hb f (fun u => hf u.val))
    exact ⟨⟨g,Subgroup.mem_top _⟩,hg⟩
