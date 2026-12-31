import Mathlib
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.TracePairing
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Grading
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Decomposition
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Semisimple

namespace AscGlue
open TupleDer
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n m : ℕ}
local instance : LieRing (M k n) := LieRing.ofAssociativeRing

theorem projector (H : Subgroup (M k n)ˣ)
    (nd : ∀ X ∈ lie H, (∀ Y ∈ lie H, Matrix.trace (X*Y)=0) → X = 0)
    (W : Submodule k (Fin n → k)) (sw : ∀ g : H, ∀ x ∈ W, g.val.val.mulVec x ∈ W) :
    ∃ P : M k n, (∀ x, P.mulVec x ∈ W) ∧ (∀ x ∈ W, P.mulVec x = x) ∧
      ∀ X ∈ lie H, X * P = P * X := by
  let e : M k n ≃ₐ[k] Module.End k (Fin n → k) := Matrix.toLinAlgEquiv'
  let L := (lie H).toSubmodule.map e.toLinearMap
  have hL : LieWeyl.Bracketed L := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact ⟨a*b-b*a,(lie H).lie_mem ha hb,by simp⟩
  have ht : LieWeyl.Test L := by
    rintro _ ⟨a,ha,rfl⟩ h
    have eq : a = 0 := by
      apply nd a ha
      intro b hb
      rw [← Matrix.trace_toLin'_eq,Matrix.toLin'_mul]
      exact h (e b) ⟨b,hb,rfl⟩
    rw [eq,map_zero]
  have wt : LieWeyl.Weights L := by
    rintro _ ⟨a,ha,rfl⟩ w
    obtain ⟨b,hb,h⟩ := TupleDer.closedWeights H a ha w
    exact ⟨e b,⟨b,hb,rfl⟩,h⟩
  have st : ∀ x ∈ L, ∀ v ∈ W, x v ∈ W := by
    rintro _ ⟨a,ha,rfl⟩
    exact AscOrbit.stable_lie H W sw _ ha
  obtain ⟨P,mem,pr,c⟩ := LieWeyl.projector L hL ht wt W st
  refine ⟨LinearMap.toMatrix' P,?_,?_,?_⟩
  · simpa only [LinearMap.toMatrix'_mulVec] using mem
  · simpa only [LinearMap.toMatrix'_mulVec] using pr
  · intro X hx
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix']
    exact c (e X) ⟨X,hx,rfl⟩

omit [CharZero k] [IsAlgClosed k] in
theorem stable (A : Fin m → M k n) (W : Submodule k (Fin n → k))
    (sw : ∀ i, ∀ x ∈ W, (A i).mulVec x ∈ W) (B : M k n)
    (hb : B ∈ Algebra.adjoin k (Set.range A)) : ∀ x ∈ W, B.mulVec x ∈ W := by
  induction hb using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    exact sw i
  | algebraMap c =>
    intro x hx
    rw [Algebra.algebraMap_eq_smul_one,Matrix.smul_mulVec,Matrix.one_mulVec]
    exact W.smul_mem c hx
  | add a b _ _ ha hb =>
    intro x hx
    rw [Matrix.add_mulVec]
    exact W.add_mem (ha _ hx) (hb _ hx)
  | mul a b _ _ ha hb =>
    intro x hx
    rw [← Matrix.mulVec_mulVec]
    exact ha _ (hb _ hx)

theorem ascent : (by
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
    closedOrb H → closedOrb ⊤) := by
  intro k _ _ _ n m M H val hc hr A conj ev cl closedOrb ha B hb
  let a : Fin m → M := fun i => (A i).val.val
  obtain ⟨Γ,sub,closed,mem,tan⟩ := AscGamma.gamma H hc (Algebra.adjoin k (Set.range a))
  have io (i : Fin m) : (A i).val ∈ Γ :=
    (mem _).mpr ⟨(A i).property,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have nd := LieGrad.descend H A ha (TupleDer.trace_nd H hc hr) Γ sub io tan
  have split (W : Submodule k (Fin n → k)) (sw : ∀ i, ∀ x ∈ W, (a i).mulVec x ∈ W) :
      ∃ U : Submodule k (Fin n → k), (∀ i, ∀ x ∈ U, (a i).mulVec x ∈ U) ∧ IsCompl W U := by
    have sg : ∀ g : Γ, ∀ x ∈ W, g.val.val.mulVec x ∈ W :=
      fun g => stable a W sw _ ((mem _).mp g.property).2
    obtain ⟨U,su,co⟩ := AscOrbit.complement Γ closed W sg (projector Γ nd W sg)
    exact ⟨U,fun i => su ⟨(A i).val,io i⟩,co⟩
  obtain ⟨g,hg⟩ := SemTrace.closed_of_split k n m a split B
    (fun f hf => hb f (fun u => hf u.val))
  exact ⟨⟨g,Subgroup.mem_top _⟩,hg⟩

end AscGlue
