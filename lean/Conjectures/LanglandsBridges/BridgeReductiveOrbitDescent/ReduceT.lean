import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.Orbits
import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.TraceND
import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.CutTan
import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.Germ

noncomputable section
namespace ODesc
open MvPolynomial
variable {k σ τ : Type} [Field k] {n m : ℕ}

private theorem allPts (H : Subgroup (Mat k n)ˣ) (A : Fin m → Mat k n)
    (ha : ∀ i, mat (A i) ∈ pts H) (x : TX n m → k) (hx : x ∈ orb H A) (i : Fin m) :
    (fun j => x (i,j)) ∈ pts H := by
  obtain ⟨g,rfl⟩ := hx
  obtain ⟨u,hu⟩ := ha i
  have e : A i = u.val.val := by
    ext a b
    exact (congrFun hu (a,b)).symm
  refine ⟨g*u*g⁻¹, ?_⟩
  funext j
  change _ = (g.val.val * A i * _) j.1 j.2
  rw [e]
  rfl

theorem reduceT {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ)
    (hc : ∀ g : (Mat k n)ˣ, Zcl (pts H) (mat g.val) → g ∈ H)
    (hr : ∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥)
    (A : Fin m → H) (g : (Mat k n)ˣ) :
    let a := fun i => (A i).val.val
    let B := conjT g a
    Zcl (orb H a) (tup B) →
    ∀ v, Tang (orb H a ∪ orb H B) (tup B) v →
    ∃ Y ∈ alg H, ∀ i : TX n m, v i = (Y * B i.1 - B i.1 * Y) i.2.1 i.2.2 := by
  intro a B h v hv
  have ha (i : Fin m) : mat (a i) ∈ pts H := ⟨A i,rfl⟩
  let w (i : Fin m) : IX n → MvPolynomial (TX n m) k := fun j => X (i,j)
  have hw (C : Fin m → Mat k n) (i : Fin m) :
      (fun j => eval (tup C) (w i j)) = mat (C i) := by
    funext j
    simp [w,tup,mat]
  have hb (i : Fin m) : mat (B i) ∈ pts H := by
    have hcl : Zcl (pts H) (mat (B i)) := by
      rw [← hw]
      apply cz (w i) _ h
      intro x hx
      simpa [w] using allPts H a ha x hx i
    let u := g * (A i).val * g⁻¹
    exact ⟨⟨u, hc u hcl⟩,rfl⟩
  apply cutTan H (traceND H hc hr) B hb v
  · intro p hp
    apply hv
    rintro _ (⟨u,rfl⟩|⟨u,rfl⟩)
    · apply hp
      refine ⟨⟨u.val * g⁻¹,Subgroup.mem_top _⟩,?_⟩
      change tup (conjT (u.val * g⁻¹) (conjT g a)) = _
      rw [actMult, inv_mul_cancel_right]
    · exact hp _ ⟨⟨u.val,Subgroup.mem_top _⟩,rfl⟩
  · intro i
    have he : (fun j => pd (w i j) (tup B) v) = (fun j => v (i,j)) := by
      funext j
      exact pd_X _ _ _
    rw [← hw, ← he]
    apply trans (w i) _ hv
    rintro x (hx|hx)
    · simpa [w] using allPts H a ha x hx i
    · simpa [w] using allPts H B hb x hx i

end ODesc
