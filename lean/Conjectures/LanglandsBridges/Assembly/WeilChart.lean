import Conjectures.LanglandsBridges.Assembly.Detect
import Conjectures.LanglandsBridges.V2SatakeLiftIndependence
namespace V1Assembly
open Conjectures.LanglandsBridges
#print axioms V2SatakeLiftIndependence
structure WeilMap (D H L : Type) [Group D] [Group H] [Group L] where
  α : L →* MulAut D
  β : L →* MulAut H
  r : SemidirectProduct D L α →* SemidirectProduct H L β
  preserves : ∀ x, (r x).right = x.right

variable {D H L : Type} [Group D] [Group H] [Group L] (R : WeilMap D H L)

def WeilMap.dual : D →* H where
  toFun x := (R.r ⟨x,1⟩).left
  map_one' := by change (R.r 1).left = _; rw [map_one]; rfl
  map_mul' x y := by
    have e : (⟨x*y,1⟩ : SemidirectProduct D L R.α) = ⟨x,1⟩ * ⟨y,1⟩ := by ext <;> simp
    rw [e,map_mul]; simp [R.preserves]

theorem WeilMap.factor (x : D) (w : L) :
    (R.r ⟨x,w⟩).left = R.dual x * (R.r ⟨1,w⟩).left := by
  have e : (⟨x,w⟩ : SemidirectProduct D L R.α) = ⟨x,1⟩ * ⟨1,w⟩ := by ext <;> simp
  rw [e,map_mul]; simp [R.preserves,WeilMap.dual]

theorem WeilMap.equivariance (w : L) (x : D) :
    R.dual (R.α w x) * (R.r ⟨1,w⟩).left = (R.r ⟨1,w⟩).left * R.β w (R.dual x) := by
  have e : (⟨R.α w x,w⟩ : SemidirectProduct D L R.α) = ⟨1,w⟩ * ⟨x,1⟩ := by ext <;> simp
  rw [← R.factor,e,map_mul]; simp [R.preserves,WeilMap.dual]

structure UnramifiedChart (G Λ W : Type) [AddCommGroup Λ] [Group W] [Fintype W] where
  inertia : Subgroup L
  fr : L
  srcUnram : inertia ≤ R.α.ker
  tgtUnram : inertia ≤ R.β.ker
  mapUnram : ∀ i ∈ inertia, (R.r ⟨1,i⟩).left = 1
  source : D
  σ : W →* MulAut (Multiplicative Λ)
  poly : G → MonoidAlgebra ℂ (Multiplicative Λ)
  ht : Multiplicative Λ → ℕ
  stable : ∀ w m, ht (σ w m) = ht m
  inv : ∀ j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (poly j) = poly j
  tri : ∀ m, ∃ j, (poly j).coeff m ≠ 0 ∧ ∀ x, (poly j).coeff x ≠ 0 →
        ht x < ht m ∨ ∃ w, x = σ w m
  torus : (Multiplicative Λ →* ℂˣ) → H
  weyl : ∀ s t, (∃ w, ∀ m, s m = t (σ w m)) → Twisted (R.β fr) (torus s) (torus t)
  z : Multiplicative Λ →* ℂˣ
  levi : Twisted (R.β fr) (torus z) (R.r ⟨source,fr⟩).left


namespace UnramifiedChart
variable {G Λ W : Type} [AddCommGroup Λ] [Group W] [Fintype W]
variable {R} (B : UnramifiedChart R G Λ W)

def chart : SatakeChart G Λ W D H R.dual where
  frob := R.α B.fr
  phi := R.β B.fr
  twist := (R.r ⟨1,B.fr⟩).left
  compat := R.equivariance B.fr
  source := B.source
  σ := B.σ
  poly := B.poly
  ht := B.ht
  stable := B.stable
  inv := B.inv
  tri := B.tri
  torus := B.torus
  weyl := B.weyl
  z := B.z
  levi := by rw [← R.factor]; exact B.levi

theorem anyLift {t : Multiplicative Λ →* ℂˣ}
    (ht : ∃ w, ∀ m, t m = B.z (B.σ w m))
    (u : L) (hu : B.fr⁻¹ * u ∈ B.inertia)
    (s : D) (hs : Twisted (R.α u) B.source s) :
    Twisted (R.β u) (B.torus t) (R.r ⟨s,u⟩).left := by
  obtain ⟨ha,hb,he,_⟩ := V2SatakeLiftIndependence D H L R.α R.β R.r B.inertia
    R.preserves B.srcUnram B.tgtUnram B.mapUnram B.fr u hu
  rw [ha] at hs
  rw [hb,he,R.factor]
  exact B.chart.twistedTransfer ht s hs
#print axioms anyLift
end UnramifiedChart
end V1Assembly
