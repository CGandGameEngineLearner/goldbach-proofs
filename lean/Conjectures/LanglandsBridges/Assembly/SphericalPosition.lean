import Conjectures.LanglandsBridges.Assembly.SphericalModel
import Conjectures.LanglandsBridges.BridgeV1SphericalIntertwinerTriangularity
namespace V1Assembly
open LiuInput LiuJordan LiuAssembly LiuSynthesis Conjectures.LanglandsBridges
noncomputable section
set_option maxHeartbeats 4700000
variable {G X W : Type} [Group G] [CommGroup X] [Group W] {K : Subgroup G}

theorem SphericalSeed.satake (s : SphericalSeed K X)
    (σ : W →* MulAut X) (ht : X → ℕ) (stable : ∀ w x, ht (σ w x) = ht x)
    (data : s.Criteria σ ht) :
    (∀ j n p, Reps K j n p → ∀ x, (∑ a, s.f (x*p a)) = s.f x * s.poly j) ∧
    (∀ j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (s.poly j) = s.poly j) ∧
    (∀ j n p, Reps K j n p → ∀ x, (s.poly j).coeff x ≠ 0 ↔ ∃ a, s.l (s.b (p a)) = x) ∧
    (∀ m, ∃ j, (s.poly j).coeff m ≠ 0 ∧ ∀ x, (s.poly j).coeff x ≠ 0 →
      ht x < ht m ∨ ∃ w, x = σ w m) := by
  classical
  obtain ⟨I,F,ff,test,E,inj,L,ord,bound⟩ := data
  let c := fun j => partition K j (s.finite j)
  have h := fun j => sphericalReps K j (c j).reps
  obtain ⟨ev,inv,supp,tri⟩ := BridgeV1SphericalIntertwinerTriangularity G X W I F K s.B
    s.b s.l s.d σ ht test (fun j => (c j).n) (fun j => (c j).b) E inj s.dec s.unit s.pos
    (fun j => (h j).1) (fun j => (h j).2.1) (fun j => (h j).2.2) L stable ord bound
  refine ⟨?_,inv,?_,tri⟩
  · intro j n p hp x
    rw [sum_unique K (fun y => s.f (x*y)) (fun y k hk => by
      rw [← mul_assoc,s.right _ _ hk]) hp (c j).reps]
    exact ev j x
  · intro j n p hp x
    have eq (u v : G) (huv : u⁻¹*v ∈ K) : s.l (s.b v) = s.l (s.b u) := by
      have t := (s.unit ((s.b v)⁻¹ * s.b u) (by
        have hh := K.mul_mem (K.mul_mem (s.dec v) (K.inv_mem huv)) (K.inv_mem (s.dec u))
        simpa [mul_assoc] using hh)).1
      rwa [map_mul,map_inv,inv_mul_eq_one] at t
    rw [show (s.poly j).coeff x ≠ 0 ↔ ∃ a, s.l (s.b ((c j).b a)) = x from supp j x]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨i,hi⟩ := (hp.1 _).mp (((c j).reps.1 ((c j).b a)).mpr ⟨a,by simp⟩)
      exact ⟨i,(eq _ _ hi).symm.trans ha⟩
    · rintro ⟨i,hi⟩
      obtain ⟨a,ha⟩ := ((c j).reps.1 _).mp ((hp.1 (p i)).mpr ⟨i,by simp⟩)
      exact ⟨a,(eq _ _ ha).symm.trans hi⟩

def SphericalModel.position {H D : Type} [Group H] [Group D] {β : D →* MulAut H}
    {Y : Realization (ImageGroup β)} {M : Subgroup (ImageGroup β)} {P : StandardPosition M} {fr : D}
    {Λ : Type} [AddCommGroup Λ] [Fintype W] (A : SphericalModel Y M P fr K Λ W) :
    PositionModel Y M P fr G Λ W where
  σ := A.σ
  poly := A.seed.poly
  ht := A.ht
  stable := A.stable
  inv := (A.seed.satake A.σ A.ht A.stable A.criteria).2.1
  tri := (A.seed.satake A.σ A.ht A.stable A.criteria).2.2.2
  torus := A.torus
  weyl := A.weyl
  label := A.label
  classify := A.classify
#print axioms BridgeV1SphericalIntertwinerTriangularity
#print axioms SphericalSeed.satake
#print axioms SphericalModel.position
end
end V1Assembly
