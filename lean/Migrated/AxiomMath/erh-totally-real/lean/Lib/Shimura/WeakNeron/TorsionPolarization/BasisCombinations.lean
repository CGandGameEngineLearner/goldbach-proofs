import Lib.Shimura.WeakNeron.TorsionPolarization.ConstantSections
import Lib.Shimura.WeakNeron.TorsionPolarization.SectionReconstruction

/-! # Evaluating coordinates in a universal basis of sections -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace New.WeakNeron.TorsionPolarization.Reconstruction
open CubePerf

variable {Y Z : Scheme.{0}} {κ : Type} {R S : Type} [CommRing R] [CommRing S]
    {M : LineBundle Y κ} (f : Y ⟶ Spec (.of R))

/-- The section specified by actual scalar coefficients in a finite family. -/
def combine {n : ℕ} (u : Fin n → Sec M) (x : Fin n → R) : Sec M where
  f i := ∑ v, cst f (M.opens i) (x v) * (u v).f i
  compat i j := by
    simp only [map_sum,map_mul,rs_cst,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [(u v).compat i j]
    ring

theorem coord_combine {n : ℕ} (u : Fin n → Sec M) (x : Fin n → R) (j : κ) {U : Y.Opens}
    (hj : U ≤ M.opens j) : coord (combine f u x) j hj = ∑ w, cst f U (x w) * coord (u w) j hj := by
  simp only [coord,combine,map_sum,map_mul,rs_cst]

theorem ext_sec {s t : Sec M} (h : ∀ i, s.f i = t.f i) : s = t := by
  have h' : s.f = t.f := funext h
  cases s
  cases t
  congr

variable {f} (basis : UniversalSectionBasis f M)
    {g : R →+* S} {π : Z ⟶ Y} {f' : Z ⟶ Spec (.of S)}
    (h : IsPullback π f' f (specMap g))

/-- Universality identifies coefficient vectors with all geometric sections after base change. -/
def basisEquiv : (Fin basis.rank → S) ≃ Sec (M.pull π) :=
  Equiv.ofBijective (combine f' (fun v ↦ pullSheafSection π (basis.basisSection v))) (by
    constructor
    · intro x y e
      have q := basis.coord g h (combine f' (fun v ↦ pullSheafSection π (basis.basisSection v)) x)
      exact q.unique (fun _ ↦ rfl) (fun i ↦ congrArg (fun s ↦ s.f i) e)
    · intro s
      obtain ⟨x,hx,-⟩ := basis.coord g h s
      exact ⟨x,ext_sec fun i ↦ (hx i).symm⟩)

theorem basisEquiv_apply (x : Fin basis.rank → S) :
    basisEquiv basis h x = combine f' (fun v ↦ pullSheafSection π (basis.basisSection v)) x := rfl

theorem base_coefficients (s : Sec M) : ∃ c : Fin basis.rank → R,
    ∀ i, s.f i = ∑ v, cst f (M.opens i) (c v) * (basis.basisSection v).f i := by
  have hh : IsPullback (𝟙 Y) f f (specMap (RingHom.id R)) := by
    simpa [specMap] using IsPullback.id_horiz f
  obtain ⟨c,hc,-⟩ := basis.coord (RingHom.id R) hh (pullSheafSection (𝟙 Y) s)
  refine ⟨c, fun i ↦ ?_⟩
  have eqc := hc i
  simp only [pullSheafSection,Scheme.Hom.id_app] at eqc
  exact eqc

include h in
theorem pull_linear_combination {n : ℕ} {u : Fin n → Sec M} {s : Sec M} {c : Fin n → R}
    (hs : ∀ i, s.f i = ∑ v, cst f (M.opens i) (c v) * (u v).f i) :
    pullSheafSection π s = combine f' (fun v ↦ pullSheafSection π (u v)) (fun v ↦ g (c v)) := by
  apply ext_sec
  intro i
  change (π.app (M.opens i)).hom (s.f i) = _
  rw [hs i,map_sum]
  exact Finset.sum_congr rfl fun v _ ↦ ((π.app (M.opens i)).hom.map_mul _ _).trans
    (congrArg (· * _) (app_cst h.w (M.opens i) (c v)))

/-- Summing scalar multiples of already expanded sections amounts to matrix multiplication. -/
theorem combine_combine {n m : ℕ} (u : Fin m → Sec M) (c : Fin n → Fin m → R) (x : Fin n → R) :
    combine f (fun i ↦ combine f u (c i)) x = combine f u (fun v ↦ ∑ i, x i * c i v) := by
  apply ext_sec
  intro j
  simp only [combine,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

end New.WeakNeron.TorsionPolarization.Reconstruction
