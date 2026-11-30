import Lib.Shimura.WeakNeron.TorsionPolarization.GeneratorCancellation
import Lib.Shimura.WeakNeron.TorsionPolarization.SectionEquations

/-! # The geometric sections represented by a matrix kernel -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace New.WeakNeron.TorsionPolarization.Reconstruction
open CubePerf SectionEquations

variable {Y Z : Scheme.{0}} {η ι : Type} {M : LineBundle Z η} {B : LineBundle Y ι}
    {R S : Type} [CommRing R] [CommRing S] {f : Y ⟶ Spec (.of R)} {f' : Z ⟶ Spec (.of S)}
    {π : Z ⟶ Y} {g : R →+* S} {r : ℕ}
    (b : UniversalSectionBasis f B) (h : IsPullback π f' f (specMap g))
    (d : Fin r → Sec (M.inv.mul (B.pull π)))

/-- Convert the block of coefficients at each generator to a section on the marked base change. -/
def blockSections (x : Fin (r * b.rank) → S) : Fin r → Sec (B.pull π) :=
  fun i ↦ basisEquiv b h (fun w ↦ x (col r b.rank (i,w)))

theorem blockSections_bijective :
    Function.Bijective (blockSections (r := r) b h) := by
  constructor
  · intro x y hxy
    funext w
    obtain ⟨⟨i,v⟩,rfl⟩ := (col r b.rank).surjective w
    exact congrFun ((basisEquiv b h).injective (congrFun hxy i)) v
  · intro z
    let x (w : Fin (r * b.rank)) := (basisEquiv b h).symm (z ((col r b.rank).symm w).1) ((col r b.rank).symm w).2
    refine ⟨x,funext fun i ↦ ?_⟩
    apply (basisEquiv b h).symm.injective
    simp [blockSections,x]

/-- For any equations defining exactly the compatible tuples, the chart quotient
constructs the equivalence with actual geometric sections, together with the coordinate identities. -/
theorem exists_kernel_equiv (hd : Generates d) (P : (Fin (r * b.rank) → S) → Prop)
    (hP : ∀ x, P x ↔ Compatible d (blockSections b h x)) :
    ∃ E : {x // P x} ≃ Sec M, ∀ x, Represents d (blockSections b h x.1) (E x) := by
  choose S hs using fun x : {x // P x} ↦ exists_represented d _ hd ((hP x.1).1 x.2)
  have bij := blockSections_bijective (r := r) b h
  refine ⟨Equiv.ofBijective S ⟨?_,?_⟩,hs⟩
  · intro x y e
    have hx := hs x
    rw [e] at hx
    exact Subtype.ext (bij.1 (Represents.tuple_unique d _ hx (hs y)))
  · intro s
    obtain ⟨z,hz⟩ := exists_representation d s
    obtain ⟨x,rfl⟩ := bij.2 z
    let v : {x // P x} := ⟨x,(hP x).2 (hz.compatible d _)⟩
    exact ⟨v,Represents.unique d _ hd (hs v) hz⟩

end New.WeakNeron.TorsionPolarization.Reconstruction
