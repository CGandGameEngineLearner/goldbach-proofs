import Lib.Shimura.WeakNeron.TorsionPolarization.ConstantSectionPowers
import Lib.Shimura.WeakNeron.TorsionPolarization.TwistedSectionMatrix
import Lib.Shimura.WeakNeron.TorsionPolarization.TwistGeneration
import Lib.Shimura.WeakNeron.TorsionPolarization.ChowCube

/-! # Section matrices on the marked constant projective family -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
namespace New.WeakNeron.TorsionPolarization
open CubePerf

variable {X Y : Scheme.{0}} {κ ι : Type} {R : Type} [CommRing R]

private def relabel (L : LineBundle X ι) (e : κ ≃ ι) : LineBundle X κ where
  opens j := L.opens (e j)
  transition i j := L.transition (e i) (e j)
  cover := e.iSup_comp.trans L.cover
  regular i j := L.regular (e i) (e j)
  transition_self i := L.transition_self (e i)
  transition_trans i j l := L.transition_trans (e i) (e j) (e l)

private theorem relabel_unit (L : LineBundle X ι) (e : κ ≃ ι) (i j : κ) :
    (transUnit (relabel L e) i j).val = (transUnit L (e i) (e j)).val := by
  refine eq_of_ofSection_eq fun A t ht ↦ ?_
  exact (ofSection_transUnit _ _ _ ht).trans (ofSection_transUnit L (e i) (e j) ht).symm

private def relabelSec (L : LineBundle X ι) (e : κ ≃ ι) (s : Sec L) : Sec (relabel L e) where
  f i := s.f (e i)
  compat i j := by rw [relabel_unit]; exact s.compat _ _

private theorem exists_relabelSec (L : LineBundle X ι) (e : κ ≃ ι) (s : Sec (relabel L e)) :
    ∃ t : Sec L, ∀ i, t.f (e i) = s.f i := by
  let z := Equiv.piCongrLeft (fun i ↦ Γ(X,L.opens i)) e s.f
  have hz (i : κ) : z (e i) = s.f i := Equiv.piCongrLeft_apply_apply (fun i ↦ Γ(X,L.opens i)) e s.f i
  refine ⟨⟨z,?_⟩,hz⟩
  intro i j
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  rw [hz,hz,← relabel_unit L e]
  exact s.compat a b

private def relabelBasis {f : X ⟶ Spec (.of R)} {L : LineBundle X ι}
    (B : UniversalSectionBasis f L) (e : κ ≃ ι) : UniversalSectionBasis f (relabel L e) where
  rank := B.rank
  basisSection i := relabelSec L e (B.basisSection i)
  coord := by
    intro A _ g Z π f' h s
    obtain ⟨t,ht⟩ := exists_relabelSec (L.pull π) e s
    obtain ⟨c,hc,hu⟩ := B.coord g h t
    exact ⟨c,fun j ↦ (ht j).symm.trans (hc (e j)),fun c' hc' ↦ hu c' (fun i ↦ by
      obtain ⟨j,rfl⟩ := e.surjective i
      exact (ht j).trans (hc' j))⟩

private def flattenTuple (m n : ℕ) (ι : Type) : (Fin m → Fin n → ι) ≃ (Fin (m*n) → ι) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl ι))

private theorem flatTuple_apply {m n : ℕ} (a : Fin m → Fin n → ι) (ij : Fin m × Fin n) :
    flattenTuple m n ι a (finProdFinEquiv ij) = a ij.1 ij.2 := by
  simp [flattenTuple, Function.uncurry]

private theorem nestedPower_eq (L : LineBundle X ι) (m n : ℕ) :
    (L.pow n).pow m = relabel (L.pow (m*n)) (flattenTuple m n ι) := by
  apply LineBundle.ext
  · funext a
    change (⨅ i, ⨅ j, L.opens (a i j)) = ⨅ d, L.opens (flattenTuple m n ι a d)
    rw [← finProdFinEquiv.iInf_comp (g := fun d ↦ L.opens (flattenTuple m n ι a d))]
    simp only [flatTuple_apply, iInf_prod]
  · funext a b
    change (∏ i, ∏ j, L.transition (a i j) (b i j)) =
      ∏ d, L.transition (flattenTuple m n ι a d) (flattenTuple m n ι b d)
    rw [← finProdFinEquiv.prod_comp
      (fun d ↦ L.transition (flattenTuple m n ι a d) (flattenTuple m n ι b d))]
    simp only [flatTuple_apply, Fintype.prod_prod_type]

/-- The basis in total degree `m*n` supplies the basis in the iterated Veronese charts. -/
def UniversalSectionBasis.nestedPower {f : X ⟶ Spec (.of R)} {L : LineBundle X ι} {m n : ℕ}
    (B : UniversalSectionBasis f (L.pow (m*n))) : UniversalSectionBasis f ((L.pow n).pow m) :=
  (nestedPower_eq L m n).symm ▸ relabelBasis B (flattenTuple m n ι)

/-- Transport the power basis to the actual powers of the marked pullback line. -/
def UniversalSectionBasis.pullPower {k : Type} [CommRing k] {f₀ : X ⟶ Spec (.of k)}
    {g : k →+* R} {p : Y ⟶ X} {f : Y ⟶ Spec (.of R)} (h : IsPullback p f f₀ (specMap g))
    {L : LineBundle X ι} {n : ℕ} (B : UniversalSectionBasis f₀ (L.pow n)) :
    UniversalSectionBasis f ((L.pull p).pow n) :=
  (show (L.pow n).pull p = (L.pull p).pow n from LineBundle.pull_pi ..) ▸ B.pull h

private theorem integral_constantFamily {k : Type} [Field k] [IsAlgClosed k] [IsDomain R]
    [Algebra k R] [Algebra.Smooth k R] {f₀ : X ⟶ Spec (.of k)} [IsIntegral X] [IsProper f₀]
    {p : Y ⟶ X} {f : Y ⟶ Spec (.of R)} (h : IsPullback p f f₀ (specMap (algebraMap k R))) :
    IsIntegral Y := by
  let g := specMap (algebraMap k R)
  have : Smooth g := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  have : Smooth p := MorphismProperty.of_isPullback (P := @Smooth) h.flip ‹Smooth g›
  have : GeometricallyIntegral p := MorphismProperty.of_isPullback (P := @GeometricallyIntegral) h.flip
    (geometricallyIntegral_of_algClosed g)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f₀
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian p

/-- Take a single twist degree large enough for both generating families and for
the basis in its degree and in three times its degree. -/
private theorem exists_common_twist {k : Type} [Field k] [IsAlgClosed k] [IsDomain R]
    [Algebra k R] [Algebra.Smooth k R] {f₀ : X ⟶ Spec (.of k)} [IsIntegral X]
    {p : Y ⟶ X} {f : Y ⟶ Spec (.of R)} (h : IsPullback p f f₀ (specMap (algebraMap k R)))
    [Finite κ] {H : LineBundle X κ} (hH : H.IsProjEmbedding f₀)
    (M : LineBundle Y ι) :
    ∃ (n r t : ℕ) (d : Fin r → Sec (M.inv.mul ((H.pull p).pow n)))
      (e : Fin t → Sec (M.mul ((H.pull p).pow n))),
      (∀ x : Y, ∃ i a, x ∈ Y.basicOpen ((d i).f a)) ∧
      (∀ x : Y, ∃ i a, x ∈ Y.basicOpen ((e i).f a)) ∧
      Nonempty (UniversalSectionBasis f ((H.pull p).pow n)) ∧
      Nonempty (UniversalSectionBasis f (((H.pull p).pow n).pow 3)) := by
  classical
  have : IsProper f₀ := hH.isProper
  have : IsIntegral Y := integral_constantFamily h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_universalSectionBasis_pow hH)
  obtain ⟨n,hn,⟨r,d,hd⟩,t,e,he⟩ := ((eventually_ge_atTop N).and
    ((eventually_twist_generated (hH.of_isPullback h) M.inv).and
      (eventually_twist_generated (hH.of_isPullback h) M))).exists
  exact ⟨n,r,t,d,e,hd,he,(hN n hn).map (UniversalSectionBasis.pullPower h),
    (hN (3*n) (by omega)).map (fun B ↦ (B.pullPower h).nestedPower)⟩

/-- On the marked constant projective family, a single matrix computes the sections
of any line bundle over every further affine base change. -/
theorem constantProjectiveSectionMatrix : ConstantProjectiveSectionMatrix := by
  intro k _ _ R _ _ _ _ _ X _ f₀ emb Y p f h ι M
  obtain ⟨hH⟩ := emb
  obtain ⟨n,r,t,d,e,hd,he,⟨b₁⟩,⟨b₃⟩⟩ := exists_common_twist h hH M
  exact ⟨Reconstruction.sectionMatrix_of_twisted_generators f M _ d e hd he b₁ b₃⟩

/-- The prime-to-characteristic torsion bound on the actual proper abelian quotient. -/
theorem abelianTorsionDegree : ProperTorsion.AbelianTorsionDegree :=
  abelianTorsionDegree_of_constantProjectiveSectionMatrix constantProjectiveSectionMatrix

end New.WeakNeron.TorsionPolarization
