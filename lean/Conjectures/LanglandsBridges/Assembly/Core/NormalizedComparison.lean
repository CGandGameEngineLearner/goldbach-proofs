import Conjectures.LanglandsBridges.Assembly.Core.LocalTransform
import Conjectures.LanglandsBridges.Assembly.Core.BorelCell

open LiuSynthesis LiuAssembly MeasureTheory
namespace LiuEisenstein
noncomputable section
attribute [local instance] LeviSection.grp
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
    [DecidableEq I] (v : I)
    {Γ M Q : Subgroup (Adeles G K)} {n : ℕ} {D : Chart n}
    {S : LeviSection D Γ M Q} (B : LocalLevi S (placeGroup G K v))
    {X : Type} [CommGroup X] (R : BorelData (K v) X) (t : X →* ℂˣ)

/-- Compatibility of the principal vector on G with a Levi spherical
vector. Only an identity on the parabolic and equality of the Levi
spherical characters are required. No G-Hecke comparison is assumed. -/
structure Restriction where
  ψ : S.L → ℂ
  unit : ψ 1 = 1
  right : ∀ u ∈ M.subgroupOf Q, ∀ l, ψ (l * S.proj u) = ψ l
  eig : ∀ a : Q, a.val ∈ placeGroup G K v →
    MeanEigen ((M.subgroupOf Q).map S.proj) ψ (S.proj a) (B.coeff a)
  restrict : ∀ u ∈ M.subgroupOf Q, ∀ a : Q, a.val ∈ placeGroup G K v →
    R.vector t (u.val v * a.val v) = B.factor a * ψ (S.proj u * S.proj a)

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [Fact (∀ i, IsOpen (K i : Set (G i)))]

set_option maxHeartbeats 2000000

theorem normalized_comparison (C : Restriction G K v B R t)
    (ho : IsOpen (M : Set (Adeles G K))) (hc : IsCompact (M : Set (Adeles G K)))
    (hQ : IsClosed (Q : Set (Adeles G K))) (hm : ∀ u ∈ M, u v ∈ K v)
    {a : G v} (ha : Small (K v) a) {k : ℕ} {b : Fin k → G v}
    (hb : Reps (K v) a k b) :
    atOne n (localPolynomial G K v B b) = BorelData.eval t (R.polynomial a ha) := by
  let U := M.subgroupOf Q
  have hopen : IsOpen (U : Set Q) := ho.preimage continuous_subtype_val
  have hcomp : IsCompact (U : Set Q) := hQ.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  have : CompactSpace U := isCompact_iff_compactSpace.mp hcomp
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let p (i : Fin k) := choiceAt G K v B (b i)
  have hp (i : Fin k) : (p i).val ∈ placeGroup G K v := B.pick_mem _ _
  have hr (i : Fin k) : ((p i).val v)⁻¹ * b i ∈ K v := by
    have h : (p i).val⁻¹ * RestrictedProduct.mulSingle K v (b i) ∈ M := B.picked _ _
    simpa using hm _ h
  have h (u : U) :
      ∑ i, B.factor (p i) * C.ψ (1 * S.proj u.val⁻¹ * S.proj (p i)) =
        BorelData.eval t (R.polynomial a ha) := by
    have hu : u.val⁻¹ ∈ M.subgroupOf Q := U.inv_mem u.property
    have hk : (u.val⁻¹).val v ∈ K v := hm (u.val⁻¹).val hu
    have hv : R.vector t ((u.val⁻¹).val v) = 1 := by
      simpa only [one_mul,R.vector_one] using R.vector_right t _ hk 1
    have e := R.action t a ha hb ((u.val⁻¹).val v)
    rw [hv,mul_one] at e
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro i _
    rw [one_mul,← C.restrict _ hu _ (hp i)]
    have h' := R.vector_right t _ (hr i) ((u.val⁻¹).val v * (p i).val v)
    rw [mul_assoc,mul_inv_cancel_left] at h'
    exact h'.symm
  have e := many_average U S.proj C.ψ hopen C.right Measure.haar p
    (fun i => B.factor (p i)) (fun i => B.coeff (p i)) (fun i => C.eig _ (hp i)) 1 _ h
  rw [C.unit,mul_one] at e
  exact (localPolynomial_one G K v B b).trans e.symm
end
end LiuEisenstein
#print axioms LiuEisenstein.normalized_comparison
