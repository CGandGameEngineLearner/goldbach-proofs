import InertiaComparison
import InertialOrder
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration Conjectures.GeneralizedRamanujan
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} {d : DualDegreeData k D η}
  {C : PinnedAction D}
  {v : Place F} {p : PlaceLift v} {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : PadicAlgCl ℓ ≃+* ℂ} {s : GlobalLabel F ℓ ι B} {t : TameSystem p ℓ}
  {Q : LocalWD p.frame (localDual B p)}


def IntrinsicInertia (d : DualDegreeData k D η) (C : PinnedAction D)
    (p : PlaceLift v) (s : GlobalLabel F ℓ ι B) (t : TameSystem p ℓ)
    (Q : LocalWD p.frame (localDual B p)) : Prop :=
  InertiaComparison d C p s t Q ∧
  (Finite (s.inertiaRep p).range ↔ Q.N = 0) ∧
  (∀ a, IsOfFinOrder (s.inertiaRep p a) ↔ a ∈ t.tame.ker ∨ Q.N = 0) ∧
  (Q.N ≠ 0 → ∀ t' : TameSystem p ℓ, t.tame.ker = t'.tame.ker)

theorem intrinsic_inertia (h : ∀ u : TameSystem p ℓ, FullDegreeAgreement d C p s u Q) :
    IntrinsicInertia d C p s t Q := by
  have hc := compare_inertia (h t)
  refine ⟨hc,?_,?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,hf⟩ := hc
    exact hf (KummerInertiaNonzero F v p ℓ t ι)
  · intro a
    obtain ⟨P,_,hp,_,_,hn,_,_⟩ := hc
    have hz : P.N = 0 ↔ Q.N = 0 := by
      rw [← hn,← map_zero (conjMap _), (conjugate_injective _).eq_iff,map_zero]
    rw [inertial_order hp,hz]
    simp [tameValue,MonoidHom.mem_ker]
  · intro hn u
    obtain ⟨P,g,hp,_,_,he,_,_⟩ := hc
    obtain ⟨R,⟨hr,_⟩,_⟩ := h u
    exact inertia_kernel_independent hp (fun hz => hn (by rw [← he,hz,map_zero])) hr

#print axioms inertial_order
#print axioms inertia_finite_exact
#print axioms inertial_order_intrinsic
#print axioms inertia_kernel_independent
#print axioms intrinsic_inertia
