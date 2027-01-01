import Conjectures.LanglandsBridges.Assembly.PlaceInvariant
import Conjectures.LanglandsBridges.WeilInertiaClosureTransport
import Conjectures.LanglandsBridges.WeilOpenQuotientComparison
open Conjectures.LanglandsBridges
noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
attribute [local instance] Subgroup.is_normal_topologicalClosure
def j : W k F →* G F := (MonoidHom.fst _ _).comp (W k F).subtype
theorem cj : Continuous (j k F) := continuous_fst.comp continuous_subtype_val
theorem cd : Continuous (deg k F) := continuous_snd.comp continuous_subtype_val
theorem dense_j (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x) :
    DenseRange (j k F) := by
  let : CompactSpace (G F) := absCompact F
  let : T2Space (G k) := inferInstanceAs (T2Space (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
  let H := (j k F).range.topologicalClosure
  have hc : IsClosed (res k F '' (H : Set (G F))) :=
    ((Subgroup.isClosed_topologicalClosure _).isCompact.image (res k F).continuous).isClosed
  have hz : (Subgroup.zpowers (phi k) : Set (G k)) ⊆ res k F '' (H : Set (G F)) := by
    rintro _ ⟨n,rfl⟩
    obtain ⟨g,hg⟩ := restrict_surjective k F full (phi k ^ n)
    exact ⟨g,subset_closure (show g ∈ (j k F).range from
      ⟨⟨(g,Multiplicative.ofAdd n),hg⟩,rfl⟩),hg⟩
  intro g
  obtain ⟨a,ha,he⟩ := closure_minimal hz hc (dense_degree k (res k F g))
  have hm : a⁻¹ * g ∈ H := by
    apply (j k F).range.le_topologicalClosure
    refine ⟨⟨(a⁻¹*g,1),?_⟩,rfl⟩
    change res k F (a⁻¹*g) = phi k ^ (0 : ℤ)
    rw [map_mul,map_inv,he,inv_mul_cancel,zpow_zero]
  exact show g ∈ H from by simpa using H.mul_mem ha hm

def inertiaSet {P : Type} {Δ : P → Type} [∀ i, LinearOrderedCommGroupWithZero (Δ i)]
    (v : ∀ i, Valuation (AlgebraicClosure F) (Δ i)) (U : Set P) : Set (W k F) :=
  {w | ∃ i ∈ U, w ∈ inertia k F v i}

def NW (S : Set (W k F)) := (Subgroup.normalClosure S).topologicalClosure
def NG (S : Set (W k F)) := (Subgroup.normalClosure (j k F '' S)).topologicalClosure
instance nwNormal (S : Set (W k F)) : (NW k F S).Normal := by unfold NW;infer_instance
instance ngNormal (S : Set (W k F)) : (NG k F S).Normal := by unfold NG;infer_instance
instance ngClosed (S : Set (W k F)) : IsClosed (NG k F S : Set (G F)) :=
  Subgroup.isClosed_topologicalClosure _
abbrev PiU (S : Set (W k F)) := (G F) ⧸ NG k F S
def pairU (S : Set (W k F)) : W k F →* PiU k F S × Multiplicative ℤ :=
  ((QuotientGroup.mk' (NG k F S)).comp (j k F)).prod (deg k F)
theorem compare (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
    (S : Set (W k F)) (hs : S ⊆ (deg k F).ker) :
    (NW k F S).map (j k F) = NG k F S ∧
    ∃ e : (W k F ⧸ NW k F S) ≃ₜ* ↥(pairU k F S).range,
      ∀ w : W k F, (e (QuotientGroup.mk w)).val = (pairU k F S) w := by
  let : T2Space (G F) := inferInstanceAs (T2Space (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
  let : IsTopologicalGroup (G F) := inferInstanceAs (IsTopologicalGroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
  let : IsClosed (NG k F S : Set (G F)) := ngClosed k F S
  let hq : IsTopologicalGroup (G F ⧸ NG k F S) := QuotientGroup.instIsTopologicalGroup (NG k F S)
  let ht : T1Space (G F ⧸ NG k F S) := QuotientGroup.instT1Space (N := NG k F S)
  let h2 : T2Space (G F ⧸ NG k F S) := by infer_instance
  obtain ⟨hn,_,hm,_,_⟩ := WeilInertiaClosureTransport _ _ (j k F) (deg k F) S
    (cj k F) (dense_j k F full) (forget_injective k F) (cd k F) (compact_geo k F) hs
  have eq : (NW k F S).map (j k F) = (QuotientGroup.mk' (NG k F S)).ker := by
    rw [QuotientGroup.ker_mk'];exact hm
  exact ⟨hm,(@WeilOpenQuotientComparison (W k F) (G F) (G F ⧸ NG k F S) _ _ inferInstance _ _ inferInstance inferInstance _ _ hq h2 (j k F) (deg k F)
    (QuotientGroup.mk' (NG k F S)) (NW k F S) (nwNormal k F S) (cj k F) (forget_injective k F)
    (cd k F) (compact_geo k F) continuous_quot_mk QuotientGroup.mk_surjective hn eq).2⟩
#print axioms compare
end DanusWeil.Places
