import Conjectures.LanglandsBridges.Assembly.FrobeniusLift
namespace DanusWeil.Places
open scoped Pointwise
theorem profinite_lift {B G : Type} [CommRing B] [Group G] [MulSemiringAction G B]
    [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
    (Q : Ideal B) [Q.IsPrime] (p n : ℕ) [ExpChar (B ⧸ Q) p]
    (ho : ∀ x : B, IsOpen (MulAction.stabilizer G x : Set G))
    (hp : ∀ x : B, ∃ y : B, y^(p^n) = x)
    (hf : ∀ x : B, (∀ g : G, g • x = x) → x^(p^n) - x ∈ Q) :
    ∃ g : G, ∀ x : B, g • x - x^(p^n) ∈ Q := by
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul G B := continuousSMul_iff_stabilizer_isOpen.mpr ho
  let A := FixedPoints.subring B G
  have : Algebra.IsInvariant A B G := ⟨fun x h => ⟨⟨x,h⟩,rfl⟩⟩
  have : SMulCommClass G A B := by
    refine ⟨fun g a b => ?_⟩
    change g • ((a:B)*b) = (a:B)*(g • b)
    rw [smul_mul',show g • (a:B) = a from a.property g]
  let P := Q.under A
  let e := iterateFrobenius (B ⧸ Q) p n
  have hb : Function.Bijective e := by
    refine ⟨iterateFrobenius_inj _ _ _,?_⟩
    intro b
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨y,hy⟩ := hp x
    refine ⟨Ideal.Quotient.mk Q y,?_⟩
    rw [show e = _ from rfl,iterateFrobenius_def,← map_pow,hy]
  let l : (B ⧸ Q) ≃ₐ[A ⧸ P] (B ⧸ Q) :=
    { RingEquiv.ofBijective e hb with
      commutes' := by
        intro a
        obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
        change (Ideal.Quotient.mk Q (x:B))^(p^n) = Ideal.Quotient.mk Q (x:B)
        rw [← map_pow,Ideal.Quotient.eq]
        exact hf x x.property }
  obtain ⟨g,hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) P Q l
  refine ⟨g.val,fun x => ?_⟩
  rw [← Ideal.Quotient.eq,map_pow]
  exact (Ideal.Quotient.stabilizerHom_apply Q P G g x).symm.trans
    (DFunLike.congr_fun hg (Ideal.Quotient.mk Q x))
#print axioms profinite_lift
end DanusWeil.Places
