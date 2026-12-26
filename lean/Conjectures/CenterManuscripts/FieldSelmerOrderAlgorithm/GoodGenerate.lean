import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.GoodLift

namespace SelOrder.Good
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IntegralOrbit
open WeierstrassCurve hiding IsIntegral

open scoped NNReal
variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H : IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
  {m q D : ℕ} {β : H}

variable {w : Valuation (L K) ℝ≥0}
variable {V : Type} [NontriviallyNormedField V] [CompleteSpace V] [IsUltrametricDist V]
variable [Algebra K V] (ι : L K →ₐ[K] L V)

variable [E.IsElliptic]

lemma sign_fixed (d : GoodData E q β D) (s : SplitData E q M H)
    (hw : wval ι D = 1) {τ ν : G V} (P : B E) {n : ℕ} (hp : q^n • P = 0)
    (h : av V (τ (ι (P.xRep 0)) - ν (ι (P.xRep 0))) < 1) :
    let σ := liftGal ι (ν⁻¹*τ)
    act E σ P = P ∨ act E σ P = -P := by
  let σ := liftGal ι (ν⁻¹*τ)
  by_cases he : P = 0
  · left;rw [he,map_zero]
  have hne : act E σ P ≠ 0 := by
    intro he'
    apply he
    rw [← act_one (E:=E) P,← inv_mul_cancel σ,act_mul,he',map_zero]
  have hq : q^n • act E σ P = 0 := by rw [← map_nsmul,hp,map_zero]
  apply sign d s hw hq hp hne he
  rw [act_rep]
  exact near_lift ι h

set_option maxHeartbeats 1000000 in
lemma generate [ProperSpace V] (d : GoodData E q β D) (s : SplitData E q M H)
    (hw : wval ι D = 1) (hq : 4 ≤ q) (n : ℕ) (hn : 0 < n) :
    ∃ ρ : G V, Generates E H q n (liftGal ι) (liftGal ι ρ) := by
  let S : Set (B E) := {P | q^n • P = 0}
  have hs : S.Finite := by
    have hq' : 2 ≤ q^n := s.hm.trans (Nat.le_self_pow hn.ne' _)
    exact Set.finite_coe_iff.mp (FieldDivisionGeometry K E (q^n) hq' 0).1
  let X := insert (ι (H.val β)) ((fun P : B E => ι (P.xRep 0)) '' S)
  have hx : X.Finite := (hs.image _).insert _
  have hb : ∀ x ∈ X, av V x ≤ 1 := by
    rintro x (rfl|⟨P,hp,rfl⟩)
    · exact int_val (w:=wval ι) (d.integral.map H.val)
    · exact int_lift ι d s hw P hp
  obtain ⟨ρ,hρ⟩ := frob X hx hb
  refine ⟨ρ, fun τ => ?_⟩
  obtain ⟨k,hk⟩ := hρ τ
  have he := beta_fixed d hw (near_lift ι (hk (ι (H.val β)) (Set.mem_insert _ _)))
  have ha : ∀ P : B E, q^n • P = 0 → act E (liftGal ι ((ρ^k)⁻¹*τ)) P = P := by
    apply act_fixed s hq hn he
    intro P hp
    exact sign_fixed ι d s hw P hp (hk _ (Set.mem_insert_of_mem _ ⟨P,hp,rfl⟩))
  refine ⟨k,?_,fun P hp => ?_⟩
  · rw [map_mul,map_inv,map_pow,map_mul,map_inv,inv_mul_eq_one] at he
    exact he.symm
  · have ht := ha P hp
    rw [map_mul,map_inv,map_pow,act_mul] at ht
    have hu := congrArg (act E ((liftGal ι ρ)^k)) ht
    rw [← act_mul,mul_inv_cancel,act_one] at hu
    exact hu

lemma lift_solution [ProperSpace V] [CharZero V]
    (d : GoodData E q β D) (s : SplitData E q M H)
    (hw : wval ι D = 1) (hq : 4 ≤ q) {c : Cand E H q} (h : coc E c) :
    ∃ P : (E.toAffine.baseChange (L V)).Point,
    ∀ (τ : G V) (σ : G K), (∀ x, τ (ι x) = ι (σ x)) →
      Affine.Point.map (W' := E.toAffine) ι (rise E c σ) =
        Affine.Point.map (W' := E.toAffine) τ.toAlgHom P - P := by
  obtain ⟨P,hp⟩ := all_lang s.hm (fixed_finite ι d s hw) (generate ι d s hw hq) h
  refine ⟨embed E ι P,fun τ σ he => ?_⟩
  have he' : liftGal ι τ = σ := by
    apply AlgEquiv.ext;intro x
    exact ι.injective (((lift_comm ι τ x).symm).trans (he x))
  rw [move_act E ι τ σ he,← he',hp,map_sub]


end
end SelOrder.Good
