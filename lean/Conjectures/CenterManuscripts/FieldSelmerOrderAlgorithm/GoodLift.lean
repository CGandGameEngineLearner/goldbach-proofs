import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.GoodLang
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.GoodFrob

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

lemma lift_exists (τ : G V) : ∃ σ : G K, ∀ x, τ (ι x) = ι (σ x) :=
  pull_aut ι (τ.restrictScalars K)

def liftGal : G V →* G K where
  toFun τ := (lift_exists ι τ).choose
  map_one' := by
    apply AlgEquiv.ext;intro x
    exact ι.injective ((lift_exists ι 1).choose_spec x).symm
  map_mul' τ ν := by
    apply AlgEquiv.ext;intro x
    apply ι.injective
    change ι ((lift_exists ι (τ*ν)).choose x) = _
    rw [← (lift_exists ι (τ*ν)).choose_spec]
    change τ (ν (ι x)) = ι ((lift_exists ι τ).choose ((lift_exists ι ν).choose x))
    rw [(lift_exists ι ν).choose_spec,(lift_exists ι τ).choose_spec]

lemma lift_comm (τ : G V) (x : L K) : τ (ι x) = ι (liftGal ι τ x) :=
  (lift_exists ι τ).choose_spec x

def wval : Valuation (L K) ℝ≥0 := (av V).comap ι.toRingHom

lemma wval_apply (x : L K) : wval ι x = av V (ι x) := rfl

lemma near_lift {τ ν : G V} {x : L K} (h : av V (τ (ι x) - ν (ι x)) < 1) :
    wval ι (liftGal ι (ν⁻¹*τ) x - x) < 1 := by
  rw [wval_apply,map_sub,← lift_comm,← av_iso ν,map_sub]
  rw [show ν ((ν⁻¹*τ) (ι x)) = τ (ι x) by
    change ν (ν.symm (τ (ι x))) = _;rw [AlgEquiv.apply_symm_apply]]
  exact h

variable [E.IsElliptic]

lemma int_lift (d : GoodData E q β D) (s : SplitData E q M H)
    (hw : wval ι D = 1) (P : B E) {n : ℕ} (h : q^n • P = 0) :
    av V (ι (P.xRep 0)) ≤ 1 := by
  by_cases hp : P = 0
  · subst P; change av V (ι 1) ≤ 1;rw [map_one,map_one]
  exact (bounded_x _ (not_near d s hw h hp)).2

variable [CharZero V]

lemma residue_lift (d : GoodData E q β D) (s : SplitData E q M H)
    (hw : wval ι D = 1) (t : FixedTors E q (liftGal ι)) :
    ∃ x : Ints V, algebraMap V (L V) x.val = ι (t.val.xRep 0) := by
  have hx : ∀ τ : G V, τ (ι (t.val.xRep 0)) = ι (t.val.xRep 0) := by
    intro τ
    rw [lift_comm,← act_rep (E:=E),t.property.2]
  obtain ⟨x,hx⟩ := fixed_scalar hx
  obtain ⟨n,hn⟩ := t.property.1
  have hi := int_lift ι d s hw _ hn
  rw [← hx,av_ext] at hi
  exact ⟨⟨x,hi⟩,hx⟩

set_option maxHeartbeats 1000000 in
lemma fixed_finite [ProperSpace V] (d : GoodData E q β D) (s : SplitData E q M H)
    (hw : wval ι D = 1) : Finite (FixedTors E q (liftGal ι)) := by
  let A := FixedTors E q (liftGal ι)
  choose x hx using residue_lift ι d s hw
  let r : A → Option (RF V) := fun a =>
    if a.val = 0 then none else some (IsLocalRing.residue _ (x a))
  have hr (a b : A) (e : r a = r b) : a.val = b.val ∨ a.val = -b.val := by
    unfold r at e
    split_ifs at e with ha hb hb
    · exact Or.inl (ha.trans hb.symm)
    all_goals try contradiction
    obtain ⟨n,hn⟩ := a.property.1
    obtain ⟨k,hk⟩ := b.property.1
    apply sign d s hw (up hn (le_max_left n k)) (up hk (le_max_right n k)) ha hb
    rw [wval_apply,map_sub,← hx a,← hx b,← map_sub,av_ext]
    exact NNReal.coe_lt_coe.mp ((red_eq _ _).mp (Option.some.inj e))
  have : Finite (RF V) := finite_residue V
  have : Nonempty A := ⟨⟨0,⟨0,by simp⟩,fun _ => map_zero _⟩⟩
  let u := Function.invFun r
  let i : A → Option (RF V) × Bool := fun a => (r a,decide (a = u (r a)))
  apply Finite.of_injective i
  intro a b e
  have ea : r a = r b := congrArg Prod.fst e
  have eb : decide (a = u (r a)) = decide (b = u (r b)) := congrArg Prod.snd e
  rw [ea] at eb
  by_cases he : a = u (r b)
  · have he' : b = u (r b) := of_decide_eq_true (eb.symm.trans (decide_eq_true he))
    exact he.trans he'.symm
  have he' : b ≠ u (r b) := by
    intro h;exact he (of_decide_eq_true (eb.trans (decide_eq_true h)))
  have hc : r (u (r b)) = r b := Function.apply_invFun_apply
  have ha := (hr a _ (ea.trans hc.symm)).resolve_left (fun e => he (Subtype.ext e))
  have hb := (hr b _ hc.symm).resolve_left (fun e => he' (Subtype.ext e))
  exact Subtype.ext (ha.trans hb.symm)


end
end SelOrder.Good
