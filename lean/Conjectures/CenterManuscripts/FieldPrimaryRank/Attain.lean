import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Bound

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical

open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic]
variable {H M : IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
variable {m q N r : ℕ}

open ArithmeticFibre (inc descent)
lemma division (d : SplitData E q M H) (P : E.toAffine.Point) :
    ∃ Q : Pts E H, inc E P = q • embed E H.val Q ∧
    ∃ a : Cand E H q, coc E a ∧ ∀ σ, (a σ).val = Action E σ Q - Q := by
  obtain ⟨hf,he⟩ := FieldDivisionGeometry K E q d.hm (inc E P)
  have hp : 0 < Nat.card {Q : B E // q • Q = inc E P} := by rw [he];have := d.hm;positivity
  obtain ⟨⟨x,hx⟩⟩ := Nat.card_pos_iff.mp hp |>.1
  obtain ⟨Q,hQ⟩ := d.lift_division x ⟨P,hx.symm⟩
  change embed E H.val Q = x at hQ
  subst x
  have hfix := (descent E _).mpr (show ∃ P', inc E P' = q • embed E H.val Q from ⟨P,hx.symm⟩)
  have hq (σ : GalH K H) : q • (Action E σ Q - Q) = 0 := by
    obtain ⟨ρ,hρ⟩ := AlgEquiv.restrictNormalHom_surjective (F:=K) (K₁:=H) (L K) σ
    change res H ρ = σ at hρ
    subst σ
    have g := congrFun hfix ρ
    change act E ρ (q • embed E H.val Q) - q • embed E H.val Q = 0 at g
    rw [map_nsmul,act_embed] at g
    apply Affine.Point.map_injective (W':=E.toAffine) H.val
    rw [map_nsmul,map_sub,map_zero,nsmul_sub]
    exact g
  refine ⟨Q,hx.symm,fun σ => ⟨_,hq σ⟩,?_,fun _ => rfl⟩
  intro σ τ
  have co : Action E (σ * τ) Q = Action E σ (Action E τ Q) := by
    unfold Action embed
    rw [Affine.Point.map_map];rfl
  change Action E (σ * τ) Q - Q = Action E σ Q - Q + Action E σ (Action E τ Q - Q)
  rw [co,map_sub];abel

lemma separate {P Q : E.toAffine.Point} {X Y : Pts E H} {a b : Cand E H (2*m)}
    (hx : inc E P = (2*m) • embed E H.val X) (hy : inc E Q = (2*m) • embed E H.val Y)
    (ha : ∀ σ, (a σ).val = Action E σ X - X)
    (hb : ∀ σ, (b σ).val = Action E σ Y - Y) (he : equiv E m a b) :
    ∃ T : E.toAffine.Point, m • T = P - Q := by
  obtain ⟨t,ht,he⟩ := he
  let R := 2 • X - 2 • Y - t.val
  have hr : ArithmeticFibre.cob E (embed E H.val R) = 0 := by
    funext σ
    change act E σ (embed E H.val R) - embed E H.val R = 0
    rw [act_embed,← map_sub]
    suffices Action E (res H σ) R - R = 0 by rw [this,map_zero]
    have e := he (res H σ)
    rw [ha,hb] at e
    unfold R;rw [map_sub,map_sub,map_nsmul,map_nsmul]
    rw [show Action E (res H σ) t.val =
      2 • (Action E (res H σ) X - X) - 2 • (Action E (res H σ) Y - Y) + t.val
        from (eq_add_of_sub_eq e.symm)]
    abel
  obtain ⟨T,hT⟩ := (descent E _).mp hr
  refine ⟨T,?_⟩
  apply Affine.Point.map_injective (W':=E.toAffine) (Algebra.ofId K (L K))
  change inc E (m • T) = inc E (P-Q)
  rw [map_nsmul,hT,map_sub (inc E),hx,hy,← map_nsmul,nsmul_sub,nsmul_sub,ht,sub_zero,
    ← mul_smul,← mul_smul,mul_comm m,map_sub,map_nsmul,map_nsmul]

lemma attain (d : SplitData E (2*m) M H) (hm : 2 ≤ m) (hn : N ≤ m^rk E)
    {R : H → Prop} (cover : ∀ x : H, IsIntegral ℤ x → ∃ y, R y ∧ Close (modulus r:H) y x) :
    Pack E H m N r R := by
  have := FieldMordellWeil K E
  let S := (nsmulAddMonoidHom (α:=E.toAffine.Point) m).range
  obtain ⟨hf,hc⟩ := MordellWeilIndex E.toAffine.Point m (by omega)
  have hN : N ≤ Nat.card (E.toAffine.Point ⧸ S) := by
    rw [hc];exact hn.trans (Nat.le_mul_of_pos_right _ (kernel_bounds _ m (by omega)).1)
  letI := Fintype.ofFinite (E.toAffine.Point ⧸ S)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin N) (β:=E.toAffine.Point ⧸ S)
    (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card];exact hN)
  choose P hp using fun i => QuotientAddGroup.mk_surjective (g i)
  choose X hx a hca ha using fun i => division E d (P i)
  refine ⟨a,fun i => ⟨hca i,real_test E _ (ha i) cover⟩,fun i j hij e => ?_⟩
  obtain ⟨T,hT⟩ := separate E (hx i) (hx j) (ha i) (ha j) e
  apply hij.ne'
  apply g.injective
  rw [← hp,← hp,QuotientAddGroup.eq]
  exact ⟨T,by change m • T = _;rw [hT];abel⟩
end Witness
end
end PRank
