import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Lift
import Conjectures.CenterManuscripts.FieldPrimaryRank.Link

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

def Pack (H : IntermediateField K (L K)) (m N r : ℕ) (R : H → Prop) :=
    ∃ a : Fin N → Cand E H (2*m),
      (∀ i, coc E (a i) ∧ trial E (a i) r R) ∧ ∀ i j, i < j → ¬equiv E m (a i) (a j)

lemma monotone_pack {R S : H → Prop} (h : ∀ x, R x → S x)
    (hp : Pack E H m N r R) : Pack E H m N r S := by
  obtain ⟨a,ha,hb⟩ := hp
  refine ⟨a,fun i => ⟨(ha i).1,?_⟩,hb⟩
  obtain ⟨A,hA,e,k⟩ := (ha i).2
  refine ⟨A,fun j l => h _ (hA j l),e,fun σ t => ?_⟩
  obtain ⟨B,hB,hh⟩ := k σ t
  exact ⟨B,fun j l => h _ (hB j l),hh⟩

lemma equal_classes (d : SplitData E (2*m) M H) {x y : C E m} {a b : Cand E H (2*m)}
    (hx : ∀ σ, x.val σ = 2 • rise E a σ) (hy : ∀ σ, y.val σ = 2 • rise E b σ)
    (he : (Quot.mk _ x : Sel E m) = Quot.mk _ y) : equiv E m a b := by
  obtain ⟨t,ht,ht'⟩ := ArithmeticFibre.lift_difference (diff E) (fun z : C E m => z.val)
    (tors E m) (fun z w ⟨t,h1,h2⟩ => ⟨t,h1,funext h2⟩) he
  have h2 : (2*m) • t = 0 := by rw [mul_smul,show m • t = 0 from ht];rfl
  obtain ⟨u,hu⟩ := d.lift_division t ⟨0,by rw [map_zero,h2]⟩
  change embed E H.val u = t at hu
  have hm : m • u = 0 := by
    apply Affine.Point.map_injective (W':=E.toAffine) H.val
    change embed E H.val (m • u) = embed E H.val 0
    rw [map_nsmul,hu,map_zero];exact ht
  have hu' : (2*m) • u = 0 := by rw [mul_smul,hm];rfl
  refine ⟨⟨u,hu'⟩,hm,?_⟩
  intro σ
  obtain ⟨ρ,hρ⟩ := AlgEquiv.restrictNormalHom_surjective (F:=K) (K₁:=H) (L K) σ
  change res H ρ = σ at hρ
  subst σ
  have hs := congrFun ht' ρ
  change x.val ρ - y.val ρ = act E ρ t - t at hs
  rw [hx,hy,← hu,act_embed] at hs
  apply Affine.Point.map_injective (W':=E.toAffine) H.val
  rw [map_sub,map_sub,map_nsmul,map_nsmul]
  exact hs

lemma blocked (d : SplitData E (2*m) M H) (hm : 2 ≤ m) (hlt : Nat.card (Sel E m) < N) :
    ∃ r, ¬Pack E H m N r (IsIntegral ℤ) := by
  by_contra! h
  have := over_finite (K:=K) (H:=H)
  have := (tors_card E d).1
  unfold Pack at h
  obtain ⟨a,ha⟩ := frequently_exists.mp (Eventually.frequently (f:=u) (Eventually.of_forall h))
  have hf := (Ultrafilter.frequently_iff_eventually (f:=U)).mp ha
  obtain ⟨_,hc,hne⟩ := hf.exists
  let f : Fin N → C E m := fun i => ⟨fun σ => 2 • rise E (a i) σ,
    doubled E d hm (hc i).1 (hf.mono fun _ hn => (hn.1 i).2)⟩
  let g : Fin N → Sel E m := fun i => Quot.mk _ (f i)
  have aux (i j) (hij : i < j) (he : g i = g j) : False :=
    hne i j hij (equal_classes E d (x:=f i) (y:=f j) (fun _ => rfl) (fun _ => rfl) he)
  have inj : Function.Injective g := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun hij => aux j i hij he.symm)
      (le_of_not_gt fun hij => aux i j hij he)
  have := (countLaw K E m hm).1
  exact hlt.not_ge ((Nat.card_fin N).symm.le.trans (Nat.card_le_card_of_injective g inj))
end Witness
end
end PRank
