module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.Triv

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory.subringInProof_5
open Flat (Vleft)
variable {H : PostCarrier_2} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat) {h s G R : ℝ}

def addBound_20 (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem addBoundPos_2 (R G : ℝ) : 0 < addBound_20 R G := Real.exp_pos _

theorem expLeAddBound {Q : Type} [Fintype Q] (q : Q → EuclideanPlane) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((Vleft (Sum.elim (fun v : aevalMembership H.L => H.surjectiveIffValuation h s v) q) - Vleft fun v : aevalMembership H.L => H.surjectiveIffValuation h s v) *
      Real.log (Fintype.card Bool) / G) ≤ addBound_20 R G := by
  have h1 : Vleft (Sum.elim (fun v : aevalMembership H.L => H.surjectiveIffValuation h s v) q) ≤ h + Real.pi * R := by
    refine vleftLeAdd _ hh hR ?_
    rintro (⟨v, hvImpl⟩ | p)
    · simp only [aevalMembership, mem_insert, mem_singleton] at hvImpl
      rcases hvImpl with rfl | rfl
      exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩]
    · exact (hq p).imp_right fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩
  have h2 := H.hLeVleft hh s
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [addBound_20, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

def recZModLab (P : subringInProof_5 H K') (Z : subringInProof_5 H K) (h s : ℝ) : kroneckerMapTraceEnd :=
  ((cutOutInWeightGt H K ⊞ Z).recZMod h s).recInProof_3 .o fun x => (cardEqAlgebraMap P h (lab (cutOutInWeightGt H K) Z h s .o x)).zMod_7 F

theorem nodeNeZero_2 {P : subringInProof_5 H K'} (hP : (P.recZMod h h).T ≠ 0) : ∀ m, (cardEqAlgebraMap P h m).T ≠ 0 := by
  rintro (_ | _)
  exacts [trivNeZero, hP]

theorem symDistinctLeAddBound {P : subringInProof_5 H K'} (hP : (P.recZMod h h).T ≠ 0) (Z : subringInProof_5 H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (P.symDistinct K ⊞ Z).ex F h s G ≤ (recZModLab F P Z h s).ex F G * addBound_20 R G := by
  have h1 := ((kroneckerMapTraceEnd.evalDistinct_6 ((P.symDistinct K ⊞ Z).recZMod h s) .o (lab (P.symDistinct K) Z h s .o) H.d).trans
    (zXConditionComapIdentity P Z h s).1).sumLeCard F hG
  have h2 := kroneckerMapTraceEnd.zModBound_8 F ((cutOutInWeightGt H K ⊞ Z).recZMod h s) (aevalMembership H.L) (lab (cutOutInWeightGt H K) Z h s) (recZModAevalMembership _ _ h s) aevalMembershipMembership
    (cardEqAlgebraMap P h) (nodeNeZero_2 hP) hG
  refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left (expLeAddBound _ hG hh hR ?_) (kroneckerMapTraceEnd.valueNonneg_16 F _ _)))
  rintro ⟨_ | _, v⟩
  · exact v.elim
  · rcases v with _ | _ | _ | l
    exacts [.inl (norm_zero.trans_le hR), .inr rfl, .inr rfl, .inl (hd l)]

theorem symDistinctBound {P : subringInProof_5 H K'} (hP : (P.recZMod h h).T ≠ 0) (Z : subringInProof_5 H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (recZModLab F P Z h s).ex F G ≤ (P.symDistinct K ⊞ Z).ex F h s G * addBound_20 R G := by
  have h1 := kroneckerMapTraceEnd.zModBound_16 F ((cutOutInWeightGt H K ⊞ Z).recZMod h s) .o (lab (cutOutInWeightGt H K) Z h s .o) (cardEqAlgebraMap P h) (nodeNeZero_2 hP) hG
  have h2 := kroneckerMapTraceEnd.expBound_16 F ((P.symDistinct K ⊞ Z).recZMod h s) (aevalMembership H.L) (lab (P.symDistinct K) Z h s) (recZModAevalMembership _ _ h s) aevalMembershipMembership H.d hG
  exact h1.trans (((zXConditionComapIdentity P Z h s).2.sumLeCard F hG).trans (h2.trans
    (mul_le_mul_of_nonneg_left (expLeAddBound _ hG hh hR fun l => .inl (hd l)) (kroneckerMapTraceEnd.valueNonneg_16 F _ _))))

theorem zXCondition_14 {P : subringInProof_5 H K'} {P' : subringInProof_5 H K''} (hvImpl : (P.recZMod h h).zMod_7 F ≤ (P'.recZMod h h).zMod_7 F) (Z : subringInProof_5 H K) :
    (recZModLab F P Z h s).ZXCondition (recZModLab F P' Z h s) := by
  refine keyProdIteZero id (fun v _ _ e => e v rfl) (fun _ => rfl) fun x _ => ?_
  have e := fun g => addIdentity_138 ((cutOutInWeightGt H K ⊞ Z).recZMod h s) .o g x
  refine (e _).trans_le (le_of_le_of_eq (add_le_add le_rfl ?_) (e _).symm)
  obtain ⟨a, b, k, x, rfl⟩ := weierstrassCurveSubmodule.pointsNeMvPolynomial x
  rcases a with a | a
  exacts [hvImpl, le_rfl]

theorem addBoundSymDistinct {P : subringInProof_5 H K'} {P' : subringInProof_5 H K''} (hP : (P.recZMod h h).T ≠ 0) (hvImpl : P.ex F h h h ≤ P'.ex F h h h)
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (addBound_20 R G ^ 2) (P.symDistinct K) (P'.symDistinct K) := by
  intro Z
  have hP' : (P'.recZMod h h).T ≠ 0 := fun h0 => (kroneckerMapTraceEnd.valuePos_29 F h hP).not_ge (hvImpl.trans_eq (ite_eq_left h0))
  have hv' : (P.recZMod h h).zMod_7 F ≤ (P'.recZMod h h).zMod_7 F := by
    rwa [ex, ex, kroneckerMapTraceEnd.ex, kroneckerMapTraceEnd.ex, ite_eq_right hP, ite_eq_right hP', Real.exp_le_exp,
      div_le_div_iff_of_pos_right hh] at hvImpl
  have h1 := symDistinctLeAddBound F (s := s) hP Z hG hh.le hR hd
  have h2 := ((zXCondition_14 F (s := s) hv' Z).sumLeCard F hG).trans (symDistinctBound F hP' Z hG hh.le hR hd)
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (addBoundPos_2 R G).le).trans_eq ?_)
  ring

end ArithmeticProofFramework.FlatRealization.BlankFlatTheory.subringInProof_5
