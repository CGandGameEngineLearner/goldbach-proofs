import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.GoodSpec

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

lemma int_val {x : L K} (h : IsIntegral ℤ x) : w x ≤ 1 := by
  have hi : IsIntegral w.valuationSubring x := h.tower_top
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact y.property

lemma clear_val (hw : w D = 1) {x : H} (hx : IsIntegral ℤ ((D:H) * x)) :
    w (H.val x) ≤ 1 := by
  have hy := int_val (w:=w) (hx.map H.val)
  rw [map_mul,map_natCast,map_mul,hw,one_mul] at hy
  exact hy

lemma beta_fixed (d : GoodData E q β D) (hw : w D = 1) {σ : G K}
    (h : w (σ (H.val β) - H.val β) < 1) : res H σ = 1 := by
  have hi := clear_val hw (d.inv (res H σ))
  rw [map_inv₀,map_sub,map_inv₀] at hi
  have he : res H σ β = β := by
    by_contra hn
    have hx : H.val (res H σ β) ≠ H.val β := fun e => hn (H.val.injective e)
    have h' : w (H.val (res H σ β) - H.val β) < 1 := by
      rw [show H.val (res H σ β) = _ from AlgEquiv.restrictNormalHom_apply H σ β]
      exact h
    exact (one_lt_inv₀ (show 0 < w (H.val (res H σ β) - H.val β) from
      pos_of_ne_zero ((map_ne_zero w).mpr (sub_ne_zero.mpr hx)))).mpr h' |>.not_ge hi
  apply AlgEquiv.ext;intro x
  obtain ⟨u,rfl⟩ := (show Function.Surjective (FieldSysCommon.val β) from
    FieldRect.val_onto β d.span) x
  change (res H σ).toAlgHom.toRingHom (FieldSysCommon.val β u) = FieldSysCommon.val β u
  rw [Code.val_map];exact congrArg (fun z => FieldSysCommon.val z u) he

lemma good_curve (d : GoodData E q β D) (hw : w D = 1) :
    IntegralOrbit.Good w (E.toAffine.baseChange (L K)) := by
  have h2 := clear_val hw (d.curve _ (by exact List.mem_cons_self ..))
  have h4 := clear_val hw (d.curve (E.baseChange H).b₄ (by simp))
  have h6 := clear_val hw (d.curve (E.baseChange H).b₆ (by simp))
  have h8 := clear_val hw (d.curve (E.baseChange H).b₈ (by simp))
  have hd := clear_val hw (d.curve (E.baseChange H).Δ⁻¹ (by simp))
  constructor <;>
    simp only [WeierstrassCurve.toAffine,Affine.baseChange,WeierstrassCurve.baseChange,
      map_b₂,map_b₄,map_b₆,map_b₈,map_Δ,map_inv₀,AlgHom.commutes] at h2 h4 h6 h8 hd ⊢ <;>
    assumption

lemma nz_one {P : B E} (hp : P ≠ 0) : P.xRep 1 = 1 := by
  cases P
  · exact (hp rfl).elim
  · rfl

lemma near0 : nearZero w (0 : B E) := by
  change w 0 < w 1
  simp

lemma near_mul (hg : IntegralOrbit.Good w (E.toAffine.baseChange (L K)))
    {P : B E} (h : nearZero w P) (n : ℕ) : nearZero w (n • P) := by
  induction n with
  | zero => change nearZero w ((0 : ℕ) • P); rw [zero_nsmul]; exact near0
  | succ n ih =>
    rw [succ_nsmul,← sub_neg_eq_add]
    exact near_sub w hg ih (by simpa only [zero_sub] using near_sub w hg near0 h)

variable [E.IsElliptic]

lemma not_near (d : GoodData E q β D) (s : SplitData E q M H) (hw : w D = 1)
    {P : B E} {n : ℕ} (hn : q^n • P = 0) (hp : P ≠ 0) : ¬ nearZero w P := by
  induction n generalizing P with
  | zero => simp [hp] at hn
  | succ n ih =>
    intro h
    have hq : q • P = 0 := by
      by_contra hx
      rw [pow_succ,mul_smul] at hn
      exact ih hn hx (near_mul (good_curve d hw) h q)
    obtain ⟨y,hy⟩ := s.lift_division P ⟨0,by rw [hq,map_zero]⟩
    have hh : q • y = 0 := by
      apply Affine.Point.map_injective (W':=E.toAffine) H.val
      rw [map_nsmul,hy,hq,map_zero]
    have he : y ≠ 0 := by intro he;rw [he,map_zero] at hy; exact hp hy.symm
    have hb : w (H.val (y.xRep 0)) ≤ 1 := clear_val hw (d.pts ⟨y,hh⟩ he)
    rw [← pm_rep (E:=E.toAffine),show pm E.toAffine H.val y = P from hy] at hb
    unfold nearZero at h
    rw [nz_one hp,map_one] at h
    exact h.not_ge hb


lemma up {P : B E} {n k : ℕ} (h : q^n • P = 0) (hn : n ≤ k) : q^k • P = 0 := by
  rw [← Nat.sub_add_cancel hn,pow_add,mul_smul,h,nsmul_zero]

lemma sign (d : GoodData E q β D) (s : SplitData E q M H) (hw : w D = 1)
    {P Q : B E} {n : ℕ} (hn : q^n • P = 0) (hk : q^n • Q = 0)
    (hp : P ≠ 0) (hq : Q ≠ 0) (h : w (P.xRep 0 - Q.xRep 0) < 1) :
    P = Q ∨ P = -Q := by
  by_contra! he
  have : (E.toAffine.baseChange (L K)).IsElliptic :=
    ⟨by simpa [WeierstrassCurve.baseChange,WeierstrassCurve.map_Δ] using
      E.isUnit_Δ.map (algebraMap K (L K))⟩
  have ht := IntegralOrbit.separate w (good_curve d hw)
    (not_near d s hw hn hp) (not_near d s hw hk hq)
    (not_near d s hw (P:=P+Q) (n:=n) (by rw [nsmul_add,hn,hk,add_zero])
      (fun e => he.2 (eq_neg_of_add_eq_zero_left e)))
    (not_near d s hw (P:=P-Q) (n:=n) (by rw [nsmul_sub,hn,hk,sub_zero])
      (sub_ne_zero.mpr he.1))
  exact h.ne ht

lemma act_mul (σ τ : G K) (P : B E) : act E (σ*τ) P = act E σ (act E τ P) := by
  unfold act;rw [Affine.Point.map_map];rfl

lemma act_one (P : B E) : act E 1 P = P := by
  cases P <;> simp [act,← Affine.Point.zero_def,Affine.Point.map_some]

lemma act_rep (σ : G K) (P : B E) : (act E σ P).xRep 0 = σ (P.xRep 0) :=
  pm_rep (E:=E.toAffine) σ.toAlgHom P 0

lemma act_fixed (s : SplitData E q M H) (hh : 4 ≤ q) {n : ℕ} (hn : 0 < n)
    {σ : G K} (h : res H σ = 1)
    (ha : ∀ P : B E, q^n • P = 0 → act E σ P = P ∨ act E σ P = -P) :
    ∀ P : B E, q^n • P = 0 → act E σ P = P := by
  obtain ⟨t,_,ht⟩ := avoid E H.val hh s 0 0
  let T := embed E H.val t.val
  have ht' : T ≠ -T := by simpa only [zero_add,zero_sub] using ht
  have ht0 : q^n • T = 0 := by
    apply up (n:=1) _ hn
    rw [pow_one,show T = _ from rfl,← map_nsmul,show q • t.val = 0 from t.property,map_zero]
  have ht1 : act E σ T = T := by
    unfold T; rw [act_embed,h]
    apply congrArg (embed E H.val)
    generalize t.val = P
    cases P <;> simp [Witness.Action,← Affine.Point.zero_def,Affine.Point.map_some]
  intro P hp
  rcases ha P hp with e|e
  · exact e
  rcases ha (P+T) (by rw [nsmul_add,hp,ht0,add_zero]) with he|he
  · rw [map_add,ht1] at he;exact add_right_cancel he
  · rw [map_add,ht1,e,neg_add] at he
    exact (ht' (add_left_cancel he)).elim


end
end SelOrder.Good
