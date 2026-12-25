module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.UltrafilterRec
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.CutAndInteriorCoordinates

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory
open Flat (Vleft)

variable (F : Flat) {A : Type} [Fintype A] (c u : mvPolynomialMatrix A) (n : ℕ) (l : ℝ) (q : EuclideanPlane)

def sym : kroneckerMapTraceEnd :=
  { submoduleMatrixSubmodule 0 (recInl_3 c n 0 0) u with
    y := Sum.elim (Sum.elim (fun b => bif b then !₂[0, l] else q) fun p => c.d p.2) u.d }

abbrev symInProof_2 : (sym c u n l q).V := .inl (.inl false)

section encodeBound
variable {c u n l q} (z : ∀ v, (sym c u n l q).X v)
def comapDistinct : Fin (n + 1) := z (.inl (.inl false))
def top : Fin (n + 1) → A := z (.inl (.inl true))
def mulEqSubring (p : Fin n) (v : c.L) : c.X v := z (.inl (.inr (p, v)))
def numMemSpan (v : u.L) : u.X v := z (.inr v)

theorem symEqTop : (sym c u n l q).T z =
    u.T (top z (comapDistinct z)) (numMemSpan z) * ∏ p, c.T (top z ((comapDistinct z).succAbove p)) (mulEqSubring z p) := by
  refine (inlIdentity_32 0 _ u z).trans ((sum_congr rfl fun ω _ => ?_).trans ((aevalIdentityIdentity_7 (top z (comapDistinct z)) fun ω =>
    (∏ p, c.T (top z ((comapDistinct z).succAbove p)) (mulEqSubring z p)) * u.T ω (numMemSpan z)).trans (mul_comm ..)))
  exact (congrArg (· * _) (aevalIdentityIdentity_5 _)).trans (mul_assoc ..)

theorem symEqSum : (sym c u n l q).supportLeUniv z = u.supportLeUniv (numMemSpan z) + ∑ p, c.supportLeUniv (mulEqSubring z p) := by
  refine (inlIdentity_5 0 (recInl_3 c n 0 0) u (fun β α => aevalIdentity_3 (β = α)) z).trans ((add_comm ..).trans (congrArg _ ?_))
  refine (congrArg (· + n * c.finsuppStrictBound) (Fintype.sum_sum_type
    fun v => (recInl_3 c n 0 0).wt v (z (.inl v)))).trans ?_
  have h₁ : ∑ b : Bool, (recInl_3 c n 0 0).wt (.inl b) (z (.inl (.inl b))) = 0 := sum_const_zero
  have h₂ : ∑ p : Fin n × c.L, (recInl_3 c n 0 0).wt (.inr p) (z (.inl (.inr p))) =
      ∑ p, ∑ v, c.wt v (mulEqSubring z p v) := Fintype.sum_prod_type _
  rw [h₁, h₂]
  simp [mvPolynomialMatrix.supportLeUniv, sum_add_distrib]
end encodeBound

variable {c u} in
theorem symNeZero (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  obtain ⟨ω', hScIdentity_4⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hScIdentity_4
  let z : ∀ v, (sym c u n l q).X v := Sum.rec (Sum.rec
    (fun b => Bool.rec (0 : Fin (n + 1)) (Fin.cons ω' fun _ => ω : Fin (n + 1) → A) b) fun p => x p.2) x'
  exact Function.ne_iff.2 ⟨z, (symEqTop z).trans_ne (mul_ne_zero hx' (prod_ne_zero_iff.2 fun _ _ => hx))⟩

theorem recInlEqSym_2 (δ h : ℝ) : submoduleMatrixSubmodule δ (recInl_3 c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine eqUpdateIffEq (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact zero_add _
  · exact (addIdentity_172 h δ).trans (by rw [add_comm]; rfl)
  · exact sub_add_cancel ..
  · rfl

theorem recInlEqSym (δ h : ℝ) :
    (submoduleMatrixSubmodule 0 (recInl_3 c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  have h0 (p : EuclideanPlane) : p + !₂[0, 0] + !₂[0, δ] = p + !₂[0, δ] := by rw [mulEqZero_9, add_zero]
  refine eqUpdateIffEq (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact (h0 _).trans (zero_add _)
  · exact (h0 _).trans ((addIdentity_172 h δ).trans (by rw [add_comm]; rfl))
  · exact (h0 _).trans (sub_add_cancel ..)
  · rfl

variable {c u} in
theorem symBound (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : EuclideanPlane) :
    (sym c u n l q').zMod_7 F ≤ (sym c u n l q).zMod_7 F + dist q q' * Real.log (n + 1) := by
  have h := zModBound_17 F (sym c u n l q) (symNeZero n l q hc hu) (symInProof_2 c u n l q) (sym c u n l q').y (by
    rintro (((_ | _) | p) | v) hvImpl
    exacts [absurd rfl hvImpl, rfl, rfl, rfl])
  have e : Fintype.card ((sym c u n l q).X (symInProof_2 c u n l q)) = n + 1 := Fintype.card_fin (n + 1)
  rw [e, Nat.cast_succ] at h
  exact h

theorem symZXCondition : (sym c u n l !₂[0, l]).ZXCondition ((submoduleMatrixSubmodule l (mvPolynomialMatrix.subInProof_9 A) u).mul (cutAndInteriorCoordinates l c n)) := by
  refine keyProdIteZero (fun z => Sum.rec (cutOutInWeightGt l u (top z (comapDistinct z)) (numMemSpan z))
    (cutAndInteriorCoordinates_2 l c (fun p => top z ((comapDistinct z).succAbove p)) (mulEqSubring z))) ?_ (fun z => ?_) fun z _ => ?_
  · have hloc (x₁ x₂ : ∀ v, (sym c u n l !₂[0, l]).X v)
        (h : ∀ v, (sym c u n l !₂[0, l]).y v = 0 + !₂[0, l] → x₁ v = x₂ v) : top x₁ = top x₂ ∧ comapDistinct x₁ = comapDistinct x₂ :=
      ⟨h (.inl (.inl true)) (zero_add _).symm, h (.inl (.inl false)) (zero_add _).symm⟩
    rintro ((_ | v) | ⟨p, _ | v⟩) x₁ x₂ h
    · exact congr($((hloc x₁ x₂ h).1) $((hloc x₁ x₂ h).2))
    · exact h (.inr v) rfl
    · exact congr($((hloc x₁ x₂ h).1) (Fin.succAbove $((hloc x₁ x₂ h).2) p))
    · exact h (.inl (.inr (p, v))) rfl
  · exact (symEqTop z).trans (congrArg₂ (· * ·) (inlIdentitySumCongrEq l u ..) (cutAndInteriorCoordinatesEqProd l c n ..)).symm
  · exact ((symEqSum z).trans
      ((IteNeRightIffFlatTheory.inlIdentity_4 ..).trans (congrArg₂ (· + ·) (inlIdentityZeroAddEq l u ..) (cutAndInteriorCoordinatesEqSum l c n ..))).symm).le

variable {c u} in
theorem symLeZMod (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).zMod_7 F ≤
    (submoduleMatrixSubmodule l (mvPolynomialMatrix.subInProof_9 A) u).zMod_7 F + n * (submoduleMatrixSubmodule l (mvPolynomialMatrix.subInProof_9 A) c).zMod_7 F := by
  have h := (symZXCondition c u n l).zModBound F (symNeZero n l _ hc hu)
  rwa [kroneckerMapTraceEnd.submatrixIdentity_7 F (valueNeZero_56 l hu) (cutAndInteriorCoordinatesNeZero l n hc), cutAndInteriorCoordinatesEqZMod F l n hc] at h

abbrev symRecGt_2 : kroneckerMapTraceEnd := (sym c c n l 0).recGt (M := Fin (n + 1)) (symInProof_2 c c n l 0) (fun i => i) c.d

abbrev cardLeMul : kroneckerMapTraceEnd := kroneckerMapTraceEnd.mvPolynomialIdentity (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem zXConditionCutAndInterior : (symRecGt_2 c n l).ZXCondition ((cardLeMul c n).mul (cutAndInteriorCoordinates l c (n + 1))) := by
  let s (z : ∀ v, (symRecGt_2 c n l).X v) : ∀ v, (sym c c n l 0).X v := fun v => z (.inl v)
  let i (z : ∀ v, (symRecGt_2 c n l).X v) (v : c.L) : Fin (n + 1) := z (.inr v)
  let w (z : ∀ v, (symRecGt_2 c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (i z v) (numMemSpan (s z) v) (fun p => mulEqSubring (s z) p v) j
  have hw (z) (h : ∀ v, i z v = comapDistinct (s z)) :
      w z (comapDistinct (s z)) = numMemSpan (s z) ∧ ∀ p, w z ((comapDistinct (s z)).succAbove p) = mulEqSubring (s z) p :=
    ⟨funext fun v => by simp only [w, h v, Fin.insertNth_apply_same],
      fun p => funext fun v => by simp only [w, h v, Fin.insertNth_apply_succAbove]⟩
  have hT (z) : (symRecGt_2 c n l).T z = aevalIdentity_3 (∀ v, i z v = comapDistinct (s z)) * (sym c c n l 0).T (s z) := aevalIdentityIdentity_5 _
  refine keyProdIteZero (fun z => Sum.rec (Option.rec (comapDistinct (s z)) (i z)) (cutAndInteriorCoordinates_2 l c (top (s z)) (w z)))
    ?_ (fun z => ?_) fun z hz => ?_
  · rintro ((_ | v) | ⟨j, _ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have h₁ : i x₁ v = i x₂ v := h (.inr v) rfl
      have h₂ : numMemSpan (s x₁) v = numMemSpan (s x₂) v := h (.inl (.inr v)) rfl
      have h₃ (p) : mulEqSubring (s x₁) p v = mulEqSubring (s x₂) p v := h (.inl (.inl (.inr (p, v)))) rfl
      change w x₁ j v = w x₂ j v
      simp only [w, h₁, h₂, h₃]
  · have hU : (cardLeMul c n).T (Option.rec (comapDistinct (s z)) (i z)) = aevalIdentity_3 (∀ v, i z v = comapDistinct (s z)) := by
      refine (aevalIdentityIdentity_5 1).trans ((mul_one _).trans (congrArg aevalIdentity_3 (propext ⟨fun h v => h (some v) none, ?_⟩)))
      rintro h (_ | v) (_ | v')
      exacts [rfl, (h v').symm, h v, (h v).trans (h v').symm]
    refine (hT z).trans (Eq.symm ((congrArg₂ (· * ·) hU (cutAndInteriorCoordinatesEqProd l c (n + 1) ..)).trans ?_))
    by_cases h : ∀ v, i z v = comapDistinct (s z)
    · rw [symEqTop, Fin.prod_univ_succAbove _ (comapDistinct (s z)), (hw z h).1]
      simp only [(hw z h).2]
    · rw [aevalIdentityEqZero_3 h, zero_mul, zero_mul]
  · have h : ∀ v, i z v = comapDistinct (s z) := aevalIdentityIffP.1 (left_ne_zero_of_mul ((hT z).symm.trans_ne hz))
    have hU (x) : (cardLeMul c n).supportLeUniv x = 0 := (add_zero _).trans sum_const_zero
    refine (kroneckerMapTraceEnd.inlIdentity_6 _ _ _ _ z).trans_le (ge_of_eq
      ((IteNeRightIffFlatTheory.inlIdentity_4 ..).trans ((congrArg₂ (· + ·) (hU _) (cutAndInteriorCoordinatesEqSum l c (n + 1) ..)).trans ?_)))
    rw [zero_add, Fin.sum_univ_succAbove _ (comapDistinct (s z)), (hw z h).1]
    simp only [(hw z h).2]
    exact (symEqSum (s z)).symm

variable {c} in
theorem symLeZMod_2 (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.idealMembership ≤ R) : (sym c c n l 0).zMod_7 F ≤
    (n + 1) * (submoduleMatrixSubmodule l (mvPolynomialMatrix.subInProof_9 A) c).zMod_7 F + Real.pi * R * Real.log (n + 1) := by
  have h := ((kroneckerMapTraceEnd.evalDistinct_6 ..).trans (zXConditionCutAndInterior c n l)).zModBound F (symNeZero n l 0 hc hc)
  have h0 : 0 ≤ R := c.valueNonneg_30.trans hR
  have hU : (cardLeMul c n).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)),
    ((aevalIdentityIdentity_5 1).trans (mul_one _)).trans_ne (aevalIdentityIffP.2 fun _ _ => rfl)⟩
  have hV : Vleft (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (vleftBound_2 _ (fun _ => 0) h0 ?_).trans_eq (by rw [vleftEqZero, zero_add])
    rintro (_ | v)
    exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.normBoundInProof_6 v).trans hR)]
  rw [kroneckerMapTraceEnd.submatrixIdentity_7 F hU (cutAndInteriorCoordinatesNeZero l _ hc), cutAndInteriorCoordinatesEqZMod F l _ hc, kroneckerMapTraceEnd.zModEqVleft, Fintype.card_fin, Nat.cast_succ] at h
  have hl : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  linarith [mul_le_mul_of_nonneg_right hV hl]

variable {c} in
theorem symBound_2 (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.evalIff s) n l !₂[0, t * l]).zMod_7 F ≤
      s * (sym c c n l 0).zMod_7 F + t * (sym c (c.evalIff 0) n l !₂[0, l]).zMod_7 F := by
  let b := sym c (c.evalIff 0) n l !₂[0, l]
  refine le_of_eq_of_le (congrArg (kroneckerMapTraceEnd.zMod_7 F) (eqUpdateIffEq (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (zModBound_12 F (sym c c n l 0) (symNeZero n l 0 hc hc) _ b.y _ b.wt _ b.finsuppStrictBound hs ht hst)
  · rintro (((_ | _) | p) | v)
    · change !₂[0, t * l] = s • (0 : EuclideanPlane) + t • !₂[0, l]
      rw [smul_zero, zero_add, mulIdentity_333]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · change s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (v | v)
    · exact (Convex.combo_self hst _).symm
    · funext x
      change s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · change n * c.finsuppStrictBound + s * c.finsuppStrictBound = s * (n * c.finsuppStrictBound + c.finsuppStrictBound) + t * (n * c.finsuppStrictBound + 0 * c.finsuppStrictBound)
    linear_combination -(n * c.finsuppStrictBound) * hst

end ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory
