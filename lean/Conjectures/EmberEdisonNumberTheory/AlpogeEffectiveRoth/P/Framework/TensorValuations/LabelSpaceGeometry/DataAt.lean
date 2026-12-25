module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.DifferentiableAtGt

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace SubNonnegConvexOnTheory
variable {P : Type} (G : IccMaxData P) (z : P)

abbrev Germ : Type := {p : ℕ → P // ∃ b, ∀ n : ℕ, n * G.d z (p n) ≤ b}

noncomputable def projIccZeroLeOne (r : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem mulGt_22 (r : ℝ) : projIccZeroLeOne r ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc (0 : ℝ) 1 zero_le_one r).2

theorem rIdentity_13 {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : projIccZeroLeOne r = r := by
  rw [projIccZeroLeOne, Set.projIcc_of_mem _ hr]

theorem coeProjIccMaxLeLe (r : ℝ) : projIccZeroLeOne r ≤ |r| := by
  rw [projIccZeroLeOne, Set.coe_projIcc]
  exact max_le (abs_nonneg r) ((min_le_right ..).trans (le_abs_self r))

theorem mulLeB_2 (p q : Germ G z) (r : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.aMemIntermediateField (p.1 n) (q.1 n) (projIccZeroLeOne r)) ≤ b := by
  obtain ⟨b, hb⟩ := p.2
  obtain ⟨b', hb'⟩ := q.2
  have hr := mulGt_22 r
  refine ⟨(1 - projIccZeroLeOne r) * b + projIccZeroLeOne r * b', fun n => ?_⟩
  have h := addBound_157 _ hr (mulIdentity_108 G (p.1 n) (q.1 n) hr) (mulIdentity_118 G _ _ hr) z
  rw [G.orCommEq _ z, G.orCommEq _ z, G.orCommEq _ z] at h
  have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul_of_nonneg_left (hb n) (sub_nonneg.2 hr.2)
  have h3 := mul_le_mul_of_nonneg_left (hb' n) hr.1
  linarith

noncomputable def germInProof_5 (p q : Germ G z) (r : ℝ) : Germ G z :=
  ⟨fun n => G.aMemIntermediateField (p.1 n) (q.1 n) (projIccZeroLeOne r), mulLeB_2 G z p q r⟩

theorem mulLeB (p : P) (t : ℝ) : ∃ b, ∀ n : ℕ, n * G.d z (G.aMemIntermediateField z p (projIccZeroLeOne (t / n))) ≤ b := by
  refine ⟨|t| * G.d z p, fun n => ?_⟩
  rw [mulIdentity_108 G z p (mulGt_22 _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (G.valueNonneg_14 ..)
  refine (mul_le_mul_of_nonneg_left (coeProjIccMaxLeLe _) (Nat.cast_nonneg n)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [abs_div, Nat.abs_cast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]

noncomputable def mvPolynomialEqLam (p : P) (t : ℝ) : Germ G z := ⟨fun n => G.aMemIntermediateField z p (projIccZeroLeOne (t / n)), mulLeB G z p t⟩

def dataAt (n : ℕ) : TensorValuation (Germ G z) := (G.comapSubmodule fun p : Germ G z => p.1 n).evalIff n (Nat.cast_nonneg n)

theorem dataAtEqMul (n : ℕ) (p q : Germ G z) : (dataAt G z n).d p q = n * G.d (p.1 n) (q.1 n) := by
  rw [dataAt, TensorValuation.evalIffEqMul, TensorValuation.comapSubmoduleIdentity_4]

theorem iccDistinct {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, (n : ℝ) ≠ 0 ∧ t / n ∈ Set.Icc (0 : ℝ) 1 := by
  refine Nat.hyperfilter_le_atTop ?_
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ).eventually_gt_atTop t] with n hn
  have h0 : (0 : ℝ) < n := ht.trans_lt hn
  exact ⟨h0.ne', div_nonneg ht h0.le, (div_le_one h0).2 hn.le⟩

def SmulBoxSpanDisjointUnionRightData {Q : Type} (G₁ : TensorValuation Q) (mvPolynomialEqLam : P → ℝ → Q) : Prop :=
  ∀ p p' s t, 0 ≤ s → 0 ≤ t → Tendsto (fun n : ℕ => n * G.d (G.aMemIntermediateField z p (s / n)) (G.aMemIntermediateField z p' (t / n)))
    (hyperfilter ℕ) (𝓝 (G₁.d (mvPolynomialEqLam p s) (mvPolynomialEqLam p' t)))

theorem blowupImpl : ∃ (Q : Type) (G₁ : IccMaxData Q) (mvPolynomialEqLam : P → ℝ → Q), (∀ O, G.distLeAdd O → G₁.distLeAdd O) ∧
    (∀ x : LabelledTensor P, G₁.val { x with y := fun v => mvPolynomialEqLam (x.y v) 1 } ≤ G.val x) ∧ SmulBoxSpanDisjointUnionRightData G z G₁.toTensorValuation mvPolynomialEqLam := by
  obtain ⟨F, hF, hmodImpl⟩ := TensorValuation.existsTendstoFilter (hyperfilter ℕ) (dataAt G z) fun p q => by
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b', hb'⟩ := q.2
    refine ⟨b + b', Eventually.of_forall fun n => ?_⟩
    have t := mul_le_mul_of_nonneg_left (G.addBound_12 (p.1 n) z (q.1 n)) (Nat.cast_nonneg (α := ℝ) n)
    rw [G.orCommEq (p.1 n) z] at t
    rw [dataAtEqMul]
    linarith [hb n, hb' n]
  have hd := TensorValuation.tendstoGt_3 hF
  have hExpIdentity_4 : ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1, F.d p (germInProof_5 G z p q r) = r * F.d p q ∧
      F.d (germInProof_5 G z p q r) q = (1 - r) * F.d p q := fun p q r hr => by
    refine ⟨tendsto_nhds_unique (hd _ _) (((hd p q).const_mul r).congr fun n => ?_),
      tendsto_nhds_unique (hd _ _) (((hd p q).const_mul (1 - r)).congr fun n => ?_)⟩
    · simp only [dataAtEqMul, germInProof_5, rIdentity_13 hr, mulIdentity_108 G _ _ hr]; ring
    · simp only [dataAtEqMul, germInProof_5, rIdentity_13 hr, mulIdentity_118 G _ _ hr]; ring
  refine ⟨Germ G z, ⟨F, germInProof_5 G z, hExpIdentity_4⟩, mvPolynomialEqLam G z, fun O hO => ?_, fun x => ?_, fun p p' s t hs ht => ?_⟩
  · exact hmodImpl O (Eventually.of_forall fun n => TensorValuation.distLeAdd.evalIff (TensorValuation.distLeAdd.comapSubmodule hO _) _ _)
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [iccDistinct zero_le_one] with n ⟨hn, hr⟩
    have h := G.evalLePow x.T (fun _ => z) x.y (fun v => G.aMemIntermediateField z (x.y v) (1 / n)) hr fun v => G.hIccEqMul _ _ _ hr
    rw [G.const x.T (fun _ => z) fun _ _ => rfl, mul_zero, zero_add] at h
    have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul] at h'
    refine le_of_eq_of_le ?_ h'
    show n * G.val (labelledTensor x.T fun v => G.aMemIntermediateField z (x.y v) (projIccZeroLeOne (1 / n))) = _
    rw [rIdentity_13 hr]
  · refine (hd (mvPolynomialEqLam G z p s) (mvPolynomialEqLam G z p' t)).congr' ?_
    filter_upwards [iccDistinct hs, iccDistinct ht] with n hs' ht'
    simp only [dataAtEqMul, mvPolynomialEqLam, rIdentity_13 hs'.2, rIdentity_13 ht'.2]

namespace SmulBoxSpanDisjointUnionRightData
variable {G z} {Q : Type} {G₁ : TensorValuation Q} {mvPolynomialEqLam : P → ℝ → Q} (h : SmulBoxSpanDisjointUnionRightData G z G₁ mvPolynomialEqLam)
include h

theorem mulIdentity_261 (p : P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : G₁.d (mvPolynomialEqLam p s) (mvPolynomialEqLam p t) = |s - t| * G.d z p := by
  refine tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [iccDistinct hs, iccDistinct ht] with n hs' ht'
  rw [mulIdentity_52 G z p hs'.2 ht'.2, ← sub_div, abs_div, Nat.abs_cast]
  field_simp [hs'.1]

theorem mulIdentity_276 (p p' : P) {t : ℝ} (ht : 0 ≤ t) : G₁.d (mvPolynomialEqLam p 0) (mvPolynomialEqLam p' t) = t * G.d z p' := by
  refine tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [iccDistinct ht] with n ht'
  rw [zero_div, addBoundEq _ (leftMemIccZeroLeOneEq G z p), mulIdentity_108 G z p' ht'.2]
  field_simp [ht'.1]

theorem leOfTendstoZeroLeOneLe (p p' : P) : G₁.d (mvPolynomialEqLam p 1) (mvPolynomialEqLam p' 1) ≤ G.d p p' := by
  refine le_of_tendsto (h p p' 1 1 zero_le_one zero_le_one) ?_
  filter_upwards [iccDistinct zero_le_one] with n ⟨hn, hr⟩
  refine (mul_le_mul_of_nonneg_left (mulBoundInProof_82 G z p p' hr) (Nat.cast_nonneg n)).trans_eq ?_
  field_simp

theorem addIdentity_203 {a b : P} (hab : G.d a b = G.d z a + G.d z b) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G₁.d (mvPolynomialEqLam a s) (mvPolynomialEqLam b t) = s * G.d z a + t * G.d z b := by
  refine tendsto_nhds_unique (h a b s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [iccDistinct hs, iccDistinct ht] with n hs' ht'
  have t1 := G.addBound_12 (G.aMemIntermediateField z a (s / n)) z (G.aMemIntermediateField z b (t / n))
  have t2 := G.addBound_12 a (G.aMemIntermediateField z a (s / n)) b
  have t3Impl := G.addBound_12 (G.aMemIntermediateField z a (s / n)) (G.aMemIntermediateField z b (t / n)) b
  rw [G.orCommEq _ z, mulIdentity_108 G z a hs'.2, mulIdentity_108 G z b ht'.2] at t1
  rw [G.orCommEq a (G.aMemIntermediateField ..), mulIdentity_118 G z a hs'.2] at t2
  rw [mulIdentity_118 G z b ht'.2] at t3Impl
  have he : G.d (G.aMemIntermediateField z a (s / n)) (G.aMemIntermediateField z b (t / n)) = s / n * G.d z a + t / n * G.d z b := by linarith
  rw [he]
  field_simp [hs'.1]

theorem powBoundInProof_286 (p q : P) {s t e : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : Tendsto (fun n : ℕ => n * (G.d q (G.aMemIntermediateField z p (t / n)) - G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (mvPolynomialEqLam q s) (mvPolynomialEqLam p t) ^ 2 ≤ (t * G.d z p) ^ 2 + 2 * (s * G.d z q) * e + (s * G.d z q) ^ 2 := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hlim := ((((hinv.const_mul s).const_sub 1).mul_const ((t * G.d z p) ^ 2)).add
    ((((he.pow 2).mul hinv).add (he.const_mul (2 * G.d z q))).const_mul s)).add_const ((s * G.d z q) ^ 2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hlim ?_).trans_eq (by ring)
  filter_upwards [iccDistinct hs, iccDistinct ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have hcnImpl := mul_le_mul_of_nonneg_left (powBoundInProof_171 G z q hs' (G.aMemIntermediateField z p (t / n))) (sq_nonneg (n : ℝ))
  rw [mulIdentity_108 G z p ht'] at hcnImpl
  rw [mul_pow]
  refine hcnImpl.trans_eq ?_
  field_simp
  ring

end SmulBoxSpanDisjointUnionRightData

end SubNonnegConvexOnTheory

end ArithmeticProofFramework
