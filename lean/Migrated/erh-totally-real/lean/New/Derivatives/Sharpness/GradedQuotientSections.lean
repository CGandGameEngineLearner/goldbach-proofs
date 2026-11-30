import New.Derivatives.Sharpness.QuotientSectionExpansions
import Lib.General.Geometry.ProjectiveSpace

/-!
# Graded formal germs of sections of the quotient line

The degree-`n` space is the image of the actual global sections of the
`n`-th tensor power, in one frame repeated in all tensor factors.
-/

noncomputable section

namespace New.LevelPrimeJetImage

open CategoryTheory AlgebraicGeometry IntegralSectionJets JetModuleCriterion

variable {σ k : Type} [CommRing k] [Fintype σ]

/-- Restriction of formal functions to the finite infinitesimal neighbourhood. -/
def seriesOnJet (d : ℕ) : MvPowerSeries σ k →+* JetRing σ k d where
  toFun v := Ideal.Quotient.mk _ (v.truncTotal (d+1))
  map_zero' := by simp
  map_one' := by simp [MvPowerSeries.truncTotal_one]
  map_add' _ _ := by simp
  map_mul' f g := by
    apply (jetRingCoeffs_bijective d).1
    funext a
    change ((f*g).truncTotal (d+1)).coeff a.1 =
      (f.truncTotal (d+1) * g.truncTotal (d+1)).coeff a.1
    rw [MvPowerSeries.coeff_truncTotal _ (Nat.lt_succ_of_le a.2),
      MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul _ _ (Nat.lt_succ_of_le a.2)]

theorem jetRingCoeffs_seriesOnJet (d : ℕ) (v : MvPowerSeries σ k) :
    jetRingCoeffs d (seriesOnJet d v) = jetTrunc d v :=
  funext fun a ↦ MvPowerSeries.coeff_truncTotal _ (Nat.lt_succ_of_le a.2)

variable {Q : Over (Spec (CommRingCat.of k))} {ι : Type} (M : LineBundle Q.left ι)
  (i : ι) (t : (n : ℕ) → Over.mk (specMap (algebraMap k (JetRing σ k n))) ⟶ Q)
  (ht : ∀ n, LandsIn (t n).left (M.opens i))
  (step : ∀ n, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ k) (n+1)) ≫
      (t (n+1)).left = (t n).left)

include ht step in
theorem seriesOnJet_sectionExpansion (d : ℕ) (s : M.H0 k) :
    seriesOnJet d (sectionExpansion M i t s) = sectionOnJet M i (t d) s :=
  (jetRingCoeffs_bijective d).1 ((jetRingCoeffs_seriesOnJet ..).trans
    (jetTrunc_sectionExpansion M i t ht step d s))

private theorem seriesOnJet_ext {f g : MvPowerSeries σ k} (h : ∀ d, seriesOnJet d f = seriesOnJet d g) :
    f = g := by
  ext a
  exact congrFun ((jetRingCoeffs_seriesOnJet a.degree f).symm.trans <|
    (congrArg (jetRingCoeffs a.degree) (h _)).trans (jetRingCoeffs_seriesOnJet a.degree g)) ⟨a, le_rfl⟩

private theorem landsPow {P : Scheme} (u : P ⟶ Q.left) {m : ℕ} (j : Fin m → ι) :
    LandsIn u ((M.pow m).opens j) ↔ ∀ a, LandsIn u (M.opens (j a)) :=
  landsIn_iInf u

/-- The canonical product on sections of actual tensor powers of the quotient line. -/
def powSectionProduct {a b : ℕ} (s : (M.pow a).H0 k) (v : (M.pow b).H0 k) :
    (M.pow (a+b)).H0 k := by
  let l (j : Fin (a+b) → ι) := fun c ↦ j (Fin.castAdd b c)
  let r (j : Fin (a+b) → ι) := fun c ↦ j (Fin.natAdd a c)
  have cover {P : Scheme} (u : P ⟶ Q.left) (j : Fin (a+b) → ι) :
      LandsIn u ((M.pow (a+b)).opens j) ↔
        LandsIn u ((M.pow a).opens (l j)) ∧ LandsIn u ((M.pow b).opens (r j)) := by
    simp only [landsPow]
    exact Fin.forall_fin_add _
  refine ⟨fun j B x ↦ s.val (l j) B x * v.val (r j) B x, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro j B C φ x hx
    obtain ⟨hl, hr⟩ := (cover x j).1 hx
    dsimp only
    rw [s.prop.1.1 (l j) φ x hl, v.prop.1.1 (r j) φ x hr, map_mul]
  · intro j j' B x hj hj'
    obtain ⟨hl, hr⟩ := (cover x j).1 hj
    obtain ⟨hl', hr'⟩ := (cover x j').1 hj'
    dsimp only
    rw [s.prop.1.2 (l j) (l j') B x hl hl', v.prop.1.2 (r j) (r j') B x hr hr']
    simp [LineBundle.pow, Fin.prod_univ_add, l, r, mul_mul_mul_comm]
  · intro j B x hj
    dsimp only
    by_cases hl : LandsIn x ((M.pow a).opens (l j))
    · rw [v.prop.2 _ _ _ (fun hr ↦ hj ((cover x j).2 ⟨hl, hr⟩)), mul_zero]
    · rw [s.prop.2 _ _ _ hl, zero_mul]

private def zeroPowerOne : (M.pow 0).H0 k := by
  refine ⟨fun _ _ _ ↦ 1, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro _ _ _ _ _ _; simp
  · intro _ _ _ _ _ _; simp [LineBundle.pow, Fintype.prod_empty]
  · intro j B x hx
    exact (hx ((landsPow M x j).2 fun a ↦ a.elim0)).elim

/-- Carbon-9's graded module in the actual quotient frame. -/
def quotientGerms (n : ℕ) : Submodule k (MvPowerSeries σ k) :=
  LinearMap.range (sectionExpansion (M.pow n) (fun _ ↦ i) t)

include ht step in
theorem quotientGerms_one : 1 ∈ quotientGerms M i t 0 := by
  refine ⟨zeroPowerOne M, seriesOnJet_ext fun d ↦ ?_⟩
  rw [map_one, seriesOnJet_sectionExpansion _ _ t (fun n ↦
    (landsPow M _ _).2 fun _ ↦ ht n) step]
  rfl

include ht step in
theorem quotientGerms_mul {a b : ℕ} {f g : MvPowerSeries σ k}
    (hf : f ∈ quotientGerms M i t a) (hg : g ∈ quotientGerms M i t b) :
    f*g ∈ quotientGerms M i t (a+b) := by
  obtain ⟨s, rfl⟩ := hf
  obtain ⟨v, rfl⟩ := hg
  refine ⟨powSectionProduct M s v, seriesOnJet_ext fun d ↦ ?_⟩
  have hpow (m n : ℕ) : LandsIn (t n).left ((M.pow m).opens fun _ ↦ i) :=
    (landsPow M _ _).2 fun _ ↦ ht n
  rw [map_mul, seriesOnJet_sectionExpansion _ _ t (hpow _) step,
    seriesOnJet_sectionExpansion _ _ t (hpow _) step, seriesOnJet_sectionExpansion _ _ t (hpow _) step]
  rfl

open MvPowerSeries in
/-- A nonsingular first derivative gives formal inverse parameters. Recover
each coefficient from the finite jet at its own degree. Bijectivity on every
finite jet space makes these independent choices compatible. -/
theorem exists_left_subst_of_unit_linearPart {σ k : Type} [Fintype σ] [DecidableEq σ] [Field k]
    (T : σ → MvPowerSeries σ k) (hT : ∀ z, constantCoeff (T z) = 0)
    (hJ : IsUnit (Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (T i)).det) :
    ∃ V : σ → MvPowerSeries σ k, (∀ i, constantCoeff (V i) = 0) ∧
      ∀ i, (V i).subst T = X i := by
  classical
  let A (d : ℕ) : JetSpace σ d k →ₗ[k] JetSpace σ d k :=
    ∑ a : JetIdx σ d, (LinearMap.proj a).smulRight (jetFrameBasis d 1 T a)
  have sub (d : ℕ) (F : MvPowerSeries σ k) :
      A d (jetTrunc d F) = jetTrunc d (F.subst T) := by
    have eqn := jetFrameMap_eq_sum_basis (K := k) d 1 hT F
    simpa [A, jetFrameMap, LinearMap.smulRight_apply, jetTrunc_apply] using eqn.symm
  have full (d : ℕ) : Function.Surjective (jetFrameMap (R := k) d 1 hT) := by
    apply LinearMap.range_eq_top.mp
    change jetFrameLattice (R := k) d 1 hT = ⊤
    rw [jetFrameLattice_eq_integralJetSpace_of_truncUnit d hT (f_int := 1) (by simp)
      (by simp) hT (by simp) hJ]
    exact eq_top_iff.2 fun v _ a _ ↦ ⟨v a, rfl⟩
  have raw (d : ℕ) (v : JetSpace σ d k) : ∃ F : MvPowerSeries σ k, jetTrunc d (F.subst T) = v := by
    obtain ⟨F, eqn⟩ := full d v
    exact ⟨F, by simpa [jetFrameMap] using eqn⟩
  have inj (d) : Function.Injective (A d) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).2
    intro v
    obtain ⟨F, hF⟩ := raw d v
    exact ⟨jetTrunc d F, (sub d F).trans hF⟩
  choose F hF using fun (i : σ) d ↦ raw d (jetTrunc d (X i))
  have compat (i : σ) {d e : ℕ} (de : d ≤ e) :
      jetTrunc d (F i d) = jetTrunc d (F i e) := by
    apply inj d
    rw [sub, sub, hF]
    funext a
    exact (congrFun (hF i e) ⟨a.1, a.2.trans de⟩).symm
  let V (i : σ) : MvPowerSeries σ k := fun a ↦ coeff a (F i a.degree)
  have trunc (i : σ) (d) : jetTrunc d (V i) = jetTrunc d (F i d) := by
    funext a
    exact congrFun (compat i a.2) ⟨a.1, le_rfl⟩
  have eqn (i : σ) (d) : jetTrunc d ((V i).subst T) = jetTrunc d (X i) := by
    rw [← sub, trunc, sub, hF]
  refine ⟨V, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hx : jetTrunc 0 (X i : MvPowerSeries σ k) = 0 := by
      funext a
      have ha : a.1 = 0 := a.1.degree_eq_zero_iff.mp (Nat.le_zero.mp a.2)
      simp [jetTrunc_apply, ha]
    have hz : jetTrunc 0 (V i) = 0 := inj 0 (by rw [sub, eqn, hx, map_zero])
    exact congrFun hz ⟨0, by simp⟩
  · ext a
    exact congrFun (eqn i a.degree) ⟨a, le_rfl⟩

end New.LevelPrimeJetImage

end
