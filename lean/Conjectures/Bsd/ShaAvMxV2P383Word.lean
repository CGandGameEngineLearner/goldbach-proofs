import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ClosureShaAvMxBaseV1
import Conjectures.Bsd.ClosureShaAvMxV2
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U08MxRiCoreB
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U11MxConeEvalB
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U12MxPathCoreB
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U20BgKitsBridge
import Conjectures.Bsd.ShaAvCoarsePoincareDescent.M03PoincareDescent
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.AdelicN

/-!
# Proof of `Conjectures.Bsd.ShaAvMxV2.WordKitV2` (`p383` Task 2/8)

Ports `OAI/NumberTheory/ShaAV/MX/RI/{Approx,Cramer,Axis,WordProof}.lean` directly on top
of the merged `ShaAvMxP281M1PathAdm.{U08MxRiCoreB,U11MxConeEvalB,U12MxPathCoreB}`,
`ShaAvCoarsePoincareDescent.M03PoincareDescent`, and
`ShaAvApproxP257GlueStageTwo.AdelicN`, with the verbatim `SAV` <-> `ShaAvApproxBaseV1` /
`ShaAvMxBaseV1` equivalence from `ShaAvMxV2P383Eval`.

Zero placeholders, zero custom axioms, zero custom tactics, standard axioms only.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/
noncomputable section
namespace Conjectures.Bsd.ShaAvMxV2P383WordPf
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
open Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.RI
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvMxBaseV1
open Conjectures.Bsd.ShaAvMxV2
open Conjectures.Bsd.ShaAvMxU
open Conjectures.Bsd.ShaAvMxU.BgKitsBridge
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo
open MvPowerSeries Filter Real

/-! ## Local slack helpers matching `ShaAvMxP281M1PathAdm` -/
private lemma le_alg_sub (K : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField K] :
    K ≤ alg := fun c hc => by
  obtain ⟨Q, hQ0, hQx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨c, hc⟩ : K)
  exact mem_algebraicClosure_iff.mpr ⟨Q, hQ0, by
    have := congrArg K.val hQx
    simpa [Polynomial.aeval_def] using this⟩
private lemma exists_inv_cost (K : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField K]
    {S : Set Nat.Primes} (hS : S.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ}, 0 ≤ a → ∀ {x : ℂ},
      SAV.MX.Short K S a x → SAV.MX.Short K Set.univ (C * a) x⁻¹ := by
  classical
  let PPlace := ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.Place
  let pplace := ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.place
  let Good (v : PPlace K) :=
    ∀ (a : ℝ) (x : K), SAV.MX.Short K S a x → v.abs x ≤ 1
  have hg : ∀ᶠ v in cofinite, Good v := by
    rw [ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.cofinite_place_iff]
    have hs : ∀ᶠ p in cofinite, p ∉ S := by simpa [eventually_cofinite]
    filter_upwards [hs] with p hp e a x hx
    change (ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.place K (.fin e)).abs x ≤ 1
    rw [ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.place_abs]
    exact hx.integral e hp
  rw [eventually_cofinite] at hg
  let s := hg.toFinset
  refine ⟨s.card, by positivity, ?_⟩
  intro a ha x hx
  refine ⟨K.inv_mem hx.mem, fun _ hp => (hp trivial).elim, fun w => ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0, exp_nonneg]
  let y : K := ⟨x, hx.mem⟩
  let l (v : PPlace K) := log (v.abs y)
  let b (v : PPlace K) := if v ∈ s then a else 0
  have hl : ∀ᶠ v in cofinite, l v = 0 :=
    ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.cofinite_log y
  have sb : Function.support b ⊆ (s : Set (PPlace K)) :=
    fun v hv => by_contra fun h => hv (ite_eq_right h)
  have hb : ∀ᶠ v in cofinite, b v = 0 := s.finite_toSet.subset sb
  rw [map_inv₀, ← log_le_iff_le_exp (inv_pos.mpr (w.v.pos hx0)), log_inv]
  calc
    -log (w.v x) ≤ b (pplace K w) - l (pplace K w) := by
      unfold l b
      have hpa : (pplace K w).abs y = w.v x :=
        ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.place_abs w y
      rw [hpa, le_sub_iff_add_le, neg_add_cancel]
      split <;> positivity
    _ ≤ ∑ᶠ v, (b v - l v) := by
      apply single_le_finsum (pplace K w) (f := fun v => b v - l v)
      · change ∀ᶠ v in cofinite, b v - l v = 0
        filter_upwards [hb, hl] with v hv hv' using by rw [hv, hv', sub_zero]
      · intro v
        rw [sub_nonneg]
        unfold b l
        split
        · obtain ⟨w', rfl⟩ :=
            ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.place_surjective K v
          have hpa : (pplace K w').abs y = w'.v x :=
            ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.place_abs w' y
          rw [hpa]
          exact (log_le_iff_le_exp (w'.v.pos hx0)).mpr (hx.bound w')
        · rename_i hv
          have h : Good v := by simpa [s] using hv
          exact log_nonpos (v.abs.nonneg _) (h a y hx)
    _ = _ := by
      have : ∑ᶠ v, l v = 0 :=
        ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.finsum_log _
      rw [finsum_sub_distrib hb hl, this, sub_zero, finsum_eq_sum_of_support_subset _ sb]
      simpa using Finset.sum_congr (rfl : s = s) (g := fun _ => a)
        (show ∀ v ∈ s, b v = a from fun _ hv => ite_eq_left hv)
private lemma cofinite_integral {K : OAI.NumberTheory.ShaFiniteness.Amb} [NumberField K]
    {x : ℂ} (hx : x ∈ K) :
    ∀ᶠ p in cofinite, ∀ e : Pad p, (World.fin e).v x ≤ 1 := by
  filter_upwards [ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.cofinite_place_iff.mp
    (ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.cofinite_log (⟨x, hx⟩ : K))] with p hp e
  by_cases hx0 : x = 0
  · simp [hx0]
  specialize hp e
  rw [ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.place_abs] at hp
  rw [← exp_zero, ← log_le_iff_le_exp ((World.fin e).v.pos hx0)]
  exact hp.le
private lemma approx_unit {K : OAI.NumberTheory.ShaFiniteness.Amb} [NumberField K]
    {A : ℝ} (ha : 0 ≤ A) (f : (p : Nat.Primes) → Pad p → ℂ)
    (hk : ∀ p e, f p e ∈ K)
    (hb : ∀ p e, (World.fin e).v (f p e) ≤ exp A)
    (hf : ∀ᶠ p in cofinite, ∀ e, (World.fin e).v (f p e) ≤ 1) :
    ∃ x : ℂ, SAV.MX.Short K Set.univ (A + |ShaAvApproxBaseV1.adelicCost K|) x ∧
      ∀ p e, Adelic.IsRep K e → (World.fin e).v (x - f p e) ≤ 1 := by
  classical
  rw [eventually_cofinite] at hf
  obtain ⟨x, hx, hx', hxa⟩ := Adelic.adelic_target K hf.toFinset 0 f fun p _ e _ =>
    (show K ≤ K ⊔ ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.padQ e from le_sup_left)
      (hk p e)
  have hm p e (he : Adelic.IsRep K e) : (World.fin e).v (x - f p e) ≤ 1 := by
    by_cases hp : p ∈ hf.toFinset
    · simpa [W.v_fin] using hx p hp e he
    · have hv := hx' p hp
        (ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.padRes K e)
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hp
      rw [sub_eq_add_neg]
      exact (Ultra.na ..).trans (max_le hv (by simpa using hp e))
  refine ⟨x, ⟨x.2, fun _ hp => (hp trivial).elim, ?_⟩, hm⟩
  rintro (g | @⟨p, e⟩)
  · let σ : ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.Arch K :=
      g.toRingHom.comp K.val.toRingHom
    apply le_trans (hxa σ)
    refine exp_le_exp.mpr ?_
    simpa using (le_abs_self (ShaAvApproxBaseV1.adelicCost K)).trans (le_add_of_nonneg_left ha)
  · obtain ⟨d, hd, hd'⟩ := Adelic.exists_rep K e
    rw [W.v_fin, hd' x x.property, ← W.v_fin]
    apply le_trans (b := exp A) _ (exp_le_exp.mpr (le_add_of_nonneg_right (abs_nonneg _)))
    rw [← sub_add_cancel (x : ℂ) (f p d)]
    exact (Ultra.na ..).trans (max_le ((hm p d hd).trans (one_le_exp ha)) (hb p d))

/-! ## Short right inverse by Cramer's rule (MX.RI.Cramer) -/
section Cramer
open Matrix
variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ]
variable {K : OAI.NumberTheory.ShaFiniteness.Amb} {S : Set Nat.Primes} {a : ℝ}
private lemma cramer_minor (A : Matrix ι κ ℂ) (D : Matrix κ ι ℂ) (h : A * D = 1) :
    ∃ r : ι → κ, (A.submatrix id r).det ≠ 0 := by
  by_contra! hzero
  let F := (detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap
  apply one_ne_zero (α := ℂ)
  calc
    1 = F (A * D)ᵀ := by
      change 1 = (A * D)ᵀ.det
      rw [det_transpose, h, det_one]
    _ = F (fun j => ∑ k, D k j • Aᵀ k) := by
      congr 1; funext j i
      simp only [transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    _ = 0 := by
      rw [F.map_sum (fun j k => D k j • Aᵀ k)]
      apply Finset.sum_eq_zero
      intro r _
      rw [F.map_smul_univ (fun j => D (r j) j) (fun j => Aᵀ (r j))]
      change _ • (A.submatrix id r)ᵀ.det = 0
      rw [det_transpose, hzero, smul_zero]
private lemma cramer_preinverse (ha : 1 ≤ a) (hi : (Fintype.card ι : ℝ) ≤ a)
    (A : Matrix ι κ ℂ) (hA : Affordable K S a A) (hr : ∃ D : Matrix κ ι ℂ, A * D = 1) :
    ∃ (d : ℂ) (B : Matrix κ ι ℂ), d ≠ 0 ∧
      SAV.MX.Short K S (2 * a ^ 2) d ∧ Affordable K S (3 * a ^ 2) B ∧ A * B = d • 1 := by
  classical
  obtain ⟨D, hD⟩ := hr
  obtain ⟨r, hr⟩ := cramer_minor A D hD
  let M := A.submatrix id r
  have hM : Affordable K S a M := fun i j => hA i (r j)
  let U : Matrix κ ι ℂ := Matrix.of fun k i => if k = r i then 1 else 0
  have hU : Affordable K S 0 U := fun k i => by
    simp only [U, of_apply]; split
    · exact SAV.MX.Short.one
    · exact SAV.MX.Short.zero
  have hm : A * U = M := by ext i j; simp [Matrix.mul_apply, U, M]
  have hic : (Fintype.card ι : ℝ) ≤ Real.exp a :=
    hi.trans (by linarith [Real.add_one_le_exp a])
  refine ⟨M.det, U * M.adjugate, hr, hM.det hi, ?_, ?_⟩
  · exact (hU.mul (hM.adjugate hi) hic).mono (by nlinarith)
  · rw [← Matrix.mul_assoc, hm, mul_adjugate]
private def cramer_repair (d : ℂ) (A : Matrix ι κ ℂ) (B Z : Matrix κ ι ℂ) : Matrix κ ι ℂ :=
  d • Z + B * (d⁻¹ • (1 : Matrix ι ι ℂ) - A * Z)
private lemma mul_cramer_repair {d : ℂ} (hd : d ≠ 0) {A : Matrix ι κ ℂ} {B : Matrix κ ι ℂ}
    (hB : A * B = d • 1) (Z : Matrix κ ι ℂ) :
    A * cramer_repair d A B Z = 1 := by
  rw [cramer_repair, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hB, Matrix.smul_mul,
    Matrix.one_mul, smul_sub, smul_smul, mul_inv_cancel₀ hd, one_smul, add_sub_cancel]
private lemma int_cramer_repair {w : World} [Ultra w.v]
    {d : ℂ} (hd : d ≠ 0) (hd' : w.v d ≤ 1)
    {A : Matrix ι κ ℂ} (hA : IntAt w A)
    {B Y Z : Matrix κ ι ℂ} (hB : IntAt w B)
    (hy : A * Y = 1) (hY : IntAt w Y) (he : IntAt w (Z - d⁻¹ • Y)) :
    IntAt w (cramer_repair d A B Z) := by
  have he' : IntAt w (d⁻¹ • Y - Z) := by
    rw [← neg_sub]; intro i j
    rw [Matrix.neg_apply, AbsoluteValue.map_neg]
    exact he i j
  apply IntAt.add
  · have hz := (he.smul hd').add hY
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hd, one_smul, sub_add_cancel] at hz
    exact hz
  · have hz := hA.mul he'
    rw [Matrix.mul_sub, Matrix.mul_smul, hy] at hz
    exact hB.mul hz
private lemma cost_cramer_repair (ha : 1 ≤ a)
    (hi : (Fintype.card ι : ℝ) ≤ Real.exp a)
    (hk : (Fintype.card κ : ℝ) ≤ Real.exp a)
    {d : ℂ} (hd : SAV.MX.Short K S a d) (he : SAV.MX.Short K S a d⁻¹)
    {A : Matrix ι κ ℂ} (hA : Affordable K S a A)
    {B Z : Matrix κ ι ℂ} (hB : Affordable K S a B) (hZ : Affordable K S a Z) :
    Affordable K S (7 * a) (cramer_repair d A B Z) := by
  have h : Affordable K S (4 * a) (d⁻¹ • (1 : Matrix ι ι ℂ) - A * Z) :=
    ((Affordable.one.smul he |>.mono (by linarith)).sub (hA.mul hZ hk)).mono (by linarith)
  exact (((hZ.smul hd).mono (by linarith)).add (hB.mul h hi)).mono (by linarith)

omit [Fintype ι] in
private lemma approx_matrix [NumberField K] {d : ℂ}
    (ha : 0 ≤ a) (hd : SAV.MX.Short K Set.univ a d⁻¹)
    (A : Matrix ι κ ℂ)
    (hl : ∀ p ∉ S, ∀ e : Pad p,
      SAV.MX.HasRI (fun x => x ∈ K ∧ (World.fin e).v x ≤ 1) A) :
    ∃ Z : Matrix κ ι ℂ,
      Affordable K Set.univ (a + |ShaAvApproxBaseV1.adelicCost K|) Z ∧
      ∀ p ∉ S, ∀ e : Pad p, Adelic.IsRep K e →
        ∃ Y : Matrix κ ι ℂ, A * Y = 1 ∧ IntAt (.fin e) Y ∧ IntAt (.fin e) (Z - d⁻¹ • Y) := by
  classical
  have hex p (e : Pad p) :
      ∃ Y : Matrix κ ι ℂ, (p ∉ S → A * Y = 1) ∧
        ∀ k i, Y k i ∈ K ∧ (World.fin e).v (Y k i) ≤ 1 := by
    by_cases hp : p ∈ S
    · exact ⟨0, fun h => (h hp).elim, fun _ _ => ⟨K.zero_mem, by simp⟩⟩
    · obtain ⟨Y, hY, h⟩ := hl p hp e
      exact ⟨Y, fun _ => hY, h⟩
  choose Y hY h using hex
  have happ (k : κ) (i : ι) :
      ∃ z, SAV.MX.Short K Set.univ (a + |ShaAvApproxBaseV1.adelicCost K|) z ∧
        ∀ p (e : Pad p), Adelic.IsRep K e → (World.fin e).v (z - d⁻¹ * Y p e k i) ≤ 1 := by
    apply approx_unit ha
    · exact fun p e => K.mul_mem hd.mem (h p e k i).1
    · intro p e
      rw [map_mul]
      exact (mul_le_of_le_one_right ((World.fin e).v.nonneg _) (h p e k i).2).trans (hd.bound _)
    · filter_upwards [cofinite_integral hd.mem] with p hp e
      rw [map_mul]
      exact mul_le_one₀ (hp e) ((World.fin e).v.nonneg _) (h p e k i).2
  choose Z hZ hZ' using happ
  exact ⟨Matrix.of Z, hZ, fun p hp e he =>
    ⟨Y p e, hY p e hp, fun k i => (h p e k i).2, fun k i => hZ' k i p e he⟩⟩

private theorem short_right_inverse (K : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField K]
    {S : Set Nat.Primes} (hS : S.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ],
      ∀ a : ℝ, 1 ≤ a →
      (Fintype.card ι : ℝ) ≤ a → (Fintype.card κ : ℝ) ≤ Real.exp a →
      ∀ A : Matrix ι κ ℂ,
        Affordable K S a A →
        (∃ D : Matrix κ ι ℂ, A * D = 1) →
        (∀ p ∉ S, ∀ e : ℂ ≃+* Cp p,
          SAV.MX.HasRI (fun x => x ∈ K ∧ (World.fin e).v x ≤ 1) A) →
        SAV.MX.HasRI (SAV.MX.Short K S (C * a ^ 2)) A := by
  obtain ⟨c, hc, inv⟩ := exists_inv_cost K hS
  let C := 3 + 2 * c + |ShaAvApproxBaseV1.adelicCost K|
  refine ⟨7 * C, by unfold C; positivity, ?_⟩
  intro ι κ _ _ _ a ha hi hk A hA hr hl
  obtain ⟨d, B, hne, hd, hB, hAB⟩ := cramer_preinverse ha hi A hA hr
  have hd' := inv (by positivity) hd
  obtain ⟨Z, hZ, hZ'⟩ := approx_matrix (by positivity) hd' A hl
  have hcost : Affordable K Set.univ (7 * C * a ^ 2) (cramer_repair d A B Z) := by
    have hu : 3 * a ^ 2 ≤ C * a ^ 2 :=
      mul_le_mul_of_nonneg_right
        (by unfold C; linarith [abs_nonneg (ShaAvApproxBaseV1.adelicCost K)]) (sq_nonneg _)
    have ha' : a ≤ C * a ^ 2 := le_trans (by nlinarith) hu
    have hv : c * (2 * a ^ 2) + |ShaAvApproxBaseV1.adelicCost K| ≤ C * a ^ 2 := by
      have h1 : 1 ≤ a ^ 2 := one_le_pow₀ ha
      unfold C
      nlinarith only [h1, mul_nonneg (abs_nonneg (ShaAvApproxBaseV1.adelicCost K)) (sub_nonneg.mpr h1)]
    rw [mul_assoc]
    apply cost_cramer_repair (ha.trans ha')
    · exact (hi.trans ha').trans (by linarith [Real.add_one_le_exp (C * a ^ 2)])
    · exact hk.trans (Real.exp_le_exp.mpr ha')
    · exact (hd.scale le_rfl (Set.subset_univ _)).mono (by nlinarith)
    · exact hd'.mono ((le_add_of_nonneg_right (abs_nonneg _)).trans hv)
    · exact (hA.scale le_rfl (Set.subset_univ _)).mono ha'
    · exact (hB.scale le_rfl (Set.subset_univ _)).mono hu
    · exact hZ.mono hv
  refine ⟨cramer_repair d A B Z, mul_cramer_repair hne hAB Z, fun k i =>
    ⟨(hcost k i).mem, ?_, (hcost k i).bound⟩⟩
  intro p v hp
  obtain ⟨e, he, hv⟩ := Adelic.exists_rep K v
  rw [W.v_fin, hv _ (hcost k i).mem, ← W.v_fin]
  obtain ⟨_, hy, hY, he'⟩ := hZ' p hp e he
  exact int_cramer_repair hne (hd.integral e hp) (hA.intAt e hp) (hB.intAt e hp) hy hY he' k i

end Cramer

/-! ## Short axis interpolation (MX.RI.Axis) -/

section AxisSec

variable {ι σ : Type} [Fintype ι] {A : Alphabet ι σ} {z : σ} {e q : ℕ} {C : ℝ}

private def axisMat (A : Alphabet ι σ) (z : σ) (n H : ℕ) :
    Matrix (Fin (H + 1)) (Fin n → ι) ℂ :=
  Matrix.of fun i W => coeff (Finsupp.single z i.val) (∏ k, A.y (W k))

private lemma axis_coefficients (h : A.Growth C) (z : σ) (n H : ℕ) :
    Affordable A.K A.S (C * (n + H : ℝ)) (axisMat A z n H) := by
  intro i W
  refine (h.words n W (Finsupp.single z i.val)).mono ?_
  rw [Finsupp.degree_single]
  apply le_trans (sub_le_self _ (by positivity))
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) h.nonneg
  exact_mod_cast Nat.le_of_lt_succ i.isLt

private lemma axis_to_interp {n H : ℕ} {a : ℝ}
    (h : SAV.MX.HasRI (SAV.MX.Short A.K A.S a) (axisMat A z n H))
    (j : ℕ) (hj : j ≤ H) :
    ∃ f, A.Spells n a f ∧ ∀ i : ℕ, i ≤ H →
      coeff (Finsupp.single z i) f = if i = j then 1 else 0 := by
  obtain ⟨D, hD, hs⟩ := h
  let J : Fin (H + 1) := ⟨j, by omega⟩
  refine ⟨_, ⟨fun W => D W J, fun W => hs W J, rfl⟩, fun i hi => ?_⟩
  let I : Fin (H + 1) := ⟨i, by omega⟩
  simp only [map_sum, map_smul, smul_eq_mul]
  calc
    _ = (axisMat A z n H * D) I J := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    _ = _ := by simp only [hD, Matrix.one_apply, Fin.ext_iff, I, J]

private lemma basis_axis (h : A.Basis C) [NumberField A.K] (hS : A.S.Finite)
    (hr : ∀ r, SAV.MX.HasRI (· ∈ A.K) (axisMat A z (r + q) (r * e)))
    (hl : ∀ r p, p ∉ A.S → ∀ v : ℂ ≃+* Cp p,
      SAV.MX.HasRI (fun x => x ∈ A.K ∧ (World.fin v).v x ≤ 1) (axisMat A z (r + q) (r * e))) :
    ∃ L, A.Axis z e q C L := by
  obtain ⟨D, hD, hs⟩ := short_right_inverse A.K hS
  let M := (C + Fintype.card ι + 1) * (q + e + 1 : ℝ)
  refine ⟨D * M ^ 2, h, by positivity, fun r => axis_to_interp ?_⟩
  have hc := h.nonneg
  have hlo : (r + q : ℝ) + r * e + 1 ≤ (q + e + 1 : ℝ) * (r + 1) := by nlinarith
  have hu {x y : ℝ} (hx : x ≤ C + Fintype.card ι + 1) (hy : 0 ≤ y)
      (hy' : y ≤ (r + q : ℝ) + r * e + 1) : x * y ≤ M * (r + 1) := by
    unfold M; rw [mul_assoc]
    exact mul_le_mul hx (hy'.trans hlo) hy (by positivity)
  have hi : (r * e + 1 : ℝ) ≤ M * (r + 1) := by
    rw [← one_mul (r * e + 1 : ℝ)]
    exact hu (by linarith) (by positivity) (by linarith)
  rw [mul_assoc, ← mul_pow]
  apply hs _ (by nlinarith)
  · simpa using hi
  · refine (Alphabet.card_words ι (r + q)).trans (Real.exp_le_exp.mpr ?_)
    rw [Nat.cast_add]
    exact hu (by linarith) (by positivity) (by nlinarith)
  · refine (axis_coefficients h.toGrowth _ _ _).mono ?_
    push_cast
    exact hu (by linarith) (by positivity) (by nlinarith)
  · obtain ⟨Z, hZ, _⟩ := hr r
    exact ⟨Z, hZ⟩
  · exact hl r

end AxisSec

/-! ## Word interpolation at the origin (MX.RI.WordProof) -/

section WordProofSec

variable [SAV.NNData] (X : AV) (F : OAI.NumberTheory.ShaFiniteness.Amb) (S : Set Nat.Primes)

private def letters : Alphabet X.ι (Fin X.g) :=
  letI := X.add
  ⟨F, S, ((@SAV.AV.param _ X).arc 0).coord⟩

private lemma last_weight [NeZero X.g] :
    ∃ z, (@SAV.AV.wt _ X) = SAV.Taylor.weights z (@SAV.AV.e _ X) := by
  have hp := NeZero.pos X.g
  refine ⟨⟨X.g - 1, by omega⟩, ?_⟩
  funext i
  rw [SAV.AV.wt, SAV.Taylor.weights_apply]
  simp only [Fin.ext_iff, show i.val + 1 = X.g ↔ i.val = X.g - 1 by omega]

variable {X F S} {z : Fin X.g}

private lemma axis_ri (hw : (@SAV.AV.wt _ X) = SAV.Taylor.weights z (@SAV.AV.e _ X))
    {P : ℂ → Prop} (h0 : P 0) (h : @SAV.AV.JetSurj _ X P) (r : ℕ) :
    SAV.MX.HasRI P (axisMat (letters X F S) z (r + @SAV.AV.jetSlack _ X) (r * @SAV.AV.e _ X)) := by
  let := X.fin
  apply SAV.MX.HasRI.of_columns
  intro j
  obtain ⟨f, hf, hp, he⟩ := h r (Finsupp.single z j.val)
  obtain ⟨q, hq, rfl⟩ := exists_words P h0 hf hp
  refine ⟨q, hq, fun i => ?_⟩
  specialize he (Finsupp.single z i.val) (by
    rw [hw, Alphabet.wt_axis]
    exact Nat.le_of_lt_succ i.isLt)
  simp only [map_sum, map_smul, map_prod, MvPolynomial.aeval_X, smul_eq_mul,
    (Finsupp.single_injective _).eq_iff, Fin.val_inj] at he
  rw [← he]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

private lemma coord_integral {C : ℝ} (h : (letters X F S).Basis C)
    {p : Nat.Primes} (hp : p ∉ S) (v : Pad p) (i : X.ι) (d : Fin X.g →₀ ℕ) :
    letI := X.add
    ‖v (coeff d (((@SAV.AV.param _ X).arc 0).coord i))‖ ≤ 1 := by
  simpa [letters, W.v_fin] using (h.words 1 (fun _ => i) d).integral v hp

private lemma axis_build [NumberField F] [SAV.NNTheory] (hF : X.Defined F)
    (hw : (@SAV.AV.wt _ X) = SAV.Taylor.weights z (@SAV.AV.e _ X))
    (hS : S.Finite) (hgood : ∀ p ∉ S, @SAV.AV.GoodJet _ X p)
    {C : ℝ} (h : (letters X F S).Basis C) :
    ∃ L, (letters X F S).Axis z (@SAV.AV.e _ X) (@SAV.AV.jetSlack _ X) C L := by
  letI : NumberField (letters X F S).K := ‹NumberField F›
  apply basis_axis h hS
  · exact axis_ri hw F.zero_mem (SAV.NNTheory.jetSurj X hF)
  · intro r p hp v
    have hv := hgood p hp v (coord_integral h hp v) F hF
    simp only [W.v_fin]
    exact axis_ri hw ⟨F.zero_mem, by simp⟩ hv r

private def denominator (X : AV) (b : X.ι → ℂ) : MvPowerSeries (Fin X.g) ℂ :=
  letI := X.fin; letI := X.add
  ∑ i, C (b i) * ((@SAV.AV.param _ X).arc 0).coord i

private lemma to_ri {K : OAI.NumberTheory.ShaFiniteness.Amb} {b : X.ι → ℂ}
    (hb : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b)
    {n N : ℕ} {c : ℝ}
    (h : ∀ d, (letters X K S).Jet n c (@SAV.AV.wt _ X) N
      (MvPowerSeries.monomial d 1 * denominator X b ^ n)) :
    letI := X.add
    SAV.MX.HasRI (SAV.MX.Short K S c)
      (@SAV.MX.wordEval X _ b ((@SAV.AV.param _ X).arc 0) n N) := by
  letI := X.fin; letI := X.add
  have hc : constantCoeff (denominator X b) ≠ 0 := by
    have hz := hb.zero
    unfold dotProduct at hz
    simp [denominator, hz]
  apply SAV.MX.HasRI.of_columns
  intro j
  obtain ⟨_, ⟨q, hq, rfl⟩, he⟩ := h j.val
  refine ⟨q, hq, ?_⟩
  have hh := congrArg (· * SAV.Taylor.cut (@SAV.AV.wt _ X) N ((denominator X b)⁻¹ ^ n)) he
  rw [← map_mul, ← map_mul, mul_assoc, ← mul_pow,
    MvPowerSeries.mul_inv_cancel _ hc, one_pow, mul_one, Finset.sum_mul,
    SAV.Taylor.cut_eq_cut_iff] at hh
  intro i
  specialize hh i.val i.property
  simp only [map_sum, smul_mul_assoc, map_smul, smul_eq_mul, coeff_monomial,
    SAV.Taylor.idx.val_inj] at hh
  rw [← hh]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

private def Clean (S : Set Nat.Primes) (s : Slack) : Prop :=
  ∀ p ∉ S, ∀ v : Pad p, s.toFun (.fin v) = 1

private lemma clean_pow {s : Slack} (hs : Clean S s) {x : ℂ} (hx : x ∈ F)
    (n : ℕ) (h : ∀ w : World, w.v x ≤ s.toFun w ^ n) :
    SAV.MX.Short F S (Slx.bound s * n) x := by
  refine ⟨hx, fun v hp => ?_, fun w => ?_⟩
  · simpa only [hs _ hp v, one_pow] using h (.fin v)
  · rw [mul_comm, Real.exp_nat_mul]
    apply (h w).trans
    exact pow_le_pow_left₀ (Sl.nonneg s w)
      ((Slx.le_bound s w).trans (by linarith [Real.add_one_le_exp (Slx.bound s)])) _

private lemma clean_short {s : Slack} (hs : Clean S s) {x : ℂ} (hx : x ∈ F)
    (h : ∀ w : World, w.v x ≤ s.toFun w) :
    SAV.MX.Short F S (Slx.bound s) x := by
  simpa using clean_pow hs hx 1 (by simpa using h)

private lemma make_basis [SAV.SmoothKit] [SAV.PathKit] [NumberField F]
    (hp : (@SAV.AV.param _ X).Defined F)
    (ha : (letI := X.add; (@SAV.AV.param _ X).arc 0).Adm F)
    {s t : Slack} (hs : Clean S s) (ht : Clean S t)
    (hg : ∀ (w : World) i,
      w.Gauss (fun _ => (s.toFun w)⁻¹) ((letI := X.add; (@SAV.AV.param _ X).arc 0).coord i) (s.toFun w))
    (hm : ∀ (w : World) i j, w.v ((@SAV.AV.param _ X).mat i j) ≤ t.toFun w) :
    ∃ C, (letters X F S).Basis C := by
  letI := X.fin; letI := X.add
  let cost := Slx.bound s + Slx.bound t + Fintype.card X.ι
  have hs0 := Slx.bound_pos s
  have ht0 := Slx.bound_pos t
  have hc : 0 ≤ cost := by unfold cost; positivity
  refine ⟨cost, ⟨hc, ?_⟩, ?_, ?_⟩
  · intro n W d
    let f := ∏ i, ((@SAV.AV.param _ X).arc 0).coord (W i)
    change SAV.MX.Short F S _ (coeff d f)
    have hadm : SAV.Adm F f := SAV.Adm.prod fun i _ => ha.coord (W i)
    have hcf (w : World) : w.v (coeff d f) ≤ s.toFun w ^ (n + d.degree) := by
      have hprod : w.Gauss (fun _ => (s.toFun w)⁻¹) f (s.toFun w ^ n) := by
        simpa [f] using w.gauss_prod Finset.univ (fun i _ => hg w (W i))
      have h := hprod.coeff_uniform (inv_pos.mpr (Sl.pos s w)) d
      rwa [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (Sl.pos s w) _), ← pow_add] at h
    refine (clean_pow hs (hadm.mem d) _ hcf).mono ?_
    unfold cost
    rw [Nat.cast_add]
    linarith only [show 0 ≤ Slx.bound t * (n + d.degree : ℝ) +
      (Fintype.card X.ι : ℝ) * d.degree from by positivity]
  · let b := X.toPV.lead ((@SAV.AV.param _ X).arc 0).base
    have h : ∀ i, SAV.MX.Short F S cost (if i = b then 1 else 0) := by
      intro i; split
      · exact SAV.MX.Short.one.mono hc
      · exact SAV.MX.Short.zero
    have he : ((@SAV.AV.param _ X).arc 0).coord b = 1 := ((@SAV.AV.param _ X).arc 0).norm
    have ho := Alphabet.Spells.linear (A := letters X F S) h
    simpa [letters, apply_ite C, he] using ho
  · intro i
    have hz : X.den = X.toPV.lead ((@SAV.AV.param _ X).arc 0).base := by simp [SAV.AV.den]
    rw [← (@SAV.AV.param _ X).evalInf_arc_zero, SAV.AV.Params.evalInf, hz]
    simp only [SAV.PV.Inf.aff_lead]
    apply Alphabet.Spells.linear
    intro j
    exact (clean_short ht (hp i j) (fun w => hm w i j)).mono (by unfold cost; linarith)

private lemma sav_wordKit [SAV.SmoothKit] [SAV.PathKit] [SAV.NNTheory] [SAV.MetricKit] :
    SAV.MX.WordKit where
  origin X _ _ _ F _ hF := by
    letI := X.fin; letI := X.add
    have hp := SAV.NNTheory.param_defined X hF
    have h0_rat : X.toPV.Rat F 0 := fun i => by
      have := SAV.PV.Inf.rat_zero (σ := Unit) hF i 0
      simpa [coeff_zero_eq_constantCoeff, constantCoeff_C] using this
    have ha := (@SAV.AV.param _ X).adm_arc hF hp h0_rat (@SAV.AV.param _ X).reg_zero
    obtain ⟨s, hs⟩ := SAV.Adm.uniform ha.coord
    obtain ⟨t, ht⟩ := Sl.exists_majorant_v_finite
      (fun ij : Fin X.g × X.ι => le_alg_sub F (hp ij.1 ij.2))
    obtain ⟨S, hS, hs', ht', hb', hg⟩ :
        ∃ S : Set Nat.Primes, S.Finite ∧ Clean S s ∧ Clean S t ∧ Clean S (ShaAvMxU.baseSlack X) ∧
          ∀ p ∉ S, @SAV.AV.GoodJet _ X p := by
      have h := (Sl.cofinite s).and ((Sl.cofinite t).and
        ((Sl.cofinite (ShaAvMxU.baseSlack X)).and (SAV.NNTheory.eventually_goodJet X)))
      have extract {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) :
          ∃ S : Set Nat.Primes, S.Finite ∧ ∀ {p}, p ∉ S → P p :=
        ⟨{p | ¬ P p}, h, fun hp => not_not.mp hp⟩
      obtain ⟨S, hS, h⟩ := extract h
      exact ⟨S, hS, fun p hp => (h hp).1, fun p hp => (h hp).2.1,
        fun p hp => (h hp).2.2.1, fun p hp => (h hp).2.2.2⟩
    obtain ⟨z, hz⟩ := last_weight X
    obtain ⟨_, h⟩ := make_basis hp ha hs' ht' hs (fun w i j => ht w (i, j))
    obtain ⟨_, hl⟩ := axis_build hF hz hS hg h
    obtain ⟨c, hc, hdense⟩ := hl.dense (Slx.bound_pos (ShaAvMxU.baseSlack X)).le
    refine ⟨S, hS, c, hc, fun K b hK hb m T hT => ?_⟩
    have hf : (letters X K S).Spells 1 (Slx.bound (ShaAvMxU.baseSlack X)) (denominator X b) :=
      Alphabet.Spells.linear
        (fun i => clean_short hb' (hb.mem i) (fun w => pole_bound_base hb w i))
    filter_upwards [hdense K (denominator X b) hK hf m T hT] with n hn N hN
    apply to_ri hb
    rw [hz]
    exact hn N hN

end WordProofSec

/-! ## `SAV` <-> `ShaAvApproxBaseV1` / `ShaAvMxBaseV1` transport -/

private lemma augRes_mvps_eq (σ : Type*) :
    (inferInstance : SAV.Aug (MvPowerSeries σ ℂ)).res =
      (inferInstance : ShaAvApproxBaseV1.Aug (MvPowerSeries σ ℂ)).res := by
  ext f; rfl

private def infToP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : SAV.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R] (hres : h₁.res = h₂.res) (ξ : SAV.PV.Inf X R) :
    ShaAvApproxBaseV1.Inf X R :=
  ⟨ξ.base, ξ.coord, fun i => by rw [← hres]; exact ξ.reduce i, ξ.norm, fun h h' => ξ.vanish h h'⟩
private def infFromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R] (hres : h₁.res = h₂.res)
    (ξ : ShaAvApproxBaseV1.Inf X R) : SAV.PV.Inf X R :=
  ⟨ξ.base, ξ.coord, fun i => by rw [← hres]; exact ξ.reduce i, ξ.norm, fun h h' => ξ.vanish h h'⟩
private lemma inf_eq_of_coord_eq {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [ShaAvApproxBaseV1.Aug R] {p q : ShaAvApproxBaseV1.Inf X R} (h : ∀ i, p.coord i = q.coord i) :
    p = q := by
  have hb : p.base = q.base := X.coord_injective (funext fun i => by rw [← p.reduce, ← q.reduce, h])
  have hc := funext h; cases p; cases q; cases hb; cases hc; rfl
private lemma add_fromP257 {X : AV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R] (hres : h₁.res = h₂.res)
    (p q : ShaAvApproxBaseV1.Inf X.toPV R) :
    infFromP257 hres (ShaAvApproxBaseV1.Inf.add X p q) = infFromP257 hres p + infFromP257 hres q :=
  SAV.PV.Inf.ext fun _ => rfl
private lemma nsmul_toP257 {X : AV} {σ : Type*} (n : ℕ) (p : SAV.PV.Arc X.toPV σ) :
    infToP257 (augRes_mvps_eq σ) (n • p) = arcNsmul X n (infToP257 (augRes_mvps_eq σ) p) := by
  induction n with
  | zero => exact inf_eq_of_coord_eq fun _ => rfl
  | succ n ih => rw [succ_nsmul, arcNsmul, ← ih]; exact inf_eq_of_coord_eq fun _ => rfl
private lemma nsmul_fromP257 {X : AV} {σ : Type*} (n : ℕ) (p : ShaAvApproxBaseV1.Arc X.toPV σ) :
    infFromP257 (augRes_mvps_eq σ).symm (arcNsmul X n p) =
      n • infFromP257 (augRes_mvps_eq σ).symm p := by
  induction n with
  | zero => exact SAV.PV.Inf.ext fun _ => rfl
  | succ n ih => rw [arcNsmul, succ_nsmul, add_fromP257 (augRes_mvps_eq σ).symm, ih]
private def paramFromP257 {X : AV} (p : ShaAvApproxBaseV1.Params X) : SAV.AV.Params X :=
  ⟨p.mat, p.center, p.sep⟩

private lemma arc_fromP257_eq {X : AV} (p : ShaAvApproxBaseV1.Params X) {x : X.pts} (hx : p.Reg x) :
    infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (p.arc x) = (paramFromP257 p).arc x := by
  haveI : SAV.SmoothKit := smoothKit_uncond
  have hex : ∃ ξ, p.IsArc x ξ := by
    obtain ⟨ξ, hbase, hev⟩ := smoothKit_uncond.exists_arc (paramFromP257 p) x hx
    exact ⟨infToP257 (augRes_mvps_eq (Fin (SAV.AV.g X))) ξ, hbase, hev⟩
  have harc : p.IsArc x (p.arc x) := by
    rw [ShaAvApproxBaseV1.Params.arc, dite_eq_left hex]
    exact hex.choose_spec
  have his : (paramFromP257 p).IsArc x
      (infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (p.arc x)) :=
    ⟨harc.1, harc.2⟩
  exact his.eq_arc hx

private lemma paramInc_fromP257_eq {X : AV} (p : ShaAvApproxBaseV1.Params X) (l : ℕ) :
    infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (paramInc p l) =
      (paramFromP257 p).inc l := by
  haveI : SAV.PathKit := pathKit_uncond
  have hex1 : ∃ z : ShaAvApproxBaseV1.Arc X.toPV (Fin (SAV.AV.g X)),
      z.base = (letI := X.add; 0) ∧ arcNsmul X (2 ^ l) z = p.arc (letI := X.add; 0) := by
    refine ⟨infToP257 (augRes_mvps_eq _) ((paramFromP257 p).inc l),
      SAV.AV.Params.inc_base (paramFromP257 p) l, ?_⟩
    rw [← nsmul_toP257, SAV.PathKit.nsmul_inc (paramFromP257 p) l,
      ← arc_fromP257_eq p ((paramFromP257 p).reg_zero)]
    exact inf_eq_of_coord_eq fun _ => rfl
  have hz : (infFromP257 (augRes_mvps_eq _).symm (paramInc p l)).base = (letI := X.add; 0) := by
    change (paramInc p l).base = _
    rw [paramInc, dite_eq_left hex1]
    exact hex1.choose_spec.1
  have hmul : (2 ^ l : ℕ) • infFromP257 (augRes_mvps_eq _).symm (paramInc p l) =
      (paramFromP257 p).arc (letI := X.add; 0) := by
    rw [← nsmul_fromP257, paramInc, dite_eq_left hex1, hex1.choose_spec.2,
      arc_fromP257_eq p ((paramFromP257 p).reg_zero)]
  exact SAV.PathKit.nsmul_inj (paramFromP257 p) l hz
    (SAV.AV.Params.inc_base (paramFromP257 p) l)
    (hmul.trans (SAV.PathKit.nsmul_inc (paramFromP257 p) l).symm)

private lemma admToP281 {σ : Type*} {K : OAI.NumberTheory.ShaFiniteness.Amb}
    {f : MvPowerSeries σ ℂ} (hf : SAV.Adm K f) : ShaAvMxBaseV1.Adm K f :=
  ⟨hf.mem, by obtain ⟨C, hC⟩ := hf.gauss; exact ⟨C, fun w => ⟨(hC w).converges, (hC w).bound⟩⟩⟩

private lemma admFromP281 {σ : Type*} {K : OAI.NumberTheory.ShaFiniteness.Amb}
    {f : MvPowerSeries σ ℂ} (hf : ShaAvMxBaseV1.Adm K f) : SAV.Adm K f :=
  ⟨hf.mem, by obtain ⟨C, hC⟩ := hf.gauss; exact ⟨C, fun w => ⟨(hC w).converges, (hC w).bound⟩⟩⟩

private lemma revertIter_eq {σ : Type*} (f : σ → MvPowerSeries σ ℂ) (n : ℕ) :
    ShaAvMxBaseV1.revertIter f n = MvPowerSeries.revertIter f n := by
  induction n with
  | zero => rfl
  | succ n ih => funext i; simp only [ShaAvMxBaseV1.revertIter, MvPowerSeries.revertIter, ih]

private lemma revert_eq {σ : Type*} (f : σ → MvPowerSeries σ ℂ) (i : σ) :
    ShaAvMxBaseV1.revert f i = MvPowerSeries.revert f i := by
  ext d
  change coeff d (ShaAvMxBaseV1.revertIter f d.degree i) = coeff d (MvPowerSeries.revertIter f d.degree i)
  rw [revertIter_eq]

private def nnDataFromP257 (D : ShaAvApproxBaseV1.NNData) : SAV.NNData where
  data X :=
    { e := (D.data X).e
      e_pos := (D.data X).e_pos
      param := paramFromP257 (D.data X).param
      slack := (D.data X).slack }

private lemma nnTheoryFromP257 (D : ShaAvApproxBaseV1.NNData) (hT : @ShaAvApproxBaseV1.NNTheory D) :
    @SAV.NNTheory (nnDataFromP257 D) := by
  letI : ShaAvApproxBaseV1.NNData := D
  letI : SAV.NNData := nnDataFromP257 D
  have harc0 (X : AV) :
      ((@SAV.AV.param (nnDataFromP257 D) X).arc 0).coord = ((@avParam D X).arc 0).coord := by
    have h := arc_fromP257_eq (D.data X).param (paramFromP257 (D.data X).param).reg_zero
    exact (congrArg SAV.PV.Inf.coord h).symm
  exact {
    hilbert_lower := fun X n => hT.hilbert_lower X n
    hilbert_upper := fun X n => hT.hilbert_upper X n
    param_defined := fun X _ hX => hT.param_defined X hX
    jetSurj := fun X _ hX n α => by
      obtain ⟨f, hf, hmem, hc⟩ := hT.jetSurj X hX n α
      exact ⟨f, hf, hmem, fun β hβ => by rw [harc0 X]; exact hc β hβ⟩
    eventually_goodJet := fun X => by
      filter_upwards [hT.eventually_goodJet X] with p hp v hv F hF n α
      have hv' : ∀ j β, ‖v (coeff β (((@avParam D X).arc 0).coord j))‖ ≤ 1 := by
        intro j β; rw [← harc0 X]; exact hv j β
      obtain ⟨f, hf, hmem, hc⟩ := hp v hv' F hF n α
      exact ⟨f, hf, hmem, fun β hβ => by rw [harc0 X]; exact hc β hβ⟩
    detect := fun {X} p {x} hx {d} {f} hf h => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      have ha : (p'.arc x).coord = (p.arc x).coord :=
        congrArg SAV.PV.Inf.coord (arc_fromP257_eq p' hx)
      exact hT.detect p' hx hf (by rw [ha]; exact h)
  }

private lemma pathKitFromP281 (hP : ShaAvMxBaseV1.PathKit) : SAV.PathKit := by
  letI : ShaAvMxBaseV1.PathKit := hP
  refine {
    C := fun hc => admFromP281 (hP.constC hc)
    X := fun i => admFromP281 (hP.varX i)
    add := fun hf hg => admFromP281 (hP.addS (admToP281 hf) (admToP281 hg))
    mul := fun hf hg => admFromP281 (hP.mulS (admToP281 hf) (admToP281 hg))
    inverse := fun hf => admFromP281 (hP.inverseS (admToP281 hf))
    subst := fun hf hsub ha =>
      admFromP281 (hP.substS (admToP281 hf) hsub (fun i => admToP281 (ha i)))
    revert := fun {K} _ {σ} _ {f} hf ha i => by
      rw [← revert_eq]
      exact admFromP281 (hP.revertS ⟨hf.cc, hf.lin⟩ (fun j => admToP281 (ha j)) i)
    nsmul_inc := fun {X} p l => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      have hinc : infFromP257 (augRes_mvps_eq _).symm (paramInc p' l) = p.inc l :=
        paramInc_fromP257_eq p' l
      rw [← hinc, ← nsmul_fromP257, hP.nsmul_inc p' l]
      exact arc_fromP257_eq p' p.reg_zero
    nsmul_inj := fun {X} p {σ} _ l {y z} hy hz heq => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      have heq' := congrArg (infToP257 (augRes_mvps_eq σ)) heq
      rw [nsmul_toP257, nsmul_toP257] at heq'
      have hinj := hP.nsmul_inj p' l hy hz heq'
      exact SAV.PV.Inf.ext fun i => congrFun (congrArg ShaAvApproxBaseV1.Inf.coord hinj) i
    adm_arc := fun {X} p {K} _ hX hp {x} hx hr => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      refine ⟨fun i => ?_⟩
      have hc : (p.arc x).coord i = (p'.arc x).coord i :=
        congrFun (congrArg SAV.PV.Inf.coord (arc_fromP257_eq p' hr).symm) i
      rw [hc]; exact admFromP281 ((hP.adm_arc p' hX hp hx hr).coord i)
    adm_inc := fun {X} p {K} _ hX hp l => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      refine ⟨fun i => ?_⟩
      have hc : (p.inc l).coord i = (paramInc p' l).coord i :=
        congrFun (congrArg SAV.PV.Inf.coord (paramInc_fromP257_eq p' l).symm) i
      rw [hc]; exact admFromP281 ((hP.adm_inc p' hX hp l).coord i)
    gauss_inc := fun {X} p {K} _ hX hp => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      obtain ⟨C, hC⟩ := hP.gauss_inc p' hX hp
      refine ⟨C, fun l w i => ?_⟩
      have hc : (p.inc l).coord i = (paramInc p' l).coord i :=
        congrFun (congrArg SAV.PV.Inf.coord (paramInc_fromP257_eq p' l).symm) i
      rw [hc]; exact ⟨(hC l w i).converges, (hC l w i).bound⟩
  }

theorem wordKitV2_proof : WordKitV2 := by
  intro D hT hM _ hP
  letI : ShaAvApproxBaseV1.NNData := D
  letI : ShaAvMxBaseV1.PathKit := hP
  letI : SAV.NNData := nnDataFromP257 D
  letI : SAV.NNTheory := nnTheoryFromP257 D hT
  letI : SAV.MetricKit := hM
  letI : SAV.SmoothKit := smoothKit_uncond
  letI : SAV.PathKit := pathKitFromP281 hP
  refine { origin := ?_ }
  intro X hStd hAlg hNz F hNF hF
  letI := X.fin; letI := X.add
  obtain ⟨S, hS, c, hc, horig⟩ := (@sav_wordKit (nnDataFromP257 D) _ _ _ _).origin X F hF
  have harc0 : ((@SAV.AV.param (nnDataFromP257 D) X).arc 0).coord = ((@avParam D X).arc 0).coord := by
    have h := arc_fromP257_eq (D.data X).param (paramFromP257 (D.data X).param).reg_zero
    exact (congrArg SAV.PV.Inf.coord h).symm
  refine ⟨S, hS, c, hc, fun K b hK hb m T hT' => ?_⟩
  filter_upwards [horig K b hK hb m T hT'] with n hn N hN
  obtain ⟨R, hR, hRS⟩ := hn N hN
  let R' : Matrix (Fin n → X.ι) (ShaAvMxBaseV1.Taylor.idx (avWt X) N) ℂ :=
    Matrix.of fun k j => R k ⟨j.val, j.property⟩
  refine ⟨R', ?_, fun i j => ⟨(hRS i ⟨j.val, j.property⟩).mem,
    (hRS i ⟨j.val, j.property⟩).integral, (hRS i ⟨j.val, j.property⟩).bound⟩⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hmul := congrFun (congrFun hR ⟨i.val, i.property⟩) ⟨j.val, j.property⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at hmul
  have heq : @ShaAvMxBaseV1.wordEval D X b ((@avParam D X).arc 0) n N i =
      @SAV.MX.wordEval X (nnDataFromP257 D) b
        ((@SAV.AV.param (nnDataFromP257 D) X).arc 0) n N ⟨i.val, i.property⟩ := by
    funext W
    change coeff i.val ((∏ k, ((@avParam D X).arc 0).coord (W k)) *
      (∑ k, C (b k) * ((@avParam D X).arc 0).coord k)⁻¹ ^ n) =
      coeff i.val ((∏ k, ((@SAV.AV.param (nnDataFromP257 D) X).arc 0).coord (W k)) *
      (∑ k, C (b k) * ((@SAV.AV.param (nnDataFromP257 D) X).arc 0).coord k)⁻¹ ^ n)
    rw [harc0]
  have hij : ((⟨i.val, i.property⟩ : SAV.Taylor.idx X.wt N) = ⟨j.val, j.property⟩) ↔ i = j := by
    constructor
    · intro h; exact ShaAvMxBaseV1.Taylor.idx.ext' (congrArg SAV.Taylor.idx.val h)
    · intro h; subst h; rfl
  rw [show (∑ x, @ShaAvMxBaseV1.wordEval D X b ((@avParam D X).arc 0) n N i x * R' x j) =
      ∑ x, @SAV.MX.wordEval X (nnDataFromP257 D) b
        ((@SAV.AV.param (nnDataFromP257 D) X).arc 0) n N ⟨i.val, i.property⟩ x *
        R x ⟨j.val, j.property⟩ from Finset.sum_congr rfl fun x _ => by rw [heq]; rfl]
  simpa only [hij] using hmul

end Conjectures.Bsd.ShaAvMxV2P383WordPf

theorem Conjectures.Bsd.ShaAvMxV2P383Word :
    Conjectures.Bsd.ShaAvMxV2.WordKitV2 :=
  Conjectures.Bsd.ShaAvMxV2P383WordPf.wordKitV2_proof
