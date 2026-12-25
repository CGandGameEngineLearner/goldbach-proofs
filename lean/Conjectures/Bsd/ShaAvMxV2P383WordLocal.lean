import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ClosureShaAvMxBaseV1
import Conjectures.Bsd.ClosureShaAvMxV2
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M15PktProof

/-!
# Proof of `Conjectures.Bsd.ShaAvMxV2.WordLocalKitV2` (`p383` Task 3/8)

Ports `OAI/NumberTheory/ShaAV/MX/RI/WordLocalProof.lean`, `MX/RI/Words.lean`,
and `Taylor/Good.lean` directly on top of the merged unconditional packet
interpolation engine `Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M15PktProof`
(`PktProof.Frame.spans`).

Zero placeholders, zero custom axioms, zero custom tactics, standard axioms only.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvMxV2P383WordLocalPf

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvMxBaseV1
open Conjectures.Bsd.ShaAvMxV2
open Conjectures.Bsd.ShaAvApproxP257S2GeomMark
open Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktProof
open MvPowerSeries Filter

/-! ## Words for homogeneous polynomials (MX.RI.Words) -/

private lemma exists_word {ι : Type*} (R : Type*) [CommSemiring R] {n : ℕ}
    {d : ι →₀ ℕ} (hd : d.degree = n) :
    ∃ w : Fin n → ι, MvPolynomial.monomial d (1 : R) = ∏ i, MvPolynomial.X (w i) := by
  classical
  let e : Fin n ≃ (Σ j : d.support, Fin (d j)) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_sigma]
      simp only [Fintype.card_fin, Finset.sum_coe_sort]
      simpa [Finsupp.degree_apply] using hd.symm)
  refine ⟨fun i => (e i).1, ?_⟩
  rw [MvPolynomial.monomial_eq, map_one, one_mul]
  symm
  refine (e.prod_comp (fun j => MvPolynomial.X (j.1 : ι))).trans ?_
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Finset.prod_coe_sort d.support (fun j => MvPolynomial.X j ^ d j)

private lemma exists_words {ι R : Type*} [CommSemiring R] [Fintype ι] {n : ℕ}
    {f : MvPolynomial ι R} (h : f.IsHomogeneous n) :
    ∃ c : (Fin n → ι) → R, f = ∑ w, c w • ∏ i, MvPolynomial.X (w i) := by
  classical
  cases subsingleton_or_nontrivial R
  · exact ⟨fun _ => 0, Subsingleton.elim _ _⟩
  have hd (d : f.support) : Finsupp.degree d.1 = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact h (MvPolynomial.mem_support_iff.mp d.2)
  choose W hW using fun d => exists_word R (hd d)
  have hi : Function.Injective W := by
    intro d d' heq
    refine Subtype.ext (MvPolynomial.monomial_left_injective (one_ne_zero (α := R)) ?_)
    dsimp only
    rw [hW, hW, heq]
  let c := Function.extend W (fun d => f.coeff d) (fun _ => 0)
  have cW (d) : c (W d) = f.coeff d := hi.extend_apply _ _ _
  have cz w (hw : w ∉ Set.range W) : c w = 0 := Function.extend_apply' _ _ _ hw
  refine ⟨c, f.as_sum.trans ?_⟩
  rw [← Finset.sum_coe_sort]
  refine Fintype.sum_of_injective W hi _ _ (fun w hw => ?_) (fun d => ?_)
  · rw [cz w hw, zero_smul]
  · rw [cW, ← hW, ← map_smul, smul_eq_mul, mul_one]

/-! ## Right inverses from columns (MX.RI.HasRI.of_columns) -/

private lemma hasRI_of_columns {R α β : Type*} [Semiring R] [DecidableEq α] [Fintype β]
    {P : R → Prop} {A : Matrix α β R}
    (h : ∀ j : α, ∃ c : β → R, (∀ k, P (c k)) ∧
      ∀ i, ∑ k, A i k * c k = if i = j then 1 else 0) :
    HasRI P A := by
  choose c hc hsum using h
  refine ⟨Matrix.of (fun k j => c j k), ?_, fun k j => hc j k⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact hsum j i

/-! ## Local word interpolation via integral packet frames (MX.RI.WordLocalProof) -/

private lemma le_alg_sub (F : Amb) [NumberField F] : F ≤ alg := by
  intro c hc
  obtain ⟨Q, hQ0, hQx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨c, hc⟩ : F)
  exact mem_algebraicClosure_iff.mpr ⟨Q, hQ0, by
    have := congrArg F.val hQx
    simpa [Polynomial.aeval_def] using this⟩

private lemma wordSeries_frame [NNData] [ShaAvCoarseV1.SAV.MetricKit]
    {X : ShaAvCoarseV1.SAV.AV} [X.Standard] [X.Algebraic]
    {q : Nat.Primes} {e : Pad q}
    (hs : X.slack.toFun (.fin e) = 1)
    (hd : (avParam X).Disc (.fin e) 1)
    (a : Frame X e) (b : X.ι → ℂ)
    (hb : ∀ i, (World.fin e).v (b i) ≤ 1)
    (hp : X.toPV.size (.fin e) a.z ≤ (World.fin e).v (letI := X.fin; b ⬝ᵥ X.coord a.z)) :
    ∃ U : MvPowerSeries (Fin (SAV.AV.g X)) (ball e), IsUnit U ∧
      ∀ {n} (w : Fin n → X.ι), wordSeries X b a.arc w =
        MvPowerSeries.map (ball e).subtype ((∏ i, a.series hd (w i)) * U ^ n) := by
  letI := X.fin
  letI := X.add
  let c (i : X.ι) : ball e := ⟨b i, mem_ball.mpr (hb i)⟩
  let D : MvPowerSeries (Fin (SAV.AV.g X)) (ball e) := ∑ i, C (c i) * a.series hd i
  have hD : IsUnit D := by
    have hc : (ball e).subtype (constantCoeff D) = b ⬝ᵥ PVH.aff X.toPV a.z a.i := by
      simp only [D, map_sum, map_mul, constantCoeff_C, a.constantCoeff_series hs hd,
        dotProduct, Subring.coe_subtype, c, a.coe_val]
    refine MvPowerSeries.isUnit_iff_constantCoeff.mpr (ball_unit ?_)
    change 1 ≤ (World.fin e).v ((ball e).subtype (constantCoeff D))
    have haff : b ⬝ᵥ PVH.aff X.toPV a.z a.i = (X.coord a.z a.i)⁻¹ * (b ⬝ᵥ X.coord a.z) := by
      simp only [dotProduct, PVH.aff, div_eq_mul_inv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hc, haff, map_mul, map_inv₀, a.peak, ← div_eq_inv_mul]
    exact (one_le_div (PktWorld.size_pos X.toPV (.fin e) a.z)).mpr hp
  obtain ⟨U, hU⟩ := hD.exists_left_inv
  refine ⟨U, .of_mul_eq_one _ hU, fun {n} w => ?_⟩
  let k : MvPowerSeries (Fin (SAV.AV.g X)) ℂ := Ring.inverse (a.arc.coord a.i)
  let d : MvPowerSeries (Fin (SAV.AV.g X)) ℂ := ∑ i, C (b i) * a.arc.coord i
  have hm : MvPowerSeries.map (ball e).subtype D = d * k := by
    simp only [D, map_sum, map_mul, map_C, a.map_series hd, Inf.aff, d, k,
      Finset.sum_mul, mul_assoc]
    rfl
  have h1 : d * (k * MvPowerSeries.map (ball e).subtype U) = 1 := by
    rw [← mul_assoc, ← hm, mul_comm, ← map_mul, hU, map_one]
  have hinv : d⁻¹ = k * MvPowerSeries.map (ball e).subtype U := by
    have h0 : constantCoeff d ≠ 0 := ((IsUnit.of_mul_eq_one _ h1).map constantCoeff).ne_zero
    rw [MvPowerSeries.inv_eq_iff_mul_eq_one h0, mul_comm]
    exact h1
  unfold wordSeries
  change (∏ i, a.arc.coord (w i)) * d⁻¹ ^ n = _
  rw [hinv]
  simp only [map_mul, map_prod, map_pow, a.map_series hd, Inf.aff, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_assoc, k]

private lemma hasRI_packet {X : ShaAvCoarseV1.SAV.AV} [NNData]
    {q : Nat.Primes} {e : Pad q} {ι : Type*} [Fintype ι] {N : ℕ}
    {W : Matrix (ShaAvMxBaseV1.Taylor.idx (avWt X) N) ι ℂ}
    (v : ι → SAV.Taylor (avWt X) N (ball e))
    (hv : ∀ i j, W i j = (ball e).subtype ((v j).coeff i.val))
    (hs : ∀ x, ∃ c : ι → ball e, ∑ j, c j • v j = x) :
    HasRI (fun x => (World.fin e).v x ≤ 1) W := by
  classical
  refine hasRI_of_columns fun t => ?_
  obtain ⟨c, hc⟩ := hs (SAV.Taylor.monomial t.val 1)
  refine ⟨fun j => (ball e).subtype (c j), fun j => mem_ball.mp (c j).property, fun i => ?_⟩
  have h : ∑ j, c j * (v j).coeff i.val = if i = t then 1 else 0 := by
    have hci := congrArg (SAV.Taylor.coeff i.val) hc
    simp only [map_sum, map_smul, smul_eq_mul,
      SAV.Taylor.coeff_monomial i.property] at hci
    have heq : (i.val = t.val) ↔ (i = t) := ShaAvMxBaseV1.Taylor.idx.val_injective.eq_iff
    simpa only [heq] using hci
  calc
    ∑ k, W i k * (ball e).subtype (c k)
        = (ball e).subtype (∑ k, c k * (v k).coeff i.val) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hv, mul_comm]
    _ = if i = t then 1 else 0 := by
          rw [h, apply_ite (ball e).subtype, map_one, map_zero]

private lemma word_local [NNData] [ShaAvCoarseV1.SAV.MetricKit]
    {X : ShaAvCoarseV1.SAV.AV} [X.Standard] [X.Algebraic]
    {q : Nat.Primes} {e : Pad q}
    (hs : X.slack.toFun (.fin e) = 1)
    (hd : (avParam X).Disc (.fin e) 1)
    (hg : GoodJet X q)
    (a : Frame X e) (b : X.ι → ℂ)
    (hb : ∀ i, (World.fin e).v (b i) ≤ 1)
    (hp : X.toPV.size (.fin e) a.z ≤ (World.fin e).v (letI := X.fin; b ⬝ᵥ X.coord a.z))
    (n N : ℕ) :
    let W := wordEval X b a.arc n N
    (∀ i j, (World.fin e).v (W i j) ≤ 1) ∧
      (N + (avJetSlack X + 2) * avE X ≤ n * avE X →
        HasRI (fun x => (World.fin e).v x ≤ 1) W) := by
  letI := X.fin
  intro W
  obtain ⟨U, hU, eq⟩ := wordSeries_frame hs hd a b hb hp
  let u := SAV.Taylor.cut (avWt X) N (U ^ n)
  let v (w : Fin n → X.ι) := (∏ i, a.coords hd N (w i)) * u
  have hv (i w) : W i w = (ball e).subtype ((v w).coeff i.val) := by
    change coeff i.val (wordSeries X b a.arc w) = _
    rw [eq w, coeff_map]
    have hcv : (v w).coeff i.val = coeff i.val ((∏ k, a.series hd (w k)) * U ^ n) := by
      dsimp only [v, u, Frame.coords]
      rw [← map_prod, ← map_mul, SAV.Taylor.coeff_cut i.property]
    rw [hcv]
  constructor
  · intro i w
    rw [hv]
    exact mem_ball.mp ((v w).coeff i.val).property
  intro h
  refine hasRI_packet v hv fun x => ?_
  have he_pos : 0 < avE X := (NNData.data X).e_pos
  have hn : avJetSlack X + 2 ≤ n :=
    (Nat.mul_le_mul_right_iff he_pos).mp ((Nat.le_add_left _ _).trans h)
  have hm : N ≤ (n - (avJetSlack X + 2)) * avE X := by
    rw [Nat.sub_mul]
    exact Nat.le_sub_of_add_le h
  have hu : IsUnit u := (hU.pow n).map (SAV.Taylor.cut (avWt X) N)
  obtain ⟨y, hy⟩ := hu.exists_left_inv
  have hdeg : (n - (avJetSlack X + 2)) + avJetSlack X + 2 ≤ n := by omega
  obtain ⟨P, hP, he⟩ := a.spans hs hd hg hm n hdeg (x * y)
  obtain ⟨c, hc⟩ := exists_words hP
  refine ⟨c, ?_⟩
  rw [hc] at he
  simp only [map_sum, map_smul, map_prod, MvPolynomial.aeval_X] at he
  calc
    ∑ j, c j • v j = (∑ j, c j • ∏ k, a.coords hd N (j k)) * u := by
      simp only [v, ← smul_mul_assoc, ← Finset.sum_mul]
    _ = x := by rw [he, mul_assoc, hy, mul_one]

theorem wordLocalKitV2_proof : WordLocalKitV2 := by
  intro _ hNNT _ hDisc
  refine { translated := ?_ }
  intro X _ _
  obtain ⟨F, hNF, hF⟩ := ‹X.Algebraic›.exists_defined
  have : NumberField F := hNF
  have hF_alg : X.Defined alg := fun _ hg' => hF (fun _ hz => hg' _ (le_alg_sub F hz))
  have hp : (avParam X).Defined alg := hNNT.param_defined X hF_alg
  filter_upwards [X.slack.cofinite', (avParam X).discSlack.cofinite', hNNT.eventually_goodJet X]
    with p hs hd hg e b z hb hz n N
  have hdisc : (avParam X).Disc (.fin e) 1 := by
    have h := hDisc.global_disc hp (.fin e)
    rwa [hd e, inv_one] at h
  obtain ⟨a, rfl⟩ := Frame.exists_frame e z
  exact word_local (hs e) hdisc hg a b hb hz n N

end Conjectures.Bsd.ShaAvMxV2P383WordLocalPf

theorem Conjectures.Bsd.ShaAvMxV2P383WordLocal :
    Conjectures.Bsd.ShaAvMxV2.WordLocalKitV2 :=
  Conjectures.Bsd.ShaAvMxV2P383WordLocalPf.wordLocalKitV2_proof
