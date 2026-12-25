import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M07CI
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M09CI
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M16PatchContraction
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M17aTail

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Layer 4/5: Inner.PatchKit proof (Analytic patch + Mark jets/slope + PatchProof).

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open MvPowerSeries

namespace MarkH

/-! ### Formal & analytic jet helpers -/

variable [NNData] {X : SAV.AV} {w : World} {z : X.pts} {i : X.ι} {L : ℕ} {f g : X.pts → ℂ}

def localFn (X : SAV.AV) (w : World) (z : X.pts) (i : X.ι) (L : ℕ) (f : X.pts → ℂ)
    (t : Fin (SAV.AV.g X) → ℂ) : ℂ :=
  letI := X.add
  f (z + (avParam X).disc w t) / X.coord (z + (avParam X).disc w t) i ^ L

lemma jet_eq (hi : X.coord z i ≠ 0) (hf : f ∈ X.toPV.forms L) :
    letI := X.add
    markJet X z i L f =
      (Inf.lift X.toPV z + (avParam X).arc 0).eval (fun y => f y / X.coord y i ^ L) := by
  letI := X.add
  have hbase : ((avParam X).arc 0).base = 0 := by
    dsimp [Params.arc]; split_ifs with hex
    · exact hex.choose_spec.1
    · rfl
  have hne : X.coord (z + ((avParam X).arc 0).base) i ≠ 0 := by rw [hbase, add_zero]; exact hi
  have hreg : X.toPV.RegAt (z + ((avParam X).arc 0).base) (fun y => f y / X.coord y i ^ L) := by
    have hg : (fun y : X.pts => X.coord y i ^ L) ∈ X.toPV.forms L :=
      (SAV.PV.mem_forms X.toPV).mpr ⟨MvPolynomial.X i ^ L,
        by simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow L,
        funext fun y => by simp [SAV.PV.ev]⟩
    exact PVH.regAt_div X.toPV hf hg (pow_ne_zero _ hne)
  exact (SAV.PV.Inf.lift_add_eval ((avParam X).arc 0) z hreg).symm

lemma jet_const : constantCoeff (markJet X z i L f) = f z / X.coord z i ^ L := by
  letI := X.add
  have hres := SAV.PV.Inf.res_eval ((avParam X).arc 0) (fun y => f (z + y) / X.coord (z + y) i ^ L)
  have hbase : ((avParam X).arc 0).base = 0 := by
    dsimp [Params.arc]; split_ifs with hex
    · exact hex.choose_spec.1
    · rfl
  change Aug.res (((avParam X).arc 0).eval (fun y => f (z + y) / X.coord (z + y) i ^ L)) = _
  rw [hres, hbase, add_zero]

lemma jet_ev (hi : X.coord z i ≠ 0) {P : MvPolynomial X.ι ℂ} (hP : P.IsHomogeneous L) :
    letI := X.add
    markJet X z i L (X.toPV.ev P) =
      MvPolynomial.aeval ((Inf.lift X.toPV z + (avParam X).arc 0).aff i) P := by
  letI := X.add
  have hf : X.toPV.ev P ∈ X.toPV.forms L := (SAV.PV.mem_forms X.toPV).mpr ⟨P, hP, rfl⟩
  rw [jet_eq hi hf]
  let ξ := Inf.lift X.toPV z + (avParam X).arc 0
  have hbase : ((avParam X).arc 0).base = 0 := by
    dsimp [Params.arc]; split_ifs with hex
    · exact hex.choose_spec.1
    · rfl
  have hξb : ξ.base = z := by change z + ((avParam X).arc 0).base = z; rw [hbase, add_zero]
  have h : X.coord ξ.base i ≠ 0 := by rwa [hξb]
  have hlead : X.coord ξ.base (X.toPV.lead ξ.base) = 1 := SAV.PV.coord_lead X.toPV ξ.base
  have h1 := SAV.PV.Inf.form_ev ξ hP
  have h2 := SAV.PV.Inf.form_coord ξ hf h
  have h3 := SAV.PV.Inf.aeval_aff ξ hP
  rw [h3, ← h1, ← h2]
  have hu : IsUnit (ξ.coord i) := Aug.unit (by rw [ξ.reduce]; exact h)
  rw [mul_comm _ (_ * _), mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ hu, one_pow, mul_one]

lemma jet_add (hi : X.coord z i ≠ 0) (hf : f ∈ X.toPV.forms L) (hg : g ∈ X.toPV.forms L) :
    markJet X z i L (f + g) = markJet X z i L f + markJet X z i L g := by
  obtain ⟨P, hP, rfl⟩ := (SAV.PV.mem_forms X.toPV).mp hf
  obtain ⟨Q, hQ, rfl⟩ := (SAV.PV.mem_forms X.toPV).mp hg
  rw [← map_add, jet_ev hi (hP.add hQ), map_add, jet_ev hi hP, jet_ev hi hQ]

lemma jet_smul (hi : X.coord z i ≠ 0) (c : ℂ) (hf : f ∈ X.toPV.forms L) :
    markJet X z i L (c • f) = c • markJet X z i L f := by
  obtain ⟨P, hP, rfl⟩ := (SAV.PV.mem_forms X.toPV).mp hf
  have h : (c • P).IsHomogeneous L := (MvPolynomial.homogeneousSubmodule _ ℂ L).smul_mem c hP
  rw [← map_smul, jet_ev hi h, map_smul, jet_ev hi hP]

def jetLM (hi : X.coord z i ≠ 0) (L : ℕ) :
    X.toPV.forms L →ₗ[ℂ] MvPowerSeries (Fin (SAV.AV.g X)) ℂ where
  toFun f := markJet X z i L f.val
  map_add' _ _ := jet_add hi (Subtype.property _) (Subtype.property _)
  map_smul' _ _ := jet_smul hi _ (Subtype.property _)

lemma jet_sub (hi : X.coord z i ≠ 0) (hf : f ∈ X.toPV.forms L) (hg : g ∈ X.toPV.forms L) :
    markJet X z i L (f - g) = markJet X z i L f - markJet X z i L g :=
  (jetLM hi L).map_sub ⟨_, hf⟩ ⟨_, hg⟩

lemma sup_lt_of_forall {ι : Type*} [Fintype ι] (w : World) {x : ι → ℂ} {r : ℝ}
    (hr : 0 < r) (h : ∀ i, w.v (x i) < r) : w.sup x < r := by
  by_cases hne : Nonempty ι
  · obtain ⟨i, hi⟩ := PktWorld.exists_eq_sup w x
    rw [← hi]; exact h i
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [PktWorld.sup_of_isEmpty w x]; exact hr

lemma jet_hasSeries [X.Standard] [X.Algebraic]
    (hd : (avParam X).Disc w 1) (hi : X.toPV.Peak w z i) (hf : f ∈ X.toPV.forms L) :
    WorldA.HasSeries w (fun _ => 1) (localFn X w z i L f) (markJet X z i L f) := by
  letI := X.add
  have h := hd.addFormSeriesAtEval hi hf (t := 0) (by rw [PktWorld.sup_zero w]; exact hd.pos)
  simp only [WorldA.seriesAt, zero_add, hd.zero] at h
  change WorldA.HasSeries w (fun _ => 1)
    (fun t => f (z + (avParam X).disc w t) / X.coord (z + (avParam X).disc w t) i ^ L)
    (((avParam X).arc 0).eval (fun y => f (z + y) / X.coord (z + y) i ^ L))
  rw [← h]
  exact PatchA.analytic_hasSeries (hd.addFormAnalytic hi hf)

lemma fee_eq_of_peak [X.Standard] [X.Algebraic] [SAV.MetricKit]
    (hs : X.slack.toFun w = 1) (hi : X.toPV.Peak w z i) :
    fee X 1 L w f z = w.v (f z / X.coord z i ^ L) := by
  letI := X.add
  change w.v (f z) * X.weight w ((1 : ℕ) • z) ^ L = _
  rw [one_smul, PktWorld.weight_eq X hs z, map_div₀, map_pow, hi, inv_pow, div_eq_mul_inv]

lemma fee_local [X.Standard] [X.Algebraic] [SAV.MetricKit] [Ultra w.v]
    (hd : (avParam X).Disc w 1) (hs : X.slack.toFun w = 1) (hi : X.toPV.Peak w z i)
    {t : Fin (SAV.AV.g X) → ℂ} (ht : w.sup t < 1) :
    letI := X.add
    fee X 1 L w f (z + (avParam X).disc w t) = w.v (localFn X w z i L f t) :=
  fee_eq_of_peak hs (hd.addPeak hi ht)

lemma jet_coeff_le [X.Standard] [X.Algebraic] [SAV.MetricKit] [Ultra w.v]
    (hd : (avParam X).Disc w 1) (hs : X.slack.toFun w = 1) (hi : X.toPV.Peak w z i)
    (hf : f ∈ X.toPV.forms L) {B : ℝ} (hb : ∀ x, fee X 1 L w f x ≤ B) (d) :
    w.v (coeff d (markJet X z i L f)) ≤ B := by
  have h : ∀ t ∈ WorldA.disc w (fun _ => 1), w.v (localFn X w z i L f t) ≤ B := by
    intro t ht
    have hsup : w.sup t < 1 := sup_lt_of_forall w one_pos ht
    rw [← fee_local hd hs hi hsup]
    exact hb _
  simpa using PatchA.gauss_coeff_uniform (PatchA.hasSeries_gauss (jet_hasSeries hd hi hf) h) one_pos d

lemma jet_small [X.Standard] [X.Algebraic] [SAV.MetricKit] [Ultra w.v]
    (hd : (avParam X).Disc w 1) (hs : X.slack.toFun w = 1) (hi : X.toPV.Peak w z i)
    (hf : f ∈ X.toPV.forms L) (hb : ∀ x, fee X 1 L w f x ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (n : ℕ)
    (h : ∀ d : Fin (SAV.AV.g X) →₀ ℕ, d.degree < n → w.v (coeff d (markJet X z i L f)) ≤ r ^ n)
    (x : X.pts) (hx : X.toPV.chord w x z ≤ r) :
    fee X 1 L w f x ≤ r ^ n := by
  letI := X.add
  obtain ⟨t, ht, rfl⟩ := hd.addSurj (x := z) (y := x) (by simpa using hx.trans_lt hr')
  have h0s : w.sup (0 : Fin (SAV.AV.g X) → ℂ) < 1 := by rw [PktWorld.sup_zero w]; exact one_pos
  have hch : X.toPV.chord w (z + (avParam X).disc w t) z = w.sup t := by
    apply le_antisymm
    · have h1 := hd.addLip z ht h0s
      rw [hd.zero, add_zero, sub_zero, div_one] at h1; exact h1
    · have h2 := hd.addAntilip z ht h0s
      rw [hd.zero, add_zero, sub_zero, div_one] at h2; exact h2
  rw [hch] at hx
  rw [fee_local hd hs hi ht]
  exact PatchA.sums_ultra_small (jet_hasSeries hd hi hf t fun j => (PktWorld.le_sup w t j).trans_lt ht)
    (jet_coeff_le hd hs hi hf hb) hr hr'.le (fun j => (PktWorld.le_sup w t j).trans hx) h

/-! ### Slopes and quantitative sharpness -/

def slope {ι : Type*} [Fintype ι] (h : ι → ℂ) : MvPowerSeries ι ℂ →ₗ[ℂ] ℂ :=
  ∑ i, h i • coeff (Finsupp.single i 1)

lemma slope_apply {ι : Type*} [Fintype ι] (h : ι → ℂ) (F : MvPowerSeries ι ℂ) :
    slope h F = ∑ i, h i * coeff (Finsupp.single i 1) F := by
  simp [slope]

lemma slope_smul {ι : Type*} [Fintype ι] (c : ℂ) (h : ι → ℂ) (F : MvPowerSeries ι ℂ) :
    slope (c • h) F = c * slope h F := by
  simp [slope_apply, Finset.mul_sum, mul_assoc]

lemma sums_slope {ι : Type*} [Fintype ι] [Ultra w.v] {F : MvPowerSeries ι ℂ}
    {x : ι → ℂ} {y : ℂ} (hs : WorldA.Sums w F x y)
    (hb : ∀ d, w.v (coeff d F) ≤ 1) (hx : w.sup x ≤ 1) :
    w.v (y - (constantCoeff F + slope x F)) ≤ w.sup x ^ 2 := by
  simpa only [slope_apply, mul_comm] using PatchA.sums_ultra_linear hs hb hx

lemma slope_realize {ι : Type*} [Fintype ι] (w : World) [Ultra w.v] {h : ι → ℂ} (hh : w.sup h = 1)
    {a b : ℂ} (ha : w.v a ≤ 1) (hb : w.v b ≤ 1) :
    ∃ A : MvPowerSeries ι ℂ, (∀ d, w.v (coeff d A) ≤ 1) ∧
      constantCoeff A = a ∧ slope h A = b := by
  classical
  have : Nonempty ι := by
    by_contra! he
    rw [PktWorld.sup_of_isEmpty w h] at hh
    exact zero_ne_one hh
  obtain ⟨i, hi⟩ := PktWorld.exists_eq_sup w h
  rw [hh] at hi
  have hn : h i ≠ 0 := by simpa [w.v.eq_zero] using ne_of_eq_of_ne hi one_ne_zero
  refine ⟨C a + (b / h i) • MvPowerSeries.X i, ?_, by simp, ?_⟩
  · intro d
    rw [map_add, map_smul, coeff_C, coeff_X]
    refine (PktWorld.ultra_add _ _).trans (max_le ?_ ?_)
    · split_ifs <;> [exact ha; simp]
    · split_ifs
      · rw [smul_eq_mul, mul_one, map_div₀, hi, div_one]; exact hb
      · simp
  · have e (j : ι) : Finsupp.single j (1 : ℕ) = Finsupp.single i 1 ↔ j = i :=
      (Finsupp.single_left_injective one_ne_zero).eq_iff
    simp [slope_apply, coeff_C, coeff_X, e]
    rw [mul_comm, div_mul_cancel₀ _ hn]

def Sharp {ι κ : Type*} [Fintype ι] (w : World) (F : κ → MvPowerSeries ι ℂ) : Prop :=
  ∀ h, w.sup h = 1 → ¬ (∀ i, w.v (constantCoeff (F i)) < 1 ∧ w.v (slope h (F i)) < 1)

lemma first_le {ι : Type*} [Fintype ι] [Ultra w.v] {h : ι → ℂ} (hh : w.sup h = 1) {B : ℝ}
    {A : MvPowerSeries ι ℂ} (hb : ∀ d, w.v (coeff d A) ≤ B) :
    w.v (constantCoeff A) ≤ B ∧ w.v (slope h A) ≤ B := by
  refine ⟨by simpa using hb 0, ?_⟩
  rw [slope_apply]
  simpa only [PktWorld.loss_ultra, one_mul] using
    PktWorld.v_sum w Finset.univ (fun i => h i * coeff (Finsupp.single i 1) A)
      ((w.v.nonneg _).trans (hb 0)) fun i _ => by
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.v.nonneg _) ((PktWorld.le_sup w h i).trans hh.le)).trans (hb _)

lemma Sharp.perturb {ι κ : Type*} [Fintype ι] [Ultra w.v] {F G : κ → MvPowerSeries ι ℂ}
    (h : Sharp w F) {B : ℝ} (hB : B < 1) (hb : ∀ i d, w.v (coeff d (G i - F i)) ≤ B) :
    Sharp w G := by
  intro t ht hg
  apply h t ht
  intro i
  obtain ⟨h0, h1⟩ := first_le ht (hb i)
  rw [map_sub] at h0 h1
  refine ⟨?_, ?_⟩
  · have : constantCoeff (F i) = constantCoeff (G i) - (constantCoeff (G i) - constantCoeff (F i)) := by ring
    rw [this]; exact (PktWorld.ultra_sub _ _).trans_lt (max_lt (hg i).1 (h0.trans_lt hB))
  · have : slope t (F i) = slope t (G i) - (slope t (G i) - slope t (F i)) := by ring
    rw [this]; exact (PktWorld.ultra_sub _ _).trans_lt (max_lt (hg i).2 (h1.trans_lt hB))

lemma Sharp.detects {ι κ : Type*} [Fintype ι] {F : κ → MvPowerSeries ι ℂ}
    (h : Sharp w F) (hz : ∀ i, constantCoeff (F i) = 0) {t : ι → ℂ} (ht : t ≠ 0) :
    ∃ i, w.sup t ≤ w.v (slope t (F i)) := by
  have : Nonempty ι := (Function.ne_iff.mp ht).nonempty
  obtain ⟨j, hj⟩ := PktWorld.exists_eq_sup w t
  have hp : 0 < w.sup t := PktWorld.sup_pos w |>.mpr ht
  by_contra! hall
  apply h ((t j)⁻¹ • t) (by rw [PktWorld.sup_smul, map_inv₀, hj, inv_mul_cancel₀ hp.ne'])
  intro i
  rw [hz, slope_smul, map_mul, map_inv₀, hj]
  exact ⟨by simp, (inv_mul_lt_one₀ hp).mpr (hall i)⟩

lemma Sharp.injective {ι κ : Type*} [Fintype ι] {F : κ → MvPowerSeries ι ℂ}
    (h : Sharp w F) (hz : ∀ i, constantCoeff (F i) = 0) (t : ι → ℂ)
    (hs : ∀ i, slope t (F i) = 0) : t = 0 := by
  by_contra ht
  obtain ⟨i, hi⟩ := h.detects hz ht
  rw [hs i, map_zero] at hi
  exact (PktWorld.sup_pos w |>.mpr ht).not_ge hi

lemma Sharp.isolated {ι κ : Type*} [Fintype ι] [Ultra w.v] {F : κ → MvPowerSeries ι ℂ}
    (h : Sharp w F) (hz : ∀ i, constantCoeff (F i) = 0) (hb : ∀ i d, w.v (coeff d (F i)) ≤ 1)
    {t : ι → ℂ} (ht : w.sup t < 1) (hs : ∀ i, WorldA.Sums w (F i) t 0) : t = 0 := by
  by_contra hn
  obtain ⟨i, hi⟩ := h.detects hz hn
  have hq := sums_slope (hs i) (hb i) ht.le
  rw [hz, zero_add, zero_sub, w.v.map_neg, sq] at hq
  exact (mul_lt_of_lt_one_right (PktWorld.sup_pos w |>.mpr hn) ht).not_ge (hi.trans hq)

lemma jet_transverse_iff [SmoothKit] {ι : Type*} {f : ι → X.pts → ℂ}
    (hf : ∀ i, f i ∈ X.toPV.forms L) (hne : X.coord z i ≠ 0) (hx : z ∈ zeros f) :
    TransverseAt X.toPV z L f ↔ ∀ h, (∀ a, slope h (markJet X z i L (f a)) = 0) → h = 0 := by
  letI := X.add
  letI := X.fin
  have hden0 : X.coord (0 : X.pts) (SAV.AV.den X) ≠ 0 := by
    have h1 := SAV.PV.coord_lead X.toPV (0 : X.pts)
    intro h0; exact one_ne_zero (h1.symm.trans h0)
  have hreg0 : (avParam X).Reg 0 := ⟨hden0, (avParam X).sep⟩
  have hhis : (avParam X).IsArc 0 ((avParam X).arc 0) := by
    have hex := SmoothKit.exists_arc (avParam X) 0 hreg0
    rw [Params.arc, dif_pos hex]; exact hex.choose_spec
  have heval0 : (avParam X).eval 0 = 0 := by
    funext a
    change ∑ j, (avParam X).mat a j * (X.coord 0 j / X.coord 0 (SAV.AV.den X)) = 0
    simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, (avParam X).center a, zero_mul]
  have hli0 : LinearIndependent ℂ (SAV.PV.Inf.velocity ((avParam X).arc 0)) := by
    rw [SAV.PV.Inf.linearIndependent_velocity_iff ((avParam X).arc 0) (i := SAV.AV.den X)
      (by rw [hhis.1]; exact hden0)]
    apply LinearIndependent.of_comp (SAV.AV.Params.lin (avParam X))
    have heq : (SAV.AV.Params.lin (avParam X)) ∘
        SAV.PV.Inf.velocityAff ((avParam X).arc 0) (SAV.AV.den X) =
        ⇑(Pi.basisFun ℂ (Fin (SAV.AV.g X))) := by
      funext j a
      have hcoeff : coeff (Finsupp.single j 1) ((avParam X).evalInf ((avParam X).arc 0) a) =
          ∑ k, (avParam X).mat a k * coeff (Finsupp.single j 1)
            (((avParam X).arc 0).aff (SAV.AV.den X) k) := by
        change coeff (Finsupp.single j 1) (∑ k, algebraMap ℂ _ ((avParam X).mat a k) *
          ((avParam X).arc 0).aff (SAV.AV.den X) k) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Algebra.smul_def, map_smul, smul_eq_mul]
      change ∑ k, (avParam X).mat a k * coeff (Finsupp.single j 1)
        (((avParam X).arc 0).aff (SAV.AV.den X) k) =
        (Pi.basisFun ℂ (Fin (SAV.AV.g X)) j) a
      rw [← hcoeff, hhis.2 a, heval0, Pi.zero_apply, map_zero, add_zero, coeff_X]
      simp [Pi.basisFun_apply, Pi.single_apply, (Finsupp.single_left_injective one_ne_zero).eq_iff, eq_comm]
    rw [heq]; exact (Pi.basisFun ℂ (Fin (SAV.AV.g X))).linearIndependent
  have hv : LinearIndependent ℂ (SAV.PV.Inf.velocity (Inf.lift X.toPV z + (avParam X).arc 0)) :=
    (SAV.PV.Inf.linearIndependent_velocity_translate ((avParam X).arc 0) z).mpr hli0
  have hξb : (Inf.lift X.toPV z + (avParam X).arc 0).base = z := by
    change z + ((avParam X).arc 0).base = z; rw [hhis.1, add_zero]
  rw [SAV.AV.transverseAt_iff_velocity X hf hx (Inf.lift X.toPV z + (avParam X).arc 0) hξb hv hne]
  simp only [slope_apply, jet_eq hne (hf _)]

end MarkH

/-! ### Layer 4/5: `Inner.PatchKit` -/

namespace PatchProof

open MarkH

private theorem swap_pow {x : ℝ} (hx : 0 ≤ x) (t : ℝ) (k : ℕ) : (x ^ t) ^ k = (x ^ k) ^ t := by
  rw [← Real.rpow_mul_natCast hx, mul_comm, Real.rpow_natCast_mul hx]

private theorem coeff_unit {ι : Type*} {w : World} {F : MvPowerSeries ι ℂ}
    (h : PatchA.CoeffBound w (fun _ => 1) F 1) (α : ι →₀ ℕ) : w.v (coeff α F) ≤ 1 := by
  simpa only [PatchA.monVal_const, one_pow, mul_one] using h α

private theorem interpolate {ι : Type*} {w : World} {ρ : ι → ℝ} {B : ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) {F : MvPowerSeries ι ℂ}
    (h1 : PatchA.CoeffBound w (fun _ => 1) F 1) (h2 : PatchA.CoeffBound w ρ F B)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    PatchA.CoeffBound w (fun i => ρ i ^ t) F (B ^ t) := by
  intro α
  have hmono : PatchA.monVal α (fun i => ρ i ^ t) = PatchA.monVal α ρ ^ t := by
    unfold PatchA.monVal Finsupp.prod
    rw [← Real.finsetProd_rpow _ _ (fun i _ => pow_nonneg (hρ i) _)]
    exact Finset.prod_congr rfl fun i _ => swap_pow (hρ i) _ _
  have hm := PatchA.monVal_nonneg α hρ
  have ha := w.v.nonneg (coeff α F)
  rw [hmono]
  apply le_trans _ (Real.rpow_le_rpow (mul_nonneg ha hm) (h2 α) ht)
  rw [Real.mul_rpow ha hm]
  gcongr
  exact (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge_of_imp ha (coeff_unit h1 α) ht' (by simp))

structure Patch {ι : Type*} (w : World) (n : ι → ℕ) (c : ℂ) (ρ : ι → ℝ)
    (f : ι → (ι → ℂ) → ℂ) : Prop where
  near : ∃ B, PatchC.NearDiagonal w n c ρ f B
  inside (i) : ρ i < 1
  all_in {x} : x ∈ WorldA.disc w (fun _ => 1) → (∀ i, f i x = 0) → x ∈ WorldA.cdisc w ρ

private theorem patch_of_coeff {ι : Type*} [Fintype ι] {w : World} [Ultra w.v]
    {n : ι → ℕ} {c : ℂ} {ρ : ι → ℝ} {f : ι → (ι → ℂ) → ℂ} {B : ℝ}
    (hn : ∀ i, 0 < n i) (hu : ∀ i, w.v (n i : ℂ) = 1)
    (hp : ∀ i, 0 < ρ i) (hs : ∀ i, ρ i ^ n i = w.v c)
    (hr : ∀ i, ρ i < 1) (hB : 0 ≤ B) (hB' : B < w.v c)
    (h : ∀ i, ∃ E, WorldA.HasSeries w (fun _ => 1) (PatchC.error n c f i) E ∧
      PatchA.CoeffBound w (fun _ => 1) E 1 ∧ PatchA.CoeffBound w ρ E B) :
    Patch w n c ρ f := by
  choose E serr e1 e2 using h
  have summ {x} (hx : x ∈ WorldA.cdisc w ρ) (i) := serr i x (PatchA.cdisc_subset_disc hr hx)
  refine ⟨⟨B, hn, hu, hB', hB, hp, hs,
    fun hx i => (e2 i).ultra_value hx (summ hx i),
    fun hx hy _ hd hxy i => (e2 i).ultra_lip hx hy (summ hx i) (summ hy i) hd hxy⟩,
    hr, ?_⟩
  intro x hx hz j
  apply le_of_pow_le_pow_left₀ (hn j).ne' (hp j).le
  rw [hs]
  obtain ⟨i, -, hmax⟩ := Finset.univ.exists_max_image (fun i => w.v (x i) ^ n i) ⟨j, Finset.mem_univ _⟩
  apply (hmax j (Finset.mem_univ _)).trans
  by_contra! hc
  obtain ⟨t, ⟨ht, ht'⟩, htval⟩ : w.v (x i) ^ n i ∈ (fun t : ℝ => w.v c ^ t) '' Set.Ioo 0 1 := by
    have hne : w.v c ≠ 0 := (hB.trans_lt hB').ne'
    exact intermediate_value_Ioo' zero_le_one (by fun_prop (disch := exact Or.inl hne))
      ⟨(Real.rpow_one _).trans_lt hc,
       (pow_lt_one₀ (w.v.nonneg _) (hx i) (hn i).ne').trans_eq (Real.rpow_zero _).symm⟩
  change w.v c ^ t = _ at htval
  have hd : x ∈ WorldA.cdisc w (fun i => ρ i ^ t) := fun k => by
    refine le_of_pow_le_pow_left₀ (hn k).ne' (Real.rpow_nonneg (hp k).le _) ?_
    rw [swap_pow (hp k).le, hs, htval]
    exact hmax k (Finset.mem_univ _)
  have hint := interpolate (fun i => (hp i).le) (e1 i) (e2 i) ht.le ht'.le
  have he := (hint.ultra_value hd (serr i x hx)).trans_lt
    ((Real.rpow_lt_rpow hB hB' ht).trans_eq htval)
  rw [PatchC.error, hz, zero_sub, w.v.map_neg] at he
  have htri : w.v (x i ^ n i) ≤ max (w.v (x i ^ n i - c)) (w.v c) := by
    have hadd := PktWorld.ultra_add (v := w.v) (x i ^ n i - c) c
    rwa [sub_add_cancel] at hadd
  rw [map_pow] at htri
  exact (htri.trans_lt (max_lt he hc)).false

private theorem high_decay {ι : Type*} {n : ι → ℕ} {ρ : ι → ℝ} (hn : ∀ i, 0 < n i)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hp : ∀ i, 0 < ρ i) (hs : ∀ i, ρ i ^ n i = r)
    {wt : ι → ℕ} {N : ℕ} (hN : 0 < N) (hw : ∀ i, n i * wt i ≤ N) :
    ∃ D, 0 ≤ D ∧ D < r ∧ ∀ α : ι →₀ ℕ, N < α.weight wt → PatchA.monVal α ρ ≤ D := by
  let s := r ^ (N : ℝ)⁻¹
  have hpos : 0 < s := Real.rpow_pos_of_pos hr _
  have hlt : s < 1 := Real.rpow_lt_one hr.le hr' (by positivity)
  have he : s ^ N = r := Real.rpow_inv_natCast_pow hr.le hN.ne'
  have hm : ρ ≤ fun i => s ^ wt i := fun i => by
    apply le_of_pow_le_pow_left₀ (hn i).ne' (pow_nonneg hpos.le _)
    rw [hs, ← he, ← pow_mul, mul_comm]
    exact pow_le_pow_of_le_one hpos.le hlt.le (hw i)
  refine ⟨s ^ (N + 1), pow_nonneg hpos.le _,
    (pow_lt_pow_right_of_lt_one₀ hpos hlt N.lt_succ_self).trans_eq he, fun α hα => ?_⟩
  apply (PatchA.monVal_mono α (fun i => (hp i).le) hm).trans
  apply le_trans _ (pow_le_pow_of_le_one hpos.le hlt.le (show N + 1 ≤ α.weight wt from hα))
  rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact le_of_eq (Finset.prod_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm, pow_mul])

theorem patch_of_jets {ι : Type*} [Fintype ι] {w : World} [Ultra w.v]
    {n : ι → ℕ} {c : ℂ} {ρ : ι → ℝ} {f t : ι → (ι → ℂ) → ℂ} {B : ℝ}
    (hn : ∀ i, 0 < n i) (hu : ∀ i, w.v (n i : ℂ) = 1)
    (hc : 0 < w.v c) (hc' : w.v c < 1)
    (hp : ∀ i, 0 < ρ i) (hs : ∀ i, ρ i ^ n i = w.v c)
    {wt : ι → ℕ} {N : ℕ} (hN : 0 < N) (hw : ∀ i, n i * wt i ≤ N)
    {F T : ι → MvPowerSeries ι ℂ}
    (hf : ∀ i, WorldA.HasSeries w (fun _ => 1) (f i) (F i))
    (ht : ∀ i, WorldA.HasSeries w (fun _ => 1) (t i) (T i))
    (jets : ∀ i (α : ι →₀ ℕ), α.weight wt ≤ N →
      coeff α (T i) = coeff α (MvPowerSeries.X i ^ n i - MvPowerSeries.C c))
    (bound : ∀ i, ∀ x ∈ WorldA.disc w (fun _ => 1), w.v (f i x) ≤ 1)
    (hB : B < w.v c)
    (approx : ∀ i, ∀ x ∈ WorldA.disc w ρ, w.v (f i x - t i x) ≤ B) :
    Patch w n c ρ f := by
  obtain ⟨D, hD, hD', decay⟩ := high_decay hn hc hc' hp hs hN hw
  have hr (i : ι) : ρ i < 1 := lt_of_not_ge fun h => hc'.not_ge ((one_le_pow₀ h).trans_eq (hs i))
  refine patch_of_coeff hn hu hp hs hr (hD.trans (le_max_left D B)) (max_lt hD' hB) fun i => ?_
  let M : MvPowerSeries ι ℂ := MvPowerSeries.X i ^ n i - MvPowerSeries.C c
  have m : WorldA.HasSeries w (fun _ => 1) (fun x => x i ^ n i - c) M := by
    have mx := PatchA.hasSeries_poly (w := w) (fun _ => 1) (MvPolynomial.X i ^ n i)
    simp only [map_pow, MvPolynomial.eval_X, MvPolynomial.coe_pow, MvPolynomial.coe_X] at mx
    exact PatchA.hasSeries_sub mx (PatchA.hasSeries_C _ c)
  have hunit := PatchA.gauss_coeffBound (PatchA.hasSeries_gauss (PatchA.hasSeries_sub (hf i) m) (B := 1) fun x hx => by
    have hpow : w.v (x i) ^ n i ≤ 1 := pow_le_one₀ (w.v.nonneg _) (hx i).le
    calc w.v (f i x - (x i ^ n i - c))
        ≤ max (w.v (f i x)) (w.v (x i ^ n i - c)) := PktWorld.ultra_sub _ _
      _ ≤ max 1 (max (w.v (x i) ^ n i) (w.v c)) := by
            rw [← map_pow]; exact max_le_max (bound i x hx) (PktWorld.ultra_sub _ _)
      _ ≤ 1 := max_le le_rfl (max_le hpow hc'.le)) (fun _ => zero_lt_one)
  refine ⟨_, PatchA.hasSeries_sub (hf i) m, hunit, fun α => ?_⟩
  rcases le_or_gt (α.weight wt) N with hlo | hhi
  · have hle : ρ ≤ fun _ => 1 := fun i => (hr i).le
    have hsmall := PatchA.gauss_coeffBound
      (PatchA.hasSeries_gauss (PatchA.hasSeries_restrict (PatchA.hasSeries_sub (hf i) (ht i)) hle) (approx i)) hp α
    rw [map_sub, jets i α hlo] at hsmall
    rw [map_sub]
    exact hsmall.trans (le_max_right ..)
  · have := PatchA.monVal_nonneg α (fun i => (hp i).le)
    exact ((mul_le_of_le_one_left this (coeff_unit hunit α)).trans (decay α hhi)).trans (le_max_left ..)

lemma chord_triangle_ultra (X : SAV.PV) (w : World) [Ultra w.v] (x y z : X.pts) :
    X.chord w x z ≤ max (X.chord w x y) (X.chord w y z) := by
  letI : Fintype X.ι := X.fin
  obtain ⟨m, hm⟩ := PktWorld.exists_peak X w y
  have hmy : w.v (X.coord y m) = X.size w y := hm
  have hsy : 0 < X.size w y := PktWorld.size_pos X w y
  have hsx : 0 < X.size w x := PktWorld.size_pos X w x
  have hsz : 0 < X.size w z := PktWorld.size_pos X w z
  have hmax_nn : 0 ≤ max (X.chord w x y) (X.chord w y z) :=
    le_max_of_le_left (PktWorld.chord_nonneg X w x y)
  unfold SAV.PV.chord World.wedge
  rw [div_le_iff₀ (mul_pos hsx hsz)]
  refine PktWorld.sup_le w (mul_nonneg hmax_nn (mul_pos hsx hsz).le) fun pq => ?_
  let i := pq.1; let j := pq.2
  have hid : X.coord y m * (X.coord x i * X.coord z j - X.coord x j * X.coord z i) =
      X.coord z j * (X.coord x i * X.coord y m - X.coord x m * X.coord y i) -
      X.coord z i * (X.coord x j * X.coord y m - X.coord x m * X.coord y j) +
      X.coord x m * (X.coord y i * X.coord z j - X.coord y j * X.coord z i) := by ring
  refine le_of_mul_le_mul_left ?_ hsy
  calc X.size w y * w.v (X.coord x i * X.coord z j - X.coord x j * X.coord z i)
      = w.v (X.coord y m * (X.coord x i * X.coord z j - X.coord x j * X.coord z i)) := by rw [map_mul, hmy]
    _ ≤ max (w.v (X.coord z j * (X.coord x i * X.coord y m - X.coord x m * X.coord y i) -
                  X.coord z i * (X.coord x j * X.coord y m - X.coord x m * X.coord y j)))
            (w.v (X.coord x m * (X.coord y i * X.coord z j - X.coord y j * X.coord z i))) := by
          rw [hid]; exact PktWorld.ultra_add _ _
    _ ≤ X.size w y * (max (X.chord w x y) (X.chord w y z) * (X.size w x * X.size w z)) := by
          refine max_le ((PktWorld.ultra_sub _ _).trans (max_le ?_ ?_)) ?_
          · rw [map_mul]
            calc w.v (X.coord z j) * w.v (X.coord x i * X.coord y m - X.coord x m * X.coord y i)
                ≤ X.size w z * (X.chord w x y * (X.size w x * X.size w y)) :=
                    mul_le_mul (PktWorld.le_size X w z j) (PktWorld.minor_le_chord X w x y i m) (w.v.nonneg _) hsz.le
              _ ≤ X.size w z * (max (X.chord w x y) (X.chord w y z) * (X.size w x * X.size w y)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_pos hsx hsy).le) hsz.le
              _ = X.size w y * (max (X.chord w x y) (X.chord w y z) * (X.size w x * X.size w z)) := by ring
          · rw [map_mul]
            calc w.v (X.coord z i) * w.v (X.coord x j * X.coord y m - X.coord x m * X.coord y j)
                ≤ X.size w z * (X.chord w x y * (X.size w x * X.size w y)) :=
                    mul_le_mul (PktWorld.le_size X w z i) (PktWorld.minor_le_chord X w x y j m) (w.v.nonneg _) hsz.le
              _ ≤ X.size w z * (max (X.chord w x y) (X.chord w y z) * (X.size w x * X.size w y)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_pos hsx hsy).le) hsz.le
              _ = X.size w y * (max (X.chord w x y) (X.chord w y z) * (X.size w x * X.size w z)) := by ring
          · rw [map_mul]
            calc w.v (X.coord x m) * w.v (X.coord y i * X.coord z j - X.coord y j * X.coord z i)
                ≤ X.size w x * (X.chord w y z * (X.size w y * X.size w z)) :=
                    mul_le_mul (PktWorld.le_size X w x m) (PktWorld.minor_le_chord X w y z i j) (w.v.nonneg _) hsx.le
              _ ≤ X.size w x * (max (X.chord w x y) (X.chord w y z) * (X.size w y * X.size w z)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_pos hsy hsz).le) hsx.le
              _ = X.size w y * (max (X.chord w x y) (X.chord w y z) * (X.size w x * X.size w z)) := by ring

lemma add_chord_eq [NNData] {X : SAV.AV} [X.Standard] [X.Algebraic] {w : World}
    (hd : (avParam X).Disc w 1) (x : X.pts) {s t : Fin (SAV.AV.g X) → ℂ}
    (hs : w.sup s < 1) (ht : w.sup t < 1) :
    letI := X.add
    X.toPV.chord w (x + (avParam X).disc w s) (x + (avParam X).disc w t) = w.sup (s - t) := by
  letI := X.add
  have h1 := hd.addLip x hs ht
  have h2 := hd.addAntilip x hs ht
  rw [div_one] at h1 h2
  exact le_antisymm h1 h2

lemma add_chord_zero [NNData] {X : SAV.AV} [X.Standard] [X.Algebraic] {w : World}
    (hd : (avParam X).Disc w 1) (x : X.pts) {t : Fin (SAV.AV.g X) → ℂ} (ht : w.sup t < 1) :
    letI := X.add
    X.toPV.chord w (x + (avParam X).disc w t) x = w.sup t := by
  letI := X.add
  have h0s : w.sup (0 : Fin (SAV.AV.g X) → ℂ) < 1 := by rw [PktWorld.sup_zero w]; exact one_pos
  have h := add_chord_eq hd x ht h0s
  simpa [hd.zero] using h

variable [NNData] [SAV.MetricKit] [SmoothKit]

private lemma transverse_of_lower {X : SAV.AV} [X.Standard] [X.Algebraic] {w : World} [Ultra w.v]
    {L : ℕ} {f : Fin (SAV.AV.g X) → X.pts → ℂ} {c : ℂ}
    (hd : (avParam X).Disc w 1) (hs : X.slack.toFun w = 1)
    (hf : ∀ i, f i ∈ X.toPV.forms L) (hb : ∀ i y, fee X 1 L w (f i) y ≤ 1)
    (hc : 0 < w.v c) (hc' : w.v c < 1) {x : X.pts} (hx : x ∈ zeros f)
    (lower : ∀ y : X.pts, 0 < X.toPV.chord w y x → X.toPV.chord w y x < w.v c →
      ∃ i, w.v c * X.toPV.chord w y x ≤ fee X 1 L w (f i) y) :
    TransverseAt X.toPV x L f := by
  letI := X.add
  obtain ⟨j, hj⟩ := PktWorld.exists_peak X.toPV w x
  refine (jet_transverse_iff hf (PktWorld.peak_ne X.toPV w x j hj) hx).mpr ?_
  intro h hz
  by_contra hn
  have : Nonempty (Fin (SAV.AV.g X)) := (Function.ne_iff.mp hn).nonempty
  obtain ⟨k, hk⟩ := PktWorld.exists_eq_sup w h
  let t := (c ^ 2 / h k) • h
  have hr : w.sup t = w.v c ^ 2 := by
    rw [PktWorld.sup_smul, map_div₀, map_pow, hk, div_mul_cancel₀ _ (PktWorld.sup_pos w |>.mpr hn).ne']
  have ht0 : 0 < w.sup t := hr.symm ▸ pow_pos hc 2
  have ht : w.sup t < w.v c := by rw [hr, sq]; exact mul_lt_of_lt_one_right hc hc'
  have ht' : w.sup t < 1 := ht.trans hc'
  have he := add_chord_zero hd x ht'
  obtain ⟨i, hl⟩ := lower _ (he.symm ▸ ht0) (he.trans_lt ht)
  rw [he, fee_local hd hs hj ht'] at hl
  have upper := sums_slope (jet_hasSeries hd hj (hf i) t fun a => (PktWorld.le_sup w t a).trans_lt ht')
    (jet_coeff_le hd hs hj (hf i) (hb i)) ht'.le
  rw [jet_const, hx i, zero_div, slope_smul, hz, mul_zero, add_zero, sub_zero] at upper
  exact (sq _ |>.trans_lt (mul_lt_mul_of_pos_right ht ht0)).not_ge (hl.trans upper)

private lemma patch_results {X : SAV.AV} [X.Standard] [X.Algebraic] {w : World} [Ultra w.v]
    {L : ℕ} {f : Fin (SAV.AV.g X) → X.pts → ℂ} {c : ℂ} {z : X.pts} {j : X.ι}
    (hd : (avParam X).Disc w 1) (hs : X.slack.toFun w = 1) (hj : X.toPV.Peak w z j)
    (hf : ∀ i, f i ∈ X.toPV.forms L) (hb : ∀ i y, fee X 1 L w (f i) y ≤ 1)
    {n : Fin (SAV.AV.g X) → ℕ} {ρ : Fin (SAV.AV.g X) → ℝ} (hc' : w.v c < 1)
    (P : Patch w n c ρ (fun i => localFn X w z j L (f i))) :
    Inner.Results X w z n ρ L f := by
  letI := X.add
  obtain ⟨B, H⟩ := P.near
  let chart (t : Fin (SAV.AV.g X) → ℂ) := z + (avParam X).disc w t
  let coord (x : X.pts) := (avParam X).eval (x - z)
  have left {t} (ht : w.sup t < 1) : coord (chart t) = t := by
    change (avParam X).eval (z + (avParam X).disc w t - z) = t
    rw [add_sub_cancel_left, hd.eval ht]
  have inv {x} (hx : X.toPV.chord w x z < 1) : w.sup (coord x) < 1 ∧ chart (coord x) = x := by
    obtain ⟨t, ht, rfl⟩ := hd.addSurj (hx.trans_eq (one_pow _).symm)
    rw [left ht]; exact ⟨ht, rfl⟩
  have zero {t} (ht : w.sup t < 1) :
      (∀ i, localFn X w z j L (f i) t = 0) ↔ chart t ∈ zeros f := by
    simp only [localFn, div_eq_zero_iff, pow_ne_zero _ (hd.addNe hj ht), or_false]
    rfl
  have root {x} (h0 : x ∈ zeros f) (hx : X.toPV.chord w x z < 1) :
      coord x ∈ WorldA.cdisc w ρ ∧ ∀ i, localFn X w z j L (f i) (coord x) = 0 := by
    obtain ⟨ht, he⟩ := inv hx
    have hz := (zero ht).mpr (he.symm ▸ h0)
    exact ⟨P.all_in (fun a => (PktWorld.le_sup w (coord x) a).trans_lt ht) hz, hz⟩
  refine ⟨?_, fun h0 hx => H.radius (root h0 hx).1 (root h0 hx).2, ?_, ?_⟩
  · refine (Set.BijOn.ncard_eq (f := coord) ?_).trans H.count
    refine ⟨fun x hx => root hx.1 hx.2, fun x hx y hy he =>
      (inv hx.2).2.symm.trans ((congrArg chart he).trans (inv hy.2).2), ?_⟩
    rintro t ⟨ht, hz⟩
    have ht' := sup_lt_of_forall w one_pos fun i => (ht i).trans_lt (P.inside i)
    exact ⟨chart t, ⟨(zero ht').mp hz, (add_chord_zero hd z ht').trans_lt ht'⟩, left ht'⟩
  · intro x h0 hx
    apply transverse_of_lower hd hs hf hb H.cpos hc' h0
    intro y hy0 hy
    have hz := (chord_triangle_ultra X.toPV w y x z).trans_lt (max_lt (hy.trans hc') hx)
    have he : X.toPV.chord w y x = w.sup (coord y - coord x) :=
      (congrArg₂ _ (inv hz).2.symm (inv hx).2.symm).trans (add_chord_eq hd z (inv hz).1 (inv hx).1)
    have near (i : Fin (SAV.AV.g X)) : w.v (coord y i - coord x i) < ρ i := by
      refine (PktWorld.le_sup w (coord y - coord x) i).trans_lt ((he.symm.trans_lt hy).trans_le ?_)
      rw [← H.scale i]
      exact pow_le_of_le_one (H.pos i).le (P.inside i).le (H.positive i).ne'
    have : Nonempty (Fin (SAV.AV.g X)) :=
      (Function.ne_iff.mp ((PktWorld.sup_pos w).mp (hy0.trans_eq he))).nonempty
    obtain ⟨k, hk⟩ := PktWorld.exists_eq_sup w (coord y - coord x)
    obtain ⟨i, hi⟩ := H.lower (root h0 hx).1 (root h0 hx).2 near k
    rw [← fee_local hd hs hj (inv hz).1,
      show z + (avParam X).disc w (coord y) = y from (inv hz).2] at hi
    refine ⟨i, ?_⟩
    rw [he, ← hk]
    exact hi.trans (mul_le_of_le_one_left (by
      change 0 ≤ w.v _ * _; exact mul_nonneg (w.v.nonneg _) (pow_nonneg (PktWorld.weight_pos X w _).le _))
      (P.inside k).le)
  · intro x y hx0 hx hy0 hy near
    suffices coord x = coord y from (inv hx).2.symm.trans ((congrArg chart this).trans (inv hy).2)
    funext k
    obtain ⟨i, hi⟩ := H.lower (root hy0 hy).1 (root hy0 hy).2 near k
    rw [(root hx0 hx).2, map_zero, mul_zero] at hi
    apply sub_eq_zero.mp
    apply w.v.eq_zero.mp
    have h0 : w.v (coord x k - coord y k) ≤ 0 := by nlinarith [H.cpos, w.v.nonneg (coord x k - coord y k)]
    exact le_antisymm h0 (w.v.nonneg _)

theorem patchKit_proof : Inner.PatchKit where
  patch := by
    intro X _ _ w _ z j hd hs hj n c ρ hn hu hc hc' hp scale N hN hw L f t hf ht jets hb B hB approx
    refine patch_results hd hs hj hf hb hc'
      (patch_of_jets hn hu hc hc' hp scale hN hw
        (fun i => jet_hasSeries hd hj (hf i))
        (fun i => jet_hasSeries hd hj (ht i)) jets ?_ hB ?_)
    · intro i x hx
      rw [← fee_local hd hs hj (sup_lt_of_forall w one_pos hx)]
      exact hb i _
    · intro i x hx
      have hr (a : Fin (SAV.AV.g X)) : ρ a < 1 :=
        lt_of_not_ge fun h => hc'.not_ge ((one_le_pow₀ h).trans_eq (scale a))
      have h := approx i x hx
      rw [fee_local hd hs hj (sup_lt_of_forall w one_pos fun a => (hx a).trans (hr a)),
        localFn, Pi.sub_apply, sub_div] at h
      exact h

end PatchProof
end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
