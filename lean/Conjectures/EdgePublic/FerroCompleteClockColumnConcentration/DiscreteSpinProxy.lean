import Mathlib
import Conjectures.EdgePublic.FerroFixedLengthConcentration.Color
import Conjectures.EdgePublic.FerroFixedLengthConcentration.Replace
import Conjectures.EdgePublic.FerroFixedLengthConcentration.FinishCenter
import Conjectures.EdgePublic.FerroFixedLengthConcentration.Transfer

noncomputable section
namespace FCCC.DSP

open Finset Equiv Filter FTOD FTOD.FixedClock FTOD.FLC FTOD.Press FTOD.FixedClock.Final
open scoped Classical Topology Matrix.Norms.L2Operator

abbrev EI := Z × Fin 3

def shiftEdge {l : ℕ} (x : X l) (e : EI) : E l := (x + md l e.1, e.2)

/-- Helper: coarse slice index `j.val / K < D`. -/
private def coarseIdx {D K : ℕ} (hK : 0 < K) (hD : 0 < D) (j : T (K * D - 1)) : Fin D :=
  ⟨j.val / K, Nat.div_lt_of_lt_mul (by
    have hj : j.val < K * D - 1 + 1 := j.isLt
    have hpos : 0 < K * D := Nat.mul_pos hK hD
    omega)⟩

/-- For `D` coarse slices each subdivided into `K` fine slices (`D' + 1 = K * D`),
the indicator that none of the forbidden edges `U r` fire during coarse slice `r`. -/
def missBits {l D K : ℕ} (hK : 0 < K) (hD : 0 < D) (U : Fin D → Finset EI)
    (x : X l) (b : Bits l (K * D - 1)) : ℝ :=
  if ∀ j : T (K * D - 1), ∀ e ∈ U (coarseIdx hK hD j),
    b (j, shiftEdge x e) = false
  then 1 else 0

lemma missBits_unit {l D K : ℕ} (hK : 0 < K) (hD : 0 < D) (U : Fin D → Finset EI)
    (x : X l) (b : Bits l (K * D - 1)) :
    0 ≤ missBits hK hD U x b ∧ missBits hK hD U x b ≤ 1 := by
  unfold missBits; split_ifs <;> norm_num

lemma missBits_abs {l D K : ℕ} (hK : 0 < K) (hD : 0 < D) (U : Fin D → Finset EI)
    (x : X l) (b : Bits l (K * D - 1)) :
    |missBits hK hD U x b| ≤ 1 := by
  have h := missBits_unit hK hD U x b
  exact abs_le.mpr ⟨by linarith, h.2⟩

private def edgeVerts {D : ℕ} (U : Fin D → Finset EI) : Finset Z :=
  (Finset.univ : Finset (Fin D)).biUnion fun r =>
    (U r).biUnion fun e => {e.1, e.1 + fun i => if i = e.2 then 1 else 0}

private def edgeShifts {D : ℕ} (U : Fin D → Finset EI) : Finset Z :=
  (Finset.univ : Finset (Fin D)).biUnion fun r => (U r).image Prod.fst

private lemma missBits_local {l D K : ℕ} (hK : 0 < K) (hD : 0 < D) (U : Fin D → Finset EI)
    (x : X l) (b c : Bits l (K * D - 1))
    (_h : ∀ z ∈ halo (edgeVerts U), True)
    (hagree : ∀ j : T (K * D - 1), ∀ e ∈ U (coarseIdx hK hD j),
      b (j, shiftEdge x e) = c (j, shiftEdge x e)) :
    missBits hK hD U x b = missBits hK hD U x c := by
  unfold missBits
  refine if_congr (forall_congr' fun j => forall_congr' fun e => forall_congr' fun he => ?_) rfl rfl
  rw [hagree j e he]

private def scoreBits {l D K : ℕ} (hK : 0 < K) (hD : 0 < D) (U : Fin D → Finset EI)
    (a : X l → ℝ) (b : Bits l (K * D - 1)) : ℝ :=
  ∑ x : X l, a x * missBits hK hD U x b

private lemma scoreBits_lip {l D K : ℕ} (hK : 0 < K) (hD : 0 < D) (U : Fin D → Finset EI)
    (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (z : Slot l (K * D - 1)) (b c : Bits l (K * D - 1)) (hbc : ∀ i, i ≠ z → b i = c i) :
    |scoreBits hK hD U a b - scoreBits hK hD U a c| ≤ ((edgeShifts U).card + 1 : ℝ) := by
  unfold scoreBits
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let affected : Finset (X l) := (edgeShifts U).image fun s => z.2.1 - md l s
  have hzero (x : X l) (hx : x ∉ affected) :
      |a x * missBits hK hD U x b - a x * missBits hK hD U x c| = 0 := by
    have heq : missBits hK hD U x b = missBits hK hD U x c := by
      refine missBits_local hK hD U x b c (fun _ _ => trivial) fun j e he => ?_
      apply hbc
      intro hEq
      have hfst : x + md l e.1 = z.2.1 := congrArg (fun s : Slot l (K * D - 1) => s.2.1) hEq
      have hx_eq : x = z.2.1 - md l e.1 := eq_sub_of_add_eq hfst
      apply hx
      exact Finset.mem_image.mpr ⟨e.1,
        Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩,
        hx_eq.symm⟩
    rw [heq, sub_self, abs_zero]
  have hsub : ∑ x : X l, |a x * missBits hK hD U x b - a x * missBits hK hD U x c| =
      ∑ x ∈ affected, |a x * missBits hK hD U x b - a x * missBits hK hD U x c| := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hzero x hx
  rw [hsub]
  calc ∑ x ∈ affected, |a x * missBits hK hD U x b - a x * missBits hK hD U x c|
      ≤ ∑ _x ∈ affected, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← mul_sub, abs_mul]
        have hd : |missBits hK hD U x b - missBits hK hD U x c| ≤ 1 := by
          have hb := missBits_unit hK hD U x b
          have hc := missBits_unit hK hD U x c
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        exact (mul_le_of_le_one_left (abs_nonneg _) (ha x)).trans hd
    _ = (affected.card : ℝ) := by simp
    _ ≤ ((edgeShifts U).card : ℝ) := by exact_mod_cast Finset.card_image_le
    _ ≤ ((edgeShifts U).card + 1 : ℝ) := by linarith

private def localMeanU {l D K : ℕ} (hK : 0 < K) (hD : 0 < D) (U : Fin D → Finset EI)
    (s : ℝ) (u : Spins l (K * D - 1)) (x : X l) : ℝ :=
  mix (chance s u) (missBits hK hD U x)

private lemma localMeanU_abs {l D K : ℕ} (hK : 0 < K) (hD : 0 < D) (U : Fin D → Finset EI)
    {s : ℝ} (hs : 0 ≤ s) (u : Spins l (K * D - 1)) (x : X l) :
    |localMeanU hK hD U s u x| ≤ 1 :=
  mix_bound (chance_unit hs u) (missBits_abs hK hD U x)

private lemma localMeanU_reads {l D K : ℕ} (hK : 0 < K) (hD : 0 < D) (U : Fin D → Finset EI)
    (s : ℝ) (u v : Spins l (K * D - 1)) (x : X l)
    (h : ∀ i : T (K * D - 1), ∀ z ∈ edgeVerts U, u i (x + md l z) = v i (x + md l z)) :
    localMeanU hK hD U s u x = localMeanU hK hD U s v x := by
  let Q (p : Slot l (K * D - 1)) : Prop :=
    ∃ e ∈ U (coarseIdx hK hD p.1), p.2 = shiftEdge x e
  refine mix_local (chance s u) (chance s v) (missBits hK hD U x) Q ?_ ?_
  · rintro ⟨j, e'⟩ ⟨e, he, rfl⟩
    refine chance_local s u v (j, shiftEdge x e) (fun i => ?_) (fun i => ?_)
    · exact h i e.1 (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨e, he, by simp⟩⟩)
    · have htip : tip (shiftEdge x e) = x + md l (e.1 + fun d => if d = e.2 then 1 else 0) := by
        funext d
        change (x d + (e.1 d : ZMod (l + 3))) + (if d = e.2 then 1 else 0) =
          x d + (((e.1 d + if d = e.2 then 1 else 0 : ℤ)) : ZMod (l + 3))
        split_ifs <;> simp [add_assoc]
      rw [htip]
      exact h i (e.1 + fun d => if d = e.2 then 1 else 0)
        (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨e, he, by simp⟩⟩)
  · intro b c hbc
    exact missBits_local hK hD U x b c (fun _ _ => trivial) fun j e he =>
      hbc (j, shiftEdge x e) ⟨e, he, rfl⟩

private lemma mix_scoreBits {l D K : ℕ} (hK : 0 < K) (hD : 0 < D) (U : Fin D → Finset EI)
    (s : ℝ) (a : X l → ℝ) (u : Spins l (K * D - 1)) :
    mix (chance s u) (scoreBits hK hD U a) = ∑ x, a x * localMeanU hK hD U s u x := by
  simp only [localMeanU, mix, scoreBits, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private def actualU {l D K : ℕ} (hK : 0 < K) (hD : 0 < D) (U : Fin D → Finset EI)
    (a c : X l → ℝ) (p : FixedClock.Path l (K * D - 1)) : ℝ :=
  ∑ x, a x * (missBits hK hD U x (mask p) - c x)

private def tiltU {l D K : ℕ} (hK : 0 < K) (hD : 0 < D) (U : Fin D → Finset EI)
    (a : X l → ℝ) (q : ℝ) (p : FixedClock.Path l (K * D - 1)) : ℝ :=
  Real.exp (q * scoreBits hK hD U a (mask p))

private lemma tiltU_size {l D K : ℕ} (hK : 0 < K) (hD : 0 < D) (U : Fin D → Finset EI)
    (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1) {q : ℝ} (hq : 0 < q)
    (p : FixedClock.Path l (K * D - 1)) :
    Real.exp (-(q * V l)) ≤ tiltU hK hD U a q p ∧ tiltU hK hD U a q p ≤ Real.exp (q * V l) := by
  have h : |scoreBits hK hD U a (mask p)| ≤ V l := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x : X l, |a x * missBits hK hD U x (mask p)|
        ≤ ∑ _x : X l, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (ha x)).trans
            (missBits_abs hK hD U x (mask p))
      _ = V l := by simp
  rw [tiltU, Real.exp_le_exp, Real.exp_le_exp, ← mul_neg]
  exact ⟨mul_le_mul_of_nonneg_left (abs_le.mp h).1 hq.le,
    mul_le_mul_of_nonneg_left (abs_le.mp h).2 hq.le⟩

private lemma safe_tiltU {l D K : ℕ} (hK : 0 < K) (hD : 0 < D) (U : Fin D → Finset EI)
    {q : ℝ} (hq : 0 < q) (hsmall : ((edgeShifts U).card + 1 : ℝ) * q ≤ 1)
    (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1) :
    SafeTilt (3 * (((edgeShifts U).card + 1 : ℝ) * q)) (tiltU hK hD U a q) := by
  refine ⟨fun p => (Real.exp_pos _).le, fun p i r s S e => ?_⟩
  have hdiff : ∀ z : Slot l (K * D - 1),
      z ≠ (i, e) → mask (Function.update p i (r * tau l e * s, insert e S)) z =
        mask (Function.update p i (r * s, S)) z := by
    intro z hz
    dsimp [mask]
    by_cases h1 : z.1 = i
    · have he : z.2 ≠ e := fun h2 => hz (Prod.ext h1 h2)
      simp [h1, he]
    · simp [h1]
  have hlip : |scoreBits hK hD U a (mask (Function.update p i (r * tau l e * s, insert e S))) -
      scoreBits hK hD U a (mask (Function.update p i (r * s, S)))| ≤
      ((edgeShifts U).card + 1 : ℝ) :=
    scoreBits_lip hK hD U a ha (i, e) _ _ hdiff
  unfold tiltU
  exact exp_delta (by
    rw [← mul_sub, abs_mul, abs_of_pos hq, mul_comm q]
    exact mul_le_mul_of_nonneg_right hlip hq.le) hsmall

private lemma price_choiceU {D : ℕ} {β ε : ℝ} (hD : 0 < D) (U : Fin D → Finset EI)
    (hb : 0 < β) (he : 0 < ε) :
    let L : ℝ := (edgeShifts U).card + 1
    ∃ K : ℕ, 0 < K ∧ dt β (K * D - 1) ≤ 1 ∧
      (3 * ((K * D - 1 : ℕ) : ℝ) + 3) * L * 1000000 * (dt β (K * D - 1)) ^ 2 ≤ ε / 4 := by
  intro L
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (max (β / 2) (3000000 * L * β ^ 2 / ε))
  obtain ⟨h1, h2⟩ := max_lt_iff.mp hM
  let K : ℕ := M + 1
  have hK : 0 < K := Nat.succ_pos M
  have hKD_ge : (M : ℝ) + 1 ≤ ((K * D : ℕ) : ℝ) := by
    have : K ≤ K * D := Nat.le_mul_of_pos_right K hD
    have : M + 1 ≤ K * D := this
    exact_mod_cast this
  have hKD_eq : ((K * D - 1 : ℕ) : ℝ) + 1 = ((K * D : ℕ) : ℝ) := by
    have hpos : 1 ≤ K * D := Nat.mul_pos hK hD
    exact_mod_cast Nat.sub_add_cancel hpos
  have hdt_eq : dt β (K * D - 1) = β / (2 * ((K * D : ℕ) : ℝ)) := by
    unfold dt; rw [hKD_eq, div_div]
  refine ⟨K, hK, ?_, ?_⟩
  · rw [hdt_eq, div_le_one (by linarith [hKD_ge, (Nat.cast_nonneg (α := ℝ) M)] : 0 < 2 * ((K * D : ℕ) : ℝ))]
    linarith [h1, hKD_ge]
  · rw [hdt_eq]
    have hnum : (3 * ((K * D - 1 : ℕ) : ℝ) + 3) * L * 1000000 *
        (β / (2 * ((K * D : ℕ) : ℝ))) ^ 2 =
        (3000000 * L * β ^ 2) / (4 * ((K * D : ℕ) : ℝ)) := by
      have h3 : 3 * ((K * D - 1 : ℕ) : ℝ) + 3 = 3 * ((K * D : ℕ) : ℝ) := by linarith [hKD_eq]
      rw [h3]; have hpos : (0 : ℝ) < (K * D : ℕ) := by linarith [hKD_ge, (Nat.cast_nonneg (α := ℝ) M)]
      field_simp [hpos.ne']; ring
    rw [hnum, div_le_iff₀ (by linarith [hKD_ge, (Nat.cast_nonneg (α := ℝ) M)] : 0 < 4 * ((K * D : ℕ) : ℝ))]
    have := (div_lt_iff₀ he).mp h2
    nlinarith [this, hKD_ge, he]

theorem missBits_cost {D : ℕ} (hD : 0 < D) (U : Fin D → Finset EI)
    {β ε : ℝ} (hb : 0 < β) (he : 0 < ε) :
    ∃ (K : ℕ) (hK : 0 < K) (d : ℝ), 0 < d ∧
      ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ l : ℕ, ∃ c : X l → ℝ, ∀ a : X l → ℝ, (∀ x, |a x| ≤ 1) →
        ∑ p : FixedClock.Path l (K * D - 1),
          law β p * weight t (net p) *
            Real.exp (d * t * ∑ x, a x * (missBits hK hD U x (mask p) - c x)) ≤
          part l β t * Real.exp (ε * (d * t) * V l) := by
  let L : ℝ := (edgeShifts U).card + 1
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨K, hK, hs, herr⟩ := price_choiceU hD U hb he
  set D' := K * D - 1
  obtain ⟨r, hr, hspin⟩ := spin_cost D' hb (show 0 < ε / 4 by positivity) (edgeVerts U)
  let P0 : ℝ := (3 * ((D' : ℝ) + 1)) * L * 1000000
  have hP0 : 0 < P0 := by dsimp [P0]; positivity
  let d : ℝ := min (r * ε / 8) (min (1 / (3 * L)) (ε / (4 * P0 * (3 * L))))
  have hd : 0 < d := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨K, hK, d, hd, fun t ht ht' l => ?_⟩
  let f : Spins l D' → X l → ℝ := localMeanU hK hD U (dt β D')
  refine ⟨avgSpin β t f, fun a ha => ?_⟩
  set q := d * t
  have hq : 0 < q := mul_pos hd ht
  have hd_le_1 : d ≤ 1 / (3 * L) := (min_le_right _ _).trans (min_le_left _ _)
  have hd_le_2 : d ≤ ε / (4 * P0 * (3 * L)) := (min_le_right _ _).trans (min_le_right _ _)
  have hq_small1 : L * q ≤ 1 := by
    have : q ≤ 1 / (3 * L) := (mul_le_of_le_one_right hd.le ht').trans hd_le_1
    have h1 := mul_le_mul_of_nonneg_left this hL.le
    have : L * (1 / (3 * L)) = 1 / 3 := by field_simp [hL.ne']
    linarith
  have hδ_le1 : 3 * (L * q) ≤ 1 := by
    have : q ≤ 1 / (3 * L) := (mul_le_of_le_one_right hd.le ht').trans hd_le_1
    have h1 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 3 * L)
    have : 3 * L * (1 / (3 * L)) = 1 := by field_simp [hL.ne']
    linarith
  have hcost_δ : P0 * (3 * (L * q)) ≤ ε / 4 := by
    have : q ≤ ε / (4 * P0 * (3 * L)) := (mul_le_of_le_one_right hd.le ht').trans hd_le_2
    have h1 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ P0 * (3 * L))
    have h2 : P0 * (3 * L) * (ε / (4 * P0 * (3 * L))) = ε / 4 := by field_simp [hL.ne', hP0.ne']
    linarith
  have hcard_slot : (Fintype.card (Slot l D') : ℝ) = (3 * ((D' : ℝ) + 1)) * (V l : ℝ) := by
    simp only [Slot, E, T, Fintype.card_prod, Fintype.card_fin, volume_card]
    push_cast; ring
  have hsafe := safe_tiltU (D := D) hK hD U hq hq_small1 a ha
  have hrep := replace_all hb hs t (by positivity : 0 ≤ 3 * (L * q)) hδ_le1
    (tiltU hK hD U a q) hsafe (scoreBits hK hD U a) hL (scoreBits_lip hK hD U a ha)
  have hgap : FLC.expect D' β t (fun p _ => tiltU hK hD U a q p * actualU hK hD U a (avgSpin β t f) p) -
      FLC.expect D' β t (fun p u => tiltU hK hD U a q p * FLC.ideal f a (avgSpin β t f) u) ≤
      (ε / 2) * (V l : ℝ) * fee β t (tiltU hK hD U a q) := by
    have heq_sub : FLC.expect D' β t (fun p _ => tiltU hK hD U a q p * actualU hK hD U a (avgSpin β t f) p) -
        FLC.expect D' β t (fun p u => tiltU hK hD U a q p * FLC.ideal f a (avgSpin β t f) u) =
        FLC.expect D' β t (fun p u => tiltU hK hD U a q p *
          (scoreBits hK hD U a (mask p) - mix (chance (dt β D') u) (scoreBits hK hD U a))) := by
      rw [expect_sub]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u _ => ?_
      dsimp only
      rw [mix_scoreBits]
      simp only [actualU, FLC.ideal, scoreBits, f, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [heq_sub]
    refine hrep.trans ?_
    rw [hcard_slot]
    have hcoeff_eq : (3 * ((D' : ℝ) + 1)) * (V l : ℝ) * (L * (1000000 * ((dt β D') ^ 2 + 3 * (L * q)) *
        fee β t (tiltU hK hD U a q))) =
        (P0 * (dt β D') ^ 2 + P0 * (3 * (L * q))) * (V l : ℝ) * fee β t (tiltU hK hD U a q) := by
      dsimp [P0]; ring
    rw [hcoeff_eq]
    have hdt_err : P0 * (dt β D') ^ 2 ≤ ε / 4 := by
      simpa only [P0, show (3 * ((D' : ℝ) + 1)) = 3 * (D' : ℝ) + 3 by ring] using herr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (volume_pos l).le)
      (pay_nn hb t hsafe.1)
  have hsp := hspin l t ht ht' f (localMeanU_abs hK hD U (gap_nn hb D'))
    (localMeanU_reads hK hD U (dt β D')) a ha
  have hqr : 8 * q ≤ (r * t) * ε := by
    have : d ≤ r * ε / 8 := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right this ht.le]
  have huse : FLC.expect D' β t (fun p u => tiltU hK hD U a q p * (FLC.ideal f a (avgSpin β t f) u - ε / 2 * V l)) ≤ 0 := by
    let B := q * V l
    let C := ε / 4 * V l
    have hc' : FLC.expect D' β t (fun _ u => Real.exp ((r * t) * FLC.ideal f a (avgSpin β t f) u)) ≤
        part l β t * Real.exp ((r * t) * C) := by
      unfold FLC.expect; rw [Finset.sum_comm]
      simp only [div_mul_eq_mul_div, ← Finset.sum_div] at hsp
      rw [div_le_iff₀ (part_pos l hb t)] at hsp
      simp only [← Finset.sum_mul]
      calc ∑ u : Spins l D', (∑ p : FixedClock.Path l D', joint β t p u) *
            Real.exp ((r * t) * FLC.ideal f a (avgSpin β t f) u)
          ≤ Real.exp (ε * (r * t) * V l / 4) * part l β t := hsp
        _ = part l β t * Real.exp ((r * t) * C) := by dsimp [C]; ring
    have tx (p : FixedClock.Path l D') (u : Spins l D') :
        (r * t) * (tiltU hK hD U a q p * (FLC.ideal f a (avgSpin β t f) u - ε / 2 * V l)) ≤
        Real.exp (-B - (r * t) * C) * Real.exp ((r * t) * FLC.ideal f a (avgSpin β t f) u) - Real.exp (-B) := by
      have hm := tiltU_size hK hD U a ha hq p
      rw [show ε / 2 * V l = 2 * C by dsimp [C]; ring]
      exact FixedClock.FinishCost.tangent hm.1 hm.2 (by
        dsimp [B, C]; linarith [mul_le_mul_of_nonneg_right hqr (volume_pos l).le])
    have h := exp_mono (t := t) hb tx
    rw [exp_mul, ← expect_sub, exp_mul, exp_const] at h
    have h1 := mul_le_mul_of_nonneg_left hc' (Real.exp_pos (-B - (r * t) * C)).le
    rw [mul_left_comm _ (part l β t), ← Real.exp_add, sub_add_cancel, mul_comm (part l β t)] at h1
    exact nonpos_of_mul_nonpos_right (by linarith [h, h1]) (mul_pos hr ht)
  have hact : FLC.expect D' β t (fun p _ => tiltU hK hD U a q p *
      (actualU hK hD U a (avgSpin β t f) p - ε * V l)) ≤ 0 := by
    simp only [mul_sub, mul_comm (tiltU hK hD U a q _) (ε * _),
      mul_comm (tiltU hK hD U a q _) (ε / 2 * _)] at huse ⊢
    rw [← expect_sub, exp_mul (ε / 2 * V l)] at huse
    rw [← expect_sub, exp_mul (ε * V l)]
    unfold fee at hgap; linarith
  let C := ∑ x, a x * avgSpin β t f x
  have hback (p : FixedClock.Path l D') (_ : Spins l D') :
      Real.exp (q * actualU hK hD U a (avgSpin β t f) p) - Real.exp (ε * q * V l) ≤
        (q * Real.exp (-(q * C))) *
          (tiltU hK hD U a q p * (actualU hK hD U a (avgSpin β t f) p - ε * V l)) := by
    rw [show ε * q * V l = q * (ε * V l) by ring, tiltU]
    have he : scoreBits hK hD U a (mask p) = actualU hK hD U a (avgSpin β t f) p + C := by
      simp only [scoreBits, actualU, C, mul_sub, Finset.sum_sub_distrib, sub_add_cancel]
    rw [he]
    exact FixedClock.FinishCost.back q
  have hi := exp_mono (t := t) hb hback
  rw [← expect_sub, exp_const, exp_mul] at hi
  have h1 := hi.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hact)
  rw [expect_plain, mul_comm (Real.exp _), sub_nonpos] at h1
  simpa only [actualU, mul_assoc] using h1

private lemma reindex_exp_eq {α : Type} [Fintype α] [DecidableEq α]
    (e : α ≃ α) (M : Matrix α α ℝ) :
    Matrix.reindexAlgEquiv ℝ ℝ e (NormedSpace.exp M) =
      NormedSpace.exp (Matrix.reindexAlgEquiv ℝ ℝ e M) := by
  let _ : NormedAlgebra ℚ (Matrix α α ℝ) := .restrictScalars ℚ ℝ _
  let φ : Matrix α α ℝ →ₐ[ℝ] Matrix α α ℝ := Matrix.reindexAlgEquiv ℝ ℝ e
  exact NormedSpace.map_exp φ φ.toLinearMap.continuous_of_finiteDimensional M

private lemma absorb_aux {u ε : ℝ} (hu : 0 < u) (he : 0 < ε) :
    ∀ᶠ l in atTop, 4 * decay u l ≤ ε ∧ 4 * decay u l ≤ decay (u / 2) l := by
  have hd := decay_lim (half_pos hu)
  have hh := decay_lim hu
  filter_upwards [hh.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)),
      hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with l hl hk
  constructor
  · linarith only [show decay u l < ε / 4 from hl]
  conv_lhs => rw [show u = u / 2 + u / 2 by ring, decay_add]
  linarith only [mul_le_mul_of_nonneg_right (show decay (u / 2) l ≤ 1 / 4 from hk.le)
    (decay_pos (u / 2) l).le]

/-- Full volume exponential tail for any coarse-slice missing-edge product `missBits`
at zero magnetic field `(β, 0)`. -/
theorem missBits_tail {D : ℕ} (hD : 0 < D) (U : Fin D → Finset EI)
    {β ε : ℝ} (hb : 0 < β) (he : 0 < ε) :
    ∃ (K : ℕ) (hK : 0 < K) (c : ℝ) (N : ℕ), 0 < c ∧
      ∀ l ≥ N, ∀ a : X l → ℝ, (∀ x, |a x| ≤ 1) →
        let p0 := (∑ p : FixedClock.Path l (K * D - 1),
          law β p * weight 0 (net p) * missBits hK hD U 0 (mask p)) / part l β 0
        (∑ p : FixedClock.Path l (K * D - 1),
          law β p * weight 0 (net p) *
            flag (ε * V l) |∑ x, a x * (missBits hK hD U x (mask p) - p0)|) / part l β 0 ≤
          Real.exp (-c * V l) := by
  let q := ε / 8
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨K, hK, d, hd, hcost⟩ := missBits_cost hD U hb hq
  set D' := K * D - 1
  obtain ⟨t, r, k, ht, ht1, hqt, hr, hp⟩ := small_tilt hb (mul_pos hd hq)
  obtain ⟨g, b, hb', hg, hcut⟩ := quota_cut hb k hr
  let u := min (d * t * q) g
  have hu : 0 < u := lt_min (by positivity) hg
  have hlim : ∀ᶠ l in atTop,
      4 * decay u l ≤ q ∧ 4 * decay u l ≤ decay (u / 2) l := absorb_aux hu hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hp.and hcut).and hlim)
  refine ⟨K, hK, u / 2, N, half_pos hu, fun l hl a ha => ?_⟩
  obtain ⟨⟨hlp, hlc⟩, h0, h1⟩ := hN l hl
  obtain ⟨c, hc⟩ := hcost t ht ht1 l
  let avP (F : FixedClock.Path l D' → ℝ) :=
    (∑ p : FixedClock.Path l D', law β p * weight 0 (net p) * F p) / part l β 0
  have hlaw_sum : ∑ p : FixedClock.Path l D', law β p * weight 0 (net p) = part l β 0 := by
    simpa only [part, total] using sum_law (D := D') (l := l) β (weight 0)
  have hlaw_nn (p : FixedClock.Path l D') : 0 ≤ law β p * weight 0 (net p) :=
    mul_nonneg (path_nn hb p) (weight_pos _ _).le
  have hcomp (a' : X l → ℝ) (ha' : ∀ x, |a' x| ≤ 1) :
      avP (fun p => flag (3 * q * V l) (actualU hK hD U a' c p)) ≤ 2 * decay u l := by
    have hpt (p : FixedClock.Path l D') :
        weight 0 (net p) * flag (3 * q * V l) (actualU hK hD U a' c p) ≤
        Real.exp ((-quota t k * r - d * t * (3 * q)) * V l) *
          (weight t (net p) * Real.exp (d * t * actualU hK hD U a' c p)) +
        Real.exp (b * r * V l) * (weight 0 (net p) * EndWindow.bias b k (net p)) :=
      compare_point (r := r) hb' hqt (mul_pos hd ht) (3 * q)
        (actualU hK hD U a' c p) (net p)
    have hsum : ∑ p : FixedClock.Path l D',
        law β p * weight 0 (net p) * flag (3 * q * V l) (actualU hK hD U a' c p) ≤
        Real.exp ((-quota t k * r - d * t * (3 * q)) * V l) *
          (∑ p : FixedClock.Path l D',
            law β p * weight t (net p) * Real.exp (d * t * actualU hK hD U a' c p)) +
        Real.exp (b * r * V l) * total l β (fun σ => weight 0 σ * EndWindow.bias b k σ) := by
      rw [← sum_law (D := D') β (fun σ => weight 0 σ * EndWindow.bias b k σ)]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have := mul_le_mul_of_nonneg_left (hpt p) (path_nn hb p)
      linarith
    have hm : press β t l - press β 0 l ≤ quota t k * r + d * t * q := by linarith [hlp]
    have hcp := cost_part (l := l) (β := β) (t := t) (d := d * t) (q := quota t k) hb hm
    have h2 := mul_le_mul_of_nonneg_left (decay_le (min_le_left (d * t * q) g) l) (part_zero l hb).le
    have h3 := mul_le_mul_of_nonneg_left (decay_le (min_le_right (d * t * q) g) l) (part_zero l hb).le
    have h4 := (mul_le_mul_of_nonneg_left (hc a' ha')
      (Real.exp_pos ((-quota t k * r - d * t * (3 * q)) * V l)).le).trans (hcp.trans h2)
    rw [show avP _ = _ / part l β 0 from rfl, div_le_iff₀ (part_zero l hb)]
    refine hsum.trans ((add_le_add h4 (hlc.trans h3)).trans_eq ?_)
    dsimp [u]; ring
  have hboth : avP (fun p => flag (3 * q * V l) |actualU hK hD U a c p|) ≤ 4 * decay u l := by
    have hneg : ∀ p, -actualU hK hD U a c p = actualU hK hD U (-a) c p := fun p => by
      simp [actualU, Finset.sum_neg_distrib]
    have h1' := hcomp a ha
    have h2' := hcomp (-a) (fun x => by simpa using ha x)
    have hsum_le : avP (fun p => flag (3 * q * V l) |actualU hK hD U a c p|) ≤
        avP (fun p => flag (3 * q * V l) (actualU hK hD U a c p)) +
        avP (fun p => flag (3 * q * V l) (actualU hK hD U (-a) c p)) := by
      dsimp [avP]; rw [← add_div, ← Finset.sum_add_distrib]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => ?_) (part_zero l hb).le
      rw [← mul_add, ← hneg p]
      exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using abs_flag (3 * q * V l) _)
        (hlaw_nn p)
    linarith
  -- Translation invariance: avP (missBits x) = avP (missBits 0)
  have hshift (x : X l) : avP (fun p => missBits hK hD U x (mask p)) =
      avP (fun p => missBits hK hD U 0 (mask p)) := by
    let rotE : E l ≃ E l := (Equiv.addRight x).prodCongr (Equiv.refl (Fin 3))
    let rotW : W l ≃ W l :=
      { toFun := fun w => ((Equiv.addRight x).permCongr w.1, w.2.image rotE)
        invFun := fun w => ((Equiv.addRight x).symm.permCongr w.1, w.2.image rotE.symm)
        left_inv := fun ⟨σ, S⟩ => Prod.ext (by ext y; simp) (by
          ext e; simp [rotE]
          exact ⟨fun ⟨_, _, h, he⟩ => he ▸ h, fun h => ⟨e.2, e.1, h, rfl⟩⟩)
        right_inv := fun ⟨σ, S⟩ => Prod.ext (by ext y; simp) (by
          ext e; simp [rotE]
          exact ⟨fun ⟨_, _, h, he⟩ => he ▸ h, fun h => ⟨e.2, e.1, h, rfl⟩⟩) }
    have hker_rot (s : ℝ) (w : W l) : ker l s (rotW w) = ker l s w := by
      have htau (e : E l) : tau l (rotE e) = (Equiv.addRight x) * tau l e * (Equiv.addRight x)⁻¹ := by
        have ht : FSM.tip (rotE e) = Equiv.addRight x (FSM.tip e) := by
          funext i; simp [rotE, FSM.tip]; ring
        rw [tau, FSM.tau, FSM.tau, ht, show (rotE e).1 = Equiv.addRight x e.1 from rfl,
          Equiv.swap_apply_apply]
      have htick (e : E l) (u : W l) : rotW (tick e u) = tick (rotE e) (rotW u) := by
        apply Prod.ext
        · refine Equiv.ext fun y => ?_
          change ((Equiv.addRight x) ((u.1 * tau l e) ((Equiv.addRight x).symm y))) =
            ((Equiv.addRight x) (u.1 ((Equiv.addRight x).symm ((tau l (rotE e)) y))))
          rw [htau e]; simp [Equiv.Perm.mul_apply]
        · change (insert e u.2).image rotE = insert (rotE e) (u.2.image rotE)
          rw [Finset.image_insert]
      let φ : Matrix (W l) (W l) ℝ →ₐ[ℝ] Matrix (W l) (W l) ℝ :=
        Matrix.reindexAlgEquiv ℝ ℝ rotW
      have hgen : φ (EndWindow.Last.gen tick Finset.univ) = EndWindow.Last.gen tick Finset.univ := by
        ext a b
        change EndWindow.Last.gen tick Finset.univ (rotW.symm a) (rotW.symm b) =
          EndWindow.Last.gen tick Finset.univ a b
        simp only [EndWindow.Last.gen, EndWindow.Last.jump, Matrix.sum_apply]
        have hstep (e : E l) :
            (@ite ℝ (rotW.symm b = tick e (rotW.symm a)) (Classical.propDecidable _) 1 0) =
            (@ite ℝ (b = tick (rotE e) a) (Classical.propDecidable _) 1 0) := by
          have hiff : (rotW.symm b = tick e (rotW.symm a)) ↔ (b = tick (rotE e) a) := by
            rw [← rotW.apply_eq_iff_eq, rotW.apply_symm_apply, htick, rotW.apply_symm_apply]
          by_cases h : b = tick (rotE e) a
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
        refine (Finset.sum_congr rfl fun e _ => ?_).trans
          (Equiv.sum_comp rotE fun e =>
            @ite ℝ (b = tick e a) (Classical.propDecidable _) 1 0)
        simpa only [Subsingleton.elim (Classical.propDecidable _) _] using hstep e
      have hexp : φ (NormedSpace.exp (s • EndWindow.Last.gen tick Finset.univ)) =
          NormedSpace.exp (s • EndWindow.Last.gen tick Finset.univ) := by
        exact (reindex_exp_eq rotW (s • EndWindow.Last.gen tick Finset.univ)).trans (by
          rw [map_smul, show Matrix.reindexAlgEquiv ℝ ℝ rotW (EndWindow.Last.gen tick Finset.univ) =
            EndWindow.Last.gen tick Finset.univ from hgen])
      have h0 : rotW (zeroW l) = zeroW l := by
        apply Prod.ext
        · refine Equiv.ext fun y => ?_; simp [rotW, zeroW]
        · simp [rotW, zeroW]
      have h0' : rotW.symm (zeroW l) = zeroW l := by rw [rotW.symm_apply_eq]; exact h0.symm
      have hent := congrFun (congrFun hexp (zeroW l)) (rotW w)
      simpa [FixedClock.ker, φ, Matrix.reindex_apply, Matrix.submatrix_apply, h0'] using hent.symm
    have hmb_rot (p : FixedClock.Path l D') :
        missBits hK hD U x (mask (fun j => rotW (p j))) = missBits hK hD U 0 (mask p) := by
      unfold missBits
      refine if_congr (forall_congr' fun j => forall_congr' fun e => forall_congr' fun _ => ?_) rfl rfl
      have hse : shiftEdge x e = rotE (shiftEdge 0 e) := by
        simp [shiftEdge, rotE, add_comm]
      simp [mask, rotW, hse, rotE.injective.eq_iff]
    dsimp [avP]
    congr 1
    refine Equiv.sum_comp (Equiv.piCongrRight fun _ => rotW) _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    have hlaw_eq : law β (fun j => rotW (p j)) = law β p :=
      Finset.prod_congr rfl fun j _ => hker_rot _ _
    have hwt_eq : weight 0 (net (fun j => rotW (p j))) = weight 0 (net p) := by
      have hnet : net (fun j => rotW (p j)) = (Equiv.addRight x).permCongr (net p) := by
        dsimp [net, Clock.joined, rotW]
        generalize List.finRange (D' + 1) = L
        induction L with
        | nil => ext y; simp
        | cons j js ihL =>
          simp only [List.map_cons, List.prod_cons, ihL]
          ext y; simp [Equiv.Perm.mul_apply]
      rw [hnet, weight_permCongr]
    rw [show (Equiv.piCongrRight fun _ => rotW) p = fun j => rotW (p j) from rfl,
      hlaw_eq, hwt_eq, hmb_rot p]
  let p0 := avP (fun p => missBits hK hD U 0 (mask p))
  let scoreP (p : FixedClock.Path l D') := ∑ x, a x * missBits hK hD U x (mask p)
  have hscore_av : avP scoreP = (∑ x, a x) * p0 := by
    dsimp [avP, scoreP]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show ∑ p : FixedClock.Path l D',
        law β p * weight 0 (net p) * (a x * missBits hK hD U x (mask p)) =
        a x * ∑ p : FixedClock.Path l D',
          law β p * weight 0 (net p) * missBits hK hD U x (mask p) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      mul_div_assoc]
    exact congrArg (a x * ·) (hshift x)
  have hscore_size (p : FixedClock.Path l D') : |scoreP p| ≤ V l := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x : X l, |a x * missBits hK hD U x (mask p)|
        ≤ ∑ _x : X l, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (ha x)).trans
            (missBits_abs hK hD U x (mask p))
      _ = V l := by simp
  have hmean : |(∑ x, a x) * p0 - clip (V l) (cent a c)| ≤ 5 * q * V l := by
    let C := clip (V l) (cent a c)
    let f := fun p => flag (3 * q * V l) |actualU hK hD U a c p|
    have hm (p : FixedClock.Path l D') : |scoreP p - C| ≤ 3 * q * V l + 2 * (V l : ℝ) * f p := by
      have hc0 := clip_abs (cent a c) (hscore_size p)
      dsimp [f]; rw [show scoreP p - cent a c = actualU hK hD U a c p by
        simp [scoreP, cent, actualU, mul_sub, Finset.sum_sub_distrib]] at hc0
      unfold flag; split_ifs with hlt
      · rw [mul_one]; linarith [hc0.2, mul_nonneg hq.le (volume_pos l).le]
      · rw [mul_zero, add_zero]; linarith [hc0.1, not_lt.mp hlt]
    have havg : |avP (fun p => scoreP p - C)| ≤ avP (fun p => 3 * q * V l + 2 * (V l : ℝ) * f p) := by
      dsimp [avP]
      rw [abs_div, abs_of_pos (part_zero l hb)]
      refine div_le_div_of_nonneg_right ?_ (part_zero l hb).le
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul, abs_of_nonneg (hlaw_nn p)]
      exact mul_le_mul_of_nonneg_left (hm p) (hlaw_nn p)
    have hL_eq : avP (fun p => scoreP p - C) = (∑ x, a x) * p0 - C := by
      dsimp [avP]
      simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div, ← Finset.sum_mul, hlaw_sum,
        mul_div_cancel_left₀ _ (part_zero l hb).ne']
      exact congrArg (· - C) hscore_av
    have hR_eq : avP (fun p => 3 * q * V l + 2 * (V l : ℝ) * f p) =
        3 * q * V l + 2 * (V l : ℝ) * avP f := by
      dsimp [avP]
      simp_rw [mul_add, Finset.sum_add_distrib, add_div, ← Finset.sum_mul, hlaw_sum,
        mul_div_cancel_left₀ _ (part_zero l hb).ne']
      congr 1
      rw [show ∑ p : FixedClock.Path l D', law β p * weight 0 (net p) * (2 * (V l : ℝ) * f p) =
          2 * (V l : ℝ) * ∑ p : FixedClock.Path l D', law β p * weight 0 (net p) * f p by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, mul_div_assoc]
    rw [hL_eq, hR_eq] at havg
    have hbad : avP f ≤ q := hboth.trans h0
    linarith [mul_le_mul_of_nonneg_left hbad (volume_pos l).le]
  have htr (p : FixedClock.Path l D') :
      flag (ε * V l) |∑ x, a x * (missBits hK hD U x (mask p) - p0)| ≤
      flag (3 * q * V l) |actualU hK hD U a c p| := by
    have h0' := (clip_abs (cent a c) (hscore_size p)).1
    have h1' := abs_sub_le (scoreP p) (clip (V l) (cent a c)) ((∑ x, a x) * p0)
    rw [abs_sub_comm (clip (V l) (cent a c)) ((∑ x, a x) * p0)] at h1'
    have hm1 : ∑ x, a x * (missBits hK hD U x (mask p) - p0) = scoreP p - (∑ x, a x) * p0 := by
      simp [scoreP, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    have hm2 : scoreP p - cent a c = actualU hK hD U a c p := by
      simp [scoreP, cent, actualU, mul_sub, Finset.sum_sub_distrib]
    rw [hm1]; rw [hm2] at h0'
    have h8 : 8 * q * (V l : ℝ) = ε * (V l : ℝ) := by dsimp [q]; ring
    unfold flag; split_ifs with h1 h2
    · norm_num
    · exfalso; rw [← h8] at h1; linarith [hmean, h0', h1', not_lt.mp h2]
    · norm_num
    · norm_num
  have hfin : avP (fun p => flag (ε * V l) |∑ x, a x * (missBits hK hD U x (mask p) - p0)|) ≤
      avP (fun p => flag (3 * q * V l) |actualU hK hD U a c p|) := by
    dsimp [avP]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (htr p) (hlaw_nn p))
      (part_zero l hb).le
  exact hfin.trans (hboth.trans h1)

end FCCC.DSP
end
