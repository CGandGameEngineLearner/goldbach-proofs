import Mathlib
import Conjectures.Bsd.ClosureHwMeetKernelExact

/- Legal layout geometry and meet-kernel support bounds for the two-color
scalar bound behind `ClutchGameSupply`.  The `false` slots of a legal layout
lie in a window of length `logp ret.p`, the `true` slots are their return
partners shifted by the gap, all bands are disjoint, and the total false
band length is at most `logp ret.p`.  A step whose meet has positive volume
has shift below `logp ret.p + gap + 1/10`.  The bank and `f * f'` meet
integrals are bounded by the meet volume times the strip coefficients
(sharpening the earlier exponential decay by the overlap length), they
vanish when the meet volume is zero, and positive meet volume localizes the
shift near the strip separation.  Prime-power weights are at most `1`. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly

namespace ClosureHwLegalSpanKernelSupportAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by linarith [q.bank, q.clip]

lemma one_sub_le_exp_neg {δ : ℝ} (hδ : 0 ≤ δ) : 1 - δ ≤ exp (-δ) := by
  by_cases h : δ < 1
  · have hlog : log (1 - δ) ≤ -δ := by
      have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 - δ by linarith)
      linarith
    exact Real.le_exp_of_log_le hlog
  · have hpos := exp_pos (-δ)
    linarith

lemma kernel_bounds (q q' : Strip) (p : PPIdx) :
    (∫ x in q.meet q' p, q.f x * q'.f (x + shift p) *
        (q.bankAt x * q'.bankAt (x + shift p))) ≤
      q.m * q.b * q'.m * q'.b * (volume (q.meet q' p)).toReal ∧
    (∫ x in q.meet q' p, q.f x * q'.f (x + shift p)) ≤
      q.m * q'.m * (volume (q.meet q' p)).toReal ∧
    ((volume (q.meet q' p)).toReal = 0 →
      (∫ x in q.meet q' p, q.f x * q'.f (x + shift p) *
          (q.bankAt x * q'.bankAt (x + shift p))) = 0 ∧
        (∫ x in q.meet q' p, q.f x * q'.f (x + shift p)) = 0) ∧
    (0 < (volume (q.meet q' p)).toReal →
      shift p - (q'.x - q.x) < q'.ℓ ∧ (q'.x - q.x) - shift p < q.ℓ) := by
  obtain ⟨hmeet, hvol, hexp1, hexp2, hff, hbank, -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwMeetKernelExact.1 q q' p
  rw [← hvol] at hexp1 hexp2
  set δ := (volume (q.meet q' p)).toReal with hδdef
  have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg
  have hF : 1 - exp (-δ) ≤ δ := by
    have h := one_sub_le_exp_neg hδ0
    linarith
  have hF0 : 0 ≤ 1 - exp (-δ) := by
    have h : exp (-δ) ≤ exp 0 := exp_le_exp.mpr (by linarith)
    simpa using h
  have hF2 : 1 - exp (-2 * δ) ≤ 2 * δ := by
    have h := one_sub_le_exp_neg (show (0:ℝ) ≤ 2 * δ by linarith)
    have he : exp (-(2 * δ)) = exp (-2 * δ) := by congr 1; ring
    rw [he] at h
    linarith
  have hF20 : 0 ≤ 1 - exp (-2 * δ) := by
    have h : exp (-2 * δ) ≤ exp 0 := exp_le_exp.mpr (by linarith)
    simpa using h
  have hmax1 : q.x ≤ max q.x (q'.x - shift p) := le_max_left _ _
  have hmax2 : q'.x - shift p ≤ max q.x (q'.x - shift p) := le_max_right _ _
  have hE : exp ((q.x + q'.x - shift p) / 2) *
      exp (-max q.x (q'.x - shift p)) ≤ 1 := by
    rw [← exp_add]
    calc exp ((q.x + q'.x - shift p) / 2 + -max q.x (q'.x - shift p))
        ≤ exp 0 := exp_le_exp.mpr (by linarith)
      _ = 1 := exp_zero
  have hE0 : 0 ≤ exp ((q.x + q'.x - shift p) / 2) *
      exp (-max q.x (q'.x - shift p)) := by positivity
  have hE2 : exp (q.x + q'.x - shift p) *
      (exp (-2 * max q.x (q'.x - shift p)) / 2) ≤ 1 / 2 := by
    have h : exp (q.x + q'.x - shift p) *
        exp (-2 * max q.x (q'.x - shift p)) ≤ 1 := by
      rw [← exp_add]
      calc exp (q.x + q'.x - shift p + -2 * max q.x (q'.x - shift p))
          ≤ exp 0 := exp_le_exp.mpr (by linarith)
        _ = 1 := exp_zero
    have hpos : 0 ≤ exp (q.x + q'.x - shift p) *
        exp (-2 * max q.x (q'.x - shift p)) := by positivity
    have heq : exp (q.x + q'.x - shift p) *
        (exp (-2 * max q.x (q'.x - shift p)) / 2) =
        (exp (q.x + q'.x - shift p) *
          exp (-2 * max q.x (q'.x - shift p))) / 2 := by ring
    rw [heq]
    linarith
  have hE20 : 0 ≤ exp (q.x + q'.x - shift p) *
      (exp (-2 * max q.x (q'.x - shift p)) / 2) := by positivity
  have hA : 0 ≤ q.m * q.b * q'.m * q'.b := by
    have hb := strip_b_pos q
    have hb' := strip_b_pos q'
    exact mul_nonneg (mul_nonneg (mul_nonneg q.weight.le hb.le)
      q'.weight.le) hb'.le
  have hA2 : 0 ≤ q.m * q'.m := mul_nonneg q.weight.le q'.weight.le
  have hbank_eq : (∫ x in q.meet q' p, q.f x * q'.f (x + shift p) *
        (q.bankAt x * q'.bankAt (x + shift p))) =
      (q.m * q.b * q'.m * q'.b) *
        ((exp ((q.x + q'.x - shift p) / 2) *
          exp (-max q.x (q'.x - shift p))) * (1 - exp (-δ))) := by
    rw [hbank, hexp1]
    ring
  have hff_eq : (∫ x in q.meet q' p, q.f x * q'.f (x + shift p)) =
      (q.m * q'.m) *
        ((exp (q.x + q'.x - shift p) *
          (exp (-2 * max q.x (q'.x - shift p)) / 2)) *
          (1 - exp (-2 * δ))) := by
    rw [hff, hexp2]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (∫ x in q.meet q' p, q.f x * q'.f (x + shift p) *
          (q.bankAt x * q'.bankAt (x + shift p)))
        = (q.m * q.b * q'.m * q'.b) *
            ((exp ((q.x + q'.x - shift p) / 2) *
              exp (-max q.x (q'.x - shift p))) * (1 - exp (-δ))) := hbank_eq
      _ ≤ (q.m * q.b * q'.m * q'.b) * (1 * δ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hE hF hF0 zero_le_one) hA
      _ = q.m * q.b * q'.m * q'.b * δ := by ring
  · calc (∫ x in q.meet q' p, q.f x * q'.f (x + shift p))
        = (q.m * q'.m) *
            ((exp (q.x + q'.x - shift p) *
              (exp (-2 * max q.x (q'.x - shift p)) / 2)) *
              (1 - exp (-2 * δ))) := hff_eq
      _ ≤ (q.m * q'.m) * ((1 / 2) * (2 * δ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hE2 hF2 hF20 (by norm_num)) hA2
      _ = q.m * q'.m * δ := by ring
  · intro hδ
    rw [hδ] at hbank_eq hff_eq
    simp at hbank_eq hff_eq
    exact ⟨hbank_eq, hff_eq⟩
  · intro hδ
    have hpos : 0 < min (q.x + q.ℓ) (q'.x + q'.ℓ - shift p) -
        max q.x (q'.x - shift p) := by
      by_contra hc
      push_neg at hc
      rw [hvol, max_eq_right hc] at hδ
      exact lt_irrefl 0 hδ
    have h1 := min_le_left (q.x + q.ℓ) (q'.x + q'.ℓ - shift p)
    have h2 := min_le_right (q.x + q.ℓ) (q'.x + q'.ℓ - shift p)
    constructor <;> linarith

lemma weight_le_one (p : PPIdx) : weight p ≤ 1 := by
  have ht : 0 < logp p.1 := logp_pos p.1
  have hs : logp p.1 ≤ shift p := logp_le_shift p
  have hexp : logp p.1 ≤ exp (logp p.1 / 2) := by
    have hlog : log (logp p.1) ≤ logp p.1 / 2 := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
      have h2 := Real.log_sqrt ht.le
      have h3 := Real.sq_sqrt ht.le
      nlinarith [sq_nonneg (Real.sqrt (logp p.1) - 2)]
    calc logp p.1 = exp (log (logp p.1)) := (Real.exp_log ht).symm
      _ ≤ exp (logp p.1 / 2) := exp_le_exp.mpr hlog
  calc weight p = logp p.1 * exp (-shift p / 2) := rfl
    _ ≤ logp p.1 * exp (-logp p.1 / 2) :=
        mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (by linarith)) ht.le
    _ ≤ exp (logp p.1 / 2) * exp (-logp p.1 / 2) :=
        mul_le_mul_of_nonneg_right hexp (exp_pos _).le
    _ = 1 := by
        rw [← exp_add, show logp p.1 / 2 + -logp p.1 / 2 = 0 by ring,
          exp_zero]

lemma band_volume_toReal (q : Strip) :
    (volume q.band).toReal = q.ℓ := by
  unfold Strip.band
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [q.pos])]
  ring

lemma band_measurable (q : Strip) : MeasurableSet q.band := by
  unfold Strip.band
  exact measurableSet_Ioc

lemma gap_nonneg (e : Return) : 0 ≤ e.gap := by
  unfold Return.gap
  have h := (logp_pos e.p).le
  positivity

end ClosureHwLegalSpanKernelSupportAux

open ClosureHwLegalSpanKernelSupportAux in
theorem Conjectures.Bsd.ClosureHwLegalSpanKernelSupport : (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (S : Set Nat.Primes), L.Legal S → (∀ i j, |(L.slot (i, false)).x - (L.slot (j, false)).x| < Conjectures.Bsd.SeedTests.Window.logp L.ret.p) ∧ (∀ i, (L.slot (i, true)).x = (L.slot (i, false)).x - L.ret.gap ∧ (L.slot (i, true)).ℓ = (L.slot (i, false)).ℓ ∧ (L.slot (i, true)).m = (L.slot (i, false)).m * Real.exp (-L.ret.gap / 2) ∧ (L.slot (i, true)).b = (L.slot (i, false)).b) ∧ (∀ j k, j ≠ k → Disjoint (L.slot j).band (L.slot k).band) ∧ (∑ i, (L.slot (i, false)).ℓ ≤ Conjectures.Bsd.SeedTests.Window.logp L.ret.p) ∧ (∑ j, (L.slot j).ℓ ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) ∧ (∀ a, 0 < (MeasureTheory.volume ((L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q)).toReal → Conjectures.Bsd.SeedTests.Window.shift (L.step a).q < Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1 / 10)) ∧ (∀ (q q' : OAI.NumberTheory.RankCircuits.Assembly.Strip) (p : Conjectures.Bsd.SeedTests.Window.PPIdx), MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p))) ≤ q.m * q.b * q'.m * q'.b * (MeasureTheory.volume (q.meet q' p)).toReal ∧ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p)) ≤ q.m * q'.m * (MeasureTheory.volume (q.meet q' p)).toReal ∧ ((MeasureTheory.volume (q.meet q' p)).toReal = 0 → MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p))) = 0 ∧ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p)) = 0) ∧ (0 < (MeasureTheory.volume (q.meet q' p)).toReal → Conjectures.Bsd.SeedTests.Window.shift p - (q'.x - q.x) < q'.ℓ ∧ (q'.x - q.x) - Conjectures.Bsd.SeedTests.Window.shift p < q.ℓ)) ∧ (∀ p : Conjectures.Bsd.SeedTests.Window.PPIdx, 0 < Conjectures.Bsd.SeedTests.Window.weight p ∧ Conjectures.Bsd.SeedTests.Window.weight p ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I E _ _ L S hL
    have hfalse_abs : ∀ i j, |(L.slot (i, false)).x - (L.slot (j, false)).x| <
        logp L.ret.p := by
      intro i j
      have h1 := hL.span i j
      have h2 := hL.span j i
      have hp1 := (L.slot (i, false)).pos
      have hp2 := (L.slot (j, false)).pos
      rw [abs_lt]
      constructor <;> linarith
    have hpairs : ∀ i, (L.slot (i, true)).x = (L.slot (i, false)).x - L.ret.gap ∧
        (L.slot (i, true)).ℓ = (L.slot (i, false)).ℓ ∧
        (L.slot (i, true)).m = (L.slot (i, false)).m * exp (-L.ret.gap / 2) ∧
        (L.slot (i, true)).b = (L.slot (i, false)).b := by
      intro i
      exact ⟨(hL.pairs i).x, (hL.pairs i).ℓ, (hL.pairs i).m, (hL.pairs i).b⟩
    have hdisjoint : ∀ j k, j ≠ k → Disjoint (L.slot j).band (L.slot k).band := by
      intro j k hjk
      rw [Set.disjoint_left]
      intro t htj htk
      exact hjk (hL.separate j k t htj htk)
    have hsum_false : ∑ i, (L.slot (i, false)).ℓ ≤ logp L.ret.p := by
      by_cases hI : Nonempty I
      · obtain ⟨i0⟩ := hI
        obtain ⟨imin, -, hmin⟩ := Finset.exists_min_image Finset.univ
          (fun i => (L.slot (i, false)).x) ⟨i0, Finset.mem_univ i0⟩
        have hℓ : ∑ i, (L.slot (i, false)).ℓ =
            ∑ i, (volume (L.slot (i, false)).band).toReal := by
          apply Finset.sum_congr rfl
          intro i _
          rw [band_volume_toReal]
        have hunion : (∑ i, (volume (L.slot (i, false)).band).toReal) =
            (volume (⋃ i ∈ Finset.univ, (L.slot (i, false)).band)).toReal := by
          rw [measure_biUnion_finset]
          · rw [ENNReal.toReal_sum]
            intro i _
            rw [show (L.slot (i, false)).band =
              Set.Ioc (L.slot (i, false)).x
                ((L.slot (i, false)).x + (L.slot (i, false)).ℓ) from rfl,
              Real.volume_Ioc]
            exact ENNReal.ofReal_ne_top
          · intro i _ j _ hij
            apply hdisjoint
            intro h
            exact hij (Prod.ext_iff.mp h).1
          · intro i _
            exact band_measurable _
        have hsubset : (⋃ i ∈ Finset.univ, (L.slot (i, false)).band) ⊆
            Set.Ioc (L.slot (imin, false)).x
              ((L.slot (imin, false)).x + logp L.ret.p) := by
          intro t ht
          obtain ⟨i, -, hti⟩ := Set.mem_iUnion₂.mp ht
          have hspan := hL.span i imin
          have hminx := hmin i (Finset.mem_univ i)
          have ht1 : (L.slot (i, false)).x < t := hti.1
          have ht2 : t ≤ (L.slot (i, false)).x + (L.slot (i, false)).ℓ := hti.2
          exact ⟨by linarith, by linarith⟩
        calc ∑ i, (L.slot (i, false)).ℓ
            = (volume (⋃ i ∈ Finset.univ, (L.slot (i, false)).band)).toReal := by
              rw [hℓ, hunion]
          _ ≤ (volume (Set.Ioc (L.slot (imin, false)).x
                ((L.slot (imin, false)).x + logp L.ret.p))).toReal :=
              ENNReal.toReal_mono
                (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
                (measure_mono hsubset)
          _ = logp L.ret.p := by
              rw [Real.volume_Ioc,
                ENNReal.toReal_ofReal (by
                  have h := (logp_pos L.ret.p).le
                  linarith)]
              ring
      · haveI : IsEmpty I := not_nonempty_iff.mp hI
        simp [(logp_pos L.ret.p).le]
    have hsum_all : ∑ j, (L.slot j).ℓ ≤ 2 * logp L.ret.p := by
      have heq : ∑ j, (L.slot j).ℓ =
          ∑ i, ((L.slot (i, false)).ℓ + (L.slot (i, true)).ℓ) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => (Fintype.sum_bool _).trans (add_comm _ _)
      rw [heq]
      have h2 : ∑ i, ((L.slot (i, false)).ℓ + (L.slot (i, true)).ℓ) =
          2 * ∑ i, (L.slot (i, false)).ℓ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [(hpairs i).2.1]
        ring
      rw [h2]
      linarith [hsum_false]
    have heffective : ∀ a, 0 < (volume ((L.slot (L.step a).low).meet
          (L.slot (L.step a).high) (L.step a).q)).toReal →
        shift (L.step a).q < logp L.ret.p + L.ret.gap + 1 / 10 := by
      intro a ha
      have hsupp := (kernel_bounds (L.slot (L.step a).low)
        (L.slot (L.step a).high) (L.step a).q).2.2.2 ha
      have hgap := gap_nonneg L.ret
      have hslot : ∀ j : I × Bool,
          (L.slot j).x ≤ (L.slot (j.1, false)).x ∧
          (L.slot (j.1, false)).x - L.ret.gap ≤ (L.slot j).x := by
        rintro ⟨i, b⟩
        cases b with
        | false => exact ⟨le_refl _, by linarith⟩
        | true =>
            have hx := (hpairs i).1
            constructor <;> linarith
      have hhigh := (hslot (L.step a).high).1
      have hlow := (hslot (L.step a).low).2
      have habs := hfalse_abs (L.step a).high.1 (L.step a).low.1
      have hdiff : (L.slot (L.step a).high).x - (L.slot (L.step a).low).x <
          logp L.ret.p + L.ret.gap := by
        have h := (abs_lt.mp habs).2
        linarith
      have hℓ := (L.slot (L.step a).high).short
      linarith [hsupp.1]
    exact ⟨hfalse_abs, hpairs, hdisjoint, hsum_false, hsum_all, heffective⟩
  · intro q q' p
    exact kernel_bounds q q' p
  · intro p
    exact ⟨weight_pos p, weight_le_one p⟩
