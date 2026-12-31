import Mathlib
import Conjectures.EdgePublic.TothActualBridgeRefreshWindow.Poisson

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace Air495
open WindowCouplingQ31


lemma remAbsInt {ι : Type} {a b : ℝ} (h : a ≤ b) (s : Finset ι)
    (f : ι → ℝ → ℝ) (g : ℝ → ℝ) (hg : IntervalIntegrable g volume a b)
    (hb : ∀ x ∈ Set.Icc a b, ∑ i ∈ s, |f i x| ≤ g x) :
    (∑ i ∈ s, |∫ x in a..b, f i x|) ≤ ∫ x in a..b, g x := by
  let k (i : ι) := if IntervalIntegrable (f i) volume a b then
      (fun x => |f i x|) else fun _ => (0 : ℝ)
  have hk (i : ι) (_ : i ∈ s) : IntervalIntegrable (k i) volume a b := by
    unfold k
    split
    · exact IntervalIntegrable.abs ‹_›
    · exact intervalIntegrable_const
  have hle (i : ι) (_ : i ∈ s) : |∫ x in a..b, f i x| ≤ ∫ x in a..b, k i x := by
    unfold k
    split
    · exact intervalIntegral.abs_integral_le_integral_abs h
    · rw [intervalIntegral.integral_undef ‹_›]
      simp
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← intervalIntegral.integral_finsetSum hk]
  have hsum : IntervalIntegrable (fun x => ∑ i ∈ s, k i x) volume a b := by
    rw [show (fun x => ∑ i ∈ s, k i x) = ∑ i ∈ s, k i from
      funext fun x => (Finset.sum_apply x s k).symm]
    exact IntervalIntegrable.sum s hk
  refine intervalIntegral.integral_mono_on h hsum hg fun x hx => ?_
  refine le_trans (Finset.sum_le_sum ?_) (hb x hx)
  intro i _
  unfold k
  split
  · exact le_rfl
  · exact abs_nonneg _

lemma remWait (u T R : ℝ) :
    (∫ t in u..T, Real.exp (-(t-u)*R) * R) = 1 - Real.exp (-(T-u)*R) := by
  have hd (t : ℝ) : HasDerivAt (fun y : ℝ => -Real.exp (-(y-u)*R))
      (Real.exp (-(t-u)*R)*R) t := by
    have h := ((((hasDerivAt_id' t).sub_const u).neg.mul_const R).exp.neg)
    change HasDerivAt (fun y : ℝ => -Real.exp (-(y-u)*R))
      (-(Real.exp (-(t-u)*R) * (-1*R))) t at h
    simpa only [neg_mul, one_mul, mul_neg, neg_neg] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((show Continuous (fun t => Real.exp (-(t-u)*R) * R) by fun_prop).intervalIntegrable _ _)]
  simp
  ring

def remJump {d l : ℕ} (β : ℝ) (w : Z d l) (g : Z d l → ℝ) : ℝ :=
  ((∑ e : E d l, ∫ c in (0:ℝ)..β, g ((e,c)::w)) +
    ∑ i : Fin w.length, g (w.eraseIdx i.val)) / vol d l β

lemma remJumpBound {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    (w : Z d l) (N : ℕ) (g : ℕ → Z d l → ℝ)
    (hg : ∀ z, ∑ n ∈ Finset.range N, |g n z| ≤ 1) :
    ∑ n ∈ Finset.range N, |remJump β w (g n)| ≤ rate β w := by
  let a (n : ℕ) (e : E d l) := ∫ c in (0:ℝ)..β, g n ((e,c)::w)
  let b (n : ℕ) (i : Fin w.length) := g n (w.eraseIdx i.val)
  have ha (e : E d l) : ∑ n ∈ Finset.range N, |a n e| ≤ β := by
    have h := remAbsInt hb.le (Finset.range N) (fun n c => g n ((e,c)::w))
      (fun _ => 1) intervalIntegrable_const (fun _ _ => hg _)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using h
  have hA : ∑ n ∈ Finset.range N, ∑ e, |a n e| ≤ vol d l β := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ β (fun e _ => ha e)).trans_eq ?_
    rw [Finset.card_univ, nsmul_eq_mul]
    simp only [E, X, V, vol, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      ZMod.card, Nat.cast_mul]
    ring
  have hB : ∑ n ∈ Finset.range N, ∑ i, |b n i| ≤ (w.length:ℝ) := by
    rw [Finset.sum_comm]
    exact (Finset.sum_le_card_nsmul _ _ 1 (fun i _ => hg (w.eraseIdx i.val))).trans_eq (by simp)
  have hD : 0 < vol d l β := volPos hd hb
  calc
    _ ≤ ∑ n ∈ Finset.range N, ((∑ e, |a n e|) + ∑ i, |b n i|) / vol d l β := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [remJump, abs_div, abs_of_pos hD]
      refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hD.le
      exact add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (vol d l β + w.length) / vol d l β := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      exact div_le_div_of_nonneg_right (add_le_add hA hB) hD.le
    _ = rate β w := by rw [add_div, div_self hD.ne']; rfl


lemma remTermSucc {d l : ℕ} (β T : ℝ) (F : (ℝ → Y) → ℝ) (n : ℕ)
    (u : ℝ) (w : Z d l) (q : ℝ → Y) :
    term d l β T F (n+1) u w q =
      ∫ t in u..T, Real.exp (-(t-u)*rate β w) * remJump β w
        (fun z => term d l β T F n t z (fun s => if s < t then q s else score z)) := by
  simp only [term, Function.iterate_succ_apply', remJump]

lemma remTermSum (d l : ℕ) (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β)
    (N : ℕ) (F : ℕ → (ℝ → Y) → ℝ) (hF : ∀ n p, |F n p| ≤ 1)
    {u : ℝ} (hu : u ≤ T) (w : Z d l) (q : ℝ → Y) :
    ∑ n ∈ Finset.range N, |term d l β T (F n) n u w q| ≤ 1 := by
  induction N generalizing F u w q with
  | zero => simp
  | succ N ih =>
    let J (n : ℕ) (t : ℝ) (z : Z d l) :=
      term d l β T (F (n+1)) n t z (fun s => if s < t then q s else score z)
    let G (n : ℕ) (t : ℝ) := Real.exp (-(t-u)*rate β w) * remJump β w (J n t)
    let B (t : ℝ) := Real.exp (-(t-u)*rate β w) * rate β w
    have hg (t : ℝ) (ht : t ∈ Set.Icc u T) : (∑ n ∈ Finset.range N, |G n t|) ≤ B t := by
      have hJ (z : Z d l) : ∑ n ∈ Finset.range N, |J n t z| ≤ 1 :=
        ih (fun n => F (n+1)) (fun n => hF (n+1)) ht.2 z _
      simp only [G, B, abs_mul, abs_of_pos (Real.exp_pos _), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (remJumpBound hd hb w N (fun n => J n t) hJ) (Real.exp_pos _).le
    have hcon : Continuous B := by unfold B; fun_prop
    have hsum := remAbsInt hu (Finset.range N) G B (hcon.intervalIntegrable _ _) hg
    unfold B at hsum
    rw [remWait] at hsum
    have he (n : ℕ) : term d l β T (F (n+1)) (n+1) u w q = ∫ t in u..T, G n t :=
      remTermSucc β T (F (n+1)) n u w q
    rw [Finset.sum_range_succ']
    simp_rw [he]
    have h0 : |term d l β T (F 0) 0 u w q| ≤ Real.exp (-(T-u)*rate β w) := by
      change |Real.exp (-(T-u)*rate β w) * F 0 q| ≤ _
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (hF _ _)
    exact (add_le_add hsum h0).trans_eq (sub_add_cancel _ _)

lemma termBdd (d l : ℕ) (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β)
    {F : (ℝ → Y) → ℝ} (hF : ∀ p, |F p| ≤ 1) (n : ℕ)
    {u : ℝ} (hu : u ≤ T) (w : Z d l) (q : ℝ → Y) :
    |term d l β T F n u w q| ≤ 1 := by
  have h := remTermSum d l hd hb (n+1) (fun _ => F) (fun _ => hF) hu w q
  exact le_trans (Finset.single_le_sum (f := fun i => |term d l β T F i u w q|)
    (fun _ _ => abs_nonneg _) (Finset.self_mem_range_succ n)) h

lemma massGe (d l : ℕ) (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β) (n : ℕ)
    {u : ℝ} (hu : u ≤ T) (w : Z d l) (q : ℝ → Y) :
    0 ≤ term d l β T (fun _ => 1) n u w q := by
  induction n generalizing u w q with
  | zero =>
    change 0 ≤ Real.exp _ * (1:ℝ)
    positivity
  | succ n ih =>
    rw [remTermSucc]
    apply intervalIntegral.integral_nonneg hu
    intro t ht
    apply mul_nonneg (Real.exp_pos _).le
    refine div_nonneg (add_nonneg ?_ ?_) (volPos hd hb).le
    · exact Finset.sum_nonneg fun _ _ =>
        intervalIntegral.integral_nonneg hb.le (fun _ _ => ih ht.2 _ _)
    · exact Finset.sum_nonneg fun _ _ => ih ht.2 _ _


lemma pieceBdd (d l : ℕ) (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : ∀ p, |F p| ≤ 1) (n : ℕ) (w : Z d l) :
    |piece d l β T F n w| ≤ 1 :=
  termBdd d l hd hb hF n hT.le w _

lemma pieceMassGe (d l : ℕ) (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β) (hT : 0 < T)
    (n : ℕ) (w : Z d l) : 0 ≤ piece d l β T (fun _ => 1) n w :=
  massGe d l hd hb n hT.le w _

lemma pieceSummable (d l : ℕ) (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : ∀ p, |F p| ≤ 1) (w : Z d l) :
    Summable (fun n => piece d l β T F n w) := by
  apply summable_abs_iff.mp
  exact summable_of_sum_range_le (c:=1) (fun _ => abs_nonneg _) fun N =>
    remTermSum d l hd hb N (fun _ => F) (fun _ => hF) hT.le w _

lemma wholeBdd (d l : ℕ) (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : ∀ p, |F p| ≤ 1) (w : Z d l) :
    |whole d l β T F w| ≤ 1 := by
  rw [whole, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (pieceSummable d l hd hb hT hF w).norm).trans ?_
  simp only [Real.norm_eq_abs]
  exact Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) fun N =>
    remTermSum d l hd hb N (fun _ => F) (fun _ => hF) hT.le w _

lemma remMixed (d l : ℕ) (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : ∀ p, |F p| ≤ 1) (N M : ℕ) (w : Z d l) :
    (∑ n ∈ Finset.range N, piece d l β T (fun _ => 1) n w) +
      ∑ n ∈ Finset.range M, |piece d l β T F (n+N) w| ≤ 1 := by
  let U (n : ℕ) : (ℝ → Y) → ℝ := if n < N then fun _ => 1 else F
  have hU (n p) : |U n p| ≤ 1 := by
    unfold U
    split
    · simp
    · exact hF p
  have h := remTermSum d l hd hb (N+M) U hU hT.le w (fun _ => score w)
  rw [Finset.sum_range_add] at h
  refine le_of_eq_of_le (congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)) h
  · intro n hn
    have he : U n = fun _ => 1 := by simp [U, Finset.mem_range.mp hn]
    rw [he]
    exact (abs_of_nonneg (pieceMassGe d l hd hb hT n w)).symm
  · intro n _
    have he : U (N+n) = F := by simp [U]
    rw [he, Nat.add_comm N n]
    rfl

lemma absRest (d l : ℕ) (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : ∀ p, |F p| ≤ 1) (N : ℕ) (w : Z d l) :
    (∑' n, |piece d l β T F (n+N) w|) ≤
      1 - ∑ n ∈ Finset.range N, piece d l β T (fun _ => 1) n w :=
  Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) fun M =>
    le_sub_iff_add_le'.mpr (remMixed d l hd hb hT hF N M w)

lemma termRest (d l : ℕ) (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : ∀ p, |F p| ≤ 1) (N : ℕ) (w : Z d l) :
    |whole d l β T F w - ∑ n ∈ Finset.range N, piece d l β T F n w| ≤
      1 - ∑ n ∈ Finset.range N, piece d l β T (fun _ => 1) n w := by
  have hs := pieceSummable d l hd hb hT hF w
  rw [whole, ← hs.sum_add_tsum_nat_add N, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm ((summable_nat_add_iff N).mpr hs).norm).trans ?_
  simpa only [Real.norm_eq_abs] using absRest d l hd hb hT hF N w


lemma massPartial (d l : ℕ) (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β) (hT : 0 < T)
    (N : ℕ) (w : Z d l) :
    (∑ n ∈ Finset.range N, piece d l β T (fun _ => 1) n w) ≤ 1 := by
  simpa using remMixed d l hd hb hT (F := fun _ => 1) (fun _ => by simp) N 0 w

lemma massSummable (d l : ℕ) (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β) (hT : 0 < T)
    (w : Z d l) : Summable (fun n => piece d l β T (fun _ => 1) n w) :=
  pieceSummable d l hd hb hT (fun _ => by simp) w

lemma massTotal (d l : ℕ) (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β) (hT : 0 < T)
    (w : Z d l) : whole d l β T (fun _ => 1) w ∈ Set.Icc (0:ℝ) 1 :=
  ⟨tsum_nonneg (fun n => pieceMassGe d l hd hb hT n w),
   Real.tsum_le_of_sum_range_le (fun n => pieceMassGe d l hd hb hT n w)
      (fun N => massPartial d l hd hb hT N w)⟩



end Air495
end

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace Air495
open WindowCouplingQ31
open LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 Path765 Win490

lemma ufCons {n : ℕ} {u T : ℝ} (a : ℝ) (s : Fin n → ℝ) :
    Fin.cons a s ∈ sector (n:=n+1) u T ↔ a ∈ Set.Ioo u T ∧ s ∈ sector a T := by
  unfold sector
  simp only [Set.mem_ofPred_eq, Fin.strictMono_cons]
  constructor
  · rintro ⟨⟨ha,hsm⟩, h⟩
    exact ⟨by simpa using h 0, hsm, fun i => ⟨ha i, by simpa using (h i.succ).2⟩⟩
  · rintro ⟨⟨ha,hb⟩,hsm,h⟩
    refine ⟨⟨fun i => (h i).1,hsm⟩,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using And.intro ha hb
    | succ i => simpa using And.intro (ha.trans (h i).1) (h i).2

lemma ufSlice {n : ℕ} {u T : ℝ} (G : (Fin (n+1) → ℝ) → ℝ)
    (hi : IntegrableOn G (sector u T))
    (hm : ∀ k a, MeasurableSet (sector (n:=k) a T)) :
    (∫ t in sector u T, G t) =
      ∫ a in Set.Ioo u T, ∫ s in sector a T, G (Fin.cons a s) := by
  let e : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he : MeasurePreserving e
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have heq (x : ℝ) (t : Fin n → ℝ) : e (x,t) = Fin.cons x t := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
      Fin.consEquiv_apply]
  let F := (sector (n:=n+1) u T).indicator G
  have hint : Integrable F := hi.integrable_indicator (hm _ _)
  have hint' : Integrable (fun p : ℝ × (Fin n → ℝ) => F (e p))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    (he.integrable_comp hint.aestronglyMeasurable).mpr hint
  rw [← integral_indicator (hm _ u), ← he.integral_comp' F, integral_prod _ hint',
    ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  refine Eventually.of_forall fun a => ?_
  by_cases ha : a ∈ Set.Ioo u T
  · rw [Set.indicator_of_mem ha, ← integral_indicator (hm _ a)]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by
      simp only [F, heq, Set.indicator, ufCons, ha, true_and]
  · rw [Set.indicator_of_notMem ha]
    simp [F, heq, ufCons, ha]

lemma ufPathCons {n : ℕ} {a : ℝ} {t : Fin n → ℝ} (ht : ∀ i, a < t i)
    (x : Y) (w : List Y) (s : ℝ) :
    Win490.path (Fin.cons a t) (x :: w) s = if s < a then x else Win490.path t w s := by
  unfold Win490.path
  by_cases hs : s < a
  · have h₀ : ∀ i, ¬ t i ≤ s := fun i => not_le.mpr (hs.trans (ht i))
    simp [-Finset.sum_boole, Finset.card_filter, Fin.sum_univ_succ, hs, not_le.mpr hs, h₀]
  · simp [-Finset.sum_boole, Finset.card_filter, Fin.sum_univ_succ, hs, le_of_not_gt hs, Nat.add_comm 1]

lemma ufTerm {d l : ℕ} (β T : ℝ) (F : (ℝ → Y) → ℝ) (n : ℕ) (u : ℝ) (w : Z d l)
    (q : ℝ → Y) (hu : u ≤ T) :
    term d l β T F (n+1) u w q =
    ∫ t in Set.Ioo u T, Real.exp (-(t-u)*rate β w) *
     (let next := fun z : Z d l => term d l β T F n t z (fun s => if s < t then q s else score z)
      ((∑ e : E d l, ∫ c in (0:ℝ)..β, next ((e,c)::w)) +
       ∑ i : Fin w.length, next (w.eraseIdx i.val))/vol d l β) := by
  simp only [term, Function.iterate_succ_apply', intervalIntegral.integral_of_le hu,
    integral_Ioc_eq_integral_Ioo]

lemma ufSwap {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    {S : Type} [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    (H : S → Z d l → ℝ) (w : Z d l)
    (hm : Measurable (Function.uncurry H)) {b : ℝ} (h : ∀ s z, |H s z| ≤ b) :
    ((∑ e : E d l, ∫ c in (0:ℝ)..β, ∫ t, H t ((e,c)::w) ∂μ) +
      ∑ i : Fin w.length, ∫ t, H t (w.eraseIdx i.val) ∂μ) / vol d l β =
    ∫ t, (plus (mark d l β) (H t) w + minus (vol d l β) (H t) w) ∂μ := by
  let _ := markProb d l hd hb
  let J := fun (t : S) (x : E d l × ℝ) => H t (x::w)
  have hmj : Measurable (Function.uncurry J) :=
    hm.comp (measurable_fst.prodMk (consMeas.comp (measurable_snd.prodMk measurable_const)))
  have hij : Integrable (Function.uncurry J) (μ.prod (mark d l β)) :=
    intBdd _ hmj (fun p => h p.1 (p.2::w))
  have hbJ (x : E d l × ℝ) : |∫ t, J t x ∂μ| ≤ ∫ _ : S, b ∂μ := by
    rw [← Real.norm_eq_abs]
    have hx : Measurable (fun t => J t x) :=
      hmj.comp (measurable_id.prodMk measurable_const)
    have hix : Integrable (fun t => J t x) μ := intBdd _ hx (fun t => h t (x::w))
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hix.norm (integrable_const b) (fun t => (Real.norm_eq_abs _).le.trans (h t _)))
  have hp : (∫ t, plus (mark d l β) (H t) w ∂μ) =
      (∑ e : E d l, ∫ c in (0:ℝ)..β, ∫ t, H t ((e,c)::w) ∂μ) / vol d l β := by
    rw [show (fun t => plus (mark d l β) (H t) w) =
        fun t => ∫ x, J t x ∂mark d l β from rfl, integral_integral_swap hij]
    exact markAvg d l hd hb _ hmj.stronglyMeasurable.integral_prod_left'.measurable ⟨_,hbJ⟩
  have hi (i : Fin w.length) : Integrable (fun t => H t (w.eraseIdx i.val)) μ :=
    intBdd _ (hm.comp (measurable_id.prodMk measurable_const)) (fun t => h t _)
  have hm' : Integrable (fun t => minus (vol d l β) (H t) w) μ :=
    (integrable_finsetSum _ (fun i _ => hi i)).div_const _
  rw [integral_add (show Integrable (fun t => plus (mark d l β) (H t) w) μ from
    hij.integral_prod_left) hm', hp, add_div]
  unfold minus
  rw [integral_div, integral_finsetSum _ (fun i _ => hi i)]

lemma ufScore {d l : ℕ} (w : Z d l) {z : List Y} (hz : Mapped z) :
    Mapped (score w :: z) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact scIndex (Path765.rank_state (perm w))
  · exact hz _ h

lemma ufNext {n d l : ℕ} {u T a : ℝ} (ha : a ∈ Set.Ioo u T)
    {F : (ℝ → Y) → ℝ} {w : Z d l} {q : ℝ → Y} (hq : ∀ s, u ≤ s → q s = score w)
    {G : (Fin (n+1) → ℝ) → List Y → ℝ}
    (he : ∀ t ∈ sector u T, ∀ z, Mapped z → G t (score w :: z) =
      F (fun s => if s < u then q s else Win490.path t (score w :: z) s))
    (v : Z d l) (t : Fin n → ℝ) (ht : t ∈ sector a T) (z : List Y) (hz : Mapped z) :
    preF (G (Fin.cons a t)) (score w) (score v :: z) =
      F (fun s => if s < a then (if s < a then q s else score v)
        else Win490.path t (score v :: z) s) := by
  rw [preF, he _ ((ufCons a t).mpr ⟨ha, ht⟩) _ (ufScore v hz)]
  apply congrArg F
  funext s
  rw [ufPathCons (fun i => (ht.2 i).1)]
  by_cases h : s < u
  · simp [h, h.trans ha.1]
  · by_cases ha' : s < a <;> simp [h, ha', hq s (le_of_not_gt h)]

lemma ufZero {d l : ℕ} {u T β C : ℝ} (hu : u ≤ T) {w : Z d l} {q : ℝ → Y}
    (hq : ∀ s, u ≤ s → q s = score w)
    {F : (ℝ → Y) → ℝ} {G : (Fin 0 → ℝ) → List Y → ℝ}
    (he : ∀ t ∈ sector u T, ∀ z, Mapped z → G t (score w :: z) =
      F (fun s => if s < u then q s else Win490.path t (score w :: z) s)) :
    term d l β T F 0 u w q =
    ∫ t in sector u T, walk d l β T C 0 t u (G t) w := by
  have hs : sector (n:=0) u T = Set.univ := by
    ext t
    exact ⟨fun _ => Set.mem_univ _, fun _ =>
      ⟨fun {i} => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  have hm : Mapped [] := by intro y hy; simp at hy
  have hq' (t : Fin 0 → ℝ) : G t [score w] = F q := by
    rw [he _ (hs.symm ▸ Set.mem_univ _) [] hm]
    apply congrArg F
    funext s
    by_cases h : s < u
    · simp [h]
    · simp [h, path, hq s (le_of_not_gt h)]
  rw [hs, Measure.restrict_univ, integral_unique]
  have hv : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
    simp [Measure.real, volume_pi]
  rw [hv, one_smul, walk, hq', hold, max_eq_right (sub_nonneg.mpr hu)]
  rfl

lemma ufMeasCons {n : ℕ} (a : ℝ) :
    Measurable (fun t : Fin n → ℝ => (Fin.cons a t : Fin (n+1) → ℝ)) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact measurable_const
  | succ i => simp only [Fin.cons_succ]; exact measurable_pi_apply i

lemma ufStep {d l n : ℕ} (hd : 3 ≤ d) {β u a T : ℝ} (hb : 0 < β) (ha : a ∈ Set.Ioo u T)
    (w : Z d l)
    (H : (Fin n → ℝ) → Z d l → ℝ)
    (J : Z d l → ℝ) (hm : Measurable (Function.uncurry H))
    {b : ℝ} (hbound : ∀ t z, |H t z| ≤ b)
    [IsFiniteMeasure (volume.restrict (sector (n:=n) a T))]
    (hJ : ∀ v : Z d l, v.length ≤ w.length+1 → J v = ∫ t in sector a T, H t v) :
    Real.exp (-(a-u)*rate β w) *
      (((∑ e : E d l, ∫ c in (0:ℝ)..β, J ((e,c)::w)) +
        ∑ i : Fin w.length, J (w.eraseIdx i.val))/vol d l β) =
      ∫ t in sector a T, hold β u a w *
        (plus (mark d l β) (H t) w + minus (vol d l β) (H t) w) := by
  have hh (e : E d l) : (fun c : ℝ => J ((e,c)::w)) =
      fun c => ∫ t in sector a T, H t ((e,c)::w) :=
    funext fun _ => hJ _ (by simp)
  have hh' (i : Fin w.length) : J (w.eraseIdx i.val) =
      ∫ t in sector a T, H t (w.eraseIdx i.val) :=
    hJ _ ((List.length_eraseIdx_le w i.val).trans (Nat.le_succ _))
  simp_rw [hh, hh']
  rw [ufSwap hd hb _ H w hm hbound, integral_const_mul, hold,
    max_eq_right (sub_nonneg.mpr ha.1.le)]

lemma ufTotal {d l : ℕ} (hd : 3 ≤ d) {β T C : ℝ} (hb : 0 < β)
    {F : (ℝ → Y) → ℝ} (n : ℕ) (u : ℝ) (hu : u ≤ T)
    (w : Z d l) (q : ℝ → Y) (hq : ∀ s, u ≤ s → q s = score w)
    (G : (Fin n → ℝ) → List Y → ℝ) (hm : ∀ z, Measurable (fun t => G t z))
    (hg : ∀ t z, |G t z| ≤ 1)
    (he : ∀ t ∈ sector u T, ∀ z, Mapped z → G t (score w :: z) =
      F (fun s => if s < u then q s else Win490.path t (score w :: z) s))
    (h : ((w.length:ℝ)+n)/vol d l β ≤ C) :
    term d l β T F n u w q = ∫ t in sector u T, walk d l β T C n t u (G t) w := by
  induction n generalizing u w q with
  | zero => exact ufZero hu hq he
  | succ n ih =>
    have hvol : 0 < vol d l β := volPos hd hb
    have hc : cnt (vol d l β) w ≤ C :=
      le_trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hvol.le) h
    have hC : 0 ≤ C := (cntNonneg hvol w).trans hc
    let _ := sectorFinite (n:=n+1) u T
    have hi : IntegrableOn (fun t => walk d l β T C (n+1) t u (G t) w) (sector u T) :=
      intBdd _ (walkJoint hd hb _ measurable_id measurable_const hm measurable_const)
        (fun t => walkBdd hd hb hC _ t u (hg t) w)
    rw [ufTerm β T F n u w q hu, ufSlice _ hi (fun _ a => sectorMeas a T)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro a ha
    let G' := fun t : Fin n → ℝ => preF (G (Fin.cons a t)) (score w)
    let H := fun t : Fin n → ℝ => walk d l β T C n t a (G' t)
    let J := fun v : Z d l => term d l β T F n a v (fun s => if s < a then q s else score v)
    let _ := sectorFinite (n:=n) a T
    have hm' (z : List Y) : Measurable (fun t => G' t z) :=
      (hm (score w :: z)).comp (ufMeasCons a)
    have hg' (t : Fin n → ℝ) (z : List Y) : |G' t z| ≤ 1 :=
      hg (Fin.cons a t) (score w :: z)
    have hmH : Measurable (Function.uncurry H) :=
      walkJoint hd hb _ measurable_fst measurable_const
        (fun z => (hm' z).comp measurable_fst) measurable_snd
    have hbH (t : Fin n → ℝ) (v : Z d l) : |H t v| ≤ (1+C)^n :=
      walkBdd hd hb hC n t a (hg' t) v
    have hJ (v : Z d l) (hv : v.length ≤ w.length+1) :
        J v = ∫ t in sector a T, H t v := by
      apply ih a ha.2.le v _ (fun s hs => by simp [not_lt.mpr hs])
        G' hm' hg' (ufNext ha hq he v)
      refine le_trans (div_le_div_of_nonneg_right ?_ hvol.le) h
      have hv' : (v.length : ℝ) ≤ (w.length : ℝ) + 1 := by exact_mod_cast hv
      push_cast
      linarith
    refine (ufStep hd hb ha w H J hmH hbH hJ).trans ?_
    apply setIntegral_congr_fun (sectorMeas a T)
    intro t _
    change hold β u a w * (plus (mark d l β) (H t) w + minus (vol d l β) (H t) w) =
      walk d l β T C (n+1) (Fin.cons a t) u (G (Fin.cons a t)) w
    rw [walk, Fin.cons_zero, Fin.tail_cons, ite_eq_left hc]

def ufRead {n : ℕ} (T : ℝ) (F : (ℝ → Y) → ℝ) (t : Fin n → ℝ) (z : List Y) :=
  (sector (n:=n) 0 T).indicator (fun t => useF F t z) t

lemma ufReadEq {n : ℕ} {T : ℝ} (F : (ℝ → Y) → ℝ) {t : Fin n → ℝ} (ht : t ∈ sector 0 T) :
    ufRead T F t = useF F t := by
  funext z
  exact Set.indicator_of_mem ht _

lemma pieceWalk {d l : ℕ} (hd : 3 ≤ d) {β T C : ℝ} (hb : 0 < β) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : Win490.JL T F) (n : ℕ) (w : Z d l)
    (h : ((w.length:ℝ)+n)/vol d l β ≤ C) :
    piece d l β T F n w = ∫ t in sector 0 T, walk d l β T C n t 0 (Win490.useF F t) w := by
  have hg (t : Fin n → ℝ) (z : List Y) : |ufRead T F t z| ≤ 1 := by
    by_cases ht : t ∈ sector 0 T
    · rw [ufReadEq F ht]
      exact (thObs hF t).1 _
    · simp [ufRead, ht]
  unfold piece
  refine (ufTotal hd hb n 0 hT.le w _ (fun _ _ => rfl) (ufRead T F)
    (useFSector hT hF) hg ?_ h).trans ?_
  · intro t ht z hz
    rw [ufReadEq F ht, scUnclip F t (ufScore w hz)]
    apply congrArg F
    funext s
    by_cases hs : s < 0
    · have he : Finset.univ.filter (fun i => t i ≤ s) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ => not_le.mpr (hs.trans (ht.2 i).1)
      simp [Win490.path, he, hs]
    · simp [hs]
  · apply setIntegral_congr_fun (sectorMeas 0 T)
    intro t ht
    simp only [ufReadEq F ht]

lemma ufTruncMeas {d l : ℕ} (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : Win490.JL T F) (n : ℕ) (C : ℝ) :
    Measurable (fun w : Z d l =>
      ∫ t in sector 0 T, walk d l β T C n t 0 (Win490.useF F t) w) := by
  let _ := sectorFinite (n:=n) 0 T
  have hm : Measurable (fun p : (Fin n → ℝ) × Z d l =>
      walk d l β T C n p.1 0 (ufRead T F p.1) p.2) :=
    walkJoint hd hb n measurable_fst measurable_const
      (fun z => (useFSector hT hF z).comp measurable_fst) measurable_snd
  have he (w : Z d l) : (∫ t in sector 0 T, walk d l β T C n t 0 (Win490.useF F t) w) =
      ∫ t in sector 0 T, walk d l β T C n t 0 (ufRead T F t) w := by
    apply setIntegral_congr_fun (sectorMeas 0 T)
    intro t ht
    simp only [ufReadEq F ht]
  simp_rw [he]
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

lemma pieceMeas {d l : ℕ} (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : Win490.JL T F) (n : ℕ) :
    Measurable (piece d l β T F n) := by
  refine measurable_of_tendsto_metrizable' (atTop : Filter ℝ)
    (fun C => ufTruncMeas hd hb hT hF n C) ?_
  refine tendsto_pi_nhds.mpr fun w => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (((w.length:ℝ)+n)/vol d l β)] with C hC
  exact pieceWalk hd hb hT hF n w hC

end Air495
end

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace Air495
open WindowCouplingQ31
open LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 Path765 Win490

def dest (T η p : ℝ) (F : (ℝ → Y) → ℝ) (x : Y) :=
  Real.exp (-2*T) * ∑' n : ℕ, ((2:ℝ)^n/(n.factorial:ℝ)) *
    ∫ t in Win490.box T, Path765.ideal η p (fun z => F (Win490.path (n:=n) t z)) n x

def destDilate (F : (ℝ → Y) → ℝ) (q : ℝ → Y) : ℝ := F (fun t => q (2*t))

lemma destDilateJL {T : ℝ} {F : (ℝ → Y) → ℝ} (hF : JL T F) :
    JL (2*T) (destDilate F) := by
  refine ⟨fun _ => hF.1 _, ?_⟩
  intro f g φ u hu h0 hT hfg
  let c := OrderIso.mulLeft₀ (2:ℝ) (by norm_num)
  let ψ := (c.trans φ).trans c.symm
  have hc (t : ℝ) : 2 * ψ t = φ (2*t) := c.apply_symm_apply (φ (c t))
  apply hF.2 (fun t => f (2*t)) (fun t => g (2*t)) ψ u hu
  · have := hc 0
    rw [mul_zero, h0] at this
    linarith
  · linarith [hc T]
  intro t ht
  obtain ⟨h₁,h₂⟩ := hfg (2*t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  constructor
  · rw [abs_le] at h₁ ⊢
    constructor <;> linarith [hc t]
  · rw [hc]
    exact h₂

open scoped Pointwise in
lemma destBox {n : ℕ} (T : ℝ) :
    (2:ℝ) • (Win490.box (n:=n) T) = Win490.box (2*T) := by
  let c : (Fin n → ℝ) ≃o (Fin n → ℝ) := OrderIso.smulRight (by norm_num : (0:ℝ) < 2)
  change c '' Set.Icc 0 (fun _ => T) = _
  rw [c.image_Icc]
  have hz : c 0 = 0 := smul_zero (2:ℝ)
  rw [hz]
  rfl

lemma destPath {n : ℕ} (t : Fin n → ℝ) (z : List Y) :
    (fun u : ℝ => Win490.path ((2:ℝ) • t) z (2*u)) = Win490.path t z := by
  funext u
  simp only [Win490.path, Pi.smul_apply, smul_eq_mul,
    mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)]

lemma destBoxScale {n : ℕ} (T : ℝ) (f : (Fin n → ℝ) → ℝ) :
    (∫ t in Win490.box (2*T), f t) = 2^n * ∫ t in Win490.box T, f ((2:ℝ) • t) := by
  rw [Measure.setIntegral_comp_smul_of_pos volume f (Win490.box T)
    (by norm_num : (0:ℝ) < 2), destBox, Module.finrank_pi, Fintype.card_fin, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma destScale (T η p : ℝ) (F : (ℝ → Y) → ℝ) (x : Y) :
    Win490.idealVal (2*T) η p (destDilate F) x = dest T η p F x := by
  unfold Win490.idealVal Win490.blend dest
  rw [neg_mul]
  apply congrArg (Real.exp (-(2*T)) * ·)
  refine tsum_congr fun n => ?_
  rw [destBoxScale]
  simp only [destDilate, destPath]
  ring


/-- Transfer the uniform window limit of Win490.winEnd by doubling the time variable. -/
theorem idealEnd {d : ℕ} (hd : 3 ≤ d) {s : ℕ → ℝ} {M D c : ℝ}
    (hs : ∀ᶠ l in atTop, 0 ≤ s l) (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd (s l) M D c)
    (hD : 0 < D) (hc : 0 < c) {η p : ℝ} (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : Tendsto (fun l => eta_L d l (s l)) atTop (𝓝 η))
    (hq : Tendsto (fun l => lambda_ball d l (by omega) (R_ball_param l) (a_loc l) (s l))
      atTop (𝓝 p))
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → Y} (hU : Measurable U) (hP : Measurable P)
    (hu₀ : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp₀ : ∀ θ, Antitone (P θ) ∧ ∃ e : Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    (T : ℝ) (hT : 0 < T) (F : (ℝ → Y) → ℝ) (hF : JL T F) :
    Tendsto (fun l => avg d l (s l) (fun σ => dest T η p F (ranks d l σ))) atTop
      (𝓝 (∫ θ, dest T η p F (fun j => η*P θ j) ∂ν)) := by
  obtain ⟨hdiff,hl⟩ := Win490.winEnd hd hs sp hD hc he' hp hp' hu hq hU hP hu₀ hlaw hp₀
    (2*T) (by positivity) (destDilate F) (destDilateJL hF)
  simp only [destScale] at hdiff hl
  refine Win490.transfer hs (fun l σ => dest T η p F (ranks d l σ))
    (fun l => Win490.realVal d l (2*T) (destDilate F)) ?_ hl
  simpa only [abs_sub_comm] using hdiff


def destTile {n : ℕ} (T : ℝ) (σ : Perm (Fin n)) : Set (Fin n → ℝ) :=
  {t | t ∘ σ ∈ sector 0 T}

lemma destTileMeas {n : ℕ} (T : ℝ) (σ : Perm (Fin n)) :
    MeasurableSet (destTile T σ) := by
  change MeasurableSet {t : Fin n → ℝ | (∀ i j, i < j → t (σ i) < t (σ j)) ∧
    ∀ i, 0 < t (σ i) ∧ t (σ i) < T}
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply (σ i))
      (measurable_pi_apply (σ j))).inter (MeasurableSet.iInter fun i =>
        (measurableSet_lt measurable_const (measurable_pi_apply (σ i))).inter
          (measurableSet_lt (measurable_pi_apply (σ i)) measurable_const))

lemma destTileSub {n : ℕ} (T : ℝ) (σ : Perm (Fin n)) :
    destTile T σ ⊆ Win490.box T := by
  rintro t ⟨_,h⟩
  have hall (i : Fin n) : 0 < t i ∧ t i < T := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm i)
  exact ⟨fun i => (hall i).1.le, fun i => (hall i).2.le⟩

lemma destTileDisj {n : ℕ} (T : ℝ) :
    Pairwise (Function.onFun Disjoint (destTile (n:=n) T)) := by
  intro σ τ hne
  apply Set.disjoint_left.mpr
  intro t ht hu
  have hs : StrictMono (t ∘ σ) := ht.1
  have hq : StrictMono (t ∘ τ) := hu.1
  have hi : Function.Injective t := by
    intro a b h
    have he : (t ∘ σ) (σ.symm a) = (t ∘ σ) (σ.symm b) := by simpa using h
    exact σ.symm.injective (hs.injective he)
  apply hne
  apply Equiv.ext
  intro i
  exact hi (congrFun (Tuple.unique_monotone hs.monotone hq.monotone) i)

lemma destCover {n : ℕ} (T : ℝ) :
    Win490.box (n:=n) T =ᵐ[volume] ⋃ σ : Perm (Fin n), destTile T σ := by
  filter_upwards [thAeInj n, thAeAvoid n 0, thAeAvoid n T] with t hi h₀ hT
  constructor
  · intro ht
    refine Set.mem_iUnion.mpr ⟨Tuple.sort t, ?_⟩
    exact ⟨(Tuple.monotone_sort t).strictMono_of_injective (hi.comp (Tuple.sort t).injective),
      fun i => ⟨lt_of_le_of_ne (ht.1 _) (h₀ _).symm, lt_of_le_of_ne (ht.2 _) (hT _)⟩⟩
  · intro ht
    obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp ht
    exact destTileSub T σ hσ

lemma destIntegralTile {n : ℕ} (T : ℝ) (σ : Perm (Fin n)) (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ t (τ : Perm (Fin n)), f (t ∘ τ) = f t) :
    (∫ t in destTile T σ, f t) = ∫ t in sector 0 T, f t := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm
  have he : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
  have heq (t : Fin n → ℝ) : e t = t ∘ σ := by
    funext i
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding f (sector 0 T)]
  have hs : e ⁻¹' sector 0 T = destTile T σ := by
    ext t
    rw [Set.mem_preimage, heq]
    rfl
  simp_rw [hs, heq, hf]

lemma destIntegralBox {n : ℕ} {T : ℝ} (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ t (σ : Perm (Fin n)), f (t ∘ σ) = f t)
    (hi : IntegrableOn f (Win490.box T)) :
    (∫ t in Win490.box T, f t) = (n.factorial:ℝ) * ∫ t in sector 0 T, f t := by
  rw [setIntegral_congr_set (destCover T), integral_iUnion_fintype (destTileMeas T)
    (destTileDisj T) (fun σ => hi.mono_set (destTileSub T σ))]
  simp_rw [fun σ => destIntegralTile T σ f hf]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]


lemma destMass {T : ℝ} (hT : 0 < T) (n : ℕ) :
    (∫ _t : Fin n → ℝ in sector 0 T, Real.exp (-2*T) * (2:ℝ)^n) =
      Real.exp (-2*T) * (2*T)^n / (n.factorial:ℝ) := by
  apply (eq_div_iff (by positivity : (n.factorial:ℝ) ≠ 0)).mpr
  rw [mul_comm _ (n.factorial : ℝ),
    ← destIntegralBox (T := T) (fun _ : Fin n → ℝ => Real.exp (-2*T) * (2:ℝ)^n)
      (fun _ _ => rfl) (integrableOn_const (avBoxFinite T).ne)]
  rw [setIntegral_const, avBoxReal hT, smul_eq_mul, mul_pow]
  ring

lemma destSym {n : ℕ} (F : (ℝ → Y) → ℝ) (t : Fin n → ℝ) (σ : Perm (Fin n)) :
    useF F (t ∘ σ) = useF F t := by
  have hc (u : ℝ) :
      (Finset.univ.filter (fun i => (t ∘ σ) i ≤ u)).card =
      (Finset.univ.filter (fun i => t i ≤ u)).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Equiv.sum_comp σ (fun i => if t i ≤ u then (1:ℕ) else 0)
  funext z
  unfold useF
  apply congrArg F
  funext u
  simp only [Win490.path, hc]

lemma destIntegrable {n : ℕ} {T η p : ℝ} {F : (ℝ → Y) → ℝ}
    (hT : 0 < T) (hF : JL T F) (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {x : Y} (hx : RefreshPath.State x) :
    IntegrableOn (fun t : Fin n → ℝ => ip η p (useF F t) n [] x) (Win490.box T) := by
  apply contInt T _ (fun t => ip_bound he.le he' hp hp' (thObs hF t) n [] x hx)
  filter_upwards [thTime (n := n) hT hF] with t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht (ε/2) (half_pos hε)] with s hs
  rw [Real.dist_eq]
  exact lt_of_le_of_lt
    (testMove he he' hp hp' (thObs hF s) (thObs hF t) (half_pos hε).le hs n x hx).1
    (half_lt_self hε)

lemma destUnit (η p : ℝ) (n : ℕ) (w : List Y) (x : Y) :
    ip η p (fun _ => 1) n w x = 1 := by
  induction n generalizing w x with
  | zero => rfl
  | succ n ih =>
    rw [ip_step, show ip η p (fun _ => 1) n (w ++ [x]) = fun _ => 1 from funext (ih _)]
    simp [Path765.kernel, RefreshPath.payoff]

lemma destMassOne {T : ℝ} (hT : 0 < T) (η p : ℝ) (n : ℕ) (x : Y) :
    (∫ t : Fin n → ℝ in sector 0 T, Real.exp (-2*T) * (2:ℝ)^n *
      ip η p (useF (fun _ => 1) t) n [] x) =
      Real.exp (-2*T) * (2*T)^n / (n.factorial:ℝ) := by
  have h (t : Fin n → ℝ) : ip η p (useF (fun _ => 1) t) n [] x = 1 :=
    destUnit η p n [] x
  simp only [h, mul_one]
  exact destMass hT n


def destTerm (T η p : ℝ) (F : (ℝ → Y) → ℝ) (x : Y) (n : ℕ) :=
  ∫ t : Fin n → ℝ in sector 0 T, Real.exp (-2*T) * (2:ℝ)^n * ip η p (useF F t) n [] x

lemma destTermEq {T η p : ℝ} {F : (ℝ → Y) → ℝ}
    (hT : 0 < T) (hF : JL T F) (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {x : Y} (hx : RefreshPath.State x) (n : ℕ) :
    destTerm T η p F x n = Real.exp (-2*T) * (((2:ℝ)^n / (n.factorial:ℝ)) *
      ∫ t : Fin n → ℝ in Win490.box T, Path765.ideal η p (fun z => F (Win490.path t z)) n x) := by
  have hf (t : Fin n → ℝ) (σ : Perm (Fin n)) :
      ip η p (useF F (t ∘ σ)) n [] x = ip η p (useF F t) n [] x := by rw [destSym]
  simp_rw [fun t : Fin n → ℝ => original he he' hp hp' F t (thObs hF t) x hx]
  rw [destTerm, integral_const_mul, destIntegralBox _ hf (destIntegrable hT hF he he' hp hp' hx)]
  field_simp

lemma destTermBound {T η p : ℝ} {F : (ℝ → Y) → ℝ}
    (hT : 0 < T) (hF : JL T F) (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {x : Y} (hx : RefreshPath.State x) (n : ℕ) :
    |destTerm T η p F x n| ≤ Real.exp (-2*T) * (2*T)^n / (n.factorial:ℝ) := by
  have hsec : volume (sector (n:=n) 0 T) < ⊤ :=
    lt_of_le_of_lt (measure_mono (show sector (n:=n) 0 T ⊆ Win490.box T from
      fun t h => ⟨fun i => (h.2 i).1.le, fun i => (h.2 i).2.le⟩)) (avBoxFinite T)
  rw [← destMass hT n, setIntegral_const, smul_eq_mul, mul_comm (volume.real _),
    destTerm, ← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const hsec
  intro t _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.exp (-2*T) * (2:ℝ)^n)]
  exact mul_le_of_le_one_right (by positivity) (ip_bound he.le he' hp hp' (thObs hF t) n [] x hx)

lemma destMassSum {T : ℝ} (hT : 0 < T) :
    HasSum (fun n : ℕ => Real.exp (-2*T) * (2*T)^n / (n.factorial:ℝ)) 1 := by
  rw [neg_mul]
  exact lawMassSeries (by positivity)


lemma destExpand {T η p : ℝ} {F : (ℝ → Y) → ℝ}
    (hT : 0 < T) (hF : JL T F) (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {x : Y} (hx : RefreshPath.State x) :
    HasSum (fun n : ℕ => ∫ t : Fin n → ℝ in sector 0 T,
      Real.exp (-2*T) * (2:ℝ)^n * ip η p (useF F t) n [] x) (dest T η p F x) := by
  have hs : Summable (destTerm T η p F x) := by
    apply Summable.of_norm_bounded (destMassSum hT).summable
    intro n
    rw [Real.norm_eq_abs]
    exact destTermBound hT hF he he' hp hp' hx n
  have heq : dest T η p F x = ∑' n, destTerm T η p F x n := by
    unfold dest
    rw [← tsum_mul_left]
    exact tsum_congr fun n => (destTermEq hT hF he he' hp hp' hx n).symm
  rw [heq]
  exact hs.hasSum

lemma destCompare {u v : ℕ → ℝ} {a b : ℝ} (hu : HasSum u a) (hv : HasSum v b)
    (h : ∀ n, |u n| ≤ v n) : |a| ≤ b := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact hasSum_le (fun n => (abs_le.mp (h n)).1) hv.neg hu
  · exact hasSum_le (fun n => (abs_le.mp (h n)).2) hu hv

lemma destBound {T η p : ℝ} {F : (ℝ → Y) → ℝ}
    (hT : 0 < T) (hF : JL T F) (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {x : Y} (hx : RefreshPath.State x) : |dest T η p F x| ≤ 1 :=
  destCompare (destExpand hT hF he he' hp hp' hx) (destMassSum hT)
    (destTermBound hT hF he he' hp hp' hx)

lemma destRest {T η p : ℝ} {F : (ℝ → Y) → ℝ}
    (hT : 0 < T) (hF : JL T F) (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {x : Y} (hx : RefreshPath.State x) (N : ℕ) :
    |dest T η p F x - ∑ n ∈ Finset.range N, ∫ t : Fin n → ℝ in sector 0 T,
      Real.exp (-2*T) * (2:ℝ)^n * ip η p (useF F t) n [] x| ≤
      1 - ∑ n ∈ Finset.range N, Real.exp (-2*T) * (2*T)^n / (n.factorial:ℝ) :=
  destCompare ((hasSum_nat_add_iff' N).mpr (destExpand hT hF he he' hp hp' hx))
    ((hasSum_nat_add_iff' N).mpr (destMassSum hT))
    (fun n => destTermBound hT hF he he' hp hp' hx (n+N))

end Air495
end

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace Air495
open WindowCouplingQ31
open LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 Path765 Win490

lemma igCost {A W : Type} [MeasurableSpace A] [MeasurableSpace W]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure W) [IsFiniteMeasure ν]
    (f g : A → W → ℝ) (P r : W → ℝ) {b c : ℝ} (hc : 0 ≤ c)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (bf : ∀ t w, |f t w| ≤ b) (bg : ∀ t w, |g t w| ≤ c)
    (bp : ∀ w, |P w| ≤ 1)
    (he : ∀ w, r w ≤ 3/2 → P w = ∫ t, f t w ∂μ)
    (hr : Integrable (fun w => (r w - 1)^2) ν) :
    (∫ w, |P w - ∫ t, g t w ∂μ| ∂ν) ≤
      (∫ t, ∫ w, |f t w - g t w| ∂ν ∂μ) +
        (4 * (1 + ∫ _ : A, c ∂μ)) * ∫ w, (r w - 1)^2 ∂ν := by
  let E (t : A) (w : W) := |f t w - g t w|
  have hi : Integrable (Function.uncurry E) (μ.prod ν) :=
    intBdd _ (hf.sub hg).abs (C:=b+c) fun x => by
      change |(|f x.1 x.2 - g x.1 x.2|)| ≤ _
      rw [abs_abs]
      exact (abs_sub _ _).trans (add_le_add (bf _ _) (bg _ _))
  let C := 1 + ∫ _ : A, c ∂μ
  have hC : 0 ≤ C := add_nonneg zero_le_one (integral_nonneg fun _ => hc)
  have hb (w : W) : |P w - ∫ t, g t w ∂μ| ≤
      (∫ t, E t w ∂μ) + 4*C*(r w - 1)^2 := by
    have ig : Integrable (fun t => g t w) μ :=
      intBdd _ (hg.comp (measurable_id.prodMk measurable_const)) (fun t => bg t _)
    by_cases h : r w ≤ 3/2
    · have hif : Integrable (fun t => f t w) μ :=
        intBdd _ (hf.comp (measurable_id.prodMk measurable_const)) (fun t => bf t _)
      rw [he w h, ← integral_sub hif ig]
      exact abs_integral_le_integral_abs.trans (le_add_of_nonneg_right (by positivity))
    · have hrw : 1 ≤ 4*(r w - 1)^2 := by nlinarith [not_le.mp h]
      have hb' : |∫ t, g t w ∂μ| ≤ ∫ _ : A, c ∂μ :=
        abs_integral_le_integral_abs.trans
          (integral_mono ig.abs (integrable_const c) (fun t => bg t w))
      have h1 : |P w - ∫ t, g t w ∂μ| ≤ C := (abs_sub _ _).trans (add_le_add (bp w) hb')
      refine h1.trans (le_add_of_nonneg_of_le (integral_nonneg fun _ => abs_nonneg _) ?_)
      calc
        C ≤ C * (4*(r w - 1)^2) := le_mul_of_one_le_right hC hrw
        _ = _ := by ring
  have hi' : Integrable (fun w => ∫ t, E t w ∂μ) ν := hi.integral_prod_right
  have ht := integral_mono_of_nonneg (μ := ν) (f := fun w => |P w - ∫ t, g t w ∂μ|)
    (ae_of_all _ fun _ => abs_nonneg _) (hi'.add (hr.const_mul (4*C)))
    (ae_of_all _ hb)
  simp only [Pi.add_apply] at ht
  rw [integral_add hi' (hr.const_mul (4*C)), integral_const_mul] at ht
  rw [show (∫ t, ∫ w, |f t w - g t w| ∂ν ∂μ) = ∫ w, ∫ t, E t w ∂μ ∂ν
      from integral_integral_swap hi]
  exact ht

def igWork (d l : ℕ) (β T : ℝ) (F : (ℝ → Y) → ℝ) (n : ℕ) (t : Fin n → ℝ) :=
  walk d l β T 2 n t 0 (ufRead T F t)

def igPay (T η p : ℝ) (F : (ℝ → Y) → ℝ) (n : ℕ) (t : Fin n → ℝ) (x : Y) :=
  (sector (n:=n) 0 T).indicator (fun v => Real.exp (-2*T) * (2:ℝ)^n *
    Path765.ip η p (useF F v) n [] x) t

def igIdeal (d l : ℕ) (T η p : ℝ) (F : (ℝ → Y) → ℝ) (n : ℕ) (t : Fin n → ℝ) (w : Z d l) :=
  igPay T η p F n t (score w)

lemma igWorkM {d l : ℕ} (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : JL T F) (n : ℕ) :
    Measurable (Function.uncurry (igWork d l β T F n)) :=
  walkJoint hd hb n measurable_fst measurable_const
    (fun z => (useFSector hT hF z).comp measurable_fst) measurable_snd

lemma igWorkB {d l : ℕ} (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β)
    {F : (ℝ → Y) → ℝ} (hF : JL T F) (n : ℕ) (t : Fin n → ℝ) (w : Z d l) :
    |igWork d l β T F n t w| ≤ (1+2:ℝ)^n := by
  refine walkBdd hd hb (by norm_num) _ _ _ ?_ _
  intro z
  by_cases ht : t ∈ sector 0 T
  · rw [ufReadEq F ht]
    exact (thObs hF t).1 _
  · simp [ufRead, ht]

lemma igIdealB {d l : ℕ} {T η p : ℝ} (he : 0 < η) (he' : η ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) {F : (ℝ → Y) → ℝ} (hF : JL T F) (n : ℕ)
    (t : Fin n → ℝ) (w : Z d l) :
    |igIdeal d l T η p F n t w| ≤ Real.exp (-2*T) * (2:ℝ)^n := by
  unfold igIdeal igPay
  by_cases ht : t ∈ sector 0 T
  · rw [Set.indicator_of_mem ht, abs_mul, abs_of_pos (by positivity :
      0 < Real.exp (-2*T) * (2:ℝ)^n)]
    exact mul_le_of_le_one_right (by positivity)
      (ip_bound he.le he' hp hp' (thObs hF t) n [] _ (Path765.rank_state (perm w)))
  · rw [Set.indicator_of_notMem ht, abs_zero]
    positivity

lemma igPayM {T η p : ℝ} (hT : 0 < T) (he : 0 < η) (he' : η ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) {F : (ℝ → Y) → ℝ} (hF : JL T F) (n : ℕ)
    {x : Y} (hx : RefreshPath.State x) :
    Measurable (fun t => igPay T η p F n t x) := by
  have hc : ContinuousOn (fun t : Fin n → ℝ => Path765.ip η p (useF F t) n [] x)
      (sector 0 T) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [sectorTime hT hF ht _ (half_pos hε)] with s hs
    rw [Real.dist_eq]
    exact lt_of_le_of_lt
      (testMove he he' hp hp' (thObs hF s) (thObs hF t) (half_pos hε).le hs n x hx).1
      (half_lt_self hε)
  exact (continuousOn_const.mul hc).measurable_piecewise continuousOn_const (sectorMeas 0 T)

lemma igIdealM {d l : ℕ} {T η p : ℝ} (hT : 0 < T) (he : 0 < η) (he' : η ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) {F : (ℝ → Y) → ℝ} (hF : JL T F) (n : ℕ) :
    Measurable (Function.uncurry (igIdeal d l T η p F n)) := by
  let R := Set.range (ranks d l)
  have hr : R.Finite := Set.finite_range _
  let _ : Countable R := hr.countable.to_subtype
  let f : Z d l → R := fun w => ⟨score w, perm w, rfl⟩
  have hf : Measurable f := scoreMeas.subtype_mk
  have hm : Measurable (fun y : (Fin n → ℝ) × R => igPay T η p F n y.1 y.2.val) := by
    apply measurable_from_prod_countable_left
    rintro ⟨x,σ,rfl⟩
    exact igPayM hT he he' hp hp' hF n (Path765.rank_state σ)
  exact hm.comp (measurable_fst.prodMk (hf.comp measurable_snd))

def igError (d l : ℕ) (β T η p : ℝ) (F : (ℝ → Y) → ℝ) (n : ℕ) (t : Fin n → ℝ) :=
  ∫ w, |igWork d l β T F n t w - igIdeal d l T η p F n t w| ∂clocks d l β

lemma igProb {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β) :
    IsProbabilityMeasure (clocks d l β) := by
  let _ := markProb d l hd hb
  exact lawProb (mark d l β) (volPos hd hb)

lemma igErrorLimit {d : ℕ} (hd : 3 ≤ d) {β T η p : ℝ} (hb : 0 < β) (hT : 0 < T)
    (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (F : (ℝ → Y) → ℝ) (hF : JL T F) (n : ℕ)
    (hs : ∀ t ∈ sector (n:=n) 0 T,
      Tendsto (fun l => ∫ w, |walk d l β T 2 n t 0 (useF F t) w -
        Real.exp (-2*T) * (2:ℝ)^n * Path765.ip η p (useF F t) n [] (score w)|
        ∂clocks d l β) atTop (𝓝 0)) :
    Tendsto (fun l => ∫ t in sector 0 T, igError d l β T η p F n t) atTop (𝓝 0) := by
  let _ := sectorFinite (n:=n) 0 T
  let _ (l : ℕ) : IsProbabilityMeasure (clocks d l β) := igProb hd hb
  let c := (1+2:ℝ)^n + Real.exp (-2*T) * (2:ℝ)^n
  let J := fun l t (w : Z d l) => |igWork d l β T F n t w - igIdeal d l T η p F n t w|
  have hm (l : ℕ) : Measurable (Function.uncurry (J l)) :=
    ((igWorkM hd hb hT hF n).sub (igIdealM hT he he' hp hp' hF n)).abs
  have hbnd (l : ℕ) (t : Fin n → ℝ) : ‖igError d l β T η p F n t‖ ≤ c := by
    rw [Real.norm_eq_abs]
    apply intPay (clocks d l β) (f := J l t)
      ((hm l).comp (measurable_const.prodMk measurable_id))
    intro w
    unfold J
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (igWorkB hd hb hF n t w)
      (igIdealB he he' hp hp' hF n t w))
  have hlim : ∀ᵐ t ∂volume.restrict (sector 0 T),
      Tendsto (fun l => igError d l β T η p F n t) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem (sectorMeas 0 T)] with t ht
    simpa only [igError, igWork, igIdeal, igPay, ufReadEq F ht, Set.indicator_of_mem ht]
      using hs t ht
  have hv := tendsto_integral_of_dominated_convergence (μ := volume.restrict (sector 0 T))
    (F := fun l => igError d l β T η p F n) (f := fun _ => (0:ℝ)) (fun _ => c)
    (fun l => ((hm l).stronglyMeasurable.integral_prod_right'
      (ν := clocks d l β)).aestronglyMeasurable)
    (integrable_const _) (fun l => ae_of_all _ (hbnd l)) hlim
  simpa only [integral_zero] using hv

def igPenalty (n : ℕ) (T : ℝ) : ℝ :=
  4 * (1 + ∫ _ : Fin n → ℝ in sector 0 T, Real.exp (-2*T) * (2:ℝ)^n)

lemma igBound {d l : ℕ} (hd : 3 ≤ d) {β T η p : ℝ} (hb : 0 < β) (hT : 0 < T)
    (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (F : (ℝ → Y) → ℝ) (hF : JL T F) (n : ℕ) (hn : 2*(n:ℝ) ≤ vol d l β) :
    (∫ w, |piece d l β T F n w -
      (∫ t : Fin n → ℝ in sector 0 T, Real.exp (-2*T) * (2:ℝ)^n *
        Path765.ip η p (Win490.useF F t) n [] (score w))| ∂clocks d l β) ≤
      (∫ t in sector 0 T, igError d l β T η p F n t) + igPenalty n T * (1 / vol d l β) := by
  let _ := sectorFinite (n:=n) 0 T
  let _ : IsProbabilityMeasure (mark d l β) := markProb d l hd hb
  let _ : IsProbabilityMeasure (clocks d l β) := igProb hd hb
  have hv : 0 < vol d l β := volPos hd hb
  have hi := lawCnt2 (mark d l β) hv
  have heq : (∫ w, (cnt (vol d l β) w - 1)^2 ∂clocks d l β) = 1 / vol d l β := hi.2
  have hterm (w : Z d l) (hw : cnt (vol d l β) w ≤ 3/2) :
      piece d l β T F n w = ∫ t in sector 0 T, igWork d l β T F n t w := by
    have hsize : ((w.length:ℝ)+n)/vol d l β ≤ 2 := by
      unfold cnt at hw
      apply (div_le_iff₀ hv).mpr
      linarith only [(div_le_iff₀ hv).mp hw, hn]
    rw [pieceWalk hd hb hT hF n w hsize]
    apply setIntegral_congr_fun (sectorMeas 0 T)
    intro t ht
    simp only [igWork, ufReadEq F ht]
  have hi' (w : Z d l) :
      (∫ t : Fin n → ℝ in sector 0 T, Real.exp (-2*T) * (2:ℝ)^n *
        Path765.ip η p (Win490.useF F t) n [] (score w)) =
      ∫ t in sector 0 T, igIdeal d l T η p F n t w := by
    apply setIntegral_congr_fun (sectorMeas 0 T)
    intro t ht
    simp only [igIdeal, igPay, Set.indicator_of_mem ht]
  simp_rw [hi']
  rw [← heq]
  exact igCost (volume.restrict (sector 0 T)) (clocks d l β)
    (igWork d l β T F n) (igIdeal d l T η p F n) (piece d l β T F n) (cnt (vol d l β))
    (by positivity : 0 ≤ Real.exp (-2*T) * (2:ℝ)^n)
    (igWorkM hd hb hT hF n) (igIdealM hT he he' hp hp' hF n)
    (igWorkB hd hb hF n) (igIdealB he he' hp hp' hF n)
    (pieceBdd d l hd hb hT hF.1 n) hterm hi.1

theorem integratePiece {d : ℕ} (hd : 3 ≤ d) {β T η p : ℝ} (hb : 0 < β) (hT : 0 < T)
    (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (F : (ℝ → Y) → ℝ) (hF : JL T F) (n : ℕ)
    (hs : ∀ t ∈ sector (n:=n) 0 T,
      Tendsto (fun l => ∫ w, |walk d l β T 2 n t 0 (useF F t) w -
        Real.exp (-2*T) * (2:ℝ)^n * Path765.ip η p (useF F t) n [] (score w)|
        ∂clocks d l β) atTop (𝓝 0)) :
    Tendsto (fun l => ∫ w, |piece d l β T F n w -
      (∫ t : Fin n → ℝ in sector 0 T, Real.exp (-2*T) * (2:ℝ)^n *
        Path765.ip η p (Win490.useF F t) n [] (score w))| ∂clocks d l β) atTop (𝓝 0) := by
  have hv := pointVolTop hd hb
  have hi := (igErrorLimit hd hb hT he he' hp hp' F hF n hs).add
    ((hv.const_div_atTop 1).const_mul (igPenalty n T))
  rw [mul_zero, add_zero] at hi
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ hi
  filter_upwards [hv.eventually (eventually_ge_atTop (2*(n:ℝ)))] with l hl
  exact igBound hd hb hT he he' hp hp' F hF n hl

end Air495
end

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace Air495
open WindowCouplingQ31
open LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 Path765 Win490

def St (d l : ℕ) (β : ℝ) (f : Z d l → ℝ) :=
  Real.exp (-vol d l β) * ∑' n : ℕ, (1/(n.factorial:ℝ)) * ∑ e : Fin n → E d l,
    ∫ t in Set.Icc (0:Fin n → ℝ) (fun _ => β), f (List.ofFn (fun i => (e i,t i)))

def endGap (d l : ℕ) (β T η p : ℝ) (F : (ℝ → Y) → ℝ) (n : ℕ) (w : Z d l) :=
  |piece d l β T F n w - destTerm T η p F (score w) n|

def endTail (T : ℝ) (N : ℕ) :=
  1 - ∑ n ∈ Finset.range N, Real.exp (-2*T) * (2*T)^n / (n.factorial:ℝ)

lemma endOne (T : ℝ) : JL T (fun _ => 1) := by
  refine ⟨fun _ => by simp, ?_⟩
  intro _ _ _ _ hu _ _ _
  simpa only [sub_self, abs_zero] using hu

lemma endScore {d l : ℕ} (w : Z d l) : RefreshPath.State (score w) :=
  Path765.rank_state (perm w)

lemma endMass {d l : ℕ} {T : ℝ} (hT : 0 < T) (η p : ℝ) (N : ℕ) (w : Z d l) :
    1 - ∑ n ∈ Finset.range N, destTerm T η p (fun _ => 1) (score w) n = endTail T N := by
  unfold endTail destTerm
  simp_rw [fun n => destMassOne hT η p n (score w)]

lemma endPartial {d l : ℕ} (β T η p : ℝ) (F : (ℝ → Y) → ℝ) (N : ℕ) (w : Z d l) :
    |(∑ n ∈ Finset.range N, piece d l β T F n w) -
      ∑ n ∈ Finset.range N, destTerm T η p F (score w) n| ≤
        ∑ n ∈ Finset.range N, endGap d l β T η p F n w := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

lemma endPoint {d l : ℕ} (hd : 3 ≤ d) {β T η p : ℝ} (hb : 0 < β) (hT : 0 < T)
    (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {F : (ℝ → Y) → ℝ} (hF : JL T F) (N : ℕ) (w : Z d l) :
    |whole d l β T F w - dest T η p F (score w)| ≤
      2 * endTail T N + (∑ n ∈ Finset.range N, endGap d l β T η p F n w) +
        ∑ n ∈ Finset.range N, endGap d l β T η p (fun _ => 1) n w := by
  have h₁ := termRest d l hd hb hT hF.1 N w
  have h₂ : |dest T η p F (score w) -
      ∑ n ∈ Finset.range N, destTerm T η p F (score w) n| ≤ endTail T N :=
    destRest hT hF he he' hp hp' (endScore w) N
  have h₃ := endPartial β T η p F N w
  have h₄ := endPartial β T η p (fun _ => 1) N w
  have h₅ := endMass hT η p N w
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅]

lemma endTestCollect {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    (f : Y → ℝ) (hf : ∀ x, RefreshPath.State x → |f x| ≤ 1) :
    (∫ w, f (score w) ∂clocks d l β) = avg d l β (fun σ => f (ranks d l σ)) := by
  let g (x : Y) := if RefreshPath.State x then f x else 0
  have hg (x : Y) : |g x| ≤ 1 := by
    unfold g
    split
    · exact hf x ‹_›
    · norm_num
  have a := baseCollect hb (l:=l) (d:=d) (startAvg d l hd hb) g (scoreAny g) hg
  simpa only [g, ite_eq_left (endScore _), ite_eq_left (Path765.rank_state _)] using a


lemma endGapInt {d l : ℕ} (hd : 3 ≤ d) {β T η p : ℝ} (hb : 0 < β) (hT : 0 < T)
    (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {F : (ℝ → Y) → ℝ} (hF : JL T F) (n : ℕ) (hm : Measurable (piece d l β T F n)) :
    Integrable (endGap d l β T η p F n) (clocks d l β) := by
  have := clockProb d l hd hb
  have hi : Integrable (fun w => destTerm T η p F (score w) n) (clocks d l β) :=
    intBdd _ (scoreAny (fun x => destTerm T η p F x n))
      (fun w => destTermBound hT hF he he' hp hp' (endScore w) n)
  exact ((intBdd _ hm (pieceBdd d l hd hb hT hF.1 n)).sub hi).abs

lemma endWholeMeas {d l : ℕ} {β T : ℝ} {F : (ℝ → Y) → ℝ}
    (hm : ∀ n, Measurable (piece d l β T F n)) :
    Measurable (whole d l β T F) :=
  Measurable.tsum (f := piece d l β T F) hm

lemma endEstimate {d l : ℕ} (hd : 3 ≤ d) {β T η p : ℝ} (hb : 0 < β) (hT : 0 < T)
    (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ F, JL T F → ∀ l n, Measurable (piece d l β T F n))
    {F : (ℝ → Y) → ℝ} (hF : JL T F) (N : ℕ) :
    (∫ w, |whole d l β T F w - dest T η p F (score w)| ∂clocks d l β) ≤
      2 * endTail T N +
        (∑ n ∈ Finset.range N, ∫ w, endGap d l β T η p F n w ∂clocks d l β) +
        ∑ n ∈ Finset.range N, ∫ w, endGap d l β T η p (fun _ => 1) n w ∂clocks d l β := by
  have := clockProb d l hd hb
  have hi := intBdd (clocks d l β) (endWholeMeas (hm F hF l)) (wholeBdd d l hd hb hT hF.1)
  have hj := intBdd (clocks d l β) (scoreAny (dest T η p F))
    (fun w => destBound hT hF he he' hp hp' (endScore w))
  have hsum (G) (hG : JL T G) (n : ℕ) (_ : n ∈ Finset.range N) :
      Integrable (endGap d l β T η p G n) (clocks d l β) :=
    endGapInt hd hb hT he he' hp hp' hG n (hm G hG l n)
  have h1 := integrable_finsetSum _ (hsum F hF)
  have h2 := integrable_finsetSum _ (hsum _ (endOne T))
  have h3 := integrable_const (μ := clocks d l β) (2 * endTail T N)
  refine (integral_mono (hi.sub hj).abs ((h3.add h1).add h2)
    (endPoint hd hb hT he he' hp hp' hF N)).trans_eq ?_
  rw [integral_add' (h3.add h1) h2, integral_add' h3 h1,
    integral_finsetSum _ (hsum F hF), integral_finsetSum _ (hsum _ (endOne T)),
    integral_const, probReal_univ, one_smul]

lemma endTailZero {T : ℝ} (hT : 0 < T) : Tendsto (endTail T) atTop (𝓝 0) := by
  have h := ((destMassSum hT).tendsto_sum_nat).const_sub 1
  rw [sub_self] at h
  exact h


lemma endLimit {d : ℕ} (hd : 3 ≤ d) {β T η p : ℝ} (hb : 0 < β) (hT : 0 < T)
    (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ F, JL T F → ∀ l n, Measurable (piece d l β T F n))
    (hSeq : ∀ F, JL T F → ∀ n : ℕ,
      Tendsto (fun l => ∫ w, endGap d l β T η p F n w ∂clocks d l β) atTop (𝓝 0))
    {F : (ℝ → Y) → ℝ} (hF : JL T F) :
    Tendsto (fun l => ∫ w, |whole d l β T F w - dest T η p F (score w)| ∂clocks d l β)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := (((endTailZero hT).const_mul 2).eventually_lt_const
    (by simpa using hε : 2 * (0:ℝ) < ε)).exists
  have hlim (G) (hG : JL T G) :
      Tendsto (fun l => ∑ n ∈ Finset.range N, ∫ w, endGap d l β T η p G n w ∂clocks d l β)
        atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.range N) (fun n _ => hSeq G hG n))
  have h := ((hlim F hF).const_add (2 * endTail T N)).add (hlim _ (endOne T))
  rw [add_zero, add_zero] at h
  filter_upwards [h.eventually_lt_const hN] with l hl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact lt_of_le_of_lt (endEstimate hd hb hT he he' hp hp' hm hF N) hl


lemma endStEq {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    (f : Z d l → ℝ) (hf : Measurable f) {C : ℝ} (hbnd : ∀ w, |f w| ≤ C) :
    St d l β f = ∫ w, f w ∂clocks d l β :=
  startAvg d l hd hb f hf ⟨C,hbnd⟩

theorem terminal {d : ℕ} (hd : 3 ≤ d) {β T η p : ℝ} (hb : 0 < β) (hT : 0 < T)
    (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ F : (ℝ → Y) → ℝ, JL T F → ∀ l n : ℕ, Measurable (piece d l β T F n))
    (hSeq : ∀ F : (ℝ → Y) → ℝ, JL T F → ∀ n : ℕ, Tendsto (fun l =>
      ∫ w, |piece d l β T F n w - (∫ t : Fin n → ℝ in sector 0 T,
        Real.exp (-2*T) * (2:ℝ)^n * Path765.ip η p (Win490.useF F t) n [] (score w))|
        ∂clocks d l β) atTop (𝓝 0))
    (F : (ℝ → Y) → ℝ) (hF : JL T F) (b : ℝ)
    (hMean : Tendsto (fun l => avg d l β (fun σ => dest T η p F (ranks d l σ)))
      atTop (𝓝 b)) :
    Tendsto (fun l => St d l β (fun w => |whole d l β T F w - dest T η p F (score w)|))
      atTop (𝓝 0) ∧
    Tendsto (fun l => St d l β (whole d l β T F)) atTop (𝓝 b) := by
  let G := dest T η p F
  have hG (x : Y) (hx : RefreshPath.State x) : |G x| ≤ 1 :=
    destBound hT hF he he' hp hp' hx
  have hA (l) := endWholeMeas (hm F hF l)
  have hB (l) := wholeBdd d l hd hb hT hF.1
  have hdif := endLimit hd hb hT he he' hp hp' hm hSeq hF
  constructor
  · refine hdif.congr' (Eventually.of_forall fun l => ?_)
    symm
    refine endStEq (l:=l) hd hb (fun w => |whole d l β T F w - G (score w)|)
      ((hA l).sub (scoreAny G)).abs (C:=2) ?_
    intro w
    rw [abs_abs]
    exact (abs_sub _ _).trans ((add_le_add (hB l w) (hG _ (endScore w))).trans (by norm_num))
  · have hh : Tendsto (fun l => St d l β (whole d l β T F) -
        avg d l β (fun σ => G (ranks d l σ))) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [hdif.eventually_lt_const hε] with l hl
      have := clockProb d l hd hb
      have hi := intBdd (clocks d l β) (hA l) (hB l)
      have hj := intBdd (clocks d l β) (scoreAny G) (fun w => hG _ (endScore w))
      have hst : St d l β (whole d l β T F) = ∫ w, whole d l β T F w ∂clocks d l β :=
        endStEq hd hb _ (hA l) (hB l)
      rw [Real.dist_eq, sub_zero, hst, ← endTestCollect hd hb G hG, ← integral_sub hi hj]
      exact lt_of_le_of_lt abs_integral_le_integral_abs hl
    simpa only [G, sub_add_cancel, zero_add] using hh.add hMean

end Air495
end
