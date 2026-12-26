import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Assembly1

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

structure NonDepBlock where
  K : ℕ
  δ : ℝ
  ω : BlkIdx K → Bool
  p0_s : Finset ℕ
  m_tail : ℕ → ℕ
  L_blk : ℂ → ℂ
  η_blk : ℝ

def posABOf (b : NonDepBlock) : Finset ℕ :=
  ((Finset.univ : Finset ↥(QaSet b.K ×ˢ QbSet b.K)).filter (fun ab => b.ω (Sum.inl ab) = true)).image
    (fun ab => ab.1.1 * ab.1.2)

def negQ1Of (b : NonDepBlock) : Finset ℕ :=
  (Q1Set b.K).filter (fun p => ∃ p' : ↥(Q1Set b.K), p'.1 = p ∧ b.ω (Sum.inr p') = true)

def hBlkOf (b : NonDepBlock) : ArithmeticFunction ℝ :=
  hSqf (mBlk b.K) (sgnBlk b.K) b.ω * hPow2 (posABOf b) * ((b.p0_s.prod muAF) * hTail b.m_tail)

def avoidOf (f : ℕ → NonDepBlock) (k n : ℕ) : Prop :=
  ∃ i : ℕ, i < k ∧ ∃ j : ℕ, (f i).m_tail j = n

def prevEndOf (f : ℕ → NonDepBlock) (k : ℕ) : ℕ :=
  if k = 0 then 0 else (f (k - 1)).K ^ 2

def B1PrevOf (f : ℕ → NonDepBlock) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, ∑' n : ℕ, |hBlkOf (f i) n| / (n : ℝ) ^ ((1:ℝ)/100)

def BlockGood (f : ℕ → NonDepBlock) (k : ℕ) : Prop :=
  ∃ bd : BlockData k (prevEndOf f k) (B1PrevOf f k) (avoidOf f k),
    f k = ⟨bd.K, bd.δ, bd.ω, bd.p0_s, bd.m_tail, bd.L_blk, bd.η_blk⟩

lemma avoidOf_card_le {f : ℕ → NonDepBlock} {k m : ℕ} (hkm : k ≤ m)
    (hf : ∀ i < k, BlockGood f i) {L : ℕ} (hL : 2 * m + 2 ≤ L) :
    ((Finset.Icc L (L + 2 * m + 1)).filter (avoidOf f k)).card ≤ m := by
  have huniq : ∀ i < k, ∀ j1 j2 : ℕ,
      (f i).m_tail j1 ∈ Finset.Icc L (L + 2 * m + 1) →
      (f i).m_tail j2 ∈ Finset.Icc L (L + 2 * m + 1) → j1 = j2 := fun i hi j1 j2 h1 h2 => by
    obtain ⟨bd, hfeq⟩ := hf i hi
    have hm_d : ∀ j, 2 * (f i).m_tail j ≤ (f i).m_tail (j + 1) := by rw [hfeq]; exact bd.hm_double
    have hm_g : ∀ j, 4 ≤ (f i).m_tail j := fun j => by
      induction j with
      | zero => rw [hfeq]; exact (bd.hm_props 0).2.1
      | succ j ih => have := hm_d j; omega
    have hstep : ∀ a b, a < b → 2 * (f i).m_tail a ≤ (f i).m_tail b := fun a b hab => by
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases h : a = b
        · subst h; exact hm_d a
        · have := ih (by omega); have := hm_d b; omega
    have h1I := Finset.mem_Icc.mp h1
    have h2I := Finset.mem_Icc.mp h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hstep j1 j2 hlt; omega
    · have := hstep j2 j1 hgt; omega
  let S := (Finset.range k).filter (fun i => ∃ j, (f i).m_tail j ∈ Finset.Icc L (L + 2 * m + 1))
  let g : ℕ → ℕ := fun i =>
    if h : ∃ j, (f i).m_tail j ∈ Finset.Icc L (L + 2 * m + 1) then (f i).m_tail (Classical.choose h) else 0
  have hsub : (Finset.Icc L (L + 2 * m + 1)).filter (avoidOf f k) ⊆ S.image g := fun n hn => by
    have ⟨hnI, i, hi, j, hmj⟩ := Finset.mem_filter.mp hn
    have hex : ∃ j', (f i).m_tail j' ∈ Finset.Icc L (L + 2 * m + 1) := ⟨j, hmj ▸ hnI⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hex⟩, ?_⟩
    dsimp only [g]; rw [dite_eq_left hex]
    rw [huniq i hi (Classical.choose hex) j (Classical.choose_spec hex) (hmj ▸ hnI), hmj]
  calc _ ≤ (S.image g).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ ≤ (Finset.range k).card := Finset.card_filter_le _ _
    _ = k := Finset.card_range k
    _ ≤ m := hkm

lemma blockData_cast_eq {i a1 a2 : ℕ} {b1 b2 : ℝ} {c1 c2 : ℕ → Prop}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2)
    (d : BlockData i a1 b1 c1) (x : NonDepBlock)
    (hx : x = ⟨d.K, d.δ, d.ω, d.p0_s, d.m_tail, d.L_blk, d.η_blk⟩) :
    ∃ d' : BlockData i a2 b2 c2,
      x = ⟨d'.K, d'.δ, d'.ω, d'.p0_s, d'.m_tail, d'.L_blk, d'.η_blk⟩ := by
  subst ha; subst hb; subst hc; exact ⟨d, hx⟩

lemma blockGood_congr {f g : ℕ → NonDepBlock} {i : ℕ}
    (h : ∀ r ≤ i, f r = g r) (hfg : BlockGood f i) : BlockGood g i := by
  have hp : prevEndOf f i = prevEndOf g i := by
    unfold prevEndOf; split_ifs with hi
    · rfl
    · rw [h (i - 1) (by omega)]
  have ha : avoidOf f i = avoidOf g i := by
    ext n; unfold avoidOf
    exact exists_congr fun r => and_congr_right fun hr => by rw [h r hr.le]
  have hB : B1PrevOf f i = B1PrevOf g i := by
    unfold B1PrevOf; exact Finset.prod_congr rfl fun r hr => by rw [h r (Finset.mem_range.mp hr).le]
  obtain ⟨bd, hfeq⟩ := hfg
  exact blockData_cast_eq hp hB ha bd (g i) ((h i le_rfl).symm.trans hfeq)

lemma blockGood_update {f : ℕ → NonDepBlock} {k : ℕ}
    (bd : BlockData k (prevEndOf f k) (B1PrevOf f k) (avoidOf f k)) :
    BlockGood (fun i => if i = k then ⟨bd.K, bd.δ, bd.ω, bd.p0_s, bd.m_tail, bd.L_blk, bd.η_blk⟩ else f i) k := by
  let val : NonDepBlock := ⟨bd.K, bd.δ, bd.ω, bd.p0_s, bd.m_tail, bd.L_blk, bd.η_blk⟩
  let f' : ℕ → NonDepBlock := fun i => if i = k then val else f i
  have hp : prevEndOf f k = prevEndOf f' k := by
    unfold prevEndOf; split_ifs with h0
    · rfl
    · change (f (k - 1)).K ^ 2 = (if k - 1 = k then val else f (k - 1)).K ^ 2
      rw [ite_eq_right (show k - 1 ≠ k by omega)]
  have ha : avoidOf f k = avoidOf f' k := by
    ext n; unfold avoidOf
    exact exists_congr fun r => and_congr_right fun hr => by
      change _ ↔ ∃ j, (if r = k then val else f r).m_tail j = n
      rw [ite_eq_right hr.ne]
  have hB : B1PrevOf f k = B1PrevOf f' k := by
    unfold B1PrevOf; exact Finset.prod_congr rfl fun r hr => by
      change _ = ∑' n, |hBlkOf (if r = k then val else f r) n| / _
      rw [ite_eq_right (Finset.mem_range.mp hr).ne]
  exact blockData_cast_eq hp hB ha bd (f' k) (by change (if k = k then val else f k) = val; rw [ite_eq_left rfl])

lemma mul_eq_of_qa_qb {K a1 b1 a2 b2 : ℕ}
    (h1 : (a1, b1) ∈ QaSet K ×ˢ QbSet K) (h2 : (a2, b2) ∈ QaSet K ×ˢ QbSet K)
    (heq : a1 * b1 = a2 * b2) : a1 = a2 ∧ b1 = b2 := by
  have ha1 := Finset.mem_filter.mp (Finset.mem_product.mp h1).1
  have hb1 := Finset.mem_filter.mp (Finset.mem_product.mp h1).2
  have ha2 := Finset.mem_filter.mp (Finset.mem_product.mp h2).1
  have hb2 := Finset.mem_filter.mp (Finset.mem_product.mp h2).2
  have hdvd : a1 ∣ a2 * b2 := ⟨b1, heq.symm⟩
  rcases ha1.2.dvd_mul.mp hdvd with hda | hdb
  · have ha : a1 = a2 := (ha2.2.eq_one_or_self_of_dvd a1 hda).resolve_left ha1.2.ne_one
    subst ha; exact ⟨rfl, Nat.eq_of_mul_eq_mul_left ha1.2.pos heq⟩
  · have hab : a1 = b2 := (hb2.2.eq_one_or_self_of_dvd a1 hdb).resolve_left ha1.2.ne_one
    have hlt := (Finset.mem_Ico.mp ha1.1).2
    have hge := (Finset.mem_Ico.mp hb2.1).1
    omega

lemma sqf_one_mul_geo_sq {m : ℕ} (hm : 2 ≤ m) :
    sqfFactor m 1 * geoAF (m ^ 2) = geoAF m :=
  (geoAF_eq_sqfFactor_mul hm).symm

lemma sqf_neg_one_eq_mu {m : ℕ} (hm : 2 ≤ m) :
    sqfFactor m (-1) = muAF m :=
  (muAF_eq_sqfFactor hm).symm

lemma af_eq_of_prod_gt {f : ArithmeticFunction ℝ} {X : ℕ}
    (hf1 : f 1 = 1) (hfz : ∀ n, 2 ≤ n → n ≤ X → f n = 0) {g : ArithmeticFunction ℝ} {n : ℕ} (hnX : n ≤ X) :
    (g * f) n = g n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  rw [ArithmeticFunction.mul_apply, Finset.sum_eq_single (n, 1)]
  · rw [hf1, mul_one]
  · intro ⟨a, b⟩ hab hne
    have ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    have hb0 : 0 < b := Nat.pos_of_ne_zero fun h0 => hn0 (by rw [← hmul, h0, mul_zero])
    by_cases hb1 : b = 1
    · subst hb1; rw [mul_one] at hmul; subst hmul; exact absurd rfl hne
    · have hb_le : b ≤ X := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨a, by linarith⟩) hnX
      rw [hfz b (by omega) hb_le, mul_zero]
  · intro h; exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, hn0⟩) h

lemma analyticAt_Z {s : ℂ} : AnalyticAt ℂ Z s := by
  by_cases hs1 : s = 1
  · subst hs1
    have hcont : ContinuousAt Z 1 := by
      rw [ContinuousAt, show Z 1 = 1 by simp [Z]]
      have hres := riemannZeta_residue_one
      rw [Metric.tendsto_nhdsWithin_nhds] at hres
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := hres ε hε
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ, hδ, fun z hz => ?_⟩
      by_cases hz1 : z = 1
      · subst hz1; simp [Z, hε]
      · simp only [Z, hz1, ↓reduceIte]; exact h hz1 hz
    have hdiff : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ Z z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hloc : Z =ᶠ[𝓝 z] fun w => (w - 1) * riemannZeta w :=
        Filter.Eventually.mono (isOpen_ne.mem_nhds hz) fun w hw => by simp [Z, hw]
      exact (((differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hz)).congr_of_eventuallyEq hloc)
    exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff hcont
  · have hdiff : ∀ᶠ z in 𝓝 s, DifferentiableAt ℂ Z z := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
      have hloc : Z =ᶠ[𝓝 z] fun w => (w - 1) * riemannZeta w :=
        Filter.Eventually.mono (isOpen_ne.mem_nhds hz) fun w hw => by simp [Z, hw]
      exact (((differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hz)).congr_of_eventuallyEq hloc)
    exact Complex.analyticAt_iff_eventually_differentiableAt.mpr hdiff

lemma integrable_log_rpow_Ici {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun x : ℝ => Real.log x * x ^ (-1 - δ)) (Set.Ici (1 : ℝ)) := by
  have hint : IntegrableOn (fun x : ℝ => (2 / δ) * x ^ (-1 - δ / 2)) (Set.Ici (1 : ℝ)) :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ / 2 < -1) (by norm_num : (0:ℝ) < 1)).congr_set_ae
      Ioi_ae_eq_Ici.symm).const_mul (2 / δ)
  have hcont : ContinuousOn (fun x : ℝ => Real.log x * x ^ (-1 - δ)) (Set.Ici (1 : ℝ)) :=
    (Real.continuousOn_log.mono fun x hx => ne_of_gt (by linarith [Set.mem_Ici.mp hx])).mul
      (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (ne_of_gt (by linarith [Set.mem_Ici.mp hx])))
  refine hint.mono' (hcont.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  have hx1 : 1 ≤ x := hx
  have hx0 : 0 < x := by linarith
  rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg hx1) (by positivity))]
  have hlog : Real.log x ≤ (2 / δ) * x ^ (δ / 2) := by
    have := log_pow_le_rpow hx1 (k := 1) (by norm_num) (α := δ / 2) (by linarith)
    simpa [one_div_div] using this
  calc Real.log x * x ^ (-1 - δ) ≤ (2 / δ) * x ^ (δ / 2) * x ^ (-1 - δ) := by gcongr
    _ = (2 / δ) * x ^ (-1 - δ / 2) := by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; ring

lemma abel_summation_F {P : ℕ → Bool} {C : ℝ} (hC : 0 < C)
    (hA : ∀ x : ℝ, 1 ≤ x → |A P x - x| ≤ C * x ^ ((1:ℝ)/100))
    {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun n => (d P n : ℂ)) s ∧
    F P s = Z s * LSeries (fun n => (d P n : ℂ)) s / riemannZeta s := by
  have hd_bd : ∀ n : ℕ, 1 ≤ n → (d P n : ℝ) ≤ (2 * C + 1) * (n : ℝ) ^ ((1:ℝ)/100) := fun n hn => by
    have hdiff : (d P n : ℝ) = A P (n : ℝ) - A P ((n - 1 : ℕ) : ℝ) := by
      unfold A; rw [Nat.floor_natCast, Nat.floor_natCast]
      have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have her : (Finset.Icc 1 n).erase n = Finset.Icc 1 (n - 1) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [her]; ring
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 := (abs_le.mp (hA (n : ℝ) hn1)).2
    have h2 : |A P ((n - 1 : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ)| ≤ C * (n : ℝ) ^ ((1:ℝ)/100) := by
      by_cases hn_eq : n = 1
      · subst hn_eq; simp [A]; linarith [Real.one_le_rpow hn1 (by norm_num : (0:ℝ) ≤ 1/100)]
      · have hm1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
        exact (hA _ hm1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith) (by exact_mod_cast Nat.sub_le n 1) (by norm_num)) hC.le)
    have h2' := (abs_le.mp h2).1
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub hn
    have h15 : 1 ≤ (n : ℝ) ^ ((1:ℝ)/100) := Real.one_le_rpow hn1 (by norm_num)
    linarith
  have hLS_d : LSeriesSummable (fun n => (d P n : ℂ)) s := by
    have hg : Summable (fun n : ℕ => (2 * C + 1) * (n : ℝ) ^ (-(199:ℝ)/100)) :=
      (Real.summable_nat_rpow.mpr (by norm_num : -(199:ℝ)/100 < -1)).mul_left _
    refine hg.of_norm_bounded fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [LSeries.term]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hn1]
      calc (d P n : ℝ) / (n : ℝ) ^ s.re
          ≤ ((2 * C + 1) * (n : ℝ) ^ ((1:ℝ)/100)) / (n : ℝ) ^ s.re :=
            div_le_div_of_nonneg_right (hd_bd n hn1) (by positivity)
        _ = (2 * C + 1) * (n : ℝ) ^ ((1:ℝ)/100 - s.re) := by rw [mul_div_assoc, ← Real.rpow_sub hnp]
        _ ≤ (2 * C + 1) * (n : ℝ) ^ (-(199:ℝ)/100) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)) (by positivity)
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
  have hterm_int : ∀ n : ℕ, 1 ≤ n →
      ∫ x in Set.Ici (1 : ℝ), (if (n : ℝ) ≤ x then (d P n : ℂ) * (x : ℂ) ^ (-s - 1) else 0) =
        LSeries.term (fun k => (d P k : ℂ)) s n / s := fun n hn => by
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have heq : Set.Ici (1 : ℝ) ∩ Set.Ici (n : ℝ) = Set.Ici (n : ℝ) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ici]; exact ⟨fun h => h.2, fun h => ⟨hn1.trans h, h⟩⟩
    rw [show (fun x : ℝ => if (n : ℝ) ≤ x then (d P n : ℂ) * (x : ℂ) ^ (-s - 1) else 0) =
        Set.indicator (Set.Ici (n : ℝ)) (fun x => (d P n : ℂ) * (x : ℂ) ^ (-s - 1)) by
        ext x; simp [Set.indicator],
      setIntegral_indicator measurableSet_Ici, heq,
      integral_const_mul, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    have hIoi := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun x : ℝ => (x : ℂ) ^ (-s) / (-s)) (f' := fun x : ℝ => (x : ℂ) ^ (-s - 1)) (a := (n : ℝ)) (m := 0)
      (fun x hx => by
        have hx0 : 0 < x := lt_of_lt_of_le hnp hx
        have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
        have heq_f : (fun y : ℝ => (y : ℂ) ^ (-s)) =ᶠ[𝓝 x] fun y : ℝ => Complex.exp (((Real.log y : ℝ) : ℂ) * (-s)) :=
          Filter.Eventually.mono (Ioi_mem_nhds hx0) fun y (hy : 0 < y) => by
            dsimp only
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), Complex.ofReal_log hy.le]
        have hlog : HasDerivAt (fun y : ℝ => ((Real.log y : ℝ) : ℂ)) (((x : ℝ)⁻¹ : ℝ) : ℂ) x :=
          (Real.hasDerivAt_log hx0.ne').ofReal_comp
        have hcomp : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x :=
          (((hlog.mul_const (-s)).cexp).congr_of_eventuallyEq heq_f).congr_deriv (by
            rw [Complex.ofReal_log hx0.le, ← Complex.cpow_def_of_ne_zero hx_ne,
              show -s - 1 = -s + (-1) by ring, Complex.cpow_add _ _ hx_ne, Complex.cpow_neg_one]
            push_cast; ring)
        exact (hcomp.div_const (-s)).congr_deriv (by field_simp [hs0]))
      (by
        have hreal := integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hnp
        have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Set.Ioi (n : ℝ)) :=
          ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx =>
            Or.inl (by simpa using lt_of_lt_of_le hnp hx.le)
        refine hreal.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := lt_of_lt_of_le hnp hx.le
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]; simp [Complex.sub_re])
      (by
        rw [show (0 : ℂ) = 0 / (-s) by simp]
        refine Tendsto.div_const ?_ (-s)
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h1 : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (by linarith : 0 < s.re)
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re])
    rw [hIoi, zero_sub, LSeries.term_of_ne_zero (by omega), div_eq_mul_inv, Complex.cpow_neg, Complex.ofReal_natCast]
    field_simp [hs0]
  have hL_eq_int : LSeries (fun n => (d P n : ℂ)) s / s =
      ∫ x in Set.Ici (1 : ℝ), (A P x : ℂ) * (x : ℂ) ^ (-s - 1) := by
    let g : ℕ → ℝ → ℂ := fun n x =>
      if 1 ≤ n ∧ (n : ℝ) ≤ x then (d P n : ℂ) * (x : ℂ) ^ (-s - 1) else 0
    have hnorm_int : Summable (fun n : ℕ => ∫ x in Set.Ici (1 : ℝ), ‖g n x‖) := by
      refine hLS_d.norm.mul_left (1 / s.re) |>.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
      by_cases hn0 : n = 0
      · subst hn0; simp [g]
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have heq : ∫ x in Set.Ici (1 : ℝ), ‖g n x‖ = (d P n : ℝ) * ∫ x in Set.Ioi (n : ℝ), x ^ (-s.re - 1) := by
          have hg_eq : (fun x : ℝ => ‖g n x‖) =
              Set.indicator (Set.Ici (n : ℝ)) (fun x => (d P n : ℝ) * x ^ (-s.re - 1)) := by
            ext x; dsimp only [g]
            by_cases hnx : (n : ℝ) ≤ x
            · have hx0 : 0 < x := lt_of_lt_of_le hnp hnx
              simp [Set.indicator, hn1, hnx,
                Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re]
            · simp [Set.indicator, hnx]
          rw [hg_eq, setIntegral_indicator measurableSet_Ici,
            show Set.Ici (1 : ℝ) ∩ Set.Ici (n : ℝ) = Set.Ici (n : ℝ) by
              ext x; simp only [Set.mem_inter_iff, Set.mem_Ici]
              exact ⟨fun h => h.2, fun h => ⟨(by exact_mod_cast hn1 : (1:ℝ) ≤ n).trans h, h⟩⟩,
            setIntegral_congr_set Ioi_ae_eq_Ici.symm, integral_const_mul]
        rw [heq, integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hnp,
          show -s.re - 1 + 1 = -s.re by ring, LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_natCast,
          Complex.norm_natCast_cpow_of_pos hn1, Real.rpow_neg hnp.le]
        have hsre : 0 < s.re := by linarith
        rw [div_neg, mul_neg, neg_div]
        field_simp [hsre.ne']
        exact le_rfl
    have hg_int : ∀ n : ℕ, IntegrableOn (g n) (Set.Ici (1 : ℝ)) := fun n => by
      by_cases hn0 : n = 0
      · subst hn0; simp [g]
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hr := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hnp).const_mul (d P n : ℝ)
        have hm : AEStronglyMeasurable (g n) (volume.restrict (Set.Ici (1 : ℝ))) := by
          have : g n = Set.indicator (Set.Ici (n : ℝ)) (fun x => (d P n : ℂ) * (x : ℂ) ^ (-s - 1)) := by
            ext x; simp [g, Set.indicator, hn1]
          rw [this, aestronglyMeasurable_indicator_iff measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
          exact (continuousOn_const.mul (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx =>
            Or.inl (by simpa using lt_of_lt_of_le hnp hx.1))).aestronglyMeasurable (s := Set.Ici (n : ℝ) ∩ Set.Ici (1 : ℝ)) (measurableSet_Ici.inter measurableSet_Ici)
        have hi : IntegrableOn (fun x : ℝ => (d P n : ℝ) * x ^ (-s.re - 1)) (Set.Ici (n : ℝ)) :=
          IntegrableOn.congr_set_ae hr Ioi_ae_eq_Ici.symm
        have hi2 : IntegrableOn (Set.indicator (Set.Ici (n : ℝ)) (fun x => (d P n : ℝ) * x ^ (-s.re - 1))) (Set.Ici (1 : ℝ)) := by
          rw [IntegrableOn, integrable_indicator_iff measurableSet_Ici, IntegrableOn, Measure.restrict_restrict measurableSet_Ici,
            show Set.Ici (n : ℝ) ∩ Set.Ici (1 : ℝ) = Set.Ici (n : ℝ) by
              ext x; simp only [Set.mem_inter_iff, Set.mem_Ici]
              exact ⟨fun h => h.1, fun h => ⟨h, (by exact_mod_cast hn1 : (1:ℝ) ≤ n).trans h⟩⟩]
          exact hi
        refine hi2.mono' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
        dsimp only [g]; by_cases hnx : (n : ℝ) ≤ x
        · have hx0 : 0 < x := lt_of_lt_of_le hnp hnx
          simp [Set.indicator, hn1, hnx,
            Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re]
        · simp [Set.indicator, hnx]
    have htsum_eq : ∀ x ∈ Set.Ici (1 : ℝ), (∑' n : ℕ, g n x) = (A P x : ℂ) * (x : ℂ) ^ (-s - 1) := fun x hx => by
      have hx0 : 0 ≤ x := by linarith [Set.mem_Ici.mp hx]
      have hsupp : ∀ n : ℕ, n ∉ Finset.Icc 1 ⌊x⌋₊ → g n x = 0 := fun n hn => by
        dsimp only [g]; rw [ite_eq_right]; rintro ⟨h1, h2⟩
        exact hn (Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩)
      rw [tsum_eq_sum hsupp]; unfold A; push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      have hnx : (n : ℝ) ≤ x := (by exact_mod_cast h2 : (n : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx0)
      simp [g, h1, hnx]
    have hfub := MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hnorm_int
    have hlhs : ∑' n : ℕ, ∫ x in Set.Ici (1 : ℝ), g n x = LSeries (fun n => (d P n : ℂ)) s / s := by
      unfold LSeries; rw [← tsum_div_const]
      refine tsum_congr fun n => ?_
      by_cases hn0 : n = 0
      · subst hn0; simp [g, LSeries.term]
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        simpa [g, hn1] using hterm_int n hn1
    have hrhs : ∫ x in Set.Ici (1 : ℝ), (∑' n : ℕ, g n x) =
        ∫ x in Set.Ici (1 : ℝ), (A P x : ℂ) * (x : ℂ) ^ (-s - 1) :=
      setIntegral_congr_fun measurableSet_Ici htsum_eq
    rw [← hlhs, hfub, hrhs]
  have hx_int : ∫ x in Set.Ici (1 : ℝ), (x : ℂ) * (x : ℂ) ^ (-s - 1) = 1 / (s - 1) := by
    rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    have hcongr : Set.EqOn (fun x : ℝ => (x : ℂ) * (x : ℂ) ^ (-s - 1)) (fun x : ℝ => (x : ℂ) ^ (-s)) (Set.Ioi 1) := by
      intro x hx; have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith [Set.mem_Ioi.mp hx] : 0 < x).ne'
      dsimp only
      rw [show (x : ℂ) * (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (-s - 1) by rw [Complex.cpow_one],
        ← Complex.cpow_add _ _ hx0]; congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hIoi := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun x : ℝ => (x : ℂ) ^ (1 - s) / (1 - s)) (f' := fun x : ℝ => (x : ℂ) ^ (-s)) (a := (1 : ℝ)) (m := 0)
      (fun x hx => by
        have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
        have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
        have heq_f : (fun y : ℝ => (y : ℂ) ^ (1 - s)) =ᶠ[𝓝 x] fun y : ℝ => Complex.exp (((Real.log y : ℝ) : ℂ) * (1 - s)) :=
          Filter.Eventually.mono (Ioi_mem_nhds hx0) fun y (hy : 0 < y) => by
            dsimp only
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), Complex.ofReal_log hy.le]
        have hlog : HasDerivAt (fun y : ℝ => ((Real.log y : ℝ) : ℂ)) (((x : ℝ)⁻¹ : ℝ) : ℂ) x :=
          (Real.hasDerivAt_log hx0.ne').ofReal_comp
        have hcomp : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s)) ((1 - s) * (x : ℂ) ^ (-s)) x :=
          (((hlog.mul_const (1 - s)).cexp).congr_of_eventuallyEq heq_f).congr_deriv (by
            rw [Complex.ofReal_log hx0.le, ← Complex.cpow_def_of_ne_zero hx_ne,
              show -s = (1 - s) + (-1) by ring, Complex.cpow_add _ _ hx_ne, Complex.cpow_neg_one]
            push_cast; ring)
        have hne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
        exact (hcomp.div_const (1 - s)).congr_deriv (by field_simp [hne]))
      (by
        have hreal := integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) (by norm_num : (0:ℝ) < 1)
        have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Set.Ioi (1 : ℝ)) :=
          ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx =>
            Or.inl (by simpa using (by linarith [Set.mem_Ioi.mp hx] : 0 < x))
        refine hreal.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.neg_re])
      (by
        rw [show (0 : ℂ) = 0 / (1 - s) by simp]
        refine Tendsto.div_const ?_ (1 - s)
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; congr 1; simp)
    rw [hIoi]; simp; field_simp [sub_ne_zero.mpr hs1.symm]; ring
  have hint_A : IntegrableOn (fun x : ℝ => (A P x : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ici (1 : ℝ)) := by
    have hJ : IntegrableOn (J P s) (Set.Ici (1 : ℝ)) := by
      have hr := ((integrableOn_Ioi_rpow_of_lt (by linarith : (1:ℝ)/100 - s.re - 1 < -1)
        (by norm_num : (0:ℝ) < 1)).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul C
      have hm : AEStronglyMeasurable (J P s) (volume.restrict (Set.Ici (1 : ℝ))) := by
        have hA_m : Measurable (A P) := by
          have hmono : Monotone (A P) := fun x y hxy => by
            unfold A; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)) fun _ _ _ => Nat.cast_nonneg _
          exact hmono.measurable
        exact ((Complex.continuous_ofReal.measurable.comp (hA_m.sub measurable_id)).aestronglyMeasurable).mul
          ((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx =>
            Or.inl (by simpa using (by linarith [Set.mem_Ici.mp hx] : 0 < x))).aestronglyMeasurable measurableSet_Ici)
      refine hr.mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      have hx1 : 1 ≤ x := hx; have hx0 : 0 < x := by linarith
      unfold J; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      calc |A P x - x| * x ^ (-s - 1).re ≤ (C * x ^ ((1:ℝ)/100)) * x ^ (-s.re - 1) := by
            simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; gcongr; exact hA x hx1
        _ = C * x ^ ((1:ℝ)/100 - s.re - 1) := by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; ring
    have hx_i : IntegrableOn (fun x : ℝ => (x : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ici (1 : ℝ)) := by
      have hr := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) (by norm_num : (0:ℝ) < 1)).congr_set_ae Ioi_ae_eq_Ici.symm
      refine hr.mono' ((ContinuousOn.mul Complex.continuous_ofReal.continuousOn
        (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx =>
          Or.inl (by simpa using (by linarith [Set.mem_Ici.mp hx] : 0 < x)))).aestronglyMeasurable measurableSet_Ici) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      have hx0 : 0 < x := by linarith [Set.mem_Ici.mp hx]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
        show x * x ^ (-s - 1).re = x ^ (1:ℝ) * x ^ (-s - 1).re by rw [Real.rpow_one],
        ← Real.rpow_add hx0, Complex.sub_re, Complex.neg_re, Complex.one_re]
      exact le_of_eq (congrArg (x ^ ·) (by ring))
    exact (hJ.add hx_i).congr_fun (fun x _ => by dsimp only [Pi.add_apply]; unfold J; push_cast; ring) measurableSet_Ici
  have hx_i : IntegrableOn (fun x : ℝ => (x : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ici (1 : ℝ)) := by
    have hr := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) (by norm_num : (0:ℝ) < 1)).congr_set_ae Ioi_ae_eq_Ici.symm
    refine hr.mono' ((ContinuousOn.mul Complex.continuous_ofReal.continuousOn
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx =>
        Or.inl (by simpa using (by linarith [Set.mem_Ici.mp hx] : 0 < x)))).aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx0 : 0 < x := by linarith [Set.mem_Ici.mp hx]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      show x * x ^ (-s - 1).re = x ^ (1:ℝ) * x ^ (-s - 1).re by rw [Real.rpow_one],
      ← Real.rpow_add hx0, Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact le_of_eq (congrArg (x ^ ·) (by ring))
  refine ⟨hLS_d, ?_⟩
  unfold F
  have hsub_int : ∫ x in Set.Ici (1 : ℝ), J P s x =
      (∫ x in Set.Ici (1 : ℝ), (A P x : ℂ) * (x : ℂ) ^ (-s - 1)) -
      (∫ x in Set.Ici (1 : ℝ), (x : ℂ) * (x : ℂ) ^ (-s - 1)) := by
    rw [← integral_sub hint_A hx_i]
    exact setIntegral_congr_fun measurableSet_Ici fun x _ => by unfold J; push_cast; ring
  rw [hsub_int, ← hL_eq_int, hx_int]
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
  simp only [Z, hs1, ↓reduceIte]
  field_simp [hs0, sub_ne_zero.mpr hs1.symm, hζ_ne]; ring

lemma hSqf_mul_hPow2_eq (b : NonDepBlock) :
    hSqf (mBlk b.K) (sgnBlk b.K) b.ω * hPow2 (posABOf b) =
      (∏ m ∈ posABOf b, geoAF m) * (∏ m ∈ negQ1Of b, muAF m) := by
  unfold hSqf hPow2
  rw [Fintype.prod_sum_type]
  have hinr : (∏ p : ↥(Q1Set b.K), sqfFactor (mBlk b.K (Sum.inr p))
      (if b.ω (Sum.inr p) then sgnBlk b.K (Sum.inr p) else 0)) =
      ∏ m ∈ negQ1Of b, muAF m := by
    rw [negQ1Of]
    have h1 : (∏ p : ↥(Q1Set b.K), sqfFactor (mBlk b.K (Sum.inr p))
        (if b.ω (Sum.inr p) then sgnBlk b.K (Sum.inr p) else 0)) =
        ∏ p ∈ (Finset.univ : Finset ↥(Q1Set b.K)).filter (fun p => b.ω (Sum.inr p) = true),
          muAF p.1 := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hp2 : 2 ≤ p.1 := (Finset.mem_filter.mp p.2).2.two_le
      cases b.ω (Sum.inr p)
      · dsimp only [mBlk]; rw [ite_eq_right Bool.false_ne_true]; ext r
        rw [sqfFactor_apply (by omega)]; simp [ArithmeticFunction.one_apply]
      · simp only [↓reduceIte, mBlk, sgnBlk, sqf_neg_one_eq_mu hp2]
    rw [h1]
    have hset : (Q1Set b.K).filter (fun p => ∃ p' : ↥(Q1Set b.K), p'.1 = p ∧ b.ω (Sum.inr p') = true) =
        ((Finset.univ : Finset ↥(Q1Set b.K)).filter (fun p => b.ω (Sum.inr p) = true)).image Subtype.val := by
      ext p; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, p', heq, hω⟩; exact ⟨p', hω, heq⟩
      · rintro ⟨p', hω, rfl⟩; exact ⟨p'.2, p', rfl, hω⟩
    rw [hset, Finset.prod_image (fun _ _ _ _ h => Subtype.val_injective h)]
  have hinl : (∏ ab : ↥(QaSet b.K ×ˢ QbSet b.K), sqfFactor (mBlk b.K (Sum.inl ab))
        (if b.ω (Sum.inl ab) then sgnBlk b.K (Sum.inl ab) else 0)) *
      (∏ m ∈ posABOf b, geoAF (m ^ 2)) = ∏ m ∈ posABOf b, geoAF m := by
    have hinj : ∀ x y : ↥(QaSet b.K ×ˢ QbSet b.K), x.1.1 * x.1.2 = y.1.1 * y.1.2 → x = y :=
      fun x y heq => Subtype.ext (Prod.ext (mul_eq_of_qa_qb x.2 y.2 heq).1 (mul_eq_of_qa_qb x.2 y.2 heq).2)
    have hset : posABOf b =
        ((Finset.univ : Finset ↥(QaSet b.K ×ˢ QbSet b.K)).filter (fun ab => b.ω (Sum.inl ab) = true)).image
          (fun ab => ab.1.1 * ab.1.2) := rfl
    have h1 : (∏ ab : ↥(QaSet b.K ×ˢ QbSet b.K), sqfFactor (mBlk b.K (Sum.inl ab))
        (if b.ω (Sum.inl ab) then sgnBlk b.K (Sum.inl ab) else 0)) =
        ∏ ab ∈ (Finset.univ : Finset ↥(QaSet b.K ×ˢ QbSet b.K)).filter (fun ab => b.ω (Sum.inl ab) = true),
          sqfFactor (ab.1.1 * ab.1.2) 1 := by
      rw [Finset.prod_filter]; refine Finset.prod_congr rfl fun ab _ => ?_
      have hab2 : 2 ≤ ab.1.1 * ab.1.2 := by
        have h1' := (Finset.mem_filter.mp (Finset.mem_product.mp ab.2).1).2.one_lt
        have h2' := (Finset.mem_filter.mp (Finset.mem_product.mp ab.2).2).2.one_lt
        nlinarith
      cases b.ω (Sum.inl ab)
      · dsimp only [mBlk]; rw [ite_eq_right Bool.false_ne_true]; ext r
        rw [sqfFactor_apply (by omega)]; simp [ArithmeticFunction.one_apply]
      · simp [mBlk, sgnBlk]
    rw [h1, hset, Finset.prod_image (fun x _ y _ h => hinj x y h),
      Finset.prod_image (fun x _ y _ h => hinj x y h), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ab _ => ?_
    have hab2 : 2 ≤ ab.1.1 * ab.1.2 := by
      have h1' := (Finset.mem_filter.mp (Finset.mem_product.mp ab.2).1).2.one_lt
      have h2' := (Finset.mem_filter.mp (Finset.mem_product.mp ab.2).2).2.one_lt
      nlinarith
    exact sqf_one_mul_geo_sq hab2
  rw [hinr]; calc _ = ((∏ ab, _) * (∏ m ∈ posABOf b, geoAF (m ^ 2))) * (∏ m ∈ negQ1Of b, muAF m) := by ring
    _ = _ := by rw [hinl]

lemma hBlkOf_eq_of_disj (b : NonDepBlock) (hd : Disjoint (negQ1Of b) b.p0_s) :
    hBlkOf b = (∏ m ∈ posABOf b, geoAF m) *
      (∏ m ∈ negQ1Of b ∪ b.p0_s, muAF m) * hTail b.m_tail := by
  unfold hBlkOf
  rw [hSqf_mul_hPow2_eq b, mul_assoc, ← mul_assoc (∏ m ∈ negQ1Of b, muAF m), ← Finset.prod_union hd, ← mul_assoc]


end BH04
end
