import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvCoarseShiftLaw.M01WorldSlack
import Conjectures.Bsd.ShaAvCoarseShiftLaw.M02PvLine
import Conjectures.Bsd.ShaAvCoarseShiftLaw.M03aMetricChord
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.SecN
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M10PktWorld
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M17aAnalytic
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M17aTail
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M17bPatchProof
import Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.M04SecRam
import Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.M03TrapA
import Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.M03TrapB

/-!
Upper layer of SAV.Trap.Theory port:
- Seed/Trap/{Construction, Tests, Main}
- Public theorem `trapTheory_proof`

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.TrapMod

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo
open Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan
open Real MvPowerSeries

private lemma av_def_mono' {X : AV} {F K : Amb} (h : X.Defined F) (hFK : F ≤ K) : X.Defined K :=
  fun _ hg => h (Tr.Fixes.mono hg hFK)

/-! ## Producing prepared tuples (Seed/Trap/Construction) -/

/-- Tests with quantitative control in a cover as in `TaylorCover`. -/
def TestsExist : Prop :=
  ∀ (X : AV) [X.Standard] [X.Algebraic], ∀ ε : ℝ, 0 < ε →
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ≤ ε ∧
      ∀ (n : ℕ) (w : World) [Ultra w.v] (c : X.pts), ∃ test,
        TaylorCover w.v (meter X n 1 w) (sec X n 1) (centered X w c) test r ∧
        ∀ f : Fin (SAV.AV.g X) → X.pts → ℂ, (∀ j, f j ∈ sec X n 1) →
          (Clear test f ↔ Transverse X.toPV (n ^ 2 * 1) (fun j => geo X n 1 (f j)))

section Construction

private def mix {X : AV} {I : Type} [Fintype I] (g : I → X.pts → ℂ) (a : I → ℂ) : X.pts → ℂ :=
  ∑ i, a i • g i

private lemma mix_mem {X : AV} {I : Type} [Fintype I] {n : ℕ} (g : I → X.pts → ℂ) (a : I → ℂ)
    (hg : ∀ i, g i ∈ sec X n 1) : mix g a ∈ sec X n 1 :=
  sum_mem fun i _ => Submodule.smul_mem _ _ (hg i)

private lemma mix_cov {X : AV} {I : Type} [Fintype I] {V K : Amb} {act : AutC → X.pts → X.pts}
    (g : I → X.pts → ℂ) (a : I → ℂ) (hk : K ≤ V)
    (hg : ∀ i, Covariant act K (g i)) (ha : ∀ i, a i ∈ V) :
    Covariant act V (mix g a) := by
  intro σ hσ x
  simp [mix, Finset.sum_apply, hg _ σ (Tr.Fixes.mono hσ hk), hσ _ (ha _)]

private lemma mix_bound [MetricKit] {X : AV} [X.Standard] [X.Algebraic]
    {I : Type} [Fintype I] {w : World} [Ultra w.v] {n : ℕ}
    (g : I → X.pts → ℂ) (a : I → ℂ)
    (hg : ∀ i x, fee X n 1 w (g i) x ≤ 1) (ha : ∀ i, w.v (a i) ≤ 1) (x : X.pts) :
    fee X n 1 w (mix g a) x ≤ 1 := by
  have pos := Adelic.AV.meter_pos X n 1 w x
  rw [fee, mix, Finset.sum_apply, ← le_div_iff₀ pos]
  refine (W.v_sum w _ _ (div_nonneg zero_le_one pos.le) (fun i _ => ?_)).trans
    (by rw [W.loss_ultra, one_mul])
  rw [Pi.smul_apply, smul_eq_mul, map_mul, le_div_iff₀ pos, mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (w.v.nonneg _) pos.le) (ha i)).trans (hg i x)

private lemma adjust {X : AV} {I : Type} [Fintype I] {w : World} [Ultra w.v]
    (g : I → X.pts → ℂ) (a : I → ℂ) (i k : I) (u v : ℂ)
    (hu : w.v u < 1) (hv : w.v v < 1) :
    ∃ b, (∀ t, w.v (b t - a t) < 1) ∧ mix g a + u • g i + v • g k = mix g b := by
  classical
  refine ⟨fun t => a t + ((if i = t then u else 0) + (if k = t then v else 0)), ?_, ?_⟩
  · intro t
    rw [add_sub_cancel_left]
    split_ifs
    · exact (Ultra.na (v := w.v) u v).trans_lt (max_lt hu hv)
    · simpa using hu
    · simpa using hv
    · simp
  · simp [mix, add_smul, Finset.sum_add_distrib, ite_smul, add_assoc]

private lemma bertini [BertiniTheory] (X : AV) [X.Standard] :
    ∃ D : ℕ, ∀ {n : ℕ}, 2 ≤ n →
      ∀ {V : Amb} {p : Nat.Primes}, ResidueWide V p (n ^ D) → ∀ e : Pad p,
      ∀ {I : Type} [Fintype I] (g : I → X.pts → ℂ),
        (∀ i, g i ∈ sec X n 1) → (∀ x, ∃ i, g i x ≠ 0) →
      ∀ test, (∀ f : Fin (SAV.AV.g X) → X.pts → ℂ, (∀ j, f j ∈ sec X n 1) →
        (Clear test f ↔ Transverse X.toPV (n ^ 2 * 1) (fun j => geo X n 1 (f j)))) →
      ∃ a : Fin (SAV.AV.g X) → I → ℂ,
        (∀ j i, a j i ∈ V) ∧ (∀ j i, (World.fin e).v (a j i) ≤ 1) ∧
        Robust (World.fin e).v test g (fun j => mix g (a j)) := by
  classical
  obtain ⟨C, choose⟩ := BertiniTheory.bertini X
  refine ⟨3 * C + 1, ?_⟩
  intro n hn V p res e I _ g mem free test clear
  let w := World.fin e
  obtain ⟨t, ht, sep⟩ := res e
  let s := Finset.univ.image t
  have good : ∀ x ∈ s, x ∈ V ∧ w.v x ≤ 1 := by
    simp only [s, Finset.mem_image]
    rintro _ ⟨i, -, rfl⟩
    exact ht i
  have apart : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ w.v (x - y) := by
    simp only [s, Finset.mem_image]
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ h
    exact (sep i j (ne_of_apply_ne _ h)).ge
  have many : (n ^ 2 * 1 + 2) ^ C < s.card := by
    have inj : Function.Injective t := by
      intro i j eq
      by_contra ne
      simpa [eq] using sep i j ne
    simp only [s, Finset.card_image_of_injective _ inj, Finset.card_univ,
      Fintype.card_fin, mul_one]
    calc
      _ ≤ (n ^ 3) ^ C := Nat.pow_le_pow_left (by nlinarith) _
      _ < _ := by rw [← pow_mul]; exact pow_lt_pow_right₀ (by omega) (by omega)
  have nz x : ∃ i, geo X n 1 (g i) x ≠ 0 :=
    (free x).imp fun i h => mul_ne_zero (pow_ne_zero _ (AVX.normer_ne_zero X n x)) h
  obtain ⟨a, ha, trans⟩ := choose (fun _ => 0) (fun i => geo X n 1 (g i))
    (fun _ => Submodule.zero_mem _) (fun i => (Adelic.AV.mem_sec X).mp (mem i)) nz
    w.v (fun a b => Ultra.na (v := w.v) a b) s (fun x hx => (good x hx).2) apart many
  refine ⟨a, fun j i => (good _ (ha j i)).1, fun j i => (good _ (ha j i)).2,
    fun i k u v hu hv => ?_⟩
  choose b near eq using fun j => adjust g (a j) i k _ _ (hu j) (hv j)
  rw [funext eq]
  refine (clear _ (fun j => mix_mem g (b j) mem)).mpr ?_
  simpa only [mix, ← Adelic.AV.geoLM_apply, map_sum, map_smul, zero_add] using trans b near

private lemma mixed [MetricKit] {X : AV} [X.Standard] [X.Algebraic]
    (n : ℕ) (w : World) [Ultra w.v] (c : X.pts)
    {K : Amb} {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (hr' : r < 1) (hsmall : r ≤ (B⁻¹) ^ 2)
    {I : Type} [Fintype I] [DecidableEq I] (m : I → ℕ) (b : I → X.pts)
    (hb : ∀ i, X.toPV.Rat K (b i)) (t : I) (hm : m t = 1) (hbt : letI := X.add; b t = 0)
    (g : (I → X.ι) → X.pts → ℂ) (mem : ∀ i, g i ∈ sec X n 1)
    (seg : letI := X.add; ∀ x, Segre X.toPV (fun j => m j • (c - x) + b j) (fun i => g i x))
    (upper : ∀ i x, fee X n 1 w (g i) x ≤ 1)
    (lower : ∀ x, ∃ i, B⁻¹ ≤ fee X n 1 w (g i) x) :
    (∀ x, ∃ i, g i x ≠ 0) ∧
    Wide w.v (meter X n 1 w) (sec X n 1) (centered X w c) r g ∧
    ∀ a, (∀ i, a i ∈ K) → (∀ i, w.v (a i) ≤ 1) →
      Comparable X n w c K (r ^ 8) (mix g a) := by
  let _ := X.add
  have pos := Adelic.AV.meter_pos X n 1 w
  let row x i := g i x
  have lo x : B⁻¹ ≤ w.sup (row x) * meter X n 1 w x := by
    obtain ⟨i, hi⟩ := lower x
    exact hi.trans (mul_le_mul_of_nonneg_right (W.le_sup w (row x) i) (pos x).le)
  have hi x : w.sup (row x) * meter X n 1 w x ≤ 1 :=
    (le_div_iff₀ (pos x)).mp (W.sup_le w (div_nonneg zero_le_one (pos x).le) fun i =>
      (le_div_iff₀ (pos x)).mpr (upper i x))
  refine ⟨?_, ⟨mem, upper, ?_⟩, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := lower x
    refine ⟨i, fun h0 => ?_⟩
    rw [fee, h0, map_zero, zero_mul] at hi
    exact (inv_pos.mpr hB).not_ge hi
  · intro x y hxy _
    obtain ⟨i, j, h⟩ := Segre.wedge w (seg x) (seg y) t
    rw [hm, hbt, add_zero, add_zero, one_smul, one_smul] at h
    refine ⟨i, j, ?_⟩
    have hBinv : 0 ≤ B⁻¹ := (inv_pos.mpr hB).le
    have hmul : centered X w c x y * w.sup (row x) * w.sup (row y) *
        (meter X n 1 w x * meter X n 1 w y) ≤
        w.v (g i x * g j y - g j x * g i y) * meter X n 1 w x * meter X n 1 w y := by
      have h' := mul_le_mul_of_nonneg_right h (mul_pos (pos x) (pos y)).le
      simpa only [centered, row, mul_assoc] using h'
    calc r * centered X w c x y
        ≤ (B⁻¹) ^ 2 * centered X w c x y := mul_le_mul_of_nonneg_right hsmall hxy.le
      _ = centered X w c x y * (B⁻¹ * B⁻¹) := by ring
      _ ≤ centered X w c x y *
            ((w.sup (row x) * meter X n 1 w x) * (w.sup (row y) * meter X n 1 w y)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (lo x) (lo y) hBinv (mul_nonneg (W.sup_nonneg w _) (pos x).le)) hxy.le
      _ = centered X w c x y * w.sup (row x) * w.sup (row y) *
            (meter X n 1 w x * meter X n 1 w y) := by ring
      _ ≤ w.v (g i x * g j y - g j x * g i y) * meter X n 1 w x * meter X n 1 w y := hmul
  · intro a ha ha'
    refine ⟨I, inferInstance, inferInstance, m, b, a, hb, ha, ha', fun x => ?_⟩
    have eq : w.v (mix g a x) = w.sup (row x) * probe X w m b a (c - x) := by
      rw [mix, Finset.sum_apply]
      exact Segre.value w (seg x) _ (fun _ => frame_rep ..) (fun _ => frame_sup ..) a
    have hp0 : 0 ≤ probe X w m b a (c - x) := w.v.nonneg _
    have hfee : fee X n 1 w (mix g a) x =
        (w.sup (row x) * meter X n 1 w x) * probe X w m b a (c - x) := by
      rw [fee, eq]; ring
    rw [hfee]
    have hBinv_le1 : B⁻¹ ≤ 1 := (lo x).trans (hi x)
    have hr8_le : r ^ 8 ≤ w.sup (row x) * meter X n 1 w x := by
      have hr8 : r ^ 8 ≤ r := by
        calc r ^ 8 = r ^ 7 * r := by ring
          _ ≤ 1 * r := mul_le_mul_of_nonneg_right (pow_le_one₀ hr.le hr'.le) hr.le
          _ = r := one_mul r
      have hsq : (B⁻¹) ^ 2 ≤ B⁻¹ := by
        calc (B⁻¹) ^ 2 = B⁻¹ * B⁻¹ := sq _
          _ ≤ 1 * B⁻¹ := mul_le_mul_of_nonneg_right hBinv_le1 (inv_pos.mpr hB).le
          _ = B⁻¹ := one_mul _
      exact (hr8.trans hsmall).trans (hsq.trans (lo x))
    exact ⟨mul_le_mul_of_nonneg_right hr8_le hp0,
      (mul_le_mul_of_nonneg_right (hi x) hp0).trans (by rw [one_mul])⟩

theorem prepare [MetricKit] [SeedSmall.Theory] [BertiniTheory] (tests : TestsExist) :
    PreparedExists := by
  intro X _ _ F _ d
  let _ := X.add
  obtain ⟨B, hB, supply⟩ := SeedSmall.Theory.mixed_local X F d
  obtain ⟨r, hr, hr', small, covers⟩ := tests X (B⁻¹ ^ 2) (by positivity)
  obtain ⟨D, choose⟩ := bertini X
  refine ⟨D, r ^ 8, pow_pos hr _, pow_lt_one₀ hr.le hr' (by norm_num), ?_⟩
  intro n hn T ht V hV p res e
  let w := World.fin e
  let c := T.ctr e
  obtain ⟨m, b, g, hm, -, hb0, hb, mem, cov, seg, upper, lower⟩ := supply n hn T ht p e
  have le : F ⊔ padQ e ≤ V ⊔ ur e := sup_le_sup hV le_sup_left
  obtain ⟨free, wide, cmp⟩ := mixed n w c hB hr hr' small m b
    (fun j => Met.Rat.mono (hb j) le) 0 hm hb0 g mem seg upper lower
  obtain ⟨test, cover, clear⟩ := covers n w c
  obtain ⟨a, ha, ha', robust⟩ := choose hn res e g mem free test clear
  have hm' j := mix_mem g (a j) mem
  have hu' j := mix_bound g (a j) upper (ha' j)
  refine ⟨fun j => mix g (a j), fun j => ⟨hm' j, ?_, hu' j⟩, ?_, ?_⟩
  · exact mix_cov g (a j) (sup_le_sup_right hV _) cov
      (fun i => (show V ≤ V ⊔ padQ e from le_sup_left) (ha j i))
  · exact fun j => cmp (a j) (fun i => (show V ≤ V ⊔ ur e from le_sup_left) (ha j i)) (ha' j)
  · intro f fm near
    obtain ⟨good, sep⟩ := cover.perturb wide robust hm' hu' f fm near
    exact ⟨(clear f fm).mp good, sep⟩

end Construction

/-! ## Disc estimates for local trapping (Seed/Trap/Tests) -/

section Tests

private lemma disc_zero_lt {X : AV} {p : Params X} {w : World} {r : ℝ} (h : p.Disc w r) :
    w.sup (0 : Fin (SAV.AV.g X) → ℂ) < r := by
  simpa [W.sup_zero] using h.pos

private lemma disc_antilip_zero {X : AV} {p : Params X} {w : World} {r : ℝ}
    (h : p.Disc w r) {t : Fin (SAV.AV.g X) → ℂ} (ht : w.sup t < r) :
    letI := X.add
    w.sup t ≤ X.toPV.chord w (p.disc w t) 0 / r := by
  let _ := X.add
  simpa only [h.zero, sub_zero] using h.antilip ht (disc_zero_lt h)

private lemma disc_add_lip_zero {X : AV} [X.Standard] [X.Algebraic] {p : Params X}
    {w : World} {r : ℝ} (h : p.Disc w r) (x : X.pts) {t : Fin (SAV.AV.g X) → ℂ}
    (ht : w.sup t < r) :
    letI := X.add
    X.toPV.chord w (x + p.disc w t) x ≤ w.sup t / r := by
  let _ := X.add
  simpa only [h.zero, sub_zero, add_zero] using h.addLip x ht (disc_zero_lt h)

private lemma disc_add_antilip_zero {X : AV} [X.Standard] [X.Algebraic] {p : Params X}
    {w : World} {r : ℝ} (h : p.Disc w r) (x : X.pts) {t : Fin (SAV.AV.g X) → ℂ}
    (ht : w.sup t < r) :
    letI := X.add
    w.sup t ≤ X.toPV.chord w (x + p.disc w t) x / r := by
  let _ := X.add
  simpa only [h.zero, sub_zero, add_zero] using h.addAntilip x ht (disc_zero_lt h)

private lemma disc_shrink {X : AV} {p : Params X} {w : World} {r' r : ℝ}
    (h : p.Disc w r) (h' : 0 < r') (le : r' ≤ r) : p.Disc w r' := by
  have hinv : r⁻¹ ≤ r'⁻¹ := by
    have := one_div_le_one_div_of_le h' le
    simpa only [one_div] using this
  have hgauss : ∀ {F : MvPowerSeries (Fin (SAV.AV.g X)) ℂ} {a b : ℝ}, a ≤ b →
      WorldA.Gauss w (fun _ => r) F a → WorldA.Gauss w (fun _ => r') F b :=
    fun hab hF =>
      ⟨fun x hx => hF.converges x (fun i => lt_of_lt_of_le (hx i) le),
       fun x hx => (hF.bound x (fun i => lt_of_lt_of_le (hx i) le)).trans hab⟩
  have hana : ∀ {f : (Fin (SAV.AV.g X) → ℂ) → ℂ}, WorldA.Analytic w (fun _ => r) f →
      WorldA.Analytic w (fun _ => r') f :=
    fun hf u hu => hf u (fun i => lt_of_lt_of_le (hu i) le)
  have weaker {u : Fin (SAV.AV.g X) → ℂ} {d : ℝ} (hd : d ≤ w.sup u / r) :
      d ≤ w.sup u / r' :=
    hd.trans (div_le_div_of_nonneg_left (W.sup_nonneg w u) h' le)
  have weaker' {u : Fin (SAV.AV.g X) → ℂ} {d : ℝ} (hd0 : 0 ≤ d) (hd : w.sup u ≤ d / r) :
      w.sup u ≤ d / r' :=
    hd.trans (div_le_div_of_nonneg_left hd0 h' le)
  refine
    { pos := h'
      le := le.trans h.le
      mat a j := (h.mat a j).trans hinv
      zero := h.zero
      reg ht := h.reg (ht.trans_le le)
      eval ht := h.eval (ht.trans_le le)
      lip hs ht := weaker (h.lip (hs.trans_le le) (ht.trans_le le))
      antilip hs ht := weaker' (PVX.chord_nonneg ..)
        (h.antilip (hs.trans_le le) (ht.trans_le le))
      surj := ?_
      analytic j := hana (h.analytic j)
      aff_bound ht j := (h.aff_bound (ht.trans_le le) j).trans hinv
      seriesAt ht j := h.seriesAt (ht.trans_le le) j
      gauss j := hgauss hinv (h.gauss j)
      act hg hp hw _ ht := h.act hg hp hw (ht.trans_le le)
      addLip x _ _ hs ht := weaker (h.addLip x (hs.trans_le le) (ht.trans_le le))
      addAntilip x _ _ hs ht := weaker' (PVX.chord_nonneg ..)
        (h.addAntilip x (hs.trans_le le) (ht.trans_le le))
      addSurj := ?_
      addNe hi _ ht := h.addNe hi (ht.trans_le le)
      addPeak hi _ ht := h.addPeak hi (ht.trans_le le)
      addAnalytic hi j := hana (h.addAnalytic hi j)
      addSeriesAtEval hi _ ht j := h.addSeriesAtEval hi (ht.trans_le le) j
      addGaussEval hi j := hgauss le_rfl (h.addGaussEval hi j)
      addFormAnalytic hi _ _ hf := hana (h.addFormAnalytic hi hf)
      addFormSeriesAtEval hi _ _ hf _ ht := h.addFormSeriesAtEval hi hf (ht.trans_le le) }
  · intro x hx
    let _ := X.add
    obtain ⟨t, ht, rfl⟩ := h.surj (x := x) (hx.trans_le (pow_le_pow_left₀ h'.le le 2))
    refine ⟨t, ?_, rfl⟩
    calc w.sup t ≤ X.toPV.chord w (p.disc w t) 0 / r := disc_antilip_zero h ht
      _ < r' ^ 2 / r := div_lt_div_of_pos_right hx (h'.trans_le le)
      _ ≤ r' ^ 2 / r' := div_le_div_of_nonneg_left (sq_nonneg r') h' le
      _ = r' := by field_simp
  · intro _ _ x y hy
    let _ := X.add
    obtain ⟨t, ht, rfl⟩ := h.addSurj (x := x) (y := y)
      (hy.trans_le (pow_le_pow_left₀ h'.le le 2))
    refine ⟨t, ?_, rfl⟩
    calc w.sup t ≤ X.toPV.chord w (x + p.disc w t) x / r := disc_add_antilip_zero h x ht
      _ < r' ^ 2 / r := div_lt_div_of_pos_right hy (h'.trans_le le)
      _ ≤ r' ^ 2 / r' := div_le_div_of_nonneg_left (sq_nonneg r') h' le
      _ = r' := by field_simp

private structure Chart {X : AV} (p : Params X) (w : World) (r : ℝ) : Prop where
  pos : 0 < r
  small : r < 1
  larger : ∃ ρ, p.Disc w ρ ∧ r * X.slack.toFun w ≤ ρ

private lemma Chart.disc {X : AV} {p : Params X} {w : World} {r : ℝ} (h : Chart p w r) :
    p.Disc w r := by
  obtain ⟨ρ, hd, le⟩ := h.larger
  exact disc_shrink hd h.pos ((le_mul_of_one_le_right h.pos.le (Sl.one_le X.slack w)).trans le)

private lemma Chart.near {X : AV} [X.Standard] [X.Algebraic] {p : Params X} {w : World} {r : ℝ}
    (h : Chart p w r) (x : X.pts) {z : Fin (SAV.AV.g X) → ℂ} (hz : w.sup z < r) :
    letI := X.add
    X.toPV.chord w (x + p.disc w z) x < (X.slack.toFun w)⁻¹ := by
  let _ := X.add
  obtain ⟨ρ, hd, le⟩ := h.larger
  have hρ : 0 < ρ := hd.pos
  have hz' : w.sup z < ρ :=
    hz.trans_le ((le_mul_of_one_le_right h.pos.le (Sl.one_le X.slack w)).trans le)
  calc X.toPV.chord w (x + p.disc w z) x
      ≤ w.sup z / ρ := disc_add_lip_zero hd x hz'
    _ < r / ρ := div_lt_div_of_pos_right hz hρ
    _ ≤ (X.slack.toFun w)⁻¹ := by
        rw [div_le_iff₀ hρ, inv_mul_eq_div, le_div_iff₀ (Sl.pos X.slack w)]
        exact le

private lemma chart_compare [MetricKit] {X : AV} [X.Standard] [X.Algebraic]
    {w : World} (c x y : X.pts) :
    centered X w c x y ≤ X.slack.toFun w * X.toPV.chord w y x ∧
    X.toPV.chord w y x ≤ X.slack.toFun w * centered X w c x y := by
  let _ := X.add
  have e : c - x - (c - y) = y - x := by abel
  exact ⟨Met.chord_of_sub_eq X w e, Met.chord_of_sub_eq X w e.symm⟩

private lemma Chart.dist [MetricKit] {X : AV} [X.Standard] [X.Algebraic] {p : Params X}
    {w : World} {r : ℝ} (h : Chart p w r) (c x : X.pts) {z : Fin (SAV.AV.g X) → ℂ}
    (hz : w.sup z < r) :
    letI := X.add
    w.sup z * r ≤ centered X w c x (x + p.disc w z) ∧
    centered X w c x (x + p.disc w z) * r ≤ w.sup z := by
  let _ := X.add
  obtain ⟨ρ, hd, le⟩ := h.larger
  have hρ : 0 < ρ := hd.pos
  have hS : 0 < X.slack.toFun w := Sl.pos X.slack w
  have hz' : w.sup z < ρ :=
    hz.trans_le ((le_mul_of_one_le_right h.pos.le (Sl.one_le X.slack w)).trans le)
  have hcmp := chart_compare (w := w) c x (x + p.disc w z)
  have hlip := disc_add_lip_zero hd x hz'
  have hanti := disc_add_antilip_zero hd x hz'
  constructor
  · have h1 : w.sup z * ρ ≤ X.slack.toFun w * centered X w c x (x + p.disc w z) :=
      ((le_div_iff₀ hρ).mp hanti).trans hcmp.2
    have h2 : w.sup z * r * X.slack.toFun w ≤ X.slack.toFun w * centered X w c x (x + p.disc w z) :=
      calc w.sup z * r * X.slack.toFun w = w.sup z * (r * X.slack.toFun w) := by ring
        _ ≤ w.sup z * ρ := mul_le_mul_of_nonneg_left le (W.sup_nonneg w z)
        _ ≤ X.slack.toFun w * centered X w c x (x + p.disc w z) := h1
    exact le_of_mul_le_mul_right (by linarith) hS
  · calc centered X w c x (x + p.disc w z) * r
        ≤ (X.slack.toFun w * X.toPV.chord w (x + p.disc w z) x) * r :=
          mul_le_mul_of_nonneg_right hcmp.1 h.pos.le
      _ ≤ (X.slack.toFun w * (w.sup z / ρ)) * r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlip hS.le) h.pos.le
      _ = w.sup z * (r * X.slack.toFun w / ρ) := by ring
      _ ≤ w.sup z * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hρ).mpr le) (W.sup_nonneg w z)
      _ = w.sup z := mul_one _

private lemma Chart.cover [MetricKit] {X : AV} [X.Standard] [X.Algebraic] {p : Params X}
    {w : World} {r : ℝ} (h : Chart p w r) {c x y : X.pts}
    (hy : centered X w c x y < r ^ 2) :
    letI := X.add
    ∃ z, w.sup z < r ∧ x + p.disc w z = y := by
  let _ := X.add
  obtain ⟨ρ, hd, le⟩ := h.larger
  have hρ : 0 < ρ := hd.pos
  have hS : 0 < X.slack.toFun w := Sl.pos X.slack w
  have hS1 : 1 ≤ X.slack.toFun w := Sl.one_le X.slack w
  have d := chart_compare (w := w) c x y
  have hyx : X.toPV.chord w y x < ρ ^ 2 := by
    calc X.toPV.chord w y x
        ≤ X.slack.toFun w * centered X w c x y := d.2
      _ < X.slack.toFun w * r ^ 2 := mul_lt_mul_of_pos_left hy hS
      _ = (r * X.slack.toFun w) * r := by ring
      _ ≤ ρ * (r * X.slack.toFun w) :=
          mul_le_mul le (le_mul_of_one_le_right h.pos.le hS1) h.pos.le hρ.le
      _ ≤ ρ * ρ := mul_le_mul_of_nonneg_left le hρ.le
      _ = ρ ^ 2 := (sq ρ).symm
  obtain ⟨z, hz, rfl⟩ := hd.addSurj (x := x) (y := y) hyx
  refine ⟨z, ?_, rfl⟩
  calc w.sup z ≤ X.toPV.chord w (x + p.disc w z) x / ρ := disc_add_antilip_zero hd x hz
    _ ≤ (X.slack.toFun w * centered X w c x (x + p.disc w z)) / ρ :=
        div_le_div_of_nonneg_right d.2 hρ.le
    _ < (X.slack.toFun w * r ^ 2) / ρ :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hy hS) hρ
    _ = (r * X.slack.toFun w / ρ) * r := by ring
    _ ≤ 1 * r := mul_le_mul_of_nonneg_right ((div_le_one hρ).mpr le) h.pos.le
    _ = r := one_mul r

/-- Conversion to an affine frame. -/
private def affNorm (X : AV) (n : ℕ) (i : X.ι) (y : X.pts) : ℂ :=
  X.normer n y ^ 1 / X.coord y i ^ (n ^ 2 * 1)

private lemma affNorm_norm [MetricKit] {X : AV} [X.Standard] [X.Algebraic]
    {w : World} {x : X.pts} {i : X.ι} (n : ℕ) (hi : X.toPV.Peak w x i) :
    w.v (affNorm X n i x) * (X.weight w x * X.toPV.size w x) ^ (n ^ 2) = meter X n 1 w x := by
  let _ := X.add
  have hs := (PVX.size_pos X.toPV w x).ne'
  rw [affNorm, pow_one, mul_one, meter, pow_one, map_div₀, map_pow, hi, mul_pow]
  calc w.v (X.normer n x) / X.toPV.size w x ^ (n ^ 2) *
          (X.weight w x ^ (n ^ 2) * X.toPV.size w x ^ (n ^ 2))
      = w.v (X.normer n x) * X.weight w x ^ (n ^ 2) := by
          field_simp [pow_ne_zero (n ^ 2) hs]
    _ = X.weight w (n • x) := Met.weight_normer_nat X w n x

private lemma affNorm_ne [MetricKit] {X : AV} [X.Standard] [X.Algebraic]
    {w : World} {x : X.pts} {i : X.ι} (n : ℕ) (hi : X.toPV.Peak w x i) :
    affNorm X n i x ≠ 0 := by
  have h := affNorm_norm n hi
  intro h0
  rw [h0, map_zero, zero_mul] at h
  exact (Adelic.AV.meter_pos X n 1 w x).ne h

private lemma Chart.ratio [MetricKit] {X : AV} [X.Standard] [X.Algebraic]
    {p : Params X} {w : World} [Ultra w.v] {r : ℝ} (h : Chart p w r)
    {x : X.pts} {i : X.ι} (n : ℕ) (hi : X.toPV.Peak w x i)
    {z : Fin (SAV.AV.g X) → ℂ} (hz : w.sup z < r) :
    letI := X.add
    w.v (affNorm X n i (x + p.disc w z) / affNorm X n i x) * meter X n 1 w x =
      meter X n 1 w (x + p.disc w z) := by
  let _ := X.add
  rw [← affNorm_norm n hi, ← affNorm_norm n (h.disc.addPeak hi hz),
    Met.weight_const X w (h.near x hz), map_div₀, ← mul_assoc, div_mul_cancel₀]
  exact (w.v.pos (affNorm_ne n hi)).ne'

private lemma direction (w : World) {ι : Type} [Finite ι] {z : ι → ℂ} (hz : z ≠ 0) :
    ∃ v t, w.sup v = 1 ∧ t ≠ (0 : ℂ) ∧ z = t • v := by
  obtain ⟨i, _⟩ := Function.ne_iff.mp hz
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := W.exists_eq_sup w z
  have h := (W.sup_pos w).mpr hz
  have ne := w.v.pos_iff.mp (hj.symm ▸ h)
  refine ⟨(z j)⁻¹ • z, z j, ?_, ne, (smul_inv_smul₀ ne _).symm⟩
  rw [W.sup_smul, map_inv₀, hj, inv_mul_cancel₀ h.ne']

private lemma jet_hasSeries_disc [NNData] {X : AV} [X.Standard] [X.Algebraic]
    {w : World} {r : ℝ} {z : X.pts} {i : X.ι} {L : ℕ} {f : X.pts → ℂ}
    (hd : (avParam X).Disc w r) (hi : X.toPV.Peak w z i) (hf : f ∈ X.toPV.forms L) :
    WorldA.HasSeries w (fun _ => r)
      (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.MarkH.localFn X w z i L f)
      (markJet X z i L f) := by
  let _ := X.add
  have h := hd.addFormSeriesAtEval hi hf (t := 0) (disc_zero_lt hd)
  simp only [WorldA.seriesAt, zero_add, hd.zero] at h
  change WorldA.HasSeries w (fun _ => r)
    (fun t => f (z + (avParam X).disc w t) / X.coord (z + (avParam X).disc w t) i ^ L)
    (((avParam X).arc 0).eval (fun y => f (z + y) / X.coord (z + y) i ^ L))
  rw [← h]
  exact Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PatchA.analytic_hasSeries
    (hd.addFormAnalytic hi hf)

private lemma hasSeries_constantCoeff {w : World} {ι : Type*} {r : ι → ℝ}
    {f : (ι → ℂ) → ℂ} {F : MvPowerSeries ι ℂ}
    (hs : WorldA.HasSeries w r f F) (hr : ∀ i, 0 < r i) :
    constantCoeff F = f 0 := by
  classical
  have h0 : WorldA.Sums w F 0 (f 0) := hs 0 fun i => by simpa using hr i
  have hzero : w.v (constantCoeff F - f 0) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨s, hs'⟩ := h0 ε hε
    have ht := hs' (insert 0 s) (Finset.subset_insert 0 s)
    have hsum : (∑ d ∈ insert 0 s, coeff d F * d.prod fun i n => (0 : ℂ) ^ n) = constantCoeff F := by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_insert_self 0 s)]
      · simp
      · intro d _ hd0
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd0
        have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
        have hprod : (d.prod fun j n => (0 : ℂ) ^ n) = 0 :=
          Finset.prod_eq_zero hi (zero_pow hdi)
        rw [hprod, mul_zero]
    simp only [Pi.zero_apply] at ht
    rw [hsum] at ht
    simpa using ht
  exact sub_eq_zero.mp (w.v.eq_zero.mp (le_antisymm hzero (w.v.nonneg _)))

private lemma sums_ultra_linear_aux [NNData] {w : World} [Ultra w.v] {ι : Type*} [Fintype ι]
    {F : MvPowerSeries ι ℂ} {z : ι → ℂ} {y : ℂ} (hs : WorldA.Sums w F z y)
    {r B a : ℝ} (hF : Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PatchA.CoeffBound w (fun _ => r) F B)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hz : ∀ j, w.v (z j) ≤ a * r) :
    w.v (y - (constantCoeff F + Conjectures.Bsd.ShaAvApproxP257S2GeomMark.MarkH.slope z F)) ≤
      B * a ^ 2 := by
  classical
  let t := Finset.univ.image (fun i : ι => Finsupp.single i (1 : ℕ))
  have ht : ∀ d : ι →₀ ℕ, d.degree < 2 → d ∈ insert 0 t := by
    intro d hd
    rw [Finset.mem_insert]
    rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with e | e
    · exact .inl ((Finsupp.degree_eq_zero_iff d).mp e)
    · right
      have : d ∈ Set.range (fun i => Finsupp.single i 1) := by
        rw [Finsupp.range_single_one]; exact e
      simpa [t, Set.mem_range] using this
  have hh := Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PatchA.sums_ultra_tail hs hF ha ha1 hz ht
  rw [Finset.sum_insert (by simp [t]),
      Finset.sum_image (Finsupp.single_left_injective one_ne_zero).injOn] at hh
  rw [Conjectures.Bsd.ShaAvApproxP257S2GeomMark.MarkH.slope_apply]
  simpa [Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PatchA.monVal, mul_comm] using hh

/-- Jet in affine frame normalized at x. -/
private def series [NNData] (X : AV) (n : ℕ) (x : X.pts) (i : X.ι) (f : X.pts → ℂ) :
    MvPowerSeries (Fin (SAV.AV.g X)) ℂ :=
  (affNorm X n i x)⁻¹ • markJet X x i (n ^ 2 * 1) (geo X n 1 f)

private def TestsSlope [NNData] (X : AV) (n : ℕ) (x : X.pts) (i : X.ι)
    (v : Fin (SAV.AV.g X) → ℂ) (L : (X.pts → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ f ∈ sec X n 1, L f =
    Conjectures.Bsd.ShaAvApproxP257S2GeomMark.MarkH.slope v (series X n x i f)

/-- Directional derivative extended linearly from sections. -/
private def testSet [NNData] (X : AV) (n : ℕ) (w : World) (x : X.pts) :
    Set ((X.pts → ℂ) →ₗ[ℂ] ℂ) :=
  {L | ∃ i v, X.toPV.Peak w x i ∧ w.sup v = 1 ∧ TestsSlope X n x i v L}

private lemma testsSlope [NNData] {X : AV} {w : World} {x : X.pts} {i : X.ι}
    (n : ℕ) (hi : X.toPV.Peak w x i) (v : Fin (SAV.AV.g X) → ℂ) :
    ∃ L, TestsSlope X n x i v L := by
  let geoR : sec X n 1 →ₗ[ℂ] X.toPV.forms (n ^ 2 * 1) :=
    (geoLM X n 1).restrict fun _ => id
  let op := (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.MarkH.slope v).comp
    ((affNorm X n i x)⁻¹ •
      ((Conjectures.Bsd.ShaAvApproxP257S2GeomMark.MarkH.jetLM (PVX.peak_ne hi) _).comp geoR))
  obtain ⟨L, h⟩ := op.exists_extend
  exact ⟨L, fun f hf => LinearMap.congr_fun h ⟨f, hf⟩⟩

private lemma Chart.hasSeries [NNData] {X : AV} [X.Standard] [X.Algebraic]
    {w : World} {r : ℝ} (h : Chart (avParam X) w r)
    {x : X.pts} {i : X.ι} {n : ℕ} {f : X.pts → ℂ}
    (hi : X.toPV.Peak w x i) (hf : f ∈ sec X n 1) :
    letI := X.add
    WorldA.HasSeries w (fun _ => r)
      (fun z => let y := x + (avParam X).disc w z; (affNorm X n i y / affNorm X n i x) * f y)
      (series X n x i f) := by
  let _ := X.add
  rw [series, ← Conjectures.Bsd.ShaAvApproxP257S2GeomMark.MarkH.jet_smul (PVX.peak_ne hi) _
    ((Adelic.AV.mem_sec X).mp hf)]
  have hs := jet_hasSeries_disc h.disc hi
    (Submodule.smul_mem _ (affNorm X n i x)⁻¹ ((Adelic.AV.mem_sec X).mp hf))
  intro z hz
  have h' := hs z hz
  have heq :
      Conjectures.Bsd.ShaAvApproxP257S2GeomMark.MarkH.localFn X w x i (n ^ 2 * 1)
        ((affNorm X n i x)⁻¹ • geo X n 1 f) z =
      (affNorm X n i (x + (avParam X).disc w z) / affNorm X n i x) *
        f (x + (avParam X).disc w z) := by
    simp only [Conjectures.Bsd.ShaAvApproxP257S2GeomMark.MarkH.localFn,
      Pi.smul_apply, smul_eq_mul, affNorm, geo]
    ring
  rwa [heq] at h'

private lemma Chart.gauss [NNData] [MetricKit] {X : AV} [X.Standard] [X.Algebraic]
    {w : World} [Ultra w.v] {r B : ℝ} (h : Chart (avParam X) w r)
    {x : X.pts} {i : X.ι} {n : ℕ} {f : X.pts → ℂ}
    (hi : X.toPV.Peak w x i) (hf : f ∈ sec X n 1) (hb : ∀ x, fee X n 1 w f x ≤ B) :
    WorldA.Gauss w (fun _ => r) (series X n x i f) (B / meter X n 1 w x) := by
  let _ := X.add
  refine Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PatchA.hasSeries_gauss
    (h.hasSeries hi hf) fun z hz => ?_
  rw [le_div_iff₀ (Adelic.AV.meter_pos X n 1 w x), map_mul, mul_right_comm,
    h.ratio n hi (W.sup_lt w h.pos hz), mul_comm]
  exact hb _

private lemma Chart.slope_bound [NNData] [MetricKit] {X : AV} [X.Standard] [X.Algebraic]
    {w : World} [Ultra w.v] {r B : ℝ} (h : Chart (avParam X) w r)
    {x : X.pts} {i : X.ι} {n : ℕ} {f : X.pts → ℂ}
    (hi : X.toPV.Peak w x i) (hf : f ∈ sec X n 1)
    (hB : 0 < B) (hb : ∀ x, fee X n 1 w f x ≤ B)
    {v : Fin (SAV.AV.g X) → ℂ} (hv : w.sup v = 1) :
    w.v (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.MarkH.slope v (series X n x i f)) *
      meter X n 1 w x ≤ B / r := by
  have pos := Adelic.AV.meter_pos X n 1 w x
  rw [Conjectures.Bsd.ShaAvApproxP257S2GeomMark.MarkH.slope_apply, ← le_div_iff₀ pos]
  have bound := div_nonneg (div_pos hB h.pos).le pos.le
  refine (W.v_sum w _ _ bound (fun j _ => ?_)).trans (by rw [W.loss_ultra, one_mul])
  have coeff := Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PatchA.gauss_coeff_uniform
    (h.gauss hi hf hb) h.pos (Finsupp.single j 1)
  rw [Finsupp.degree_single, pow_one] at coeff
  rw [map_mul]
  have hvj : w.v (v j) ≤ 1 := (W.le_sup w v j).trans hv.le
  calc w.v (v j) * w.v (MvPowerSeries.coeff (Finsupp.single j 1) (series X n x i f))
      ≤ 1 * w.v (MvPowerSeries.coeff (Finsupp.single j 1) (series X n x i f)) :=
        mul_le_mul_of_nonneg_right hvj (w.v.nonneg _)
    _ = w.v (MvPowerSeries.coeff (Finsupp.single j 1) (series X n x i f)) := one_mul _
    _ ≤ (B / meter X n 1 w x) / r := (le_div_iff₀ h.pos).mpr coeff
    _ = B / r / meter X n 1 w x := by rw [div_right_comm]

private lemma Chart.error [NNData] [MetricKit] {X : AV} [X.Standard] [X.Algebraic]
    {w : World} [Ultra w.v] {r : ℝ} (h : Chart (avParam X) w r)
    {x : X.pts} {i : X.ι} {n : ℕ} {f : X.pts → ℂ}
    (hi : X.toPV.Peak w x i) (hf : f ∈ sec X n 1)
    (hb : ∀ x, fee X n 1 w f x ≤ 1) {z : Fin (SAV.AV.g X) → ℂ} (hz : w.sup z < r) :
    letI := X.add
    let y := x + (avParam X).disc w z
    w.v (affNorm X n i y / affNorm X n i x * f y - f x -
      Conjectures.Bsd.ShaAvApproxP257S2GeomMark.MarkH.slope z (series X n x i f)) *
      meter X n 1 w x ≤ (w.sup z / r) ^ 2 := by
  let _ := X.add
  have hs := h.hasSeries hi hf
  have const := hasSeries_constantCoeff hs (fun _ => h.pos)
  simp only [h.disc.zero, add_zero, div_self (affNorm_ne n hi), one_mul] at const
  have coeff := Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PatchA.gauss_coeffBound
    (h.gauss hi hf hb) (fun _ => h.pos)
  have err := sums_ultra_linear_aux (hs z (fun j => (W.le_sup w z j).trans_lt hz)) coeff
    (div_nonneg (W.sup_nonneg w z) h.pos.le) ((div_le_one h.pos).mpr hz.le)
    (fun j => by rw [div_mul_cancel₀ _ h.pos.ne']; exact W.le_sup w z j)
  rw [const, ← sub_sub] at err
  intro y
  have pos := Adelic.AV.meter_pos X n 1 w x
  rw [← le_div_iff₀ pos, div_eq_inv_mul _ (meter ..), ← one_div]
  simpa only [y, mul_comm] using err

private lemma Chart.step [NNData] [MetricKit] {X : AV} [X.Standard] [X.Algebraic]
    {w : World} [Ultra w.v] {r : ℝ} (h : Chart (avParam X) w r)
    (c : X.pts) {x : X.pts} {i : X.ι} {n : ℕ} (hi : X.toPV.Peak w x i)
    {v : Fin (SAV.AV.g X) → ℂ} (hv : w.sup v = 1) {L} (hL : TestsSlope X n x i v L)
    {t : ℂ} (ht : w.sup (t • v) < r) :
    letI := X.add
    ∃ a, Step w.v (meter X n 1 w) (sec X n 1) (centered X w c) r x L
      (x + (avParam X).disc w (t • v)) t a := by
  let _ := X.add
  have size : w.sup (t • v) = w.v t := by rw [W.sup_smul, hv, mul_one]
  have dist := h.dist c x ht
  rw [size] at dist
  refine ⟨_, dist.1, dist.2, h.ratio n hi ht, fun f hf hb => ?_⟩
  rw [hL f hf, ← Conjectures.Bsd.ShaAvApproxP257S2GeomMark.MarkH.slope_smul, ← size]
  exact h.error hi hf hb ht

private lemma Chart.taylor [NNData] [MetricKit] {X : AV} [X.Standard] [X.Algebraic]
    {w : World} [Ultra w.v] {r : ℝ} (h : Chart (avParam X) w r) (c : X.pts) (n : ℕ) :
    TaylorCover w.v (meter X n 1 w) (sec X n 1) (centered X w c) (testSet X n w) r where
  pos := h.pos
  small := h.small
  weight_pos := Adelic.AV.meter_pos X n 1 w
  first := by
    rintro x L ⟨i, v, hi, hv, hL⟩ f hf B hB hb
    rw [hL f hf]
    exact h.slope_bound hi hf hB hb hv
  trial := by
    rintro x L ⟨i, v, hi, hv, hL⟩
    have hr4 : 0 < r ^ 4 := pow_pos h.pos 4
    obtain ⟨t, hhalf, small⟩ := Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktWorld.exists_between w
      (half_pos hr4) (half_lt_self hr4)
    have pos : 0 < w.v t := (half_pos hr4).trans hhalf
    have ht : w.sup (t • v) < r := by
      rw [W.sup_smul, hv, mul_one]
      have h41 : r ^ 4 ≤ r := by
        calc r ^ 4 = r ^ 3 * r := by ring
          _ ≤ 1 * r := mul_le_mul_of_nonneg_right (pow_le_one₀ h.pos.le h.small.le) h.pos.le
          _ = r := one_mul r
      exact small.trans_le h41
    obtain ⟨a, ha⟩ := h.step c hi hv hL ht
    exact ⟨_, t, a, pos, small, ha⟩
  cover := by
    let _ := X.add
    intro x y pos near
    obtain ⟨z, hz, rfl⟩ := h.cover near
    obtain ⟨v, t, hv, -, rfl⟩ := direction w (show z ≠ 0 by
      rintro rfl
      rw [h.disc.zero, add_zero, centered, PVX.chord_self] at pos
      exact lt_irrefl _ pos)
    obtain ⟨i, hi⟩ := PVX.exists_peak X.toPV w x
    obtain ⟨L, hL⟩ := testsSlope n hi v
    exact ⟨L, ⟨i, v, hi, hv, hL⟩, t, h.step c hi hv hL hz⟩

private lemma clear_iff [NNData] [MetricKit] [SmoothKit] {X : AV} [X.Standard] [X.Algebraic]
    {n : ℕ} (w : World) (f : Fin (SAV.AV.g X) → X.pts → ℂ) (hf : ∀ j, f j ∈ sec X n 1) :
    Clear (testSet X n w) f ↔ Transverse X.toPV (n ^ 2 * 1) (fun j => geo X n 1 (f j)) := by
  let F j := geo X n 1 (f j)
  have form j : F j ∈ X.toPV.forms (n ^ 2 * 1) := (Adelic.AV.mem_sec X).mp (hf j)
  have zero x : x ∈ zeros F ↔ ∀ j, f j x = 0 := by
    simp only [zeros, Set.mem_ofPred_eq, F, SecRam.geo_eq_zero]
  have eq {x i v L} (hi : X.toPV.Peak w x i) (hL : TestsSlope X n x i v L) (j) :
      L (f j) = 0 ↔
        Conjectures.Bsd.ShaAvApproxP257S2GeomMark.MarkH.slope v
          (markJet X x i (n ^ 2 * 1) (F j)) = 0 := by
    rw [hL _ (hf j), series, map_smul, smul_eq_zero_iff_right (inv_ne_zero (affNorm_ne n hi))]
  constructor
  · intro clear x hx
    obtain ⟨i, hi⟩ := PVX.exists_peak X.toPV w x
    refine (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.MarkH.jet_transverse_iff
      form (PVX.peak_ne hi) hx).mpr ?_
    intro h vanish
    by_contra ne
    obtain ⟨v, t, hv, ht, rfl⟩ := direction w ne
    obtain ⟨L, hL⟩ := testsSlope n hi v
    refine clear x L ⟨i, v, hi, hv, hL⟩ ((zero x).mp hx) (fun j => (eq hi hL j).mpr ?_)
    simpa [Conjectures.Bsd.ShaAvApproxP257S2GeomMark.MarkH.slope_smul, ht] using vanish j
  · rintro trans x L ⟨i, v, hi, hv, hL⟩ h0 vanish
    have hx := (zero x).mpr h0
    have bad := (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.MarkH.jet_transverse_iff
      form (PVX.peak_ne hi) hx).mp (trans x hx) v
      (fun j => (eq hi hL j).mp (vanish j))
    simp [bad, W.sup_zero] at hv

theorem tests [NNData] [NNTheory] [MetricKit] [SmoothKit] [DiscKit] : TestsExist := by
  intro X _ _ ε pos
  obtain ⟨F, _, d⟩ := SAV.AV.Algebraic.exists_defined (X := X)
  have hp : (avParam X).Defined alg := NNTheory.param_defined X (av_def_mono' d (Tr.le_alg F))
  obtain ⟨B1, hB1pos, hB1⟩ := SecRam.slack_exists_bound (avParam X).discSlack
  obtain ⟨B2, hB2pos, hB2⟩ := SecRam.slack_exists_bound X.slack
  obtain ⟨r, hr, lt⟩ := exists_between (lt_min (lt_min pos one_pos)
    (div_pos (inv_pos.mpr hB1pos) hB2pos))
  obtain ⟨⟨hε, h1⟩, small⟩ := (by simpa only [lt_min_iff] using lt)
  refine ⟨r, hr, h1, hε.le, fun n w _ c => ?_⟩
  have hle : r * X.slack.toFun w ≤ ((avParam X).discSlack.toFun w)⁻¹ := by
    have hmul : r * X.slack.toFun w ≤ B1⁻¹ :=
      calc r * X.slack.toFun w ≤ r * B2 := mul_le_mul_of_nonneg_left (hB2 w) hr.le
        _ ≤ B1⁻¹ := ((lt_div_iff₀ hB2pos).mp small).le
    have hinv : B1⁻¹ ≤ ((avParam X).discSlack.toFun w)⁻¹ :=
      inv_anti₀ (Sl.pos (avParam X).discSlack w) (hB1 w)
    exact hmul.trans hinv
  have chart : Chart (avParam X) w r := ⟨hr, h1, _, DiscKit.global_disc hp w, hle⟩
  exact ⟨_, chart.taylor c n, clear_iff w⟩

end Tests

/-! ## Main theorem (Seed/Trap/Main) -/

theorem trapTheory_proof
    [Conjectures.Bsd.ShaAvApproxBaseV1.NNData]
    [Conjectures.Bsd.ShaAvApproxBaseV1.NNTheory]
    [Conjectures.Bsd.ShaAvCoarseV1.SAV.MetricKit]
    [Conjectures.Bsd.ShaAvApproxBaseV1.SmoothKit]
    [Conjectures.Bsd.ShaAvApproxBaseV1.DiscKit]
    [Conjectures.Bsd.ShaAvApproxBaseV1.Pads]
    [Conjectures.Bsd.ShaAvApproxBaseV1.BertiniTheory]
    [Conjectures.Bsd.ShaAvApproxBaseV1.SeedSmall.Theory] :
    Conjectures.Bsd.ShaAvApproxBaseV1.Trap.Theory :=
  of_prepared (prepare tests)

end Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.TrapMod
