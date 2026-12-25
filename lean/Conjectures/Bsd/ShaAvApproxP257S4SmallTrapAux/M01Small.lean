import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvCoarseShiftLaw
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met2
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.SecN
import Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.M03AdelicAux
import Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.M04SecRam
import Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.M06Span

/-!
SPDX-License-Identifier: Apache-2.0
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2

Port of OAI/NumberTheory/ShaAV/Seed/Small/{API,FourthPower,Ordinary,Descent,
MixedFormula,MixedLine,Mixed,Proof}.lean supplying SeedSmall.Theory for
BlockS4SmallTrapAux.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.SmallMod

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo
open Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan
open Real Module Filter

/-! ## Private line-bundle and section pullback helpers (StandardLine, SecLine, ShiftProof) -/

section LineHelpers

private lemma line_prod_mem {X : SAV.PV} {ι : Type*} (s : Finset ι)
    (L : ι → PVX.Line X) (f : ι → X.pts → ℂ)
    (h : ∀ i ∈ s, f i ∈ PVX.Line.Γ (L i)) :
    (∏ i ∈ s, f i) ∈ PVX.Line.Γ (∏ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact fun x => PVX.Line.RegAt.one X x
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact PVX.Line.mul_mem (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma line_unit_map_iff {X : SAV.PV} {L M : PVX.Line X} {f g : X.pts → ℂ}
    (hf : PVX.Line.Unit (L / M) f) : f * g ∈ PVX.Line.Γ L ↔ g ∈ PVX.Line.Γ M := by
  refine ⟨fun h => ?_, fun h => hf.map h⟩
  have hi : PVX.Line.Unit (M / L) f⁻¹ := by
    rw [← inv_div]
    exact hf.inv
  have hm := hi.map h
  convert hm using 1
  funext x
  simp [inv_mul_cancel_left₀ (hf.ne x)]

private def normerLine (X : SAV.AV) (n : ℤ) : PVX.Line X.toPV :=
  PVX.hyper X.toPV ^ (n.natAbs ^ 2) /
    PVX.pull X.toPV X.toPV (fun x : X.pts => n • x) (PVX.hyper X.toPV)

private lemma pull_normerLine (X : SAV.AV) {S : SAV.PV} {f : S.pts → X.pts}
    (hf : S.Reg X.toPV f) (n : ℤ) :
    PVX.pull S X.toPV f (normerLine X n) =
      PVX.pull S X.toPV f (PVX.hyper X.toPV) ^ (n.natAbs ^ 2) /
        PVX.pull S X.toPV (n • f) (PVX.hyper X.toPV) := by
  rw [normerLine, map_div, map_pow, ← PVX.pull_comp (PVX.av_reg_zsmul X n) hf]
  rfl

private lemma normer_mem (X : SAV.AV) [X.Standard] (n : ℤ) (i : X.ι) :
    X.normer n * (X.toPV.var i ∘ fun x : X.pts => n • x) ∈ X.toPV.forms (n.natAbs ^ 2) := by
  refine ⟨X.mulPoly n i, AVX.mulPoly_homogeneous X n i, funext fun x => ?_⟩
  change MvPolynomial.aeval (X.coord x) (X.mulPoly n i) = X.normer n x * X.coord (n • x) i
  rw [MvPolynomial.aeval_eq_eval]
  exact AVX.mulPoly_eval X n x i

private lemma normer_unit (X : SAV.AV) [X.Standard] (n : ℤ) :
    PVX.Line.Unit (normerLine X n) (X.normer n) :=
  ⟨PVX.presents_mem_Γ (fun i => normer_mem X n i) (PVX.av_reg_zsmul X n),
    AVX.normer_ne_zero X n⟩

private lemma shift_unit (X : SAV.AV) [X.Standard] {Z : SAV.PV} {x y : Z.pts → X.pts}
    (hx : Z.Reg X.toPV x) (hy : Z.Reg X.toPV y) (m : ℕ) :
    let H := fun f => PVX.pull Z X.toPV f (PVX.hyper X.toPV)
    PVX.Line.Unit (ShiftAlg.ratio m (H x) (H y) (H (x + y)) (H (x - m • y)))
      (fun z => X.shift m (x z) (y z)) := by
  intro H
  induction m using Nat.twoStepInduction with
  | zero =>
    simp only [zero_smul, sub_zero, ShiftAlg.ratio_zero, AV.shift]
    exact PVX.Line.Unit.one Z
  | one =>
    simp only [one_smul, ShiftAlg.ratio_one, AV.shift]
    have h := PVX.Line.Unit.comp (AVX.para_unit X) (PVX.reg_pair hx hy)
    rw [AVX.pull_paraLine X hx hy] at h
    exact h
  | more m h h' =>
    have hw := PVX.reg_sub hx (PVX.reg_nsmul hy (m + 1))
    have ht := PVX.Line.Unit.comp (AVX.para_unit X) (PVX.reg_pair hw hy)
    rw [AVX.pull_paraLine X hw hy,
      show x - (m + 1) • y + y = x - m • y by rw [succ_nsmul]; abel,
      show x - (m + 1) • y - y = x - (m + 2) • y by rw [sub_sub, ← succ_nsmul]] at ht
    rw [ShiftAlg.ratio_step m _ _ _ (H (x - m • y)) (H (x - (m + 1) • y))]
    change PVX.Line.Unit _ (fun z => X.shift (m + 1) (x z) (y z) ^ 2 / X.shift m (x z) (y z) *
      X.para (x z - (m + 1) • y z) (y z))
    exact ((h'.pow 2).div h).mul ht

private lemma mem_sec_iff_Γ (X : SAV.AV) [X.Standard] (n l : ℕ) (f : X.pts → ℂ) :
    f ∈ sec X n l ↔
      f ∈ PVX.Line.Γ (PVX.pull X.toPV X.toPV (fun x : X.pts => n • x) (PVX.hyper X.toPV) ^ l) := by
  have hu := (normer_unit X (n : ℤ)).pow l
  simp only [normerLine, Int.natAbs_natCast, natCast_zsmul, div_pow, ← pow_mul] at hu
  rw [Adelic.AV.mem_sec, ← PVX.full_Γ_eq (SAV.AV.Standard.full (X := X))]
  exact line_unit_map_iff hu

private lemma sec_of_form (X : SAV.AV) [X.Standard] (n : ℕ) {l : ℕ} {f : X.pts → ℂ}
    (hf : f ∈ X.toPV.forms l) : (fun x : X.pts => f (n • x)) ∈ sec X n l := by
  rw [mem_sec_iff_Γ, ← map_pow]
  exact PVX.Line.comp_mem (PVX.forms_le_Γ X.toPV l hf)
    (PVX.reg_nsmul (PVX.reg_id X.toPV) n)

private lemma sec_translate (X : SAV.AV) [X.Standard] {n l : ℕ} {y : X.pts} (hy : n • y = 0)
    {f : X.pts → ℂ} (hf : f ∈ sec X n l) : (fun x : X.pts => f (x - y)) ∈ sec X n l := by
  rw [mem_sec_iff_Γ] at hf ⊢
  have hns : X.toPV.Reg X.toPV (fun x : X.pts => n • x) := PVX.reg_nsmul (PVX.reg_id X.toPV) n
  have hr : X.toPV.Reg X.toPV (fun x : X.pts => x - y) :=
    PVX.reg_sub (PVX.reg_id X.toPV) (PVX.reg_const X.toPV X.toPV y)
  have he : (fun x : X.pts => n • x) ∘ (fun x : X.pts => x - y) = fun x : X.pts => n • x := by
    funext x; simp [smul_sub, hy]
  have h := PVX.Line.comp_mem hf hr
  rw [map_pow, ← PVX.pull_comp hns hr, he] at h
  exact h

end LineHelpers

/-! ## Fourth-power logarithmic cost induction (Seed.Small.FourthPower) -/

section FourthPower

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

private lemma fourthPower
    (V : ℕ → Submodule R A)
    (hm : ∀ i j, V i * V j ≤ V (i + j))
    (T : ℕ → A →ₗ[R] A)
    (ht : ∀ i j x y, T (i + j) (x * y) = T i x * T j y)
    (hv : ∀ᶠ m in atTop, V (m + 4) ≤ V m * (V 1).map (T 1))
    (s : ℕ → ℝ → Set A)
    (hs_mono : ∀ n, Monotone (s n))
    (hs_mul : ∀ {i j a b x y}, x ∈ s i a → y ∈ s j b → x * y ∈ s (i + j) (a + b))
    (hs_T : ∀ {i a x}, x ∈ s i a → T i x ∈ s (4 * i) a)
    (hsmall : ∀ i, ∃ a, V i ≤ Submodule.span R (s i a)) :
    ∃ C > (0 : ℝ), ∀ i : ℕ, V i ≤ Submodule.span R (s i (C * log (i + 2))) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp hv
  have hpow (i j) : (V i).map (T i) * (V j).map (T j) ≤ (V (i + j)).map (T (i + j)) := by
    rw [Submodule.mul_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y, hm _ _ (Submodule.mul_mem_mul hx hy), ht ..⟩
  have split (m) (hm' : M ≤ m) (k : ℕ) (hk : 1 ≤ k) :
      V (m + 4 * k) ≤ V m * (V k).map (T k) := by
    induction k, hk using Nat.le_induction with
    | base => exact hM _ hm'
    | succ k hk ih =>
      rw [Nat.mul_succ, ← add_assoc]
      calc
        V (m + 4 * k + 4) ≤ V (m + 4 * k) * (V 1).map (T 1) := hM _ (by omega)
        _ ≤ V m * (V k).map (T k) * (V 1).map (T 1) := mul_le_mul_left ih _
        _ ≤ V m * (V (k + 1)).map (T (k + 1)) := by
          rw [mul_assoc]
          exact mul_le_mul_right (hpow _ _) _
  obtain ⟨B, hB⟩ : ∃ B, ∀ i < M + 4, V i ≤ Submodule.span R (s i B) := by
    choose b hb using hsmall
    obtain ⟨B, hB⟩ := (Set.finite_range (fun i : Fin (M + 4) => b i.val)).bddAbove
    exact ⟨B, fun i hi => (hb i).trans (Submodule.span_mono (hs_mono i (hB ⟨⟨i, hi⟩, rfl⟩)))⟩
  have lp : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨C, hC, hCB⟩ : ∃ C > (0 : ℝ), B ≤ C * log 2 :=
    ⟨max 1 (B / log 2), lt_of_lt_of_le zero_lt_one (le_max_left ..),
      (div_le_iff₀ lp).mp (le_max_right ..)⟩
  refine ⟨C, hC, fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < M + 4
    · refine (hB _ hi).trans (Submodule.span_mono (hs_mono i (hCB.trans
        (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) ?_) hC.le))))
      linarith [(Nat.cast_nonneg (α := ℝ) i)]
    obtain ⟨m, hml, hmh, k, hk, rfl⟩ :
        ∃ m, M ≤ m ∧ m < M + 4 ∧ ∃ k, 1 ≤ k ∧ i = m + 4 * k :=
      ⟨M + (i - M) % 4, by omega, by omega, (i - M) / 4, by omega, by omega⟩
    refine (split m hml k hk).trans
      ((mul_le_mul' (hB m hmh) (Submodule.map_mono (ih k (by omega)))).trans ?_)
    rw [Submodule.map_span, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    refine hs_mono _ ?_ (hs_mul hx (hs_T hy))
    refine (add_le_add_left hCB _).trans ?_
    rw [← mul_add, ← log_mul (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply log_le_log (by positivity)
    exact_mod_cast show 2 * (k + 2) ≤ m + 4 * k + 2 by omega

end FourthPower

/-! ## Logarithmic cost on the original variety (Seed.Small.Ordinary) -/

section Ordinary

variable (X : SAV.AV)

private def dupOp (i : ℕ) : (X.pts → ℂ) →ₗ[ℂ] (X.pts → ℂ) :=
  (geoLM X 2 i).comp (LinearMap.funLeft ℂ ℂ (fun x : X.pts => (2 : ℕ) • x))

private lemma dupOp_mul (i j : ℕ) (f g : X.pts → ℂ) :
    dupOp X (i + j) (f * g) = dupOp X i f * dupOp X j g :=
  SecRam.geo_mul X 2 i j (fun x => f ((2 : ℕ) • x)) (fun x => g ((2 : ℕ) • x))

variable [X.Standard]

private lemma dupOp_mem {i : ℕ} {f : X.pts → ℂ} (hf : f ∈ X.toPV.forms i) :
    dupOp X i f ∈ X.toPV.forms (4 * i) :=
  (Adelic.AV.mem_sec X).mp (sec_of_form X 2 hf)

private lemma eventually_dupOp :
    ∀ᶠ m : ℕ in atTop, X.toPV.forms (m + 4) ≤ X.toPV.forms m * (X.toPV.forms 1).map (dupOp X 1) := by
  have hm : (X.toPV.forms 1).map (dupOp X 1) ≤ X.toPV.forms 4 := by
    rintro _ ⟨f, hf, rfl⟩
    exact dupOp_mem X hf
  have hb (x : X.pts) : ∃ f ∈ (X.toPV.forms 1).map (dupOp X 1), f x ≠ 0 := by
    let i := X.toPV.lead ((2 : ℕ) • x)
    exact ⟨_, ⟨X.toPV.var i, PVX.var_mem X.toPV i, rfl⟩, mul_ne_zero
      (pow_ne_zero _ (AVX.normer_ne_zero X _ _)) (PVX.var_lead_ne X.toPV _)⟩
  filter_upwards [PVX.eventually_mul_forms_eq X.toPV _ hm hb] with m hm
  rw [mul_comm, hm, add_comm]

variable [SAV.MetricKit] [X.Algebraic] {F : Amb}

private lemma dupOp_small (d : X.Defined F) {i : ℕ} {a : ℝ} {f : X.pts → ℂ}
    (hf : SmallSec X 1 i X.toPV.act F a f) :
    SmallSec X 1 (4 * i) X.toPV.act F a (dupOp X i f) := by
  let h (x : X.pts) := f ((2 : ℕ) • x)
  refine ⟨?_, fun g hg x => ?_, fun w x => ?_⟩
  · rw [Adelic.AV.sec_one]
    apply dupOp_mem
    rw [← Adelic.AV.sec_one]
    exact hf.mem
  · change geo X 2 i h (X.toPV.act g x) = g (geo X 2 i h x)
    unfold geo h
    rw [Met.Stable.normer_act (d hg), ← Met.St.act_nsmul (d hg), hf.cov g hg, map_mul, map_pow]
  · change fee X 1 (2 ^ 2 * i) w (geo X 2 i h) x ≤ _
    rw [Adelic.AV.fee_geo]
    simpa only [fee, h, meter, one_smul] using hf.bound w ((2 : ℕ) • x)

private theorem ordinary (d : X.Defined F) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ,
      X.toPV.forms i ≤ Submodule.span ℂ {f | SmallSec X 1 i X.toPV.act F (C * log (i + 2)) f} := by
  refine fourthPower X.toPV.forms (fun i j => (PVX.forms_mul X.toPV i j).le)
    (dupOp X) (dupOp_mul X) (eventually_dupOp X)
    (fun i a => {f | SmallSec X 1 i X.toPV.act F a f})
    (fun i _ _ h _ hf => Adelic.AV.SmallSec.mono hf h)
    (fun hf hg => SecRam.smallSec_mul hf hg)
    (fun hf => dupOp_small X d hf) ?_
  intro i
  obtain ⟨A, -, hA⟩ := SpanMod.plainAPI_proof.plain X
  exact ⟨_, by simpa only [Adelic.AV.sec_one] using (hA F d i).ge⟩

end Ordinary

/-! ## Descending small sections to a twist (Seed.Small.Descent) -/

section Descent

variable {X : SAV.AV} {F : Amb} {d : X.Defined F} {T : @SAV.Twist F X.pts X.add (X.auto d)}

private lemma twist_conjugate {f : X.pts → ℂ} (hc : Covariant X.toPV.act F f)
    (g : AutC) (hg : Fixes g F) :
    AdelicAux.conjFn (TwistH.actAll T) g f = fun x => f (x - T.coc ⟨g, hg⟩) := by
  let a : fixer F := ⟨g, hg⟩
  funext x
  rw [AdelicAux.conjFn, ← hc g hg, Tr.Twist.actAll_eq T (Tr.Fixes.inv hg)]
  have ha := Tr.Twist.sub_act T a (T.act a⁻¹ x) 0
  rw [Tr.Action.act_act_inv T.toAction, sub_zero] at ha
  exact congrArg f ha.symm

private lemma twist_covariant {f : X.pts → ℂ} (hc : Covariant X.toPV.act F f)
    {K : Amb} (h : F ≤ K) (hs : T.toAction.Defined K 0) :
    Covariant (TwistH.actAll T) K f := by
  refine AdelicAux.covariant_iff_conj.mpr fun g hg => ?_
  have e : T.coc ⟨g, Tr.Fixes.mono hg h⟩ = 0 := hs _ hg
  simp only [twist_conjugate hc g (Tr.Fixes.mono hg h), e, sub_zero]

private lemma descend_one [X.Standard] {K : Amb} [NumberField K] {n l : ℕ} {B H : ℝ}
    (hk : @SAV.Twist.Killed F X.pts X.add (X.auto d) T n)
    (h : F ≤ K) (hs : T.toAction.Defined K 0)
    (hB : log (finrank ℚ K) + (adelicCost K + 1 + B) ≤ H)
    {f : X.pts → ℂ} (hf : SmallSec X n l X.toPV.act F B f) :
    f ∈ Submodule.span ℂ {t | SmallSec X n l (TwistH.actAll T) F H t} := by
  refine Submodule.span_mono ?_ (AdelicAux.mem_span_smallW_of_conj
    (ω := meter X n l) (V := sec X n l) h ?_ (twist_covariant hf.cov h hs) ?_ hB)
  · exact fun _ ⟨hm, hc, hb⟩ => ⟨hm, hc, hb⟩
  · intro g j hg hj x
    rw [Tr.Twist.actAll_eq T (Tr.Fixes.mul hg hj), Tr.Twist.actAll_eq T hg,
      Tr.Twist.actAll_eq T hj, ← T.act_mul]
    rfl
  · intro g hg
    rw [twist_conjugate hf.cov _ hg]
    let y := T.coc ⟨g, hg⟩
    have hy : n • y = 0 := hk _
    refine ⟨sec_translate X hy hf.mem, fun w x => ?_⟩
    have hb := hf.bound w (x - y)
    rw [fee, meter, smul_sub, hy, sub_zero] at hb
    exact hb

private theorem descend [SAV.MetricKit] [X.Standard] [X.Algebraic]
    {K : Amb} [NumberField K] {n l : ℕ} {B H : ℝ}
    (supply : X.toPV.forms (n ^ 2 * l) ≤
      Submodule.span ℂ {f | SmallSec X 1 (n ^ 2 * l) X.toPV.act F B f})
    (hk : @SAV.Twist.Killed F X.pts X.add (X.auto d) T n)
    (h : F ≤ K) (hs : T.toAction.Defined K 0)
    (hB : log (finrank ℚ K) + (adelicCost K + 1 + B) ≤ H) :
    Submodule.span ℂ {f | SmallSec X n l (TwistH.actAll T) F H f} = sec X n l := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hf => hf.mem) ?_
  let D := (Adelic.AV.geoEquiv X n l).symm.toLinearMap
  have Dapp (f : X.pts → ℂ) (x : X.pts) : D f x = f x / X.normer n x ^ l := rfl
  have into : sec X n l ≤ (X.toPV.forms (n ^ 2 * l)).map D := by
    intro f hf
    exact ⟨geo X n l f, hf, (Adelic.AV.geoEquiv X n l).symm_apply_apply f⟩
  refine into.trans ((Submodule.map_mono supply).trans ?_)
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨f, hf, rfl⟩
  change SmallSec .. at hf
  have hgeo : geo X n l (D f) = f := (Adelic.AV.geoEquiv X n l).apply_symm_apply f
  refine descend_one hk h hs hB ⟨?_, ?_, ?_⟩
  · rw [Adelic.AV.mem_sec, hgeo, ← Adelic.AV.sec_one]
    exact hf.mem
  · intro g hg x
    rw [Dapp, Dapp, hf.cov g hg, Met.Stable.normer_act (d hg), map_div₀, map_pow]
  · intro w x
    rw [← Adelic.AV.fee_geo, hgeo]
    exact hf.bound w x

end Descent

/-! ## Mixed sections: algebraic identities, metric bounds, and line bundle formula -/

section Mixed

private lemma ratio_swap {G : Type*} [CommGroup G] (m : ℕ) (x y t u v : G) :
    ShiftAlg.ratio m x y t u / ShiftAlg.ratio m y x t v =
      (v / u) * ((y ^ (m ^ 2) * x) / (x ^ (m ^ 2) * y)) := by
  apply Additive.ofMul.injective
  simp only [ShiftAlg.ratio, ofMul_div, ofMul_mul, ofMul_pow]
  module

private lemma ratio_mixed_alg {G : Type*} [CommGroup G] {ι : Type*} [Fintype ι]
    (m : ℕ) (d : ι → ℕ) (hd : m ^ 2 = 2 + ∑ i, (d i) ^ 2)
    (x y t u v a : G) (b : ι → G) :
    ShiftAlg.ratio m x y t u / ShiftAlg.ratio m y x t v / (y ^ (m ^ 2) / a) *
      (∏ i, x ^ ((d i) ^ 2) / b i) = (v * a) / (y * (x * (u * ∏ i, b i))) := by
  rw [ratio_swap, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hd]
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul, ofMul_pow]
  module

private structure Shape (n : ℕ) where
  d : Fin 4 → ℕ
  eqn : n ^ 2 = 2 + ∑ j, (d j) ^ 2

private lemma Shape.exists {n : ℕ} (h : 2 ≤ n) : Nonempty (Shape n) := by
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares (n ^ 2 - 2)
  refine ⟨⟨![a, b, c, d], ?_⟩⟩
  rw [Fin.sum_univ_four]
  change n ^ 2 = 2 + (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
  rw [e, Nat.add_sub_of_le (show 2 ≤ n ^ 2 by nlinarith)]

private def Shape.m {n : ℕ} (S : Shape n) : Fin 6 → ℕ :=
  Fin.cons 1 (Fin.cons 1 S.d)

private lemma Shape.m_le {n : ℕ} (S : Shape n) (hn : 2 ≤ n) (j : Fin 6) : S.m j ≤ n := by
  refine Fin.cases (show 1 ≤ n by omega) (fun j => ?_) j
  refine Fin.cases (show 1 ≤ n by omega) (fun j => ?_) j
  simp only [Shape.m, Fin.cons_succ]
  have h : (S.d j) ^ 2 ≤ ∑ j, (S.d j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (S.d j) ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  nlinarith [S.eqn]

private def Shape.t (n : ℕ) : Fin 6 → ℕ :=
  Fin.cons 0 (Fin.cons n 0)

private def Shape.factor {n : ℕ} (S : Shape n) {A : Type*} [AddCommGroup A]
    (x y : A) (j : Fin 6) : A :=
  S.m j • x - Shape.t n j • y

private lemma Shape.ratio_mixed {n : ℕ} (S : Shape n) {A : Type*} [AddCommGroup A]
    {G : Type*} [CommGroup G] (H : A → G) (x y : A) :
    ShiftAlg.ratio n (H x) (H y) (H (x + y)) (H (x - n • y)) /
      ShiftAlg.ratio n (H y) (H x) (H (y + x)) (H (y - n • x)) /
      (H y ^ (n ^ 2) / H (n • y)) *
      ∏ j, H x ^ ((S.d j) ^ 2) / H (S.d j • x) =
    (H (y - n • x) * H (n • y)) / (H y * ∏ j, H (S.factor x y j)) := by
  rw [add_comm y x, ratio_mixed_alg n S.d S.eqn]
  rw [Fin.prod_univ_succ (n := 5), Fin.prod_univ_succ (n := 4)]
  simp [Shape.factor, Shape.m, Shape.t]

private def Shape.frame {n : ℕ} (S : Shape n) {X : SAV.AV} (x y : X.pts) : ℂ :=
  X.shift n x y / X.shift n y x / X.normer n y * ∏ j, X.normer (S.d j) x

private def Shape.raw {n : ℕ} (S : Shape n) {X : SAV.AV}
    (i : Fin 6 → X.ι) (x y : X.pts) : ℂ :=
  S.frame x y * ∏ j, X.coord (S.factor x y j) (i j)

private lemma Shape.raw_act {n : ℕ} (S : Shape n) {X : SAV.AV} [X.Standard]
    {g : AutC} (hg : X.Stable g) (i : Fin 6 → X.ι) (x y : X.pts) :
    S.raw i (X.toPV.act g x) (X.toPV.act g y) = g (S.raw i x y) := by
  have hshift := Conjectures.Bsd.ShaAvCoarseShiftLaw.equivariant X hg
  simp only [Shape.raw, Shape.frame, Shape.factor, ← Met.St.act_nsmul hg,
    ← Met.St.act_sub hg, hg.coord_act, hshift, Met.Stable.normer_act hg,
    map_mul, map_div₀, map_prod]

private def invWt [SAV.MetricKit] (X : SAV.AV) [X.Standard] [X.Algebraic]
    (w : World) (x : X.pts) : ℝˣ :=
  (Units.mk0 (X.weight w x) (Met.weight_pos X w x).ne')⁻¹

private lemma invWt_val [SAV.MetricKit] (X : SAV.AV) [X.Standard] [X.Algebraic]
    (w : World) (x : X.pts) : (invWt X w x : ℝ) = (X.weight w x)⁻¹ := by
  simp [invWt]

private lemma shift_norm [SAV.MetricKit] (X : SAV.AV) [X.Standard] [X.Algebraic]
    (w : World) (m : ℕ) (x y : X.pts) :
    w.v (X.shift m x y) =
      ↑(ShiftAlg.ratio m (invWt X w x) (invWt X w y)
        (invWt X w (x + y)) (invWt X w (x - m • y))) := by
  have hs := Conjectures.Bsd.ShaAvCoarseShiftLaw.isometry X w m x y
  simp only [ShiftAlg.ratio, Units.val_div_eq_div_val, Units.val_mul,
    Units.val_pow_eq_pow_val, invWt_val, inv_pow]
  have h1 := pow_ne_zero (m + 1) (Met.weight_pos X w x).ne'
  have h2 := pow_ne_zero (m * (m + 1)) (Met.weight_pos X w y).ne'
  have h3 := pow_ne_zero m (Met.weight_pos X w (x + y)).ne'
  have h4 := (Met.weight_pos X w (x - m • y)).ne'
  field_simp at hs ⊢
  linarith

private lemma normer_norm [SAV.MetricKit] (X : SAV.AV) [X.Standard] [X.Algebraic]
    (w : World) (m : ℕ) (x : X.pts) :
    w.v (X.normer m x) = ↑(invWt X w x ^ (m ^ 2) / invWt X w (m • x)) := by
  have hn := Met.weight_normer_nat X w m x
  simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, invWt_val, inv_pow]
  have h1 := pow_ne_zero (m ^ 2) (Met.weight_pos X w x).ne'
  have h2 := (Met.weight_pos X w (m • x)).ne'
  field_simp at hn ⊢
  linarith

private lemma Shape.frame_norm [SAV.MetricKit] {n : ℕ} (S : Shape n) {X : SAV.AV}
    [X.Standard] [X.Algebraic] (w : World) (x y : X.pts) :
    w.v (S.frame x y) =
      X.weight w y * (∏ j, X.weight w (S.factor x y j)) /
        (X.weight w (y - n • x) * X.weight w (n • y)) := by
  simp only [Shape.frame, map_mul, map_div₀, map_prod, shift_norm, normer_norm]
  simp only [← Units.coe_prod, ← Units.val_mul, ← Units.val_div_eq_div_val, S.ratio_mixed]
  simp only [Units.coe_prod, Units.val_mul, Units.val_div_eq_div_val, invWt_val,
    Finset.prod_inv_distrib, ← mul_inv, inv_div_inv]

private lemma Shape.raw_norm [SAV.MetricKit] {n : ℕ} (S : Shape n) {X : SAV.AV}
    [X.Standard] [X.Algebraic] (w : World) (i : Fin 6 → X.ι) (x y : X.pts) :
    w.v (S.raw i x y) * X.weight w (y - n • x) =
      X.weight w y / X.weight w (n • y) *
      ∏ j, (X.weight w (S.factor x y j) * w.v (X.coord (S.factor x y j) (i j))) := by
  rw [Shape.raw, map_mul, S.frame_norm, map_prod, Finset.prod_mul_distrib]
  have hv := (Met.weight_pos X w (y - n • x)).ne'
  field_simp

private lemma Shape.raw_upper [SAV.MetricKit] {n : ℕ} (S : Shape n) {X : SAV.AV}
    [X.Standard] [X.Algebraic] (w : World) (i : Fin 6 → X.ι) (x y : X.pts) :
    X.toPV.size w y / X.toPV.size w (n • y) * w.v (S.raw i x y) * X.weight w (y - n • x) ≤
      X.slack.toFun w ^ 8 := by
  have hp : ∏ j, (X.weight w (S.factor x y j) * w.v (X.coord (S.factor x y j) (i j)))
      ≤ X.slack.toFun w ^ 6 := by
    have h1 := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin 6)))
      (f := fun j => X.weight w (S.factor x y j) * w.v (X.coord (S.factor x y j) (i j)))
      (g := fun _ => X.slack.toFun w)
      (fun j _ => mul_nonneg (Met.weight_pos X w _).le (w.v.nonneg _))
      (fun j _ => (mul_le_mul_of_nonneg_left (PVX.le_size X.toPV w _ _)
        (Met.weight_pos X w _).le).trans (Met.weight_upper X w _))
    simpa [Finset.prod_const, Fintype.card_fin] using h1
  have hs : 0 < X.slack.toFun w := Sl.pos X.slack w
  have heq : X.toPV.size w y / X.toPV.size w (n • y) * w.v (S.raw i x y) * X.weight w (y - n • x) =
      (X.weight w y * X.toPV.size w y) / (X.weight w (n • y) * X.toPV.size w (n • y)) *
      ∏ j, (X.weight w (S.factor x y j) * w.v (X.coord (S.factor x y j) (i j))) := by
    rw [mul_assoc, S.raw_norm]
    ring
  rw [heq]
  have hrat : (X.weight w y * X.toPV.size w y) / (X.weight w (n • y) * X.toPV.size w (n • y)) ≤
      X.slack.toFun w ^ 2 := by
    have hdiv := div_le_div₀ hs.le (Met.weight_upper X w y) (inv_pos.mpr hs)
      (Met.weight_lower X w (n • y))
    rwa [div_inv_eq_mul, ← sq] at hdiv
  have hP0 : 0 ≤ ∏ j, (X.weight w (S.factor x y j) * w.v (X.coord (S.factor x y j) (i j))) :=
    Finset.prod_nonneg fun j _ => mul_nonneg (Met.weight_pos X w _).le (w.v.nonneg _)
  calc
    (X.weight w y * X.toPV.size w y) / (X.weight w (n • y) * X.toPV.size w (n • y)) *
        ∏ j, (X.weight w (S.factor x y j) * w.v (X.coord (S.factor x y j) (i j)))
        ≤ X.slack.toFun w ^ 2 * X.slack.toFun w ^ 6 :=
      mul_le_mul hrat hp hP0 (pow_nonneg hs.le 2)
    _ = X.slack.toFun w ^ 8 := by ring

private lemma Shape.raw_lower [SAV.MetricKit] {n : ℕ} (S : Shape n) {X : SAV.AV}
    [X.Standard] [X.Algebraic] (w : World) (x y : X.pts) :
    ∃ i, (X.slack.toFun w ^ 8)⁻¹ ≤
      X.toPV.size w y / X.toPV.size w (n • y) * w.v (S.raw i x y) * X.weight w (y - n • x) := by
  choose i hi using fun j => PVX.exists_peak X.toPV w (S.factor x y j)
  have hs : 0 < X.slack.toFun w := Sl.pos X.slack w
  have hp : ((X.slack.toFun w)⁻¹) ^ 6 ≤
      ∏ j, (X.weight w (S.factor x y j) * w.v (X.coord (S.factor x y j) (i j))) := by
    simp_rw [show ∀ j, w.v (X.coord (S.factor x y j) (i j)) = X.toPV.size w (S.factor x y j) from hi]
    simpa [Fintype.card_fin] using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun _ _ => inv_nonneg.mpr hs.le)
      (fun j _ => Met.weight_lower X w (S.factor x y j))
  refine ⟨i, ?_⟩
  have heq : X.toPV.size w y / X.toPV.size w (n • y) * w.v (S.raw i x y) * X.weight w (y - n • x) =
      (X.weight w y * X.toPV.size w y) / (X.weight w (n • y) * X.toPV.size w (n • y)) *
      ∏ j, (X.weight w (S.factor x y j) * w.v (X.coord (S.factor x y j) (i j))) := by
    rw [mul_assoc, S.raw_norm]
    ring
  rw [heq]
  have hnum : 0 < X.weight w y * X.toPV.size w y :=
    mul_pos (Met.weight_pos X w _) (PVX.size_pos X.toPV w _)
  have hden : 0 < X.weight w (n • y) * X.toPV.size w (n • y) :=
    mul_pos (Met.weight_pos X w _) (PVX.size_pos X.toPV w _)
  have hrat : ((X.slack.toFun w)⁻¹) ^ 2 ≤
      (X.weight w y * X.toPV.size w y) / (X.weight w (n • y) * X.toPV.size w (n • y)) := by
    have hdiv := div_le_div₀ hnum.le (Met.weight_lower X w y) hden
      (Met.weight_upper X w (n • y))
    rwa [div_eq_mul_inv, ← sq] at hdiv
  calc
    (X.slack.toFun w ^ 8)⁻¹ = ((X.slack.toFun w)⁻¹) ^ 2 * ((X.slack.toFun w)⁻¹) ^ 6 := by
      rw [inv_pow]; ring
    _ ≤ (X.weight w y * X.toPV.size w y) / (X.weight w (n • y) * X.toPV.size w (n • y)) *
        ∏ j, (X.weight w (S.factor x y j) * w.v (X.coord (S.factor x y j) (i j))) :=
      mul_le_mul hrat hp (pow_nonneg (inv_nonneg.mpr hs.le) 6) (div_nonneg hnum.le hden.le)

private lemma Shape.normer_pull {X : SAV.AV} [X.Standard] {Z : SAV.PV} {x : Z.pts → X.pts}
    (hx : Z.Reg X.toPV x) (m : ℕ) :
    let H := fun f => PVX.pull Z X.toPV f (PVX.hyper X.toPV)
    PVX.Line.Unit (H x ^ (m ^ 2) / H (m • x)) (fun z => X.normer m (x z)) := by
  have h := PVX.Line.Unit.comp (normer_unit X m) hx
  rw [pull_normerLine X hx, Int.natAbs_natCast, natCast_zsmul] at h
  exact h

private lemma Shape.frame_mem {n : ℕ} (S : Shape n) {X : SAV.AV} [X.Standard]
    {Z : SAV.PV} {x y : Z.pts → X.pts} (hx : Z.Reg X.toPV x) (hy : Z.Reg X.toPV y) :
    let H := fun f => PVX.pull Z X.toPV f (PVX.hyper X.toPV)
    (fun z => S.frame (x z) (y z)) ∈
      PVX.Line.Γ ((H (y - n • x) * H (n • y)) / (H y * ∏ j, H (S.factor x y j))) := by
  intro H
  have hm : ((fun z => X.shift n (x z) (y z)) / (fun z => X.shift n (y z) (x z)) /
      (fun z => X.normer n (y z)) * ∏ j, (fun z => X.normer (S.d j) (x z))) ∈
      PVX.Line.Γ ((H (y - n • x) * H (n • y)) / (H y * ∏ j, H (S.factor x y j))) := by
    rw [← S.ratio_mixed H]
    exact PVX.Line.mul_mem
      (((shift_unit X hx hy n).div (shift_unit X hy hx n)).div (Shape.normer_pull hy n)).mem
      (line_prod_mem Finset.univ _ _ fun j _ => (Shape.normer_pull hx (S.d j)).mem)
  have heq : (fun z => S.frame (x z) (y z)) =
      (fun z => X.shift n (x z) (y z)) / (fun z => X.shift n (y z) (x z)) /
        (fun z => X.normer n (y z)) * ∏ j, (fun z => X.normer (S.d j) (x z)) := by
    funext z
    simp only [Shape.frame, Pi.mul_apply, Pi.div_apply, Finset.prod_apply]
  exact heq ▸ hm

private lemma Shape.raw_mem {n : ℕ} (S : Shape n) {X : SAV.AV} [X.Standard]
    (i : Fin 6 → X.ι) (c : X.pts) :
    (fun z : X.pts => S.raw i (c - z) (n • c)) ∈ sec X n 1 := by
  let x : X.pts → X.pts := fun z => c - z
  let y : X.pts → X.pts := fun _ => n • c
  have hx : X.toPV.Reg X.toPV x := PVX.reg_sub (PVX.reg_const X.toPV X.toPV c) (PVX.reg_id X.toPV)
  have hy : X.toPV.Reg X.toPV y := PVX.reg_const X.toPV X.toPV _
  have hr (j : Fin 6) : X.toPV.Reg X.toPV (S.factor x y j) :=
    PVX.reg_sub (PVX.reg_nsmul hx _) (PVX.reg_nsmul hy _)
  have h := PVX.Line.mul_mem (S.frame_mem hx hy)
    (line_prod_mem Finset.univ _ _ fun j _ =>
      PVX.Line.comp_mem (PVX.var_mem_Γ X.toPV (i j)) (hr j))
  have target : y - n • x = fun z : X.pts => n • z := by
    funext z
    change n • c - n • (c - z) = _
    rw [smul_sub, sub_sub_cancel]
  dsimp only at h
  rw [target, show n • y = (fun _ => n • (n • c)) from rfl, PVX.pull_const,
    show PVX.pull X.toPV X.toPV y (PVX.hyper X.toPV) = 1 from PVX.pull_const ..,
    mul_one, one_mul, div_mul_cancel] at h
  rw [mem_sec_iff_Γ, pow_one]
  convert h using 1
  funext z
  rw [Pi.mul_apply, Finset.prod_apply]
  rfl

private theorem mixed_local [SAV.MetricKit] (X : SAV.AV) [X.Standard] [X.Algebraic]
    (F : Amb) (d : X.Defined F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (T : @SAV.Twist F X.pts X.add (X.auto d)),
      @SAV.Twist.Killed F X.pts X.add (X.auto d) T n →
      ∀ (p : Nat.Primes) (e : Pad p),
      ∃ (m : Fin 6 → ℕ) (b : Fin 6 → X.pts) (f : (Fin 6 → X.ι) → X.pts → ℂ),
        letI := X.add
        m 0 = 1 ∧ (∀ j, m j ≤ n) ∧ b 0 = 0 ∧ (∀ j, X.toPV.Rat (F ⊔ padQ e) (b j)) ∧
        (∀ i, f i ∈ sec X n 1) ∧ (∀ i, Covariant (TwistH.actAll T) (F ⊔ padQ e) (f i)) ∧
        (∀ x, ∃ a : ℂ, ∀ i, f i x =
          a * ∏ j, X.coord (m j • (T.ctr e - x) + b j) (i j)) ∧
        (∀ i x, fee X n 1 (.fin e) (f i) x ≤ 1) ∧
        (∀ x, ∃ i, C⁻¹ ≤ fee X n 1 (.fin e) (f i) x) := by
  obtain ⟨a, ha, hclear⟩ := SecRam.slack_clear (Sl.pow X.slack 8)
  obtain ⟨B, hBpos, hBle⟩ := SecRam.slack_exists_bound X.slack
  refine ⟨a * B ^ 8, mul_pos (by exact_mod_cast ha) (pow_pos hBpos _), ?_⟩
  intro n hn T hk p e
  obtain ⟨S⟩ := Shape.exists hn
  let K := F ⊔ padQ e
  have d' : X.Defined K := fun _ hg => d (Tr.Fixes.mono hg le_sup_left)
  let c := T.ctr e
  let y := n • c
  let w : World := .fin e
  have hc : T.toAction.Defined K c := Tr.Action.Defined.mono (T.defined_ctr e) le_sup_right
  have hy : X.toPV.Rat K y := by
    refine (Tr.AV.auto_defined_of_le X d (show F ≤ K from le_sup_left)).mp (fun g hg => ?_)
    have h := congrArg (n • ·) (hc g hg)
    rwa [Tr.Twist.act_apply, smul_add, hk, zero_add, ← Tr.GAction.act_nsmul] at h
  obtain ⟨j, hj⟩ := PVX.exists_peak X.toPV w y
  obtain ⟨k, hk'⟩ := PVX.exists_peak X.toPV w (n • y)
  let z : ℂ := a * (X.coord y j / X.coord (n • y) k)
  have hz : z ∈ K := K.mul_mem (K.natCast_mem _) (K.div_mem (hy j) (Met.Defined.rat_nsmul d' n hy k))
  let f (i : Fin 6 → X.ι) (x : X.pts) := z * S.raw i (c - x) y
  have hfee (i : Fin 6 → X.ι) (x : X.pts) :
      fee X n 1 w (f i) x =
        w.v (a : ℂ) * (X.toPV.size w y / X.toPV.size w (n • y) * w.v (S.raw i (c - x) y) *
          X.weight w (y - n • (c - x))) := by
    have E : y - n • (c - x) = n • x := by rw [smul_sub]; exact sub_sub_cancel _ _
    unfold fee f z meter
    rw [map_mul, map_mul, map_div₀, hj, hk', pow_one, E]
    ring
  refine ⟨S.m, fun r => -(Shape.t n r • y), f, rfl, S.m_le hn,
    by simp [Shape.t], fun r => Met.Defined.rat_neg d' (Met.Defined.rat_nsmul d' _ hy),
    fun i => (sec X n 1).smul_mem z (S.raw_mem i c), ?_, ?_, ?_, ?_⟩
  · intro i g hg x
    let g' : fixer F := ⟨g, Tr.Fixes.mono hg le_sup_left⟩
    have hdx : X.toPV.act g (c - x) = c - TwistH.actAll T g x := by
      rw [Tr.Twist.actAll_eq T (Tr.Fixes.mono hg le_sup_left)]
      have E := Tr.Twist.sub_act T g' c x
      rw [hc g' hg] at E
      exact E.symm
    unfold f
    rw [map_mul, hg z hz, ← S.raw_act (d' hg), hdx, Met.Rat.act hy hg]
  · intro x
    refine ⟨z * S.frame (c - x) y, fun i => ?_⟩
    simp only [f, Shape.raw, Shape.factor, sub_eq_add_neg, mul_assoc, c]
  · intro i x
    rw [hfee]
    exact (mul_le_mul_of_nonneg_left (S.raw_upper w i _ _) (w.v.nonneg _)).trans (hclear e)
  · intro x
    obtain ⟨i, hi⟩ := S.raw_lower w (c - x) y
    refine ⟨i, ?_⟩
    rw [hfee]
    have ha' : (a : ℝ)⁻¹ ≤ w.v (a : ℂ) := (W.v_nat_both w a ha.ne').2.1
    have hB' : (B ^ 8)⁻¹ ≤ (X.slack.toFun w ^ 8)⁻¹ :=
      inv_anti₀ (pow_pos (Sl.pos X.slack w) 8) (pow_le_pow_left₀ (Sl.nonneg X.slack w) (hBle w) 8)
    rw [mul_inv]
    exact mul_le_mul ha' (hB'.trans hi) (inv_nonneg.mpr (pow_nonneg hBpos.le 8)) (w.v.nonneg _)

end Mixed

/-! ## Public SeedSmall.Theory proof (Seed.Small.Proof) -/

theorem seedSmallTheory_proof [SAV.MetricKit] :
    Conjectures.Bsd.ShaAvApproxBaseV1.SeedSmall.Theory where
  mixed_local X _ _ F _ d := mixed_local X F d
  small_span X _ _ F _ d := by
    obtain ⟨C, hC, hs⟩ := ordinary X d
    refine ⟨3 * C, by positivity, ?_⟩
    intro n hn T hk K _ hK h0
    apply descend (hs _) hk hK h0
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have he : log ((n : ℝ) ^ 2 + 2) ≤ 3 * log n := by
      have e : (n : ℝ) ^ 2 + 2 ≤ (n : ℝ) ^ 3 := by
        nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr hn')]
      simpa using log_le_log (by positivity) e
    simp only [mul_one, Nat.cast_pow]
    linarith [mul_le_mul_of_nonneg_left he hC.le]

end Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.SmallMod
