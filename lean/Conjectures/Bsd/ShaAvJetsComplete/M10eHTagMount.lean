import Conjectures.Bsd.ShaAvJetsComplete.M10dMountClears
import Conjectures.Bsd.ShaAvJetsComplete.M04DivisorSmall

/-!
Adelic clearing (`HTag.clears_matrix`, `HTag.clears`, `HTag.rat`) and
`mount` theorems (`mount_local`, `mount_robust`, `mount_rank`, `mount_plain`,
`mount_coeff`) on `Conjectures.Bsd.ShaAvArenaV2.Op`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Jets/{Collect,Mount,Extras}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit hiding G
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.Pas Conjectures.Bsd.ShaAvArenaV2.Jets
open Filter Classical Real

namespace JetsExt

private lemma clear_batch {K : Amb} [NumberField K] {f : ShaAvCoarseV1.World → ℝ} (hf : ∀ w, 0 ≤ f w)
    (s : Finset K) (h : ∀ w x, x ∈ s → w.v x ≤ exp (f w)) :
    ∃ D : Divisor K, 0 ≤ D ∧ (∀ w, D (place K w) ≤ f w) ∧ ∀ x ∈ s, D.Cost x := by
  induction s using Finset.induction with
  | empty => exact ⟨0, le_rfl, hf, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨D, hD, hfD, hs⟩ := ih fun w y hy => h w y (Finset.mem_insert_of_mem hy)
    refine ⟨Divisor.prin x ⊔ D, le_sup_of_le_right hD, fun w => max_le ?_ (hfD w), ?_⟩
    · by_cases hx : x = 0
      · rw [hx, Divisor.prin_zero]; exact hf w
      rw [Divisor.prin_apply, log_le_iff_le_exp ((place K w).abs.pos hx), Gr.place_abs]
      exact h _ _ (Finset.mem_insert_self ..)
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (Divisor.cost_prin y).mono le_sup_left
    · exact (hs y hy).mono le_sup_right

lemma clear_tag {K : Amb} [NumberField K] {ι : Type*} [Fintype ι]
    {B : Matrix ι ι K} {a : ℝ} (h : Tag B a) :
    0 ≤ a ∧ ∃ x : K, x ≠ 0 ∧ (Divisor.arch (a + adelicCost K)).Cost x ∧
      ∀ i j, (Divisor.arch (a + adelicCost K)).Cost (x * B i j) := by
  let s := Finset.univ.image (fun p : ι × ι => B p.1 p.2)
  obtain ⟨f, hf, hf0, ha, hB⟩ := h
  have hs : ∀ w x, x ∈ s → w.v x ≤ exp (f w) := by
    intro w x hx
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
    exact hB ..
  obtain ⟨D, hD, kD, cD⟩ := clear_batch hf0 s hs
  have hd : D.deg ≤ a := by
    rw [Divisor.deg_def, ← Gr.asum_spec K D.val D.cofinite]
    exact (Gr.asum_mono (Gr.wf_place D.cofinite) hf kD).trans ha
  obtain ⟨x, hx, hc⟩ := (Divisor.arch (a + adelicCost K) - D).small
    (by rw [Divisor.deg_sub, Divisor.deg_arch]; linarith only [hd])
  refine ⟨(Gr.asum_nonneg hf hf0).trans ha, x, hx, hc.mono (sub_le_self _ hD), fun i j => ?_⟩
  simpa using hc.mul (cD (B i j) (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))

lemma hTag_inflate {K : Amb} {S A : Obj.{0}} {M : HMatrix A A K} {x : Hy ℝ}
    (h : HTag M x) (p : HP S A) : HTag (OpAlg.hpInflate p M) x := by
  obtain ⟨j0, α0, mv0, xv0, hA0, hM0, hx0, ht0⟩ := h
  let s0 := (support S.token).joint (support A.token)
  obtain ⟨γ0, hS0⟩ := support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)
  let j1 := s0.joint j0
  let r0 := Reidx.grow (Stage.le_joint_left s0 j0)
  let r1 := Reidx.grow (Stage.le_joint_right s0 j0)
  have hS1 : S.token = GermKit.g j1 (fun k => γ0 (r0 k)) := hS0.symm.trans (g_reidx r0 γ0).symm
  have hA1 : A.token = GermKit.g j1 (fun k => α0 (r1 k)) := hA0.trans (g_reidx r1 α0).symm
  have hP1 : (HP S A).token = GermKit.g j1 (fun k => Port (γ0 (r0 k)) (α0 (r1 k))) := by
    rw [HP, obj₂, Obj.token_ofToken, hS1, hA1]; rfl
  obtain ⟨rp, pv, hpv⟩ := exists_pay ((tok_payload p).trans hP1)
  let j := rp.stage
  have hS : S.token = GermKit.g j (fun k => γ0 (r0 (rp k))) := hS1.trans (g_reidx rp _).symm
  have hA : A.token = GermKit.g j (fun k => α0 (r1 (rp k))) := hA1.trans (g_reidx rp _).symm
  have hM : payload M = pay j (fun k => mv0 (r1 (rp k))) :=
    hM0.trans ((pay_reidx r1 mv0).symm.trans (pay_reidx rp _).symm)
  have hP : payload p = pay j (fun k => pv k) := hpv.symm
  have hinf : payload (OpAlg.hpInflate p M) = pay j (fun k => (pv k).infM (mv0 (r1 (rp k)))) := by
    unfold OpAlg.hpInflate; dsimp only; rw [payload_fromPayload]
    let pt := obj_pair_tok S A
    let sa := pt.choose; let αa := pt.choose_spec.choose; let βa := pt.choose_spec.choose_spec.choose
    have hSa : S.token = GermKit.g sa αa := pt.choose_spec.choose_spec.choose_spec.1
    have hAa : A.token = GermKit.g sa βa := pt.choose_spec.choose_spec.choose_spec.2
    have hPa : (HP S A).token = GermKit.g sa (fun k => Port (αa k) (βa k)) := by
      rw [HP, obj₂, Obj.token_ofToken, hSa, hAa]; rfl
    have hMa : (HMatrix A A K).token = GermKit.g sa (fun k => Matrix (βa k) (βa k) K) := by
      rw [HMatrix, obj₂, Obj.token_ofToken, hAa]; rfl
    let px := exists_pay ((tok_payload p).trans hPa)
    let rx := px.choose; let xv := px.choose_spec.choose
    let pm := exists_pay ((tok_payload M).trans (hMa.trans (g_reidx rx _).symm))
    let rm := pm.choose; let mv := pm.choose_spec.choose
    let w := rm.stage.joint j
    let q0 := Reidx.grow (Stage.le_joint_left rm.stage j)
    let q1 := Reidx.grow (Stage.le_joint_right rm.stage j)
    rw [← pay_reidx q0, ← pay_reidx q1]
    have eS : ∀ᶠ k in base w, αa (rx (rm (q0 k))) = γ0 (r0 (rp (q1 k))) :=
      geq.mp ((g_reidx q0 _).trans ((g_reidx rm _).trans ((g_reidx rx αa).trans
        (hSa.symm.trans (hS.trans (g_reidx q1 _).symm)))))
    have eA : ∀ᶠ k in base w, βa (rx (rm (q0 k))) = α0 (r1 (rp (q1 k))) :=
      geq.mp ((g_reidx q0 _).trans ((g_reidx rm _).trans ((g_reidx rx βa).trans
        (hAa.symm.trans (hA.trans (g_reidx q1 _).symm)))))
    have hdeq : ∀ {T₁ T₂ : Type} {a : T₁} {b : T₂},
        (⟨T₁, a⟩ : NSA.GermKit.D.{0}) = ⟨T₂, b⟩ → HEq a b := fun h => by cases h; exact HEq.rfl
    have ex : ∀ᶠ k in base w, HEq (xv (rm (q0 k))) (pv (q1 k)) :=
      (geq.mp ((pay_reidx q0 _).trans ((pay_reidx rm _).trans
        (px.choose_spec.choose_spec.trans (hP.trans (pay_reidx q1 _).symm))))).mono fun _ h => hdeq h
    have em : ∀ᶠ k in base w, HEq (mv (q0 k)) (mv0 (r1 (rp (q1 k)))) :=
      (geq.mp ((pay_reidx q0 _).trans
        (pm.choose_spec.choose_spec.trans (hM.trans (pay_reidx q1 _).symm)))).mono fun _ h => hdeq h
    have hinf_heq : ∀ {S₁ S₂ A₁ A₂ : Type} (es : S₁ = S₂) (ea : A₁ = A₂)
        {p₁ : Port S₁ A₁} {p₂ : Port S₂ A₂} {m₁ : Matrix A₁ A₁ K} {m₂ : Matrix A₂ A₂ K},
        HEq p₁ p₂ → HEq m₁ m₂ →
        (⟨Matrix S₁ S₁ K, p₁.infM m₁⟩ : NSA.GermKit.D.{0}) = ⟨Matrix S₂ S₂ K, p₂.infM m₂⟩ := by
      intro S₁ S₂ A₁ A₂ es ea p₁ p₂ m₁ m₂ hp hm
      subst es; subst ea; cases eq_of_heq hp; cases eq_of_heq hm; rfl
    exact geq.mpr ((eS.and (eA.and (ex.and em))).mono fun k ⟨es, ea, hx', hm'⟩ =>
      hinf_heq es ea hx' hm')
  refine ⟨j, _, _, fun k => xv0 (r1 (rp k)), hS, hinf, ?_, ?_⟩
  · rw [hx0]; exact (germ_reidx (r1.comp rp) xv0).symm
  · refine ((eventually_reidx_iff (r1.comp rp) _).mpr ht0).mono fun k hk => ?_
    obtain ⟨f, hf, h0, ha, hb⟩ := hk
    exact ⟨f, hf, h0, ha, fun w i i' => by
      simp only [Port.infM, Port.vary, Matrix.of_apply]
      split_ifs
      · exact hb ..
      · simp [exp_nonneg]⟩

lemma hTag_clears_matrix {K : Amb} [NumberField K] {S : Obj.{0}} [HIdx S] {n : Hy ℕ} [Fits S n]
    {M : HMatrix S S K} {a : Hy ℝ} {c : ℝ}
    (h : HTag M a) (hc : HasSt (a / hnatToReal n) c) :
    Clears n c (Op.ofMatrix (G := Gate) M) := by
  let t : Hy ℝ := a + std (adelicCost K)
  have ht : HasSt (t / hnatToReal n) c := by
    have hst_c : HasSt (std (adelicCost K) / hnatToReal n) 0 := by
      have hnp : 0 < hnatToReal n := cast_pos (Fits.large (S := S) (n := n))
      change Much 2 (std (adelicCost K) / hnatToReal n - 0) 1
      rw [sub_zero]
      intro ⟨m, hm⟩
      let r : ℕ := ⌈|adelicCost K|⌉₊ + 1
      have hle : |adelicCost K| ≤ (2 : ℝ) ^ r :=
        (Nat.le_ceil _).trans (by
          have h1 : (⌈|adelicCost K|⌉₊ : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.le_succ _
          exact h1.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le))
      have h2 : max 2 |(2 : Hy ℝ)| = (2 : Hy ℝ) := by
        have hp : (0 : Hy ℝ) ≤ 2 := by exact_mod_cast (show (0 : ℝ) ≤ 2 by norm_num)
        rw [abs_of_nonneg hp, max_eq_right le_rfl]
      have hstd : |std (adelicCost K)| ≤ (2 : Hy ℝ) ^ r := by
        rw [← std_abs, ← std_two, ← std_pow]; exact std_strictMono.monotone hle
      rw [h2, abs_one, abs_div, abs_of_pos hnp] at hm
      apply Fits.large (S := S) (n := n)
      refine ⟨m + r, ?_⟩
      rw [h2, abs_one, mul_one, abs_of_pos hnp]
      have hmul := (le_div_iff₀ hnp).mp (by
        calc (1 : Hy ℝ) ≤ (2 : Hy ℝ) ^ m * (|std (adelicCost K)| / hnatToReal n) := hm
          _ = ((2 : Hy ℝ) ^ m * |std (adelicCost K)|) / hnatToReal n := by ring)
      calc hnatToReal n ≤ (2 : Hy ℝ) ^ m * |std (adelicCost K)| := by linarith
        _ ≤ (2 : Hy ℝ) ^ m * (2 : Hy ℝ) ^ r :=
            mul_le_mul_of_nonneg_left hstd (pow_nonneg (by exact_mod_cast (show (0 : ℝ) ≤ 2 by norm_num)) _)
        _ = (2 : Hy ℝ) ^ (m + r) := by rw [← pow_add]
    unfold t; rw [add_div]; simpa using HasSt.add hc hst_c
  obtain ⟨j0, α0, mv0, av0, hS0, hM0, ha0, ht0⟩ := h
  have hF0 : (FintObj S).token = GermKit.g j0 (fun k => Fintype (α0 k)) := by
    rw [FintObj, obj₁, Obj.token_ofToken, hS0]; rfl
  have hD0 : (DecEqObj S).token = GermKit.g j0 (fun k => DecidableEq (α0 k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, hS0]; rfl
  obtain ⟨rf, fv, hfv⟩ := exists_pay ((tok_payload (inferInstance : HIdx S).idxFin).trans hF0)
  obtain ⟨rd, dv, hdv⟩ :=
    exists_pay ((tok_payload (inferInstance : HIdx S).idxDec).trans (hD0.trans (g_reidx rf _).symm))
  let j := rd.stage
  let α : Sample → Type := fun k => α0 (rf (rd k))
  let mv : ∀ k, Matrix (α k) (α k) K := fun k => mv0 (rf (rd k))
  let av : Sample → ℝ := fun k => av0 (rf (rd k))
  let fS : ∀ k, Fintype (α k) := fun k => fv (rd k)
  let dS : ∀ k, DecidableEq (α k) := dv
  have hSt : S.token = GermKit.g j α := hS0.trans (g_reidx (rf.comp rd) α0).symm
  have hfS : payload (inferInstance : HIdx S).idxFin = pay j fS :=
    hfv.symm.trans (pay_reidx rd fv).symm
  have hdS : payload (inferInstance : HIdx S).idxDec = pay j dS := hdv.symm
  have hM : payload M = pay j mv := hM0.trans (pay_reidx (rf.comp rd) mv0).symm
  have ha_eq : a = germ j av := ha0.trans (germ_reidx (rf.comp rd) av0).symm
  have ht_ev : ∀ᶠ k in base j, Tag (mv k) (av k) :=
    (eventually_reidx_iff (rf.comp rd) _).mpr ht0
  have hex : ∀ᶠ k in base j,
      0 ≤ av k ∧ ∃ x : K, x ≠ 0 ∧
        (Divisor.arch (av k + adelicCost K)).Cost x ∧
        ∀ i i', (Divisor.arch (av k + adelicCost K)).Cost (x * mv k i i') :=
    ht_ev.mono fun k hk => by letI := fS k; exact clear_tag hk
  let P (k : Sample) := 0 ≤ av k ∧ ∃ x : K, x ≠ 0 ∧
    (Divisor.arch (av k + adelicCost K)).Cost x ∧
    ∀ i i', (Divisor.arch (av k + adelicCost K)).Cost (x * mv k i i')
  let xv : Sample → K := fun k => if hk : P k then hk.2.choose else 1
  let x : Hy K := germ j xv
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [show (0 : Hy K) = germ j (fun _ => (0 : K)) from (germ_const j 0).symm] at h0
    obtain ⟨k, hpk, he⟩ := (hex.and (germ_eq_iff.mp h0)).exists
    have hxv : xv k = hpk.2.choose := dif_pos hpk
    rw [hxv] at he
    exact hpk.2.choose_spec.1 he
  have hX_g : germEquiv K x = GermKit.g j xv := (germEquiv K).apply_symm_apply _
  have ht_g : t = germ j (fun k => av k + adelicCost K) := by
    unfold t
    rw [ha_eq, show std (adelicCost K) = germ j (fun _ => adelicCost K) from
      (germ_const j _).symm, germ_add]
  have ha_nn : 0 ≤ a := by
    rw [ha_eq, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm]
    exact germ_le_iff.mpr (hex.mono fun _ h => h.1)
  have hc0 : 0 ≤ c :=
    (HasSt.le HasSt.zero hc).mpr (by
      intro ⟨m, hm⟩
      have hnn : 0 ≤ a / hnatToReal n :=
        div_nonneg ha_nn (cast_pos (Fits.large (S := S) (n := n))).le
      rw [max_eq_right (sub_nonpos.mpr hnn), abs_zero, mul_zero, abs_one] at hm
      norm_num at hm)
  have hsc_pay := OpExt.scalar_pay (S := S) (G := Gate) hSt hdS hX_g
  have hmul_pay := OpExt.mul_pay hSt hfS hdS hsc_pay (OpExt.ofMatrix_pay hSt hM)
  have hsc_int : (Op.scalar x : Op S K Gate).Integral := by
    refine (OpExt.integral_iff_pay hSt hsc_pay).mpr (hex.mono fun k hpk i i' g₀ => ?_)
    letI := dS k
    have hx_c := (Divisor.cost_arch.mp hpk.2.choose_spec.2.1).1
    have hxv : xv k = hpk.2.choose := dif_pos hpk
    rw [hxv, Matrix.diagonal_apply]
    split_ifs
    · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> [exact hx_c; exact isIntegral_zero]
    · simp [isIntegral_zero]
  have hsc_bdd : OpAlg.Bdd (Op.scalar x : Op S K Gate) t := by
    refine (OpAlg.bdd_iff_pay hSt hsc_pay ht_g).mpr (hex.mono fun k hpk i i' g₀ v => ?_)
    letI := dS k
    have hx_b := (Divisor.cost_arch.mp hpk.2.choose_spec.2.1).2 v
    have hxv : xv k = hpk.2.choose := dif_pos hpk
    rw [hxv, Matrix.diagonal_apply]
    split_ifs
    · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> [exact hx_b; simp [exp_nonneg]]
    · simp [exp_nonneg]
  have hmul_int : (Op.scalar x * Op.ofMatrix (G := Gate) M).Integral := by
    refine (OpExt.integral_iff_pay hSt hmul_pay).mpr (hex.mono fun k hpk i i' g₀ => ?_)
    letI := fS k; letI := dS k
    have hxv : xv k = hpk.2.choose := dif_pos hpk
    rw [hxv, Matrix.diagonal_mul, Matrix.map_apply, MonoidAlgebra.coeff_mul,
      MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    simp only [one_mul, MonoidAlgebra.coeff_single]
    rw [Finsupp.sum_single_index (by simp)]
    split_ifs
    · exact (Divisor.cost_arch.mp (hpk.2.choose_spec.2.2 i i')).1
    · exact isIntegral_zero
  have hmul_bdd : OpAlg.Bdd (Op.scalar x * Op.ofMatrix (G := Gate) M) t := by
    refine (OpAlg.bdd_iff_pay hSt hmul_pay ht_g).mpr (hex.mono fun k hpk i i' g₀ v => ?_)
    letI := fS k; letI := dS k
    have hxv : xv k = hpk.2.choose := dif_pos hpk
    rw [hxv, Matrix.diagonal_mul, Matrix.map_apply, MonoidAlgebra.coeff_mul,
      MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    simp only [one_mul, MonoidAlgebra.coeff_single]
    rw [Finsupp.sum_single_index (by simp)]
    split_ifs
    · exact (Divisor.cost_arch.mp (hpk.2.choose_spec.2.2 i i')).2 v
    · simp [exp_nonneg]
  have hs_g := OpAlg.Bdd.good hsc_bdd
    (OpAlg.finiteSupport_of_pure (OpAlg.pure_scalar x)) hsc_int ht hc0
  have hm_g := OpAlg.Bdd.good hmul_bdd
    (OpAlg.finiteSupport_of_pure (OpAlg.pure_mul (OpAlg.pure_scalar x) (OpAlg.pure_ofMatrix M)))
    hmul_int ht hc0
  exact ⟨x, hx_ne, hs_g.1, hs_g.2, hm_g.1, hm_g.2⟩

lemma hTag_clears {K : Amb} [NumberField K] {S A : Obj.{0}} [HIdx S] [HIdx A]
    {n : Hy ℕ} [Fits S n] {M : HMatrix A A K} {c : ℝ}
    (h : HTag M (hnatToReal n * std c)) (p : HP S A) :
    Clears n c (Op.inflate p (Op.ofMatrix M)) := by
  rw [OpAlg.inflate_ofMatrix]
  refine hTag_clears_matrix (hTag_inflate h p) ?_
  rw [mul_comm, mul_div_cancel_right₀ _ (cast_pos (Fits.large (S := S) (n := n))).ne']
  exact HasSt.of_std c

lemma hTag_rat {K : Amb} [NumberField K] {S A : Obj.{0}} [HIdx S] [HIdx A]
    {n : Hy ℕ} [Fits S n] {M : HMatrix A A K} {a : Hy ℝ}
    (h : HTag M a) (ha : Grow 2 a (hnatToReal n)) (p : HP S A) :
    Op.Rat n (Op.inflate p (Op.ofMatrix (G := Gate) M)) := by
  rw [OpAlg.inflate_ofMatrix]
  have hnn : 0 ≤ a := by
    obtain ⟨j, _, mv, av, _, _, ha0, ht0⟩ := h
    rw [ha0, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm]
    exact germ_le_iff.mpr (ht0.mono fun k ⟨f, hf, h0, hle, _⟩ => (Gr.asum_nonneg hf h0).trans hle)
  have hst := HasSt.of_grow (div_nonneg hnn (cast_pos (Fits.large (S := S) (n := n))).le)
    (by
      obtain ⟨m, hm⟩ := ha
      refine ⟨m, ?_⟩
      have hnp := cast_pos (Fits.large (S := S) (n := n))
      rw [abs_div, abs_of_pos hnp, abs_one, mul_one, div_le_iff₀ hnp]
      simpa [abs_of_pos hnp] using hm)
  exact clears_rat (hTag_clears_matrix (hTag_inflate h p) hst)

end JetsExt

end Conjectures.Bsd.ShaAvJetsComplete
