import Conjectures.Bsd.ShaAvJetsComplete.M09c3OpInflate

/-!
Pure-germ house bounds, cost calculus, `Good`, `Rat`, and `rank` laws on
`Conjectures.Bsd.ShaAvArenaV2.Op`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Op/{House,Cost,Rat,Inverse}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit hiding G
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Filter Classical

namespace OpAlg

variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

/-! ## `Bdd` and `logHouse` -/

def Bdd [NumberField K] (M : Op S K G) (x : Hy ℝ) : Prop :=
  ∃ (j : Stage) (α : Sample → Type) (mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G))
    (xv : Sample → ℝ),
    S.token = g j α ∧ payload M = pay j mv ∧ x = germ j xv ∧
    ∀ᶠ k in base j, ∀ i j' g (v : Arch K), ‖v ((mv k i j').coeff g)‖ ≤ Real.exp (xv k)

lemma bdd_iff_pay [NumberField K] {M : Op S K G} {x : Hy ℝ}
    {j : Stage} {α : Sample → Type} {mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G)}
    {xv : Sample → ℝ}
    (hSt : S.token = g j α) (hM : payload M = pay j mv) (hX : x = germ j xv) :
    Bdd M x ↔ ∀ᶠ k in base j, ∀ i j' g (v : Arch K), ‖v ((mv k i j').coeff g)‖ ≤ Real.exp (xv k) := by
  constructor
  · rintro ⟨j2, α2, mv2, xv2, hS2, hM2, hX2, h⟩
    let jj := j.joint j2
    let r1 := Reidx.grow (Stage.le_joint_left j j2)
    let r2 := Reidx.grow (Stage.le_joint_right j j2)
    have hαeq := g_type_eq (hSt.symm.trans hS2)
    have hmeq := pay_heq_of_eq (hM.symm.trans hM2)
    have hxeq := g_val_eq (show g j xv = g j2 xv2 by simpa [germ] using congrArg (germEquiv ℝ) (hX.symm.trans hX2))
    rw [← eventually_reidx_iff r1]
    refine ((hαeq.and hmeq).and (hxeq.and ((eventually_reidx_iff r2 _).mpr h))).mono
      fun k ⟨⟨ha, _, hm⟩, hx, hk⟩ => ?_
    have : ∀ (β : Type) (e : α (r1 k) = β)
        (a : Matrix (α (r1 k)) (α (r1 k)) (MonoidAlgebra K G))
        (b : Matrix β β (MonoidAlgebra K G)) (c d : ℝ),
        HEq a b → c = d →
        (∀ i j' g (v : Arch K), ‖v ((b i j').coeff g)‖ ≤ Real.exp d) →
        (∀ i j' g (v : Arch K), ‖v ((a i j').coeff g)‖ ≤ Real.exp c) :=
      fun _ e _ _ _ _ hh hc hb => by subst e; cases eq_of_heq hh; subst hc; exact hb
    exact this _ ha _ _ _ _ hm hx hk
  · intro h; exact ⟨j, α, mv, xv, hSt, hM, hX, h⟩

private lemma house_spec [NumberField K] {α : Type} [Finite α]
    (m : Matrix α α (MonoidAlgebra K G)) :
    let s := {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((m i j).coeff g)‖ ≤ Real.exp c}
    0 ≤ sInf s ∧ ∀ i j g (v : Arch K), ‖v ((m i j).coeff g)‖ ≤ Real.exp (sInf s) := by
  intro s
  have hmem : sInf s ∈ s := by
    refine IsClosed.csInf_mem ?_ ?_ ⟨0, fun _ hc => hc.1⟩
    · change IsClosed (Set.Ici (0 : ℝ) ∩ {c : ℝ | ∀ i j g (v : Arch K), ‖v ((m i j).coeff g)‖ ≤ Real.exp c})
      refine IsClosed.inter isClosed_Ici ?_
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun g =>
        isClosed_iInter fun v =>
          isClosed_le (continuous_const : Continuous fun _ : ℝ => ‖v ((m i j).coeff g)‖)
            Real.continuous_exp
    · obtain ⟨M, hM⟩ := Finite.exists_le fun t :
          (Σ i : α, Σ j : α, (m i j).coeff.support) × Arch K =>
          ‖t.2 ((m t.1.1 t.1.2.1).coeff t.1.2.2)‖
      refine ⟨max 0 M, le_max_left _ _, fun i j g v => ?_⟩
      by_cases e : (m i j).coeff g = 0
      · simp [e, Real.exp_nonneg]
      refine le_trans (hM (⟨i, j, g, Finsupp.mem_support_iff.mpr e⟩, v)) ?_
      linarith [Real.add_one_le_exp (max 0 M), le_max_right (0 : ℝ) M]
  exact hmem

lemma bdd_logHouse [NumberField K] (M : Op S K G) : Bdd M M.logHouse := by
  obtain ⟨j, α, fv, _, mv, hSt, hF, _, hM⟩ := op_repr1 M
  refine (bdd_iff_pay hSt hM (OpExt.logHouse_eq_pay hSt hM)).mpr (Eventually.of_forall fun k => ?_)
  letI := fv k
  exact (house_spec (mv k)).2

lemma logHouse_nonneg [NumberField K] (M : Op S K G) : 0 ≤ M.logHouse := by
  obtain ⟨j, α, fv, _, mv, hSt, hF, _, hM⟩ := op_repr1 M
  rw [OpExt.logHouse_eq_pay hSt hM]
  have h0 : (0 : Hy ℝ) = germ j (fun _ => 0) := (germ_const j 0).symm
  rw [h0, germ_le_iff]
  refine Eventually.of_forall fun k => ?_
  letI := fv k
  exact (house_spec (mv k)).1

lemma Bdd.mono [NumberField K] {M : Op S K G} {x y : Hy ℝ} (h : Bdd M x) (hxy : x ≤ y) :
    Bdd M y := by
  obtain ⟨j, α, mv, xv, hSt, hM, hX, hb⟩ := h
  obtain ⟨jy, yv, hy⟩ := g_surj ℝ (germEquiv ℝ y)
  let jj := j.joint jy
  let r1 := Reidx.grow (Stage.le_joint_left j jy)
  let r2 := Reidx.grow (Stage.le_joint_right j jy)
  have hSt' : S.token = g jj (fun k => α (r1 k)) := hSt.trans (g_reidx r1 α).symm
  have hM' : payload M = pay jj (fun k => mv (r1 k)) := hM.trans (pay_reidx r1 mv).symm
  have hX' : x = germ jj (fun k => xv (r1 k)) := hX.trans (germ_reidx r1 xv).symm
  have hY' : y = germ jj (fun k => yv (r2 k)) :=
    ((germEquiv ℝ).injective (by simpa [germ] using hy.symm)).trans (germ_reidx r2 yv).symm
  have hle : ∀ᶠ k in base jj, xv (r1 k) ≤ yv (r2 k) := germ_le_iff.mp (by rwa [← hX', ← hY'])
  refine (bdd_iff_pay hSt' hM' hY').mpr ?_
  refine (((eventually_reidx_iff r1 _).mpr hb).and hle).mono fun k ⟨hbk, hk⟩ i j' g v =>
    (hbk i j' g v).trans (Real.exp_le_exp.mpr hk)

lemma Bdd.logHouse_le [NumberField K] {M : Op S K G} {x : Hy ℝ} (h : Bdd M x) (hx : 0 ≤ x) :
    M.logHouse ≤ x := by
  obtain ⟨j, α, mv, xv, hSt, hM, hX, hb⟩ := h
  rw [OpExt.logHouse_eq_pay hSt hM, hX, germ_le_iff]
  have hx' : ∀ᶠ k in base j, 0 ≤ xv k := germ_le_iff.mp (by
    have h0 : (0 : Hy ℝ) = germ j (fun _ => 0) := (germ_const j 0).symm
    rwa [← h0, ← hX])
  exact (hx'.and hb).mono fun k ⟨h0, hbk⟩ => csInf_le ⟨0, fun _ hc => hc.1⟩ ⟨h0, hbk⟩

lemma logHouse_neg [NumberField K] (M : Op S K G) : (-M).logHouse = M.logHouse := by
  obtain ⟨j, α, _, _, mv, hSt, _, _, hM⟩ := op_repr1 M
  rw [OpExt.logHouse_eq_pay hSt (OpExt.neg_pay hSt hM), OpExt.logHouse_eq_pay hSt hM]
  exact germ_eq_iff.mpr (Eventually.of_forall fun k => by congr 1; ext c; simp)

lemma binary_logHouse_zero [NumberField K] {M : Op S K G} {j : Stage} {α : Sample → Type}
    {mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G)}
    (hSt : S.token = g j α) (hM : payload M = pay j mv)
    (hbin : ∀ᶠ k in base j, ∀ i j' g, (mv k i j').coeff g = 0 ∨ (mv k i j').coeff g = 1) :
    M.logHouse = 0 := by
  have hb : Bdd M (0 : Hy ℝ) :=
    (bdd_iff_pay hSt hM (germ_const j 0).symm).mpr
      (hbin.mono fun k hk i j' g v => by rcases hk i j' g with e | e <;> rw [e] <;> simp)
  exact le_antisymm (hb.logHouse_le le_rfl) (logHouse_nonneg M)

private lemma norm_sum_exp {ι : Type} (s : Finset ι) {f : ι → ℂ} {a b : ℝ}
    (hs : (s.card : ℝ) ≤ Real.exp b) (hf : ∀ i, ‖f i‖ ≤ Real.exp a) :
    ‖∑ i ∈ s, f i‖ ≤ Real.exp (a + b) := by
  refine (norm_sum_le_of_le _ fun i _ => hf i).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)

lemma Bdd.add [NumberField K] {M N : Op S K G} {x y : Hy ℝ}
    (hM : Bdd M x) (hN : Bdd N y) : Bdd (M + N) (max x y + 1) := by
  obtain ⟨j, α, _, _, mv, nv, hSt, _, _, hMv, hNv⟩ := op_repr2 M N
  obtain ⟨jx, xv, hx⟩ := g_surj ℝ (germEquiv ℝ x)
  obtain ⟨jy, yv, hy⟩ := g_surj ℝ (germEquiv ℝ y)
  let jxy := jx.joint jy
  let jj := j.joint jxy
  let r0 := Reidx.grow (Stage.le_joint_left j jxy)
  let rx := (Reidx.grow (Stage.le_joint_left jx jy)).comp (Reidx.grow (Stage.le_joint_right j jxy))
  let ry := (Reidx.grow (Stage.le_joint_right jx jy)).comp (Reidx.grow (Stage.le_joint_right j jxy))
  have hSt' : S.token = g jj (fun k => α (r0 k)) := hSt.trans (g_reidx r0 α).symm
  have hMv' : payload M = pay jj (fun k => mv (r0 k)) := hMv.trans (pay_reidx r0 mv).symm
  have hNv' : payload N = pay jj (fun k => nv (r0 k)) := hNv.trans (pay_reidx r0 nv).symm
  have hX' : x = germ jj (fun k => xv (rx k)) :=
    ((germEquiv ℝ).injective (by simpa [germ] using hx.symm)).trans (germ_reidx rx xv).symm
  have hY' : y = germ jj (fun k => yv (ry k)) :=
    ((germEquiv ℝ).injective (by simpa [germ] using hy.symm)).trans (germ_reidx ry yv).symm
  have hMx := (bdd_iff_pay hSt' hMv' hX').mp hM
  have hNy := (bdd_iff_pay hSt' hNv' hY').mp hN
  have hmax : max x y + 1 = germ jj (fun k => max (xv (rx k)) (yv (ry k)) + 1) := by
    rw [hX', hY', ← germ_add]
    have hm : max (germ jj (fun k => xv (rx k))) (germ jj (fun k => yv (ry k))) =
        germ jj (fun k => max (xv (rx k)) (yv (ry k))) := hyMap₂_germ max jj _ _
    have h1 : (1 : Hy ℝ) = germ jj (fun _ => 1) := (germ_const jj 1).symm
    rw [hm, h1, germ_add]
  refine (bdd_iff_pay hSt' (OpExt.add_pay hSt' hMv' hNv') hmax).mpr ?_
  refine (hMx.and hNy).mono fun k ⟨hm, hn⟩ i j' g v => ?_
  simp only [Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  refine (norm_add_le _ _).trans ((add_le_add (hm i j' g v) (hn i j' g v)).trans ?_)
  rw [Real.exp_add]
  nlinarith [Real.exp_le_exp.mpr (le_max_left (xv (rx k)) (yv (ry k))),
    Real.exp_le_exp.mpr (le_max_right (xv (rx k)) (yv (ry k))),
    Real.add_one_le_exp 1, Real.exp_pos (max (xv (rx k)) (yv (ry k)))]

lemma Bdd.mul [NumberField K] {M N : Op S K G} {x y : Hy ℝ} {s : Finset G}
    (hM : Bdd M x) (hN : Bdd N y) (hs : M.Supported (s : Set G)) :
    Bdd (M * N) (x + y + std (s.card : ℝ) + hlog (hnatToReal (hcard S))) := by
  obtain ⟨j, α, fv, dv, mv, nv, hSt, hF, hD, hMv, hNv⟩ := op_repr2 M N
  obtain ⟨jx, xv, hx⟩ := g_surj ℝ (germEquiv ℝ x)
  obtain ⟨jy, yv, hy⟩ := g_surj ℝ (germEquiv ℝ y)
  let jxy := jx.joint jy
  let jj := j.joint jxy
  let r0 := Reidx.grow (Stage.le_joint_left j jxy)
  let rx := (Reidx.grow (Stage.le_joint_left jx jy)).comp (Reidx.grow (Stage.le_joint_right j jxy))
  let ry := (Reidx.grow (Stage.le_joint_right jx jy)).comp (Reidx.grow (Stage.le_joint_right j jxy))
  have hSt' : S.token = g jj (fun k => α (r0 k)) := hSt.trans (g_reidx r0 α).symm
  have hF' : payload (inferInstance : HIdx S).idxFin = pay jj (fun k => fv (r0 k)) :=
    hF.trans (pay_reidx r0 fv).symm
  have hD' : payload (inferInstance : HIdx S).idxDec = pay jj (fun k => dv (r0 k)) :=
    hD.trans (pay_reidx r0 dv).symm
  have hMv' : payload M = pay jj (fun k => mv (r0 k)) := hMv.trans (pay_reidx r0 mv).symm
  have hNv' : payload N = pay jj (fun k => nv (r0 k)) := hNv.trans (pay_reidx r0 nv).symm
  have hX' : x = germ jj (fun k => xv (rx k)) :=
    ((germEquiv ℝ).injective (by simpa [germ] using hx.symm)).trans (germ_reidx rx xv).symm
  have hY' : y = germ jj (fun k => yv (ry k)) :=
    ((germEquiv ℝ).injective (by simpa [germ] using hy.symm)).trans (germ_reidx ry yv).symm
  have hMx := (bdd_iff_pay hSt' hMv' hX').mp hM
  have hNy := (bdd_iff_pay hSt' hNv' hY').mp hN
  have hSup := (OpExt.supported_iff_pay (s : Set G) hSt' hMv').mp hs
  have hcard' : hcard S = germ jj (fun k => letI := fv (r0 k); Fintype.card (α (r0 k))) := by
    unfold hcard; rw [hSt']
    change germ jj (fun k => Nat.card (α (r0 k))) = _
    exact germ_eq_iff.mpr (Eventually.of_forall fun k => by
      letI := fv (r0 k); exact Nat.card_eq_fintype_card)
  have hlog' : hlog (hnatToReal (hcard S)) =
      germ jj (fun k => letI := fv (r0 k); Real.log (Fintype.card (α (r0 k)) : ℝ)) := by
    rw [hcard', hnatToReal, hyMap_germ]; exact hyMap_germ Real.log jj _
  have hsc' : std (s.card : ℝ) = germ jj (fun _ => (s.card : ℝ)) := (germ_const jj _).symm
  have hbd_eq : x + y + std (s.card : ℝ) + hlog (hnatToReal (hcard S)) =
      germ jj (fun k => xv (rx k) + yv (ry k) + (s.card : ℝ) +
        letI := fv (r0 k); Real.log (Fintype.card (α (r0 k)) : ℝ)) := by
    rw [hX', hY', hsc', hlog', germ_add, germ_add, germ_add]
  refine (bdd_iff_pay hSt' (OpExt.mul_pay hSt' hF' hD' hMv' hNv') hbd_eq).mpr ?_
  refine (hSup.and (hMx.and hNy)).mono fun k ⟨hsk, hm, hn⟩ i j' g v => ?_
  letI := fv (r0 k); letI := dv (r0 k)
  have hne : Nonempty (α (r0 k)) := ⟨i⟩
  have hcoeff_sum : ∀ (f : α (r0.run k) → MonoidAlgebra K G),
      (∑ x : α (r0.run k), f x).coeff g = ∑ x : α (r0.run k), (f x).coeff g := fun f => by
    have hgen : ∀ (t : Finset (α (r0.run k))),
        (∑ x ∈ t, f x).coeff g = ∑ x ∈ t, (f x).coeff g := fun t => by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert x r hx ih =>
        rw [Finset.sum_insert hx, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Finset.sum_insert hx]
    exact hgen Finset.univ
  have hmul : (mv (r0.run k) * nv (r0.run k)) i j' =
      ∑ l : α (r0.run k), mv (r0.run k) i l * nv (r0.run k) l j' := rfl
  rw [hmul, hcoeff_sum, map_sum]
  refine norm_sum_exp Finset.univ (by
    rw [Finset.card_univ, Real.exp_log (by exact_mod_cast Fintype.card_pos)]) fun l => ?_
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, map_sum]
  have hsub : (mv (r0 k) i l).coeff.support ⊆ s := fun g' hg' =>
    hsk i l g' (Finsupp.mem_support_iff.mp hg')
  have hcle : ((mv (r0 k) i l).coeff.support.card : ℝ) ≤ Real.exp (s.card : ℝ) := by
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (by linarith [Real.add_one_le_exp (s.card : ℝ)])
  refine norm_sum_exp _ hcle fun g' => ?_
  rw [map_mul, norm_mul, Real.exp_add]
  exact mul_le_mul (hm i l g' v) (hn l j' (g'⁻¹ * g) v) (norm_nonneg _) (Real.exp_nonneg _)

/-! ## Tiny `Growth` / `HasSt` helpers -/

private lemma hnatToReal_nonneg' (n : Hy ℕ) : 0 ≤ hnatToReal n := by
  obtain ⟨j, nv, hnv⟩ := g_surj ℕ (germEquiv ℕ n)
  have hne : n = germ j nv := (germEquiv ℕ).injective (by simpa [germ] using hnv.symm)
  rw [hne, hnatToReal, hyMap_germ, show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const j 0).symm]
  exact germ_le_iff.mpr (Eventually.of_forall fun k => Nat.cast_nonneg _)

private lemma hasSt_of_div_much {x y : Hy ℝ} (h : Much 2 x y) : HasSt (x / y) 0 := by
  change Much 2 (x / y - std 0) 1
  rw [std_zero, sub_zero]
  intro ⟨m, hm⟩
  apply h
  refine ⟨m, ?_⟩
  have hy_abs : 0 ≤ |y| := abs_nonneg y
  rcases eq_or_lt_of_le hy_abs with hy0 | hyp
  · rw [← hy0]
    exact mul_nonneg (pow_nonneg (by linarith [le_max_left (2 : Hy ℝ) |(2 : Hy ℝ)|]) m) (abs_nonneg x)
  · rw [abs_div, abs_one] at hm
    have hmul := mul_le_mul_of_nonneg_right hm hyp.le
    calc |y| = 1 * |y| := (one_mul _).symm
      _ ≤ max 2 |(2 : Hy ℝ)| ^ m * (|x| / |y|) * |y| := hmul
      _ = max 2 |(2 : Hy ℝ)| ^ m * |x| := by
        rw [mul_assoc, div_mul_cancel₀ _ hyp.ne']

private lemma much_std_of_much_one {y : Hy ℝ} (h : Much 2 (1 : Hy ℝ) y) (c : ℝ) :
    Much 2 (std c) y := by
  intro ⟨m, hm⟩
  apply h
  let k : ℕ := ⌈|c|⌉₊ + 1
  have hcle : |std c| ≤ (2 : Hy ℝ) ^ k := by
    have : |c| ≤ (2 : ℝ) ^ k := by
      have h1 : |c| ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have h2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
      exact h1.trans h2
    rw [← std_abs, ← std_two, ← std_pow]
    exact std_strictMono.monotone this
  refine ⟨m + k, ?_⟩
  have h2 : max 2 |(2 : Hy ℝ)| = (2 : Hy ℝ) := by
    have hpos : (0 : Hy ℝ) ≤ 2 := by exact_mod_cast (show (0 : ℝ) ≤ 2 by norm_num)
    rw [abs_of_nonneg hpos, max_eq_right (le_refl _)]
  rw [h2] at hm ⊢
  rw [abs_one, mul_one, pow_add]
  exact hm.trans (mul_le_mul_of_nonneg_left hcle (pow_nonneg (by
    exact_mod_cast (show (0 : ℝ) ≤ 2 by norm_num)) _))

private lemma hasSt_grow_one {x : Hy ℝ} {a : ℝ} (h : HasSt x a) : Grow 2 x 1 := by
  have hlt : |x - std a| < std 1 := Much.lt_std h one_pos
  have hx : |x| ≤ std (|a| + 1) := by
    have htri : |x| ≤ |x - std a| + |std a| := by
      simpa using abs_add_le (x - std a) (std a)
    rw [std_add, std_abs]
    linarith
  let k : ℕ := ⌈|a| + 1⌉₊ + 1
  refine ⟨k, ?_⟩
  have h2 : max 2 |(2 : Hy ℝ)| = (2 : Hy ℝ) := by
    have hpos : (0 : Hy ℝ) ≤ 2 := by exact_mod_cast (show (0 : ℝ) ≤ 2 by norm_num)
    rw [abs_of_nonneg hpos, max_eq_right (le_refl _)]
  rw [h2, abs_one, mul_one]
  refine hx.trans ?_
  rw [← std_two, ← std_pow]
  refine std_strictMono.monotone ?_
  have h1 : |a| + 1 ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have h2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  exact h1.trans h2

private lemma grow_of_le_div {x y : Hy ℝ} (h0 : 0 ≤ x) (hpos : 0 < y) (h : Grow 2 (x / y) 1) :
    Grow 2 x y := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  rw [abs_of_nonneg h0, abs_of_pos hpos]
  rw [abs_div, abs_of_nonneg h0, abs_of_pos hpos, abs_one, mul_one] at hm
  exact (div_le_iff₀ hpos).mp hm

/-! ## `Good`, `cost`, and `Rat` -/

lemma Good.hasSt [NumberField K] {n : Hy ℕ} {M : Op S K G} (h : M.Good n) :
    HasSt (M.logHouse / hnatToReal n) (M.cost n) := by
  rcases eq_or_lt_of_le (hnatToReal_nonneg' n) with hn0 | hnp
  · rw [← hn0, div_zero]
    rw [Op.cost, ← hn0, div_zero, HasSt.sts_eq HasSt.zero]
    exact HasSt.zero
  · have hdiv : Grow 2 (M.logHouse / hnatToReal n) 1 := by
      obtain ⟨m, hm⟩ := h.bound
      refine ⟨m, ?_⟩
      rw [abs_div, abs_of_nonneg (logHouse_nonneg M), abs_of_pos hnp, abs_one, mul_one]
      rw [abs_of_nonneg (logHouse_nonneg M), abs_of_pos hnp] at hm
      exact (div_le_iff₀ hnp).mpr hm
    exact HasSt.of_grow (div_nonneg (logHouse_nonneg M) hnp.le) hdiv

private lemma almostLE_of_le {a b : Hy ℝ} (h : a ≤ b) : AlmostLE 2 a b := by
  intro ⟨m, hm⟩
  rw [max_eq_right (sub_nonpos.mpr h), abs_zero, mul_zero, abs_one] at hm
  norm_num at hm

lemma Good.cost_nonneg [NumberField K] {n : Hy ℕ} {M : Op S K G} (h : M.Good n) :
    0 ≤ M.cost n :=
  (HasSt.le HasSt.zero (Good.hasSt h)).mpr
    (almostLE_of_le (div_nonneg (logHouse_nonneg M) (hnatToReal_nonneg' n)))

lemma good_zero [NumberField K] {n : Hy ℕ} : (0 : Op S K G).Good n := by
  obtain ⟨j, α, hSt⟩ := obj_single_tok S
  have hl := binary_logHouse_zero hSt (OpExt.zero_pay (K := K) (G := G) hSt) (Eventually.of_forall fun _ _ _ _ => Or.inl (by simp))
  exact ⟨finiteSupport_zero, integral_zero, by rw [hl]; exact ⟨0, by simp⟩⟩

lemma cost_zero [NumberField K] (n : Hy ℕ) : (0 : Op S K G).cost n = 0 := by
  obtain ⟨j, α, hSt⟩ := obj_single_tok S
  rw [Op.cost, binary_logHouse_zero hSt (OpExt.zero_pay (K := K) (G := G) hSt) (Eventually.of_forall fun _ _ _ _ => Or.inl (by simp)), zero_div]
  exact HasSt.sts_eq HasSt.zero

lemma good_one [NumberField K] {n : Hy ℕ} : (1 : Op S K G).Good n := by
  obtain ⟨j, α, _, dv, _, hSt, _, hD, _⟩ := op_repr1 (0 : Op S K G)
  have hl := binary_logHouse_zero hSt (OpExt.one_pay (K := K) (G := G) hSt hD) (Eventually.of_forall fun k i j' g => by
    letI := dv k; rw [Matrix.one_apply]; split_ifs
    · simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> simp
    · left; simp)
  exact ⟨finiteSupport_one, integral_one, by rw [hl]; exact ⟨0, by simp⟩⟩

lemma cost_one [NumberField K] (n : Hy ℕ) : (1 : Op S K G).cost n = 0 := by
  obtain ⟨j, α, _, dv, _, hSt, _, hD, _⟩ := op_repr1 (0 : Op S K G)
  rw [Op.cost, binary_logHouse_zero hSt (OpExt.one_pay (K := K) (G := G) hSt hD) (Eventually.of_forall fun k i j' g => by
    letI := dv k; rw [Matrix.one_apply]; split_ifs
    · simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> simp
    · left; simp), zero_div]
  exact HasSt.sts_eq HasSt.zero

lemma good_gate [NumberField K] {n : Hy ℕ} (g₀ : G) : (Op.gate (S := S) (K := K) g₀).Good n := by
  obtain ⟨j, α, _, dv, _, hSt, _, hD, _⟩ := op_repr1 (0 : Op S K G)
  have hl := binary_logHouse_zero hSt (OpExt.gate_pay (K := K) hSt hD g₀) (Eventually.of_forall fun k i j' g => by
    letI := dv k; rw [Matrix.diagonal_apply]; split_ifs
    · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]; split_ifs <;> simp
    · left; simp)
  exact ⟨finiteSupport_gate g₀, integral_gate g₀, by rw [hl]; exact ⟨0, by simp⟩⟩

lemma cost_gate [NumberField K] (n : Hy ℕ) (g₀ : G) : (Op.gate (S := S) (K := K) g₀).cost n = 0 := by
  obtain ⟨j, α, _, dv, _, hSt, _, hD, _⟩ := op_repr1 (0 : Op S K G)
  rw [Op.cost, binary_logHouse_zero hSt (OpExt.gate_pay (K := K) hSt hD g₀) (Eventually.of_forall fun k i j' g => by
    letI := dv k; rw [Matrix.diagonal_apply]; split_ifs
    · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]; split_ifs <;> simp
    · left; simp), zero_div]
  exact HasSt.sts_eq HasSt.zero

lemma good_mask [NumberField K] {n : Hy ℕ} (p : IPred S) : (Op.mask (K := K) (G := G) p).Good n := by
  obtain ⟨j0, α0, _, dv0, _, hS0, _, hD0, _⟩ := op_repr1 (0 : Op S K G)
  have hP0 : (IPred S).token = g j0 (fun k => α0 k → Prop) := by
    rw [IPred, Arr, obj₂, Obj.token_ofToken, hS0]; rfl
  obtain ⟨r, pv, hpv⟩ := exists_pay ((tok_payload p).trans hP0)
  have hSt : S.token = g r.stage (fun k => α0 (r k)) := hS0.trans (g_reidx r α0).symm
  have hD : payload (inferInstance : HIdx S).idxDec = pay r.stage (fun k => dv0 (r k)) :=
    hD0.trans (pay_reidx r dv0).symm
  have hl := binary_logHouse_zero hSt (OpExt.mask_pay (K := K) (G := G) hSt hD hpv.symm)
    (Eventually.of_forall fun k i j' g => by
      letI := dv0 (r k); rw [Matrix.diagonal_apply]
      by_cases hij : i = j'
      · rw [ite_eq_left hij]
        by_cases hp : pv k i
        · rw [ite_eq_left hp, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
            Finsupp.single_apply]
          split_ifs <;> simp
        · rw [ite_eq_right hp]; left; simp
      · rw [ite_eq_right hij]; left; simp)
  exact ⟨finiteSupport_of_pure (pure_mask p), integral_mask p, by rw [hl]; exact ⟨0, by simp⟩⟩

lemma good_control [NumberField K] {n : Hy ℕ} (fn : Arr S (fixed G)) (hfs : (Op.control (K := K) fn).FiniteSupport) :
    (Op.control (K := K) fn).Good n := by
  obtain ⟨j0, α0, _, dv0, _, hS0, _, hD0, _⟩ := op_repr1 (0 : Op S K G)
  have hT : (Arr S (fixed G)).token = g j0 (fun k => α0 k → G) := by
    rw [Arr, obj₂, Obj.token_ofToken, hS0]; rfl
  obtain ⟨r, gv, hgv⟩ := exists_pay ((tok_payload fn).trans hT)
  have hSt : S.token = g r.stage (fun k => α0 (r k)) := hS0.trans (g_reidx r α0).symm
  have hD : payload (inferInstance : HIdx S).idxDec = pay r.stage (fun k => dv0 (r k)) :=
    hD0.trans (pay_reidx r dv0).symm
  have hl := binary_logHouse_zero hSt (OpExt.control_pay (K := K) hSt hD hgv.symm)
    (Eventually.of_forall fun k i j' g => by
      letI := dv0 (r k); rw [Matrix.diagonal_apply]; split_ifs
      · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]; split_ifs <;> simp
      · left; simp)
  exact ⟨hfs, control_integral fn, by rw [hl]; exact ⟨0, by simp⟩⟩

lemma cost_control [NumberField K] (n : Hy ℕ) (fn : Arr S (fixed G)) :
    (Op.control (K := K) fn).cost n = 0 := by
  obtain ⟨j0, α0, _, dv0, _, hS0, _, hD0, _⟩ := op_repr1 (0 : Op S K G)
  have hT : (Arr S (fixed G)).token = g j0 (fun k => α0 k → G) := by
    rw [Arr, obj₂, Obj.token_ofToken, hS0]; rfl
  obtain ⟨r, gv, hgv⟩ := exists_pay ((tok_payload fn).trans hT)
  have hSt : S.token = g r.stage (fun k => α0 (r k)) := hS0.trans (g_reidx r α0).symm
  have hD : payload (inferInstance : HIdx S).idxDec = pay r.stage (fun k => dv0 (r k)) :=
    hD0.trans (pay_reidx r dv0).symm
  rw [Op.cost, binary_logHouse_zero hSt (OpExt.control_pay (K := K) hSt hD hgv.symm)
    (Eventually.of_forall fun k i j' g => by
      letI := dv0 (r k); rw [Matrix.diagonal_apply]; split_ifs
      · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]; split_ifs <;> simp
      · left; simp), zero_div]
  exact HasSt.sts_eq HasSt.zero

lemma Good.neg [NumberField K] {n : Hy ℕ} {M : Op S K G} (h : M.Good n) : (-M).Good n :=
  ⟨finiteSupport_neg h.supp, integral_neg h.integral, by rw [logHouse_neg]; exact h.bound⟩

lemma Bdd.good_le [NumberField K] {n : Hy ℕ} [Fits S n] {M : Op S K G} {x : Hy ℝ} {b c : ℝ}
    (h : Bdd M x) (hs : M.FiniteSupport) (hi : M.Integral)
    (hx : HasSt (x / hnatToReal n) b) (hc : 0 ≤ c) (hbc : b ≤ c) :
    M.Good n ∧ M.cost n ≤ c := by
  have hn := cast_pos (Fits.large S (n := n))
  have hm : HasSt (max x 0 / hnatToReal n) (max b 0) := by
    rw [← max_div_div_right (hnatToReal_nonneg' n), zero_div]
    exact HasSt.max_eq hx HasSt.zero
  have hle : M.logHouse ≤ max x 0 := (h.mono (le_max_left x 0)).logHouse_le (le_max_right x 0)
  have hg : M.Good n := ⟨hs, hi, by
    refine grow_of_le_div (logHouse_nonneg M) hn ?_
    obtain ⟨m, hm⟩ := hasSt_grow_one hm
    refine ⟨m, ?_⟩
    rw [abs_div, abs_of_nonneg (logHouse_nonneg M), abs_of_pos hn, abs_one, mul_one]
    have hmax_nn : 0 ≤ max x 0 := le_max_right x 0
    have hdiv_le : M.logHouse / hnatToReal n ≤ max x 0 / hnatToReal n :=
      div_le_div_of_nonneg_right hle hn.le
    rw [abs_of_nonneg (div_nonneg hmax_nn hn.le), abs_one, mul_one] at hm
    exact hdiv_le.trans hm⟩
  have hcost : M.cost n ≤ max b 0 :=
    (HasSt.le (Good.hasSt hg) hm).mpr (almostLE_of_le (div_le_div_of_nonneg_right hle hn.le))
  exact ⟨hg, hcost.trans (max_le hbc hc)⟩

lemma Bdd.good [NumberField K] {n : Hy ℕ} [Fits S n] {M : Op S K G} {x : Hy ℝ} {c : ℝ}
    (h : Bdd M x) (hs : M.FiniteSupport) (hi : M.Integral)
    (hx : HasSt (x / hnatToReal n) c) (hc : 0 ≤ c) :
    M.Good n ∧ M.cost n ≤ c :=
  h.good_le hs hi hx hc le_rfl

lemma Good.add_aux [NumberField K] {n : Hy ℕ} [Fits S n] {M N : Op S K G}
    (hM : M.Good n) (hN : N.Good n) :
    (M + N).Good n ∧ (M + N).cost n ≤ max (M.cost n) (N.cost n) := by
  have hn := Fits.large (S := S) (n := n)
  refine ((bdd_logHouse M).add (bdd_logHouse N)).good
    (finiteSupport_add hM.supp hN.supp) (integral_add hM.integral hN.integral)
    (c := max (M.cost n) (N.cost n)) ?_ ((Good.cost_nonneg hM).trans (le_max_left _ _))
  rw [add_div, ← max_div_div_right (hnatToReal_nonneg' n)]
  have hs0 : HasSt ((1 : Hy ℝ) / hnatToReal n) 0 := hasSt_of_div_much hn
  simpa using HasSt.add (HasSt.max_eq (Good.hasSt hM) (Good.hasSt hN)) hs0

lemma Good.add [NumberField K] {n : Hy ℕ} [Fits S n] {M N : Op S K G}
    (hM : M.Good n) (hN : N.Good n) : (M + N).Good n := (Good.add_aux hM hN).1

lemma Good.cost_add_le [NumberField K] {n : Hy ℕ} [Fits S n] {M N : Op S K G}
    (hM : M.Good n) (hN : N.Good n) : (M + N).cost n ≤ max (M.cost n) (N.cost n) :=
  (Good.add_aux hM hN).2

lemma Good.sub [NumberField K] {n : Hy ℕ} [Fits S n] {M N : Op S K G}
    (hM : M.Good n) (hN : N.Good n) : (M - N).Good n := by
  rw [sub_eq_add_neg]; exact Good.add hM (Good.neg hN)

lemma Good.cost_sub_le [NumberField K] {n : Hy ℕ} [Fits S n] {M N : Op S K G}
    (hM : M.Good n) (hN : N.Good n) : (M - N).cost n ≤ max (M.cost n) (N.cost n) := by
  have h1 := Good.cost_add_le hM (Good.neg hN)
  have h2 : (-N).cost n = N.cost n := by rw [Op.cost, Op.cost, logHouse_neg]
  rw [sub_eq_add_neg]; rwa [h2] at h1

lemma Good.mul_aux [NumberField K] {n : Hy ℕ} [Fits S n] {M N : Op S K G}
    (hM : M.Good n) (hN : N.Good n) :
    (M * N).Good n ∧ (M * N).cost n ≤ M.cost n + N.cost n := by
  obtain ⟨s, hs, hMs⟩ := hM.supp
  let fs := hs.toFinset
  have hMs' : M.Supported (fs : Set G) := by simpa [fs] using hMs
  have hn := Fits.large (S := S) (n := n)
  refine ((bdd_logHouse M).mul (bdd_logHouse N) hMs').good
    (finiteSupport_mul hM.supp hN.supp) (integral_mul hM.integral hN.integral)
    (c := M.cost n + N.cost n) ?_ (add_nonneg (Good.cost_nonneg hM) (Good.cost_nonneg hN))
  simp only [add_div]
  have hs1 : HasSt (std (fs.card : ℝ) / hnatToReal n) 0 :=
    hasSt_of_div_much (much_std_of_much_one hn (fs.card : ℝ))
  have hs2 : HasSt (hlog (hnatToReal (hcard S)) / hnatToReal n) 0 :=
    hasSt_of_div_much (Fits.small (S := S) (n := n))
  simpa using HasSt.add (HasSt.add (HasSt.add (Good.hasSt hM) (Good.hasSt hN)) hs1) hs2

lemma Good.mul [NumberField K] {n : Hy ℕ} [Fits S n] {M N : Op S K G}
    (hM : M.Good n) (hN : N.Good n) : (M * N).Good n := (Good.mul_aux hM hN).1

lemma Good.cost_mul_le [NumberField K] {n : Hy ℕ} [Fits S n] {M N : Op S K G}
    (hM : M.Good n) (hN : N.Good n) : (M * N).cost n ≤ M.cost n + N.cost n :=
  (Good.mul_aux hM hN).2

lemma Good.rat [NumberField K] {n : Hy ℕ} {M : Op S K G} (h : M.Good n) : M.Rat n :=
  ⟨1, one_ne_zero, by simpa [scalar_one] using (good_one (S := S) (K := K) (G := G) (n := n)),
    by simpa [scalar_one] using h⟩

lemma rat_zero [NumberField K] {n : Hy ℕ} : (0 : Op S K G).Rat n := Good.rat good_zero
lemma rat_one [NumberField K] {n : Hy ℕ} : (1 : Op S K G).Rat n := Good.rat good_one
lemma rat_gate [NumberField K] {n : Hy ℕ} (g₀ : G) : (Op.gate (S := S) (K := K) g₀).Rat n :=
  Good.rat (good_gate g₀)

lemma Rat.neg [NumberField K] {n : Hy ℕ} {M : Op S K G} (h : M.Rat n) : (-M).Rat n := by
  obtain ⟨x, hx, gx, hm⟩ := h
  exact ⟨x, hx, gx, by rw [mul_neg]; exact Good.neg hm⟩

lemma Rat.add [NumberField K] {n : Hy ℕ} [Fits S n] {M N : Op S K G}
    (hM : M.Rat n) (hN : N.Rat n) : (M + N).Rat n := by
  obtain ⟨x, hx, gx, hm⟩ := hM
  obtain ⟨y, hy, gy, hn⟩ := hN
  refine ⟨x * y, mul_ne_zero hx hy, by rw [scalar_mul]; exact Good.mul gx gy, ?_⟩
  rw [mul_add, scalar_mul, mul_assoc, mul_assoc, (scalar_commute x (Op.scalar y)).left_comm M]
  exact Good.add (Good.mul gy hm) (Good.mul gx hn)

lemma Rat.sub [NumberField K] {n : Hy ℕ} [Fits S n] {M N : Op S K G}
    (hM : M.Rat n) (hN : N.Rat n) : (M - N).Rat n := by
  rw [sub_eq_add_neg]; exact Rat.add hM (Rat.neg hN)

lemma Rat.mul [NumberField K] {n : Hy ℕ} [Fits S n] {M N : Op S K G}
    (hM : M.Rat n) (hN : N.Rat n) : (M * N).Rat n := by
  obtain ⟨x, hx, gx, hm⟩ := hM
  obtain ⟨y, hy, gy, hn⟩ := hN
  refine ⟨x * y, mul_ne_zero hx hy, by rw [scalar_mul]; exact Good.mul gx gy, ?_⟩
  rw [scalar_mul, mul_assoc, (scalar_commute y M).left_comm N, ← mul_assoc]
  exact Good.mul hm hn

end OpAlg

end Conjectures.Bsd.ShaAvJetsComplete
