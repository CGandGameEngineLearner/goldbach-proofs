import Conjectures.Bsd.ShaAvJetsComplete.M09d2OpDiv
import Conjectures.Bsd.ShaAvJetsComplete.M09c3OpInflate

/-!
Prime powers (`qScalar`, `qpow`), `Op.DivAt`, operator rank lemmas,
`OpAlg.Good.local`, `gate_info`, `hpSub_pay`, and `inflate_subport` on
`Conjectures.Bsd.ShaAvArenaV2.Op`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Op/{Power,Division,PortCoeff,Block}.lean
  OAI/NumberTheory/ShaFiniteness (RankOp.lean)
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit hiding G
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.Pas
open Filter Classical

namespace OpAlg

private lemma almostLE_of_le {a b : Hy ℝ} (h : a ≤ b) : AlmostLE 2 a b := by
  intro ⟨m, hm⟩
  rw [max_eq_right (sub_nonpos.mpr h), abs_zero, mul_zero, abs_one] at hm
  norm_num at hm

/-! ## Prime-power scalars `qScalar` and `qpow` -/

section QPow

variable {K : Type} [Field K] [NumberField K] (n : Hy ℕ) (p : Nat.Primes) (d e : ℝ)

private lemma germ_qScalar :
    ∃ (j : Stage) (zv : Sample → ℤ),
      Op.qExponent n p d = germ j zv ∧
      (Op.qScalar (K := K) n p d) = germ j (fun k => (p.val : K) ^ (zv k)) ∧
      qLog n p d = germ j (fun k => (zv k : ℝ) * Real.log p.val) := by
  obtain ⟨j, zv, hzv⟩ := g_surj ℤ (germEquiv ℤ (Op.qExponent n p d))
  have hz : Op.qExponent n p d = germ j zv :=
    (germEquiv ℤ).injective (by simpa [germ] using hzv.symm)
  refine ⟨j, zv, hz, ?_, ?_⟩
  · unfold Op.qScalar
    rw [hz, show std p.val = germ j (fun _ => p.val) from (germ_const j _).symm, hyMap₂_germ]
  · unfold qLog
    rw [hz, hintToReal, hyMap_germ,
      show std (Real.log p.val) = germ j (fun _ => Real.log p.val) from (germ_const j _).symm,
      germ_mul]

private lemma exp_zpow_log (p : Nat.Primes) (k : ℤ) :
    Real.exp ((k : ℝ) * Real.log p.val) = (p.val : ℝ) ^ k := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  rw [← Real.log_zpow, Real.exp_log (zpow_pos hp _)]

lemma qScalar_ne_zero : (Op.qScalar n p d : Hy K) ≠ 0 := by
  obtain ⟨j, zv, _, hq, _⟩ := germ_qScalar (K := K) n p d
  rw [hq, show (0 : Hy K) = germ j (fun _ => 0) from (germ_const j 0).symm]
  intro heq
  obtain ⟨_, hk⟩ := (germ_eq_iff.mp heq).exists
  exact zpow_ne_zero (zv _) (by exact_mod_cast p.property.ne_zero) hk

lemma qScalar_zero : (Op.qScalar n p 0 : Hy K) = 1 := by
  obtain ⟨j, zv, hz, hq, _⟩ := germ_qScalar (K := K) n p 0
  rw [map_zero] at hz
  have h0 : ∀ᶠ k in base j, zv k = 0 :=
    germ_eq_iff.mp (hz.symm.trans (germ_const j 0).symm)
  rw [hq, show (1 : Hy K) = germ j (fun _ => (1 : K)) from (germ_const j 1).symm]
  exact germ_eq_iff.mpr (h0.mono fun k hk => by rw [hk, zpow_zero])

lemma qScalar_add :
    (Op.qScalar n p (d + e) : Hy K) = Op.qScalar n p d * Op.qScalar n p e := by
  obtain ⟨j1, z1, hz1⟩ := g_surj ℤ (germEquiv ℤ (Op.qExponent n p d))
  obtain ⟨j2, z2, hz2⟩ := g_surj ℤ (germEquiv ℤ (Op.qExponent n p e))
  let j := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have h1 : Op.qExponent n p d = germ j (fun k => z1 (r1 k)) :=
    ((germEquiv ℤ).injective (by simpa [germ] using hz1.symm)).trans (germ_reidx r1 z1).symm
  have h2 : Op.qExponent n p e = germ j (fun k => z2 (r2 k)) :=
    ((germEquiv ℤ).injective (by simpa [germ] using hz2.symm)).trans (germ_reidx r2 z2).symm
  have h12 : Op.qExponent n p (d + e) = germ j (fun k => z1 (r1 k) + z2 (r2 k)) := by
    rw [map_add, h1, h2, germ_add]
  have hq : ∀ (x : ℝ) (zv : Sample → ℤ), Op.qExponent n p x = germ j zv →
      Op.qScalar (K := K) n p x = germ j (fun k => (p.val : K) ^ (zv k)) := fun x zv hxz => by
    unfold Op.qScalar
    rw [hxz, show std p.val = germ j (fun _ => p.val) from (germ_const j _).symm, hyMap₂_germ]
  rw [hq (d + e) _ h12, hq d _ h1, hq e _ h2, germ_mul]
  exact germ_eq_iff.mpr (Eventually.of_forall fun k =>
    zpow_add₀ (by exact_mod_cast p.property.ne_zero) _ _)

lemma qScalar_neg : (Op.qScalar n p (-d) : Hy K) = (Op.qScalar n p d)⁻¹ := by
  obtain ⟨j, zv, hz, hq, _⟩ := germ_qScalar (K := K) n p d
  have hzn : Op.qExponent n p (-d) = germ j (fun k => -zv k) := by
    rw [map_neg, hz, germ_neg]
  have hqn : Op.qScalar (K := K) n p (-d) = germ j (fun k => (p.val : K) ^ (-zv k)) := by
    unfold Op.qScalar
    rw [hzn, show std p.val = germ j (fun _ => p.val) from (germ_const j _).symm, hyMap₂_germ]
  rw [hqn, hq]
  have hinv : (germ j (fun k => (p.val : K) ^ (zv k)))⁻¹ =
      germ j (fun k => ((p.val : K) ^ (zv k))⁻¹) := hyMap_germ Inv.inv j _
  rw [hinv]
  exact germ_eq_iff.mpr (Eventually.of_forall fun k => zpow_neg _ _)

lemma qScalar_arch_germ :
    ∃ (j : Stage) (xv : Sample → K) (cv : Sample → ℝ),
      Op.qScalar (K := K) n p d = germ j xv ∧
      qLog n p d = germ j cv ∧
      ∀ k (v : Arch K), ‖v (xv k)‖ = Real.exp (cv k) := by
  obtain ⟨j, zv, _, hq, hl⟩ := germ_qScalar (K := K) n p d
  refine ⟨j, _, _, hq, hl, fun k v => ?_⟩
  rw [exp_zpow_log, map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast]

lemma qScalar_hIntegral {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n))
    (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    ∃ (j : Stage) (xv : Sample → K),
      Op.qScalar (K := K) n p d = germ j xv ∧ ∀ᶠ k in base j, IsIntegral ℤ (xv k) := by
  obtain ⟨j, zv, hz, hq, _⟩ := germ_qScalar (K := K) n p d
  have hpos : ∀ᶠ k in base j, 0 ≤ zv k := by
    rcases hd.eq_or_lt with rfl | hlt
    · rw [map_zero] at hz
      exact (germ_eq_iff.mp (hz.symm.trans (germ_const j 0).symm)).mono fun k hk => hk.ge
    · have hst := qExponent_hasSt hn p d
      have hgt : 0 < d / Real.log p.val := div_pos hlt (prime_log_pos p)
      have hlt_std := Much.lt_std hst hgt
      change |hintToReal (Op.qExponent n p d) / hnatToReal n - std (d / Real.log p.val)| <
        std (d / Real.log p.val) at hlt_std
      have hpos_div : (0 : Hy ℝ) < hintToReal (Op.qExponent n p d) / hnatToReal n := by
        linarith [(abs_lt.mp hlt_std).1]
      have hge0 : (0 : Hy ℝ) ≤ hintToReal (Op.qExponent n p d) := by
        have hnp : 0 < hnatToReal n := cast_pos hn
        exact ((div_nonneg_iff.mp hpos_div.le).resolve_right (fun h => not_lt_of_ge h.2 hnp)).1
      rw [hz, hintToReal, hyMap_germ,
        show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm] at hge0
      exact (germ_le_iff.mp hge0).mono fun k hk => by exact_mod_cast hk
  refine ⟨j, _, hq, hpos.mono fun k hk => ?_⟩
  rw [← Int.toNat_of_nonneg hk, zpow_natCast]
  exact (isIntegral_natCast _).pow _

end QPow

/-! ## `Op.qpow` ring laws & `Op.DivAt` -/

section OpQPow

variable {S : Obj.{0}} {K G : Type} [Field K] [NumberField K] [Group G] [HIdx S]
variable (n : Hy ℕ) (p : Nat.Primes) (d e : ℝ)

lemma qpow_commute (A : Op S K G) : Commute (Op.qpow n p d) A :=
  scalar_commute _ _

lemma qpow_zero : Op.qpow (S := S) (K := K) (G := G) n p 0 = 1 := by
  rw [Op.qpow, qScalar_zero, scalar_one]

lemma qpow_add :
    Op.qpow (S := S) (K := K) (G := G) n p (d + e) = Op.qpow n p d * Op.qpow n p e := by
  rw [Op.qpow, qScalar_add, scalar_mul]; rfl

lemma qpow_neg_mul : Op.qpow (S := S) (K := K) (G := G) n p (-d) * Op.qpow n p d = 1 := by
  rw [← qpow_add, neg_add_cancel, qpow_zero]

lemma qpow_mul_neg : Op.qpow (S := S) (K := K) (G := G) n p d * Op.qpow n p (-d) = 1 := by
  rw [← qpow_add, add_neg_cancel, qpow_zero]

lemma divAt_zero {q : Nat.Primes} {v : FinEmb K q} :
    Op.DivAt n v d (0 : Op S K G) := by
  rw [Op.DivAt, mul_zero]
  exact integralAt_zero (S := S) (K := K) (G := G) v

lemma divAt_zero_iff {q : Nat.Primes} {v : FinEmb K q} {A : Op S K G} :
    Op.DivAt n v 0 A ↔ Op.IntegralAt v A := by
  rw [Op.DivAt, neg_zero, qpow_zero, one_mul]

lemma divAt_add {q : Nat.Primes} {v : FinEmb K q} {A B : Op S K G}
    (h : Op.DivAt n v d A) (k : Op.DivAt n v d B) : Op.DivAt n v d (A + B) := by
  rw [Op.DivAt, mul_add]; exact integralAt_add h k

lemma divAt_neg {q : Nat.Primes} {v : FinEmb K q} {A : Op S K G}
    (h : Op.DivAt n v d A) : Op.DivAt n v d (-A) := by
  rw [Op.DivAt, mul_neg]; exact integralAt_neg h

lemma divAt_sub {q : Nat.Primes} {v : FinEmb K q} {A B : Op S K G}
    (h : Op.DivAt n v d A) (k : Op.DivAt n v d B) : Op.DivAt n v d (A - B) := by
  rw [Op.DivAt, mul_sub]; exact integralAt_sub h k

lemma divAt_mul {q : Nat.Primes} {v : FinEmb K q} {A B : Op S K G}
    (h : Op.DivAt n v d A) (k : Op.DivAt n v e B) : Op.DivAt n v (d + e) (A * B) := by
  rw [Op.DivAt, neg_add, qpow_add, mul_assoc, (qpow_commute n q _ A).left_comm B, ← mul_assoc]
  exact integralAt_mul h k

lemma divAt_mul_left {q : Nat.Primes} {v : FinEmb K q} {A B : Op S K G}
    (h : Op.DivAt n v d B) (k : Op.IntegralAt v A) : Op.DivAt n v d (A * B) := by
  simpa only [zero_add] using divAt_mul n 0 d (divAt_zero_iff n |>.mpr k) h

lemma divAt_mul_right {q : Nat.Primes} {v : FinEmb K q} {A B : Op S K G}
    (h : Op.DivAt n v d A) (k : Op.IntegralAt v B) : Op.DivAt n v d (A * B) := by
  simpa only [add_zero] using divAt_mul n d 0 h (divAt_zero_iff n |>.mpr k)

lemma integral_qpow_op [Fits S n] {d : ℝ} (hd : 0 ≤ d) :
    Op.Integral (Op.qpow (S := S) (K := K) (G := G) n p d) := by
  obtain ⟨j0, α0, _, dS0, _, hS0, _, hdS0, _⟩ := op_repr1 (0 : Op S K G)
  obtain ⟨jq, xv, hxq, hxi⟩ := qScalar_hIntegral (K := K) (Fits.large (S := S) (n := n)) p hd
  let j := j0.joint jq
  let r0 := Reidx.grow (Stage.le_joint_left j0 jq)
  let rq := Reidx.grow (Stage.le_joint_right j0 jq)
  have hSt : S.token = GermKit.g j (fun k => α0 (r0 k)) := hS0.trans (g_reidx r0 α0).symm
  have hdS : payload (inferInstance : HIdx S).idxDec = pay j (fun k => dS0 (r0 k)) :=
    hdS0.trans (pay_reidx r0 dS0).symm
  have hX : germEquiv K (Op.qScalar (K := K) n p d) = GermKit.g j (fun k => xv (rq k)) := by
    rw [hxq]
    have e : germ jq xv = germ j (fun k => xv (rq k)) := (germ_reidx rq xv).symm
    rw [e]; simp [germ]
  refine (OpExt.integral_iff_pay hSt (OpExt.scalar_pay hSt hdS hX)).mpr ?_
  refine ((eventually_reidx_iff rq _).mpr hxi).mono fun k hk i i' g₀ => ?_
  letI := dS0 (r0 k)
  rw [Matrix.diagonal_apply]
  split_ifs
  · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> [exact hk; exact isIntegral_zero]
  · simp [isIntegral_zero]

lemma divAt_mono [Fits S n] {q : Nat.Primes} {v : FinEmb K q} {A : Op S K G}
    (h : Op.DivAt n v d A) (he : e ≤ d) : Op.DivAt n v e A := by
  rw [Op.DivAt, show -e = d - e + -d by ring, qpow_add, mul_assoc]
  exact integralAt_mul (integral_to_integralAt v (integral_qpow_op n q (sub_nonneg.mpr he))) h

lemma divAt_integralAt [Fits S n] {q : Nat.Primes} {v : FinEmb K q} {A : Op S K G}
    (h : Op.DivAt n v d A) (hd : 0 ≤ d) : Op.IntegralAt v A :=
  (divAt_zero_iff n).mp (divAt_mono n d 0 h hd)

end OpQPow

/-! ## Operator Rank Lemmas -/

section Rank

variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

private lemma rawRank_le_hcard (A : Op S K G) :
    0 ≤ hnatToReal A.rawRank / hnatToReal (hcard S) ∧
    hnatToReal A.rawRank / hnatToReal (hcard S) ≤ 1 := by
  obtain ⟨j, α, fS, _, mv, hSt, hfS, _, hM⟩ := op_repr1 A
  have hr : A.rawRank = germ j (fun k => letI := fS k; ((mv k).map (fun a => a.coeff 1)).rank) :=
    OpExt.rawRank_eq_pay hSt hfS hM
  have hc : hcard S = germ j (fun k => letI := fS k; Fintype.card (α k)) := by
    unfold hcard; rw [hSt]
    change germ j (fun k => Nat.card (α k)) = _
    exact germ_eq_iff.mpr (Eventually.of_forall fun k => by
      letI := fS k; exact Nat.card_eq_fintype_card)
  rw [hr, hc, hnatToReal, hnatToReal, hyMap_germ, hyMap_germ, germ_div]
  constructor
  · rw [show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm]
    exact germ_le_iff.mpr (Eventually.of_forall fun _ => by positivity)
  · rw [show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const j 1).symm]
    refine germ_le_iff.mpr (Eventually.of_forall fun k => ?_)
    letI := fS k
    by_cases hz : Fintype.card (α k) = 0
    · simp [hz]
    · apply div_le_one_of_le₀ _ (by positivity)
      exact_mod_cast Matrix.rank_le_card_width _

lemma rank_hasSt (A : Op S K G) :
    HasSt (hnatToReal A.rawRank / hnatToReal (hcard S)) A.rank := by
  obtain ⟨h0, h1⟩ := rawRank_le_hcard A
  have hg : Grow 2 (hnatToReal A.rawRank / hnatToReal (hcard S)) (1 : Hy ℝ) := ⟨0, by
    have h2 : max 2 |(2 : Hy ℝ)| = (2 : Hy ℝ) := by
      have hp : (0 : Hy ℝ) ≤ 2 := by exact_mod_cast (show (0 : ℝ) ≤ 2 by norm_num)
      rw [abs_of_nonneg hp, max_eq_right le_rfl]
    rw [pow_zero, one_mul, abs_one, abs_of_nonneg h0]; exact h1⟩
  exact HasSt.of_grow h0 hg

lemma rank_nonneg (A : Op S K G) : 0 ≤ A.rank :=
  (HasSt.le HasSt.zero (rank_hasSt A)).mpr (almostLE_of_le (rawRank_le_hcard A).1)

lemma rank_le_one (A : Op S K G) : A.rank ≤ 1 :=
  (HasSt.le (rank_hasSt A) HasSt.one).mpr (almostLE_of_le (rawRank_le_hcard A).2)

lemma rank_mono {A B : Op S K G} (h : A.rawRank ≤ B.rawRank) : A.rank ≤ B.rank := by
  obtain ⟨j, α, fS, _, mv, nv, hSt, hfS, _, hM, hN⟩ := op_repr2 A B
  have h1 : A.rawRank = germ j (fun k => letI := fS k; ((mv k).map (fun a => a.coeff 1)).rank) :=
    OpExt.rawRank_eq_pay hSt hfS hM
  have h2 : B.rawRank = germ j (fun k => letI := fS k; ((nv k).map (fun a => a.coeff 1)).rank) :=
    OpExt.rawRank_eq_pay hSt hfS hN
  have hc : hcard S = germ j (fun k => letI := fS k; Fintype.card (α k)) := by
    unfold hcard; rw [hSt]
    change germ j (fun k => Nat.card (α k)) = _
    exact germ_eq_iff.mpr (Eventually.of_forall fun k => by
      letI := fS k; exact Nat.card_eq_fintype_card)
  refine (HasSt.le (rank_hasSt A) (rank_hasSt B)).mpr (almostLE_of_le ?_)
  rw [h1, h2] at h ⊢
  rw [hc, hnatToReal, hnatToReal, hnatToReal, hyMap_germ, hyMap_germ, hyMap_germ, germ_div, germ_div]
  refine germ_le_iff.mpr ((germ_le_iff.mp h).mono fun k hk => ?_)
  letI := fS k
  exact div_le_div_of_nonneg_right (by exact_mod_cast hk) (by positivity)

lemma rank_empty : (0 : Op S K G).rank ≤ 0 := by
  obtain ⟨j, α, fS, _, _, hSt, hfS, _, _⟩ := op_repr1 (0 : Op S K G)
  have h0 : (0 : Op S K G).rawRank = 0 := by
    rw [OpExt.rawRank_eq_pay hSt hfS (OpExt.zero_pay hSt),
      show (0 : Hy ℕ) = germ j (fun _ => (0 : ℕ)) from (germ_const j 0).symm]
    refine germ_eq_iff.mpr (Eventually.of_forall fun k => ?_)
    letI := fS k
    have hz : (0 : Matrix (α k) (α k) (MonoidAlgebra K G)).map (fun a => a.coeff 1) = 0 := by
      ext; simp
    simp [hz]
  refine (HasSt.le (rank_hasSt (0 : Op S K G)) HasSt.zero).mpr (almostLE_of_le ?_)
  rw [h0, show hnatToReal (0 : Hy ℕ) = 0 from by
    rw [show (0 : Hy ℕ) = germ j (fun _ => (0 : ℕ)) from (germ_const j 0).symm,
      hnatToReal, hyMap_germ]; exact germ_const j 0, zero_div]

lemma rank_add_le (A B : Op S K G) : (A + B).rank ≤ A.rank + B.rank := by
  obtain ⟨j, α, fS, _, mv, nv, hSt, hfS, _, hM, hN⟩ := op_repr2 A B
  have hAB : (A + B).rawRank ≤ A.rawRank + B.rawRank := by
    rw [OpExt.rawRank_eq_pay hSt hfS (OpExt.add_pay hSt hM hN),
      OpExt.rawRank_eq_pay hSt hfS hM, OpExt.rawRank_eq_pay hSt hfS hN, germ_add]
    refine germ_le_iff.mpr (Eventually.of_forall fun k => ?_)
    letI := fS k
    have hm : (mv k + nv k).map (fun a => a.coeff 1) =
        (mv k).map (fun a => a.coeff 1) + (nv k).map (fun a => a.coeff 1) := by
      ext; simp
    rw [hm]
    let MA := (mv k).map (fun a => a.coeff 1)
    let MB := (nv k).map (fun a => a.coeff 1)
    have hle_sub : LinearMap.range (MA + MB).mulVecLin ≤
        LinearMap.range MA.mulVecLin ⊔ LinearMap.range MB.mulVecLin := by
      rintro _ ⟨v, rfl⟩
      have hadd : (MA + MB).mulVecLin v = MA.mulVecLin v + MB.mulVecLin v := by
        ext i; simp [Matrix.mulVecLin_apply, Matrix.add_mulVec]
      rw [hadd]
      exact Submodule.add_mem_sup
        (LinearMap.mem_range_self MA.mulVecLin v) (LinearMap.mem_range_self MB.mulVecLin v)
    have hsup : Module.finrank K (LinearMap.range MA.mulVecLin ⊔ LinearMap.range MB.mulVecLin :
        Submodule K (α k → K)) ≤
        Module.finrank K (LinearMap.range MA.mulVecLin) +
        Module.finrank K (LinearMap.range MB.mulVecLin) := by
      have := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range MA.mulVecLin) (LinearMap.range MB.mulVecLin)
      omega
    exact (Submodule.finrank_mono hle_sub).trans hsup
  have hc : hcard S = germ j (fun k => letI := fS k; Fintype.card (α k)) := by
    unfold hcard; rw [hSt]
    change germ j (fun k => Nat.card (α k)) = _
    exact germ_eq_iff.mpr (Eventually.of_forall fun k => by
      letI := fS k; exact Nat.card_eq_fintype_card)
  refine (HasSt.le (rank_hasSt (A + B)) (HasSt.add (rank_hasSt A) (rank_hasSt B))).mpr
    (almostLE_of_le ?_)
  rw [← add_div]
  have hrAB := OpExt.rawRank_eq_pay hSt hfS (OpExt.add_pay hSt hM hN)
  have hrA := OpExt.rawRank_eq_pay hSt hfS hM
  have hrB := OpExt.rawRank_eq_pay hSt hfS hN
  have hAB_ev : ∀ᶠ k in base j,
      (letI := fS k; ((mv k + nv k).map (fun a => a.coeff 1)).rank) ≤
      (letI := fS k; ((mv k).map (fun a => a.coeff 1)).rank) +
      (letI := fS k; ((nv k).map (fun a => a.coeff 1)).rank) :=
    germ_le_iff.mp (by rw [← germ_add, ← hrAB, ← hrA, ← hrB]; exact hAB)
  have hsum : hnatToReal (A + B).rawRank ≤ hnatToReal A.rawRank + hnatToReal B.rawRank := by
    rw [hrAB, hrA, hrB, hnatToReal, hnatToReal, hnatToReal,
      hyMap_germ, hyMap_germ, hyMap_germ, germ_add]
    exact germ_le_iff.mpr (hAB_ev.mono fun k hk => by
      letI := fS k
      exact_mod_cast hk)
  have hc0 : 0 ≤ hnatToReal (hcard S) := by
    have h0 : (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) := (germ_const j 0).symm
    rw [hc, hnatToReal, hyMap_germ, h0]
    exact germ_le_iff.mpr (Eventually.of_forall fun _ => by positivity)
  exact div_le_div_of_nonneg_right hsum hc0

lemma pure_rank_mul_le_right {A B : Op S K G} (hA : A.Pure) (hB : B.Pure) :
    (A * B).rank ≤ B.rank := by
  obtain ⟨j, α, fS, dS, mv, nv, hSt, hfS, hdS, hM, hN⟩ := op_repr2 A B
  have hA' : ∀ᶠ k in base j, ∀ i i' (g₀ : G), g₀ ≠ 1 → (mv k i i').coeff g₀ = 0 := by
    have h := (OpExt.supported_iff_pay {1} hSt hM).mp hA
    exact h.mono fun k hk i i' g₀ hg => by
      by_contra hnz; exact hg (Set.mem_singleton_iff.mp (hk i i' g₀ hnz))
  have hB' : ∀ᶠ k in base j, ∀ i i' (g₀ : G), g₀ ≠ 1 → (nv k i i').coeff g₀ = 0 := by
    have h := (OpExt.supported_iff_pay {1} hSt hN).mp hB
    exact h.mono fun k hk i i' g₀ hg => by
      by_contra hnz; exact hg (Set.mem_singleton_iff.mp (hk i i' g₀ hnz))
  refine rank_mono ?_
  rw [OpExt.rawRank_eq_pay hSt hfS (OpExt.mul_pay hSt hfS hdS hM hN),
    OpExt.rawRank_eq_pay hSt hfS hN]
  refine germ_le_iff.mpr ((hA'.and hB').mono fun k ⟨ha, hb⟩ => ?_)
  letI := fS k; letI := dS k
  have hm : (mv k * nv k).map (fun a => a.coeff 1) =
      (mv k).map (fun a => a.coeff 1) * (nv k).map (fun a => a.coeff 1) := by
    ext i i'
    simp only [Matrix.map_apply, Matrix.mul_apply]
    have hcsum : ∀ (t : Finset (α k)) (f : α k → MonoidAlgebra K G),
        (∑ l ∈ t, f l).coeff 1 = ∑ l ∈ t, (f l).coeff 1 := fun t f => by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih, MonoidAlgebra.coeff_add]
    rw [hcsum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hma : mv k i l = MonoidAlgebra.single (1 : G) ((mv k i l).coeff 1) := by
      refine MonoidAlgebra.ext (Finsupp.ext fun g₀ => ?_)
      change (mv k i l).coeff g₀ = (MonoidAlgebra.single (1 : G) ((mv k i l).coeff 1)).coeff g₀
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hg : g₀ = 1
      · subst hg; simp
      · simp [Ne.symm hg, ha i l g₀ hg]
    have hnb : nv k l i' = MonoidAlgebra.single (1 : G) ((nv k l i').coeff 1) := by
      refine MonoidAlgebra.ext (Finsupp.ext fun g₀ => ?_)
      change (nv k l i').coeff g₀ = (MonoidAlgebra.single (1 : G) ((nv k l i').coeff 1)).coeff g₀
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hg : g₀ = 1
      · subst hg; simp
      · simp [Ne.symm hg, hb l i' g₀ hg]
    rw [hma, hnb, MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, Finsupp.single_eq_same]
  rw [hm]
  exact Matrix.rank_mul_le_right _ _

lemma rank_inflate {A : Obj.{0}} [HIdx A] [Nonempty S] [Nonempty A]
    (x : HP S A) (M : Op A K G) : (Op.inflate x M).rank = M.rank := by
  obtain ⟨j, α, β, fS, _, fA, _, xv, mv, hSt, hAt, hfS, _, hfA, _, hX, hM⟩ := inflate_repr x M
  have hcA_eq : hcard A = germ j (fun k => letI := fA k; Fintype.card (β k)) := by
    unfold hcard; rw [hAt]
    change germ j (fun k => Nat.card (β k)) = _
    exact germ_eq_iff.mpr (Eventually.of_forall fun k => by
      letI := fA k; exact Nat.card_eq_fintype_card)
  have hcS_eq : hcard S = germ j (fun k => letI := fS k; Fintype.card (α k)) := by
    unfold hcard; rw [hSt]
    change germ j (fun k => Nat.card (α k)) = _
    exact germ_eq_iff.mpr (Eventually.of_forall fun k => by
      letI := fS k; exact Nat.card_eq_fintype_card)
  have hneA : ∀ᶠ k in base j, 0 < (letI := fA k; Fintype.card (β k)) := by
    obtain ⟨a0⟩ := ‹Nonempty A›
    obtain ⟨ra, av, _⟩ := exists_pay ((tok_payload a0).trans hAt)
    rw [← eventually_reidx_iff ra]
    exact Eventually.of_forall fun k => by
      letI := fA (ra k)
      exact Fintype.card_pos_iff.mpr ⟨av k⟩
  have hneS : ∀ᶠ k in base j, 0 < (letI := fS k; Fintype.card (α k)) := by
    obtain ⟨s0⟩ := ‹Nonempty S›
    obtain ⟨rs, sv, _⟩ := exists_pay ((tok_payload s0).trans hSt)
    rw [← eventually_reidx_iff rs]
    exact Eventually.of_forall fun k => by
      letI := fS (rs k)
      exact Fintype.card_pos_iff.mpr ⟨sv k⟩
  unfold Op.rank
  congr 1
  have hr := rawRank_inflate x M
  rw [OpExt.rawRank_eq_pay hSt hfS (OpExt.inflate_pay hSt hAt hX hM),
    OpExt.rawRank_eq_pay hAt hfA hM, hcA_eq, hcS_eq] at hr ⊢
  rw [germ_mul, germ_mul] at hr
  rw [hnatToReal, hnatToReal, hnatToReal, hnatToReal, hyMap_germ, hyMap_germ, hyMap_germ, hyMap_germ,
    germ_div, germ_div]
  refine germ_eq_iff.mpr (((germ_eq_iff.mp hr).and (hneA.and hneS)).mono fun k ⟨hrr, ha, hs⟩ => ?_)
  letI := fS k; letI := fA k
  have ha' : (Fintype.card (β k) : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hs' : (Fintype.card (α k) : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [div_eq_div_iff hs' ha']
  exact_mod_cast hrr

end Rank

/-! ## `Op.Good.local`, `gate_info`, `hpSub_pay`, `inflate_subport` -/

section Extra

variable {S A : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

lemma Good.local [NumberField K] {n : Hy ℕ} {M : Op S K G}
    (h : M.Good n) {q : Nat.Primes} (v : FinEmb K q) : M.Local v :=
  ⟨h.supp, integral_to_integralAt v h.integral⟩

lemma raw_local_zero {q : Nat.Primes} (v : FinEmb K q) : (0 : Op S K G).Local v :=
  local_zero v

lemma raw_local_sum {ι : Type*} (s : Finset ι) {f : ι → Op S K G}
    {q : Nat.Primes} {v : FinEmb K q} (h : ∀ i ∈ s, (f i).Local v) :
    (∑ i ∈ s, f i).Local v :=
  local_sum s f h

lemma gate_info (g₀ : G) :
    IsUnit (Op.gate g₀ : Op S K G) ∧
    Ring.inverse (Op.gate g₀ : Op S K G) = Op.gate g₀⁻¹ := by
  have h1 : Op.gate g₀ * Op.gate g₀⁻¹ = (1 : Op S K G) := by
    rw [← gate_mul, mul_inv_cancel, gate_one]
  have h2 : Op.gate g₀⁻¹ * Op.gate g₀ = (1 : Op S K G) := by
    rw [← gate_mul, inv_mul_cancel, gate_one]
  let u : (Op S K G)ˣ := ⟨Op.gate g₀, Op.gate g₀⁻¹, h1, h2⟩
  exact ⟨u.isUnit, Ring.inverse_unit u⟩

private lemma port_sub_heq {S₁ S₂ A₁ A₂ B₁ B₂ : Type}
    {x₁ : Port S₁ A₁} {x₂ : Port S₂ A₂} {y₁ : Port A₁ B₁} {y₂ : Port A₂ B₂}
    (eS : S₁ = S₂) (eA : A₁ = A₂) (eB : B₁ = B₂)
    (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) : HEq (x₁.sub y₁) (x₂.sub y₂) := by
  subst eS; subst eA; subst eB
  cases eq_of_heq hx; cases eq_of_heq hy
  exact HEq.rfl

private lemma port_sub_infM {α β γ R : Type} [Zero R]
    (p : Port α β) (q : Port β γ) (M : Matrix γ γ R) :
    (p.sub q).infM M = p.infM (q.infM M) := by
  ext s t
  simp only [Port.infM, Port.vary, Port.sub, Matrix.of_apply, Port.Fiber]
  by_cases h1 : p.put s (p.get t) = t
  · have h2 : p.put s (q.put (p.get s) (q.get (p.get t))) = t ↔
        q.put (p.get s) (q.get (p.get t)) = p.get t := by
      constructor
      · intro h
        have := congrArg p.get h
        simpa [p.get_put] using this
      · intro h
        rw [h]; exact h1
    simp only [h1, ite_true]
    by_cases hq : q.put (p.get s) (q.get (p.get t)) = p.get t
    · exact (if_pos (h2.mpr hq)).trans (if_pos hq).symm
    · exact (if_neg (fun h => hq (h2.mp h))).trans (if_neg hq).symm
  · have h2 : p.put s (q.put (p.get s) (q.get (p.get t))) ≠ t := by
      intro h
      apply h1
      have := congrArg (fun x => p.put x (p.get t)) h
      rw [p.put_put, p.put_get] at this
      exact this
    simp only [h1, h2, ite_false]

private lemma d_mk_eq {α β : Type} {a : α} {b : β} (e : α = β) (h : HEq a b) :
    (⟨α, a⟩ : NSA.GermKit.D.{0}) = ⟨β, b⟩ := by
  subst e; cases eq_of_heq h; rfl

private lemma d_eq_heq {α β : Type} {a : α} {b : β}
    (h : (⟨α, a⟩ : NSA.GermKit.D.{0}) = ⟨β, b⟩) : α = β ∧ HEq a b := by
  cases h; exact ⟨rfl, HEq.rfl⟩

private lemma same_stage_heq {j : Stage} {α₁ α₂ : Sample → Type}
    {v₁ : ∀ k, α₁ k} {v₂ : ∀ k, α₂ k} (h : pay j v₁ = pay j v₂) :
    ∀ᶠ k in base j, α₁ k = α₂ k ∧ HEq (v₁ k) (v₂ k) :=
  (geq.mp h).mono fun _ hk => d_eq_heq hk

lemma hpSub_pay {B : Obj.{0}} (x : HP S A) (y : HP A B)
    {s : Stage} {α β γ : Sample → Type}
    (hS : S.token = GermKit.g s α) (hA : A.token = GermKit.g s β) (hB : B.token = GermKit.g s γ)
    {xv : ∀ k, Port (α k) (β k)} {yv : ∀ k, Port (β k) (γ k)}
    (hx : payload x = pay s xv) (hy : payload y = pay s yv) :
    payload (hpSub x y) = pay s (fun k => (xv k).sub (yv k)) := by
  let s0 := (support S.token).joint ((support A.token).joint (support B.token))
  let α0 := (support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)).choose
  let β0 := (support_le (d := A.token) (j := s0)
    ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose
  let γ0 := (support_le (d := B.token) (j := s0)
    ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose
  have hS0 : GermKit.g s0 α0 = S.token :=
    (support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)).choose_spec
  have hA0 : GermKit.g s0 β0 = A.token :=
    (support_le (d := A.token) (j := s0)
      ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose_spec
  have hB0 : GermKit.g s0 γ0 = B.token :=
    (support_le (d := B.token) (j := s0)
      ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose_spec
  have hPx0 : (HP S A).token = GermKit.g s0 (fun k => Port (α0 k) (β0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hS0, ← hA0]; rfl
  have hPy0 : (HP A B).token = GermKit.g s0 (fun k => Port (β0 k) (γ0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hA0, ← hB0]; rfl
  let px := exists_pay ((tok_payload x).trans hPx0)
  let rx := px.choose; let xv0 := px.choose_spec.choose
  let py := exists_pay ((tok_payload y).trans (hPy0.trans (g_reidx rx _).symm))
  let ry := py.choose; let yv0 := py.choose_spec.choose
  have hraw : payload (hpSub x y) = pay ry.stage (fun k => (xv0 (ry k)).sub (yv0 k)) := by
    unfold hpSub; dsimp only; exact payload_fromPayload _ _
  rw [hraw]
  let w := ry.stage.joint s
  let q0 := Reidx.grow (Stage.le_joint_left ry.stage s)
  let q1 := Reidx.grow (Stage.le_joint_right ry.stage s)
  rw [← pay_reidx q0, ← pay_reidx q1]
  have hSe : ∀ᶠ k in base w, α0 (rx (ry (q0 k))) = α (q1 k) :=
    geq.mp ((g_reidx q0 _).trans ((g_reidx ry _).trans ((g_reidx rx _).trans
      (hS0.trans (hS.trans (g_reidx q1 α).symm)))))
  have hAe : ∀ᶠ k in base w, β0 (rx (ry (q0 k))) = β (q1 k) :=
    geq.mp ((g_reidx q0 _).trans ((g_reidx ry _).trans ((g_reidx rx _).trans
      (hA0.trans (hA.trans (g_reidx q1 β).symm)))))
  have hBe : ∀ᶠ k in base w, γ0 (rx (ry (q0 k))) = γ (q1 k) :=
    geq.mp ((g_reidx q0 _).trans ((g_reidx ry _).trans ((g_reidx rx _).trans
      (hB0.trans (hB.trans (g_reidx q1 γ).symm)))))
  have hxe : ∀ᶠ k in base w, HEq (xv0 (ry (q0 k))) (xv (q1 k)) :=
    (same_stage_heq ((pay_reidx q0 _).trans ((pay_reidx ry _).trans
      (px.choose_spec.choose_spec.trans (hx.trans (pay_reidx q1 xv).symm))))).mono fun _ h => h.2
  have hye : ∀ᶠ k in base w, HEq (yv0 (q0 k)) (yv (q1 k)) :=
    (same_stage_heq ((pay_reidx q0 _).trans
      (py.choose_spec.choose_spec.trans (hy.trans (pay_reidx q1 yv).symm)))).mono fun _ h => h.2
  refine geq.mpr ((hSe.and (hAe.and (hBe.and (hxe.and hye)))).mono fun k ⟨eS, eA, eB, ex, ey⟩ => ?_)
  exact d_mk_eq (congrArg₂ Port eS eB) (port_sub_heq eS eA eB ex ey)

lemma inflate_subport [HIdx A] {B : Obj.{0}} [HIdx B]
    (p : HP S A) (q : HP A B) (M : Op B K G) :
    Op.inflate (hpSub p q) M = Op.inflate p (Op.inflate q M) := by
  let s0 := (support S.token).joint ((support A.token).joint (support B.token))
  obtain ⟨α0, hS0⟩ := support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)
  obtain ⟨β0, hA0⟩ := support_le (d := A.token) (j := s0)
    ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
  obtain ⟨γ0, hB0⟩ := support_le (d := B.token) (j := s0)
    ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))
  have hPx0 : (HP S A).token = GermKit.g s0 (fun k => Port (α0 k) (β0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hS0, ← hA0]; rfl
  have hPy0 : (HP A B).token = GermKit.g s0 (fun k => Port (β0 k) (γ0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hA0, ← hB0]; rfl
  have hMb0 : (opObj B K G).token =
      GermKit.g s0 (fun k => Matrix (γ0 k) (γ0 k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, ← hB0]; rfl
  obtain ⟨rp, pv, hpv⟩ := exists_pay ((tok_payload p).trans hPx0)
  obtain ⟨rq, qv, hqv⟩ := exists_pay ((tok_payload q).trans (hPy0.trans (g_reidx rp _).symm))
  obtain ⟨rm, mv, hmv⟩ :=
    exists_pay ((tok_payload M).trans (hMb0.trans (g_reidx (rp.comp rq) _).symm))
  have hS : S.token = GermKit.g rm.stage (fun k => α0 (rp (rq (rm k)))) :=
    hS0.symm.trans (g_reidx ((rp.comp rq).comp rm) α0).symm
  have hA : A.token = GermKit.g rm.stage (fun k => β0 (rp (rq (rm k)))) :=
    hA0.symm.trans (g_reidx ((rp.comp rq).comp rm) β0).symm
  have hB : B.token = GermKit.g rm.stage (fun k => γ0 (rp (rq (rm k)))) :=
    hB0.symm.trans (g_reidx ((rp.comp rq).comp rm) γ0).symm
  have hP : payload p = pay rm.stage (fun k => pv (rq (rm k))) :=
    hpv.symm.trans (pay_reidx (rq.comp rm) pv).symm
  have hQ : payload q = pay rm.stage (fun k => qv (rm k)) :=
    hqv.symm.trans (pay_reidx rm qv).symm
  have hM : payload M = pay rm.stage mv := hmv.symm
  have hsub := hpSub_pay p q hS hA hB hP hQ
  refine op_eq_of_pay (OpExt.inflate_pay hS hB hsub hM)
    (OpExt.inflate_pay hS hA hP (OpExt.inflate_pay hA hB hQ hM)) ?_
  exact Eventually.of_forall fun k => port_sub_infM (pv (rq (rm k))) (qv (rm k)) (mv k)

end Extra

end OpAlg

end Conjectures.Bsd.ShaAvJetsComplete
