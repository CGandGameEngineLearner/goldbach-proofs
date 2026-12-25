import Conjectures.Bsd.ShaAvTapeP457SolProfHn.LowBase
import Conjectures.Goldbach.BsdClosurePlaceCompleteApprox

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457SolProfHn

open Filter Topology Function
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.SeedPlace (Arch FinEmb adelicCost psum)
open Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux (cp_norm_p cp_norm_nat_unit finEmb_norm_le_one integral_of_fin psum_finite cofinite_place cofinite_finPlace)
open Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.Divisor (arch_fin_ne)
open Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.AdFrame (card_arch)

/-! ## VPlace helpers (from Op.VPlace) -/

section VPlaceHelpers
variable {K : Type} [Field K] {p : Nat.Primes}

@[simp] theorem vplace_mk_rep (v : VPlace K p) : VPlace.mk (VPlaceRep v) = v :=
  Quotient.out_eq v

theorem vplace_mk_eq_mk {v w : FinEmb K p} :
    VPlace.mk v = VPlace.mk w ↔
      letI : Fact p.val.Prime := ⟨p.property⟩
      ∀ x, ‖v x‖ = ‖w x‖ :=
  Quotient.eq.trans funext_iff

theorem vplace_sum_weight_mul [NumberField K] (f : VPlace K p → ℝ) :
    ∑ v, VPlaceWeight v * f v =
      (∑ w : FinEmb K p, f (VPlace.mk w)) / Fintype.card (FinEmb K p) := by
  classical
  rw [← Fintype.sum_fiberwise VPlace.mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e (w : {w : FinEmb K p // VPlace.mk w = v}) : VPlace.mk w.1 = v := w.property
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    VPlaceWeight, Nat.card_eq_fintype_card]
  ring

theorem vplace_sum_weight [NumberField K] : ∑ v : VPlace K p, VPlaceWeight v = 1 :=
  sum_VPlaceWeight

end VPlaceHelpers

/-! ## Single-prime simultaneous approximation (reusing BsdClosurePlaceCompleteApprox) -/

section ApproxHelpers
open Conjectures.Bsd.SeedPlace (Divisor Place FinPlace)
open Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

private def vfill {T : Type} [Zero T] (f : VPlace K p → T) (x : T) : Place K → T
  | .arch _ => x
  | .fin ⟨q, v⟩ => if h : q = p then f (VPlace.mk (h ▸ v)) else 0

private theorem vfill_zero {T : Type} [Zero T] (f : VPlace K p → T) (x : T) :
    ∀ᶠ v in cofinite, vfill f x v = 0 := by
  rw [cofinite_place, cofinite_finPlace]
  filter_upwards [eventually_cofinite_ne p] with q h v
  simp [vfill, h]

private theorem vfill_eq {T : Type} [Zero T] (f : VPlace K p → T) (x : T)
    {v w : Place K} (h : v.abs = w.abs) :
    vfill f x v = vfill f x w := by
  rcases v with v | v <;> rcases w with w | w
  · rfl
  · exact (arch_fin_ne v w h).elim
  · exact (arch_fin_ne w v h.symm).elim
  have e : v.1 = w.1 := Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.FinPlace.prime_eq (by change Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.FinPlace.av v = Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.FinPlace.av w at h; rw [h]; exact .refl _)
  obtain ⟨q, v⟩ := v; obtain ⟨r, w⟩ := w
  cases e
  by_cases hq : q = p
  · subst q
    have he : VPlace.mk v = VPlace.mk w :=
      vplace_mk_eq_mk.mpr fun y => DFunLike.congr_fun h y
    simp [vfill, he]
  · simp [vfill, hq]

private theorem vfill_psum (r : VPlace K p → ℝ) (x : ℝ) :
    psum (vfill (fun v => -r v) x) = x - ∑ v, VPlaceWeight v * r v := by
  rw [psum_finite {p}, vplace_sum_weight_mul]
  · have hpos : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
    have h1 : (∑ σ : Arch K, vfill (fun v => -r v) x (.arch σ)) =
        (Module.finrank ℚ K : ℝ) * x := by
      simp only [vfill, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_arch]
    have h2 : (∑ q ∈ ({p} : Finset Nat.Primes), ∑ v : FinEmb K q,
        vfill (fun v => -r v) x (.fin ⟨q, v⟩)) =
        -(∑ v : FinEmb K p, r (VPlace.mk v)) := by
      rw [Finset.sum_singleton]; simp [vfill]
    have hcard : (Fintype.card (FinEmb K p) : ℝ) = (Module.finrank ℚ K : ℝ) := by
      have hce : @Fintype.card (FinEmb K p) _ = Module.finrank ℚ K := by
        convert NumberField.Embeddings.card K (Conjectures.Bsd.SeedPlace.Cp p)
      exact_mod_cast hce
    have h2' : (∑ p_1 ∈ ({p} : Finset Nat.Primes), ∑ v : FinEmb K p_1,
        vfill (fun v => -r v) x (.fin ⟨p_1, v⟩)) = -(∑ v : FinEmb K p, r (VPlace.mk v)) := by
      rw [Finset.sum_singleton]; simp only [vfill, ↓reduceDIte, Finset.sum_neg_distrib]
    rw [h1, hcard]; rw [show _ + _ = (Module.finrank ℚ K : ℝ) * x + (-(∑ v : FinEmb K p, r (VPlace.mk v))) from
      congrArg ((Module.finrank ℚ K : ℝ) * x + ·) (by convert h2')]
    field_simp [hpos]
    ring
  · intro q h v
    simp only [Finset.mem_singleton] at h
    simp [vfill, h]

theorem approx_prime_aux (r : VPlace K p → ℝ) (t : VPlace K p → K) (c : ℝ)
    (hr : ∀ u, 0 ≤ r u)
    (he : ∀ v : FinEmb K p, ∃ x : K, ‖v x‖ = Real.exp (-r (VPlace.mk v)))
    (ht : ∀ v : FinEmb K p, ‖v (t (VPlace.mk v))‖ ≤ 1)
    (hc : adelicCost K + ∑ v, VPlaceWeight v * r v ≤ c) :
    ∃ x : K, x ≠ 0 ∧ IsIntegral ℤ x ∧ (∀ v : Arch K, ‖v x‖ ≤ Real.exp c) ∧
      ∀ v : FinEmb K p, ‖v (x - t (VPlace.mk v))‖ ≤ Real.exp (-r (VPlace.mk v)) := by
  let d : Divisor K :=
    { val := vfill (fun v => -r v) c
      cofinite := vfill_zero _ _
      consistent := vfill_eq _ _
      realized := by
        rintro ⟨q, v⟩
        by_cases h : q = p
        · subst q; simpa [vfill] using he v
        · exact ⟨1, by simp [vfill, h]⟩ }
  have hd : adelicCost K ≤ d.deg := by
    change _ ≤ psum (vfill (fun v => -r v) c)
    rw [vfill_psum]
    exact le_sub_iff_add_le.mpr hc
  obtain ⟨x, hx, h⟩ := Conjectures.Goldbach.BsdClosurePlaceCompleteApprox d hd
    (vfill t 0) (vfill_zero ..) (vfill_eq t 0)
  have hv (v : FinEmb K p) :
      ‖v (x - t (VPlace.mk v))‖ ≤ Real.exp (-r (VPlace.mk v)) := by
    simpa [d, vfill] using h (.fin ⟨p, v⟩)
  refine ⟨x, hx, integral_of_fin ?_, fun v => by simpa [d, vfill] using h (.arch v), hv⟩
  intro q v
  by_cases he : q = p
  · subst q
    rw [← sub_add_cancel x (t (VPlace.mk v)), map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hv v).trans ?_) (ht v))
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hr _))
  · simpa [d, vfill, he] using h (.fin ⟨q, v⟩)

theorem small_finite_aux (v : FinEmb K p) (r : ℝ) (hr : 0 ≤ r)
    (he : ∀ v : FinEmb K p, ∃ x : K, ‖v x‖ = Real.exp (-r)) :
    ∃ x : K, x ≠ 0 ∧ IsIntegral ℤ x ∧
      (∀ w : Arch K, ‖w x‖ ≤ Real.exp (adelicCost K + VPlaceWeight (VPlace.mk v) * r)) ∧
      ‖v x‖ ≤ Real.exp (-r) := by
  classical
  obtain ⟨x, hx, hi, ha, h⟩ := approx_prime_aux (fun u => if u = VPlace.mk v then r else 0)
    (fun _ => 0) (adelicCost K + VPlaceWeight (VPlace.mk v) * r)
    (fun _ => by split <;> simp [hr])
    (by intro w; split; exact he w; exact ⟨1, by simp⟩)
    (by simp)
    (by simp)
  exact ⟨x, hx, hi, ha, by simpa using h v⟩

end ApproxHelpers

/-! ## Pure-germ helpers for qLog, vn, IntegralAt, DivAt, CRT, Radix -/

section OpCrtHelpers

private theorem hy_germ_eq_germ {α : Type} (j : ShelfModel.Stage) (x y : Sample → α) :
    germ j x = germ j y ↔ x =ᶠ[base j] y :=
  germ_eq

private theorem germEquiv_germ' {α : Type} (j : ShelfModel.Stage) (x : Sample → α) :
    germEquiv α (germ j x) = g j x :=
  (germEquiv α).apply_symm_apply (g j x)

private theorem g_reidx_eq' {α : Type*} {j k : ShelfModel.Stage} (r : Reidx j)
    (hk : r.stage = k) (x : Sample → α) : g k (fun i => x (r i)) = g j x := by
  subst hk; exact g_reidx r x

private theorem hy_single' {α : Type} (a : Hy α) :
    ∃ (j : ShelfModel.Stage) (x : Sample → α), a = germ j x := by
  obtain ⟨j, x, hx⟩ := hy_single_germ a; exact ⟨j, x, hx.symm⟩

private theorem hy_pair' {α β : Type} (a : Hy α) (b : Hy β) :
    ∃ (j : ShelfModel.Stage) (x : Sample → α) (y : Sample → β),
      a = germ j x ∧ b = germ j y := by
  obtain ⟨j, x, y, hx, hy⟩ := hy_pair_germ a b; exact ⟨j, x, y, hx.symm, hy.symm⟩

private theorem ev_reidx' {j : ShelfModel.Stage} {r : Reidx j} {P : Sample → Prop}
    (h : ∀ᶠ k in base j, P k) : ∀ᶠ k in base r.stage, P (r k) := by
  change ∀ᶠ k in full, P (trim j k) at h
  change ∀ᶠ k in full, P (r (trim r.stage k))
  exact (r.eqv.and h).mono fun k ⟨ek, hk⟩ => by
    change r.run (trim r.stage k) = trim j k at ek
    rw [ek]; exact hk

private theorem dToMat_forall_iff' {α β R : Type} [Zero R] {m : Matrix β β R} {d : D.{0}}
    (P : R → Prop) (h1 : α = β) (h2 : d = ⟨Matrix β β R, m⟩) :
    (∀ i i', P (dToMat α R d i i')) ↔ (∀ i i', P (m i i')) := by
  subst h1; subst h2; rw [dToMat_mk]

private theorem payload_fromPayload_eq {I : Obj.{0}} (d : GermKit.G D.{0}) (hd : tok d = I.token) :
    payload (fromPayload I d hd) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, hd⟩)

private def qLog_def (n : Hy ℕ) (p : Nat.Primes) (d : ℝ) : Hy ℝ :=
  hintToReal (Op.qExponent n p d) * std (Real.log p.val)

private theorem exp_zpow_log' (p : Nat.Primes) (k : ℤ) :
    Real.exp ((k : ℝ) * Real.log p.val) = (p.val : ℝ) ^ k := by
  have hp : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.pos
  rw [← Real.log_zpow, Real.exp_log (zpow_pos hp _)]

private theorem qLog_nonneg' {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n))
    (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) : (0 : Hy ℝ) ≤ qLog_def n p d := by
  rcases eq_or_lt_of_le hd with rfl | hpos
  · unfold qLog_def; rw [map_zero]
    have h0 : hintToReal (0 : Hy ℤ) = (0 : Hy ℝ) := by
      change hyMap (fun z : ℤ => (z : ℝ)) (std 0) = std 0; rw [hyMap_std]; rfl
    rw [h0, zero_mul]
  have hlogp : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have hdp : 0 < d / Real.log p.val := div_pos hpos hlogp
  have hst := qExponent_hasSt hn p d
  have h1 := (abs_lt.mp (hasSt_iff.mp hst (d / Real.log p.val) hdp)).1
  have hpos_n := cast_pos_of_fits hn
  have h2 : (0 : Hy ℝ) < hintToReal (Op.qExponent n p d) / hnatToReal n := by linarith
  have h3 : (0 : Hy ℝ) < hintToReal (Op.qExponent n p d) :=
    (div_pos_iff_of_pos_right hpos_n).mp h2
  exact (mul_pos h3 (by simpa [show std 0 = (0 : Hy ℝ) from rfl] using std_strictMono hlogp)).le

private theorem qLog_hasSt' {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n))
    (p : Nat.Primes) (d : ℝ) :
    HasSt (qLog_def n p d / hnatToReal n) d := by
  have hlogp : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have h := qExponent_hasSt hn p d
  unfold qLog_def
  rw [mul_div_right_comm, mul_comm]
  refine hasSt_iff.mpr fun ε hε => ?_
  have h1 := hasSt_iff.mp h (ε / Real.log p.val) (div_pos hε hlogp)
  rw [show std d = std (Real.log p.val) * std (d / Real.log p.val) from by
        rw [← std_mul, mul_div_cancel₀ _ hlogp.ne'],
      ← mul_sub, abs_mul,
      abs_of_nonneg (show (0 : Hy ℝ) ≤ std (Real.log p.val) from by
        simpa [show std 0 = (0 : Hy ℝ) from rfl] using std_strictMono.monotone hlogp.le)]
  have hmul := mul_lt_mul_of_pos_left h1 (show (0 : Hy ℝ) < std (Real.log p.val) from by
    simpa [show std 0 = (0 : Hy ℝ) from rfl] using std_strictMono hlogp)
  rwa [← std_mul, mul_div_cancel₀ _ hlogp.ne'] at hmul

private theorem qLog_neg' (n : Hy ℕ) (p : Nat.Primes) (d : ℝ) :
    qLog_def n p (-d) = -qLog_def n p d := by
  unfold qLog_def
  rw [map_neg]
  change hyMap (fun z : ℤ => (z : ℝ)) (-Op.qExponent n p d) * _ = -(hyMap (fun z : ℤ => (z : ℝ)) (Op.qExponent n p d) * _)
  obtain ⟨j, zv, hz⟩ := hy_single' (Op.qExponent n p d)
  rw [hz]; change hyMap (fun z : ℤ => (z : ℝ)) (hyMap Neg.neg (germ j zv)) * _ = -
    (hyMap (fun z : ℤ => (z : ℝ)) (germ j zv) * _)
  rw [hyMap_germ, hyMap_germ, hyMap_germ, ← neg_mul]; congr 1
  change germ j (fun k => ((-zv k : ℤ) : ℝ)) = hyMap Neg.neg (germ j (fun k => (zv k : ℝ)))
  rw [hyMap_germ, germ_eq]; exact Eventually.of_forall fun _ => Int.cast_neg _

private theorem qExponent_nonneg' {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n))
    (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) : (0 : Hy ℤ) ≤ Op.qExponent n p d := by
  have hlogp : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have hnn := qLog_nonneg' hn p hd
  unfold qLog_def at hnn
  have hpos_lp : (0 : Hy ℝ) < std (Real.log p.val) := by
    simpa [show std 0 = (0 : Hy ℝ) from rfl] using std_strictMono hlogp
  have h1 : (0 : Hy ℝ) ≤ hintToReal (Op.qExponent n p d) := by
    nlinarith [hnn, hpos_lp]
  obtain ⟨j, zv, hz⟩ := hy_single' (Op.qExponent n p d)
  rw [hz, show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const _ _).symm]
  rw [hz] at h1
  change (0 : Hy ℝ) ≤ hyMap (fun z : ℤ => (z : ℝ)) (germ j zv) at h1
  rw [hyMap_germ, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const _ _).symm] at h1
  refine (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h1).mono fun k hk => ?_)
  exact_mod_cast hk

private theorem std_two_pow' (m : ℕ) : std ((2 : ℝ) ^ m) = (2 : Hy ℝ) ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, std_mul, ih]
    rfl

private theorem hasSt_add' {x y : Hy ℝ} {a b : ℝ} (hx : HasSt x a) (hy : HasSt y b) :
    HasSt (x + y) (a + b) :=
  hasSt_iff.mpr fun ε hε => by
    have h1 := hasSt_iff.mp hx (ε / 2) (half_pos hε)
    have h2 := hasSt_iff.mp hy (ε / 2) (half_pos hε)
    have htri : |(x + y) - std (a + b)| ≤ |x - std a| + |y - std b| := by
      rw [std_add, show x + y - (std a + std b) = (x - std a) + (y - std b) by ring]
      exact abs_add_le _ _
    have hsum : std (ε / 2) + std (ε / 2) = std ε := by rw [← std_add]; congr 1; ring
    linarith

private theorem hasSt_max' {x y : Hy ℝ} {a b : ℝ} (hx : HasSt x a) (hy : HasSt y b) :
    HasSt (max x y) (max a b) :=
  hasSt_iff.mpr fun ε hε => by
    have h1 := abs_lt.mp (hasSt_iff.mp hx ε hε)
    have h2 := abs_lt.mp (hasSt_iff.mp hy ε hε)
    have hm : std (max a b) = max (std a) (std b) := by
      rcases le_total a b with hab | hab
      · rw [max_eq_right hab, max_eq_right (std_strictMono.monotone hab)]
      · rw [max_eq_left hab, max_eq_left (std_strictMono.monotone hab)]
    rw [hm, abs_lt]
    constructor
    · rcases le_total (std a) (std b) with h | h
      · rw [max_eq_right h]; have := le_max_right x y; linarith [h2.1]
      · rw [max_eq_left h]; have := le_max_left x y; linarith [h1.1]
    · have ha' := le_max_left (std a) (std b)
      have hb' := le_max_right (std a) (std b)
      rw [sub_lt_iff_lt_add]
      exact max_lt (by linarith [h1.2, ha']) (by linarith [h2.2, hb'])

private theorem hasSt_std_div' {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) (c : ℝ) :
    HasSt (std c / hnatToReal n) 0 := by
  have hpos := cast_pos_of_fits hn
  refine hasSt_iff.mpr fun ε hε => ?_
  rw [show std 0 = (0 : Hy ℝ) from rfl, sub_zero, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  have hbig : std (|c| / ε) < hnatToReal n := by
    obtain ⟨m, hm'⟩ := exists_nat_gt (max (|c| / ε) 0)
    have h1 : std (|c| / ε) ≤ std ((2 : ℝ) ^ m) := by
      exact std_strictMono.monotone ((le_max_left _ 0).trans (hm'.le.trans
        (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m)))))
    have hnot : ¬ (|hnatToReal n| ≤ max 2 |(2 : Hy ℝ)| ^ m * |(1 : Hy ℝ)|) := fun h => hn ⟨m, h⟩
    have h2 : max 2 |(2 : Hy ℝ)| ^ m * |(1 : Hy ℝ)| < hnatToReal n := by
      rw [abs_of_pos hpos] at hnot; linarith
    have hpow : max 2 |(2 : Hy ℝ)| ^ m * |(1 : Hy ℝ)| = (2 : Hy ℝ) ^ m := by
      rw [abs_of_pos (by norm_num : (0 : Hy ℝ) < 2), abs_of_pos (by norm_num : (0 : Hy ℝ) < 1), max_self, mul_one]
    rw [hpow, ← std_two_pow' m] at h2
    exact h1.trans_lt h2
  have hεpos : (0 : Hy ℝ) < std ε := by
    simpa [show std 0 = (0 : Hy ℝ) from rfl] using std_strictMono hε
  have habs : |std c| = std |c| := by
    rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg ((show std 0 = (0 : Hy ℝ) from rfl).symm.le.trans (std_strictMono.monotone hc)), abs_of_nonneg hc]
    · rw [abs_of_nonpos ((std_strictMono.monotone hc).trans_eq rfl), abs_of_nonpos hc]; exact by have h := std_add c (-c); rw [add_neg_cancel] at h; exact (eq_neg_of_add_eq_zero_right h.symm).symm
  rw [habs]
  have hm := mul_lt_mul_of_pos_left hbig hεpos
  rwa [← std_mul, mul_div_cancel₀ _ hε.ne'] at hm

private theorem hasSt_mul_std_left' {x : Hy ℝ} {a : ℝ} (c : ℝ) (hx : HasSt x a) :
    HasSt (std c * x) (c * a) := by
  by_cases hc : c = 0
  · subst hc
    have h0 : std (0 : ℝ) = (0 : Hy ℝ) := rfl
    rw [h0, zero_mul, zero_mul]
    exact hasSt_iff.mpr fun ε hε => by
      simpa [h0] using std_strictMono hε
  have hcp : 0 < |c| := abs_pos.mpr hc
  refine hasSt_iff.mpr fun ε hε => ?_
  have h1 := hasSt_iff.mp hx (ε / |c|) (div_pos hε hcp)
  have habs : |std c| = std |c| := by
    rcases le_total 0 c with hc' | hc'
    · rw [abs_of_nonneg ((show std 0 = (0 : Hy ℝ) from rfl).symm.le.trans (std_strictMono.monotone hc')), abs_of_nonneg hc']
    · rw [abs_of_nonpos ((std_strictMono.monotone hc').trans_eq rfl), abs_of_nonpos hc']; exact by have h := std_add c (-c); rw [add_neg_cancel] at h; exact (eq_neg_of_add_eq_zero_right h.symm).symm
  rw [std_mul, ← mul_sub, abs_mul, habs]
  have hpos : (0 : Hy ℝ) < std |c| := by
    simpa [show std 0 = (0 : Hy ℝ) from rfl] using std_strictMono hcp
  have hm := mul_lt_mul_of_pos_left h1 hpos
  rwa [← std_mul, mul_div_cancel₀ _ hcp.ne'] at hm

private theorem qScalar_arch_germ {K : Type} [Field K] [NumberField K]
    (n : Hy ℕ) (p : Nat.Primes) (d : ℝ)
    {j : ShelfModel.Stage} {zv : Sample → ℤ} (hz : Op.qExponent n p d = germ j zv) :
    Op.qScalar (K := K) n p d = germ j (fun k => (p.val : K) ^ (zv k)) ∧
    qLog_def n p d = germ j (fun k => (zv k : ℝ) * Real.log p.val) := by
  constructor
  · unfold Op.qScalar; rw [hz, ← germ_const j p.val, hyMap₂_germ]
  · unfold qLog_def; rw [hz, ← germ_const j (Real.log p.val)]
    change hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) (germ j zv)) (germ j _) = _
    simp only [hyMap_germ, hyMap₂_germ]

private theorem vn_qScalar_le {K : Type} [Field K] [NumberField K]
    (n : Hy ℕ) (p : Nat.Primes) (d : ℝ) (v : FinEmb K p) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ∀ {j : ShelfModel.Stage} {zv : Sample → ℤ}, Op.qExponent n p d = germ j zv →
    ∀ k, ‖v ((p.val : K) ^ (zv k))‖ = Real.exp (-((zv k : ℝ) * Real.log p.val)) := by
  intro j zv _ k
  haveI : Fact p.val.Prime := ⟨p.property⟩
  rw [Real.exp_neg, exp_zpow_log', map_zpow₀, map_natCast, norm_zpow, cp_norm_p, inv_zpow]

private theorem cp_unit_other' (p q : Nat.Primes) (h : p ≠ q) :
    letI : Fact q.val.Prime := ⟨q.property⟩
    ‖(p.val : Conjectures.Bsd.ShaAvCoarseV1.Cp q)‖ = 1 := by
  haveI : Fact q.val.Prime := ⟨q.property⟩
  exact cp_norm_nat_unit.mpr fun hd => h (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp hd).symm)

variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

private theorem op_stage_aux' (M : Op S K G) :
    ∃ (j : ShelfModel.Stage) (α : Sample → Type) (f0 d0 mv : Sample → D.{0}),
      S.token = g j α ∧ payload (inferInstance : HIdx S).idxFin = g j f0 ∧
      payload (inferInstance : HIdx S).idxDec = g j d0 ∧
      payload M = g j mv ∧
      (∀ᶠ k in base j, (f0 k).type = Fintype (α k)) ∧
      (∀ᶠ k in base j, (d0 k).type = DecidableEq (α k)) ∧
      (∀ᶠ k in base j, (mv k).type = Matrix (α k) (α k) (MonoidAlgebra K G)) := by
  let hS := (inferInstance : HIdx S)
  let j := (support S.token).joint ((support (payload hS.idxFin)).joint
    ((support (payload hS.idxDec)).joint (support (payload M))))
  obtain ⟨α, hα⟩ := support_le (d := S.token) (j := j) (ShelfModel.Stage.le_joint_left ..)
  obtain ⟨f0, hf⟩ := support_le (d := payload hS.idxFin) (j := j)
    ((ShelfModel.Stage.le_joint_left ..).trans (ShelfModel.Stage.le_joint_right ..))
  obtain ⟨d0, hd0⟩ := support_le (d := payload hS.idxDec) (j := j)
    ((ShelfModel.Stage.le_joint_left ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..)))
  obtain ⟨mv, hm⟩ := support_le (d := payload M) (j := j)
    ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..)))
  have hF' : ∀ᶠ k in base j, (f0 k).type = Fintype (α k) := by
    have := (tok_payload hS.idxFin).trans (by rw [FintObj, obj₁, Obj.token_ofToken, ← hα, GermKit.G.map_g])
    rw [← hf] at this; exact geq.mp this
  have hD' : ∀ᶠ k in base j, (d0 k).type = DecidableEq (α k) := by
    have := (tok_payload hS.idxDec).trans (by rw [DecEqObj, obj₁, Obj.token_ofToken, ← hα, GermKit.G.map_g])
    rw [← hd0] at this; exact geq.mp this
  have hM' : ∀ᶠ k in base j, (mv k).type = Matrix (α k) (α k) (MonoidAlgebra K G) := by
    have := (tok_payload M).trans (by rw [show opObj S K G = HMatrix S S (MonoidAlgebra K G) from rfl, hmat_tok S (MonoidAlgebra K G), ← hα, GermKit.G.map_g])
    rw [← hm] at this; exact geq.mp this
  exact ⟨j, α, f0, d0, mv, hα.symm, hf.symm, hd0.symm, hm.symm, hF', hD', hM'⟩

private theorem op_supported_iff' (M : Op S K G) (t : Set G)
    {j : ShelfModel.Stage} {α : Sample → Type} {mv : Sample → D.{0}}
    (hα : S.token = g j α) (hm : payload M = g j mv) :
    M.Supported t ↔ ∀ᶠ k in base j,
      ∀ i i' g, ((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g ≠ 0 → g ∈ t := by
  classical
  unfold Op.Supported
  let pt := obj_single_tok S
  let st := pt.choose
  let α0 := pt.choose_spec.choose
  have hS0 : S.token = g st α0 := pt.choose_spec.choose_spec
  let pm := exists_pay ((tok_payload M).trans (by
    rw [show opObj S K G = HMatrix S S (MonoidAlgebra K G) from rfl, hmat_tok S (MonoidAlgebra K G), hS0, GermKit.G.map_g]))
  let rm := pm.choose
  let mv0 := pm.choose_spec.choose
  have hp0 : payload M = pay rm.stage mv0 := pm.choose_spec.choose_spec.symm
  let j2 := j.joint rm.stage
  let r := Reidx.grow (ShelfModel.Stage.le_joint_left j rm.stage)
  let r0 := Reidx.grow (ShelfModel.Stage.le_joint_right j rm.stage)
  have eα : ∀ᶠ k in base j2, α (r k) = α0 (rm (r0 k)) :=
    geq.mp ((g_reidx_eq' (k := j2) r rfl α).trans (hα.symm.trans (hS0.trans ((g_reidx rm α0).symm.trans (g_reidx_eq' (k := j2) r0 rfl (fun i => α0 (rm i))).symm))))
  have em : ∀ᶠ k in base j2, mv (r k) = ⟨Matrix (α0 (rm (r0 k))) (α0 (rm (r0 k))) (MonoidAlgebra K G), mv0 (r0 k)⟩ :=
    geq.mp ((g_reidx_eq' (k := j2) r rfl mv).trans (hm.symm.trans (hp0.trans (g_reidx_eq' (k := j2) r0 rfl _).symm)))
  change (∀ᶠ k in base rm.stage, ∀ i i' g, (mv0 k i i').coeff g ≠ 0 → g ∈ t) ↔ _
  constructor
  · intro h
    have h2 : ∀ᶠ k in base j2, ∀ i i' g, ((dToMat (α (r k)) (MonoidAlgebra K G) (mv (r k))) i i').coeff g ≠ 0 → g ∈ t :=
      (eα.and (em.and (ev_reidx' (r := r0) h))).mono fun k ⟨ea, emk, hk⟩ =>
        (dToMat_forall_iff' (fun a => ∀ g, a.coeff g ≠ 0 → g ∈ t) ea emk).mpr hk
    change ∀ᶠ k in full, _ at h2
    exact (r.eqv.and h2).mono fun k ⟨ek, hk⟩ => by
      change r.run (trim j2 k) = trim j k at ek
      change ∀ i i' g, (dToMat (α (trim j k)) (MonoidAlgebra K G) (mv (trim j k)) i i').coeff g ≠ 0 → g ∈ t
      rw [← ek]; exact hk
  · intro h
    have h2 : ∀ᶠ k in base j2, ∀ i i' g, (mv0 (r0 k) i i').coeff g ≠ 0 → g ∈ t :=
      (eα.and (em.and (ev_reidx' (r := r) h))).mono fun k ⟨ea, emk, hk⟩ =>
        (dToMat_forall_iff' (fun a => ∀ g, a.coeff g ≠ 0 → g ∈ t) ea emk).mp hk
    change ∀ᶠ k in full, _ at h2
    exact (r0.eqv.and h2).mono fun k ⟨ek, hk⟩ => by
      change r0.run (trim j2 k) = trim rm.stage k at ek
      change ∀ i i' g, (mv0 (trim rm.stage k) i i').coeff g ≠ 0 → g ∈ t
      rw [← ek]; exact hk

private theorem op_integral_iff' (M : Op S K G)
    {j : ShelfModel.Stage} {α : Sample → Type} {mv : Sample → D.{0}}
    (hα : S.token = g j α) (hm : payload M = g j mv) :
    M.Integral ↔ ∀ᶠ k in base j,
      ∀ i i' g, IsIntegral ℤ (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g) := by
  classical
  unfold Op.Integral
  let pt := obj_single_tok S
  let st := pt.choose
  let α0 := pt.choose_spec.choose
  have hS0 : S.token = g st α0 := pt.choose_spec.choose_spec
  let pm := exists_pay ((tok_payload M).trans (by
    rw [show opObj S K G = HMatrix S S (MonoidAlgebra K G) from rfl, hmat_tok S (MonoidAlgebra K G), hS0, GermKit.G.map_g]))
  let rm := pm.choose
  let mv0 := pm.choose_spec.choose
  have hp0 : payload M = pay rm.stage mv0 := pm.choose_spec.choose_spec.symm
  let j2 := j.joint rm.stage
  let r := Reidx.grow (ShelfModel.Stage.le_joint_left j rm.stage)
  let r0 := Reidx.grow (ShelfModel.Stage.le_joint_right j rm.stage)
  have eα : ∀ᶠ k in base j2, α (r k) = α0 (rm (r0 k)) :=
    geq.mp ((g_reidx_eq' (k := j2) r rfl α).trans (hα.symm.trans (hS0.trans ((g_reidx rm α0).symm.trans (g_reidx_eq' (k := j2) r0 rfl (fun i => α0 (rm i))).symm))))
  have em : ∀ᶠ k in base j2, mv (r k) = ⟨Matrix (α0 (rm (r0 k))) (α0 (rm (r0 k))) (MonoidAlgebra K G), mv0 (r0 k)⟩ :=
    geq.mp ((g_reidx_eq' (k := j2) r rfl mv).trans (hm.symm.trans (hp0.trans (g_reidx_eq' (k := j2) r0 rfl _).symm)))
  change (∀ᶠ k in base rm.stage, ∀ i i' g, IsIntegral ℤ ((mv0 k i i').coeff g)) ↔ _
  constructor
  · intro h
    have h2 : ∀ᶠ k in base j2, ∀ i i' g, IsIntegral ℤ (((dToMat (α (r k)) (MonoidAlgebra K G) (mv (r k))) i i').coeff g) :=
      (eα.and (em.and (ev_reidx' (r := r0) h))).mono fun k ⟨ea, emk, hk⟩ =>
        (dToMat_forall_iff' (fun a => ∀ g, IsIntegral ℤ (a.coeff g)) ea emk).mpr hk
    change ∀ᶠ k in full, _ at h2
    exact (r.eqv.and h2).mono fun k ⟨ek, hk⟩ => by
      change r.run (trim j2 k) = trim j k at ek
      change ∀ i i' g, IsIntegral ℤ ((dToMat (α (trim j k)) (MonoidAlgebra K G) (mv (trim j k)) i i').coeff g)
      rw [← ek]; exact hk
  · intro h
    have h2 : ∀ᶠ k in base j2, ∀ i i' g, IsIntegral ℤ ((mv0 (r0 k) i i').coeff g) :=
      (eα.and (em.and (ev_reidx' (r := r) h))).mono fun k ⟨ea, emk, hk⟩ =>
        (dToMat_forall_iff' (fun a => ∀ g, IsIntegral ℤ (a.coeff g)) ea emk).mp hk
    change ∀ᶠ k in full, _ at h2
    exact (r0.eqv.and h2).mono fun k ⟨ek, hk⟩ => by
      change r0.run (trim j2 k) = trim rm.stage k at ek
      change ∀ i i' g, IsIntegral ℤ ((mv0 (trim rm.stage k) i i').coeff g)
      rw [← ek]; exact hk

private theorem op_integralAt_iff' {p : Nat.Primes} (v : FinEmb K p) (M : Op S K G)
    {j : ShelfModel.Stage} {α : Sample → Type} {mv : Sample → D.{0}}
    (hα : S.token = g j α) (hm : payload M = g j mv) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    Op.IntegralAt v M ↔ ∀ᶠ k in base j,
      ∀ i i' g, ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖ ≤ 1 := by
  classical
  haveI : Fact p.val.Prime := ⟨p.property⟩
  unfold Op.IntegralAt
  let pt := obj_single_tok S
  let st := pt.choose
  let α0 := pt.choose_spec.choose
  have hS0 : S.token = g st α0 := pt.choose_spec.choose_spec
  let pm := exists_pay ((tok_payload M).trans (by
    rw [show opObj S K G = HMatrix S S (MonoidAlgebra K G) from rfl, hmat_tok S (MonoidAlgebra K G), hS0, GermKit.G.map_g]))
  let rm := pm.choose
  let mv0 := pm.choose_spec.choose
  have hp0 : payload M = pay rm.stage mv0 := pm.choose_spec.choose_spec.symm
  let j2 := j.joint rm.stage
  let r := Reidx.grow (ShelfModel.Stage.le_joint_left j rm.stage)
  let r0 := Reidx.grow (ShelfModel.Stage.le_joint_right j rm.stage)
  have eα : ∀ᶠ k in base j2, α (r k) = α0 (rm (r0 k)) :=
    geq.mp ((g_reidx_eq' (k := j2) r rfl α).trans (hα.symm.trans (hS0.trans ((g_reidx rm α0).symm.trans (g_reidx_eq' (k := j2) r0 rfl (fun i => α0 (rm i))).symm))))
  have em : ∀ᶠ k in base j2, mv (r k) = ⟨Matrix (α0 (rm (r0 k))) (α0 (rm (r0 k))) (MonoidAlgebra K G), mv0 (r0 k)⟩ :=
    geq.mp ((g_reidx_eq' (k := j2) r rfl mv).trans (hm.symm.trans (hp0.trans (g_reidx_eq' (k := j2) r0 rfl _).symm)))
  change (∀ᶠ k in base rm.stage, ∀ i i' g, ‖v ((mv0 k i i').coeff g)‖ ≤ 1) ↔ _
  constructor
  · intro h
    have h2 : ∀ᶠ k in base j2, ∀ i i' g, ‖v (((dToMat (α (r k)) (MonoidAlgebra K G) (mv (r k))) i i').coeff g)‖ ≤ 1 :=
      (eα.and (em.and (ev_reidx' (r := r0) h))).mono fun k ⟨ea, emk, hk⟩ =>
        (dToMat_forall_iff' (fun a => ∀ g, ‖v (a.coeff g)‖ ≤ 1) ea emk).mpr hk
    change ∀ᶠ k in full, _ at h2
    exact (r.eqv.and h2).mono fun k ⟨ek, hk⟩ => by
      change r.run (trim j2 k) = trim j k at ek
      change ∀ i i' g, ‖v ((dToMat (α (trim j k)) (MonoidAlgebra K G) (mv (trim j k)) i i').coeff g)‖ ≤ 1
      rw [← ek]; exact hk
  · intro h
    have h2 : ∀ᶠ k in base j2, ∀ i i' g, ‖v ((mv0 (r0 k) i i').coeff g)‖ ≤ 1 :=
      (eα.and (em.and (ev_reidx' (r := r) h))).mono fun k ⟨ea, emk, hk⟩ =>
        (dToMat_forall_iff' (fun a => ∀ g, ‖v (a.coeff g)‖ ≤ 1) ea emk).mp hk
    change ∀ᶠ k in full, _ at h2
    exact (r0.eqv.and h2).mono fun k ⟨ek, hk⟩ => by
      change r0.run (trim j2 k) = trim rm.stage k at ek
      change ∀ i i' g, ‖v ((mv0 (trim rm.stage k) i i').coeff g)‖ ≤ 1
      rw [← ek]; exact hk

private theorem op_logHouse_eq_at' [NumberField K] (M : Op S K G)
    {j : ShelfModel.Stage} {α : Sample → Type} {mv : Sample → D.{0}}
    (hα : S.token = g j α) (hm : payload M = g j mv) :
    M.logHouse = germ j (fun k =>
      sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
        ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖ ≤ Real.exp c}) := by
  classical
  unfold Op.logHouse
  let pt := obj_single_tok S
  let st := pt.choose
  let α0 := pt.choose_spec.choose
  have hS0 : S.token = g st α0 := pt.choose_spec.choose_spec
  let pm := exists_pay ((tok_payload M).trans (by
    rw [show opObj S K G = HMatrix S S (MonoidAlgebra K G) from rfl, hmat_tok S (MonoidAlgebra K G), hS0, GermKit.G.map_g]))
  let rm := pm.choose
  let mv0 := pm.choose_spec.choose
  have hp0 : payload M = pay rm.stage mv0 := pm.choose_spec.choose_spec.symm
  let j2 := j.joint rm.stage
  let r := Reidx.grow (ShelfModel.Stage.le_joint_left j rm.stage)
  let r0 := Reidx.grow (ShelfModel.Stage.le_joint_right j rm.stage)
  have eα : ∀ᶠ k in base j2, α (r k) = α0 (rm (r0 k)) :=
    geq.mp ((g_reidx_eq' (k := j2) r rfl α).trans (hα.symm.trans (hS0.trans ((g_reidx rm α0).symm.trans (g_reidx_eq' (k := j2) r0 rfl (fun i => α0 (rm i))).symm))))
  have em : ∀ᶠ k in base j2, mv (r k) = ⟨Matrix (α0 (rm (r0 k))) (α0 (rm (r0 k))) (MonoidAlgebra K G), mv0 (r0 k)⟩ :=
    geq.mp ((g_reidx_eq' (k := j2) r rfl mv).trans (hm.symm.trans (hp0.trans (g_reidx_eq' (k := j2) r0 rfl _).symm)))
  apply (germEquiv ℝ).injective
  rw [germEquiv_germ', germEquiv_germ', ← g_reidx_eq' (k := j2) r0 rfl, ← g_reidx_eq' (k := j2) r rfl]
  refine geq.mpr ((eα.and em).mono fun k ⟨ea, emk⟩ => ?_)
  dsimp only
  have : ∀ {α' β' : Type} {m : Matrix β' β' (MonoidAlgebra K G)} {d : D.{0}},
      α' = β' → d = ⟨Matrix β' β' (MonoidAlgebra K G), m⟩ →
      sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K), ‖v ((m i i').coeff g)‖ ≤ Real.exp c} =
      sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K), ‖v ((dToMat α' (MonoidAlgebra K G) d i i').coeff g)‖ ≤ Real.exp c} := by
    intro α' β' m d h1 h2; subst h1; subst h2; rw [dToMat_mk]
  exact this ea emk

private theorem op_hfin_at' (j : ShelfModel.Stage) (α : Sample → Type)
    (hα : S.token = g j α) : ∀ᶠ k in base j, Finite (α k) := by
  let hS := (inferInstance : HIdx S)
  let j2 := j.joint (support (payload hS.idxFin))
  let r := Reidx.grow (ShelfModel.Stage.le_joint_left j (support (payload hS.idxFin)))
  obtain ⟨f0, hf⟩ := support_le (d := payload hS.idxFin) (j := j2) (ShelfModel.Stage.le_joint_right ..)
  have hF' : ∀ᶠ k in base j2, (f0 k).type = Fintype (α (r k)) := by
    have := (tok_payload hS.idxFin).trans (by rw [FintObj, obj₁, Obj.token_ofToken, hα, GermKit.G.map_g, ← g_reidx r])
    rw [← hf] at this; exact geq.mp this
  have h2 : ∀ᶠ k in base j2, Finite (α (r k)) :=
    hF'.mono fun k hk => @Finite.of_fintype _ (cast hk (f0 k).val)
  change ∀ᶠ k in full, _ at h2
  exact (r.eqv.and h2).mono fun k ⟨ek, hk⟩ => by
    change r.run (trim j2 k) = trim j k at ek
    change Finite (α (trim j k))
    change Finite (α (r.run (trim j2 k))) at hk
    exact ek ▸ hk

private theorem op_pair_stage' (A B : Op S K G) :
    ∃ (j : ShelfModel.Stage) (α : Sample → Type) (f0 d0 a0 b0 : Sample → D.{0}),
      S.token = g j α ∧ payload (inferInstance : HIdx S).idxFin = g j f0 ∧
      payload (inferInstance : HIdx S).idxDec = g j d0 ∧
      payload A = g j a0 ∧ payload B = g j b0 ∧
      (∀ᶠ k in base j, (f0 k).type = Fintype (α k)) ∧
      (∀ᶠ k in base j, (d0 k).type = DecidableEq (α k)) ∧
      (∀ᶠ k in base j, (a0 k).type = Matrix (α k) (α k) (MonoidAlgebra K G)) ∧
      (∀ᶠ k in base j, (b0 k).type = Matrix (α k) (α k) (MonoidAlgebra K G)) := by
  let hS := (inferInstance : HIdx S)
  let j := (support S.token).joint ((support (payload hS.idxFin)).joint
    ((support (payload hS.idxDec)).joint ((support (payload A)).joint (support (payload B)))))
  obtain ⟨α, hα⟩ := support_le (d := S.token) (j := j) (ShelfModel.Stage.le_joint_left ..)
  obtain ⟨f0, hf⟩ := support_le (d := payload hS.idxFin) (j := j)
    ((ShelfModel.Stage.le_joint_left ..).trans (ShelfModel.Stage.le_joint_right ..))
  obtain ⟨d0, hd0⟩ := support_le (d := payload hS.idxDec) (j := j)
    ((ShelfModel.Stage.le_joint_left ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..)))
  obtain ⟨a0, ha⟩ := support_le (d := payload A) (j := j)
    ((ShelfModel.Stage.le_joint_left ..).trans ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))))
  obtain ⟨b0, hb⟩ := support_le (d := payload B) (j := j)
    ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))))
  have hF' : ∀ᶠ k in base j, (f0 k).type = Fintype (α k) := by
    have := (tok_payload hS.idxFin).trans (by rw [FintObj, obj₁, Obj.token_ofToken, ← hα, GermKit.G.map_g])
    rw [← hf] at this; exact geq.mp this
  have hD' : ∀ᶠ k in base j, (d0 k).type = DecidableEq (α k) := by
    have := (tok_payload hS.idxDec).trans (by rw [DecEqObj, obj₁, Obj.token_ofToken, ← hα, GermKit.G.map_g])
    rw [← hd0] at this; exact geq.mp this
  have hA' : ∀ᶠ k in base j, (a0 k).type = Matrix (α k) (α k) (MonoidAlgebra K G) := by
    have := (tok_payload A).trans (by rw [show opObj S K G = HMatrix S S (MonoidAlgebra K G) from rfl, hmat_tok S (MonoidAlgebra K G), ← hα, GermKit.G.map_g])
    rw [← ha] at this; exact geq.mp this
  have hB' : ∀ᶠ k in base j, (b0 k).type = Matrix (α k) (α k) (MonoidAlgebra K G) := by
    have := (tok_payload B).trans (by rw [show opObj S K G = HMatrix S S (MonoidAlgebra K G) from rfl, hmat_tok S (MonoidAlgebra K G), ← hα, GermKit.G.map_g])
    rw [← hb] at this; exact geq.mp this
  exact ⟨j, α, f0, d0, a0, b0, hα.symm, hf.symm, hd0.symm, ha.symm, hb.symm, hF', hD', hA', hB'⟩

private theorem diag_dyn_eq' {α β : Type} {d1 d2 : D.{0}} {x1 x2 : K}
    (ea : α = β) (ed : d1 = d2) (ex : x1 = x2)
    (eD : d1.type = DecidableEq α) (eD1 : d2.type = DecidableEq β) :
    (letI := cast eD1 d2.val; (⟨Matrix β β (MonoidAlgebra K G), Matrix.diagonal (fun _ : β => MonoidAlgebra.single (1 : G) x2)⟩ : D.{0})) =
    (letI := cast eD d1.val; (⟨Matrix α α (MonoidAlgebra K G), Matrix.diagonal (fun _ : α => MonoidAlgebra.single (1 : G) x1)⟩ : D.{0})) := by
  subst ea; subst ed; subst ex; rfl

open Classical in
private theorem scalar_payload_eq' (x : Hy K) :
    ∃ (j : ShelfModel.Stage) (α : Sample → Type) (d0 : Sample → D.{0}) (xv : Sample → K),
      S.token = g j α ∧ payload (inferInstance : HIdx S).idxDec = g j d0 ∧
      x = germ j xv ∧ (∀ᶠ k in base j, (d0 k).type = DecidableEq (α k)) ∧
      payload (Op.scalar (S := S) (G := G) x) =
        g j (fun k =>
          if h : (d0 k).type = DecidableEq (α k) then
            letI := cast h (d0 k).val
            ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
              Matrix.diagonal (fun _ : α k => MonoidAlgebra.single (1 : G) (xv k))⟩
          else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
  classical
  unfold Op.scalar; dsimp only; rw [payload_fromPayload_eq]
  let pt := obj_single_tok S
  let st := pt.choose
  let α0 := pt.choose_spec.choose
  have hS0 : S.token = g st α0 := pt.choose_spec.choose_spec
  let pd := exists_pay ((tok_payload (inferInstance : HIdx S).idxDec).trans (by
    rw [DecEqObj, obj₁, Obj.token_ofToken, hS0, GermKit.G.map_g]))
  let rd := pd.choose
  let dv := pd.choose_spec.choose
  let px := g_surj K (germEquiv K x)
  let sx := px.choose
  let xv0 := px.choose_spec.choose
  let j := rd.stage.joint sx
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left rd.stage sx)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right rd.stage sx)
  refine ⟨j, fun k => α0 (rd (r1 k)), fun k => ⟨DecidableEq (α0 (rd (r1 k))), dv (r1 k)⟩,
    fun k => xv0 (r2 k), ?_, ?_, ?_, Eventually.of_forall fun _ => rfl, ?_⟩
  · have e1 : g rd.stage (fun i => α0 (rd i)) = S.token := (g_reidx rd α0).trans hS0.symm
    exact e1.symm.trans (g_reidx_eq' (k := j) r1 rfl (fun i => α0 (rd i))).symm
  · have e1 : g rd.stage (fun i => (⟨DecidableEq (α0 (rd i)), dv i⟩ : D.{0})) =
        payload (inferInstance : HIdx S).idxDec := pd.choose_spec.choose_spec
    exact e1.symm.trans (g_reidx_eq' (k := j) r1 rfl (fun i => (⟨DecidableEq (α0 (rd i)), dv i⟩ : D.{0}))).symm
  · apply (germEquiv K).injective
    rw [germEquiv_germ', g_reidx_eq' (k := j) r2 rfl xv0]
    exact px.choose_spec.choose_spec.symm
  · apply geq.mpr; exact Eventually.of_forall fun k => by dsimp only; rw [dif_pos rfl, cast_eq]

open Classical in
private theorem scalar_payload_rep' (x : Hy K) {j : ShelfModel.Stage} {α : Sample → Type}
    {d0 : Sample → D.{0}} {xv : Sample → K}
    (hα : S.token = g j α) (hd0 : payload (inferInstance : HIdx S).idxDec = g j d0)
    (hx : x = germ j xv) (hD' : ∀ᶠ k in base j, (d0 k).type = DecidableEq (α k)) :
    payload (Op.scalar (S := S) (G := G) x) =
      g j (fun k =>
        if h : (d0 k).type = DecidableEq (α k) then
          letI := cast h (d0 k).val
          ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
            Matrix.diagonal (fun _ : α k => MonoidAlgebra.single (1 : G) (xv k))⟩
        else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
  classical
  obtain ⟨j1, α1, d1, xv1, hα1, hd1, hx1, _, hp1⟩ := scalar_payload_eq' (S := S) (G := G) x
  let j2 := j.joint j1
  let r := Reidx.grow (ShelfModel.Stage.le_joint_left j j1)
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_right j j1)
  have heα : ∀ᶠ k in base j2, α (r k) = α1 (r1 k) :=
    geq.mp ((g_reidx_eq' (k := j2) r rfl α).trans (hα.symm.trans (hα1.trans (g_reidx_eq' (k := j2) r1 rfl α1).symm)))
  have hed : ∀ᶠ k in base j2, d0 (r k) = d1 (r1 k) :=
    geq.mp ((g_reidx_eq' (k := j2) r rfl d0).trans (hd0.symm.trans (hd1.trans (g_reidx_eq' (k := j2) r1 rfl d1).symm)))
  have hxeq : g j xv = g j1 xv1 := by
    have := congrArg (germEquiv K) (hx.symm.trans hx1)
    rwa [germEquiv_germ', germEquiv_germ'] at this
  have hex : ∀ᶠ k in base j2, xv (r k) = xv1 (r1 k) :=
    geq.mp ((g_reidx_eq' (k := j2) r rfl xv).trans (hxeq.trans (g_reidx_eq' (k := j2) r1 rfl xv1).symm))
  have heD := ev_reidx' (r := r) hD'
  rw [hp1, ← g_reidx r1, ← g_reidx r]
  apply geq.mpr
  refine (heα.and (hed.and (hex.and heD))).mono fun k ⟨ea, ed, ex, eD⟩ => ?_
  dsimp only
  have eD1 : (d1 (r1 k)).type = DecidableEq (α1 (r1 k)) := by rw [← ed, ← ea]; exact eD
  rw [dite_eq_left eD1, dite_eq_left eD]
  exact diag_dyn_eq' ea ed ex eD eD1

private theorem coeff_single_same'' (g : G) (a : K) :
    (MonoidAlgebra.single g a).coeff g = a := by
  classical
  change (Finsupp.single g a) g = a; exact Finsupp.single_eq_same

private theorem coeff_single_ne'' {g h : G} (hgh : g ≠ h) (a : K) :
    (MonoidAlgebra.single g a).coeff h = 0 := by
  classical
  change (Finsupp.single g a) h = 0; exact Finsupp.single_eq_of_ne hgh.symm

private theorem ma_coeff_mul_single (a : MonoidAlgebra K G) (x : K) (g : G) :
    (a * MonoidAlgebra.single (1 : G) x).coeff g = a.coeff g * x := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  change ∑ h ∈ a.coeff.support, ∑ r ∈ (MonoidAlgebra.single (1 : G) x).coeff.support,
    (if h * r = g then a.coeff h * (MonoidAlgebra.single (1 : G) x).coeff r else 0) = _
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hsup : (MonoidAlgebra.single (1 : G) x).coeff.support = {1} := by
      ext r; simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
      exact ⟨fun hr => by by_contra h1; exact hr (coeff_single_ne'' (Ne.symm h1) _),
             by rintro rfl; rwa [coeff_single_same'']⟩
    rw [hsup]; simp only [Finset.sum_singleton, mul_one, coeff_single_same'']
    by_cases hg0 : a.coeff g = 0
    · rw [hg0, zero_mul]; exact Finset.sum_eq_zero fun h hh => by
        by_cases he : h = g
        · subst he; exact absurd hg0 (Finsupp.mem_support_iff.mp hh)
        · simp [he]
    · rw [Finset.sum_eq_single g]
      · simp
      · intro h _ hh; simp [hh]
      · intro hns; exact absurd (Finsupp.mem_support_iff.mpr hg0) hns

private theorem ma_coeff_single_mul (x : K) (a : MonoidAlgebra K G) (g : G) :
    (MonoidAlgebra.single (1 : G) x * a).coeff g = x * a.coeff g := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  change ∑ h ∈ (MonoidAlgebra.single (1 : G) x).coeff.support, ∑ r ∈ a.coeff.support,
    (if h * r = g then (MonoidAlgebra.single (1 : G) x).coeff h * a.coeff r else 0) = _
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hsup : (MonoidAlgebra.single (1 : G) x).coeff.support = {1} := by
      ext h; simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
      exact ⟨fun hr => by by_contra h1; exact hr (coeff_single_ne'' (Ne.symm h1) _),
             by rintro rfl; rwa [coeff_single_same'']⟩
    rw [hsup]; simp only [Finset.sum_singleton, one_mul, coeff_single_same'']
    by_cases hg0 : a.coeff g = 0
    · rw [hg0, mul_zero]; exact Finset.sum_eq_zero fun r hr => by
        by_cases he : r = g
        · subst he; exact absurd hg0 (Finsupp.mem_support_iff.mp hr)
        · simp [he]
    · rw [Finset.sum_eq_single g]
      · simp
      · intro r _ hr; simp [hr]
      · intro hns; exact absurd (Finsupp.mem_support_iff.mpr hg0) hns

private theorem payload_neg_eq (A : Op S K G)
    {j : ShelfModel.Stage} {α : Sample → Type} {a0 : Sample → D.{0}}
    (hα : S.token = g j α) (ha : payload A = g j a0) :
    payload (-A) = g j (fun k =>
      (⟨Matrix (α k) (α k) (MonoidAlgebra K G), -(dToMat (α k) (MonoidAlgebra K G) (a0 k))⟩ : D.{0})) := by
  have h : payload (-A) = GermKit.G.map₂ (fun (α : Type) (a : D.{0}) =>
      (⟨Matrix α α (MonoidAlgebra K G), -(dToMat α (MonoidAlgebra K G) a)⟩ : D.{0}))
      S.token (payload A) :=
    congrArg Subtype.val ((opObj S K G).store.apply_symm_apply _)
  rw [h, hα, ha, GermKit.G.map₂_g]

private theorem payload_sub_eq (A B : Op S K G)
    {j : ShelfModel.Stage} {α : Sample → Type} {a0 b0 : Sample → D.{0}}
    (hα : S.token = g j α) (ha : payload A = g j a0) (hb : payload B = g j b0) :
    payload (A - B) = g j (fun k =>
      (⟨Matrix (α k) (α k) (MonoidAlgebra K G),
        dToMat (α k) (MonoidAlgebra K G) (a0 k) - dToMat (α k) (MonoidAlgebra K G) (b0 k)⟩ : D.{0})) := by
  have h : payload (A - B) = NSA.G.map₃ (fun (α : Type) (a b : D.{0}) =>
      (⟨Matrix α α (MonoidAlgebra K G), dToMat α (MonoidAlgebra K G) a - dToMat α (MonoidAlgebra K G) b⟩ : D.{0}))
      S.token (payload A) (payload B) :=
    congrArg Subtype.val ((opObj S K G).store.apply_symm_apply _)
  rw [h, hα, ha, hb, NSA.G.map₃_g]

open Classical in
private theorem payload_mul_eq' (A B : Op S K G)
    {j : ShelfModel.Stage} {α : Sample → Type} {f0 d0 a0 b0 : Sample → D.{0}}
    (hα : S.token = g j α)
    (hf : payload (inferInstance : HIdx S).idxFin = g j f0)
    (hd0 : payload (inferInstance : HIdx S).idxDec = g j d0)
    (ha : payload A = g j a0) (hb : payload B = g j b0)
    (hF' : ∀ᶠ k in base j, (f0 k).type = Fintype (α k))
    (hD' : ∀ᶠ k in base j, (d0 k).type = DecidableEq (α k)) :
    payload (A * B) = g j (fun k =>
      if h : (f0 k).type = Fintype (α k) ∧ (d0 k).type = DecidableEq (α k) then
        (letI := cast h.1 (f0 k).val; letI := cast h.2 (d0 k).val
         ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
           dToMat (α k) (MonoidAlgebra K G) (a0 k) * dToMat (α k) (MonoidAlgebra K G) (b0 k)⟩)
      else ⟨Matrix PUnit PUnit (MonoidAlgebra K G), 0⟩) := by
  classical
  have h : payload (A * B) = GermKit.G.map₂ (fun (p : Σ α : Type, Fintype α × DecidableEq α) (ab : D.{0} × D.{0}) =>
      letI := p.2.1; letI := p.2.2
      (⟨Matrix p.1 p.1 (MonoidAlgebra K G), dToMat p.1 (MonoidAlgebra K G) ab.1 * dToMat p.1 (MonoidAlgebra K G) ab.2⟩ : D.{0}))
      (hidxTok S (inferInstance : HIdx S)) (GermKit.G.map₂ Prod.mk (payload A) (payload B)) :=
    congrArg Subtype.val ((opObj S K G).store.apply_symm_apply _)
  rw [h, hidxTok, hα, hf, hd0, ha, hb, NSA.G.map₃_g, GermKit.G.map₂_g, GermKit.G.map₂_g]
  exact geq.mpr ((hF'.and hD').mono fun k hfd => by
    dsimp only; rw [dite_eq_left hfd, dite_eq_left hfd])

private theorem payload_scalar_mul_eq (x : Hy K) (A : Op S K G)
    {j : ShelfModel.Stage} {α : Sample → Type} {f0 d0 a0 : Sample → D.{0}} {xv : Sample → K}
    (hα : S.token = g j α)
    (hf : payload (inferInstance : HIdx S).idxFin = g j f0)
    (hd0 : payload (inferInstance : HIdx S).idxDec = g j d0)
    (ha : payload A = g j a0) (hx : x = germ j xv)
    (hF' : ∀ᶠ k in base j, (f0 k).type = Fintype (α k))
    (hD' : ∀ᶠ k in base j, (d0 k).type = DecidableEq (α k)) :
    payload (Op.scalar (S := S) (G := G) x * A) = g j (fun k =>
      ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
        Matrix.of fun i i' => MonoidAlgebra.single (1 : G) (xv k) *
          (dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i'⟩) := by
  classical
  have hpx := scalar_payload_rep' (S := S) (G := G) x hα hd0 hx hD'
  rw [payload_mul_eq' _ _ hα hf hd0 hpx ha hF' hD']
  refine geq.mpr ((hF'.and hD').mono fun k ⟨hfk, hdk⟩ => ?_)
  dsimp only
  rw [dite_eq_left (⟨hfk, hdk⟩ : (f0 k).type = Fintype (α k) ∧ (d0 k).type = DecidableEq (α k)),
    dif_pos hdk, dToMat_mk]
  letI := cast hfk (f0 k).val; letI := cast hdk (d0 k).val
  congr 1; exact Matrix.ext fun i i' => by rw [Matrix.diagonal_mul]; rfl

theorem op_good_neg [NumberField K] {n : Hy ℕ} [Fits S n] {A : Op S K G}
    (hA : A.Good n) : (-A).Good n ∧ Op.cost n (-A) = Op.cost n A := by
  have hn := Fits.large S (n := n)
  obtain ⟨j, α, _, _, a0, hα, _, _, ha, _, _, _⟩ := op_stage_aux' A
  have hm := payload_neg_eq A hα ha
  obtain ⟨tA, htA, hsA⟩ := hA.supp
  have hs : (-A).FiniteSupport := ⟨tA, htA, (op_supported_iff' (-A) tA hα hm).mpr
    (((op_supported_iff' A tA hα ha).mp hsA).mono fun k hk i i' g hg => by
      rw [dToMat_mk] at hg
      exact hk i i' g (by intro z; apply hg; change -((dToMat (α k) (MonoidAlgebra K G) (a0 k) i i').coeff g) = 0; simp [z]))⟩
  have hi : (-A).Integral := (op_integral_iff' (-A) hα hm).mpr
    (((op_integral_iff' A hα ha).mp hA.integral).mono fun k hk i i' g => by
      rw [dToMat_mk]
      exact (hk i i' g).neg)
  have hlog : (-A).logHouse = A.logHouse := by
    rw [op_logHouse_eq_at' (-A) hα hm, op_logHouse_eq_at' A hα ha]
    refine germ_eq.mpr (Eventually.of_forall fun k => congrArg sInf (Set.ext fun c =>
      and_congr_right fun _ => forall_congr' fun i => forall_congr' fun i' =>
        forall_congr' fun g => forall_congr' fun v => ?_))
    rw [dToMat_mk]
    change ‖v (-((dToMat (α k) (MonoidAlgebra K G) (a0 k) i i').coeff g))‖ ≤ _ ↔ _
    rw [map_neg, norm_neg]
  exact ⟨⟨hs, hi, hlog ▸ hA.bound⟩, by unfold Op.cost; rw [hlog]⟩

theorem op_good_sub [NumberField K] {n : Hy ℕ} [Fits S n] {A B : Op S K G}
    (hA : A.Good n) (hB : B.Good n) :
    (A - B).Good n ∧ Op.cost n (A - B) ≤ max (Op.cost n A) (Op.cost n B) := by
  have ⟨hng, hnc⟩ := op_good_neg hB
  rw [sub_eq_add_neg]
  have ⟨hg, hc⟩ := op_good_add hA hng
  exact ⟨hg, hc.trans_eq (by rw [hnc])⟩

theorem op_good_sum [NumberField K] {n : Hy ℕ} [Fits S n] {ι : Type*} {s : Finset ι}
    {f : ι → Op S K G} (h : ∀ i ∈ s, (f i).Good n) : (∑ i ∈ s, f i).Good n := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact (op_good_zero (Fits.large S (n := n))).1
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]
    exact (op_good_add h.1 (ih h.2)).1

theorem op_cost_sum_le [NumberField K] {n : Hy ℕ} [Fits S n] {ι : Type*} {s : Finset ι}
    {f : ι → Op S K G} {c : ℝ} (h : ∀ i ∈ s, (f i).Good n) (hc : 0 ≤ c)
    (hb : ∀ i ∈ s, Op.cost n (f i) ≤ c) : Op.cost n (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, (op_good_zero (S := S) (K := K) (G := G) (n := n) (Fits.large S (n := n))).2]
    exact hc
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h hb
    rw [Finset.sum_insert hi]
    exact (op_cost_add_le h.1 (op_good_sum h.2)).trans (max_le hb.1 (ih h.2 hb.2))

theorem op_integralAt_one {p : Nat.Primes} (v : FinEmb K p) :
    Op.IntegralAt v (1 : Op S K G) := by
  classical
  haveI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨j, α, _, d0, _, hα, _, hd0, _, _, hD', _⟩ := op_stage_aux' (S := S) (K := K) (G := G) 1
  have hm : payload (1 : Op S K G) = g j (fun k =>
      if h : (d0 k).type = DecidableEq (α k) then
        letI := cast h (d0 k).val
        ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 1⟩
      else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
    have hp1 : payload (1 : Op S K G) =
        GermKit.G.map₂ (fun (α : Type) (ed : D.{0}) =>
          if h : ed.type = DecidableEq α then
            (letI := cast h ed.val; (⟨Matrix α α (MonoidAlgebra K G), (1 : Matrix α α (MonoidAlgebra K G))⟩ : D.{0}))
          else ⟨Matrix α α (MonoidAlgebra K G), 0⟩) S.token (payload (inferInstance : HIdx S).idxDec) :=
      congrArg Subtype.val ((opObj S K G).store.apply_symm_apply _)
    rw [hp1, hα, hd0, GermKit.G.map₂_g]
  refine (op_integralAt_iff' v 1 hα hm).mpr (hD'.mono fun k hdk i i' g => ?_)
  rw [dif_pos hdk, dToMat_mk]
  letI := cast hdk (d0 k).val
  by_cases he : i = i'
  · subst he; simp only [Matrix.one_apply_eq, MonoidAlgebra.one_def]
    by_cases hg : g = 1
    · subst hg; simp [coeff_single_same'']
    · rw [coeff_single_ne'' (Ne.symm hg) _, map_zero, norm_zero]; norm_num
  · rw [Matrix.one_apply_ne he]
    show ‖v ((0 : MonoidAlgebra K G).coeff g)‖ ≤ 1
    rw [show (0 : MonoidAlgebra K G).coeff g = 0 from rfl, map_zero, norm_zero]; norm_num

theorem op_integralAt_of_integral [NumberField K] {p : Nat.Primes} (v : FinEmb K p)
    {M : Op S K G} (h : M.Integral) : Op.IntegralAt v M := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨j, α, _, _, mv, hα, _, _, hm, _, _, _⟩ := op_stage_aux' M
  refine (op_integralAt_iff' v M hα hm).mpr (((op_integral_iff' M hα hm).mp h).mono
    fun k hk i i' g => finEmb_norm_le_one v ⟨_, hk i i' g⟩)

theorem op_integralAt_zero {p : Nat.Primes} (v : FinEmb K p) :
    Op.IntegralAt v (0 : Op S K G) := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨j, α, _, _, _, hα, _, _, _, _, _, _⟩ := op_stage_aux' (S := S) (K := K) (G := G) 0
  have hm : payload (0 : Op S K G) = g j (fun k => (⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩ : D.{0})) := by
    have h0 : payload (0 : Op S K G) =
        GermKit.G.map (fun (α : Type) => (⟨Matrix α α (MonoidAlgebra K G), (0 : Matrix α α (MonoidAlgebra K G))⟩ : D.{0})) S.token :=
      congrArg Subtype.val ((opObj S K G).store.apply_symm_apply _)
    rw [h0, hα, GermKit.G.map_g]
  exact (op_integralAt_iff' v 0 hα hm).mpr (Eventually.of_forall fun k i i' g => by
    rw [dToMat_mk]
    show ‖v ((0 : MonoidAlgebra K G).coeff g)‖ ≤ 1
    rw [show (0 : MonoidAlgebra K G).coeff g = 0 from rfl, map_zero, norm_zero]; norm_num)

theorem op_integralAt_add {p : Nat.Primes} (v : FinEmb K p) {A B : Op S K G}
    (hA : Op.IntegralAt v A) (hB : Op.IntegralAt v B) : Op.IntegralAt v (A + B) := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨j, α, _, _, a0, b0, hα, _, _, ha, hb, _, _, _, _⟩ := op_pair_stage' A B
  have hm : payload (A + B) = g j (fun k =>
      (⟨Matrix (α k) (α k) (MonoidAlgebra K G),
        dToMat (α k) (MonoidAlgebra K G) (a0 k) + dToMat (α k) (MonoidAlgebra K G) (b0 k)⟩ : D.{0})) := by
    have h : payload (A + B) = NSA.G.map₃ (fun (α : Type) (a b : D.{0}) =>
        (⟨Matrix α α (MonoidAlgebra K G), dToMat α (MonoidAlgebra K G) a + dToMat α (MonoidAlgebra K G) b⟩ : D.{0}))
        S.token (payload A) (payload B) :=
      congrArg Subtype.val ((opObj S K G).store.apply_symm_apply _)
    rw [h, hα, ha, hb, NSA.G.map₃_g]
  refine (op_integralAt_iff' v (A + B) hα hm).mpr
    ((((op_integralAt_iff' v A hα ha).mp hA).and ((op_integralAt_iff' v B hα hb).mp hB)).mono
      fun k ⟨hkA, hkB⟩ i i' g => by
        rw [dToMat_mk]
        change ‖v (((dToMat (α k) (MonoidAlgebra K G) (a0 k) i i').coeff g) +
          ((dToMat (α k) (MonoidAlgebra K G) (b0 k) i i').coeff g))‖ ≤ 1
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hkA i i' g) (hkB i i' g)))

theorem op_integralAt_neg {p : Nat.Primes} (v : FinEmb K p) {A : Op S K G}
    (hA : Op.IntegralAt v A) : Op.IntegralAt v (-A) := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨j, α, _, _, a0, hα, _, _, ha, _, _, _⟩ := op_stage_aux' A
  have hm := payload_neg_eq A hα ha
  exact (op_integralAt_iff' v (-A) hα hm).mpr
    (((op_integralAt_iff' v A hα ha).mp hA).mono fun k hk i i' g => by
      rw [dToMat_mk]
      change ‖v (-((dToMat (α k) (MonoidAlgebra K G) (a0 k) i i').coeff g))‖ ≤ 1
      rw [map_neg, norm_neg]; exact hk i i' g)

theorem op_integralAt_sub {p : Nat.Primes} (v : FinEmb K p) {A B : Op S K G}
    (hA : Op.IntegralAt v A) (hB : Op.IntegralAt v B) : Op.IntegralAt v (A - B) := by
  rw [sub_eq_add_neg]; exact op_integralAt_add v hA (op_integralAt_neg v hB)

theorem op_integralAt_mul {p : Nat.Primes} (v : FinEmb K p) {A B : Op S K G}
    (hA : Op.IntegralAt v A) (hB : Op.IntegralAt v B) : Op.IntegralAt v (A * B) := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨j, α, f0, d0, a0, b0, hα, hf, hd0, ha, hb, hF', hD', _, _⟩ := op_pair_stage' A B
  have hm := payload_mul_eq' A B hα hf hd0 ha hb hF' hD'
  refine (op_integralAt_iff' v (A * B) hα hm).mpr
    ((hF'.and (hD'.and (((op_integralAt_iff' v A hα ha).mp hA).and
      ((op_integralAt_iff' v B hα hb).mp hB)))).mono fun k ⟨hfk, hdk, hkA, hkB⟩ i i' g => by
        rw [dite_eq_left (⟨hfk, hdk⟩ : (f0 k).type = Fintype (α k) ∧ (d0 k).type = DecidableEq (α k)), dToMat_mk]
        letI := cast hfk (f0 k).val; letI := cast hdk (d0 k).val
        rw [Matrix.mul_apply]
        have hsum_na : ∀ (ι : Type) (s : Finset ι) (f : ι → MonoidAlgebra K G),
            (∀ r ∈ s, ‖v ((f r).coeff g)‖ ≤ 1) → ‖v ((∑ r ∈ s, f r).coeff g)‖ ≤ 1 := by
          intro ι s f hf'
          classical
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty]
            show ‖v ((0 : MonoidAlgebra K G).coeff g)‖ ≤ 1
            rw [show (0 : MonoidAlgebra K G).coeff g = 0 from rfl, map_zero, norm_zero]; norm_num
          | insert a s ha' ih =>
            rw [Finset.sum_insert ha']
            change ‖v ((f a).coeff g + (∑ r ∈ s, f r).coeff g)‖ ≤ 1
            rw [map_add]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans
              (max_le (hf' a (Finset.mem_insert_self ..))
                (ih fun r hr => hf' r (Finset.mem_insert_of_mem hr)))
        classical
        refine hsum_na (α k) Finset.univ _ fun r _ => ?_
        rw [MonoidAlgebra.coeff_mul]
        have hfa : ∀ (s : Finset G) (F : G → K),
            (∀ h ∈ s, ‖v (F h)‖ ≤ 1) → ‖v (∑ h ∈ s, F h)‖ ≤ 1 := by
          intro s F hF'
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha' ih =>
            rw [Finset.sum_insert ha', map_add]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans
              (max_le (hF' a (Finset.mem_insert_self ..))
                (ih fun h hh => hF' h (Finset.mem_insert_of_mem hh)))
        classical
        refine hfa _ _ fun h _ => hfa _ _ fun h' _ => ?_
        by_cases hh' : h * h' = g <;> simp only [hh', ↓reduceIte]
        · rw [map_mul, norm_mul]
          exact mul_le_one₀ (hkA i r h) (norm_nonneg _) (hkB r i' h')
        · simp)

theorem op_integralAt_scalar {p : Nat.Primes} (v : FinEmb K p) {x : Hy K}
    {j : ShelfModel.Stage} {xv : Sample → K} (hx : x = germ j xv)
    (hle : ∀ᶠ k in base j,
      letI : Fact p.val.Prime := ⟨p.property⟩
      ‖v (xv k)‖ ≤ 1) :
    Op.IntegralAt v (Op.scalar (S := S) (G := G) x) := by
  classical
  haveI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨j1, α1, _, d1, _, hα1, _, hd1, _, _, hD1, _⟩ := op_stage_aux' (S := S) (K := K) (G := G) 1
  let j2 := j1.joint j
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j)
  let α k := α1 (r1 k); let d0 k := d1 (r1 k); let xv' k := xv (r2 k)
  have hα : S.token = g j2 α := hα1.trans (g_reidx r1 α1).symm
  have hd0 : payload (inferInstance : HIdx S).idxDec = g j2 d0 := hd1.trans (g_reidx r1 d1).symm
  have hx' : x = germ j2 xv' := hx.trans ((germEquiv K).injective (by
    rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx r2 xv).symm))
  have hD' := ev_reidx' (r := r1) hD1
  have hle' := ev_reidx' (r := r2) hle
  have hm := scalar_payload_rep' (S := S) (G := G) x hα hd0 hx' hD'
  refine (op_integralAt_iff' v _ hα hm).mpr ((hD'.and hle').mono fun k ⟨hdk, hlk⟩ i i' g => ?_)
  rw [dif_pos hdk, dToMat_mk]
  letI := cast hdk (d0 k).val
  by_cases he : i = i'
  · subst he; simp only [Matrix.diagonal_apply_eq]
    by_cases hg : g = 1
    · subst hg; rwa [coeff_single_same'']
    · rw [coeff_single_ne'' (Ne.symm hg) _, map_zero, norm_zero]; norm_num
  · rw [Matrix.diagonal_apply_ne _ he]
    show ‖v ((0 : MonoidAlgebra K G).coeff g)‖ ≤ 1
    rw [show (0 : MonoidAlgebra K G).coeff g = 0 from rfl, map_zero, norm_zero]; norm_num

theorem op_divAt_congr {n : Hy ℕ} {p : Nat.Primes} {v w : FinEmb K p} {d : ℝ} {M : Op S K G}
    (h : Op.DivAt n v d M) (he : VPlace.mk v = VPlace.mk w) : Op.DivAt n w d M := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨j, α, _, _, mv, hα, _, _, hm, _, _, _⟩ := op_stage_aux' (Op.qpow (S := S) (G := G) n p (-d) * M)
  exact (op_integralAt_iff' w _ hα hm).mpr
    (((op_integralAt_iff' v _ hα hm).mp h).mono fun k hk i i' g => by
      rw [← vplace_mk_eq_mk.mp he]; exact hk i i' g)

theorem op_divAt_zero {n : Hy ℕ} {p : Nat.Primes} {v : FinEmb K p} {d : ℝ} :
    Op.DivAt n v d (0 : Op S K G) := by
  unfold Op.DivAt; rw [mul_zero]; exact op_integralAt_zero v

theorem op_divAt_zero_iff {n : Hy ℕ} {p : Nat.Primes} {v : FinEmb K p} {M : Op S K G} :
    Op.DivAt n v 0 M ↔ Op.IntegralAt v M := by
  unfold Op.DivAt Op.qpow Op.qScalar
  rw [neg_zero, map_zero]
  have h1 : hyMap₂ (fun (q : ℕ) (k : ℤ) => (q : K) ^ k) (std p.val) (0 : Hy ℤ) = (1 : Hy K) := by
    rw [← germ_const ShelfModel.Stage.first p.val,
      show (0 : Hy ℤ) = germ ShelfModel.Stage.first (fun _ => (0 : ℤ)) from (germ_const _ _).symm,
      show (1 : Hy K) = germ ShelfModel.Stage.first (fun _ => (1 : K)) from (germ_const _ _).symm,
      hyMap₂_germ, germ_eq]
    exact Eventually.of_forall fun _ => zpow_zero _
  rw [h1, op_scalar_one, one_mul]

theorem op_divAt_add {n : Hy ℕ} {p : Nat.Primes} {v : FinEmb K p} {d : ℝ} {A B : Op S K G}
    (hA : Op.DivAt n v d A) (hB : Op.DivAt n v d B) : Op.DivAt n v d (A + B) := by
  unfold Op.DivAt at *; rw [mul_add]; exact op_integralAt_add v hA hB

theorem op_divAt_sub {n : Hy ℕ} {p : Nat.Primes} {v : FinEmb K p} {d : ℝ} {A B : Op S K G}
    (hA : Op.DivAt n v d A) (hB : Op.DivAt n v d B) : Op.DivAt n v d (A - B) := by
  unfold Op.DivAt at *; rw [mul_sub]; exact op_integralAt_sub v hA hB

theorem op_divAt_sum {n : Hy ℕ} {p : Nat.Primes} {v : FinEmb K p} {d : ℝ}
    {ι : Type*} {s : Finset ι} {f : ι → Op S K G}
    (h : ∀ i ∈ s, Op.DivAt n v d (f i)) : Op.DivAt n v d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact op_divAt_zero
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]
    exact op_divAt_add h.1 (ih h.2)

theorem op_qpow_add [CharZero K] (n : Hy ℕ) (p : Nat.Primes) (d e : ℝ) :
    Op.qpow (S := S) (K := K) (G := G) n p (d + e) =
      Op.qpow n p d * Op.qpow n p e := by
  unfold Op.qpow Op.qScalar
  rw [map_add, ← op_scalar_mul]
  congr 1
  obtain ⟨j, a, b, ha, hb⟩ := hy_pair' (Op.qExponent n p d) (Op.qExponent n p e)
  rw [ha, hb, ← germ_const j p.val]
  change hyMap₂ (fun (q : ℕ) (k : ℤ) => (q : K) ^ k) (germ j _) (hyMap₂ (· + ·) (germ j a) (germ j b)) =
    hyMap₂ (· * ·) (hyMap₂ (fun (q : ℕ) (k : ℤ) => (q : K) ^ k) (germ j _) (germ j a))
      (hyMap₂ (fun (q : ℕ) (k : ℤ) => (q : K) ^ k) (germ j _) (germ j b))
  simp only [hyMap₂_germ, germ_eq]
  exact Eventually.of_forall fun _ => zpow_add₀ (show (p.val : K) ≠ 0 from Nat.cast_ne_zero.mpr p.property.ne_zero) _ _

theorem op_qpow_zero (n : Hy ℕ) (p : Nat.Primes) :
    Op.qpow (S := S) (K := K) (G := G) n p 0 = 1 := by
  unfold Op.qpow Op.qScalar; rw [map_zero]
  have h1 : hyMap₂ (fun (q : ℕ) (k : ℤ) => (q : K) ^ k) (std p.val) (0 : Hy ℤ) = (1 : Hy K) := by
    rw [← germ_const ShelfModel.Stage.first p.val,
      show (0 : Hy ℤ) = germ ShelfModel.Stage.first (fun _ => (0 : ℤ)) from (germ_const _ _).symm,
      show (1 : Hy K) = germ ShelfModel.Stage.first (fun _ => (1 : K)) from (germ_const _ _).symm,
      hyMap₂_germ, germ_eq]
    exact Eventually.of_forall fun _ => zpow_zero _
  rw [h1, op_scalar_one]

theorem op_divAt_mul [CharZero K] {n : Hy ℕ} {p : Nat.Primes} {v : FinEmb K p} {d e : ℝ} {A B : Op S K G}
    (hA : Op.DivAt n v d A) (hB : Op.DivAt n v e B) : Op.DivAt n v (d + e) (A * B) := by
  unfold Op.DivAt at *
  rw [neg_add, op_qpow_add, mul_assoc, ← mul_assoc (Op.qpow n p (-e)) A B,
    show Op.qpow n p (-e) = Op.scalar (Op.qScalar n p (-e)) from rfl,
    (op_scalar_commute _ A).eq, mul_assoc A, ← mul_assoc (Op.qpow n p (-d)) A]
  exact op_integralAt_mul v hA hB

theorem op_divAt_mul_left [CharZero K] {n : Hy ℕ} {p : Nat.Primes} {v : FinEmb K p} {d : ℝ} {A B : Op S K G}
    (hB : Op.DivAt n v d B) (hA : Op.IntegralAt v A) : Op.DivAt n v d (A * B) := by
  simpa only [zero_add] using op_divAt_mul (op_divAt_zero_iff.mpr hA) hB

theorem op_divAt_mul_right [CharZero K] {n : Hy ℕ} {p : Nat.Primes} {v : FinEmb K p} {d : ℝ} {A B : Op S K G}
    (hA : Op.DivAt n v d A) (hB : Op.IntegralAt v B) : Op.DivAt n v d (A * B) := by
  simpa only [add_zero] using op_divAt_mul hA (op_divAt_zero_iff.mpr hB)

theorem op_divAt_mono [NumberField K] {n : Hy ℕ} [Fits S n] {p : Nat.Primes} {v : FinEmb K p}
    {d e : ℝ} {A : Op S K G} (h : Op.DivAt n v d A) (he : e ≤ d) : Op.DivAt n v e A := by
  unfold Op.DivAt at *
  rw [show -e = (d - e) + -d by ring, op_qpow_add, mul_assoc]
  exact op_integralAt_mul v
    (op_integralAt_of_integral v (op_good_qpow (S := S) (K := K) (G := G) (n := n) p (sub_nonneg.mpr he)).1.integral) h

theorem op_qpow_left_neg' [CharZero K] (n : Hy ℕ) (p : Nat.Primes) (d : ℝ) (A : Op S K G) :
    Op.qpow n p d * (Op.qpow n p (-d) * A) = A := by
  rw [← mul_assoc, ← op_qpow_add, add_neg_cancel, op_qpow_zero, one_mul]

theorem op_qpow_mul_neg' [CharZero K] (n : Hy ℕ) (p : Nat.Primes) (d : ℝ) :
    Op.qpow (S := S) (K := K) (G := G) n p d * Op.qpow n p (-d) = 1 := by
  rw [← op_qpow_add, add_neg_cancel, op_qpow_zero]

theorem op_integralAt_qpow_other [NumberField K] (n : Hy ℕ) (q : Nat.Primes) (d : ℝ)
    {p : Nat.Primes} (v : FinEmb K p) (h : q ≠ p) :
    Op.IntegralAt v (Op.qpow (S := S) (K := K) (G := G) n q d) := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨j, zv, hz⟩ := hy_single' (Op.qExponent n q d)
  have hsc : Op.qScalar (K := K) n q d = germ j (fun k => (q.val : K) ^ (zv k)) :=
    (qScalar_arch_germ (K := K) n q d hz).1
  exact op_integralAt_scalar v hsc (Eventually.of_forall fun k => by
    rw [map_zpow₀, map_natCast, norm_zpow, cp_unit_other' q p h, one_zpow])

theorem op_div_good [NumberField K] {n : Hy ℕ} [Fits S n] {p : Nat.Primes} {d c : ℝ}
    {A : Op S K G} (hA : A.Good n) (hv : ∀ v : FinEmb K p, Op.DivAt n v d A)
    (hc : 0 ≤ c) (he : Op.cost n A ≤ d + c) :
    (Op.qpow n p (-d) * A).Good n ∧ Op.cost n (Op.qpow n p (-d) * A) ≤ c := by
  have hn := Fits.large S (n := n)
  obtain ⟨j1, α1, f1, d1, a1, hα1, hf1, hd1, ha1, hF1, hD1, _⟩ := op_stage_aux' A
  obtain ⟨j2, zv0, hz0⟩ := hy_single' (Op.qExponent n p (-d))
  let j := j1.joint j2
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j2)
  let α k := α1 (r1 k); let f0 k := f1 (r1 k); let d0 k := d1 (r1 k); let a0 k := a1 (r1 k)
  let zv k := zv0 (r2 k)
  have hα : S.token = g j α := hα1.trans (g_reidx r1 α1).symm
  have hf : payload (inferInstance : HIdx S).idxFin = g j f0 := hf1.trans (g_reidx r1 f1).symm
  have hd0 : payload (inferInstance : HIdx S).idxDec = g j d0 := hd1.trans (g_reidx r1 d1).symm
  have ha : payload A = g j a0 := ha1.trans (g_reidx r1 a1).symm
  have hz : Op.qExponent n p (-d) = germ j zv := hz0.trans ((germEquiv ℤ).injective (by
    rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx r2 zv0).symm))
  have hF' := ev_reidx' (r := r1) hF1
  have hD' := ev_reidx' (r := r1) hD1
  let xv : Sample → K := fun k => (p.val : K) ^ (zv k)
  have ⟨hsc, hql⟩ := qScalar_arch_germ (K := K) n p (-d) hz
  have hm := payload_scalar_mul_eq (Op.qScalar (K := K) n p (-d)) A hα hf hd0 ha hsc hF' hD'
  obtain ⟨tA, htA, hsA⟩ := hA.supp
  have hs : (Op.qpow n p (-d) * A).FiniteSupport := ⟨tA, htA,
    (op_supported_iff' _ tA hα hm).mpr (((op_supported_iff' A tA hα ha).mp hsA).mono
      fun k hk i i' g hg => by
        rw [dToMat_mk] at hg
        change (MonoidAlgebra.single (1 : G) (xv k) * dToMat (α k) (MonoidAlgebra K G) (a0 k) i i').coeff g ≠ 0 at hg
        rw [ma_coeff_single_mul] at hg
        exact hk i i' g (fun z => hg (by rw [z, mul_zero])))⟩
  have hi : (Op.qpow n p (-d) * A).Integral := by
    have hAint := (op_integral_iff' A hα ha).mp hA.integral
    have hvp : ∀ w : FinEmb K p, ∀ᶠ k in base j,
        letI : Fact p.val.Prime := ⟨p.property⟩
        ‖w ((xv k) * 1)‖ ≤ 1 → True := fun _ => Eventually.of_forall fun _ _ => trivial
    have hdiv_all : ∀ᶠ k in base j, ∀ (w : FinEmb K p) i i' g,
        letI : Fact p.val.Prime := ⟨p.property⟩
        ‖w (xv k * (dToMat (α k) (MonoidAlgebra K G) (a0 k) i i').coeff g)‖ ≤ 1 := by
      haveI : Fact p.val.Prime := ⟨p.property⟩
      have hfin_emb : Finite (FinEmb K p) := inferInstance
      have hall := eventually_all.mpr fun (w : FinEmb K p) =>
        (op_integralAt_iff' w (Op.qpow n p (-d) * A) hα hm).mp (hv w)
      refine hall.mono fun k hk w i i' g => ?_
      have hkw := hk w i i' g
      rw [dToMat_mk] at hkw
      change ‖w ((MonoidAlgebra.single (1 : G) (xv k) * dToMat (α k) (MonoidAlgebra K G) (a0 k) i i').coeff g)‖ ≤ 1 at hkw
      rwa [ma_coeff_single_mul] at hkw
    refine (op_integral_iff' _ hα hm).mpr ((hAint.and hdiv_all).mono fun k ⟨hkA, hkV⟩ i i' g => ?_)
    rw [dToMat_mk]
    change IsIntegral ℤ ((MonoidAlgebra.single (1 : G) (xv k) * dToMat (α k) (MonoidAlgebra K G) (a0 k) i i').coeff g)
    rw [ma_coeff_single_mul]
    refine integral_of_fin fun q w => ?_
    by_cases hqp : p = q
    · subst q; exact hkV w i i' g
    · rw [map_mul, norm_mul]
      have h1 : ‖w (xv k)‖ = 1 := by
        dsimp [xv]; rw [map_zpow₀, map_natCast, norm_zpow, cp_unit_other' p q hqp, one_zpow]
      rw [h1, one_mul]
      exact finEmb_norm_le_one w ⟨_, hkA i i' g⟩
  let x : Hy ℝ := max (qLog_def n p (-d) + A.logHouse) 0
  have hlogA := op_logHouse_eq_at' A hα ha
  have hfin := op_hfin_at' j α hα
  let cA : Sample → ℝ := fun k => sInf {r : ℝ | 0 ≤ r ∧ ∀ i i' g (v : Arch K),
    ‖v (((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i').coeff g)‖ ≤ Real.exp r}
  have hbdA : ∀ᶠ k in base j, ∀ i i' g (v : Arch K),
      ‖v (((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i').coeff g)‖ ≤ Real.exp (cA k) := by
    have hsup := (op_supported_iff' A tA hα ha).mp hsA
    refine (hfin.and hsup).mono fun k ⟨hfk, hsk⟩ => ?_
    haveI := hfk
    haveI := htA.fintype
    haveI : Fintype (Arch K) := Fintype.ofFinite (Arch K)
    have hne : {r : ℝ | 0 ≤ r ∧ ∀ i i' g (v : Arch K),
        ‖v (((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i').coeff g)‖ ≤ Real.exp r}.Nonempty := by
      let val : α k × α k × tA × Arch K → ℝ := fun q =>
        max 0 (Real.log ‖q.2.2.2 (((dToMat (α k) (MonoidAlgebra K G) (a0 k)) q.1 q.2.1).coeff q.2.2.1.1)‖)
      have hb : BddAbove (Set.range val) := (Set.finite_range val).bddAbove
      refine ⟨max 0 (sSup (Set.range val)), le_max_left _ _, fun i i' g v => ?_⟩
      by_cases hg : ((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i').coeff g = 0
      · rw [hg, map_zero, norm_zero]; exact (Real.exp_pos _).le
      · have hpos : 0 < ‖v (((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i').coeff g)‖ :=
          norm_pos_iff.mpr ((map_ne_zero v).mpr hg)
        have hmem : max 0 (Real.log ‖v (((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i').coeff g)‖) ∈ Set.range val :=
          ⟨(i, i', ⟨g, hsk i i' g hg⟩, v), rfl⟩
        exact (Real.exp_log hpos).symm.le.trans (Real.exp_le_exp.mpr
          (((le_max_right 0 _).trans (le_csSup hb hmem)).trans (le_max_right 0 _)))
    intro i i' g v
    by_cases hg : ((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i').coeff g = 0
    · rw [hg, map_zero, norm_zero]; exact (Real.exp_pos _).le
    · apply le_of_forall_pos_le_add; intro ε hε
      have hbdd : BddBelow {r : ℝ | 0 ≤ r ∧ ∀ i i' g (v : Arch K),
          ‖v (((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i').coeff g)‖ ≤ Real.exp r} :=
        ⟨0, fun _ hr => hr.1⟩
      obtain ⟨δ, hδ, hdel⟩ := Metric.tendsto_nhds_nhds.mp (Real.continuous_exp.continuousAt (x := cA k)).tendsto ε hε
      obtain ⟨r', hr', hlt⟩ := exists_lt_of_csInf_lt hne (show cA k < cA k + δ by linarith)
      have hexp : |Real.exp r' - Real.exp (cA k)| < ε := hdel (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd hr'))]; linarith)
      linarith [hr'.2 i i' g v, (abs_lt.mp hexp).2]
  have hx_eq : x = germ j (fun k => max ((zv k : ℝ) * Real.log p.val + cA k) 0) := by
    rw [show x = max (qLog_def n p (-d) + A.logHouse) 0 from rfl, hql, hlogA,
      show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
    change hyMap₂ max (hyMap₂ (· + ·) (germ j _) (germ j cA)) (germ j _) = _
    simp only [hyMap₂_germ]
  have hle : (Op.qpow n p (-d) * A).logHouse ≤ x := by
    unfold Op.qpow
    rw [op_logHouse_eq_at' _ hα hm, hx_eq]
    refine (hyPred₂_iff (· ≤ ·)).mpr (hbdA.mono fun k hk => ?_)
    refine csInf_le ⟨0, fun _ hr => hr.1⟩ ⟨le_max_right _ _, fun i i' g v => ?_⟩
    change ‖v ((dToMat (α k) (MonoidAlgebra K G) ⟨Matrix (α k) (α k) (MonoidAlgebra K G), _⟩ i i').coeff g)‖ ≤ _
    rw [dToMat_mk]
    change ‖v ((MonoidAlgebra.single (1 : G) (xv k) * dToMat (α k) (MonoidAlgebra K G) (a0 k) i i').coeff g)‖ ≤ _
    rw [ma_coeff_single_mul, map_mul, norm_mul]
    have hxnorm : ‖v (xv k)‖ = Real.exp ((zv k : ℝ) * Real.log p.val) := by
      dsimp [xv]
      rw [map_zpow₀, map_natCast, norm_zpow,
        show ‖(p.val : ℂ)‖ = (p.val : ℝ) from Complex.norm_natCast p.val, exp_zpow_log']
    rw [hxnorm]
    exact (mul_le_mul_of_nonneg_left (hk i i' g v) (Real.exp_pos _).le).trans
      ((Real.exp_add ..).symm.le.trans (Real.exp_le_exp.mpr (le_max_left _ _)))
  have hst_sum : HasSt ((qLog_def n p (-d) + A.logHouse) / hnatToReal n) (-d + Op.cost n A) := by
    rw [show (qLog_def n p (-d) + A.logHouse) / hnatToReal n =
      qLog_def n p (-d) / hnatToReal n + A.logHouse / hnatToReal n by ring]
    exact hasSt_add' (qLog_hasSt' hn p (-d)) (op_good_hasSt hn hA)
  have hxst : HasSt (x / hnatToReal n) (max (-d + Op.cost n A) 0) := by
    have hpos := cast_pos_of_fits hn
    rw [show x / hnatToReal n = max ((qLog_def n p (-d) + A.logHouse) / hnatToReal n) ((0 : Hy ℝ) / hnatToReal n) from
      (max_div_div_right hpos.le _ _).symm, zero_div]
    exact hasSt_max' hst_sum (hasSt_iff.mpr fun ε hε => by
      simpa [show std 0 = (0 : Hy ℝ) from rfl] using std_strictMono hε)
  have h0 : (0 : Hy ℝ) ≤ (Op.qpow n p (-d) * A).logHouse := by
    obtain ⟨j', α', _, _, mv', hα', _, _, hm', _, _, _⟩ := op_stage_aux' (Op.qpow n p (-d) * A)
    rw [op_logHouse_eq_at' _ hα' hm', show (0 : Hy ℝ) = germ j' (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Real.sInf_nonneg fun _ hr => hr.1)
  have hg_x : Grow 2 x (hnatToReal n) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (|max (-d + Op.cost n A) 0| + 1)
    refine ⟨m, ?_⟩
    have hpos := cast_pos_of_fits hn
    have h1 := hasSt_iff.mp hxst 1 one_pos
    have htri := abs_sub_abs_le_abs_sub (x / hnatToReal n) (std (max (-d + Op.cost n A) 0))
    have habs : |std (max (-d + Op.cost n A) 0)| = std |max (-d + Op.cost n A) 0| := by
      by_cases hcp : 0 ≤ max (-d + Op.cost n A) 0
      · rw [abs_of_nonneg ((show std 0 = (0 : Hy ℝ) from rfl).symm.le.trans (std_strictMono.monotone hcp)), abs_of_nonneg hcp]
      · push Not at hcp
        rw [abs_of_neg ((std_strictMono hcp).trans_eq rfl), abs_of_neg hcp]; exact hyMap_std _ _
    rw [habs] at htri
    have hsum : std 1 + std |max (-d + Op.cost n A) 0| = std (|max (-d + Op.cost n A) 0| + 1) := by
      rw [← std_add]; congr 1; ring
    have h2 : |x / hnatToReal n| < std (|max (-d + Op.cost n A) 0| + 1) := by linarith
    have h3 : std (|max (-d + Op.cost n A) 0| + 1) ≤ max 2 |(2 : Hy ℝ)| ^ m := by
      rw [abs_of_nonneg (by norm_num : (0 : Hy ℝ) ≤ 2), max_self]
      have hpow := std_two_pow' m
      rw [← hpow]
      exact std_strictMono.monotone (hm.le.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))))
    have h4 := h2.le.trans h3
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at h4
    rwa [abs_of_pos hpos]
  have hgm : Grow 2 (Op.qpow n p (-d) * A).logHouse (hnatToReal n) := by
    obtain ⟨m, hm⟩ := hg_x
    exact ⟨m, by rw [abs_of_nonneg h0]; exact hle.trans ((le_abs_self x).trans hm)⟩
  have hG : (Op.qpow n p (-d) * A).Good n := ⟨hs, hi, hgm⟩
  have hcost_le : Op.cost n (Op.qpow n p (-d) * A) ≤ max (-d + Op.cost n A) 0 := by
    have h1 := op_good_hasSt hn hG
    have hpos := cast_pos_of_fits hn
    have hdiv := div_le_div_of_nonneg_right hle hpos.le
    by_contra hlt; push Not at hlt
    have ha := (abs_lt.mp (hasSt_iff.mp h1 ((Op.cost n (Op.qpow n p (-d) * A) - max (-d + Op.cost n A) 0) / 2) (by linarith))).1
    have hb := (abs_lt.mp (hasSt_iff.mp hxst ((Op.cost n (Op.qpow n p (-d) * A) - max (-d + Op.cost n A) 0) / 2) (by linarith))).2
    have h3 : std (Op.cost n (Op.qpow n p (-d) * A) - max (-d + Op.cost n A) 0) =
        std (Op.cost n (Op.qpow n p (-d) * A)) - std (max (-d + Op.cost n A) 0) := by
      have := std_add (Op.cost n (Op.qpow n p (-d) * A) - max (-d + Op.cost n A) 0) (max (-d + Op.cost n A) 0)
      simp only [sub_add_cancel] at this; linarith
    have h4 : std ((Op.cost n (Op.qpow n p (-d) * A) - max (-d + Op.cost n A) 0) / 2) +
        std ((Op.cost n (Op.qpow n p (-d) * A) - max (-d + Op.cost n A) 0) / 2) =
        std (Op.cost n (Op.qpow n p (-d) * A) - max (-d + Op.cost n A) 0) := by
      rw [← std_add]; congr 1; ring
    linarith
  exact ⟨hG, hcost_le.trans (max_le (by linarith) hc)⟩

theorem op_crt_one [NumberField K] [Nonempty S] {n : Hy ℕ} [Fits S n]
    {p : Nat.Primes} (v : FinEmb K p) {d : ℝ} (hd : 0 ≤ d) :
    ∃ B : Op S K G, (∃ x : Hy K, B = Op.scalar x) ∧ B.Good n ∧ Op.cost n B ≤ d ∧
      Op.DivAt n v d (1 - B) ∧
      ∀ w : FinEmb K p, VPlace.mk w ≠ VPlace.mk v → Op.DivAt n w d B := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  have hn := Fits.large S (n := n)
  obtain ⟨j, zv, hz⟩ := hy_single' (Op.qExponent n p d)
  have ⟨hsc, hql⟩ := qScalar_arch_germ (K := K) n p d hz
  have hqr : ∀ᶠ k in base j, (0 : ℝ) ≤ (zv k : ℝ) * Real.log p.val := by
    have := qLog_nonneg' hn p hd
    rw [hql, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const _ _).symm] at this
    exact (hyPred₂_iff (· ≤ ·)).mp this
  have hpt : ∀ k, ∃ y : K,
      ((0 : ℝ) ≤ (zv k : ℝ) * Real.log p.val →
        y ≠ 0 ∧ IsIntegral ℤ y ∧
        (∀ w : Arch K, ‖w y‖ ≤ Real.exp (adelicCost K + (zv k : ℝ) * Real.log p.val)) ∧
        ‖v (1 - y)‖ ≤ Real.exp (-((zv k : ℝ) * Real.log p.val)) ∧
        ∀ w : FinEmb K p, VPlace.mk w ≠ VPlace.mk v →
          ‖w y‖ ≤ Real.exp (-((zv k : ℝ) * Real.log p.val))) := fun k => by
    by_cases hk : (0 : ℝ) ≤ (zv k : ℝ) * Real.log p.val
    · classical
      obtain ⟨y, hy, hi, ha, h⟩ := approx_prime_aux
        (fun _ => (zv k : ℝ) * Real.log p.val)
        (fun u => if u = VPlace.mk v then 1 else 0)
        (adelicCost K + (zv k : ℝ) * Real.log p.val)
        (fun _ => hk)
        (fun w => ⟨(p.val : K) ^ (zv k), vn_qScalar_le n p d w hz k⟩)
        (fun w => by by_cases hw : VPlace.mk w = VPlace.mk v <;> simp [hw])
        (by simp [← Finset.sum_mul, vplace_sum_weight])
      refine ⟨y, fun _ => ⟨hy, hi, ha, ?_, ?_⟩⟩
      · rw [← neg_sub y 1, map_neg, norm_neg]; simpa using h v
      · intro w hw; simpa [hw] using h w
    · exact ⟨0, fun h => (hk h).elim⟩
  choose yv hyv using hpt
  let x : Hy K := germ j yv
  let B : Op S K G := Op.scalar x
  have hBsc : ∃ y : Hy K, B = Op.scalar y := ⟨x, rfl⟩
  obtain ⟨j1, α1, _, d1, _, hα1, _, hd1, _, _, hD1, _⟩ := op_stage_aux' (S := S) (K := K) (G := G) 1
  let j2 := j1.joint j
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j)
  let α k := α1 (r1 k); let d0 k := d1 (r1 k); let yv' k := yv (r2 k); let zv' k := zv (r2 k)
  have hα : S.token = g j2 α := hα1.trans (g_reidx r1 α1).symm
  have hd0 : payload (inferInstance : HIdx S).idxDec = g j2 d0 := hd1.trans (g_reidx r1 d1).symm
  have hx' : x = germ j2 yv' := (germEquiv K).injective (by
    rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx r2 yv).symm)
  have hD' := ev_reidx' (r := r1) hD1
  have hqr' := ev_reidx' (r := r2) hqr
  have hBm := scalar_payload_rep' (S := S) (G := G) x hα hd0 hx' hD'
  have hs : B.FiniteSupport := ⟨{1}, Set.finite_singleton 1,
    (op_supported_iff' B {1} hα hBm).mpr (hD'.mono fun k hdk i i' g hg => by
      rw [dif_pos hdk, dToMat_mk] at hg
      letI := cast hdk (d0 k).val
      by_cases he : i = i'
      · subst he; simp only [Matrix.diagonal_apply_eq] at hg
        by_contra h1; exact hg (coeff_single_ne'' (Ne.symm h1) _)
      · rw [Matrix.diagonal_apply_ne _ he] at hg
        exact absurd rfl hg)⟩
  have hi : B.Integral := (op_integral_iff' B hα hBm).mpr ((hD'.and hqr').mono fun k ⟨hdk, hqk⟩ i i' g => by
    rw [dif_pos hdk, dToMat_mk]
    letI := cast hdk (d0 k).val
    by_cases he : i = i'
    · subst he; simp only [Matrix.diagonal_apply_eq]
      by_cases hg : g = 1
      · subst hg; rw [coeff_single_same'']; exact (hyv (r2 k) hqk).2.1
      · rw [coeff_single_ne'' (Ne.symm hg) _]; exact (isIntegral_zero : IsIntegral ℤ (0 : K))
    · rw [Matrix.diagonal_apply_ne _ he]; exact (isIntegral_zero : IsIntegral ℤ (0 : K)))
  let bd : Hy ℝ := std (adelicCost K) + qLog_def n p d
  have hbd_eq : bd = germ j2 (fun k => adelicCost K + (zv' k : ℝ) * Real.log p.val) := by
    have hz' : Op.qExponent n p d = germ j2 zv' := hz.trans ((germEquiv ℤ).injective (by
      rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx r2 zv).symm))
    have hql' := (qScalar_arch_germ (K := K) n p d hz').2
    rw [show bd = std (adelicCost K) + qLog_def n p d from rfl, hql', ← germ_const j2 (adelicCost K)]
    exact hyMap₂_germ (· + ·) j2 _ _
  have had_nn : 0 ≤ adelicCost K := by
    unfold adelicCost
    have h1 : (0 : ℝ) ≤ Real.log (Module.finrank ℚ K : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have h2 : 0 ≤ Conjectures.Bsd.SeedPlace.rdLog K := by
      unfold Conjectures.Bsd.SeedPlace.rdLog
      apply div_nonneg _ (by exact_mod_cast Module.finrank_pos.le)
      apply Real.log_nonneg
      have hdne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
      exact_mod_cast Int.one_le_abs hdne
    nlinarith
  have hle : B.logHouse ≤ bd := by
    rw [op_logHouse_eq_at' B hα hBm, hbd_eq]
    refine (hyPred₂_iff (· ≤ ·)).mpr ((hD'.and hqr').mono fun k ⟨hdk, hqk⟩ => ?_)
    refine csInf_le ⟨0, fun _ hr => hr.1⟩ ⟨by linarith, fun i i' g w => ?_⟩
    rw [dif_pos hdk, dToMat_mk]
    letI := cast hdk (d0 k).val
    by_cases he : i = i'
    · subst he; simp only [Matrix.diagonal_apply_eq]
      by_cases hg : g = 1
      · subst hg; rw [coeff_single_same'']; exact (hyv (r2 k) hqk).2.2.1 w
      · rw [coeff_single_ne'' (Ne.symm hg) _, map_zero, norm_zero]; exact (Real.exp_pos _).le
    · rw [Matrix.diagonal_apply_ne _ he]
      show ‖w ((0 : MonoidAlgebra K G).coeff g)‖ ≤ _
      rw [show (0 : MonoidAlgebra K G).coeff g = 0 from rfl, map_zero, norm_zero]; exact (Real.exp_pos _).le
  have hbd_st : HasSt (bd / hnatToReal n) d := by
    rw [show bd / hnatToReal n = std (adelicCost K) / hnatToReal n + qLog_def n p d / hnatToReal n by ring]
    simpa only [zero_add] using hasSt_add' (hasSt_std_div' hn (adelicCost K)) (qLog_hasSt' hn p d)
  have h0B : (0 : Hy ℝ) ≤ B.logHouse := by
    rw [op_logHouse_eq_at' B hα hBm, show (0 : Hy ℝ) = germ j2 (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Real.sInf_nonneg fun _ hr => hr.1)
  have hBg : B.Good n := ⟨hs, hi, by
    have hgx : Grow 2 bd (hnatToReal n) := by
      obtain ⟨m, hm⟩ := exists_nat_gt (|d| + 1)
      refine ⟨m, ?_⟩
      have hpos := cast_pos_of_fits hn
      have h1 := hasSt_iff.mp hbd_st 1 one_pos
      have htri := abs_sub_abs_le_abs_sub (bd / hnatToReal n) (std d)
      have habs : |std d| = std |d| := by
        rw [abs_of_nonneg ((show std 0 = (0 : Hy ℝ) from rfl).symm.le.trans (std_strictMono.monotone hd)), abs_of_nonneg hd]
      rw [habs] at htri
      have hsum : std 1 + std |d| = std (|d| + 1) := by rw [← std_add]; congr 1; ring
      have h2 : |bd / hnatToReal n| < std (|d| + 1) := by linarith
      have hpow := std_two_pow' m
      have h3 : std (|d| + 1) ≤ max 2 |(2 : Hy ℝ)| ^ m := by
        rw [abs_of_nonneg (by norm_num : (0 : Hy ℝ) ≤ 2), max_self, ← hpow]
        exact std_strictMono.monotone (hm.le.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))))
      have h4 := h2.le.trans h3
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at h4
      rwa [abs_of_pos hpos]
    obtain ⟨m, hm⟩ := hgx
    exact ⟨m, by rw [abs_of_nonneg h0B]; exact hle.trans ((le_abs_self bd).trans hm)⟩⟩
  have hBc : Op.cost n B ≤ d := by
    have h1 := op_good_hasSt hn hBg
    have hdiv := div_le_div_of_nonneg_right hle (cast_pos_of_fits hn).le
    by_contra hlt; push Not at hlt
    have ha := (abs_lt.mp (hasSt_iff.mp h1 ((Op.cost n B - d) / 2) (by linarith))).1
    have hb := (abs_lt.mp (hasSt_iff.mp hbd_st ((Op.cost n B - d) / 2) (by linarith))).2
    have h3 : std (Op.cost n B - d) = std (Op.cost n B) - std d := by
      have := std_add (Op.cost n B - d) d; simp only [sub_add_cancel] at this; linarith
    have h4 : std ((Op.cost n B - d) / 2) + std ((Op.cost n B - d) / 2) = std (Op.cost n B - d) := by
      rw [← std_add]; congr 1; ring
    linarith
  have h1B : Op.DivAt n v d (1 - B) := by
    unfold Op.DivAt Op.qpow
    rw [show (1 : Op S K G) - B = Op.scalar (1 - x) from by
      rw [← op_scalar_one, show B = Op.scalar x from rfl]
      exact (by
        have hsub : Op.scalar (S := S) (G := G) (1 - x) = Op.scalar 1 - Op.scalar x := by
          obtain ⟨ja, αa, _, da, _, hαa, _, hda, _, _, hDa, _⟩ := op_stage_aux' (S := S) (K := K) (G := G) 1
          obtain ⟨jb, xv0, hx0⟩ := hy_single' x
          let jc := ja.joint jb
          let ra := Reidx.grow (ShelfModel.Stage.le_joint_left ja jb)
          let rb := Reidx.grow (ShelfModel.Stage.le_joint_right ja jb)
          let αc k := αa (ra k); let dac k := da (ra k); let xvc k := xv0 (rb k)
          have hαc : S.token = g jc αc := hαa.trans (g_reidx ra αa).symm
          have hdac : payload (inferInstance : HIdx S).idxDec = g jc dac := hda.trans (g_reidx ra da).symm
          have hxc : x = germ jc xvc := hx0.trans ((germEquiv K).injective (by
            rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx rb xv0).symm))
          have hDc := ev_reidx' (r := ra) hDa
          have h1c : (1 : Hy K) = germ jc (fun _ => (1 : K)) := (germ_const jc 1).symm
          have h1xc : (1 - x : Hy K) = germ jc (fun k => 1 - xvc k) := by
            rw [h1c, hxc]; exact hyMap₂_germ (· - ·) jc _ _
          apply payload_inj
          rw [scalar_payload_rep' (1 - x) hαc hdac h1xc hDc,
            payload_sub_eq _ _ hαc
              (scalar_payload_rep' 1 hαc hdac h1c hDc)
              (scalar_payload_rep' x hαc hdac hxc hDc)]
          refine geq.mpr (hDc.mono fun k hdk => ?_)
          dsimp only
          have hsub_d : ∀ (d : D.{0}) (hd : d.type = DecidableEq (αc k)),
              letI := cast hd d.val
              (⟨Matrix (αc k) (αc k) (MonoidAlgebra K G),
                Matrix.diagonal (fun _ : αc k => MonoidAlgebra.single (1 : G) (1 - xvc k))⟩ : D.{0}) =
              ⟨Matrix (αc k) (αc k) (MonoidAlgebra K G),
                dToMat (αc k) (MonoidAlgebra K G) ⟨Matrix (αc k) (αc k) (MonoidAlgebra K G),
                  Matrix.diagonal (fun _ : αc k => MonoidAlgebra.single (1 : G) (1 : K))⟩ -
                dToMat (αc k) (MonoidAlgebra K G) ⟨Matrix (αc k) (αc k) (MonoidAlgebra K G),
                  Matrix.diagonal (fun _ : αc k => MonoidAlgebra.single (1 : G) (xvc k))⟩⟩ := by
            intro d hd; letI := cast hd d.val
            rw [dToMat_mk, dToMat_mk]; congr 1; ext i i'
            by_cases he : i = i'
            · subst he; simp [Matrix.diagonal_apply_eq, MonoidAlgebra.single_sub]
            · simp [Matrix.diagonal_apply_ne _ he]
          convert hsub_d (dac k) hdk using 1
          · exact dite_eq_left hdk
          · congr 1; exact congrArg₂ (· - ·) (congrArg (dToMat (αc k) (MonoidAlgebra K G)) (dite_eq_left hdk))
              (congrArg (dToMat (αc k) (MonoidAlgebra K G)) (dite_eq_left hdk))
        exact hsub.symm)]
    rw [← op_scalar_mul]
    have hz_neg : Op.qExponent n p (-d) = germ j2 (fun k => -(zv' k)) := by
      have hzv' : germ j zv = germ j2 zv' := (germEquiv ℤ).injective (by
        rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx r2 zv).symm)
      rw [map_neg, hz, hzv']
      exact hyMap_germ Neg.neg j2 zv'
    have hqneg_sc : Op.qScalar (K := K) n p (-d) = germ j2 (fun k => (p.val : K) ^ (-(zv' k))) :=
      (qScalar_arch_germ (K := K) n p (-d) hz_neg).1
    have hprod_eq : Op.qScalar (K := K) n p (-d) * (1 - x) =
        germ j2 (fun k => (p.val : K) ^ (-(zv' k)) * (1 - yv' k)) := by
      rw [hqneg_sc, show (1 : Hy K) - x = germ j2 (fun k => 1 - yv' k) from by
        rw [show (1 : Hy K) = germ j2 (fun _ => (1 : K)) from (germ_const _ _).symm, hx']
        exact hyMap₂_germ (· - ·) j2 _ _]
      exact hyMap₂_germ (· * ·) j2 _ _
    refine op_integralAt_scalar v hprod_eq (hqr'.mono fun k hqk => ?_)
    rw [map_mul, norm_mul, map_zpow₀, map_natCast, norm_zpow, cp_norm_p]
    have he := (hyv (r2 k) hqk).2.2.2.1
    rw [Real.exp_neg, exp_zpow_log'] at he
    have hp_pos : 0 < (p.val : ℝ) ^ (zv' k) := zpow_pos (by exact_mod_cast p.property.pos) _
    rw [show ((p.val : ℝ)⁻¹) ^ (-(zv' k)) = (p.val : ℝ) ^ (zv' k) by rw [inv_zpow, zpow_neg, inv_inv]]
    exact (mul_le_mul_of_nonneg_left he hp_pos.le).trans_eq (mul_inv_cancel₀ hp_pos.ne')
  have hBelse : ∀ w : FinEmb K p, VPlace.mk w ≠ VPlace.mk v → Op.DivAt n w d B := fun w hw => by
    unfold Op.DivAt Op.qpow
    rw [show B = Op.scalar x from rfl, ← op_scalar_mul]
    have hz_neg : Op.qExponent n p (-d) = germ j2 (fun k => -(zv' k)) := by
      have hzv' : germ j zv = germ j2 zv' := (germEquiv ℤ).injective (by
        rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx r2 zv).symm)
      rw [map_neg, hz, hzv']
      exact hyMap_germ Neg.neg j2 zv'
    have hqneg_sc : Op.qScalar (K := K) n p (-d) = germ j2 (fun k => (p.val : K) ^ (-(zv' k))) :=
      (qScalar_arch_germ (K := K) n p (-d) hz_neg).1
    have hprod_eq : Op.qScalar (K := K) n p (-d) * x =
        germ j2 (fun k => (p.val : K) ^ (-(zv' k)) * yv' k) := by
      rw [hqneg_sc, hx']; exact hyMap₂_germ (· * ·) j2 _ _
    refine op_integralAt_scalar w hprod_eq (hqr'.mono fun k hqk => ?_)
    rw [map_mul, norm_mul, map_zpow₀, map_natCast, norm_zpow, cp_norm_p,
      show ((p.val : ℝ)⁻¹) ^ (-(zv' k)) = (p.val : ℝ) ^ (zv' k) by rw [inv_zpow, zpow_neg, inv_inv]]
    have he := (hyv (r2 k) hqk).2.2.2.2 w hw
    rw [Real.exp_neg, exp_zpow_log'] at he
    have hp_pos : 0 < (p.val : ℝ) ^ (zv' k) := zpow_pos (by exact_mod_cast p.property.pos) _
    exact (mul_le_mul_of_nonneg_left he hp_pos.le).trans_eq (mul_inv_cancel₀ hp_pos.ne')
  exact ⟨B, hBsc, hBg, hBc, h1B, hBelse⟩

theorem op_small_scalar [NumberField K] [Nonempty S] {n : Hy ℕ} [Fits S n]
    {p : Nat.Primes} (v : FinEmb K p) {d : ℝ} (hd : 0 ≤ d) :
    ∃ B : Op S K G, B ≠ 0 ∧ (∃ x : Hy K, B = Op.scalar x) ∧ B.Good n ∧
      Op.cost n B ≤ VPlaceWeight (VPlace.mk v) * d ∧ Op.DivAt n v d B := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  have hn := Fits.large S (n := n)
  obtain ⟨j, zv, hz⟩ := hy_single' (Op.qExponent n p d)
  have ⟨_, hql⟩ := qScalar_arch_germ (K := K) n p d hz
  have hqr : ∀ᶠ k in base j, (0 : ℝ) ≤ (zv k : ℝ) * Real.log p.val := by
    have := qLog_nonneg' hn p hd
    rw [hql, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const _ _).symm] at this
    exact (hyPred₂_iff (· ≤ ·)).mp this
  have hpt : ∀ k, ∃ y : K,
      ((0 : ℝ) ≤ (zv k : ℝ) * Real.log p.val →
        y ≠ 0 ∧ IsIntegral ℤ y ∧
        (∀ w : Arch K, ‖w y‖ ≤ Real.exp (adelicCost K + VPlaceWeight (VPlace.mk v) * ((zv k : ℝ) * Real.log p.val))) ∧
        ‖v y‖ ≤ Real.exp (-((zv k : ℝ) * Real.log p.val))) := fun k => by
    by_cases hk : (0 : ℝ) ≤ (zv k : ℝ) * Real.log p.val
    · obtain ⟨y, hy⟩ := small_finite_aux v ((zv k : ℝ) * Real.log p.val) hk
        (fun w => ⟨(p.val : K) ^ (zv k), vn_qScalar_le n p d w hz k⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose yv hyv using hpt
  let x : Hy K := germ j yv
  have hxne : x ≠ 0 := fun h0 => by
    have h1 : ∀ᶠ k in base j, yv k = 0 := germ_eq.mp (h0.trans (germ_const j (0 : K)).symm)
    obtain ⟨k, hk0, hqk⟩ := (h1.and hqr).exists
    exact (hyv k hqk).1 hk0
  let B : Op S K G := Op.scalar x
  obtain ⟨j1, α1, _, d1, _, hα1, _, hd1, _, _, hD1, _⟩ := op_stage_aux' (S := S) (K := K) (G := G) 1
  let j2 := j1.joint j
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j)
  let α k := α1 (r1 k); let d0 k := d1 (r1 k); let yv' k := yv (r2 k); let zv' k := zv (r2 k)
  have hα : S.token = g j2 α := hα1.trans (g_reidx r1 α1).symm
  have hd0 : payload (inferInstance : HIdx S).idxDec = g j2 d0 := hd1.trans (g_reidx r1 d1).symm
  have hx' : x = germ j2 yv' := (germEquiv K).injective (by
    rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx r2 yv).symm)
  have hD' := ev_reidx' (r := r1) hD1
  have hqr' := ev_reidx' (r := r2) hqr
  have hBm := scalar_payload_rep' (S := S) (G := G) x hα hd0 hx' hD'
  have hs : B.FiniteSupport := ⟨{1}, Set.finite_singleton 1,
    (op_supported_iff' B {1} hα hBm).mpr (hD'.mono fun k hdk i i' g hg => by
      rw [dif_pos hdk, dToMat_mk] at hg
      letI := cast hdk (d0 k).val
      by_cases he : i = i'
      · subst he; simp only [Matrix.diagonal_apply_eq] at hg
        by_contra h1; exact hg (coeff_single_ne'' (Ne.symm h1) _)
      · rw [Matrix.diagonal_apply_ne _ he] at hg
        exact absurd rfl hg)⟩
  have hi : B.Integral := (op_integral_iff' B hα hBm).mpr ((hD'.and hqr').mono fun k ⟨hdk, hqk⟩ i i' g => by
    rw [dif_pos hdk, dToMat_mk]
    letI := cast hdk (d0 k).val
    by_cases he : i = i'
    · subst he; simp only [Matrix.diagonal_apply_eq]
      by_cases hg : g = 1
      · subst hg; rw [coeff_single_same'']; exact (hyv (r2 k) hqk).2.1
      · rw [coeff_single_ne'' (Ne.symm hg) _]; exact (isIntegral_zero : IsIntegral ℤ (0 : K))
    · rw [Matrix.diagonal_apply_ne _ he]; exact (isIntegral_zero : IsIntegral ℤ (0 : K)))
  let bd : Hy ℝ := std (adelicCost K) + std (VPlaceWeight (VPlace.mk v)) * qLog_def n p d
  have hbd_eq : bd = germ j2 (fun k => adelicCost K + VPlaceWeight (VPlace.mk v) * ((zv' k : ℝ) * Real.log p.val)) := by
    have hz' : Op.qExponent n p d = germ j2 zv' := hz.trans ((germEquiv ℤ).injective (by
      rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx r2 zv).symm))
    have hql' := (qScalar_arch_germ (K := K) n p d hz').2
    rw [show bd = std (adelicCost K) + std (VPlaceWeight (VPlace.mk v)) * qLog_def n p d from rfl,
      hql', ← germ_const j2 (adelicCost K), ← germ_const j2 (VPlaceWeight (VPlace.mk v))]
    change hyMap₂ (· + ·) (germ j2 _) (hyMap₂ (· * ·) (germ j2 _) (germ j2 _)) = _
    simp only [hyMap₂_germ]
  have had_nn : 0 ≤ adelicCost K := by
    unfold adelicCost
    have h1 : (0 : ℝ) ≤ Real.log (Module.finrank ℚ K : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have h2 : 0 ≤ Conjectures.Bsd.SeedPlace.rdLog K := by
      unfold Conjectures.Bsd.SeedPlace.rdLog
      apply div_nonneg _ (by exact_mod_cast Module.finrank_pos.le)
      apply Real.log_nonneg
      have hdne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
      exact_mod_cast Int.one_le_abs hdne
    nlinarith
  have hwt_nn : 0 ≤ VPlaceWeight (VPlace.mk v) := (VPlaceWeight_pos _).le
  have hle : B.logHouse ≤ bd := by
    rw [op_logHouse_eq_at' B hα hBm, hbd_eq]
    refine (hyPred₂_iff (· ≤ ·)).mpr ((hD'.and hqr').mono fun k ⟨hdk, hqk⟩ => ?_)
    refine csInf_le ⟨0, fun _ hr => hr.1⟩ ⟨by nlinarith, fun i i' g w => ?_⟩
    rw [dif_pos hdk, dToMat_mk]
    letI := cast hdk (d0 k).val
    by_cases he : i = i'
    · subst he; simp only [Matrix.diagonal_apply_eq]
      by_cases hg : g = 1
      · subst hg; rw [coeff_single_same'']; exact (hyv (r2 k) hqk).2.2.1 w
      · rw [coeff_single_ne'' (Ne.symm hg) _, map_zero, norm_zero]; exact (Real.exp_pos _).le
    · rw [Matrix.diagonal_apply_ne _ he]
      show ‖w ((0 : MonoidAlgebra K G).coeff g)‖ ≤ _
      rw [show (0 : MonoidAlgebra K G).coeff g = 0 from rfl, map_zero, norm_zero]; exact (Real.exp_pos _).le
  have hwd : 0 ≤ VPlaceWeight (VPlace.mk v) * d := mul_nonneg hwt_nn hd
  have hbd_st : HasSt (bd / hnatToReal n) (VPlaceWeight (VPlace.mk v) * d) := by
    rw [show bd / hnatToReal n = std (adelicCost K) / hnatToReal n +
      std (VPlaceWeight (VPlace.mk v)) * (qLog_def n p d / hnatToReal n) by ring]
    simpa only [zero_add] using hasSt_add' (hasSt_std_div' hn (adelicCost K))
      (hasSt_mul_std_left' (VPlaceWeight (VPlace.mk v)) (qLog_hasSt' hn p d))
  have h0B : (0 : Hy ℝ) ≤ B.logHouse := by
    rw [op_logHouse_eq_at' B hα hBm, show (0 : Hy ℝ) = germ j2 (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Real.sInf_nonneg fun _ hr => hr.1)
  have hBg : B.Good n := ⟨hs, hi, by
    have hgx : Grow 2 bd (hnatToReal n) := by
      obtain ⟨m, hm⟩ := exists_nat_gt (|VPlaceWeight (VPlace.mk v) * d| + 1)
      refine ⟨m, ?_⟩
      have hpos := cast_pos_of_fits hn
      have h1 := hasSt_iff.mp hbd_st 1 one_pos
      have htri := abs_sub_abs_le_abs_sub (bd / hnatToReal n) (std (VPlaceWeight (VPlace.mk v) * d))
      have habs : |std (VPlaceWeight (VPlace.mk v) * d)| = std |VPlaceWeight (VPlace.mk v) * d| := by
        rw [abs_of_nonneg ((show std 0 = (0 : Hy ℝ) from rfl).symm.le.trans (std_strictMono.monotone hwd)), abs_of_nonneg hwd]
      rw [habs] at htri
      have hsum : std 1 + std |VPlaceWeight (VPlace.mk v) * d| = std (|VPlaceWeight (VPlace.mk v) * d| + 1) := by
        rw [← std_add]; congr 1; ring
      have h2 : |bd / hnatToReal n| < std (|VPlaceWeight (VPlace.mk v) * d| + 1) := by linarith
      have hpow := std_two_pow' m
      have h3 : std (|VPlaceWeight (VPlace.mk v) * d| + 1) ≤ max 2 |(2 : Hy ℝ)| ^ m := by
        rw [abs_of_nonneg (by norm_num : (0 : Hy ℝ) ≤ 2), max_self, ← hpow]
        exact std_strictMono.monotone (hm.le.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))))
      have h4 := h2.le.trans h3
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at h4
      rwa [abs_of_pos hpos]
    obtain ⟨m, hm⟩ := hgx
    exact ⟨m, by rw [abs_of_nonneg h0B]; exact hle.trans ((le_abs_self bd).trans hm)⟩⟩
  have hBc : Op.cost n B ≤ VPlaceWeight (VPlace.mk v) * d := by
    have h1 := op_good_hasSt hn hBg
    have hdiv := div_le_div_of_nonneg_right hle (cast_pos_of_fits hn).le
    by_contra hlt; push Not at hlt
    have ha := (abs_lt.mp (hasSt_iff.mp h1 ((Op.cost n B - VPlaceWeight (VPlace.mk v) * d) / 2) (by linarith))).1
    have hb := (abs_lt.mp (hasSt_iff.mp hbd_st ((Op.cost n B - VPlaceWeight (VPlace.mk v) * d) / 2) (by linarith))).2
    have h3 : std (Op.cost n B - VPlaceWeight (VPlace.mk v) * d) =
        std (Op.cost n B) - std (VPlaceWeight (VPlace.mk v) * d) := by
      have := std_add (Op.cost n B - VPlaceWeight (VPlace.mk v) * d) (VPlaceWeight (VPlace.mk v) * d)
      simp only [sub_add_cancel] at this; linarith
    have h4 : std ((Op.cost n B - VPlaceWeight (VPlace.mk v) * d) / 2) +
        std ((Op.cost n B - VPlaceWeight (VPlace.mk v) * d) / 2) =
        std (Op.cost n B - VPlaceWeight (VPlace.mk v) * d) := by
      rw [← std_add]; congr 1; ring
    linarith
  have hBv : Op.DivAt n v d B := by
    unfold Op.DivAt Op.qpow
    rw [show B = Op.scalar x from rfl, ← op_scalar_mul]
    have hz_neg : Op.qExponent n p (-d) = germ j2 (fun k => -(zv' k)) := by
      have hzv' : germ j zv = germ j2 zv' := (germEquiv ℤ).injective (by
        rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx r2 zv).symm)
      rw [map_neg, hz, hzv']
      exact hyMap_germ Neg.neg j2 zv'
    have hqneg_sc : Op.qScalar (K := K) n p (-d) = germ j2 (fun k => (p.val : K) ^ (-(zv' k))) :=
      (qScalar_arch_germ (K := K) n p (-d) hz_neg).1
    have hprod_eq : Op.qScalar (K := K) n p (-d) * x =
        germ j2 (fun k => (p.val : K) ^ (-(zv' k)) * yv' k) := by
      rw [hqneg_sc, hx']; exact hyMap₂_germ (· * ·) j2 _ _
    refine op_integralAt_scalar v hprod_eq (hqr'.mono fun k hqk => ?_)
    rw [map_mul, norm_mul, map_zpow₀, map_natCast, norm_zpow, cp_norm_p,
      show ((p.val : ℝ)⁻¹) ^ (-(zv' k)) = (p.val : ℝ) ^ (zv' k) by rw [inv_zpow, zpow_neg, inv_inv]]
    have he := (hyv (r2 k) hqk).2.2.2
    rw [Real.exp_neg, exp_zpow_log'] at he
    have hp_pos : 0 < (p.val : ℝ) ^ (zv' k) := zpow_pos (by exact_mod_cast p.property.pos) _
    exact (mul_le_mul_of_nonneg_left he hp_pos.le).trans_eq (mul_inv_cancel₀ hp_pos.ne')
  exact ⟨B, op_scalar_ne_zero hxne, ⟨x, rfl⟩, hBg, hBc, hBv⟩

theorem op_bezout_scalar [NumberField K] [Nonempty S] {n : Hy ℕ} [Fits S n]
    {p q : Nat.Primes} (hp : p ≠ q) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    ∃ g h : Op S K G, Op.qpow n q e * g + Op.qpow n p d * h = 1 ∧
      g.Good n ∧ (∃ x : Hy K, g = Op.scalar x) ∧
      h.Good n ∧ (∃ y : Hy K, h = Op.scalar y) := by
  -- Use `op_crt_one` at every v : VPlace K p on `qpow n q (-e)`? Even simpler:
  -- For `q^e` vs `p^d`, just use standard integer `Nat.gcdA` / `Nat.gcdB` at every coordinate k!
  have hn := Fits.large S (n := n)
  obtain ⟨j, zv, hz⟩ := hy_single' (Op.qExponent n q e)
  obtain ⟨j', wv, hw⟩ := hy_single' (Op.qExponent n p d)
  let j2 := j.joint j'
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j j')
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j j')
  let z k := zv (r1 k); let w k := wv (r2 k)
  have hz2 : Op.qExponent n q e = germ j2 z := hz.trans ((germEquiv ℤ).injective (by
    rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx r1 zv).symm))
  have hw2 : Op.qExponent n p d = germ j2 w := hw.trans ((germEquiv ℤ).injective (by
    rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx r2 wv).symm))
  have hz_nn : ∀ᶠ k in base j2, (0 : ℤ) ≤ z k := by
    have := qExponent_nonneg' hn q he
    rw [hz2, show (0 : Hy ℤ) = germ j2 (fun _ => (0 : ℤ)) from (germ_const _ _).symm] at this
    exact (hyPred₂_iff (· ≤ ·)).mp this
  have hw_nn : ∀ᶠ k in base j2, (0 : ℤ) ≤ w k := by
    have := qExponent_nonneg' hn p hd
    rw [hw2, show (0 : Hy ℤ) = germ j2 (fun _ => (0 : ℤ)) from (germ_const _ _).symm] at this
    exact (hyPred₂_iff (· ≤ ·)).mp this
  let aN : Sample → ℕ := fun k => q.val ^ (z k).toNat
  let bN : Sample → ℕ := fun k => p.val ^ (w k).toNat
  have hcop : ∀ k, Nat.Coprime (aN k) (bN k) := fun k =>
    ((Nat.coprime_primes q.property p.property).mpr (fun h => hp (Subtype.ext h.symm))).pow _ _
  -- Reduce gcdA modulo bN so |u k| ≤ bN k, and set v k := (1 - aN k * u k) / bN k so |v k| ≤ aN k!
  let uZ : Sample → ℤ := fun k => (Nat.gcdA (aN k) (bN k)) % (bN k : ℤ)
  let vZ : Sample → ℤ := fun k => (1 - (aN k : ℤ) * uZ k) / (bN k : ℤ)
  have hbez : ∀ k, (aN k : ℤ) * uZ k + (bN k : ℤ) * vZ k = 1 := fun k => by
    have hbg : (aN k : ℤ) * Nat.gcdA (aN k) (bN k) + (bN k : ℤ) * Nat.gcdB (aN k) (bN k) = 1 := by
      have := Nat.gcd_eq_gcd_ab (aN k) (bN k)
      rw [(hcop k).gcd_eq_one] at this
      push_cast at this; linarith
    have hbpos : (bN k : ℤ) ≠ 0 := by exact_mod_cast (pow_pos p.property.pos _).ne'
    have hmod : (aN k : ℤ) * uZ k ≡ 1 [ZMOD (bN k : ℤ)] := by
      change ((aN k : ℤ) * (Nat.gcdA (aN k) (bN k) % (bN k : ℤ))) % (bN k : ℤ) = 1 % (bN k : ℤ)
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have : (aN k : ℤ) * Nat.gcdA (aN k) (bN k) = 1 + (bN k : ℤ) * (-Nat.gcdB (aN k) (bN k)) := by linarith
      rw [this, Int.add_mul_emod_self_left]
    have hdvd : (bN k : ℤ) ∣ 1 - (aN k : ℤ) * uZ k := by
      exact Int.modEq_iff_dvd.mp hmod
    have hdm := Int.mul_ediv_cancel' hdvd
    linarith
  have hu_bdd : ∀ k, |(uZ k : ℝ)| ≤ (bN k : ℝ) := fun k => by
    have hbpos : (0 : ℤ) < (bN k : ℤ) := by exact_mod_cast pow_pos p.property.pos _
    have h1 : 0 ≤ uZ k := Int.emod_nonneg _ hbpos.ne'
    have h2 : uZ k < (bN k : ℤ) := Int.emod_lt_of_pos _ hbpos
    rw [abs_of_nonneg (by exact_mod_cast h1)]
    exact_mod_cast h2.le
  have hv_bdd : ∀ k, |(vZ k : ℝ)| ≤ (aN k : ℝ) + 1 := fun k => by
    have hbpos : (0 : ℝ) < (bN k : ℝ) := by exact_mod_cast pow_pos p.property.pos _
    have h1 : (bN k : ℝ) * (vZ k : ℝ) = 1 - (aN k : ℝ) * (uZ k : ℝ) := by
      have hb : (aN k : ℝ) * (uZ k : ℝ) + (bN k : ℝ) * (vZ k : ℝ) = 1 := by exact_mod_cast hbez k
      linarith
    have hu := hu_bdd k
    have hapos : (0 : ℝ) ≤ (aN k : ℝ) := by positivity
    rw [show (vZ k : ℝ) = (1 - (aN k : ℝ) * (uZ k : ℝ)) / (bN k : ℝ) by field_simp [hbpos.ne']; linarith,
      abs_div, abs_of_pos hbpos, div_le_iff₀ hbpos]
    calc |1 - (aN k : ℝ) * (uZ k : ℝ)| ≤ |1| + |(aN k : ℝ) * (uZ k : ℝ)| := abs_sub _ _
      _ = 1 + (aN k : ℝ) * |(uZ k : ℝ)| := by rw [abs_one, abs_mul, abs_of_nonneg hapos]
      _ ≤ 1 + (aN k : ℝ) * (bN k : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left hu hapos]
      _ ≤ ((aN k : ℝ) + 1) * (bN k : ℝ) := by
          have hb1 : (1 : ℝ) ≤ (bN k : ℝ) := by exact_mod_cast pow_pos p.property.pos _
          linarith
  let x : Hy K := germ j2 (fun k => (uZ k : K))
  let y : Hy K := germ j2 (fun k => (vZ k : K))
  let gO : Op S K G := Op.scalar x
  let hO : Op S K G := Op.scalar y
  have hbeq : Op.qpow n q e * gO + Op.qpow n p d * hO = 1 := by
    obtain ⟨ja, αa, fa, da, _, hαa, hfa, hda, _, hFa, hDa, _⟩ := op_stage_aux' (S := S) (K := K) (G := G) 1
    let jc := ja.joint j2
    let ra := Reidx.grow (ShelfModel.Stage.le_joint_left ja j2)
    let rb := Reidx.grow (ShelfModel.Stage.le_joint_right ja j2)
    let αc k := αa (ra k); let dac k := da (ra k)
    have hαc : S.token = g jc αc := hαa.trans (g_reidx ra αa).symm
    have hdac : payload (inferInstance : HIdx S).idxDec = g jc dac := hda.trans (g_reidx ra da).symm
    have hDc := ev_reidx' (r := ra) hDa
    have hz_c : Op.qExponent n q e = germ jc (fun k => z (rb k)) := hz2.trans ((germEquiv ℤ).injective (by
      rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx rb z).symm))
    have hw_c : Op.qExponent n p d = germ jc (fun k => w (rb k)) := hw2.trans ((germEquiv ℤ).injective (by
      rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx rb w).symm))
    have hznn_c := ev_reidx' (r := rb) hz_nn
    have hwnn_c := ev_reidx' (r := rb) hw_nn
    have hqs_c := (qScalar_arch_germ (K := K) n q e hz_c).1
    have hps_c := (qScalar_arch_germ (K := K) n p d hw_c).1
    have hxc : x = germ jc (fun k => (uZ (rb k) : K)) := (germEquiv K).injective (by
      rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx rb _).symm)
    have hyc : y = germ jc (fun k => (vZ (rb k) : K)) := (germEquiv K).injective (by
      rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx rb _).symm)
    have hsum_sc : Op.qScalar (K := K) n q e * x + Op.qScalar (K := K) n p d * y = 1 := by
      rw [hqs_c, hps_c, hxc, hyc,
        show (1 : Hy K) = germ jc (fun _ => (1 : K)) from (germ_const _ _).symm]
      change hyMap₂ (· + ·) (hyMap₂ (· * ·) (germ jc _) (germ jc _))
        (hyMap₂ (· * ·) (germ jc _) (germ jc _)) = germ jc _
      simp only [hyMap₂_germ, germ_eq]
      refine (hznn_c.and hwnn_c).mono fun k ⟨hzk, hwk⟩ => ?_
      dsimp only
      have h1 : (q.val : K) ^ (z (rb k)) = (aN (rb k) : K) := by
        dsimp [aN]; rw [← Int.toNat_of_nonneg hzk, zpow_natCast]; push_cast; rfl
      have h2 : (p.val : K) ^ (w (rb k)) = (bN (rb k) : K) := by
        dsimp [bN]; rw [← Int.toNat_of_nonneg hwk, zpow_natCast]; push_cast; rfl
      rw [h1, h2]
      have hb : (aN (rb k) : K) * (uZ (rb k) : K) + (bN (rb k) : K) * (vZ (rb k) : K) = 1 := by exact_mod_cast hbez (rb k)
      exact hb
    rw [show Op.qpow n q e * gO + Op.qpow n p d * hO = Op.scalar (Op.qScalar n q e * x + Op.qScalar n p d * y) from by
      unfold Op.qpow; rw [← op_scalar_mul, ← op_scalar_mul]
      have hsc_add : ∀ u v : Hy K, Op.scalar (S := S) (G := G) u + Op.scalar v = Op.scalar (u + v) := fun u v => by
        obtain ⟨ju, uv, vv, hu, hv⟩ := hy_pair' u v
        let jd := ja.joint ju
        let ra' := Reidx.grow (ShelfModel.Stage.le_joint_left ja ju)
        let rb' := Reidx.grow (ShelfModel.Stage.le_joint_right ja ju)
        let αd k := αa (ra' k); let dad k := da (ra' k)
        have hαd : S.token = g jd αd := hαa.trans (g_reidx ra' αa).symm
        have hdad : payload (inferInstance : HIdx S).idxDec = g jd dad := hda.trans (g_reidx ra' da).symm
        have hDd := ev_reidx' (r := ra') hDa
        have hud : u = germ jd (fun k => uv (rb' k)) := hu.trans ((germEquiv K).injective (by
          rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx rb' uv).symm))
        have hvd : v = germ jd (fun k => vv (rb' k)) := hv.trans ((germEquiv K).injective (by
          rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx rb' vv).symm))
        have huvd : u + v = germ jd (fun k => uv (rb' k) + vv (rb' k)) := by
          rw [hud, hvd]; exact hyMap₂_germ (· + ·) jd _ _
        apply payload_inj
        have hpadd : payload (Op.scalar (S := S) (G := G) u + Op.scalar v) =
            NSA.G.map₃ (fun (α : Type) (a b : D.{0}) =>
              (⟨Matrix α α (MonoidAlgebra K G), dToMat α (MonoidAlgebra K G) a + dToMat α (MonoidAlgebra K G) b⟩ : D.{0}))
              S.token (payload (Op.scalar u)) (payload (Op.scalar v)) :=
          congrArg Subtype.val ((opObj S K G).store.apply_symm_apply _)
        rw [hpadd, scalar_payload_rep' u hαd hdad hud hDd, scalar_payload_rep' v hαd hdad hvd hDd,
          scalar_payload_rep' (u + v) hαd hdad huvd hDd, hαd, NSA.G.map₃_g]
        refine geq.mpr (hDd.mono fun k hdk => ?_)
        dsimp only
        have hadd_d : ∀ (d : D.{0}) (hd : d.type = DecidableEq (αd k)),
            letI := cast hd d.val
            (⟨Matrix (αd k) (αd k) (MonoidAlgebra K G),
              dToMat (αd k) (MonoidAlgebra K G) ⟨Matrix (αd k) (αd k) (MonoidAlgebra K G),
                Matrix.diagonal (fun _ : αd k => MonoidAlgebra.single (1 : G) (uv (rb' k)))⟩ +
              dToMat (αd k) (MonoidAlgebra K G) ⟨Matrix (αd k) (αd k) (MonoidAlgebra K G),
                Matrix.diagonal (fun _ : αd k => MonoidAlgebra.single (1 : G) (vv (rb' k)))⟩⟩ : D.{0}) =
            ⟨Matrix (αd k) (αd k) (MonoidAlgebra K G),
              Matrix.diagonal (fun _ : αd k => MonoidAlgebra.single (1 : G) (uv (rb' k) + vv (rb' k)))⟩ := by
          intro d hd; letI := cast hd d.val
          rw [dToMat_mk, dToMat_mk]; congr 1; ext i i'
          by_cases he : i = i'
          · subst he; simp [Matrix.diagonal_apply_eq, MonoidAlgebra.single_add]
          · simp [Matrix.diagonal_apply_ne _ he]
        convert hadd_d (dad k) hdk using 1
        · congr 1; exact congrArg₂ (· + ·) (congrArg (dToMat (αd k) (MonoidAlgebra K G)) (dite_eq_left hdk))
            (congrArg (dToMat (αd k) (MonoidAlgebra K G)) (dite_eq_left hdk))
        · exact dite_eq_left hdk
      exact hsc_add ..]
    rw [hsum_sc, op_scalar_one]
  -- Goodness of gO and hO (both have integer scalar entries bounded by q^e and p^d!)
  have hscalar_good : ∀ (z0 : Sample → ℤ) (bd : Hy ℝ),
      (∀ k, ∀ v : Arch K, ‖v (z0 k : K)‖ ≤ Real.exp 0 + |(z0 k : ℝ)|) →
      (∀ᶠ k in base j2, 0 ≤ |(z0 k : ℝ)|) →
      (bd = germ j2 (fun k => Real.log (1 + |(z0 k : ℝ)|))) →
      Grow 2 bd (hnatToReal n) →
      (Op.scalar (S := S) (G := G) (germ j2 (fun k => (z0 k : K)))).Good n := by
    intro z0 bd _ _ hbd hgx
    obtain ⟨ja, αa, _, da, _, hαa, _, hda, _, _, hDa, _⟩ := op_stage_aux' (S := S) (K := K) (G := G) 1
    let jc := ja.joint j2
    let ra := Reidx.grow (ShelfModel.Stage.le_joint_left ja j2)
    let rb := Reidx.grow (ShelfModel.Stage.le_joint_right ja j2)
    let αc k := αa (ra k); let dac k := da (ra k)
    have hαc : S.token = g jc αc := hαa.trans (g_reidx ra αa).symm
    have hdac : payload (inferInstance : HIdx S).idxDec = g jc dac := hda.trans (g_reidx ra da).symm
    have hDc := ev_reidx' (r := ra) hDa
    have hsc_c : germ j2 (fun k => (z0 k : K)) = germ jc (fun k => (z0 (rb k) : K)) :=
      (germEquiv K).injective (by rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx rb _).symm)
    have hm := scalar_payload_rep' (S := S) (G := G) _ hαc hdac hsc_c hDc
    have hs : (Op.scalar (S := S) (K := K) (G := G) (germ j2 (fun k => (z0 k : K)))).FiniteSupport := ⟨{1}, Set.finite_singleton 1,
      (op_supported_iff' _ {1} hαc hm).mpr (hDc.mono fun k hdk i i' g' hg => by
        rw [dif_pos hdk, dToMat_mk] at hg
        letI := cast hdk (dac k).val
        by_cases he : i = i'
        · subst he; simp only [Matrix.diagonal_apply_eq] at hg
          by_contra h1; exact hg (coeff_single_ne'' (Ne.symm h1) _)
        · rw [Matrix.diagonal_apply_ne _ he] at hg; exact absurd rfl hg)⟩
    have hi : (Op.scalar (S := S) (K := K) (G := G) (germ j2 (fun k => (z0 k : K)))).Integral := (op_integral_iff' _ hαc hm).mpr (hDc.mono fun k hdk i i' g' => by
      rw [dif_pos hdk, dToMat_mk]
      letI := cast hdk (dac k).val
      by_cases he : i = i'
      · subst he; simp only [Matrix.diagonal_apply_eq]
        by_cases hg : g' = 1
        · subst hg; rw [coeff_single_same'']; exact isIntegral_intCast _
        · rw [coeff_single_ne'' (Ne.symm hg) _]; exact (isIntegral_zero : IsIntegral ℤ (0 : K))
      · rw [Matrix.diagonal_apply_ne _ he]; exact (isIntegral_zero : IsIntegral ℤ (0 : K)))
    have hbd_c : bd = germ jc (fun k => Real.log (1 + |(z0 (rb k) : ℝ)|)) :=
      hbd.trans ((germEquiv ℝ).injective (by rw [germEquiv_germ', germEquiv_germ']; exact (g_reidx rb _).symm))
    have hle : (Op.scalar (S := S) (K := K) (G := G) (germ j2 (fun k => (z0 k : K)))).logHouse ≤ bd := by
      rw [op_logHouse_eq_at' _ hαc hm, hbd_c]
      refine (hyPred₂_iff (· ≤ ·)).mpr (hDc.mono fun k hdk => ?_)
      refine csInf_le ⟨0, fun _ hr => hr.1⟩ ⟨Real.log_nonneg (by linarith [abs_nonneg (z0 (rb k) : ℝ)]),
        fun i i' g' v => ?_⟩
      rw [dif_pos hdk, dToMat_mk]
      letI := cast hdk (dac k).val
      by_cases he : i = i'
      · subst he; simp only [Matrix.diagonal_apply_eq]
        by_cases hg : g' = 1
        · subst hg; rw [coeff_single_same'', map_intCast, Complex.norm_intCast,
            Real.exp_log (by linarith [abs_nonneg (z0 (rb k) : ℝ)])]
          linarith
        · rw [coeff_single_ne'' (Ne.symm hg) _, map_zero, norm_zero]; exact (Real.exp_pos _).le
      · rw [Matrix.diagonal_apply_ne _ he]
        show ‖v ((0 : MonoidAlgebra K G).coeff g')‖ ≤ _
        rw [show (0 : MonoidAlgebra K G).coeff g' = 0 from rfl, map_zero, norm_zero]; exact (Real.exp_pos _).le
    have h0' : (0 : Hy ℝ) ≤ (Op.scalar (S := S) (K := K) (G := G) (germ j2 (fun k => (z0 k : K)))).logHouse := by
      rw [op_logHouse_eq_at' _ hαc hm, show (0 : Hy ℝ) = germ jc (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
      exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Real.sInf_nonneg fun _ hr => hr.1)
    obtain ⟨m, hm'⟩ := hgx
    exact ⟨hs, hi, ⟨m, by rw [abs_of_nonneg h0']; exact hle.trans ((le_abs_self bd).trans hm')⟩⟩
  have hlog_grow : ∀ (r : Nat.Primes) (t : ℝ) (ht : 0 ≤ t) (zz : Sample → ℤ)
      (hzz : Op.qExponent n r t = germ j2 zz) (hzn : ∀ᶠ k in base j2, 0 ≤ zz k)
      (bound : Sample → ℤ) (hbdd : ∀ k, |(bound k : ℝ)| ≤ (r.val ^ (zz k).toNat : ℝ) + 1),
      Grow 2 (germ j2 (fun k => Real.log (1 + |(bound k : ℝ)|))) (hnatToReal n) := by
    intro r t ht zz hzz hzn bound hbdd
    have hql := (qScalar_arch_germ (K := K) n r t hzz).2
    have hle : germ j2 (fun k => Real.log (1 + |(bound k : ℝ)|)) ≤ qLog_def n r t + std (Real.log 3) := by
      rw [hql, ← germ_const j2 (Real.log 3)]
      change germ j2 _ ≤ hyMap₂ (· + ·) (germ j2 _) (germ j2 _)
      rw [hyMap₂_germ]
      refine (hyPred₂_iff (· ≤ ·)).mpr (hzn.mono fun k hzk => ?_)
      have hpos : (0 : ℝ) < (r.val : ℝ) ^ (zz k) := zpow_pos (by exact_mod_cast r.property.pos) _
      have heq : (r.val : ℝ) ^ (zz k).toNat = (r.val : ℝ) ^ (zz k) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hzk]
      have hr1 : (1 : ℝ) ≤ (r.val : ℝ) ^ (zz k) := by
        rw [← heq]; exact_mod_cast Nat.one_le_pow _ _ r.property.pos
      have hbk : |(bound k : ℝ)| ≤ (r.val : ℝ) ^ (zz k) + 1 := by
        have := hbdd k; rwa [heq] at this
      have h1 : 1 + |(bound k : ℝ)| ≤ 3 * (r.val : ℝ) ^ (zz k) := by linarith [hbk, hr1]
      calc Real.log (1 + |(bound k : ℝ)|) ≤ Real.log (3 * (r.val : ℝ) ^ (zz k)) :=
            Real.log_le_log (by linarith [abs_nonneg (bound k : ℝ)]) h1
        _ = (zz k : ℝ) * Real.log r.val + Real.log 3 := by
            rw [Real.log_mul (by norm_num) hpos.ne', Real.log_zpow, add_comm]
    have h0' : (0 : Hy ℝ) ≤ germ j2 (fun k => Real.log (1 + |(bound k : ℝ)|)) := by
      rw [show (0 : Hy ℝ) = germ j2 (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
      exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => Real.log_nonneg (by linarith [abs_nonneg (bound k : ℝ)]))
    have hst : HasSt ((qLog_def n r t + std (Real.log 3)) / hnatToReal n) t := by
      rw [show (qLog_def n r t + std (Real.log 3)) / hnatToReal n =
        qLog_def n r t / hnatToReal n + std (Real.log 3) / hnatToReal n by ring]
      simpa only [add_zero] using hasSt_add' (qLog_hasSt' hn r t) (hasSt_std_div' hn (Real.log 3))
    obtain ⟨m, hm⟩ := exists_nat_gt (|t| + 1)
    have hpos := cast_pos_of_fits hn
    have h1 := hasSt_iff.mp hst 1 one_pos
    have htri := abs_sub_abs_le_abs_sub ((qLog_def n r t + std (Real.log 3)) / hnatToReal n) (std t)
    have habs : |std t| = std |t| := by
      rw [abs_of_nonneg ((show std 0 = (0 : Hy ℝ) from rfl).symm.le.trans (std_strictMono.monotone ht)), abs_of_nonneg ht]
    rw [habs] at htri
    have hsum : std 1 + std |t| = std (|t| + 1) := by rw [← std_add]; congr 1; ring
    have h2 : |(qLog_def n r t + std (Real.log 3)) / hnatToReal n| < std (|t| + 1) := by linarith
    have hpow := std_two_pow' m
    have h3 : std (|t| + 1) ≤ max 2 |(2 : Hy ℝ)| ^ m := by
      rw [abs_of_nonneg (by norm_num : (0 : Hy ℝ) ≤ 2), max_self, ← hpow]
      exact std_strictMono.monotone (hm.le.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))))
    have h4 := h2.le.trans h3
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at h4
    refine ⟨m, ?_⟩
    rw [abs_of_nonneg h0', abs_of_pos hpos]
    exact hle.trans ((le_abs_self _).trans h4)
  have hg_good : gO.Good n := hscalar_good uZ _ (fun _ _ => by simp) (Eventually.of_forall fun _ => abs_nonneg _) rfl
    (hlog_grow p d hd w hw2 hw_nn uZ fun k => by have := hu_bdd k; dsimp [bN] at this; push_cast at this ⊢; linarith)
  have hh_good : hO.Good n := hscalar_good vZ _ (fun _ _ => by simp) (Eventually.of_forall fun _ => abs_nonneg _) rfl
    (hlog_grow q e he z hz2 hz_nn vZ fun k => by have := hv_bdd k; dsimp [aN] at this; exact_mod_cast this)
  exact ⟨gO, hO, hbeq, hg_good, ⟨x, rfl⟩, hh_good, ⟨y, rfl⟩⟩

end OpCrtHelpers

end Conjectures.Bsd.ShaAvTapeP457SolProfHn
