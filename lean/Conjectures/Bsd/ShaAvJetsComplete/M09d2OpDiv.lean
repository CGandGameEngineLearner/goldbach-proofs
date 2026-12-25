import Conjectures.Bsd.ShaAvJetsComplete.M09dOpCostRank

/-!
Pure-germ additive exponent (`qExponent_hasSt`), prime powers (`qScalar`, `qpow`),
and `cp_unit_other` on `Conjectures.Bsd.ShaAvArenaV2.Op`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Op/{Exponent,Power,Division}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit hiding G
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Filter Classical

namespace OpAlg

private lemma std_le_of_much_one {y : Hy ℝ} (h : Much 2 (1 : Hy ℝ) y) (h0 : 0 ≤ y) (c : ℝ) :
    std c ≤ y := by
  by_contra hlt; push Not at hlt
  let k : ℕ := ⌈|c|⌉₊ + 1
  have hcle : c ≤ (2 : ℝ) ^ k := by
    have h1 : c ≤ |c| := le_abs_self c
    have h2 : |c| ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h3 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    linarith
  apply h
  refine ⟨k, ?_⟩
  have h2 : max 2 |(2 : Hy ℝ)| = (2 : Hy ℝ) := by
    have hp : (0 : Hy ℝ) ≤ 2 := by exact_mod_cast (show (0 : ℝ) ≤ 2 by norm_num)
    rw [abs_of_nonneg hp, max_eq_right le_rfl]
  rw [h2, abs_one, mul_one, abs_of_nonneg h0]
  exact hlt.le.trans (by rw [← std_two, ← std_pow]; exact std_strictMono.monotone hcle)

private lemma hnatToReal_nonneg_div (n : Hy ℕ) : 0 ≤ hnatToReal n := by
  obtain ⟨j, nv, hnv⟩ := g_surj ℕ (germEquiv ℕ n)
  have hne : n = germ j nv := (germEquiv ℕ).injective (by simpa [germ] using hnv.symm)
  rw [hne, hnatToReal, hyMap_germ, show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const j 0).symm]
  exact germ_le_iff.mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)

private lemma hintToReal_zero : hintToReal (0 : Hy ℤ) = 0 := by
  obtain ⟨j, _, _⟩ := g_surj ℤ (germEquiv ℤ (0 : Hy ℤ))
  have h0 : (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) := (germ_const j 0).symm
  rw [h0, hintToReal, hyMap_germ]
  exact germ_const j (0 : ℝ)

private lemma hintToReal_add (x y : Hy ℤ) : hintToReal (x + y) = hintToReal x + hintToReal y := by
  obtain ⟨j1, xv, hx⟩ := g_surj ℤ (germEquiv ℤ x)
  obtain ⟨j2, yv, hy⟩ := g_surj ℤ (germEquiv ℤ y)
  let j := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hx' : x = germ j (fun k => xv (r1 k)) :=
    ((germEquiv ℤ).injective (by simpa [germ] using hx.symm)).trans (germ_reidx r1 xv).symm
  have hy' : y = germ j (fun k => yv (r2 k)) :=
    ((germEquiv ℤ).injective (by simpa [germ] using hy.symm)).trans (germ_reidx r2 yv).symm
  rw [hx', hy', germ_add, hintToReal, hintToReal, hintToReal, hyMap_germ, hyMap_germ, hyMap_germ,
    germ_add]
  exact germ_eq_iff.mpr (Eventually.of_forall fun k => by push_cast; rfl)

private lemma hintToReal_inj : Function.Injective (hintToReal : Hy ℤ → Hy ℝ) := by
  intro x y h
  obtain ⟨j1, xv, hx⟩ := g_surj ℤ (germEquiv ℤ x)
  obtain ⟨j2, yv, hy⟩ := g_surj ℤ (germEquiv ℤ y)
  let j := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hx' : x = germ j (fun k => xv (r1 k)) :=
    ((germEquiv ℤ).injective (by simpa [germ] using hx.symm)).trans (germ_reidx r1 xv).symm
  have hy' : y = germ j (fun k => yv (r2 k)) :=
    ((germEquiv ℤ).injective (by simpa [germ] using hy.symm)).trans (germ_reidx r2 yv).symm
  rw [hx', hy'] at h ⊢
  rw [hintToReal, hintToReal, hyMap_germ, hyMap_germ] at h
  exact germ_eq_iff.mpr ((germ_eq_iff.mp h).mono fun k hk => by exact_mod_cast hk)

/-! ## Additive exponent `qExponent` via Hamel basis -/

private lemma factorial_small {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) :
    ∃ k : Hy ℕ,
      (∀ c : ℝ, 0 < c → std c * hyMap (fun m : ℕ => (m.factorial : ℝ)) k ≤ hnatToReal n) ∧
      ∀ m : ℕ, std m ≤ k := by
  obtain ⟨j, nv, hnv⟩ := g_surj ℕ (germEquiv ℕ n)
  have hne : n = germ j nv := (germEquiv ℕ).injective (by simpa [germ] using hnv.symm)
  have hbig : ∀ m : ℕ, ∀ᶠ i in base j, (m.factorial : ℝ) ^ 2 ≤ (nv i : ℝ) := fun m => by
    have hle := std_le_of_much_one hn (hnatToReal_nonneg_div n) ((m.factorial : ℝ) ^ 2)
    rw [hne, hnatToReal, hyMap_germ, show std ((m.factorial : ℝ) ^ 2) =
      germ j (fun _ => (m.factorial : ℝ) ^ 2) from (germ_const j _).symm] at hle
    exact germ_le_iff.mp hle
  let kv : Sample → ℕ := fun i => Nat.findGreatest (fun m => (m.factorial : ℝ) ^ 2 ≤ (nv i : ℝ)) (nv i)
  have hfact_le : ∀ᶠ i in base j, ((kv i).factorial : ℝ) ^ 2 ≤ (nv i : ℝ) :=
    (hbig 0).mono fun i hi =>
      Nat.findGreatest_spec (P := fun m => (m.factorial : ℝ) ^ 2 ≤ (nv i : ℝ))
        (m := 0) (Nat.zero_le _) hi
  have hkv_large : ∀ m : ℕ, ∀ᶠ i in base j, m ≤ kv i := fun m => by
    have hm1 := hbig m
    have hm2 : ∀ᶠ i in base j, m ≤ nv i := (hbig (m + 1)).mono fun i hi => by
      have h1 : (m : ℝ) ≤ ((m + 1).factorial : ℝ) := by
        exact_mod_cast (Nat.le_succ m).trans (Nat.self_le_factorial (m + 1))
      have h2 : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (m + 1)
      have h3 : (m : ℝ) ≤ (nv i : ℝ) :=
        (by nlinarith : (m : ℝ) ≤ ((m + 1).factorial : ℝ) ^ 2).trans hi
      exact_mod_cast h3
    exact (hm1.and hm2).mono fun i ⟨h1, h2⟩ => Nat.le_findGreatest h2 h1
  refine ⟨germ j kv, ?_, ?_⟩
  · intro c _
    let M : ℕ := ⌈max 1 c⌉₊ + 1
    have hM := hkv_large M
    rw [hyMap_germ, hne, hnatToReal, hyMap_germ,
      show std c = germ j (fun _ => c) from (germ_const j c).symm, germ_mul]
    refine germ_le_iff.mpr ((hfact_le.and hM).mono fun i ⟨hf, hm⟩ => ?_)
    have hfc : max 1 c ≤ ((kv i).factorial : ℝ) := by
      have h1 : (M : ℝ) ≤ ((kv i).factorial : ℝ) := by
        exact_mod_cast hm.trans (Nat.self_le_factorial _)
      have h2 : max 1 c ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      linarith
    have hc_le : c ≤ ((kv i).factorial : ℝ) := (le_max_right 1 c).trans hfc
    nlinarith [sq_nonneg ((kv i).factorial : ℝ)]
  · intro m
    rw [show std m = germ j (fun _ => m) from (germ_const j m).symm]
    exact germ_le_iff.mpr (hkv_large m)

private lemma approx_exp {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) (a : ℝ) :
    ∃ y : Hy ℝ, HasSt (y / hnatToReal n) a ∧ ∀ q : ℚ, ∃ z : Hy ℤ, hintToReal z = std (q : ℝ) * y := by
  obtain ⟨k, hk, hkm⟩ := factorial_small hn
  obtain ⟨j1, kv1, hk1⟩ := g_surj ℕ (germEquiv ℕ k)
  obtain ⟨j2, nv2, hn2⟩ := g_surj ℕ (germEquiv ℕ n)
  let j := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  let kv : Sample → ℕ := fun i => kv1 (r1 i)
  let nv : Sample → ℕ := fun i => nv2 (r2 i)
  have hkeq : k = germ j kv :=
    ((germEquiv ℕ).injective (by simpa [germ] using hk1.symm)).trans (germ_reidx r1 kv1).symm
  have hneq : n = germ j nv :=
    ((germEquiv ℕ).injective (by simpa [germ] using hn2.symm)).trans (germ_reidx r2 nv2).symm
  let zv : Sample → ℤ := fun i => ⌊a * (nv i : ℝ) / ((kv i).factorial : ℝ)⌋
  let yv : Sample → ℝ := fun i => (zv i : ℝ) * ((kv i).factorial : ℝ)
  refine ⟨germ j yv, ?_, ?_⟩
  · intro ⟨m, hm⟩
    let ε : ℝ := 1 / (2 : ℝ) ^ (m + 1)
    have hε : 0 < ε := by positivity
    have hbig : ∀ᶠ i in base j, (2 / ε) * ((kv i).factorial : ℝ) ≤ (nv i : ℝ) := by
      have h1 := hk (2 / ε) (div_pos two_pos hε)
      rw [hkeq, hneq, hnatToReal, hyMap_germ, hyMap_germ,
        show std (2 / ε) = germ j (fun _ => 2 / ε) from (germ_const j _).symm, germ_mul] at h1
      exact germ_le_iff.mp h1
    have hpos : ∀ᶠ i in base j, (0 : ℝ) < (nv i : ℝ) :=
      hbig.mono fun i hi => by
        have hfp : (0 : ℝ) < ((kv i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
        linarith [mul_pos (div_pos two_pos hε) hfp]
    have hdiff : |germ j yv / hnatToReal n - std a| < std ε := by
      rw [hneq, hnatToReal, hyMap_germ,
        show std a = germ j (fun _ => a) from (germ_const j a).symm,
        show std ε = germ j (fun _ => ε) from (germ_const j ε).symm,
        germ_div, germ_sub]
      have habs : |germ j (fun k => yv k / (nv k : ℝ) - a)| =
          germ j (fun i => |yv i / (nv i : ℝ) - a|) := by
        rw [abs_eq_max_neg, germ_neg]
        exact (hyMap₂_germ max j _ _).trans
          (germ_eq_iff.mpr (Eventually.of_forall fun i => (abs_eq_max_neg).symm))
      rw [habs]
      refine germ_lt_iff.mpr ((hbig.and hpos).mono fun i ⟨hi, hp⟩ => ?_)
      have hfp : (0 : ℝ) < ((kv i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hfl1 := (le_div_iff₀ hfp).mp (Int.floor_le (a * (nv i : ℝ) / ((kv i).factorial : ℝ)))
      have hfl2 := (div_lt_iff₀ hfp).mp (Int.lt_floor_add_one (a * (nv i : ℝ) / ((kv i).factorial : ℝ)))
      have habs : |yv i - a * (nv i : ℝ)| ≤ ((kv i).factorial : ℝ) := by
        rw [abs_le]; constructor <;> linarith
      have heq : yv i / (nv i : ℝ) - a = (yv i - a * (nv i : ℝ)) / (nv i : ℝ) := by
        field_simp [hp.ne']
      rw [heq, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
      have hε2 : ((kv i).factorial : ℝ) ≤ (ε / 2) * (nv i : ℝ) := by
        have h1 : 2 * ((kv i).factorial : ℝ) / ε ≤ (nv i : ℝ) := by
          simpa [div_mul_eq_mul_div] using hi
        linarith [(div_le_iff₀ hε).mp h1]
      linarith [mul_pos hε hp]
    have h2 : max 2 |(2 : Hy ℝ)| = (2 : Hy ℝ) := by
      have hp : (0 : Hy ℝ) ≤ 2 := by exact_mod_cast (show (0 : ℝ) ≤ 2 by norm_num)
      rw [abs_of_nonneg hp, max_eq_right le_rfl]
    rw [h2, abs_one] at hm
    have hmul : (2 : Hy ℝ) ^ m * std ε = std (1 / 2) := by
      have : (2 : ℝ) ^ m * ε = 1 / 2 := by unfold ε; field_simp; ring
      rw [← std_two, ← std_pow, ← std_mul, this]
    have hlt : std (1 : ℝ) < std (1 / 2) := calc
      std (1 : ℝ) = 1 := std_one
      _ ≤ (2 : Hy ℝ) ^ m * |germ j yv / hnatToReal n - std a| := hm
      _ < (2 : Hy ℝ) ^ m * std ε :=
          mul_lt_mul_of_pos_left hdiff (pow_pos (std_strictMono (by norm_num : (0 : ℝ) < 2)) _)
      _ = std (1 / 2) := hmul
    have : (1 : ℝ) < 1 / 2 := std_strictMono.lt_iff_lt.mp hlt
    norm_num at this
  · intro q
    have hqm : std q.den ≤ k := hkm q.den
    rw [hkeq] at hqm
    have hqd : ∀ᶠ i in base j, q.den ≤ kv i := by
      rw [show std q.den = germ j (fun _ => q.den) from (germ_const j _).symm] at hqm
      exact germ_le_iff.mp hqm
    let wv : Sample → ℤ := fun i =>
      if q.den ≤ kv i then zv i * ((kv i).factorial / q.den : ℕ) * q.num else 0
    refine ⟨germ j wv, ?_⟩
    rw [hintToReal, hyMap_germ,
      show std (q : ℝ) = germ j (fun _ => (q : ℝ)) from (germ_const j _).symm, germ_mul]
    refine germ_eq_iff.mpr (hqd.mono fun i hi => ?_)
    have hdvd : q.den ∣ (kv i).factorial := Nat.dvd_factorial q.den_pos hi
    simp only [wv, ite_eq_left hi, yv, Rat.cast_def]
    have hdne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    have hdiv : (((kv i).factorial / q.den : ℕ) : ℝ) = ((kv i).factorial : ℝ) / (q.den : ℝ) :=
      Nat.cast_div hdvd hdne
    calc ((zv i * (((kv i).factorial / q.den : ℕ) : ℤ) * q.num : ℤ) : ℝ)
        = (zv i : ℝ) * (((kv i).factorial / q.den : ℕ) : ℝ) * (q.num : ℝ) := by push_cast; rfl
      _ = (zv i : ℝ) * (((kv i).factorial : ℝ) / (q.den : ℝ)) * (q.num : ℝ) := by rw [hdiv]
      _ = (q.num : ℝ) / (q.den : ℝ) * ((zv i : ℝ) * ((kv i).factorial : ℝ)) := by ring

private lemma approx_linear {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) :
    ∃ f : ℝ →ₗ[ℚ] Hy ℝ, ∀ d : ℝ,
      HasSt (f d / hnatToReal n) d ∧
      ∀ q : ℚ, ∃ z : Hy ℤ, hintToReal z = std (q : ℝ) * f d := by
  let b := Module.Free.chooseBasis ℚ ℝ
  choose y hy he using fun i => approx_exp hn (b i)
  let f := b.constr ℚ y
  refine ⟨f, fun d => ?_⟩
  have h : d ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
  induction h using Submodule.span_induction with
  | mem d h =>
    obtain ⟨i, rfl⟩ := h
    rw [show f (b i) = y i from b.constr_basis ..]
    exact ⟨hy i, he i⟩
  | zero =>
    rw [map_zero, zero_div]
    exact ⟨HasSt.zero, fun q => ⟨0, by rw [hintToReal_zero, mul_zero]⟩⟩
  | add d e _ _ hd he =>
    rw [map_add, add_div]
    refine ⟨HasSt.add hd.1 he.1, fun q => ?_⟩
    obtain ⟨x, hx⟩ := hd.2 q
    obtain ⟨z, hz⟩ := he.2 q
    exact ⟨x + z, by rw [mul_add, ← hx, ← hz, hintToReal_add]⟩
  | smul q d _ hd =>
    rw [map_smul]
    refine ⟨?_, fun r => ?_⟩
    · have hsm : (q • f d) / hnatToReal n = std (q : ℝ) * (f d / hnatToReal n) := by
        rw [Rat.smul_def, mul_div_assoc]; rfl
      rw [hsm]
      exact HasSt.mul (HasSt.of_std (q : ℝ)) hd.1
    · obtain ⟨z, hz⟩ := hd.2 (r * q)
      exact ⟨z, by rw [hz, Rat.smul_def, Rat.cast_mul, std_mul, mul_assoc]; rfl⟩

lemma qExponent_hasSt {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) (p : Nat.Primes) :
    ∀ d : ℝ, HasSt (hintToReal (Op.qExponent n p d) / hnatToReal n) (d / Real.log p.val) := by
  obtain ⟨f, hf⟩ := approx_linear hn
  have lift (d : ℝ) : ∃ z : Hy ℤ, hintToReal z = f (d / Real.log p.val) := by
    simpa [std_one] using (hf (d / Real.log p.val)).2 1
  choose z hz using lift
  let g : ℝ →+ Hy ℤ :=
    { toFun := z
      map_zero' := hintToReal_inj (by rw [hz, zero_div, map_zero, hintToReal_zero])
      map_add' := fun x y => hintToReal_inj (by
        rw [hz, add_div, map_add, ← hz, ← hz, ← hintToReal_add]) }
  exact Classical.epsilon_spec (p := fun g : ℝ →+ Hy ℤ =>
      ∀ d, HasSt (hintToReal (g d) / hnatToReal n) (d / Real.log p.val))
    ⟨g, fun d => by change HasSt (hintToReal (z d) / hnatToReal n) _; rw [hz]; exact (hf _).1⟩

lemma prime_log_pos (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

/-! ## `qLog`, `qScalar`, `cp_unit_other` -/

def qLog (n : Hy ℕ) (p : Nat.Primes) (d : ℝ) : Hy ℝ :=
  hintToReal (Op.qExponent n p d) * std (Real.log p.val)

lemma qLog_hasSt {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) (p : Nat.Primes) (d : ℝ) :
    HasSt (qLog n p d / hnatToReal n) d := by
  unfold qLog
  rw [mul_div_right_comm]
  simpa [div_mul_cancel₀ _ (prime_log_pos p).ne'] using
    HasSt.mul (qExponent_hasSt hn p d) (HasSt.of_std (Real.log p.val))

lemma qLog_neg (n : Hy ℕ) (p : Nat.Primes) (d : ℝ) : qLog n p (-d) = -qLog n p d := by
  unfold qLog; rw [map_neg]
  obtain ⟨j, zv, hzv⟩ := g_surj ℤ (germEquiv ℤ (Op.qExponent n p d))
  have hz : Op.qExponent n p d = germ j zv :=
    (germEquiv ℤ).injective (by simpa [germ] using hzv.symm)
  rw [hz, hintToReal, hintToReal, germ_neg, hyMap_germ, hyMap_germ,
    show std (Real.log p.val) = germ j (fun _ => Real.log p.val) from (germ_const j _).symm,
    germ_mul, germ_mul, germ_neg]
  exact germ_eq_iff.mpr (Eventually.of_forall fun k => by push_cast; ring)

lemma cp_unit_other (p q : Nat.Primes) (h : p ≠ q) :
    letI : Fact q.val.Prime := ⟨q.property⟩
    ‖(p.val : ℂ_[q.val])‖ = 1 :=
  Pl.cp_norm_nat_unit.mpr fun hd =>
    h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp hd).symm)

end OpAlg

end Conjectures.Bsd.ShaAvJetsComplete
