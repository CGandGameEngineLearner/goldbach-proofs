import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M10PktWorld
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.SecN
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr1

/-!
SPDX-License-Identifier: Apache-2.0
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
Ported from OAI/NumberTheory/ShaAV/Seed/Inner/{Arithmetic,Factor,MajorityProof}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.Majority

open Filter Module MvPowerSeries
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo

section Factor

variable [NNData] (X : SAV.AV)

def avFactor (i : Fin (SAV.AV.g X)) : ℕ :=
  if i.val + 1 = SAV.AV.g X then avE X else 1

theorem avFactor_pos (i : Fin (SAV.AV.g X)) : 0 < avFactor X i := by
  unfold avFactor
  split
  · exact (NNData.data X).e_pos
  · exact Nat.one_pos

theorem avFactor_mul_wt (i : Fin (SAV.AV.g X)) : avFactor X i * avWt X i = avE X := by
  unfold avFactor avWt
  split <;> simp

theorem avFactor_prod (hg : 0 < SAV.AV.g X) : ∏ i, avFactor X i = avE X := by
  let j : Fin (SAV.AV.g X) := ⟨SAV.AV.g X - 1, by omega⟩
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · exact ite_eq_left (by dsimp [j]; omega)
  · intro i _ h
    exact ite_eq_right fun he => h (Fin.ext (by dsimp [j]; omega))

lemma coeff_binomial_int {ι : Type*} (w : World) [hU : Ultra w.v] {c : ℂ} (hc : w.v c ≤ 1)
    (i : ι) (n : ℕ) (α : ι →₀ ℕ) :
    w.v (coeff α (binomial i n c)) ≤ 1 := by
  classical
  rw [binomial, map_sub, coeff_X_pow, coeff_C]
  split_ifs
  · refine (hU.na _ (-c)).trans ?_
    rw [w.v.map_neg, map_one]
    exact max_le le_rfl hc
  · rw [sub_zero, map_one]
  · rw [zero_sub, w.v.map_neg]
    exact hc
  · rw [sub_zero, map_zero]
    exact zero_le_one

lemma coeff_binomial_mem {ι : Type*} {K : Amb} {c : ℂ} (hc : c ∈ K)
    (i : ι) (n : ℕ) (α : ι →₀ ℕ) :
    coeff α (binomial i n c) ∈ K := by
  classical
  rw [binomial, map_sub, coeff_X_pow, coeff_C]
  apply K.sub_mem <;> split <;> simp [hc]

end Factor

section Arithmetic

variable {ι : Type*} [Fintype ι]

private theorem primes_gt (B : ℕ) :
    ∃ r : ι → ℕ, Function.Injective r ∧ (∀ i, (r i).Prime) ∧ ∀ i, B < r i := by
  obtain ⟨t, ht⟩ := Countable.exists_injective_nat ι
  have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨fun i => Nat.nth Nat.Prime (B + 1 + t i), fun i j hij => ?_,
    fun _ => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _, fun i => ?_⟩
  · exact ht (Nat.add_left_cancel (h.injective hij))
  · exact (show B < B + 1 + t i by omega).trans_le (h.id_le _)

private theorem det_dvd {b₁ b₂ r₁ r₂ B M d : ℕ}
    (hlt : r₂ * b₁ < r₁ * b₂) (hB : r₁ * b₂ ≤ B)
    (hM : B.factorial ∣ M) (h₁ : d ∣ b₁ * M + r₁) (h₂ : d ∣ b₂ * M + r₂) :
    d ∣ M := by
  have h := Nat.dvd_sub (dvd_mul_of_dvd_left h₁ b₂) (dvd_mul_of_dvd_left h₂ b₁)
  rw [add_mul, add_mul, show b₂ * M * b₁ = b₁ * M * b₂ by ac_rfl,
    Nat.add_sub_add_left] at h
  exact h.trans ((Nat.dvd_factorial (by omega) (by omega)).trans hM)

theorem exponents (b : ι → ℕ) (hb : ∀ i, 0 < b i) (q : ℕ) (hq : q.Prime) :
    ∃ C : ℕ, ∀ L : ℕ, C ≤ L → ∃ n : ι → ℕ, (∀ i, 0 < n i) ∧
      (∀ i, ¬ q ∣ n i) ∧ Pairwise (fun i j => (n i).Coprime (n j)) ∧
      (∀ i, n i ≤ b i * L) ∧ ∀ i, b i * (L - C) ≤ n i := by
  let B := Finset.univ.sup b
  obtain ⟨r, rinj, rp, rbig⟩ := primes_gt (ι := ι) (max B q)
  let R := Finset.univ.sup r
  let T := max (R * B) q
  let D := T.factorial
  have hD : 0 < D := Nat.factorial_pos _
  have rb : ∀ i, b i ≤ B := fun i => Finset.le_sup (Finset.mem_univ i)
  have rr : ∀ i, r i ≤ R := fun i => Finset.le_sup (Finset.mem_univ i)
  have rT : ∀ i j, r i * b j ≤ T := fun i j =>
    (Nat.mul_le_mul (rr i) (rb j)).trans (le_max_left ..)
  refine ⟨R + D, fun L hL => ?_⟩
  let M := D * ((L - R) / D)
  have hM : D ∣ M := dvd_mul_right ..
  have hadd : (L - R) % D + M = L - R := Nat.mod_add_div ..
  let n : ι → ℕ := fun i => b i * M + r i
  have dr : ∀ {d : ℕ} {i}, d ∣ M → d ∣ n i → d ∣ r i := fun hd hi =>
    (Nat.dvd_add_right (dvd_mul_of_dvd_right hd _)).mp hi
  refine ⟨n, fun i => Nat.add_pos_right _ (rp i).pos, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h : q ∣ M := (Nat.dvd_factorial hq.pos (le_max_right ..)).trans hM
    exact ((le_max_right ..).trans_lt (rbig i)).ne
      ((Nat.prime_dvd_prime_iff_eq hq (rp i)).mp (dr h hi))
  · intro i j hij
    have hc := (Nat.coprime_primes (rp i) (rp j)).mpr (rinj.ne hij)
    have hne : r i * b j ≠ r j * b i := by
      intro he
      have hd : r i ∣ r j * b i := he ▸ dvd_mul_right ..
      have hb' : b i < r i := (rb i).trans_lt ((le_max_left ..).trans_lt (rbig i))
      exact Nat.not_dvd_of_pos_of_lt (hb i) hb' (hc.dvd_of_dvd_mul_left hd)
    have hi := Nat.gcd_dvd_left (n i) (n j)
    have hj := Nat.gcd_dvd_right (n i) (n j)
    have h : (n i).gcd (n j) ∣ M := by
      rcases hne.lt_or_gt with h | h
      · exact det_dvd h (rT ..) hM hj hi
      · exact det_dvd h (rT ..) hM hi hj
    exact Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (dr h hi) (dr h hj))
  · intro i
    calc
      n i ≤ b i * M + b i * R := Nat.add_le_add_left
        ((rr i).trans (Nat.le_mul_of_pos_left R (hb i))) _
      _ = b i * (M + R) := (mul_add ..).symm
      _ ≤ b i * L := Nat.mul_le_mul_left _ (by omega)
  · intro i
    have := Nat.mod_lt (L - R) hD
    exact (Nat.mul_le_mul_left _ (show L - (R + D) ≤ M by omega)).trans (Nat.le_add_right ..)

section Degree

variable {K H : Type*} [Field K] [Field H] [Algebra K H]

private theorem root_mul (v : AbsoluteValue H ℝ) {r : ℝ} (hr : r ≠ 0)
    {a b : ℕ} (h : a.Coprime b)
    {x y : H} (hx : v x ^ a = r) (hy : v y ^ b = r) :
    ∃ z : H, v z ^ (a * b) = r := by
  have pow_z : ∀ (c : ℝ) (m n : ℕ) (s : ℤ),
      (c ^ s) ^ (m * n) = (c ^ n) ^ ((m : ℤ) * s) := fun c m n s => by
    rw [← zpow_natCast, ← zpow_mul, Nat.cast_mul,
        ← zpow_natCast c n, ← zpow_mul]
    congr 1
    ring
  refine ⟨y ^ a.gcdA b * x ^ a.gcdB b, ?_⟩
  rw [map_mul, map_zpow₀, map_zpow₀, mul_pow, pow_z, hy, mul_comm a b, pow_z,
    hx, ← zpow_add₀ hr, ← Nat.gcd_eq_gcd_ab, h.gcd_eq_one, Nat.cast_one, zpow_one]

private theorem root_indep
    (v : AbsoluteValue H ℝ) (hna : IsNonarchimedean v)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (gap : ∀ c : K, v (algebraMap K H c) < 1 → v (algebraMap K H c) ≤ r)
    {z : H} {N : ℕ} (hz : v z ^ N = r) :
    LinearIndependent K (fun i : Fin N => z ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro a hs k
  by_contra hk
  have hN : N ≠ 0 := Nat.ne_zero_of_lt k.isLt
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hN] at hz
    exact hr.ne hz
  have hvz := v.pos hz0
  have hvz' : v z < 1 := lt_of_not_ge fun h =>
    hr'.not_ge ((one_le_pow₀ h).trans_eq hz)
  let f : Fin N → H := fun i => a i • z ^ i.val
  change ∑ i, f i = 0 at hs
  have untied : ∀ {i j : Fin N}, i < j → 0 < v (f i) → v (f i) ≠ v (f j) := by
    intro i j h hpos he
    have hval : v z ^ j.val < v z ^ i.val :=
      pow_lt_pow_right_of_lt_one₀ hvz hvz' h
    have hj : r < v z ^ j.val :=
      hz ▸ pow_lt_pow_right_of_lt_one₀ hvz hvz' j.isLt
    have hi : v z ^ i.val ≤ 1 := pow_le_one₀ hvz.le hvz'.le
    have hgap := gap (a i / a j)
    rw [map_div₀, map_div₀] at hgap
    simp only [f, Algebra.smul_def, map_mul, map_pow] at hpos he
    have hzi_pos : 0 < v z ^ i.val := pow_pos hvz _
    have hzj_pos : 0 < v z ^ j.val := pow_pos hvz _
    have hai_pos : 0 < v (algebraMap K H (a i)) :=
      pos_of_mul_pos_left hpos hzi_pos.le
    have haj_pos : 0 < v (algebraMap K H (a j)) := by
      have hfj_pos : 0 < v (algebraMap K H (a j)) * v z ^ j.val := he ▸ hpos
      exact pos_of_mul_pos_left hfj_pos hzj_pos.le
    have hratio : v (algebraMap K H (a i)) / v (algebraMap K H (a j)) =
        v z ^ j.val / v z ^ i.val := by
      rw [div_eq_div_iff haj_pos.ne' hzi_pos.ne']
      linarith
    have hlt1 : v (algebraMap K H (a i)) / v (algebraMap K H (a j)) < 1 := by
      rw [hratio, div_lt_one hzi_pos]
      exact hval
    have hle_r : v z ^ j.val / v z ^ i.val ≤ r := by
      rw [← hratio]
      exact hgap hlt1
    have h1 : v z ^ j.val ≤ r * v z ^ i.val := (div_le_iff₀ hzi_pos).mp hle_r
    have h2 : r * v z ^ i.val ≤ r := mul_le_of_le_one_right hr.le hi
    linarith
  obtain ⟨i, hi, himax⟩ :=
    Finset.univ.exists_max_image (fun i => v (f i)) ⟨k, Finset.mem_univ k⟩
  have hp : 0 < v (f i) :=
    (v.pos (smul_ne_zero hk (pow_ne_zero _ hz0))).trans_le (himax k (Finset.mem_univ k))
  suffices v (∑ j, f j) = v (f i) by
    rw [hs, map_zero] at this
    exact hp.ne this
  apply hna.apply_sum_eq_of_lt f v.map_neg hi
  intro j hj hji
  refine (himax j hj).lt_of_ne fun he => ?_
  rcases hji.lt_or_gt with h | h
  · exact untied h (he.symm ▸ hp) he
  · exact untied h hp he.symm

theorem degree_bound [FiniteDimensional K H]
    (v : AbsoluteValue H ℝ) (hna : IsNonarchimedean v)
    (c : H) (hc : 0 < v c) (hc' : v c < 1)
    (gap : ∀ a : K, v (algebraMap K H a) < 1 → v (algebraMap K H a) ≤ v c)
    (n : ι → ℕ) (h : Pairwise fun i j => (n i).Coprime (n j))
    (roots : ∀ i, ∃ y : H, v y ^ n i = v c) :
    ∏ i, n i ≤ Module.finrank K H := by
  have step : ∀ s : Finset ι, ∃ z : H, v z ^ (∏ i ∈ s, n i) = v c := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨c, by simp⟩
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      obtain ⟨z, hz⟩ := ih
      obtain ⟨y, hy⟩ := roots i
      exact root_mul v hc.ne'
        (Nat.Coprime.prod_right (fun j hj => h (ne_of_mem_of_not_mem hj hi).symm)) hy hz
  obtain ⟨z, hz⟩ := step Finset.univ
  simpa using (root_indep v hna hc hc' gap hz).fintype_card_le_finrank

end Degree

end Arithmetic

section Proof

variable [NNData] {X : SAV.AV}

private theorem choose_near_maximal (hg : 0 < SAV.AV.g X) (B : ℕ) (q : Nat.Primes) :
    ∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, C ≤ L →
      ∃ m : ℕ, 0 < m ∧ m + B ≤ L ∧ ∃ n : Fin (SAV.AV.g X) → ℕ,
        (∀ i, 0 < n i) ∧ (∀ i, ¬ q.val ∣ n i) ∧
        Pairwise (fun i j => (n i).Coprime (n j)) ∧
        (∀ i, n i * avWt X i ≤ m * avE X) ∧ avE X * (L - C) ^ SAV.AV.g X ≤ ∏ i, n i := by
  obtain ⟨D, hD⟩ := exponents (avFactor X) (avFactor_pos X) q.val q.prop
  refine ⟨B + D + 1, by omega, fun L hL => ⟨L - B, by omega, by omega, ?_⟩⟩
  obtain ⟨n, hp, hu, hc, upper, lower⟩ := hD (L - B) (by omega)
  refine ⟨n, hp, hu, hc, fun i => ?_, ?_⟩
  · rw [← avFactor_mul_wt X i, ← mul_assoc, mul_comm (L - B)]
    exact Nat.mul_le_mul_right _ (upper i)
  · calc
      _ = ∏ i, avFactor X i * (L - (B + D + 1)) := by
        rw [Finset.prod_mul_distrib, avFactor_prod X hg, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod fun i _ =>
        le_trans (Nat.mul_le_mul_left _ (by omega)) (lower i)

private theorem high_degree {K H : Amb} [NumberField H]
    (hdef : (avParam X).Defined K) (hle : K ≤ H) {x : X.pts} (hx : X.toPV.Rat H x)
    {n : Fin (SAV.AV.g X) → ℕ} (cop : Pairwise fun i j => (n i).Coprime (n j))
    (w : World) [hU : Ultra w.v]
    (c : K) (hc : 0 < w.v c) (hc' : w.v c < 1)
    (gap : ∀ a : K, w.v a < 1 → w.v a ≤ w.v c)
    (root : ∀ i, w.v ((avParam X).eval x i) ^ n i = w.v c) :
    (∏ i, n i) * finrank ℚ K ≤ finrank ℚ H := by
  letI := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI := FiniteDimensional.right ℚ K H
  haveI : Module.Free K H := Module.Free.of_divisionRing K H
  rw [← finrank_mul_finrank ℚ K H, mul_comm]
  refine Nat.mul_le_mul_left _ (degree_bound (w.v.comp H.val.toRingHom.injective)
    (fun a b => hU.na (a : ℂ) (b : ℂ))
    (algebraMap K H c) hc hc' gap n cop (fun i => ?_))
  exact ⟨⟨(avParam X).eval x i, sum_mem fun j _ =>
    H.mul_mem (hle (hdef i j)) (H.div_mem (hx _) (hx _))⟩, root i⟩

theorem majorityKit_proof [SAV.MetricKit] [DiscKit] [NNTheory]
    [Inner.PatchKit] [Mark.Lifting] [Pads] :
    Inner.MajorityKit where
  often X _ _ hg := by
    letI := X.add
    obtain ⟨B, lift⟩ := Mark.Lifting.solveMarks X hg
    filter_upwards [lift, X.slack.cofinite', (avParam X).discSlack.cofinite'] with q lift hs hd
    obtain ⟨C, hC, hex⟩ := choose_near_maximal (X := X) hg B q
    refine ⟨C, hC, ?_⟩
    intro K _ hdef e L hL
    letI : Fact q.val.Prime := ⟨q.property⟩
    let w := World.fin e
    obtain ⟨m, hm, hmL, n, hn, hu, cop, hw, lower⟩ := hex L hL
    have hp := NNTheory.param_defined X hdef
    have disc : (avParam X).Disc w 1 := by
      simpa only [w, hd, inv_one] using DiscKit.global_disc (fun a j => Tr.le_alg K (hp a j)) w
    obtain ⟨j, hj⟩ := Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktWorld.exists_peak X.toPV w 0
    obtain ⟨c, hc, hc', gap⟩ := Pads.uniformizer K e
    have hrat0 : X.toPV.Rat K (0 : X.pts) := Met.Defined.rat_zero hdef
    choose t ht cov fee_t jets using fun i : Fin (SAV.AV.g X) =>
      lift e K hdef m L hm hmL 0 hrat0 j hj (binomial i (n i) c)
        (coeff_binomial_mem c.property i _) (coeff_binomial_int w hc'.le i _)
    simp only [Adelic.AV.sec_one]
    refine ⟨t, ht, cov, fee_t, ?_⟩
    intro f hf approx
    have hq : 1 < (q.val : ℝ) := by exact_mod_cast q.prop.one_lt
    have hq_pos : (0 : ℝ) < q.val := by linarith
    have prec : (q.val : ℝ)⁻¹ ^ 2 < w.v c := by
      have hqv : ‖e ((q.val : K) : ℂ)‖ = (q.val : ℝ)⁻¹ := by
        simpa [w, Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktWorld.v_fin] using Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktWorld.v_p e
      have hqlt : ‖e ((q.val : K) : ℂ)‖ < 1 := by
        rw [hqv]
        exact inv_lt_one_of_one_lt₀ hq
      have hle := gap (q.val : K) hqlt
      rw [hqv] at hle
      have hsq : (q.val : ℝ)⁻¹ ^ 2 < (q.val : ℝ)⁻¹ := by
        rw [sq]
        exact mul_lt_of_lt_one_left (inv_pos.mpr hq_pos) (inv_lt_one_of_one_lt₀ hq)
      exact lt_of_lt_of_le hsq hle
    have bound : ∀ i x, fee X 1 L w (f i) x ≤ 1 := by
      intro i x
      have h1 : fee X 1 L w (f i - t i) x ≤ 1 := (approx i x).trans (prec.trans hc').le
      have h2 : fee X 1 L w (t i) x ≤ 1 := fee_t i x
      have hmpos := Adelic.AV.meter_pos X 1 L w x
      rw [fee, Pi.sub_apply] at h1
      rw [fee] at h2 ⊢
      have hna : w.v (f i x) ≤ max (w.v (f i x - t i x)) (w.v (t i x)) := by
        have hsum := Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktWorld.ultra_add (v := w.v) (f i x - t i x) (t i x)
        simpa only [sub_add_cancel] using hsum
      calc
        w.v (f i x) * meter X 1 L w x
            ≤ max (w.v (f i x - t i x)) (w.v (t i x)) * meter X 1 L w x :=
          mul_le_mul_of_nonneg_right hna hmpos.le
        _ = max (w.v (f i x - t i x) * meter X 1 L w x) (w.v (t i x) * meter X 1 L w x) :=
          max_mul_of_nonneg _ _ hmpos.le
        _ ≤ 1 := max_le h1 h2
    let ρ : Fin (SAV.AV.g X) → ℝ := fun i => w.v c ^ (n i : ℝ)⁻¹
    have scale : ∀ i, ρ i ^ n i = w.v c := fun i =>
      Real.rpow_inv_natCast_pow hc.le (hn i).ne'
    have R := Inner.PatchKit.patch disc (hs e) hj hn
      (fun i => (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktWorld.v_nat_unit e _).mpr (hu i))
      hc hc' (fun i => Real.rpow_pos_of_pos hc _) scale
      (Nat.mul_pos hm (NNData.data X).e_pos) hw hf ht
      jets bound prec (fun i _ _ => approx i _)
    obtain ⟨x, hroot, hclose⟩ := Set.nonempty_of_ncard_ne_zero
      (R.count.trans_ne (Finset.prod_ne_zero_iff.mpr (fun i _ => (hn i).ne')))
    refine ⟨x, hroot, fun H _ hle hx => (Nat.mul_le_mul_right _ lower).trans
      (high_degree hp hle hx cop w c hc hc' gap ?_)⟩
    intro i
    simpa only [sub_zero] using
      (congrArg (· ^ n i) (R.radius hroot hclose i)).trans (scale i)

end Proof

end Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.Majority
