import Mathlib
import Conjectures.MathEncyclopedia.ExactRank28.Lower
import Conjectures.MathEncyclopedia.ExactRank28.Bach
import Conjectures.MathEncyclopedia.ExactRank28.Relations
import Conjectures.MathEncyclopedia.ExactRank28.Inputs
import Conjectures.MathEncyclopedia.ExactRank28.Coverage
import Conjectures.MathEncyclopedia.ExactRank28.Project
import Conjectures.MathEncyclopedia.ExactRank28.Complement
import Conjectures.MathEncyclopedia.ExactRank28.Primes
import Conjectures.MathEncyclopedia.ExactRank28.Foundations

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/

-- Elkies28.Bach
section
open NumberField
open scoped nonZeroDivisors

namespace Elkies28

private lemma lt_exp_of_nat_lt {D p q s t n : ℕ} {x : ℝ} (hq : 0 < q) (ht : 0 < t)
    (ha : (p : ℝ) / q ≤ Real.exp 1) (hS : (s : ℝ) / t ≤ Real.exp x)
    (h : D * (q ^ n * t) < p ^ n * s) : (D : ℝ) < Real.exp (n + x) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h' : (D : ℝ) * ((q : ℝ) ^ n * t) < (p : ℝ) ^ n * s := by exact_mod_cast h
  have h3 : (D : ℝ) < ((p : ℝ) / q) ^ n * ((s : ℝ) / t) := by
    rw [div_pow, div_mul_div_comm, lt_div_iff₀ (by positivity)]
    exact h'
  have h1 : ((p : ℝ) / q) ^ n ≤ Real.exp n := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by positivity) ha n
  calc (D : ℝ) < ((p : ℝ) / q) ^ n * ((s : ℝ) / t) := h3
    _ ≤ Real.exp n * Real.exp x := mul_le_mul h1 hS (by positivity) (Real.exp_pos _).le
    _ = Real.exp (n + x) := (Real.exp_add _ _).symm

private lemma dK0_key :
    306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184
      * (10000000000 ^ 316 * 15750000000000000000000000000000000000000000000000000000000)
    < 27182818283 ^ 316 * 28001714876802780165831145773123744059582133115340246066881 := by
  decide +kernel

theorem dK0_lt_exp : (dK0 : ℝ) < Real.exp (3165754254 / 10000000) := by
  have hS : ∑ i ∈ Finset.range 9, (5754254 / 10000000 : ℝ) ^ i / (i.factorial : ℝ) =
      ((28001714876802780165831145773123744059582133115340246066881 : ℕ) : ℝ) /
        ((15750000000000000000000000000000000000000000000000000000000 : ℕ) : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have h2 : ((28001714876802780165831145773123744059582133115340246066881 : ℕ) : ℝ) /
      ((15750000000000000000000000000000000000000000000000000000000 : ℕ) : ℝ)
      ≤ Real.exp (5754254 / 10000000) := by
    rw [← hS]
    exact Real.sum_le_exp_of_nonneg (by norm_num) 9
  have ha : ((27182818283 : ℕ) : ℝ) / ((10000000000 : ℕ) : ℝ) ≤ Real.exp 1 :=
    le_of_lt (lt_of_le_of_lt (by norm_num) Real.exp_one_gt_d9)
  have h4 := lt_exp_of_nat_lt (n := 316) (by norm_num) (by norm_num) ha h2 dK0_key
  have he : ((316 : ℕ) : ℝ) + 5754254 / 10000000 = 3165754254 / 10000000 := by norm_num
  rw [he] at h4
  have hd : (dK0 : ℝ) =
      ((306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184 : ℕ) : ℝ) := by
    unfold dK0
    norm_num
  rw [hd]
  exact h4

theorem six_log_sq_dK0_lt : 6 * Real.log (dK0 : ℝ) ^ 2 < 601320 := by
  have hpos : (0 : ℝ) < dK0 := by exact_mod_cast dK0_pos
  have hl : Real.log (dK0 : ℝ) < 3165754254 / 10000000 :=
    (Real.log_lt_iff_lt_exp hpos).mpr dK0_lt_exp
  have hl0 : 0 ≤ Real.log (dK0 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Int.add_one_le_iff.mpr dK0_pos))
  have hsq : Real.log (dK0 : ℝ) ^ 2 < (3165754254 / 10000000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hl hl0 two_ne_zero
  have : (6 : ℝ) * (3165754254 / 10000000 : ℝ) ^ 2 < 601320 := by norm_num
  linarith

theorem six_log_sq_discr_lt : 6 * Real.log |(NumberField.discr K : ℝ)| ^ 2 < 601320 := by
  have h1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    rw [abs_of_pos (by exact_mod_cast discr_pos)]
    exact_mod_cast (Int.add_one_le_iff.mpr discr_pos)
  have h2 : |(NumberField.discr K : ℝ)| ≤ (dK0 : ℝ) := by
    exact_mod_cast abs_discr_le_dK0
  have hl0 : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := Real.log_nonneg h1
  have hl : Real.log |(NumberField.discr K : ℝ)| ≤ Real.log (dK0 : ℝ) :=
    Real.log_le_log (by linarith) h2
  have hsq : Real.log |(NumberField.discr K : ℝ)| ^ 2 ≤ Real.log (dK0 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hl0 hl 2
  have := six_log_sq_dK0_lt
  linarith

theorem classGroup_closure_primes_le :
    Subgroup.closure {c : ClassGroup (𝓞 K) | ∃ P : (Ideal (𝓞 K))⁰, (P : Ideal (𝓞 K)).IsPrime ∧
      Ideal.absNorm (P : Ideal (𝓞 K)) ≤ 601319 ∧ ClassGroup.mk0 P = c} = ⊤ := by
  rw [eq_top_iff, ← classGroup_generators_six_of_totallyReal K]
  apply Subgroup.closure_mono
  rintro c ⟨P, hP, hN, rfl⟩
  refine ⟨P, hP, ?_, rfl⟩
  have h1 : (Ideal.absNorm (P : Ideal (𝓞 K)) : ℝ) < 601320 := hN.trans_lt six_log_sq_discr_lt
  have h2 : Ideal.absNorm (P : Ideal (𝓞 K)) < 601320 := by exact_mod_cast h1
  omega

end Elkies28
end

-- Cert.All
section
namespace Elkies28.Cert.Stored
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem sized : full data 16 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem verifiedRows : batch cc pp data 15 0 = true := by
  exact (batch_node (batch_node (batch_node (batch_node (batch_node (batch_node passeds00 passeds01) (batch_node passeds02 passeds03)) (batch_node (batch_node passeds04 passeds05) (batch_node passeds06 passeds07))) (batch_node (batch_node (batch_node passeds08 passeds09) (batch_node passeds10 passeds11)) (batch_node (batch_node passeds12 passeds13) (batch_node passeds14 passeds15)))) (batch_node (batch_node (batch_node (batch_node passeds16 passeds17) (batch_node passeds18 passeds19)) (batch_node (batch_node passeds20 passeds21) (batch_node passeds22 passeds23))) (batch_node (batch_node (batch_node passeds24 passeds25) (batch_node passeds26 passeds27)) (batch_node (batch_node passeds28 passeds29) (batch_node passeds30 passeds31))))) (batch_node (batch_node (batch_node (batch_node (batch_node passeds32 passeds33) (batch_node passeds34 passeds35)) (batch_node (batch_node passeds36 passeds37) (batch_node passeds38 passeds39))) (batch_node (batch_node (batch_node passeds40 passeds41) (batch_node passeds42 passeds43)) (batch_node (batch_node passeds44 passeds45) (batch_node passeds46 passeds47)))) (batch_node (batch_node (batch_node (batch_node passeds48 passeds49) (batch_node passeds50 passeds51)) (batch_node (batch_node passeds52 passeds53) (batch_node passeds54 passeds55))) (batch_node (batch_node (batch_node passeds56 passeds57) (batch_node passeds58 passeds59)) (batch_node (batch_node passeds60 passeds61) (batch_node passeds62 passeds63))))))
end Elkies28.Cert.Stored
end

-- Cert.Link
section
namespace Elkies28.Cert.Stored
open Elkies28.Rel
lemma hits_range {x : Tree} {lo n : Nat} (h : hits x lo n = true) :
    ∀ i, lo ≤ i → i < lo+n → hit x i = true := by
  induction n with
  | zero => intro i hi hj; omega
  | succ n ih =>
    have he : hit x (lo+n) = true ∧ hits x lo n = true := check_true h
    intro i hi hj
    rcases lt_or_ge i (lo+n) with h1 | h1
    · exact ih he.2 i hi h1
    · rw [show i = lo+n by omega]; exact he.1

theorem cover_source (i : Nat) (hi : i < PTable.numEntries) :
    hit sources i = true := by
  change i < 49110 at hi
  by_cases hi0 : i < 4096
  · exact hits_range cover0 i (by omega) hi0
  by_cases hi4096 : i < 8192
  · exact hits_range cover4096 i (by omega) hi4096
  by_cases hi8192 : i < 12288
  · exact hits_range cover8192 i (by omega) hi8192
  by_cases hi12288 : i < 16384
  · exact hits_range cover12288 i (by omega) hi12288
  by_cases hi16384 : i < 20480
  · exact hits_range cover16384 i (by omega) hi16384
  by_cases hi20480 : i < 24576
  · exact hits_range cover20480 i (by omega) hi20480
  by_cases hi24576 : i < 28672
  · exact hits_range cover24576 i (by omega) hi24576
  by_cases hi28672 : i < 32768
  · exact hits_range cover28672 i (by omega) hi28672
  by_cases hi32768 : i < 36864
  · exact hits_range cover32768 i (by omega) hi32768
  by_cases hi36864 : i < 40960
  · exact hits_range cover36864 i (by omega) hi36864
  by_cases hi40960 : i < 45056
  · exact hits_range cover40960 i (by omega) hi40960
  exact hits_range cover45056 i (by omega) hi

theorem cover_good (i : Nat) (hi : i < PTable.numEntries) :
    ∃ j < 62295, colAt cc j = colId (PTable.entry i).1 (PTable.entry i).2 := by
  have h := cover_source i hi
  simp only [hit, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  exact ⟨keyAt sources i, h⟩

theorem cover_bad (z : Nat) (hz : z ∈ badCols) : ∃ j < 62295, colAt cc j = z := by
  have h := List.all_eq_true.mp badAll z hz
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hj
  exact ⟨j,hj⟩
end Elkies28.Cert.Stored
namespace Elkies28.Rel
open Elkies28.Cert Elkies28.Cert.Stored

def F2Cert : Prop :=
  ∀ (V : Type) [CommGroup V] (cls : ℕ → V), (∀ x : V, x*x=1) →
    (∀ w, goodOK Data.exc w = true → badOK badSpec w = true →
      ((rowOf badSpec w).map cls).prod = 1) →
    (∀ i < PTable.numEntries, cls (colId (PTable.entry i).1 (PTable.entry i).2) = 1) ∧
      ∀ c ∈ badCols, cls c = 1

theorem f2Cert : F2Cert := by
  intro V _ cls hV hr
  have he := compact_sound hV cls data cc pp chart sized verifiedRows hr first second passedA passedB
  constructor
  · intro i hi
    obtain ⟨j,hj,heq⟩ := cover_good i hi
    rw [← heq]
    exact he j hj
  · intro c hc
    obtain ⟨j,hj,heq⟩ := cover_bad c hc
    rw [← heq]
    exact he j hj
end Elkies28.Rel
end

-- Elkies28.ClassGroupBound
section
open scoped NumberField nonZeroDivisors

namespace Elkies28

open Elkies28.Rel

theorem not_dvd_exponent_of_gt_19 (p : ℕ) (hp : p.Prime) (h19 : 19 < p) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent θ' := by
  have : Fact p.Prime := ⟨hp⟩
  refine not_dvd_exponent_of_not_sq_dvd_disc ?_
  intro hd
  rw [discG_factorisation] at hd
  have hq : ∀ q e : ℕ, 0 < q → q ≤ 19 → ¬ p ∣ q ^ e := by
    intro q e h0 hle hdv
    have := Nat.le_of_dvd h0 (hp.dvd_of_dvd_pow hdv)
    omega
  have hA : ¬ p ∣ 2 ^ 23 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3 := by
    intro h
    simp only [Nat.Prime.dvd_mul hp] at h
    rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h <;> exact hq _ _ (by norm_num) (by norm_num) h
  have hdN : p ^ 2 ∣ 2 ^ 23 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3 *
      (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
        376018840263193489397987439236873583997122096511452343225772113000611087671413) := by
    refine Int.natCast_dvd_natCast.mp ?_
    push_cast
    convert hd using 1
    ring
  have hC := hp.prime.pow_dvd_of_dvd_mul_left 2 hA hdN
  have hu := squarefree_cofactor_nat p (by rw [← pow_two]; exact hC)
  have := Nat.isUnit_iff.mp hu
  omega

noncomputable def badIdeal (bd : BadData) (c : ℕ) : Ideal (𝓞 K) :=
  if c = 65 then bd.t2.Q1 else
  if c = 66 then bd.t2.Q2 else
  if c = 97 then bd.t3.Q0 else
  if c = 98 then bd.t3.Q1 else
  if c = 99 then bd.t3.Q2 else
  if c = 161 then bd.t5.Q0 else
  if c = 162 then bd.t5.Q1 else
  if c = 163 then bd.t5.Q2 else
  if c = 225 then bd.t7.Q1 else
  if c = 226 then bd.t7.Q2 else
  if c = 353 then bd.t11.Q1 else
  if c = 354 then bd.t11.Q2 else
  if c = 417 then bd.t13.Q1 else
  if c = 418 then bd.t13.Q2 else
  if c = 545 then bd.t17.Q1 else
  if c = 546 then bd.t17.Q2 else
  if c = 609 then bd.t19.Q1 else
  if c = 610 then bd.t19.Q2 else
  ⊥

noncomputable def colIdeal (bd : BadData) (c : ℕ) : Ideal (𝓞 K) :=
  if c < 2097152 then badIdeal bd c else primeAbove θ' (c / 2097152) ((c % 2097152 : ℕ) : ℤ)

theorem colIdeal_65 (bd : BadData) : colIdeal bd 65 = bd.t2.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_66 (bd : BadData) : colIdeal bd 66 = bd.t2.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_97 (bd : BadData) : colIdeal bd 97 = bd.t3.Q0 := by simp [colIdeal, badIdeal]
theorem colIdeal_98 (bd : BadData) : colIdeal bd 98 = bd.t3.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_99 (bd : BadData) : colIdeal bd 99 = bd.t3.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_161 (bd : BadData) : colIdeal bd 161 = bd.t5.Q0 := by simp [colIdeal, badIdeal]
theorem colIdeal_162 (bd : BadData) : colIdeal bd 162 = bd.t5.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_163 (bd : BadData) : colIdeal bd 163 = bd.t5.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_225 (bd : BadData) : colIdeal bd 225 = bd.t7.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_226 (bd : BadData) : colIdeal bd 226 = bd.t7.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_353 (bd : BadData) : colIdeal bd 353 = bd.t11.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_354 (bd : BadData) : colIdeal bd 354 = bd.t11.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_417 (bd : BadData) : colIdeal bd 417 = bd.t13.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_418 (bd : BadData) : colIdeal bd 418 = bd.t13.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_545 (bd : BadData) : colIdeal bd 545 = bd.t17.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_546 (bd : BadData) : colIdeal bd 546 = bd.t17.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_609 (bd : BadData) : colIdeal bd 609 = bd.t19.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_610 (bd : BadData) : colIdeal bd 610 = bd.t19.Q2 := by simp [colIdeal, badIdeal]

theorem colIdeal_colId (bd : BadData) {p r : ℕ} (hp : 0 < p) (hr : r < p) (hp2 : p < 2097152) :
    colIdeal bd (colId p r) = primeAbove θ' p (r : ℤ) := by
  have e : colId p r = p * 2097152 + r := rfl
  have h1 : ¬ p * 2097152 + r < 2097152 := by omega
  have h2 : (p * 2097152 + r) / 2097152 = p := by omega
  have h3 : (p * 2097152 + r) % 2097152 = r := by omega
  rw [colIdeal, e, h2, h3]
  exact if_neg h1

theorem colIdeal_48463 (bd : BadData) : colIdeal bd 101634313113 = primeAbove θ' 48463 35737 := by
  have h := colIdeal_colId bd (p := 48463) (r := 35737) (by norm_num) (by norm_num) (by norm_num)
  have e : colId 48463 35737 = 101634313113 := by decide
  rw [e] at h
  exact h.trans (by norm_num)

open Classical in

noncomputable def excClasses (bd : BadData) : Finset (ClassGroup (𝓞 K)) :=
  (Rel.Data.exc.map fun c => idealClass (colIdeal bd c)).toFinset

open Classical in
theorem excClasses_card_le (bd : BadData) : (excClasses bd).card ≤ 20 := by
  unfold excClasses
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  decide

noncomputable def subH (bd : BadData) : Subgroup (ClassGroup (𝓞 K)) :=
  Subgroup.closure ({c : ClassGroup (𝓞 K) | ∃ x, c = x ^ 2} ∪ (excClasses bd : Set (ClassGroup (𝓞 K))))

noncomputable def clsOf (bd : BadData) (c : ℕ) : ClassGroup (𝓞 K) ⧸ subH bd :=
  QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd c))

theorem mem_subH_of_clsOf {bd : BadData} {c : ℕ} (h : clsOf bd c = 1) : idealClass (colIdeal bd c) ∈ subH bd :=
  (QuotientGroup.eq_one_iff _).mp h

open Classical in

theorem card_classGroup_two_torsion_le_of (bd : BadData) (hF2 : F2Cert) :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20 := by
  have hsq : ∀ c : ClassGroup (𝓞 K), c ^ 2 ∈ subH bd :=
    fun c => Subgroup.subset_closure (Or.inl ⟨c, rfl⟩)
  have hV' : ∀ x : ClassGroup (𝓞 K) ⧸ subH bd, x * x = 1 := quotient_sq_eq_one (subH bd) hsq
  have hV : ∀ x : ClassGroup (𝓞 K) ⧸ subH bd, x ^ 2 = 1 := fun x => by
    rw [pow_two]
    exact hV' x
  have hcls : ∀ p r : ℕ, 19 < p → p < 1324801 → r < p →
      clsOf bd (colId p r) = QuotientGroup.mk' (subH bd) (idealClass (primeAbove θ' p (r : ℤ))) := by
    intro p r h1 h2 h3
    unfold clsOf
    rw [colIdeal_colId bd (by omega) h3 (by omega)]
  have hexc : ∀ c ∈ Rel.Data.exc, clsOf bd c = 1 := by
    intro c hc
    refine (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (Or.inr ?_))
    unfold excClasses
    exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩))
  have hcb : ClsBad (QuotientGroup.mk' (subH bd)) (clsOf bd) bd :=
    { c65 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 65)) = _
        rw [colIdeal_65]
      c66 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 66)) = _
        rw [colIdeal_66]
      c97 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 97)) = _
        rw [colIdeal_97]
      c98 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 98)) = _
        rw [colIdeal_98]
      c99 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 99)) = _
        rw [colIdeal_99]
      c161 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 161)) = _
        rw [colIdeal_161]
      c162 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 162)) = _
        rw [colIdeal_162]
      c163 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 163)) = _
        rw [colIdeal_163]
      c225 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 225)) = _
        rw [colIdeal_225]
      c226 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 226)) = _
        rw [colIdeal_226]
      c353 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 353)) = _
        rw [colIdeal_353]
      c354 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 354)) = _
        rw [colIdeal_354]
      c417 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 417)) = _
        rw [colIdeal_417]
      c418 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 418)) = _
        rw [colIdeal_418]
      c545 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 545)) = _
        rw [colIdeal_545]
      c546 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 546)) = _
        rw [colIdeal_546]
      c609 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 609)) = _
        rw [colIdeal_609]
      c610 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 610)) = _
        rw [colIdeal_610]
      c48463 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 101634313113)) = _
        rw [colIdeal_48463] }
  have hbs := badSound hV bd (QuotientGroup.mk' (subH bd)) (clsOf bd) hcb
  have hrows := rowValid_of_ok hV (QuotientGroup.mk' (subH bd)) (clsOf bd)
    not_dvd_exponent_of_gt_19 hcls Rel.Data.exc hexc badSpec hbs
  obtain ⟨hgood, hbad⟩ := hF2 (ClassGroup (𝓞 K) ⧸ subH bd) (clsOf bd) hV' hrows
  have hm : ∀ c ∈ badCols, idealClass (colIdeal bd c) ∈ subH bd := fun c hc => mem_subH_of_clsOf (hbad c hc)

  have hbadP : ∀ P : Ideal (𝓞 K), P.IsPrime → ∀ p : ℕ, p.Prime → p ≤ 19 → ((p : ℕ) : 𝓞 K) ∈ P →
      idealClass P ∈ subH bd := by
    intro P hP p hp hle hpP
    have h8 : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
      interval_cases p <;> first | omega | exact absurd hp (by norm_num)
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases bd.t2.complete P hP hpP with h | h
      · rw [h, ← colIdeal_65 bd]
        exact hm 65 (by decide)
      · rw [h, ← colIdeal_66 bd]
        exact hm 66 (by decide)
    · rcases bd.t3.complete P hP hpP with h | h | h
      · rw [h, ← colIdeal_97 bd]
        exact hm 97 (by decide)
      · rw [h, ← colIdeal_98 bd]
        exact hm 98 (by decide)
      · rw [h, ← colIdeal_99 bd]
        exact hm 99 (by decide)
    · rcases bd.t5.complete P hP hpP with h | h | h
      · rw [h, ← colIdeal_161 bd]
        exact hm 161 (by decide)
      · rw [h, ← colIdeal_162 bd]
        exact hm 162 (by decide)
      · rw [h, ← colIdeal_163 bd]
        exact hm 163 (by decide)
    · rcases bd.t7.complete P hP hpP with h | h
      · rw [h, ← colIdeal_225 bd]
        exact hm 225 (by decide)
      · rw [h, ← colIdeal_226 bd]
        exact hm 226 (by decide)
    · rcases bd.t11.complete P hP hpP with h | h
      · rw [h, ← colIdeal_353 bd]
        exact hm 353 (by decide)
      · rw [h, ← colIdeal_354 bd]
        exact hm 354 (by decide)
    · rcases bd.t13.complete P hP hpP with h | h
      · rw [h, ← colIdeal_417 bd]
        exact hm 417 (by decide)
      · rw [h, ← colIdeal_418 bd]
        exact hm 418 (by decide)
    · rcases bd.t17.complete P hP hpP with h | h
      · rw [h, ← colIdeal_545 bd]
        exact hm 545 (by decide)
      · rw [h, ← colIdeal_546 bd]
        exact hm 546 (by decide)
    · rcases bd.t19.complete P hP hpP with h | h
      · rw [h, ← colIdeal_609 bd]
        exact hm 609 (by decide)
      · rw [h, ← colIdeal_610 bd]
        exact hm 610 (by decide)

  have hgoodP : ∀ P : Ideal (𝓞 K), P.IsPrime → ∀ p : ℕ, p.Prime → 19 < p → p ≤ 601319 →
      ((p : ℕ) : 𝓞 K) ∈ P → idealClass P ∈ subH bd := by
    intro P hP p hp h19 hle hpP
    have : Fact p.Prime := ⟨hp⟩
    refine idealClass_mem_of_forall_primeAbove_mem_θ' (not_dvd_exponent_of_gt_19 p hp h19) (subH bd) ?_ P hpP
    intro r h0 hr hroot
    obtain ⟨r', rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hr' : r' < p := by exact_mod_cast hr
    obtain ⟨i, hi, he⟩ := PTable.entry_complete p hp h19 hle r' hr' hroot
    have h1 : clsOf bd (colId p r') = 1 := by
      have h := hgood i hi
      rw [he] at h
      exact h
    have h2 := mem_subH_of_clsOf h1
    rw [colIdeal_colId bd hp.pos hr' (by omega)] at h2
    exact h2
  have key : ∀ c ∈ {c : ClassGroup (𝓞 K) | ∃ P : (Ideal (𝓞 K))⁰, (P : Ideal (𝓞 K)).IsPrime ∧
      Ideal.absNorm (P : Ideal (𝓞 K)) ≤ 601319 ∧ ClassGroup.mk0 P = c}, c ∈ subH bd := by
    rintro c ⟨P, hP, hN, rfl⟩
    rw [← idealClass_mk0]
    have hne : (P : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero P
    obtain ⟨p, hp, hpP, hdvd⟩ := exists_prime_natCast_mem (P : Ideal (𝓞 K)) hne
    have hpos : 0 < Ideal.absNorm (P : Ideal (𝓞 K)) :=
      Nat.pos_of_ne_zero (fun h => hne (Ideal.absNorm_eq_zero_iff.mp h))
    have hple : p ≤ 601319 := (Nat.le_of_dvd hpos hdvd).trans hN
    rcases Nat.lt_or_ge 19 p with h | h
    · exact hgoodP _ hP p hp h hple hpP
    · exact hbadP _ hP p hp h hpP
  have hcard := card_two_torsion_le _ classGroup_closure_primes_le (excClasses bd) (fun c hc => key c hc)
  exact hcard.trans (Nat.pow_le_pow_right (by norm_num) (excClasses_card_le bd))

theorem card_classGroup_two_torsion_le_of_F2 (hF2 : F2Cert) :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20 :=
  card_classGroup_two_torsion_le_of badData hF2

theorem card_classGroup_two_torsion_le :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20 :=
  card_classGroup_two_torsion_le_of_F2 f2Cert

end Elkies28
end

-- Elkies28.Main
section
namespace Elkies28

theorem rank_elkies28 : Module.finrank ℤ elkies28.Point = 28 :=
  rank_elkies28_of_classGroup card_classGroup_two_torsion_le

theorem rank_E : Module.finrank ℤ E.Point = 28 :=
  finrank_E_eq_of_classGroup card_classGroup_two_torsion_le

end Elkies28
end
