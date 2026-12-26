import Conjectures.Goldbach.SurplusAffineHingeSize.Marked

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH

def valid (N : ℕ) := (Nat.primesLE N).powerset.filter fun e => ∑ p ∈ e, lx N p ≤ 1

set_option maxHeartbeats 2500000 in
lemma mem_valid {N m : ℕ} (hn : 3 ≤ N) (hm : m ∈ Icc 1 N) :
    m.primeFactors ∈ valid N := by
  obtain ⟨hm,hm'⟩ := mem_Icc.mp hm
  refine mem_filter.mpr ⟨mem_powerset.mpr (fun p hp => Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)).trans hm',
      Nat.prime_of_mem_primeFactors hp⟩), ?_⟩
  have hp (p : ℕ) (h : p ∈ m.primeFactors) : (0:ℝ) < p :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos
  have hu : (∏ p ∈ m.primeFactors, (p:ℝ)) ≤ N := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr ((Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)).trans hm')
  unfold lx
  rw [← sum_div,div_le_one (by linarith [Energy.logN hn] : 0 < Real.log N),
    ← Real.log_prod (fun p h => (hp p h).ne')]
  exact Real.log_le_log (prod_pos hp) hu

set_option maxHeartbeats 2500000 in
lemma width_range : ∀ᶠ N : ℕ in atTop, 3 ≤ N ∧ 1/Real.log N ≤ width N ∧ width N ≤ 1/2 := by
  have htop : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hw : Tendsto width atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.98)).comp htop
  filter_upwards [eventually_ge_atTop 3, hw.eventually (ge_mem_nhds
    (show (0:ℝ) < 1/2 by norm_num))] with N hn hh
  refine ⟨hn,?_,hh⟩
  rw [one_div,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (Energy.logN hn) (by norm_num)

set_option maxHeartbeats 2500000 in
lemma choose_max {N : ℕ} (hw : 0 ≤ width N) {d z : ℝ} (h : d ≤ z) (h' : z ≤ 1) :
    ∃ a : Finset ℕ → ℝ, ∀ e : Finset ℕ, d ≤ a e ∧ a e ≤ 1 ∧ |a e-z| ≤ width N ∧
    ∀ b : ℝ, d ≤ b → b ≤ 1 → |b-z| ≤ width N → |cut (lx N) e b| ≤ |cut (lx N) e (a e)| := by
  let I := Set.Icc (max d (z-width N)) (min 1 (z+width N))
  have mem (b : ℝ) : b ∈ I ↔ d ≤ b ∧ b ≤ 1 ∧ |b-z| ≤ width N := by
    simp only [I,Set.mem_Icc,max_le_iff,le_min_iff,abs_le]
    constructor
    · rintro ⟨⟨hb,hb'⟩,hu,hv⟩
      exact ⟨hb,hu,by linarith,by linarith⟩
    · rintro ⟨hb,hu,hb',hv⟩
      exact ⟨⟨hb,by linarith⟩,hu,by linarith⟩
  have hi : I.Nonempty := ⟨z,(mem z).mpr ⟨h,h',by simpa using hw⟩⟩
  have cont (e : Finset ℕ) : Continuous (fun b => |cut (lx N) e b|) := by
    unfold cut; fun_prop
  choose a ha hmax using fun e => isCompact_Icc.exists_isMaxOn hi (cont e).continuousOn
  refine ⟨a,fun e => ?_⟩
  obtain ⟨hd,hu,hb⟩ := (mem _).mp (ha e)
  exact ⟨hd,hu,hb,fun b hl hr he => hmax e ((mem b).mpr ⟨hl,hr,he⟩)⟩
end SASH
