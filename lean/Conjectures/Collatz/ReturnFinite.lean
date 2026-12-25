import Mathlib
import Conjectures.Collatz.ReturnBand
import Conjectures.Collatz.ReturnFixed
import Conjectures.Collatz.ReturnLimited
import Conjectures.Collatz.ReturnPeak

open Filter
namespace FiniteReturn

private def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def Tn (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
private def P (r y : ℕ) := decide (0 < y ∧
    0 < ((Finset.Icc 1 r).filter (fun a => Tn a y = y)).card)
private def Y (r y : ℕ) := P r (Tn 2 y) && !(P r (T y))
private def I (n : ℕ) := Finset.Ico (2 ^ n) (2 ^ (n + 1) : ℕ)
private def N (n y : ℕ) := ((I n).filter (fun x => Tn n x = y)).card
private def A (n r : ℕ) := ((I n).filter (fun x => Y r (Tn n x) = true)).card
private def band (d y : ℕ) := ∃ k : ℕ, 0 < k ∧ k ≤ d ∧
  3 ^ k < y ∧ y < 2 * 3 ^ k ∧ y % 3 ≠ 0

private noncomputable def ends (M : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (8 * M + 1)).filter fun y =>
    (∀ᶠ r in atTop, Y r y = true) ∧ band (Nat.log 3 (4 * M)) y

private noncomputable def coeff (d y : ℕ) : ℝ :=
  if Nat.log 3 y = d then 1 / (((2 * 3 ^ (d - 1) : ℕ) : ℝ) * d.factorial) else 0

private lemma log_band {k y : ℕ} (h : 3 ^ k < y) (h' : y < 2 * 3 ^ k) :
    Nat.log 3 y = k := by
  apply Nat.log_eq_of_pow_le_of_lt_pow h.le
  rw [pow_succ]
  omega

private lemma fiber_limit {d y : ℕ} (hy : band d y) :
    Tendsto (fun n : ℕ => (N n y : ℝ) / (n : ℝ) ^ d) atTop (nhds (coeff d y)) := by
  obtain ⟨k, hk, hkd, hl, hu, hm⟩ := hy
  have hlim := Conjectures.Collatz.ReturnFixed k y hk hl hu hm
  rw [coeff, log_band hl hu]
  rcases hkd.eq_or_lt with rfl | hlt
  · rw [ite_eq_left rfl]
    exact hlim
  rw [ite_eq_right hlt.ne]
  have hz : Tendsto (fun n : ℕ => (1 / (n : ℝ)) ^ (d - k)) atTop (nhds 0) := by
    simpa [zero_pow (Nat.sub_ne_zero_of_lt hlt)] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (d - k)
  have hmul := hlim.mul hz
  rw [mul_zero] at hmul
  apply hmul.congr
  intro n
  rw [div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add, Nat.add_sub_of_le hkd]
  rfl

private lemma stableP (y : ℕ) : ∃ b : Bool, ∀ᶠ r in atTop, P r y = b := by
  by_cases h : ∃ r, P r y = true
  · obtain ⟨r, hr⟩ := h
    refine ⟨true, ?_⟩
    filter_upwards [eventually_ge_atTop r] with s hs
    simp only [P, decide_eq_true_eq, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
      Finset.mem_Icc] at hr ⊢
    obtain ⟨hpos, a, ⟨ha, har⟩, he⟩ := hr
    exact ⟨hpos, a, ⟨ha, har.trans hs⟩, he⟩
  exact ⟨false, Eventually.of_forall fun r => Bool.eq_false_iff.mpr fun hr => h ⟨r, hr⟩⟩

private lemma stableY (y : ℕ) :
    ∀ᶠ r in atTop, (Y r y = true ↔ ∀ᶠ s in atTop, Y s y = true) := by
  obtain ⟨a, ha⟩ := stableP (Tn 2 y)
  obtain ⟨b, hb⟩ := stableP (T y)
  have hc : ∀ᶠ r in atTop, Y r y = (a && !b) :=
    (ha.and hb).mono fun r hr => by rw [Y, hr.1, hr.2]
  filter_upwards [hc] with r hr
  exact ⟨fun h => hc.mono fun _ hs => hs.trans (hr.symm.trans h),
    fun h => (hc.and h).exists.elim fun _ hs => hr.trans (hs.1.symm.trans hs.2)⟩

private lemma skip_one {r : ℕ} (hr : 2 ≤ r) : Y r 1 ≠ true := by
  have hp : P r (T 1) = true := by
    rw [P, decide_eq_true_eq, Finset.card_pos]
    exact ⟨by decide, 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, hr⟩, rfl⟩⟩
  simp [Y, hp]

private lemma count_eq {M : ℕ}
    (hM : ∀ x k : ℕ, x ≥ 1 → k > 0 → Tn k x = x → x ≤ M) :
    ∀ᶠ r in atTop, ∀ n, A n r = ∑ y ∈ ends M, N n y := by
  have hs : ∀ᶠ r in atTop, ∀ y ∈ Finset.range (8 * M + 1),
      (Y r y = true ↔ ∀ᶠ s in atTop, Y s y = true) :=
    (eventually_all_finset _).mpr fun y _ => stableY y
  filter_upwards [hs, eventually_ge_atTop 2] with r hr hr2 n
  unfold A N
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x hx
  simp only [ends, Finset.mem_filter]
  constructor
  intro hy
  obtain ⟨hle, hk⟩ := Conjectures.Collatz.ReturnLimited M hM n r x hx hy
  have hmem : Tn n x ∈ Finset.range (8 * M + 1) := by
    change Tn n x ≤ 4 * M at hle
    exact Finset.mem_range.mpr (by omega)
  refine ⟨hmem, (hr _ hmem).mp hy, ?_⟩
  rcases Conjectures.Collatz.ReturnBand n x hx with ⟨_, hone⟩ | ⟨hpos, hb⟩
  · change Tn n x = 1 at hone
    rw [hone] at hy
    exact (skip_one hr2 hy).elim
  exact ⟨_, hpos, hk, hb⟩
  exact fun h => (hr _ h.1).mpr h.2.1

private lemma positive_sum {M : ℕ} (hm : 2 < M)
    (hp : ∃ p : ℕ, 0 < p ∧ Tn p M = M)
    (hM : ∀ x k : ℕ, x ≥ 1 → k > 0 → Tn k x = x → x ≤ M) :
    0 < ∑ y ∈ ends M, coeff (Nat.log 3 (4 * M)) y := by
  obtain ⟨p, hp, hret⟩ := hp
  have hpos (i : ℕ) : 0 < Tn i M := by
    induction i with
    | zero => exact lt_trans (by decide : 0 < 2) hm
    | succ i ih =>
      change 0 < T (Tn i M)
      unfold T
      split <;> omega
  have hshift (i : ℕ) : Tn p (Tn i M) = Tn i M := by
    have add (a b : ℕ) : Tn (a + b) M = Tn b (Tn a M) :=
      Nat.rec (motive := fun n => Tn (a + n) M = Tn n (Tn a M))
        rfl (fun _ ih => congrArg T ih) b
    rw [← add i p, add_comm, add p i, hret]
  obtain ⟨y, hl, hu, h3, hy⟩ := Conjectures.Collatz.ReturnPeak M p hm hp hret
    (fun i _ => hM _ p (hpos i) hp (hshift i))
  apply Finset.sum_pos'
  · intro z _
    unfold coeff
    split <;> positivity
  refine ⟨y, ?_, ?_⟩
  simp only [ends, Finset.mem_filter]
  have hpow := Nat.pow_log_le_self 3 (show 4 * M ≠ 0 by omega)
  refine ⟨Finset.mem_range.mpr (by omega), (eventually_ge_atTop p).mono hy,
    Nat.log 3 (4 * M), Nat.log_pos (by decide) (by omega), le_rfl, hl, hu, h3⟩
  rw [coeff, log_band hl hu, ite_eq_left rfl]
  positivity

private lemma joint_limit {M : ℕ}
    (hM : ∀ x k : ℕ, x ≥ 1 → k > 0 → Tn k x = x → x ≤ M)
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    Tendsto (fun j => (A (f j) j : ℝ) / (f j : ℝ) ^ Nat.log 3 (4 * M))
      atTop (nhds (∑ y ∈ ends M, coeff (Nat.log 3 (4 * M)) y)) := by
  have hsum : Tendsto (fun j => ∑ y ∈ ends M,
      (N (f j) y : ℝ) / (f j : ℝ) ^ Nat.log 3 (4 * M)) atTop
      (nhds (∑ y ∈ ends M, coeff (Nat.log 3 (4 * M)) y)) := by
    apply tendsto_finsetSum
    intro y hy
    simp only [ends, Finset.mem_filter] at hy
    exact (fiber_limit hy.2.2).comp hf
  apply hsum.congr'
  filter_upwards [count_eq hM] with j hj
  rw [hj, Nat.cast_sum, Finset.sum_div]

end FiniteReturn

open FiniteReturn

theorem Conjectures.Collatz.ReturnFinite : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let A : ℕ → ℕ → ℕ := fun n r : ℕ => ((I n).filter (fun x => Y r (Tn n x) = true)).card; ∀ M : ℕ, 2 < M → (∃ p : ℕ, 0 < p ∧ Tn p M = M) → (∀ x k : ℕ, x ≥ 1 → k > 0 → Tn k x = x → x ≤ M) → let d := Nat.log 3 (4 * M); ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun j : ℕ => (A j j : ℝ) / (j : ℝ) ^ d) Filter.atTop (nhds c) ∧ Filter.Tendsto (fun j : ℕ => (A (2 * j) j : ℝ) / ((2 : ℝ) * j) ^ d) Filter.atTop (nhds c))) := by
  intro _ _ _ _ _ _ M hm hp hM d
  refine ⟨_, positive_sum hm hp hM, joint_limit hM id tendsto_id, ?_⟩
  have hf : Tendsto (fun j : ℕ => 2 * j) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun j => by change j ≤ 2 * j; omega) tendsto_id
  change Tendsto (fun j : ℕ => (A (2 * j) j : ℝ) / ((2 : ℝ) * j) ^ Nat.log 3 (4 * M)) _ _
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using joint_limit hM _ hf
