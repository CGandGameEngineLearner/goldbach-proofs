import Conjectures.TriangleLogSaving.Lc13.Power
import Conjectures.TriangleLogSaving.Lc13.RawTop
import Conjectures.TriangleLogSaving.Lc13.Logs
import Conjectures.TriangleLogSaving.Lc13.Supply
import Conjectures.TriangleLogSaving.Lc13.Restrict

open Finset Filter
open scoped Topology
namespace LeafD

open Real

private theorem test_d (m : ℕ) : Test m (delta m) :=
  Nat.sInf_mem (s := {d | Test m d}) ⟨m,baseTest m⟩

private theorem delta_pos {m : ℕ} (hm : 2 ≤ m) : 1 ≤ delta m := by
  obtain ⟨a,ha,_,hz,ho⟩ := test_d m
  let i : Fin m := ⟨0,by omega⟩
  have he : a ∅ = 0 := by simpa using hz
  have hone : a {i} ≠ 0 := by
    specialize ho i
    have hi : ({i} : Finset (Fin m)).powerset = {∅,{i}} := by
      simpa using (Finset.powerset_insert (∅ : Finset (Fin m)) i)
    simpa [he,hi] using (show
      (∑ u ∈ ({i} : Finset (Fin m)).powerset, a u) ≠ 0 from ne_of_eq_of_ne ho one_ne_zero)
  simpa using ha _ hone

private def ratios : Set ℝ := {u : ℝ | ∃ m : ℕ, 2 ≤ m ∧ u = log (delta m) / log m}
private theorem ratios_lb : ∀ x ∈ ratios, (0:ℝ) ≤ x := by
  rintro _ ⟨m,_,rfl⟩
  exact div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)

private theorem expo_le {m : ℕ} (hm : 2 ≤ m) : expo ≤ log (delta m) / log m :=
  csInf_le (s := ratios) ⟨0,ratios_lb⟩ ⟨m,hm,rfl⟩

private theorem expo_bounds : 0 ≤ expo ∧ expo ≤ 1 := by
  refine ⟨le_csInf (s := ratios) ⟨_,2,le_rfl,rfl⟩ ratios_lb, (expo_le (m := 2) le_rfl).trans ?_⟩
  have h : delta 2 ≤ 2 := Nat.sInf_le (s := {d | Test 2 d}) (baseTest 2)
  have h' := delta_pos (m := 2) le_rfl
  have he : 0 < log ((2 : ℕ):ℝ) := log_pos (by norm_num)
  rw [div_le_iff₀ he, one_mul]
  exact log_le_log (by positivity) (by exact_mod_cast h)

private theorem boundS {m N : ℕ} (hm : 2 ≤ m) (hn : 16 ≤ N) :
    raw (D N) (B N) ((N+2)^budget m (delta m) N) := by
  have h := pairs (testPow (test_d m) (level m N)) (Fin (D N+1)) (Nat.log 2 (N+1)+1)
    (by
      rw [Fintype.card_fin]
      exact (Nat.lt_pow_succ_log_self (show 1 < m by omega) (D N+1)).le)
    (by
      rw [Fintype.card_fin]
      exact (Nat.succ_le_succ (room _ hn)).trans
        (Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (N+1)).le)
  exact raw_upper N _ h

theorem upper (ε : ℝ) (he : 0 < ε) :
    ∃ L : ℕ, ∀ N : ℕ, L ≤ N → 16 ≤ N → Even N → g N ≤ expo/2+ε := by
  have hr : sInf ratios < expo + ε := lt_add_of_pos_right _ he
  obtain ⟨_,⟨m,hm,rfl⟩,hu⟩ := exists_lt_of_csInf_lt
    (show ratios.Nonempty from ⟨_,2,le_rfl,rfl⟩) hr
  obtain ⟨L,hL⟩ := eventually_atTop.1
    ((tend_log_err (loss m (delta m))).eventually (gt_mem_nhds (half_pos he)))
  refine ⟨L,fun N hl hn _ => ?_⟩
  have hs : S N ≤ (N+2)^budget m (delta m) N :=
    Nat.sInf_le (s := {s | raw (D N) (B N) s}) (boundS hm hn)
  exact (estimate hn hm (delta_pos hm) hs).trans (by linarith [hL N hl])

theorem lower (ε : ℝ) (he : 0 < ε) (L : ℕ) :
    ∃ N : ℕ, L ≤ N ∧ 16 ≤ N ∧ Even N ∧ N % 3 = 1 ∧ expo/2-ε ≤ g N := by
  have t : Tendsto (fun N : ℕ => log (2/log 2) / log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨L',hL⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (half_pos he)))
  obtain ⟨N,h,hn,hev,hmod,J,hj,hs,hemp,hm,hlog⟩ :=
    supply (max L L') (ε/2) (half_pos he)
  refine ⟨N,(le_max_left _ _).trans h,hn,hev,hmod,?_⟩
  have hw : raw (D N) (B N) (S N) :=
    Nat.sInf_mem (s := {s | raw (D N) (B N) s}) ⟨_,boundS (m := 2) le_rfl hn⟩
  have hp := restrict_low (m := J.card/2) J hj hs hemp (by omega) hw
  have hc := small_log _ _ (delta_pos hm) hp
  have hm' : 0 < log ((J.card / 2 : ℕ) : ℝ) :=
    log_pos (by exact_mod_cast (show 1 < J.card / 2 by omega))
  have hn' : 0 < log (N:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < N by omega))
  have hr := (le_div_iff₀ hm').mp (expo_le hm)
  have ht := (div_lt_iff₀ hn').mp (hL N ((le_max_right _ _).trans h))
  have h1 := mul_le_mul_of_nonneg_left hlog expo_bounds.1
  have h2 := mul_le_mul_of_nonneg_right expo_bounds.2 (mul_pos (half_pos he) hn').le
  unfold g
  rw [le_div_iff₀ hn']
  linarith
end LeafD
