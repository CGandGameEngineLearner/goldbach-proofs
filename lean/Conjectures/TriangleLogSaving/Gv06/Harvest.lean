import Conjectures.TriangleLogSaving.Gv06.Average
import Conjectures.TriangleLogSaving.Gv06.Supply
import Conjectures.TriangleLogSaving.Gv06.Dual
import Conjectures.TriangleLogSaving.Gv06.Fair

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairG

open scoped Topology

open CellP

theorem harvest : ∃ c : ℝ, 0 < c ∧ ∀ n₀ : ℕ, ∃ N b m Q n E,
    Frame N b m Q ∧ n₀ ≤ n ∧ 1024 ≤ n ∧ Even n ∧ 1199*b ≤ n ∧ n ≤ 1203*b ∧
    Batch N b m Q n E ∧
    c*((n:ℝ)/(Real.log n)^2*n/(Nat.totient n:ℝ)) ≤ (E.card:ℝ) := by
  obtain ⟨C,hc,hf⟩ := fair
  have hc0 : 0 < C := by linarith
  let δ : ℝ := 1/(4000000*C)
  have hp : 0 < δ := by unfold δ; positivity
  have hm : 240*C*δ ≤ 1 := by
    unfold δ
    field_simp
    norm_num
  have hd : 4000000*δ ≤ 1 := by
    unfold δ
    field_simp
    linarith
  refine ⟨1/(10240000000*C),by positivity,?_⟩
  intro n₀
  obtain ⟨N,⟨⟨hh,hsetup⟩,hv⟩,hn₀⟩ := (((hf.and setup).and (dual δ hp)).and
    (eventually_ge_atTop (4000*n₀))).exists
  obtain ⟨b,m,Q,h⟩ := hsetup
  have hfair := hh b m Q h
  obtain ⟨Z,hZ,hz⟩ := supply h hc hp hm hv.1 hv.2 hfair
  obtain ⟨n,hn,hne,hcount⟩ := extract h hc hp hd hv.1 hfair hZ hz
  obtain ⟨hl,hu,he,hb⟩ := busy h hZ hne
  have hn1 : 1024 ≤ n := by have := h.bn; omega
  refine ⟨N,b,m,Q,n,_,h,by have := h.hi; omega,hn1,he,hl,hu,hb,?_⟩
  have hnN : (n:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast show 1 < n by omega)
  have hphi : (0:ℝ) < Nat.totient n := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < n by omega)
  have hlog : tau N ^ 4 ≤ 4*Real.log n ^ 2 := by
    have hw := h.logs n (by omega)
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul,frame_sq h]
    have hn' : 0 ≤ Real.log N := by rw [← frame_sq h]; exact sq_nonneg _
    nlinarith
  rw [show 1/(10240000000*C)*((n:ℝ)/(Real.log n)^2*n/(Nat.totient n:ℝ)) =
      n*adj n / (10240000000*C*(Real.log n)^2) by unfold adj; ring]
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hnN (show 0 ≤ adj n by unfold adj; positivity)).trans
    (hcount.trans ?_)
  have ht := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ 2560000000*C*((active b m Z n).card:ℝ) by positivity)
  linarith only [ht]

end PairG
