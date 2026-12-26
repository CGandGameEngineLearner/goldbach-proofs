import Conjectures.TriangleLogSaving.Oh04.WideRun
import Conjectures.TriangleLogSaving.Oh04.WideCheck
import Conjectures.TriangleLogSaving.Oh04.Forced
namespace OI
open Finset OE Search
open scoped Classical

theorem Search.terminal {U : Finset ℕ} {mode : Bool} {R : Rules} {instr : ℕ → ℕ}
    {accept : ℕ → Bool} {fuel pc a c : ℕ}
    (h : U ∈ pool) (hw : mode = true → U ∈ wide)
    (ha : bits a ⊆ U) (hc : bits c ⊆ D \ U)
    (hr : run mode R instr accept fuel pc a c ≠ 0) :
    ∃ u, U = bits u ∧ accept u = true :=
  complete (@forced) h hw ha hc hr

theorem wide_bound {U : Finset ℕ} (h : U ∈ wide) : ∃ u ∈ wideMasks, U = bits u := by
  obtain ⟨hp,hn⟩ := mem_filter.mp h
  obtain ⟨u,hu,hq⟩ := Search.terminal (a:=0) (c:=0) hp (fun _ => h)
    (by rw [bits_zero]; exact empty_subset _) (by rw [bits_zero]; exact empty_subset _) wide_check
  simp only [wideAccept,Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq,
    List.mem_map,List.mem_range] at hq
  rcases hq with (ha|rfl)|⟨i,hi,rfl⟩
  · exact ⟨u,ha,hu⟩
  · rw [bits_zero] at hu
    exact ((mem_filter.mp hp).2.1.ne_empty hu).elim
  · exfalso
    apply hn i (mem_range.mpr hi)
    rw [hu,row_eq i (by omega)]

end OI

