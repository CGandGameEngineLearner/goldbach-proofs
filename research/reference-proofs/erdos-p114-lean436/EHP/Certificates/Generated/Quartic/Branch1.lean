module

public import EHP.Certificates.ParameterCoverage
public import EHP.Certificates.Generated.Quartic.S1P000To016.Certificate
public import EHP.Certificates.Generated.Quartic.S1P016To024.Certificate
public import EHP.Certificates.Generated.Quartic.S1P024To032.Certificate
public import EHP.Certificates.Generated.Quartic.S1P032To040.Certificate
public import EHP.Certificates.Generated.Quartic.S1P040To048.Certificate
public import EHP.Certificates.Generated.Quartic.S1P048To056.Certificate
public import EHP.Certificates.Generated.Quartic.S1P056To060.Certificate
public import EHP.Certificates.Generated.Quartic.S1P060To064.Certificate
public import EHP.Certificates.Generated.Quartic.S1P064To068.Certificate
public import EHP.Certificates.Generated.Quartic.S1P068To072.Certificate
public import EHP.Certificates.Generated.Quartic.S1P072To076.Certificate
public import EHP.Certificates.Generated.Quartic.S1P076To080.Certificate
public import EHP.Certificates.Generated.Quartic.S1P080To082.Certificate
public import EHP.Certificates.Generated.Quartic.S1P082To084.Certificate
public import EHP.Certificates.Generated.Quartic.S1P084To086.Certificate
public import EHP.Certificates.Generated.Quartic.S1P086To088.Certificate
public import EHP.Certificates.Generated.Quartic.S1P088To090.Certificate
public import EHP.Certificates.Generated.Quartic.S1P090To092.Certificate
public import EHP.Certificates.Generated.Quartic.S1P092To094.Certificate
public import EHP.Certificates.Generated.Quartic.S1P094To096.Certificate
public import EHP.Certificates.Generated.Quartic.S1P096To098.Certificate
public import EHP.Certificates.Generated.Quartic.S1P098.Certificate
public import EHP.Certificates.Generated.Quartic.S1P099.Certificate
public import EHP.Certificates.Generated.Quartic.S1P100.Certificate
public import EHP.Certificates.Generated.Quartic.S1P101.Certificate
public import EHP.Certificates.Generated.Quartic.S1P102.Certificate
public import EHP.Certificates.Generated.Quartic.S1P103.Certificate
public import EHP.Certificates.Generated.Quartic.S1P104.Certificate
public import EHP.Certificates.Generated.Quartic.S1P105.Certificate
public import EHP.Certificates.Generated.Quartic.S1P106.Certificate
public import EHP.Certificates.Generated.Quartic.S1P107.Certificate
public import EHP.Certificates.Generated.Quartic.S1P108.Certificate
public import EHP.Certificates.Generated.Quartic.S1P109.Certificate
public import EHP.Certificates.Generated.Quartic.S1P110.Certificate
public import EHP.Certificates.Generated.Quartic.S1P111.Certificate
public import EHP.Certificates.Generated.Quartic.S1P112.Certificate
public import EHP.Certificates.Generated.Quartic.S1P113.Certificate
public import EHP.Certificates.Generated.Quartic.S1P114.Certificate
public import EHP.Certificates.Generated.Quartic.S1P115.Certificate
public import EHP.Certificates.Generated.Quartic.S1P116.Certificate
public import EHP.Certificates.Generated.Quartic.S1P117.Certificate
public import EHP.Certificates.Generated.Quartic.S1P118.Certificate
public import EHP.Certificates.Generated.Quartic.S1P119.Certificate
public import EHP.Certificates.Generated.Quartic.S1P120.Certificate
public import EHP.Certificates.Generated.Quartic.S1P121.Certificate
public import EHP.Certificates.Generated.Quartic.S1P122.Certificate
public import EHP.Certificates.Generated.Quartic.S1P123.Certificate
public import EHP.Certificates.Generated.Quartic.S1P124.Certificate
public import EHP.Certificates.Generated.Quartic.S1P125.Certificate
public import EHP.Certificates.Generated.Quartic.S1P126.Certificate
public import EHP.Certificates.Generated.Quartic.S1P127.Certificate

@[expose] public section

namespace EHP.QuarticCertificates.Branch1

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def ranges : List (ℕ × ℕ) := [(0, 16), (16, 24), (24, 32), (32, 40), (40, 48), (48, 56), (56, 60), (60, 64), (64, 68), (68, 72), (72, 76), (76, 80), (80, 82), (82, 84), (84, 86), (86, 88), (88, 90), (90, 92), (92, 94), (94, 96), (96, 98), (98, 99), (99, 100), (100, 101), (101, 102), (102, 103), (103, 104), (104, 105), (105, 106), (106, 107), (107, 108), (108, 109), (109, 110), (110, 111), (111, 112), (112, 113), (113, 114), (114, 115), (115, 116), (116, 117), (117, 118), (118, 119), (119, 120), (120, 121), (121, 122), (122, 123), (123, 124), (124, 125), (125, 126), (126, 127), (127, 128)]

theorem coverage : ∀ j : Fin 128, ∃ r ∈ ranges, r.1 ≤ j.val ∧ j.val + 1 ≤ r.2 := by
  decide +kernel

theorem bounds : ∀ r ∈ ranges, ∀ t ∈ Set.Icc ((r.1 : ℝ) / 128) ((r.2 : ℝ) / 128),
    quarticChartValue 1 t ≠ 0 → QuarticNormalizedComparison (quarticChartValue 1 t) := by
  unfold ranges
  exact List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P000To016.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P016To024.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P024To032.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P032To040.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P040To048.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P048To056.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P056To060.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P060To064.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P064To068.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P068To072.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P072To076.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P076To080.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P080To082.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P082To084.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P084To086.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P086To088.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P088To090.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P090To092.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P092To094.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P094To096.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P096To098.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P098.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P099.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P100.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P101.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P102.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P103.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P104.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P105.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P106.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P107.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P108.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P109.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P110.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P111.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P112.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P113.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P114.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P115.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P116.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P117.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P118.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P119.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P120.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P121.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P122.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P123.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P124.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P125.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P126.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P127.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem all_parameters (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    QuarticNormalizedComparison (quarticChartValue 1 t) :=
  quarticComparison_of_parameterRanges 1 ranges coverage bounds t ht

end EHP.QuarticCertificates.Branch1
