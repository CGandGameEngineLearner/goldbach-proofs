module

public import EHP.Certificates.ParameterCoverage
public import EHP.Certificates.Generated.Quartic.S0P000To016.Certificate
public import EHP.Certificates.Generated.Quartic.S0P016To032.Certificate
public import EHP.Certificates.Generated.Quartic.S0P032To048.Certificate
public import EHP.Certificates.Generated.Quartic.S0P048To064.Certificate
public import EHP.Certificates.Generated.Quartic.S0P064To072.Certificate
public import EHP.Certificates.Generated.Quartic.S0P072To080.Certificate
public import EHP.Certificates.Generated.Quartic.S0P080To088.Certificate
public import EHP.Certificates.Generated.Quartic.S0P088To096.Certificate
public import EHP.Certificates.Generated.Quartic.S0P096To104.Certificate
public import EHP.Certificates.Generated.Quartic.S0P104To112.Certificate
public import EHP.Certificates.Generated.Quartic.S0P112To120.Certificate
public import EHP.Certificates.Generated.Quartic.S0P120To128.Certificate

@[expose] public section

namespace EHP.QuarticCertificates.Branch0

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def ranges : List (ℕ × ℕ) := [(0, 16), (16, 32), (32, 48), (48, 64), (64, 72), (72, 80), (80, 88), (88, 96), (96, 104), (104, 112), (112, 120), (120, 128)]

theorem coverage : ∀ j : Fin 128, ∃ r ∈ ranges, r.1 ≤ j.val ∧ j.val + 1 ≤ r.2 := by
  decide +kernel

theorem bounds : ∀ r ∈ ranges, ∀ t ∈ Set.Icc ((r.1 : ℝ) / 128) ((r.2 : ℝ) / 128),
    quarticChartValue 0 t ≠ 0 → QuarticNormalizedComparison (quarticChartValue 0 t) := by
  unfold ranges
  exact List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S0P000To016.closed_parameter_bound t (by simpa using ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S0P016To032.closed_parameter_bound t (by simpa using ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S0P032To048.closed_parameter_bound t (by simpa using ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S0P048To064.closed_parameter_bound t (by simpa using ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S0P064To072.closed_parameter_bound t (by simpa using ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S0P072To080.closed_parameter_bound t (by simpa using ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S0P080To088.closed_parameter_bound t (by simpa using ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S0P088To096.closed_parameter_bound t (by simpa using ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S0P096To104.closed_parameter_bound t (by simpa using ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S0P104To112.closed_parameter_bound t (by simpa using ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S0P112To120.closed_parameter_bound t (by simpa using ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S0P120To128.closed_parameter_bound t (by simpa using ht) w0 h0), (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem all_parameters (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    QuarticNormalizedComparison (quarticChartValue 0 t) :=
  quarticComparison_of_parameterRanges 0 ranges coverage bounds t ht

end EHP.QuarticCertificates.Branch0
