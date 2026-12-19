module

public import EHP.Certificates.ParameterCoverage
public import EHP.Certificates.Generated.Quartic.S2P000To008.Certificate
public import EHP.Certificates.Generated.Quartic.S2P008To016.Certificate
public import EHP.Certificates.Generated.Quartic.S2P016To024.Certificate
public import EHP.Certificates.Generated.Quartic.S2P024To028.Certificate
public import EHP.Certificates.Generated.Quartic.S2P028To032.Certificate
public import EHP.Certificates.Generated.Quartic.S2P032To036.Certificate
public import EHP.Certificates.Generated.Quartic.S2P036To040.Certificate
public import EHP.Certificates.Generated.Quartic.S2P040To044.Certificate
public import EHP.Certificates.Generated.Quartic.S2P044To046.Certificate
public import EHP.Certificates.Generated.Quartic.S2P046To048.Certificate
public import EHP.Certificates.Generated.Quartic.S2P048To050.Certificate
public import EHP.Certificates.Generated.Quartic.S2P050To052.Certificate
public import EHP.Certificates.Generated.Quartic.S2P052To054.Certificate
public import EHP.Certificates.Generated.Quartic.S2P054To056.Certificate
public import EHP.Certificates.Generated.Quartic.S2P056To058.Certificate
public import EHP.Certificates.Generated.Quartic.S2P058To060.Certificate
public import EHP.Certificates.Generated.Quartic.S2P060To062.Certificate
public import EHP.Certificates.Generated.Quartic.S2P062To064.Certificate
public import EHP.Certificates.Generated.Quartic.S2P064To066.Certificate
public import EHP.Certificates.Generated.Quartic.S2P066To068.Certificate
public import EHP.Certificates.Generated.Quartic.S2P068To070.Certificate
public import EHP.Certificates.Generated.Quartic.S2P070To072.Certificate
public import EHP.Certificates.Generated.Quartic.S2P072To074.Certificate
public import EHP.Certificates.Generated.Quartic.S2P074.Certificate
public import EHP.Certificates.Generated.Quartic.S2P075.Certificate
public import EHP.Certificates.Generated.Quartic.S2P076.Certificate
public import EHP.Certificates.Generated.Quartic.S2P077.Certificate
public import EHP.Certificates.Generated.Quartic.S2P078.Certificate
public import EHP.Certificates.Generated.Quartic.S2P079.Certificate
public import EHP.Certificates.Generated.Quartic.S2P080.Certificate
public import EHP.Certificates.Generated.Quartic.S2P081.Certificate
public import EHP.Certificates.Generated.Quartic.S2P082.Certificate
public import EHP.Certificates.Generated.Quartic.S2P083.Certificate
public import EHP.Certificates.Generated.Quartic.S2P084.Certificate
public import EHP.Certificates.Generated.Quartic.S2P085.Certificate
public import EHP.Certificates.Generated.Quartic.S2P086.Certificate
public import EHP.Certificates.Generated.Quartic.S2P087.Certificate
public import EHP.Certificates.Generated.Quartic.S2P088.Certificate
public import EHP.Certificates.Generated.Quartic.S2P089.Certificate
public import EHP.Certificates.Generated.Quartic.S2P090.Certificate
public import EHP.Certificates.Generated.Quartic.S2P091.Certificate
public import EHP.Certificates.Generated.Quartic.S2P092.Certificate
public import EHP.Certificates.Generated.Quartic.S2P093.Certificate
public import EHP.Certificates.Generated.Quartic.S2P094.Certificate
public import EHP.Certificates.Generated.Quartic.S2P095.Certificate
public import EHP.Certificates.Generated.Quartic.S2P096.Certificate
public import EHP.Certificates.Generated.Quartic.S2P097.Certificate
public import EHP.Certificates.Generated.Quartic.S2P098.Certificate
public import EHP.Certificates.Generated.Quartic.S2P099.Certificate
public import EHP.Certificates.Generated.Quartic.S2P100.Certificate
public import EHP.Certificates.Generated.Quartic.S2P101.Certificate
public import EHP.Certificates.Generated.Quartic.S2P102.Certificate
public import EHP.Certificates.Generated.Quartic.S2P103.Certificate
public import EHP.Certificates.Generated.Quartic.S2P104.Certificate
public import EHP.Certificates.Generated.Quartic.S2P105.Certificate
public import EHP.Certificates.Generated.Quartic.S2P106.Certificate
public import EHP.Certificates.Generated.Quartic.S2P107.Certificate
public import EHP.Certificates.Generated.Quartic.S2P108.Certificate
public import EHP.Certificates.Generated.Quartic.S2P109.Certificate
public import EHP.Certificates.Generated.Quartic.S2P110.Certificate
public import EHP.Certificates.Generated.Quartic.S2P111.Certificate
public import EHP.Certificates.Generated.Quartic.S2P112.Certificate
public import EHP.Certificates.Generated.Quartic.S2P113.Certificate
public import EHP.Certificates.Generated.Quartic.S2P114.Certificate
public import EHP.Certificates.Generated.Quartic.S2P115.Certificate
public import EHP.Certificates.Generated.Quartic.S2P116.Certificate
public import EHP.Certificates.Generated.Quartic.S2P117.Certificate
public import EHP.Certificates.Generated.Quartic.S2P118.Certificate
public import EHP.Certificates.Generated.Quartic.S2P119.Certificate
public import EHP.Certificates.Generated.Quartic.S2P120.Certificate
public import EHP.Certificates.Generated.Quartic.S2P121.Certificate
public import EHP.Certificates.Generated.Quartic.S2P122.Certificate
public import EHP.Certificates.Generated.Quartic.S2P123.Certificate
public import EHP.Certificates.Generated.Quartic.S2P124.Certificate
public import EHP.Certificates.Generated.Quartic.S2P125.Certificate
public import EHP.Certificates.Generated.Quartic.S2P126.Certificate
public import EHP.Certificates.Generated.Quartic.S2P127.Certificate

@[expose] public section

namespace EHP.QuarticCertificates.Branch2

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def ranges : List (ℕ × ℕ) := [(0, 8), (8, 16), (16, 24), (24, 28), (28, 32), (32, 36), (36, 40), (40, 44), (44, 46), (46, 48), (48, 50), (50, 52), (52, 54), (54, 56), (56, 58), (58, 60), (60, 62), (62, 64), (64, 66), (66, 68), (68, 70), (70, 72), (72, 74), (74, 75), (75, 76), (76, 77), (77, 78), (78, 79), (79, 80), (80, 81), (81, 82), (82, 83), (83, 84), (84, 85), (85, 86), (86, 87), (87, 88), (88, 89), (89, 90), (90, 91), (91, 92), (92, 93), (93, 94), (94, 95), (95, 96), (96, 97), (97, 98), (98, 99), (99, 100), (100, 101), (101, 102), (102, 103), (103, 104), (104, 105), (105, 106), (106, 107), (107, 108), (108, 109), (109, 110), (110, 111), (111, 112), (112, 113), (113, 114), (114, 115), (115, 116), (116, 117), (117, 118), (118, 119), (119, 120), (120, 121), (121, 122), (122, 123), (123, 124), (124, 125), (125, 126), (126, 127), (127, 128)]

theorem coverage : ∀ j : Fin 128, ∃ r ∈ ranges, r.1 ≤ j.val ∧ j.val + 1 ≤ r.2 := by
  decide +kernel

theorem bounds : ∀ r ∈ ranges, ∀ t ∈ Set.Icc ((r.1 : ℝ) / 128) ((r.2 : ℝ) / 128),
    quarticChartValue 2 t ≠ 0 → QuarticNormalizedComparison (quarticChartValue 2 t) := by
  unfold ranges
  exact List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P000To008.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P008To016.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P016To024.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P024To028.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P028To032.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P032To036.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P036To040.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P040To044.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P044To046.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P046To048.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P048To050.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P050To052.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P052To054.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P054To056.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P056To058.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P058To060.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P060To062.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P062To064.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P064To066.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P066To068.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P068To070.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P070To072.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P072To074.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P074.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P075.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P076.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P077.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P078.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P079.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P080.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P081.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P082.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P083.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P084.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P085.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P086.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P087.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P088.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P089.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P090.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P091.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P092.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P093.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P094.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P095.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P096.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P097.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P098.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P099.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P100.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P101.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P102.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P103.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P104.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P105.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P106.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P107.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P108.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P109.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P110.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P111.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P112.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P113.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P114.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P115.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P116.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P117.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P118.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P119.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P120.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P121.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P122.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P123.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P124.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P125.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P126.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P127.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem all_parameters (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    QuarticNormalizedComparison (quarticChartValue 2 t) :=
  quarticComparison_of_parameterRanges 2 ranges coverage bounds t ht

end EHP.QuarticCertificates.Branch2
