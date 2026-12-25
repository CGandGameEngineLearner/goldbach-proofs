import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaAvTapeV1
import Conjectures.Bsd.ShaAvTapeP457RegisterColors
import Conjectures.Bsd.ShaAvTapeP457Saturation
import Conjectures.Bsd.ShaAvTapeP457Generation
import Conjectures.Bsd.ShaAvTapeP457Digits
import Conjectures.Bsd.ShaAvTapeP457SolProfHn

/-!
Standalone proof for `L-bsd-sha-av-impossible-v1-tape-theory`
(`Conjectures.Bsd.ShaAvImpossibleV1.BlockTapeTheory`).

Combines all 5 merged `p457` pillars:
- `Conjectures.Bsd.ShaAvTapeP457RegisterColors` (`BlockTape1RegisterColors`)
- `Conjectures.Bsd.ShaAvTapeP457Saturation` (`BlockTape2Saturation`)
- `Conjectures.Bsd.ShaAvTapeP457Generation` (`BlockTape3Generation`)
- `Conjectures.Bsd.ShaAvTapeP457Digits` (`BlockTape4Digits`)
- `Conjectures.Bsd.ShaAvTapeP457SolProfHn` (`BlockTape6VerticalSolProfHN`)
-/

noncomputable section

theorem Conjectures.Bsd.ShaAvImpossibleV1TapeTheory :
    Conjectures.Bsd.ShaAvImpossibleV1.BlockTapeTheory := by
  have h1 : Conjectures.Bsd.ShaAvTapeV1.BlockTape1RegisterColors :=
    Conjectures.Bsd.ShaAvTapeP457RegisterColors
  have h2 : Conjectures.Bsd.ShaAvTapeV1.BlockTape2Saturation :=
    Conjectures.Bsd.ShaAvTapeP457Saturation
  have h3 : Conjectures.Bsd.ShaAvTapeV1.BlockTape3Generation :=
    Conjectures.Bsd.ShaAvTapeP457Generation
  have h4 : Conjectures.Bsd.ShaAvTapeV1.BlockTape4Digits :=
    Conjectures.Bsd.ShaAvTapeP457Digits
  have h6 : Conjectures.Bsd.ShaAvTapeV1.BlockTape6VerticalSolProfHN :=
    Conjectures.Bsd.ShaAvTapeP457SolProfHn
  constructor
  intro D S
  obtain ⟨t0, hreg, hcol⟩ := h1.exists_reg_colors S
  have hsat : Conjectures.Bsd.ShaAvTapeV1.SaturationOk t0 := h2.sat_of_reg S t0 hreg
  have hgen : Conjectures.Bsd.ShaAvTapeV1.GenerationOk t0 := h3.gen_of_reg_sat S t0 hreg hsat
  obtain ⟨digit, digAct, hdig⟩ := h4.exists_digits S t0 hreg hsat
  let t1 : Conjectures.Bsd.ShaAvImpossibleV1.Tape S :=
    { t0 with digit := digit, digAct := digAct }
  have hreg1 : Conjectures.Bsd.ShaAvTapeV1.RegisterOk t1 :=
    ⟨hreg.total_cut, hreg.act_one, hreg.act_add, hreg.act_mul, hreg.len_act_range,
     hreg.take_bot, hreg.take_top, hreg.take_inf, hreg.take_sup, hreg.len_take, hreg.take_act⟩
  have hsat1 : Conjectures.Bsd.ShaAvTapeV1.SaturationOk t1 :=
    ⟨hsat.generic_inf, hsat.generic_sup, hsat.len_le_generic, hsat.tendsto_generic,
     hsat.module_sat, hsat.deg_sat, hsat.sat_inf, hsat.generic_sat_le, hsat.generic_sat,
     hsat.le_sat, hsat.le_sat_of_small, hsat.sat_act, hsat.comap_sat_scalar,
     hsat.stable_scalar, hsat.generic_map_le⟩
  have hgen1 : Conjectures.Bsd.ShaAvTapeV1.GenerationOk t1 :=
    ⟨hgen.module_gen, hgen.gen_le, hgen.gen_self, hgen.len_gen, hgen.len_support,
     hgen.span_mono, hgen.gen_cover⟩
  obtain ⟨vert, put, hv, hsol, hprof, hhn⟩ :=
    h6.exists_vert_full S t1 hreg1 hsat1 hgen1 hdig
  let t2 : Conjectures.Bsd.ShaAvImpossibleV1.Tape S :=
    { t1 with vert := vert, put := put }
  refine ⟨t2, ?_⟩
  exact
    { total_cut := hreg1.total_cut
      act_one := hreg1.act_one
      act_add := hreg1.act_add
      act_mul := hreg1.act_mul
      len_act_range := hreg1.len_act_range
      take_bot := hreg1.take_bot
      take_top := hreg1.take_top
      take_inf := hreg1.take_inf
      take_sup := hreg1.take_sup
      len_take := hreg1.len_take
      take_act := hreg1.take_act
      generic_inf := hsat1.generic_inf
      generic_sup := hsat1.generic_sup
      len_le_generic := hsat1.len_le_generic
      tendsto_generic := hsat1.tendsto_generic
      module_sat := hsat1.module_sat
      deg_sat := hsat1.deg_sat
      sat_inf := hsat1.sat_inf
      generic_sat_le := hsat1.generic_sat_le
      generic_sat := hsat1.generic_sat
      le_sat := hsat1.le_sat
      le_sat_of_small := hsat1.le_sat_of_small
      sat_act := hsat1.sat_act
      comap_sat_scalar := hsat1.comap_sat_scalar
      stable_scalar := hsat1.stable_scalar
      generic_map_le := hsat1.generic_map_le
      module_gen := hgen1.module_gen
      gen_le := hgen1.gen_le
      gen_self := hgen1.gen_self
      len_gen := hgen1.len_gen
      len_support := hgen1.len_support
      span_mono := hgen1.span_mono
      gen_cover := hgen1.gen_cover
      digit_self := hdig.digit_self
      digit_ker := hdig.digit_ker
      digit_prefix := hdig.digit_prefix
      digit_integral := hdig.digit_integral
      digAct_integral := hdig.digAct_integral
      digit_act := hdig.digit_act
      read_sat := hdig.read_sat
      len_read := hdig.len_read
      deg_read := hdig.deg_read
      read_mono := hdig.read_mono
      read_map := hdig.read_map
      len_digAct_map_read_crt := hdig.len_digAct_map_read_crt
      read_cheap := hdig.read_cheap
      read_rebate := hdig.read_rebate
      vert_rank := hv.vert_rank
      rank_red := hv.rank_red
      red_mono := hv.red_mono
      red_cheap := hv.red_cheap
      sol_nil := hsol.sol_nil
      deg_sol := hsol.deg_sol
      module_sol := hsol.module_sol
      prefixClosed_sol := hsol.prefixClosed_sol
      sol_act := hsol.sol_act
      sol_gate := hsol.sol_gate
      comap_sol_block := hsol.comap_sol_block
      sol_anti := hsol.sol_anti
      sol_cons := hsol.sol_cons
      sol_shift := hsol.sol_shift
      len_sec_le := hprof.len_sec_le
      sec_growth := hprof.sec_growth
      cheap_top := hprof.cheap_top
      cheap_bot := hprof.cheap_bot
      small_map := hprof.small_map
      small_comap := hprof.small_comap
      deg_grade := hprof.deg_grade
      delay_good := hhn.delay_good
      opt_span := hhn.opt_span
      sp_hn := hhn.sp_hn
      stable_hn := hhn.stable_hn
      close_history := hhn.close_history
      exists_color := fun q _ _ hw hm =>
        let ⟨c⟩ := hcol.exists_color q hw hm
        ⟨⟨c.proj, c.ortho, c.sum, c.rank, c.cheap, c.commute, c.shift, c.speed⟩⟩ }
