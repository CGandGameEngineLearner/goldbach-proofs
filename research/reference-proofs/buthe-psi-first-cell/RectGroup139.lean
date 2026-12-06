module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup139
private theorem s65867x0_1 : Sum (candidate 65867) 1 161 (-825) := checked (by decide +kernel)
private theorem p65867x0_1 : Sum (page 65867) 0 32 13955 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65867x1_2 : Sum (page 65867) 32 32 (-11194) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65867x2_3 : Sum (page 65867) 64 28 (-13366) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65867x1_3 : Sum (page 65867) 32 60 (-24560) := join (a:=32) (n:=32) (m:=28) (z:=(-11194)) (w:=(-13366)) p65867x1_2 p65867x2_3
private theorem p65867x0_3 : Sum (page 65867) 0 92 (-10605) := join (a:=0) (n:=32) (m:=60) (z:=13955) (w:=(-24560)) p65867x0_1 p65867x1_3
private theorem r65867 : Mixed 65867 65868 := rect_one (certify (K:=161) (blocks:=92) (s:=(-825)) (t:=(-10605)) (by decide +kernel) s65867x0_1 p65867x0_3 (by decide +kernel))
private theorem g65867 : Mixed 65868 65881 := from_sparse (skip_interval (n:=13) (w:=0x80580806043e8082610048098e04) (by decide +kernel))
private theorem s65881x0_1 : Sum (candidate 65881) 1 161 (-824) := checked (by decide +kernel)
private theorem p65881x0_1 : Sum (page 65881) 0 32 13916 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65881x1_2 : Sum (page 65881) 32 32 (-11164) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65881x2_3 : Sum (page 65881) 64 28 (-13358) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65881x1_3 : Sum (page 65881) 32 60 (-24522) := join (a:=32) (n:=32) (m:=28) (z:=(-11164)) (w:=(-13358)) p65881x1_2 p65881x2_3
private theorem p65881x0_3 : Sum (page 65881) 0 92 (-10606) := join (a:=0) (n:=32) (m:=60) (z:=13916) (w:=(-24522)) p65881x0_1 p65881x1_3
private theorem r65881 : Mixed 65881 65882 := rect_one (certify (K:=161) (blocks:=92) (s:=(-824)) (t:=(-10606)) (by decide +kernel) s65881x0_1 p65881x0_3 (by decide +kernel))
private theorem g65881 : Mixed 65882 65899 := from_sparse (skip_interval (n:=17) (w:=0x2068200602418100e02048805202028100602) (by decide +kernel))
private theorem s65899x0_1 : Sum (candidate 65899) 1 161 (-828) := checked (by decide +kernel)
private theorem p65899x0_1 : Sum (page 65899) 0 32 13941 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65899x1_2 : Sum (page 65899) 32 32 (-11197) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65899x2_3 : Sum (page 65899) 64 28 (-13346) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65899x1_3 : Sum (page 65899) 32 60 (-24543) := join (a:=32) (n:=32) (m:=28) (z:=(-11197)) (w:=(-13346)) p65899x1_2 p65899x2_3
private theorem p65899x0_3 : Sum (page 65899) 0 92 (-10602) := join (a:=0) (n:=32) (m:=60) (z:=13941) (w:=(-24543)) p65899x0_1 p65899x1_3
private theorem r65899 : Mixed 65899 65900 := rect_one (certify (K:=161) (blocks:=92) (s:=(-828)) (t:=(-10602)) (by decide +kernel) s65899x0_1 p65899x0_3 (by decide +kernel))
private theorem g65899 : Mixed 65900 65921 := from_sparse (skip_interval (n:=21) (w:=0x80018083a040280806080980822040d8080a101d8080604) (by decide +kernel))
private theorem s65921x0_1 : Sum (candidate 65921) 1 161 (-782) := checked (by decide +kernel)
private theorem p65921x0_1 : Sum (page 65921) 0 32 13993 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65921x1_2 : Sum (page 65921) 32 32 (-11248) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65921x2_3 : Sum (page 65921) 64 28 (-13393) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65921x1_3 : Sum (page 65921) 32 60 (-24641) := join (a:=32) (n:=32) (m:=28) (z:=(-11248)) (w:=(-13393)) p65921x1_2 p65921x2_3
private theorem p65921x0_3 : Sum (page 65921) 0 92 (-10648) := join (a:=0) (n:=32) (m:=60) (z:=13993) (w:=(-24641)) p65921x0_1 p65921x1_3
private theorem r65921 : Mixed 65921 65922 := rect_one (certify (K:=161) (blocks:=92) (s:=(-782)) (t:=(-10648)) (by decide +kernel) s65921x0_1 p65921x0_3 (by decide +kernel))
private theorem g65921 : Mixed 65922 65927 := from_sparse (skip_interval (n:=5) (w:=0x2048101602) (by decide +kernel))
private theorem s65927x0_1 : Sum (candidate 65927) 1 161 (-802) := checked (by decide +kernel)
private theorem p65927x0_1 : Sum (page 65927) 0 32 14016 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65927x1_2 : Sum (page 65927) 32 32 (-11254) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65927x2_3 : Sum (page 65927) 64 28 (-13390) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65927x1_3 : Sum (page 65927) 32 60 (-24644) := join (a:=32) (n:=32) (m:=28) (z:=(-11254)) (w:=(-13390)) p65927x1_2 p65927x2_3
private theorem p65927x0_3 : Sum (page 65927) 0 92 (-10628) := join (a:=0) (n:=32) (m:=60) (z:=14016) (w:=(-24644)) p65927x0_1 p65927x1_3
private theorem r65927 : Mixed 65927 65928 := rect_one (certify (K:=161) (blocks:=92) (s:=(-802)) (t:=(-10628)) (by decide +kernel) s65927x0_1 p65927x0_3 (by decide +kernel))
private theorem g65927 : Mixed 65928 65929 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s65929x0_1 : Sum (candidate 65929) 1 161 (-800) := checked (by decide +kernel)
private theorem p65929x0_1 : Sum (page 65929) 0 32 14022 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65929x1_2 : Sum (page 65929) 32 32 (-11263) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65929x2_3 : Sum (page 65929) 64 28 (-13389) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65929x1_3 : Sum (page 65929) 32 60 (-24652) := join (a:=32) (n:=32) (m:=28) (z:=(-11263)) (w:=(-13389)) p65929x1_2 p65929x2_3
private theorem p65929x0_3 : Sum (page 65929) 0 92 (-10630) := join (a:=0) (n:=32) (m:=60) (z:=14022) (w:=(-24652)) p65929x0_1 p65929x1_3
private theorem r65929 : Mixed 65929 65930 := rect_one (certify (K:=161) (blocks:=92) (s:=(-800)) (t:=(-10630)) (by decide +kernel) s65929x0_1 p65929x0_3 (by decide +kernel))
private theorem g65929 : Mixed 65930 65951 := from_sparse (skip_interval (n:=21) (w:=0x2018100e020282012020b811d202018400a02038100602) (by decide +kernel))
private theorem s65951x0_1 : Sum (candidate 65951) 1 160 (-658) := checked (by decide +kernel)
private theorem p65951x0_1 : Sum (page 65951) 0 32 13989 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65951x1_2 : Sum (page 65951) 32 32 (-11305) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65951x2_3 : Sum (page 65951) 64 28 (-13385) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65951x1_3 : Sum (page 65951) 32 60 (-24690) := join (a:=32) (n:=32) (m:=28) (z:=(-11305)) (w:=(-13385)) p65951x1_2 p65951x2_3
private theorem p65951x0_3 : Sum (page 65951) 0 92 (-10701) := join (a:=0) (n:=32) (m:=60) (z:=13989) (w:=(-24690)) p65951x0_1 p65951x1_3
private theorem r65951 : Mixed 65951 65952 := rect_one (certify (K:=160) (blocks:=92) (s:=(-658)) (t:=(-10701)) (by decide +kernel) s65951x0_1 p65951x0_3 (by decide +kernel))
private theorem g65951 : Mixed 65952 65957 := from_sparse (skip_interval (n:=5) (w:=0x401808ca20) (by decide +kernel))
private theorem s65957x0_1 : Sum (candidate 65957) 1 160 (-626) := checked (by decide +kernel)
private theorem p65957x0_1 : Sum (page 65957) 0 32 13951 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65957x1_2 : Sum (page 65957) 32 32 (-11286) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65957x2_3 : Sum (page 65957) 64 28 (-13398) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65957x1_3 : Sum (page 65957) 32 60 (-24684) := join (a:=32) (n:=32) (m:=28) (z:=(-11286)) (w:=(-13398)) p65957x1_2 p65957x2_3
private theorem p65957x0_3 : Sum (page 65957) 0 92 (-10733) := join (a:=0) (n:=32) (m:=60) (z:=13951) (w:=(-24684)) p65957x0_1 p65957x1_3
private theorem r65957 : Mixed 65957 65958 := rect_one (certify (K:=160) (blocks:=92) (s:=(-626)) (t:=(-10733)) (by decide +kernel) s65957x0_1 p65957x0_3 (by decide +kernel))
private theorem g65957 : Mixed 65958 65963 := from_sparse (skip_interval (n:=5) (w:=0x20d8208e02) (by decide +kernel))
private theorem s65963x0_1 : Sum (candidate 65963) 1 160 (-605) := checked (by decide +kernel)
private theorem p65963x0_1 : Sum (page 65963) 0 32 13934 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65963x1_2 : Sum (page 65963) 32 32 (-11302) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65963x2_3 : Sum (page 65963) 64 28 (-13386) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65963x1_3 : Sum (page 65963) 32 60 (-24688) := join (a:=32) (n:=32) (m:=28) (z:=(-11302)) (w:=(-13386)) p65963x1_2 p65963x2_3
private theorem p65963x0_3 : Sum (page 65963) 0 92 (-10754) := join (a:=0) (n:=32) (m:=60) (z:=13934) (w:=(-24688)) p65963x0_1 p65963x1_3
private theorem r65963 : Mixed 65963 65964 := rect_one (certify (K:=160) (blocks:=92) (s:=(-605)) (t:=(-10754)) (by decide +kernel) s65963x0_1 p65963x0_3 (by decide +kernel))
private theorem g65963 : Mixed 65964 65981 := from_sparse (skip_interval (n:=17) (w:=0x40480822080c8080604128085210018080a04) (by decide +kernel))
private theorem s65981x0_1 : Sum (candidate 65981) 1 160 (-569) := checked (by decide +kernel)
private theorem p65981x0_1 : Sum (page 65981) 0 32 13907 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65981x1_2 : Sum (page 65981) 32 32 (-11324) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65981x2_3 : Sum (page 65981) 64 28 (-13373) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65981x1_3 : Sum (page 65981) 32 60 (-24697) := join (a:=32) (n:=32) (m:=28) (z:=(-11324)) (w:=(-13373)) p65981x1_2 p65981x2_3
private theorem p65981x0_3 : Sum (page 65981) 0 92 (-10790) := join (a:=0) (n:=32) (m:=60) (z:=13907) (w:=(-24697)) p65981x0_1 p65981x1_3
private theorem r65981 : Mixed 65981 65982 := rect_one (certify (K:=160) (blocks:=92) (s:=(-569)) (t:=(-10790)) (by decide +kernel) s65981x0_1 p65981x0_3 (by decide +kernel))
private theorem g65981 : Mixed 65982 65983 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s65983x0_1 : Sum (candidate 65983) 1 160 (-577) := checked (by decide +kernel)
private theorem p65983x0_1 : Sum (page 65983) 0 32 13909 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65983x1_2 : Sum (page 65983) 32 32 (-11328) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65983x2_3 : Sum (page 65983) 64 28 (-13363) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65983x1_3 : Sum (page 65983) 32 60 (-24691) := join (a:=32) (n:=32) (m:=28) (z:=(-11328)) (w:=(-13363)) p65983x1_2 p65983x2_3
private theorem p65983x0_3 : Sum (page 65983) 0 92 (-10782) := join (a:=0) (n:=32) (m:=60) (z:=13909) (w:=(-24691)) p65983x0_1 p65983x1_3
private theorem r65983 : Mixed 65983 65984 := rect_one (certify (K:=160) (blocks:=92) (s:=(-577)) (t:=(-10782)) (by decide +kernel) s65983x0_1 p65983x0_3 (by decide +kernel))
private theorem g65983 : Mixed 65984 65993 := from_sparse (skip_interval (n:=9) (w:=0x8018080e04098080640) (by decide +kernel))
private theorem s65993x0_1 : Sum (candidate 65993) 1 160 (-616) := checked (by decide +kernel)
private theorem p65993x0_1 : Sum (page 65993) 0 32 13922 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65993x1_2 : Sum (page 65993) 32 32 (-11289) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65993x2_3 : Sum (page 65993) 64 28 (-13376) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65993x1_3 : Sum (page 65993) 32 60 (-24665) := join (a:=32) (n:=32) (m:=28) (z:=(-11289)) (w:=(-13376)) p65993x1_2 p65993x2_3
private theorem p65993x0_3 : Sum (page 65993) 0 92 (-10743) := join (a:=0) (n:=32) (m:=60) (z:=13922) (w:=(-24665)) p65993x0_1 p65993x1_3
private theorem r65993 : Mixed 65993 65994 := rect_one (certify (K:=160) (blocks:=92) (s:=(-616)) (t:=(-10743)) (by decide +kernel) s65993x0_1 p65993x0_3 (by decide +kernel))
private theorem g65993 : Mixed 65994 66029 := from_sparse (skip_interval (n:=35) (w:=0x1006020c820ce0201810d60203880a2027d8101602018212a02028100602068403e02048100a02) (by decide +kernel))
private theorem s66029x0_1 : Sum (candidate 66029) 1 160 (-718) := checked (by decide +kernel)
private theorem p66029x0_1 : Sum (page 66029) 0 32 13946 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66029x1_2 : Sum (page 66029) 32 32 (-11218) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66029x2_3 : Sum (page 66029) 64 28 (-13369) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66029x1_3 : Sum (page 66029) 32 60 (-24587) := join (a:=32) (n:=32) (m:=28) (z:=(-11218)) (w:=(-13369)) p66029x1_2 p66029x2_3
private theorem p66029x0_3 : Sum (page 66029) 0 92 (-10641) := join (a:=0) (n:=32) (m:=60) (z:=13946) (w:=(-24587)) p66029x0_1 p66029x1_3
private theorem r66029 : Mixed 66029 66030 := rect_one (certify (K:=160) (blocks:=92) (s:=(-718)) (t:=(-10641)) (by decide +kernel) s66029x0_1 p66029x0_3 (by decide +kernel))
private theorem g66029 : Mixed 66030 66037 := from_sparse (skip_interval (n:=7) (w:=0x100a02048400e02) (by decide +kernel))
private theorem s66037x0_1 : Sum (candidate 66037) 1 160 (-702) := checked (by decide +kernel)
private theorem p66037x0_1 : Sum (page 66037) 0 32 13925 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66037x1_2 : Sum (page 66037) 32 32 (-11243) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66037x2_3 : Sum (page 66037) 64 28 (-13339) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66037x1_3 : Sum (page 66037) 32 60 (-24582) := join (a:=32) (n:=32) (m:=28) (z:=(-11243)) (w:=(-13339)) p66037x1_2 p66037x2_3
private theorem p66037x0_3 : Sum (page 66037) 0 92 (-10657) := join (a:=0) (n:=32) (m:=60) (z:=13925) (w:=(-24582)) p66037x0_1 p66037x1_3
private theorem r66037 : Mixed 66037 66038 := rect_one (certify (K:=160) (blocks:=92) (s:=(-702)) (t:=(-10657)) (by decide +kernel) s66037x0_1 p66037x0_3 (by decide +kernel))
private theorem g66037 : Mixed 66038 66041 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s66041x0_1 : Sum (candidate 66041) 1 160 (-690) := checked (by decide +kernel)
private theorem p66041x0_1 : Sum (page 66041) 0 32 13921 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66041x1_2 : Sum (page 66041) 32 32 (-11241) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66041x2_3 : Sum (page 66041) 64 28 (-13349) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66041x1_3 : Sum (page 66041) 32 60 (-24590) := join (a:=32) (n:=32) (m:=28) (z:=(-11241)) (w:=(-13349)) p66041x1_2 p66041x2_3
private theorem p66041x0_3 : Sum (page 66041) 0 92 (-10669) := join (a:=0) (n:=32) (m:=60) (z:=13921) (w:=(-24590)) p66041x0_1 p66041x1_3
private theorem r66041 : Mixed 66041 66042 := rect_one (certify (K:=160) (blocks:=92) (s:=(-690)) (t:=(-10669)) (by decide +kernel) s66041x0_1 p66041x0_3 (by decide +kernel))
private theorem g66041 : Mixed 66042 66047 := from_sparse (skip_interval (n:=5) (w:=0x201811a602) (by decide +kernel))
private theorem s66047x0_1 : Sum (candidate 66047) 1 160 (-716) := checked (by decide +kernel)
private theorem p66047x0_1 : Sum (page 66047) 0 32 13960 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66047x1_2 : Sum (page 66047) 32 32 (-11226) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66047x2_3 : Sum (page 66047) 64 28 (-13377) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66047x1_3 : Sum (page 66047) 32 60 (-24603) := join (a:=32) (n:=32) (m:=28) (z:=(-11226)) (w:=(-13377)) p66047x1_2 p66047x2_3
private theorem p66047x0_3 : Sum (page 66047) 0 92 (-10643) := join (a:=0) (n:=32) (m:=60) (z:=13960) (w:=(-24603)) p66047x0_1 p66047x1_3
private theorem r66047 : Mixed 66047 66048 := rect_one (certify (K:=160) (blocks:=92) (s:=(-716)) (t:=(-10643)) (by decide +kernel) s66047x0_1 p66047x0_3 (by decide +kernel))
private theorem g66047 : Mixed 66048 66049 := from_sparse (skip_interval (n:=1) (w:=0x81) (by decide +kernel))
private theorem s66049x0_1 : Sum (candidate 66049) 1 160 (-721) := checked (by decide +kernel)
private theorem p66049x0_1 : Sum (page 66049) 0 32 13968 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66049x1_2 : Sum (page 66049) 32 32 (-11222) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66049x2_3 : Sum (page 66049) 64 28 (-13384) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66049x1_3 : Sum (page 66049) 32 60 (-24606) := join (a:=32) (n:=32) (m:=28) (z:=(-11222)) (w:=(-13384)) p66049x1_2 p66049x2_3
private theorem p66049x0_3 : Sum (page 66049) 0 92 (-10638) := join (a:=0) (n:=32) (m:=60) (z:=13968) (w:=(-24606)) p66049x0_1 p66049x1_3
private theorem r66049 : Mixed 66049 66050 := rect_one (certify (K:=160) (blocks:=92) (s:=(-721)) (t:=(-10638)) (by decide +kernel) s66049x0_1 p66049x0_3 (by decide +kernel))
private theorem g66049 : Mixed 66050 66067 := from_sparse (skip_interval (n:=17) (w:=0x20284006020f8100e02018200a02068101202) (by decide +kernel))
private theorem s66067x0_1 : Sum (candidate 66067) 1 160 (-707) := checked (by decide +kernel)
private theorem p66067x0_1 : Sum (page 66067) 0 32 13915 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66067x1_2 : Sum (page 66067) 32 32 (-11172) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66067x2_3 : Sum (page 66067) 64 28 (-13395) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66067x1_3 : Sum (page 66067) 32 60 (-24567) := join (a:=32) (n:=32) (m:=28) (z:=(-11172)) (w:=(-13395)) p66067x1_2 p66067x2_3
private theorem p66067x0_3 : Sum (page 66067) 0 92 (-10652) := join (a:=0) (n:=32) (m:=60) (z:=13915) (w:=(-24567)) p66067x0_1 p66067x1_3
private theorem r66067 : Mixed 66067 66068 := rect_one (certify (K:=160) (blocks:=92) (s:=(-707)) (t:=(-10652)) (by decide +kernel) s66067x0_1 p66067x0_3 (by decide +kernel))
private theorem g66067 : Mixed 66068 66071 := from_sparse (skip_interval (n:=3) (w:=0x83604) (by decide +kernel))
private theorem s66071x0_1 : Sum (candidate 66071) 1 160 (-717) := checked (by decide +kernel)
private theorem p66071x0_1 : Sum (page 66071) 0 32 13922 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66071x1_2 : Sum (page 66071) 32 32 (-11169) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66071x2_3 : Sum (page 66071) 64 28 (-13395) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66071x1_3 : Sum (page 66071) 32 60 (-24564) := join (a:=32) (n:=32) (m:=28) (z:=(-11169)) (w:=(-13395)) p66071x1_2 p66071x2_3
private theorem p66071x0_3 : Sum (page 66071) 0 92 (-10642) := join (a:=0) (n:=32) (m:=60) (z:=13922) (w:=(-24564)) p66071x0_1 p66071x1_3
private theorem r66071 : Mixed 66071 66072 := rect_one (certify (K:=160) (blocks:=92) (s:=(-717)) (t:=(-10642)) (by decide +kernel) s66071x0_1 p66071x0_3 (by decide +kernel))
private theorem g66071 : Mixed 66072 66083 := from_sparse (skip_interval (n:=11) (w:=0x80620548081604018080e08) (by decide +kernel))
private theorem s66083x0_1 : Sum (candidate 66083) 1 160 (-692) := checked (by decide +kernel)
private theorem p66083x0_1 : Sum (page 66083) 0 32 13914 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66083x1_2 : Sum (page 66083) 32 32 (-11207) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66083x2_3 : Sum (page 66083) 64 28 (-13374) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66083x1_3 : Sum (page 66083) 32 60 (-24581) := join (a:=32) (n:=32) (m:=28) (z:=(-11207)) (w:=(-13374)) p66083x1_2 p66083x2_3
private theorem p66083x0_3 : Sum (page 66083) 0 92 (-10667) := join (a:=0) (n:=32) (m:=60) (z:=13914) (w:=(-24581)) p66083x0_1 p66083x1_3
private theorem r66083 : Mixed 66083 66084 := rect_one (certify (K:=160) (blocks:=92) (s:=(-692)) (t:=(-10667)) (by decide +kernel) s66083x0_1 p66083x0_3 (by decide +kernel))
private theorem g66083 : Mixed 66084 66089 := from_sparse (skip_interval (n:=5) (w:=0x8048080a04) (by decide +kernel))
private theorem s66089x0_1 : Sum (candidate 66089) 1 160 (-682) := checked (by decide +kernel)
private theorem p66089x0_1 : Sum (page 66089) 0 32 13907 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66089x1_2 : Sum (page 66089) 32 32 (-11214) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66089x2_3 : Sum (page 66089) 64 28 (-13370) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66089x1_3 : Sum (page 66089) 32 60 (-24584) := join (a:=32) (n:=32) (m:=28) (z:=(-11214)) (w:=(-13370)) p66089x1_2 p66089x2_3
private theorem p66089x0_3 : Sum (page 66089) 0 92 (-10677) := join (a:=0) (n:=32) (m:=60) (z:=13907) (w:=(-24584)) p66089x0_1 p66089x1_3
private theorem r66089 : Mixed 66089 66090 := rect_one (certify (K:=160) (blocks:=92) (s:=(-682)) (t:=(-10677)) (by decide +kernel) s66089x0_1 p66089x0_3 (by decide +kernel))
private theorem g66089 : Mixed 66090 66103 := from_sparse (skip_interval (n:=13) (w:=0x21881006024e8400a02018103a02) (by decide +kernel))
private theorem s66103x0_1 : Sum (candidate 66103) 1 160 (-727) := checked (by decide +kernel)
private theorem p66103x0_1 : Sum (page 66103) 0 32 13966 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66103x1_2 : Sum (page 66103) 32 32 (-11235) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66103x2_3 : Sum (page 66103) 64 28 (-13363) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66103x1_3 : Sum (page 66103) 32 60 (-24598) := join (a:=32) (n:=32) (m:=28) (z:=(-11235)) (w:=(-13363)) p66103x1_2 p66103x2_3
private theorem p66103x0_3 : Sum (page 66103) 0 92 (-10632) := join (a:=0) (n:=32) (m:=60) (z:=13966) (w:=(-24598)) p66103x0_1 p66103x1_3
private theorem r66103 : Mixed 66103 66104 := rect_one (certify (K:=160) (blocks:=92) (s:=(-727)) (t:=(-10632)) (by decide +kernel) s66103x0_1 p66103x0_3 (by decide +kernel))
private theorem g66103 : Mixed 66104 66107 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s66107x0_1 : Sum (candidate 66107) 1 160 (-753) := checked (by decide +kernel)
private theorem p66107x0_1 : Sum (page 66107) 0 32 13988 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66107x1_2 : Sum (page 66107) 32 32 (-11242) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66107x2_3 : Sum (page 66107) 64 28 (-13352) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66107x1_3 : Sum (page 66107) 32 60 (-24594) := join (a:=32) (n:=32) (m:=28) (z:=(-11242)) (w:=(-13352)) p66107x1_2 p66107x2_3
private theorem p66107x0_3 : Sum (page 66107) 0 92 (-10606) := join (a:=0) (n:=32) (m:=60) (z:=13988) (w:=(-24594)) p66107x0_1 p66107x1_3
private theorem r66107 : Mixed 66107 66108 := rect_one (certify (K:=160) (blocks:=92) (s:=(-753)) (t:=(-10606)) (by decide +kernel) s66107x0_1 p66107x0_3 (by decide +kernel))
private theorem g66107 : Mixed 66108 66109 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s66109x0_1 : Sum (candidate 66109) 1 160 (-736) := checked (by decide +kernel)
private theorem p66109x0_1 : Sum (page 66109) 0 32 13983 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66109x1_2 : Sum (page 66109) 32 32 (-11244) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66109x2_3 : Sum (page 66109) 64 28 (-13362) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66109x1_3 : Sum (page 66109) 32 60 (-24606) := join (a:=32) (n:=32) (m:=28) (z:=(-11244)) (w:=(-13362)) p66109x1_2 p66109x2_3
private theorem p66109x0_3 : Sum (page 66109) 0 92 (-10623) := join (a:=0) (n:=32) (m:=60) (z:=13983) (w:=(-24606)) p66109x0_1 p66109x1_3
private theorem r66109 : Mixed 66109 66110 := rect_one (certify (K:=160) (blocks:=92) (s:=(-736)) (t:=(-10623)) (by decide +kernel) s66109x0_1 p66109x0_3 (by decide +kernel))
private theorem g66109 : Mixed 66110 66137 := from_sparse (skip_interval (n:=27) (w:=0x200602148101a0201840b2023e8103602058204a02018100a02089000602) (by decide +kernel))
private theorem s66137x0_1 : Sum (candidate 66137) 1 160 (-685) := checked (by decide +kernel)
private theorem p66137x0_1 : Sum (page 66137) 0 32 13872 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66137x1_2 : Sum (page 66137) 32 32 (-11218) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66137x2_3 : Sum (page 66137) 64 28 (-13328) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66137x1_3 : Sum (page 66137) 32 60 (-24546) := join (a:=32) (n:=32) (m:=28) (z:=(-11218)) (w:=(-13328)) p66137x1_2 p66137x2_3
private theorem p66137x0_3 : Sum (page 66137) 0 92 (-10674) := join (a:=0) (n:=32) (m:=60) (z:=13872) (w:=(-24546)) p66137x0_1 p66137x1_3
private theorem r66137 : Mixed 66137 66138 := rect_one (certify (K:=160) (blocks:=92) (s:=(-685)) (t:=(-10674)) (by decide +kernel) s66137x0_1 p66137x0_3 (by decide +kernel))
private theorem g66137 : Mixed 66138 66161 := from_sparse (skip_interval (n:=23) (w:=0x401202038100a0201820a6020e8100602028800e02048102602) (by decide +kernel))
private theorem s66161x0_1 : Sum (candidate 66161) 1 160 (-736) := checked (by decide +kernel)
private theorem p66161x0_1 : Sum (page 66161) 0 32 13907 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66161x1_2 : Sum (page 66161) 32 32 (-11224) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66161x2_3 : Sum (page 66161) 64 28 (-13306) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66161x1_3 : Sum (page 66161) 32 60 (-24530) := join (a:=32) (n:=32) (m:=28) (z:=(-11224)) (w:=(-13306)) p66161x1_2 p66161x2_3
private theorem p66161x0_3 : Sum (page 66161) 0 92 (-10623) := join (a:=0) (n:=32) (m:=60) (z:=13907) (w:=(-24530)) p66161x0_1 p66161x1_3
private theorem r66161 : Mixed 66161 66162 := rect_one (certify (K:=160) (blocks:=92) (s:=(-736)) (t:=(-10623)) (by decide +kernel) s66161x0_1 p66161x0_3 (by decide +kernel))
private theorem g66161 : Mixed 66162 66169 := from_sparse (skip_interval (n:=7) (w:=0x20fe0201810da02) (by decide +kernel))
private theorem s66169x0_1 : Sum (candidate 66169) 1 160 (-740) := checked (by decide +kernel)
private theorem p66169x0_1 : Sum (page 66169) 0 32 13902 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66169x1_2 : Sum (page 66169) 32 32 (-11198) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66169x2_3 : Sum (page 66169) 64 28 (-13323) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66169x1_3 : Sum (page 66169) 32 60 (-24521) := join (a:=32) (n:=32) (m:=28) (z:=(-11198)) (w:=(-13323)) p66169x1_2 p66169x2_3
private theorem p66169x0_3 : Sum (page 66169) 0 92 (-10619) := join (a:=0) (n:=32) (m:=60) (z:=13902) (w:=(-24521)) p66169x0_1 p66169x1_3
private theorem r66169 : Mixed 66169 66170 := rect_one (certify (K:=160) (blocks:=92) (s:=(-740)) (t:=(-10619)) (by decide +kernel) s66169x0_1 p66169x0_3 (by decide +kernel))
private theorem g66169 : Mixed 66170 66173 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s66173x0_1 : Sum (candidate 66173) 1 160 (-770) := checked (by decide +kernel)
private theorem p66173x0_1 : Sum (page 66173) 0 32 13947 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66173x1_2 : Sum (page 66173) 32 32 (-11198) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66173x2_3 : Sum (page 66173) 64 28 (-13338) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66173x1_3 : Sum (page 66173) 32 60 (-24536) := join (a:=32) (n:=32) (m:=28) (z:=(-11198)) (w:=(-13338)) p66173x1_2 p66173x2_3
private theorem p66173x0_3 : Sum (page 66173) 0 92 (-10589) := join (a:=0) (n:=32) (m:=60) (z:=13947) (w:=(-24536)) p66173x0_1 p66173x1_3
private theorem r66173 : Mixed 66173 66174 := rect_one (certify (K:=160) (blocks:=92) (s:=(-770)) (t:=(-10589)) (by decide +kernel) s66173x0_1 p66173x0_3 (by decide +kernel))
private theorem g66173 : Mixed 66174 66179 := from_sparse (skip_interval (n:=5) (w:=0x228a003202) (by decide +kernel))
private theorem s66179x0_1 : Sum (candidate 66179) 1 160 (-726) := checked (by decide +kernel)
private theorem p66179x0_1 : Sum (page 66179) 0 32 13895 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66179x1_2 : Sum (page 66179) 32 32 (-11187) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66179x2_3 : Sum (page 66179) 64 28 (-13341) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66179x1_3 : Sum (page 66179) 32 60 (-24528) := join (a:=32) (n:=32) (m:=28) (z:=(-11187)) (w:=(-13341)) p66179x1_2 p66179x2_3
private theorem p66179x0_3 : Sum (page 66179) 0 92 (-10633) := join (a:=0) (n:=32) (m:=60) (z:=13895) (w:=(-24528)) p66179x0_1 p66179x1_3
private theorem r66179 : Mixed 66179 66180 := rect_one (certify (K:=160) (blocks:=92) (s:=(-726)) (t:=(-10633)) (by decide +kernel) s66179x0_1 p66179x0_3 (by decide +kernel))
private theorem g66179 : Mixed 66180 66191 := from_sparse (skip_interval (n:=11) (w:=0x806043c8080a0801809ca04) (by decide +kernel))
private theorem s66191x0_1 : Sum (candidate 66191) 1 160 (-724) := checked (by decide +kernel)
private theorem p66191x0_1 : Sum (page 66191) 0 32 13927 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66191x1_2 : Sum (page 66191) 32 32 (-11252) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66191x2_3 : Sum (page 66191) 64 28 (-13310) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66191x1_3 : Sum (page 66191) 32 60 (-24562) := join (a:=32) (n:=32) (m:=28) (z:=(-11252)) (w:=(-13310)) p66191x1_2 p66191x2_3
private theorem p66191x0_3 : Sum (page 66191) 0 92 (-10635) := join (a:=0) (n:=32) (m:=60) (z:=13927) (w:=(-24562)) p66191x0_1 p66191x1_3
private theorem r66191 : Mixed 66191 66192 := rect_one (certify (K:=160) (blocks:=92) (s:=(-724)) (t:=(-10635)) (by decide +kernel) s66191x0_1 p66191x0_3 (by decide +kernel))
private theorem g66191 : Mixed 66192 66221 := from_sparse (skip_interval (n:=29) (w:=0x4018082e08028081204248081620018080a04778080608608086a04048084a10) (by decide +kernel))
private theorem s66221x0_1 : Sum (candidate 66221) 1 160 (-790) := checked (by decide +kernel)
private theorem p66221x0_1 : Sum (page 66221) 0 32 13963 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66221x1_2 : Sum (page 66221) 32 32 (-11215) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66221x2_3 : Sum (page 66221) 64 28 (-13317) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66221x1_3 : Sum (page 66221) 32 60 (-24532) := join (a:=32) (n:=32) (m:=28) (z:=(-11215)) (w:=(-13317)) p66221x1_2 p66221x2_3
private theorem p66221x0_3 : Sum (page 66221) 0 92 (-10569) := join (a:=0) (n:=32) (m:=60) (z:=13963) (w:=(-24532)) p66221x0_1 p66221x1_3
private theorem r66221 : Mixed 66221 66222 := rect_one (certify (K:=160) (blocks:=92) (s:=(-790)) (t:=(-10569)) (by decide +kernel) s66221x0_1 p66221x0_3 (by decide +kernel))
private theorem g66221 : Mixed 66222 66239 := from_sparse (skip_interval (n:=17) (w:=0x2018100a02358203602338100e02018405e02) (by decide +kernel))
private theorem s66239x0_1 : Sum (candidate 66239) 1 160 (-708) := checked (by decide +kernel)
private theorem p66239x0_1 : Sum (page 66239) 0 32 13844 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66239x1_2 : Sum (page 66239) 32 32 (-11184) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66239x2_3 : Sum (page 66239) 64 28 (-13311) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66239x1_3 : Sum (page 66239) 32 60 (-24495) := join (a:=32) (n:=32) (m:=28) (z:=(-11184)) (w:=(-13311)) p66239x1_2 p66239x2_3
private theorem p66239x0_3 : Sum (page 66239) 0 92 (-10651) := join (a:=0) (n:=32) (m:=60) (z:=13844) (w:=(-24495)) p66239x0_1 p66239x1_3
private theorem r66239 : Mixed 66239 66240 := rect_one (certify (K:=160) (blocks:=92) (s:=(-708)) (t:=(-10651)) (by decide +kernel) s66239x0_1 p66239x0_3 (by decide +kernel))
private theorem g66239 : Mixed 66240 66271 := from_sparse (skip_interval (n:=31) (w:=0x80e04048080a080b80806045680876100180816043080812080f8080a04018080e40) (by decide +kernel))
private theorem s66271x0_1 : Sum (candidate 66271) 1 160 (-717) := checked (by decide +kernel)
private theorem p66271x0_1 : Sum (page 66271) 0 32 13934 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66271x1_2 : Sum (page 66271) 32 32 (-11267) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66271x2_3 : Sum (page 66271) 64 28 (-13309) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66271x1_3 : Sum (page 66271) 32 60 (-24576) := join (a:=32) (n:=32) (m:=28) (z:=(-11267)) (w:=(-13309)) p66271x1_2 p66271x2_3
private theorem p66271x0_3 : Sum (page 66271) 0 92 (-10642) := join (a:=0) (n:=32) (m:=60) (z:=13934) (w:=(-24576)) p66271x0_1 p66271x1_3
private theorem r66271 : Mixed 66271 66272 := rect_one (certify (K:=160) (blocks:=92) (s:=(-717)) (t:=(-10642)) (by decide +kernel) s66271x0_1 p66271x0_3 (by decide +kernel))
private theorem g66271 : Mixed 66272 66293 := from_sparse (skip_interval (n:=21) (w:=0x4018092e10068083604038089e08018097e040c8080620) (by decide +kernel))
private theorem s66293x0_1 : Sum (candidate 66293) 1 160 (-695) := checked (by decide +kernel)
private theorem p66293x0_1 : Sum (page 66293) 0 32 13845 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66293x1_2 : Sum (page 66293) 32 32 (-11231) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66293x2_3 : Sum (page 66293) 64 28 (-13278) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66293x1_3 : Sum (page 66293) 32 60 (-24509) := join (a:=32) (n:=32) (m:=28) (z:=(-11231)) (w:=(-13278)) p66293x1_2 p66293x2_3
private theorem p66293x0_3 : Sum (page 66293) 0 92 (-10664) := join (a:=0) (n:=32) (m:=60) (z:=13845) (w:=(-24509)) p66293x0_1 p66293x1_3
private theorem r66293 : Mixed 66293 66294 := rect_one (certify (K:=160) (blocks:=92) (s:=(-695)) (t:=(-10664)) (by decide +kernel) s66293x0_1 p66293x0_3 (by decide +kernel))
private theorem g66293 : Mixed 66294 66301 := from_sparse (skip_interval (n:=7) (w:=0x114e02018200a02) (by decide +kernel))
private theorem s66301x0_1 : Sum (candidate 66301) 1 160 (-709) := checked (by decide +kernel)
private theorem p66301x0_1 : Sum (page 66301) 0 32 13851 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66301x1_2 : Sum (page 66301) 32 32 (-11229) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66301x2_3 : Sum (page 66301) 64 28 (-13272) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66301x1_3 : Sum (page 66301) 32 60 (-24501) := join (a:=32) (n:=32) (m:=28) (z:=(-11229)) (w:=(-13272)) p66301x1_2 p66301x2_3
private theorem p66301x0_3 : Sum (page 66301) 0 92 (-10650) := join (a:=0) (n:=32) (m:=60) (z:=13851) (w:=(-24501)) p66301x0_1 p66301x1_3
private theorem r66301 : Mixed 66301 66302 := rect_one (certify (K:=160) (blocks:=92) (s:=(-709)) (t:=(-10650)) (by decide +kernel) s66301x0_1 p66301x0_3 (by decide +kernel))
private theorem g66301 : Mixed 66302 66337 := from_sparse (skip_interval (n:=35) (w:=0x800a0201810e2020982006020c8103a02048401602088100602068200e02018107a0202c001202) (by decide +kernel))
private theorem s66337x0_1 : Sum (candidate 66337) 1 161 (-834) := checked (by decide +kernel)
private theorem p66337x0_1 : Sum (page 66337) 0 32 13831 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66337x1_2 : Sum (page 66337) 32 32 (-11135) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66337x2_3 : Sum (page 66337) 64 27 (-10233) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66337x1_3 : Sum (page 66337) 32 59 (-21368) := join (a:=32) (n:=32) (m:=27) (z:=(-11135)) (w:=(-10233)) p66337x1_2 p66337x2_3
private theorem p66337x0_3 : Sum (page 66337) 0 91 (-7537) := join (a:=0) (n:=32) (m:=59) (z:=13831) (w:=(-21368)) p66337x0_1 p66337x1_3
private theorem r66337 : Mixed 66337 66338 := rect_one (certify (K:=161) (blocks:=91) (s:=(-834)) (t:=(-7537)) (by decide +kernel) s66337x0_1 p66337x0_3 (by decide +kernel))
private theorem g66337 : Mixed 66338 66343 := from_sparse (skip_interval (n:=5) (w:=0x205810b602) (by decide +kernel))
private theorem s66343x0_1 : Sum (candidate 66343) 1 161 (-885) := checked (by decide +kernel)
private theorem p66343x0_1 : Sum (page 66343) 0 32 13870 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66343x1_2 : Sum (page 66343) 32 32 (-11146) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66343x2_3 : Sum (page 66343) 64 27 (-10210) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66343x1_3 : Sum (page 66343) 32 59 (-21356) := join (a:=32) (n:=32) (m:=27) (z:=(-11146)) (w:=(-10210)) p66343x1_2 p66343x2_3
private theorem p66343x0_3 : Sum (page 66343) 0 91 (-7486) := join (a:=0) (n:=32) (m:=59) (z:=13870) (w:=(-21356)) p66343x0_1 p66343x1_3
private theorem r66343 : Mixed 66343 66344 := rect_one (certify (K:=161) (blocks:=91) (s:=(-885)) (t:=(-7486)) (by decide +kernel) s66343x0_1 p66343x0_3 (by decide +kernel))
private theorem g66343 : Mixed 66344 66347 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s66347x0_1 : Sum (candidate 66347) 1 161 (-885) := checked (by decide +kernel)
private theorem p66347x0_1 : Sum (page 66347) 0 32 13880 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66347x1_2 : Sum (page 66347) 32 32 (-11146) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66347x2_3 : Sum (page 66347) 64 27 (-10220) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66347x1_3 : Sum (page 66347) 32 59 (-21366) := join (a:=32) (n:=32) (m:=27) (z:=(-11146)) (w:=(-10220)) p66347x1_2 p66347x2_3
private theorem p66347x0_3 : Sum (page 66347) 0 91 (-7486) := join (a:=0) (n:=32) (m:=59) (z:=13880) (w:=(-21366)) p66347x0_1 p66347x1_3
private theorem r66347 : Mixed 66347 66348 := rect_one (certify (K:=161) (blocks:=91) (s:=(-885)) (t:=(-7486)) (by decide +kernel) s66347x0_1 p66347x0_3 (by decide +kernel))
private theorem g66347 : Mixed 66348 66359 := from_sparse (skip_interval (n:=11) (w:=0x81204028080e10018085604) (by decide +kernel))
private theorem s66359x0_1 : Sum (candidate 66359) 1 161 (-823) := checked (by decide +kernel)
private theorem p66359x0_1 : Sum (page 66359) 0 32 13875 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66359x1_2 : Sum (page 66359) 32 32 (-11184) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66359x2_3 : Sum (page 66359) 64 27 (-10239) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66359x1_3 : Sum (page 66359) 32 59 (-21423) := join (a:=32) (n:=32) (m:=27) (z:=(-11184)) (w:=(-10239)) p66359x1_2 p66359x2_3
private theorem p66359x0_3 : Sum (page 66359) 0 91 (-7548) := join (a:=0) (n:=32) (m:=59) (z:=13875) (w:=(-21423)) p66359x0_1 p66359x1_3
private theorem r66359 : Mixed 66359 66360 := rect_one (certify (K:=161) (blocks:=91) (s:=(-823)) (t:=(-7548)) (by decide +kernel) s66359x0_1 p66359x0_3 (by decide +kernel))
private theorem g66359 : Mixed 66360 66361 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s66361x0_1 : Sum (candidate 66361) 1 161 (-843) := checked (by decide +kernel)
private theorem p66361x0_1 : Sum (page 66361) 0 32 13863 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66361x1_2 : Sum (page 66361) 32 32 (-11153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66361x2_3 : Sum (page 66361) 64 27 (-10238) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66361x1_3 : Sum (page 66361) 32 59 (-21391) := join (a:=32) (n:=32) (m:=27) (z:=(-11153)) (w:=(-10238)) p66361x1_2 p66361x2_3
private theorem p66361x0_3 : Sum (page 66361) 0 91 (-7528) := join (a:=0) (n:=32) (m:=59) (z:=13863) (w:=(-21391)) p66361x0_1 p66361x1_3
private theorem r66361 : Mixed 66361 66362 := rect_one (certify (K:=161) (blocks:=91) (s:=(-843)) (t:=(-7528)) (by decide +kernel) s66361x0_1 p66361x0_3 (by decide +kernel))
private theorem g66361 : Mixed 66362 66373 := from_sparse (skip_interval (n:=11) (w:=0x103e02019000e02028100602) (by decide +kernel))
private theorem s66373x0_1 : Sum (candidate 66373) 1 161 (-785) := checked (by decide +kernel)
private theorem p66373x0_1 : Sum (page 66373) 0 32 13884 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66373x1_2 : Sum (page 66373) 32 32 (-11196) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66373x2_3 : Sum (page 66373) 64 27 (-10274) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66373x1_3 : Sum (page 66373) 32 59 (-21470) := join (a:=32) (n:=32) (m:=27) (z:=(-11196)) (w:=(-10274)) p66373x1_2 p66373x2_3
private theorem p66373x0_3 : Sum (page 66373) 0 91 (-7586) := join (a:=0) (n:=32) (m:=59) (z:=13884) (w:=(-21470)) p66373x0_1 p66373x1_3
private theorem r66373 : Mixed 66373 66374 := rect_one (certify (K:=161) (blocks:=91) (s:=(-785)) (t:=(-7586)) (by decide +kernel) s66373x0_1 p66373x0_3 (by decide +kernel))
private theorem g66373 : Mixed 66374 66377 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s66377x0_1 : Sum (candidate 66377) 1 161 (-818) := checked (by decide +kernel)
private theorem p66377x0_1 : Sum (page 66377) 0 32 13931 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66377x1_2 : Sum (page 66377) 32 32 (-11188) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66377x2_3 : Sum (page 66377) 64 27 (-10296) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66377x1_3 : Sum (page 66377) 32 59 (-21484) := join (a:=32) (n:=32) (m:=27) (z:=(-11188)) (w:=(-10296)) p66377x1_2 p66377x2_3
private theorem p66377x0_3 : Sum (page 66377) 0 91 (-7553) := join (a:=0) (n:=32) (m:=59) (z:=13931) (w:=(-21484)) p66377x0_1 p66377x1_3
private theorem r66377 : Mixed 66377 66378 := rect_one (certify (K:=161) (blocks:=91) (s:=(-818)) (t:=(-7553)) (by decide +kernel) s66377x0_1 p66377x0_3 (by decide +kernel))
private theorem g66377 : Mixed 66378 66383 := from_sparse (skip_interval (n:=5) (w:=0x2018105202) (by decide +kernel))
private theorem s66383x0_1 : Sum (candidate 66383) 1 161 (-802) := checked (by decide +kernel)
private theorem p66383x0_1 : Sum (page 66383) 0 32 13894 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66383x1_2 : Sum (page 66383) 32 32 (-11181) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66383x2_3 : Sum (page 66383) 64 27 (-10282) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66383x1_3 : Sum (page 66383) 32 59 (-21463) := join (a:=32) (n:=32) (m:=27) (z:=(-11181)) (w:=(-10282)) p66383x1_2 p66383x2_3
private theorem p66383x0_3 : Sum (page 66383) 0 91 (-7569) := join (a:=0) (n:=32) (m:=59) (z:=13894) (w:=(-21463)) p66383x0_1 p66383x1_3
private theorem r66383 : Mixed 66383 66384 := rect_one (certify (K:=161) (blocks:=91) (s:=(-802)) (t:=(-7569)) (by decide +kernel) s66383x0_1 p66383x0_3 (by decide +kernel))
private theorem g66383 : Mixed 66384 66403 := from_sparse (skip_interval (n:=19) (w:=0x82e20018088604028083608068098a04018080a10) (by decide +kernel))
private theorem s66403x0_1 : Sum (candidate 66403) 1 161 (-792) := checked (by decide +kernel)
private theorem p66403x0_1 : Sum (page 66403) 0 32 13859 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66403x1_2 : Sum (page 66403) 32 32 (-11153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66403x2_3 : Sum (page 66403) 64 27 (-10285) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66403x1_3 : Sum (page 66403) 32 59 (-21438) := join (a:=32) (n:=32) (m:=27) (z:=(-11153)) (w:=(-10285)) p66403x1_2 p66403x2_3
private theorem p66403x0_3 : Sum (page 66403) 0 91 (-7579) := join (a:=0) (n:=32) (m:=59) (z:=13859) (w:=(-21438)) p66403x0_1 p66403x1_3
private theorem r66403 : Mixed 66403 66404 := rect_one (certify (K:=161) (blocks:=91) (s:=(-792)) (t:=(-7579)) (by decide +kernel) s66403x0_1 p66403x0_3 (by decide +kernel))
private theorem g66403 : Mixed 66404 66413 := from_sparse (skip_interval (n:=9) (w:=0x4048080e08058080604) (by decide +kernel))
private theorem s66413x0_1 : Sum (candidate 66413) 1 161 (-778) := checked (by decide +kernel)
private theorem p66413x0_1 : Sum (page 66413) 0 32 13858 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66413x1_2 : Sum (page 66413) 32 32 (-11192) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66413x2_3 : Sum (page 66413) 64 27 (-10259) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66413x1_3 : Sum (page 66413) 32 59 (-21451) := join (a:=32) (n:=32) (m:=27) (z:=(-11192)) (w:=(-10259)) p66413x1_2 p66413x2_3
private theorem p66413x0_3 : Sum (page 66413) 0 91 (-7593) := join (a:=0) (n:=32) (m:=59) (z:=13858) (w:=(-21451)) p66413x0_1 p66413x1_3
private theorem r66413 : Mixed 66413 66414 := rect_one (certify (K:=161) (blocks:=91) (s:=(-778)) (t:=(-7593)) (by decide +kernel) s66413x0_1 p66413x0_3 (by decide +kernel))
private theorem g66413 : Mixed 66414 66431 := from_sparse (skip_interval (n:=17) (w:=0x2048116a020c82006023f8102202018400a02) (by decide +kernel))
private theorem s66431x0_1 : Sum (candidate 66431) 1 161 (-765) := checked (by decide +kernel)
private theorem p66431x0_1 : Sum (page 66431) 0 32 13825 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66431x1_2 : Sum (page 66431) 32 32 (-11156) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66431x2_3 : Sum (page 66431) 64 27 (-10275) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66431x1_3 : Sum (page 66431) 32 59 (-21431) := join (a:=32) (n:=32) (m:=27) (z:=(-11156)) (w:=(-10275)) p66431x1_2 p66431x2_3
private theorem p66431x0_3 : Sum (page 66431) 0 91 (-7606) := join (a:=0) (n:=32) (m:=59) (z:=13825) (w:=(-21431)) p66431x0_1 p66431x1_3
private theorem r66431 : Mixed 66431 66432 := rect_one (certify (K:=161) (blocks:=91) (s:=(-765)) (t:=(-7606)) (by decide +kernel) s66431x0_1 p66431x0_3 (by decide +kernel))
private theorem g66431 : Mixed 66432 66449 := from_sparse (skip_interval (n:=17) (w:=0x100d8080a04068080608278080e04018083e80) (by decide +kernel))
private theorem s66449x0_1 : Sum (candidate 66449) 1 161 (-794) := checked (by decide +kernel)
private theorem p66449x0_1 : Sum (page 66449) 0 32 13859 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66449x1_2 : Sum (page 66449) 32 32 (-11173) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66449x2_3 : Sum (page 66449) 64 27 (-10263) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66449x1_3 : Sum (page 66449) 32 59 (-21436) := join (a:=32) (n:=32) (m:=27) (z:=(-11173)) (w:=(-10263)) p66449x1_2 p66449x2_3
private theorem p66449x0_3 : Sum (page 66449) 0 91 (-7577) := join (a:=0) (n:=32) (m:=59) (z:=13859) (w:=(-21436)) p66449x0_1 p66449x1_3
private theorem r66449 : Mixed 66449 66450 := rect_one (certify (K:=161) (blocks:=91) (s:=(-794)) (t:=(-7577)) (by decide +kernel) s66449x0_1 p66449x0_3 (by decide +kernel))
private theorem g66449 : Mixed 66450 66457 := from_sparse (skip_interval (n:=7) (w:=0x200a02018100e02) (by decide +kernel))
private theorem s66457x0_1 : Sum (candidate 66457) 1 161 (-799) := checked (by decide +kernel)
private theorem p66457x0_1 : Sum (page 66457) 0 32 13826 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66457x1_2 : Sum (page 66457) 32 32 (-11163) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66457x2_3 : Sum (page 66457) 64 27 (-10235) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66457x1_3 : Sum (page 66457) 32 59 (-21398) := join (a:=32) (n:=32) (m:=27) (z:=(-11163)) (w:=(-10235)) p66457x1_2 p66457x2_3
private theorem p66457x0_3 : Sum (page 66457) 0 91 (-7572) := join (a:=0) (n:=32) (m:=59) (z:=13826) (w:=(-21398)) p66457x0_1 p66457x1_3
private theorem r66457 : Mixed 66457 66458 := rect_one (certify (K:=161) (blocks:=91) (s:=(-799)) (t:=(-7572)) (by decide +kernel) s66457x0_1 p66457x0_3 (by decide +kernel))
private theorem g66457 : Mixed 66458 66463 := from_sparse (skip_interval (n:=5) (w:=0x2148100602) (by decide +kernel))
private theorem h0_1 : Mixed 65867 65868 := r65867
private theorem h1_2 : Mixed 65868 65881 := g65867
private theorem h2_3 : Mixed 65881 65882 := r65881
private theorem h1_3 : Mixed 65868 65882 := mixed_join (b:=65881) h1_2 h2_3
private theorem h0_3 : Mixed 65867 65882 := mixed_join (b:=65868) h0_1 h1_3
private theorem h3_4 : Mixed 65882 65899 := g65881
private theorem h4_5 : Mixed 65899 65900 := r65899
private theorem h5_6 : Mixed 65900 65921 := g65899
private theorem h4_6 : Mixed 65899 65921 := mixed_join (b:=65900) h4_5 h5_6
private theorem h3_6 : Mixed 65882 65921 := mixed_join (b:=65899) h3_4 h4_6
private theorem h0_6 : Mixed 65867 65921 := mixed_join (b:=65882) h0_3 h3_6
private theorem h6_7 : Mixed 65921 65922 := r65921
private theorem h7_8 : Mixed 65922 65927 := g65921
private theorem h8_9 : Mixed 65927 65928 := r65927
private theorem h7_9 : Mixed 65922 65928 := mixed_join (b:=65927) h7_8 h8_9
private theorem h6_9 : Mixed 65921 65928 := mixed_join (b:=65922) h6_7 h7_9
private theorem h9_10 : Mixed 65928 65929 := g65927
private theorem h10_11 : Mixed 65929 65930 := r65929
private theorem h11_12 : Mixed 65930 65951 := g65929
private theorem h10_12 : Mixed 65929 65951 := mixed_join (b:=65930) h10_11 h11_12
private theorem h9_12 : Mixed 65928 65951 := mixed_join (b:=65929) h9_10 h10_12
private theorem h6_12 : Mixed 65921 65951 := mixed_join (b:=65928) h6_9 h9_12
private theorem h0_12 : Mixed 65867 65951 := mixed_join (b:=65921) h0_6 h6_12
private theorem h12_13 : Mixed 65951 65952 := r65951
private theorem h13_14 : Mixed 65952 65957 := g65951
private theorem h14_15 : Mixed 65957 65958 := r65957
private theorem h13_15 : Mixed 65952 65958 := mixed_join (b:=65957) h13_14 h14_15
private theorem h12_15 : Mixed 65951 65958 := mixed_join (b:=65952) h12_13 h13_15
private theorem h15_16 : Mixed 65958 65963 := g65957
private theorem h16_17 : Mixed 65963 65964 := r65963
private theorem h17_18 : Mixed 65964 65981 := g65963
private theorem h16_18 : Mixed 65963 65981 := mixed_join (b:=65964) h16_17 h17_18
private theorem h15_18 : Mixed 65958 65981 := mixed_join (b:=65963) h15_16 h16_18
private theorem h12_18 : Mixed 65951 65981 := mixed_join (b:=65958) h12_15 h15_18
private theorem h18_19 : Mixed 65981 65982 := r65981
private theorem h19_20 : Mixed 65982 65983 := g65981
private theorem h20_21 : Mixed 65983 65984 := r65983
private theorem h19_21 : Mixed 65982 65984 := mixed_join (b:=65983) h19_20 h20_21
private theorem h18_21 : Mixed 65981 65984 := mixed_join (b:=65982) h18_19 h19_21
private theorem h21_22 : Mixed 65984 65993 := g65983
private theorem h22_23 : Mixed 65993 65994 := r65993
private theorem h23_24 : Mixed 65994 66029 := g65993
private theorem h22_24 : Mixed 65993 66029 := mixed_join (b:=65994) h22_23 h23_24
private theorem h21_24 : Mixed 65984 66029 := mixed_join (b:=65993) h21_22 h22_24
private theorem h18_24 : Mixed 65981 66029 := mixed_join (b:=65984) h18_21 h21_24
private theorem h12_24 : Mixed 65951 66029 := mixed_join (b:=65981) h12_18 h18_24
private theorem h0_24 : Mixed 65867 66029 := mixed_join (b:=65951) h0_12 h12_24
private theorem h24_25 : Mixed 66029 66030 := r66029
private theorem h25_26 : Mixed 66030 66037 := g66029
private theorem h26_27 : Mixed 66037 66038 := r66037
private theorem h25_27 : Mixed 66030 66038 := mixed_join (b:=66037) h25_26 h26_27
private theorem h24_27 : Mixed 66029 66038 := mixed_join (b:=66030) h24_25 h25_27
private theorem h27_28 : Mixed 66038 66041 := g66037
private theorem h28_29 : Mixed 66041 66042 := r66041
private theorem h29_30 : Mixed 66042 66047 := g66041
private theorem h28_30 : Mixed 66041 66047 := mixed_join (b:=66042) h28_29 h29_30
private theorem h27_30 : Mixed 66038 66047 := mixed_join (b:=66041) h27_28 h28_30
private theorem h24_30 : Mixed 66029 66047 := mixed_join (b:=66038) h24_27 h27_30
private theorem h30_31 : Mixed 66047 66048 := r66047
private theorem h31_32 : Mixed 66048 66049 := g66047
private theorem h32_33 : Mixed 66049 66050 := r66049
private theorem h31_33 : Mixed 66048 66050 := mixed_join (b:=66049) h31_32 h32_33
private theorem h30_33 : Mixed 66047 66050 := mixed_join (b:=66048) h30_31 h31_33
private theorem h33_34 : Mixed 66050 66067 := g66049
private theorem h34_35 : Mixed 66067 66068 := r66067
private theorem h35_36 : Mixed 66068 66071 := g66067
private theorem h34_36 : Mixed 66067 66071 := mixed_join (b:=66068) h34_35 h35_36
private theorem h33_36 : Mixed 66050 66071 := mixed_join (b:=66067) h33_34 h34_36
private theorem h30_36 : Mixed 66047 66071 := mixed_join (b:=66050) h30_33 h33_36
private theorem h24_36 : Mixed 66029 66071 := mixed_join (b:=66047) h24_30 h30_36
private theorem h36_37 : Mixed 66071 66072 := r66071
private theorem h37_38 : Mixed 66072 66083 := g66071
private theorem h38_39 : Mixed 66083 66084 := r66083
private theorem h37_39 : Mixed 66072 66084 := mixed_join (b:=66083) h37_38 h38_39
private theorem h36_39 : Mixed 66071 66084 := mixed_join (b:=66072) h36_37 h37_39
private theorem h39_40 : Mixed 66084 66089 := g66083
private theorem h40_41 : Mixed 66089 66090 := r66089
private theorem h41_42 : Mixed 66090 66103 := g66089
private theorem h40_42 : Mixed 66089 66103 := mixed_join (b:=66090) h40_41 h41_42
private theorem h39_42 : Mixed 66084 66103 := mixed_join (b:=66089) h39_40 h40_42
private theorem h36_42 : Mixed 66071 66103 := mixed_join (b:=66084) h36_39 h39_42
private theorem h42_43 : Mixed 66103 66104 := r66103
private theorem h43_44 : Mixed 66104 66107 := g66103
private theorem h44_45 : Mixed 66107 66108 := r66107
private theorem h43_45 : Mixed 66104 66108 := mixed_join (b:=66107) h43_44 h44_45
private theorem h42_45 : Mixed 66103 66108 := mixed_join (b:=66104) h42_43 h43_45
private theorem h45_46 : Mixed 66108 66109 := g66107
private theorem h46_47 : Mixed 66109 66110 := r66109
private theorem h47_48 : Mixed 66110 66137 := g66109
private theorem h46_48 : Mixed 66109 66137 := mixed_join (b:=66110) h46_47 h47_48
private theorem h45_48 : Mixed 66108 66137 := mixed_join (b:=66109) h45_46 h46_48
private theorem h42_48 : Mixed 66103 66137 := mixed_join (b:=66108) h42_45 h45_48
private theorem h36_48 : Mixed 66071 66137 := mixed_join (b:=66103) h36_42 h42_48
private theorem h24_48 : Mixed 66029 66137 := mixed_join (b:=66071) h24_36 h36_48
private theorem h0_48 : Mixed 65867 66137 := mixed_join (b:=66029) h0_24 h24_48
private theorem h48_49 : Mixed 66137 66138 := r66137
private theorem h49_50 : Mixed 66138 66161 := g66137
private theorem h50_51 : Mixed 66161 66162 := r66161
private theorem h49_51 : Mixed 66138 66162 := mixed_join (b:=66161) h49_50 h50_51
private theorem h48_51 : Mixed 66137 66162 := mixed_join (b:=66138) h48_49 h49_51
private theorem h51_52 : Mixed 66162 66169 := g66161
private theorem h52_53 : Mixed 66169 66170 := r66169
private theorem h53_54 : Mixed 66170 66173 := g66169
private theorem h52_54 : Mixed 66169 66173 := mixed_join (b:=66170) h52_53 h53_54
private theorem h51_54 : Mixed 66162 66173 := mixed_join (b:=66169) h51_52 h52_54
private theorem h48_54 : Mixed 66137 66173 := mixed_join (b:=66162) h48_51 h51_54
private theorem h54_55 : Mixed 66173 66174 := r66173
private theorem h55_56 : Mixed 66174 66179 := g66173
private theorem h56_57 : Mixed 66179 66180 := r66179
private theorem h55_57 : Mixed 66174 66180 := mixed_join (b:=66179) h55_56 h56_57
private theorem h54_57 : Mixed 66173 66180 := mixed_join (b:=66174) h54_55 h55_57
private theorem h57_58 : Mixed 66180 66191 := g66179
private theorem h58_59 : Mixed 66191 66192 := r66191
private theorem h59_60 : Mixed 66192 66221 := g66191
private theorem h58_60 : Mixed 66191 66221 := mixed_join (b:=66192) h58_59 h59_60
private theorem h57_60 : Mixed 66180 66221 := mixed_join (b:=66191) h57_58 h58_60
private theorem h54_60 : Mixed 66173 66221 := mixed_join (b:=66180) h54_57 h57_60
private theorem h48_60 : Mixed 66137 66221 := mixed_join (b:=66173) h48_54 h54_60
private theorem h60_61 : Mixed 66221 66222 := r66221
private theorem h61_62 : Mixed 66222 66239 := g66221
private theorem h62_63 : Mixed 66239 66240 := r66239
private theorem h61_63 : Mixed 66222 66240 := mixed_join (b:=66239) h61_62 h62_63
private theorem h60_63 : Mixed 66221 66240 := mixed_join (b:=66222) h60_61 h61_63
private theorem h63_64 : Mixed 66240 66271 := g66239
private theorem h64_65 : Mixed 66271 66272 := r66271
private theorem h65_66 : Mixed 66272 66293 := g66271
private theorem h64_66 : Mixed 66271 66293 := mixed_join (b:=66272) h64_65 h65_66
private theorem h63_66 : Mixed 66240 66293 := mixed_join (b:=66271) h63_64 h64_66
private theorem h60_66 : Mixed 66221 66293 := mixed_join (b:=66240) h60_63 h63_66
private theorem h66_67 : Mixed 66293 66294 := r66293
private theorem h67_68 : Mixed 66294 66301 := g66293
private theorem h68_69 : Mixed 66301 66302 := r66301
private theorem h67_69 : Mixed 66294 66302 := mixed_join (b:=66301) h67_68 h68_69
private theorem h66_69 : Mixed 66293 66302 := mixed_join (b:=66294) h66_67 h67_69
private theorem h69_70 : Mixed 66302 66337 := g66301
private theorem h70_71 : Mixed 66337 66338 := r66337
private theorem h71_72 : Mixed 66338 66343 := g66337
private theorem h70_72 : Mixed 66337 66343 := mixed_join (b:=66338) h70_71 h71_72
private theorem h69_72 : Mixed 66302 66343 := mixed_join (b:=66337) h69_70 h70_72
private theorem h66_72 : Mixed 66293 66343 := mixed_join (b:=66302) h66_69 h69_72
private theorem h60_72 : Mixed 66221 66343 := mixed_join (b:=66293) h60_66 h66_72
private theorem h48_72 : Mixed 66137 66343 := mixed_join (b:=66221) h48_60 h60_72
private theorem h72_73 : Mixed 66343 66344 := r66343
private theorem h73_74 : Mixed 66344 66347 := g66343
private theorem h74_75 : Mixed 66347 66348 := r66347
private theorem h73_75 : Mixed 66344 66348 := mixed_join (b:=66347) h73_74 h74_75
private theorem h72_75 : Mixed 66343 66348 := mixed_join (b:=66344) h72_73 h73_75
private theorem h75_76 : Mixed 66348 66359 := g66347
private theorem h76_77 : Mixed 66359 66360 := r66359
private theorem h77_78 : Mixed 66360 66361 := g66359
private theorem h76_78 : Mixed 66359 66361 := mixed_join (b:=66360) h76_77 h77_78
private theorem h75_78 : Mixed 66348 66361 := mixed_join (b:=66359) h75_76 h76_78
private theorem h72_78 : Mixed 66343 66361 := mixed_join (b:=66348) h72_75 h75_78
private theorem h78_79 : Mixed 66361 66362 := r66361
private theorem h79_80 : Mixed 66362 66373 := g66361
private theorem h80_81 : Mixed 66373 66374 := r66373
private theorem h79_81 : Mixed 66362 66374 := mixed_join (b:=66373) h79_80 h80_81
private theorem h78_81 : Mixed 66361 66374 := mixed_join (b:=66362) h78_79 h79_81
private theorem h81_82 : Mixed 66374 66377 := g66373
private theorem h82_83 : Mixed 66377 66378 := r66377
private theorem h83_84 : Mixed 66378 66383 := g66377
private theorem h82_84 : Mixed 66377 66383 := mixed_join (b:=66378) h82_83 h83_84
private theorem h81_84 : Mixed 66374 66383 := mixed_join (b:=66377) h81_82 h82_84
private theorem h78_84 : Mixed 66361 66383 := mixed_join (b:=66374) h78_81 h81_84
private theorem h72_84 : Mixed 66343 66383 := mixed_join (b:=66361) h72_78 h78_84
private theorem h84_85 : Mixed 66383 66384 := r66383
private theorem h85_86 : Mixed 66384 66403 := g66383
private theorem h86_87 : Mixed 66403 66404 := r66403
private theorem h85_87 : Mixed 66384 66404 := mixed_join (b:=66403) h85_86 h86_87
private theorem h84_87 : Mixed 66383 66404 := mixed_join (b:=66384) h84_85 h85_87
private theorem h87_88 : Mixed 66404 66413 := g66403
private theorem h88_89 : Mixed 66413 66414 := r66413
private theorem h89_90 : Mixed 66414 66431 := g66413
private theorem h88_90 : Mixed 66413 66431 := mixed_join (b:=66414) h88_89 h89_90
private theorem h87_90 : Mixed 66404 66431 := mixed_join (b:=66413) h87_88 h88_90
private theorem h84_90 : Mixed 66383 66431 := mixed_join (b:=66404) h84_87 h87_90
private theorem h90_91 : Mixed 66431 66432 := r66431
private theorem h91_92 : Mixed 66432 66449 := g66431
private theorem h92_93 : Mixed 66449 66450 := r66449
private theorem h91_93 : Mixed 66432 66450 := mixed_join (b:=66449) h91_92 h92_93
private theorem h90_93 : Mixed 66431 66450 := mixed_join (b:=66432) h90_91 h91_93
private theorem h93_94 : Mixed 66450 66457 := g66449
private theorem h94_95 : Mixed 66457 66458 := r66457
private theorem h95_96 : Mixed 66458 66463 := g66457
private theorem h94_96 : Mixed 66457 66463 := mixed_join (b:=66458) h94_95 h95_96
private theorem h93_96 : Mixed 66450 66463 := mixed_join (b:=66457) h93_94 h94_96
private theorem h90_96 : Mixed 66431 66463 := mixed_join (b:=66450) h90_93 h93_96
private theorem h84_96 : Mixed 66383 66463 := mixed_join (b:=66431) h84_90 h90_96
private theorem h72_96 : Mixed 66343 66463 := mixed_join (b:=66383) h72_84 h84_96
private theorem h48_96 : Mixed 66137 66463 := mixed_join (b:=66343) h48_72 h72_96
private theorem h0_96 : Mixed 65867 66463 := mixed_join (b:=66137) h0_48 h48_96
public theorem rows : Mixed 65867 66463 := h0_96
end ButheNumeric.Rect.RectGroup139
