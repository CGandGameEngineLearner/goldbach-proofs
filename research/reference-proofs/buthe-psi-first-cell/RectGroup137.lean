module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup137
private theorem s64891x0_1 : Sum (candidate 64891) 1 163 (-648) := checked (by decide +kernel)
private theorem p64891x0_1 : Sum (page 64891) 0 32 14172 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64891x1_2 : Sum (page 64891) 32 32 (-11448) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64891x2_3 : Sum (page 64891) 64 28 (-13648) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64891x1_3 : Sum (page 64891) 32 60 (-25096) := join (a:=32) (n:=32) (m:=28) (z:=(-11448)) (w:=(-13648)) p64891x1_2 p64891x2_3
private theorem p64891x0_3 : Sum (page 64891) 0 92 (-10924) := join (a:=0) (n:=32) (m:=60) (z:=14172) (w:=(-25096)) p64891x0_1 p64891x1_3
private theorem r64891 : Mixed 64891 64892 := rect_one (certify (K:=163) (blocks:=92) (s:=(-648)) (t:=(-10924)) (by decide +kernel) s64891x0_1 p64891x0_3 (by decide +kernel))
private theorem g64891 : Mixed 64892 64901 := from_sparse (skip_interval (n:=9) (w:=0x4048080e80028080604) (by decide +kernel))
private theorem s64901x0_1 : Sum (candidate 64901) 1 163 (-643) := checked (by decide +kernel)
private theorem p64901x0_1 : Sum (page 64901) 0 32 14167 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64901x1_2 : Sum (page 64901) 32 32 (-11447) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64901x2_3 : Sum (page 64901) 64 28 (-13649) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64901x1_3 : Sum (page 64901) 32 60 (-25096) := join (a:=32) (n:=32) (m:=28) (z:=(-11447)) (w:=(-13649)) p64901x1_2 p64901x2_3
private theorem p64901x0_3 : Sum (page 64901) 0 92 (-10929) := join (a:=0) (n:=32) (m:=60) (z:=14167) (w:=(-25096)) p64901x0_1 p64901x1_3
private theorem r64901 : Mixed 64901 64902 := rect_one (certify (K:=163) (blocks:=92) (s:=(-643)) (t:=(-10929)) (by decide +kernel) s64901x0_1 p64901x0_3 (by decide +kernel))
private theorem g64901 : Mixed 64902 64919 := from_sparse (skip_interval (n:=17) (w:=0x2048100a02458400602068105e02018205202) (by decide +kernel))
private theorem s64919x0_1 : Sum (candidate 64919) 1 163 (-662) := checked (by decide +kernel)
private theorem p64919x0_1 : Sum (page 64919) 0 32 14162 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64919x1_2 : Sum (page 64919) 32 32 (-11468) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64919x2_3 : Sum (page 64919) 64 28 (-13604) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64919x1_3 : Sum (page 64919) 32 60 (-25072) := join (a:=32) (n:=32) (m:=28) (z:=(-11468)) (w:=(-13604)) p64919x1_2 p64919x2_3
private theorem p64919x0_3 : Sum (page 64919) 0 92 (-10910) := join (a:=0) (n:=32) (m:=60) (z:=14162) (w:=(-25072)) p64919x0_1 p64919x1_3
private theorem r64919 : Mixed 64919 64920 := rect_one (certify (K:=163) (blocks:=92) (s:=(-662)) (t:=(-10910)) (by decide +kernel) s64919x0_1 p64919x0_3 (by decide +kernel))
private theorem g64919 : Mixed 64920 64921 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s64921x0_1 : Sum (candidate 64921) 1 163 (-667) := checked (by decide +kernel)
private theorem p64921x0_1 : Sum (page 64921) 0 32 14156 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64921x1_2 : Sum (page 64921) 32 32 (-11469) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64921x2_3 : Sum (page 64921) 64 28 (-13592) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64921x1_3 : Sum (page 64921) 32 60 (-25061) := join (a:=32) (n:=32) (m:=28) (z:=(-11469)) (w:=(-13592)) p64921x1_2 p64921x2_3
private theorem p64921x0_3 : Sum (page 64921) 0 92 (-10905) := join (a:=0) (n:=32) (m:=60) (z:=14156) (w:=(-25061)) p64921x0_1 p64921x1_3
private theorem r64921 : Mixed 64921 64922 := rect_one (certify (K:=163) (blocks:=92) (s:=(-667)) (t:=(-10905)) (by decide +kernel) s64921x0_1 p64921x0_3 (by decide +kernel))
private theorem g64921 : Mixed 64922 64927 := from_sparse (skip_interval (n:=5) (w:=0x20c8100602) (by decide +kernel))
private theorem s64927x0_1 : Sum (candidate 64927) 1 163 (-681) := checked (by decide +kernel)
private theorem p64927x0_1 : Sum (page 64927) 0 32 14163 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64927x1_2 : Sum (page 64927) 32 32 (-11465) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64927x2_3 : Sum (page 64927) 64 28 (-13589) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64927x1_3 : Sum (page 64927) 32 60 (-25054) := join (a:=32) (n:=32) (m:=28) (z:=(-11465)) (w:=(-13589)) p64927x1_2 p64927x2_3
private theorem p64927x0_3 : Sum (page 64927) 0 92 (-10891) := join (a:=0) (n:=32) (m:=60) (z:=14163) (w:=(-25054)) p64927x0_1 p64927x1_3
private theorem r64927 : Mixed 64927 64928 := rect_one (certify (K:=163) (blocks:=92) (s:=(-681)) (t:=(-10891)) (by decide +kernel) s64927x0_1 p64927x0_3 (by decide +kernel))
private theorem g64927 : Mixed 64928 64937 := from_sparse (skip_interval (n:=9) (w:=0x80d80816040e8080620) (by decide +kernel))
private theorem s64937x0_1 : Sum (candidate 64937) 1 163 (-727) := checked (by decide +kernel)
private theorem p64937x0_1 : Sum (page 64937) 0 32 14160 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64937x1_2 : Sum (page 64937) 32 32 (-11396) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64937x2_3 : Sum (page 64937) 64 28 (-13609) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64937x1_3 : Sum (page 64937) 32 60 (-25005) := join (a:=32) (n:=32) (m:=28) (z:=(-11396)) (w:=(-13609)) p64937x1_2 p64937x2_3
private theorem p64937x0_3 : Sum (page 64937) 0 92 (-10845) := join (a:=0) (n:=32) (m:=60) (z:=14160) (w:=(-25005)) p64937x0_1 p64937x1_3
private theorem r64937 : Mixed 64937 64938 := rect_one (certify (K:=163) (blocks:=92) (s:=(-727)) (t:=(-10845)) (by decide +kernel) s64937x0_1 p64937x0_3 (by decide +kernel))
private theorem g64937 : Mixed 64938 64951 := from_sparse (skip_interval (n:=13) (w:=0x235810060202840ca02018100e02) (by decide +kernel))
private theorem s64951x0_1 : Sum (candidate 64951) 1 163 (-779) := checked (by decide +kernel)
private theorem p64951x0_1 : Sum (page 64951) 0 32 14219 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64951x1_2 : Sum (page 64951) 32 32 (-11396) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64951x2_3 : Sum (page 64951) 64 28 (-13616) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64951x1_3 : Sum (page 64951) 32 60 (-25012) := join (a:=32) (n:=32) (m:=28) (z:=(-11396)) (w:=(-13616)) p64951x1_2 p64951x2_3
private theorem p64951x0_3 : Sum (page 64951) 0 92 (-10793) := join (a:=0) (n:=32) (m:=60) (z:=14219) (w:=(-25012)) p64951x0_1 p64951x1_3
private theorem r64951 : Mixed 64951 64952 := rect_one (certify (K:=163) (blocks:=92) (s:=(-779)) (t:=(-10793)) (by decide +kernel) s64951x0_1 p64951x0_3 (by decide +kernel))
private theorem g64951 : Mixed 64952 64969 := from_sparse (skip_interval (n:=17) (w:=0x8038080604538081a40018082204028081208) (by decide +kernel))
private theorem s64969x0_1 : Sum (candidate 64969) 1 163 (-818) := checked (by decide +kernel)
private theorem p64969x0_1 : Sum (page 64969) 0 32 14182 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64969x1_2 : Sum (page 64969) 32 32 (-11382) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64969x2_3 : Sum (page 64969) 64 28 (-13554) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64969x1_3 : Sum (page 64969) 32 60 (-24936) := join (a:=32) (n:=32) (m:=28) (z:=(-11382)) (w:=(-13554)) p64969x1_2 p64969x2_3
private theorem p64969x0_3 : Sum (page 64969) 0 92 (-10754) := join (a:=0) (n:=32) (m:=60) (z:=14182) (w:=(-24936)) p64969x0_1 p64969x1_3
private theorem r64969 : Mixed 64969 64970 := rect_one (certify (K:=163) (blocks:=92) (s:=(-818)) (t:=(-10754)) (by decide +kernel) s64969x0_1 p64969x0_3 (by decide +kernel))
private theorem g64969 : Mixed 64970 64997 := from_sparse (skip_interval (n:=27) (w:=0x1006023388022020d8101a02028200602038116a02018403202158101202) (by decide +kernel))
private theorem s64997x0_1 : Sum (candidate 64997) 1 163 (-751) := checked (by decide +kernel)
private theorem p64997x0_1 : Sum (page 64997) 0 32 14152 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64997x1_2 : Sum (page 64997) 32 32 (-11404) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64997x2_3 : Sum (page 64997) 64 28 (-13569) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64997x1_3 : Sum (page 64997) 32 60 (-24973) := join (a:=32) (n:=32) (m:=28) (z:=(-11404)) (w:=(-13569)) p64997x1_2 p64997x2_3
private theorem p64997x0_3 : Sum (page 64997) 0 92 (-10821) := join (a:=0) (n:=32) (m:=60) (z:=14152) (w:=(-24973)) p64997x0_1 p64997x1_3
private theorem r64997 : Mixed 64997 64998 := rect_one (certify (K:=163) (blocks:=92) (s:=(-751)) (t:=(-10821)) (by decide +kernel) s64997x0_1 p64997x0_3 (by decide +kernel))
private theorem g64997 : Mixed 64998 65003 := from_sparse (skip_interval (n:=5) (w:=0x2018201602) (by decide +kernel))
private theorem s65003x0_1 : Sum (candidate 65003) 1 163 (-751) := checked (by decide +kernel)
private theorem p65003x0_1 : Sum (page 65003) 0 32 14137 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65003x1_2 : Sum (page 65003) 32 32 (-11408) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65003x2_3 : Sum (page 65003) 64 28 (-13550) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65003x1_3 : Sum (page 65003) 32 60 (-24958) := join (a:=32) (n:=32) (m:=28) (z:=(-11408)) (w:=(-13550)) p65003x1_2 p65003x2_3
private theorem p65003x0_3 : Sum (page 65003) 0 92 (-10821) := join (a:=0) (n:=32) (m:=60) (z:=14137) (w:=(-24958)) p65003x0_1 p65003x1_3
private theorem r65003 : Mixed 65003 65004 := rect_one (certify (K:=163) (blocks:=92) (s:=(-751)) (t:=(-10821)) (by decide +kernel) s65003x0_1 p65003x0_3 (by decide +kernel))
private theorem g65003 : Mixed 65004 65011 := from_sparse (skip_interval (n:=7) (w:=0x80e10048080a04) (by decide +kernel))
private theorem s65011x0_1 : Sum (candidate 65011) 1 163 (-737) := checked (by decide +kernel)
private theorem p65011x0_1 : Sum (page 65011) 0 32 14146 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65011x1_2 : Sum (page 65011) 32 32 (-11425) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65011x2_3 : Sum (page 65011) 64 28 (-13556) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65011x1_3 : Sum (page 65011) 32 60 (-24981) := join (a:=32) (n:=32) (m:=28) (z:=(-11425)) (w:=(-13556)) p65011x1_2 p65011x2_3
private theorem p65011x0_3 : Sum (page 65011) 0 92 (-10835) := join (a:=0) (n:=32) (m:=60) (z:=14146) (w:=(-24981)) p65011x0_1 p65011x1_3
private theorem r65011 : Mixed 65011 65012 := rect_one (certify (K:=163) (blocks:=92) (s:=(-737)) (t:=(-10835)) (by decide +kernel) s65011x0_1 p65011x0_3 (by decide +kernel))
private theorem g65011 : Mixed 65012 65027 := from_sparse (skip_interval (n:=15) (w:=0x8127f188081604018089e08028080604) (by decide +kernel))
private theorem s65027x0_1 : Sum (candidate 65027) 1 163 (-685) := checked (by decide +kernel)
private theorem p65027x0_1 : Sum (page 65027) 0 32 14135 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65027x1_2 : Sum (page 65027) 32 32 (-11470) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65027x2_3 : Sum (page 65027) 64 28 (-13552) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65027x1_3 : Sum (page 65027) 32 60 (-25022) := join (a:=32) (n:=32) (m:=28) (z:=(-11470)) (w:=(-13552)) p65027x1_2 p65027x2_3
private theorem p65027x0_3 : Sum (page 65027) 0 92 (-10887) := join (a:=0) (n:=32) (m:=60) (z:=14135) (w:=(-25022)) p65027x0_1 p65027x1_3
private theorem r65027 : Mixed 65027 65028 := rect_one (certify (K:=163) (blocks:=92) (s:=(-685)) (t:=(-10887)) (by decide +kernel) s65027x0_1 p65027x0_3 (by decide +kernel))
private theorem g65027 : Mixed 65028 65029 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s65029x0_1 : Sum (candidate 65029) 1 163 (-681) := checked (by decide +kernel)
private theorem p65029x0_1 : Sum (page 65029) 0 32 14144 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65029x1_2 : Sum (page 65029) 32 32 (-11468) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65029x2_3 : Sum (page 65029) 64 28 (-13567) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65029x1_3 : Sum (page 65029) 32 60 (-25035) := join (a:=32) (n:=32) (m:=28) (z:=(-11468)) (w:=(-13567)) p65029x1_2 p65029x2_3
private theorem p65029x0_3 : Sum (page 65029) 0 92 (-10891) := join (a:=0) (n:=32) (m:=60) (z:=14144) (w:=(-25035)) p65029x0_1 p65029x1_3
private theorem r65029 : Mixed 65029 65030 := rect_one (certify (K:=163) (blocks:=92) (s:=(-681)) (t:=(-10891)) (by decide +kernel) s65029x0_1 p65029x0_3 (by decide +kernel))
private theorem g65029 : Mixed 65030 65033 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s65033x0_1 : Sum (candidate 65033) 1 163 (-690) := checked (by decide +kernel)
private theorem p65033x0_1 : Sum (page 65033) 0 32 14136 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65033x1_2 : Sum (page 65033) 32 32 (-11469) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65033x2_3 : Sum (page 65033) 64 28 (-13549) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65033x1_3 : Sum (page 65033) 32 60 (-25018) := join (a:=32) (n:=32) (m:=28) (z:=(-11469)) (w:=(-13549)) p65033x1_2 p65033x2_3
private theorem p65033x0_3 : Sum (page 65033) 0 92 (-10882) := join (a:=0) (n:=32) (m:=60) (z:=14136) (w:=(-25018)) p65033x0_1 p65033x1_3
private theorem r65033 : Mixed 65033 65034 := rect_one (certify (K:=163) (blocks:=92) (s:=(-690)) (t:=(-10882)) (by decide +kernel) s65033x0_1 p65033x0_3 (by decide +kernel))
private theorem g65033 : Mixed 65034 65053 := from_sparse (skip_interval (n:=19) (w:=0x100e02018203a0202810a202608401a02018100a02) (by decide +kernel))
private theorem s65053x0_1 : Sum (candidate 65053) 1 163 (-734) := checked (by decide +kernel)
private theorem p65053x0_1 : Sum (page 65053) 0 32 14114 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65053x1_2 : Sum (page 65053) 32 32 (-11447) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65053x2_3 : Sum (page 65053) 64 28 (-13505) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65053x1_3 : Sum (page 65053) 32 60 (-24952) := join (a:=32) (n:=32) (m:=28) (z:=(-11447)) (w:=(-13505)) p65053x1_2 p65053x2_3
private theorem p65053x0_3 : Sum (page 65053) 0 92 (-10838) := join (a:=0) (n:=32) (m:=60) (z:=14114) (w:=(-24952)) p65053x0_1 p65053x1_3
private theorem r65053 : Mixed 65053 65054 := rect_one (certify (K:=163) (blocks:=92) (s:=(-734)) (t:=(-10838)) (by decide +kernel) s65053x0_1 p65053x0_3 (by decide +kernel))
private theorem g65053 : Mixed 65054 65063 := from_sparse (skip_interval (n:=9) (w:=0x2048102202218800602) (by decide +kernel))
private theorem s65063x0_1 : Sum (candidate 65063) 1 163 (-758) := checked (by decide +kernel)
private theorem p65063x0_1 : Sum (page 65063) 0 32 14127 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65063x1_2 : Sum (page 65063) 32 32 (-11433) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65063x2_3 : Sum (page 65063) 64 28 (-13508) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65063x1_3 : Sum (page 65063) 32 60 (-24941) := join (a:=32) (n:=32) (m:=28) (z:=(-11433)) (w:=(-13508)) p65063x1_2 p65063x2_3
private theorem p65063x0_3 : Sum (page 65063) 0 92 (-10814) := join (a:=0) (n:=32) (m:=60) (z:=14127) (w:=(-24941)) p65063x0_1 p65063x1_3
private theorem r65063 : Mixed 65063 65064 := rect_one (certify (K:=163) (blocks:=92) (s:=(-758)) (t:=(-10814)) (by decide +kernel) s65063x0_1 p65063x0_3 (by decide +kernel))
private theorem g65063 : Mixed 65064 65071 := from_sparse (skip_interval (n:=7) (w:=0x83e04018080a08) (by decide +kernel))
private theorem s65071x0_1 : Sum (candidate 65071) 1 163 (-812) := checked (by decide +kernel)
private theorem p65071x0_1 : Sum (page 65071) 0 32 14168 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65071x1_2 : Sum (page 65071) 32 32 (-11419) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65071x2_3 : Sum (page 65071) 64 28 (-13509) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65071x1_3 : Sum (page 65071) 32 60 (-24928) := join (a:=32) (n:=32) (m:=28) (z:=(-11419)) (w:=(-13509)) p65071x1_2 p65071x2_3
private theorem p65071x0_3 : Sum (page 65071) 0 92 (-10760) := join (a:=0) (n:=32) (m:=60) (z:=14168) (w:=(-24928)) p65071x0_1 p65071x1_3
private theorem r65071 : Mixed 65071 65072 := rect_one (certify (K:=163) (blocks:=92) (s:=(-812)) (t:=(-10760)) (by decide +kernel) s65071x0_1 p65071x0_3 (by decide +kernel))
private theorem g65071 : Mixed 65072 65089 := from_sparse (skip_interval (n:=17) (w:=0x40058080604128092e080480876040c8080610) (by decide +kernel))
private theorem s65089x0_1 : Sum (candidate 65089) 1 163 (-850) := checked (by decide +kernel)
private theorem p65089x0_1 : Sum (page 65089) 0 32 14191 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65089x1_2 : Sum (page 65089) 32 32 (-11363) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65089x2_3 : Sum (page 65089) 64 28 (-13550) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65089x1_3 : Sum (page 65089) 32 60 (-24913) := join (a:=32) (n:=32) (m:=28) (z:=(-11363)) (w:=(-13550)) p65089x1_2 p65089x2_3
private theorem p65089x0_3 : Sum (page 65089) 0 92 (-10722) := join (a:=0) (n:=32) (m:=60) (z:=14191) (w:=(-24913)) p65089x0_1 p65089x1_3
private theorem r65089 : Mixed 65089 65090 := rect_one (certify (K:=163) (blocks:=92) (s:=(-850)) (t:=(-10722)) (by decide +kernel) s65089x0_1 p65089x0_3 (by decide +kernel))
private theorem g65089 : Mixed 65090 65099 := from_sparse (skip_interval (n:=9) (w:=0x20d8200a02038100602) (by decide +kernel))
private theorem s65099x0_1 : Sum (candidate 65099) 1 163 (-846) := checked (by decide +kernel)
private theorem p65099x0_1 : Sum (page 65099) 0 32 14169 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65099x1_2 : Sum (page 65099) 32 32 (-11368) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65099x2_3 : Sum (page 65099) 64 28 (-13527) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65099x1_3 : Sum (page 65099) 32 60 (-24895) := join (a:=32) (n:=32) (m:=28) (z:=(-11368)) (w:=(-13527)) p65099x1_2 p65099x2_3
private theorem p65099x0_3 : Sum (page 65099) 0 92 (-10726) := join (a:=0) (n:=32) (m:=60) (z:=14169) (w:=(-24895)) p65099x0_1 p65099x1_3
private theorem r65099 : Mixed 65099 65100 := rect_one (certify (K:=163) (blocks:=92) (s:=(-846)) (t:=(-10726)) (by decide +kernel) s65099x0_1 p65099x0_3 (by decide +kernel))
private theorem g65099 : Mixed 65100 65101 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s65101x0_1 : Sum (candidate 65101) 1 163 (-838) := checked (by decide +kernel)
private theorem p65101x0_1 : Sum (page 65101) 0 32 14155 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65101x1_2 : Sum (page 65101) 32 32 (-11369) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65101x2_3 : Sum (page 65101) 64 28 (-13520) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65101x1_3 : Sum (page 65101) 32 60 (-24889) := join (a:=32) (n:=32) (m:=28) (z:=(-11369)) (w:=(-13520)) p65101x1_2 p65101x2_3
private theorem p65101x0_3 : Sum (page 65101) 0 92 (-10734) := join (a:=0) (n:=32) (m:=60) (z:=14155) (w:=(-24889)) p65101x0_1 p65101x1_3
private theorem r65101 : Mixed 65101 65102 := rect_one (certify (K:=163) (blocks:=92) (s:=(-838)) (t:=(-10734)) (by decide +kernel) s65101x0_1 p65101x0_3 (by decide +kernel))
private theorem g65101 : Mixed 65102 65111 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02028400602) (by decide +kernel))
private theorem s65111x0_1 : Sum (candidate 65111) 1 163 (-807) := checked (by decide +kernel)
private theorem p65111x0_1 : Sum (page 65111) 0 32 14116 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65111x1_2 : Sum (page 65111) 32 32 (-11336) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65111x2_3 : Sum (page 65111) 64 28 (-13545) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65111x1_3 : Sum (page 65111) 32 60 (-24881) := join (a:=32) (n:=32) (m:=28) (z:=(-11336)) (w:=(-13545)) p65111x1_2 p65111x2_3
private theorem p65111x0_3 : Sum (page 65111) 0 92 (-10765) := join (a:=0) (n:=32) (m:=60) (z:=14116) (w:=(-24881)) p65111x0_1 p65111x1_3
private theorem r65111 : Mixed 65111 65112 := rect_one (certify (K:=163) (blocks:=92) (s:=(-807)) (t:=(-10765)) (by decide +kernel) s65111x0_1 p65111x0_3 (by decide +kernel))
private theorem g65111 : Mixed 65112 65119 := from_sparse (skip_interval (n:=7) (w:=0x81a04048082608) (by decide +kernel))
private theorem s65119x0_1 : Sum (candidate 65119) 1 163 (-738) := checked (by decide +kernel)
private theorem p65119x0_1 : Sum (page 65119) 0 32 14136 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65119x1_2 : Sum (page 65119) 32 32 (-11388) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65119x2_3 : Sum (page 65119) 64 28 (-13582) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65119x1_3 : Sum (page 65119) 32 60 (-24970) := join (a:=32) (n:=32) (m:=28) (z:=(-11388)) (w:=(-13582)) p65119x1_2 p65119x2_3
private theorem p65119x0_3 : Sum (page 65119) 0 92 (-10834) := join (a:=0) (n:=32) (m:=60) (z:=14136) (w:=(-24970)) p65119x0_1 p65119x1_3
private theorem r65119 : Mixed 65119 65120 := rect_one (certify (K:=163) (blocks:=92) (s:=(-738)) (t:=(-10834)) (by decide +kernel) s65119x0_1 p65119x0_3 (by decide +kernel))
private theorem g65119 : Mixed 65120 65123 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s65123x0_1 : Sum (candidate 65123) 1 162 (-671) := checked (by decide +kernel)
private theorem p65123x0_1 : Sum (page 65123) 0 32 14130 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65123x1_2 : Sum (page 65123) 32 32 (-11381) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65123x2_3 : Sum (page 65123) 64 28 (-13579) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65123x1_3 : Sum (page 65123) 32 60 (-24960) := join (a:=32) (n:=32) (m:=28) (z:=(-11381)) (w:=(-13579)) p65123x1_2 p65123x2_3
private theorem p65123x0_3 : Sum (page 65123) 0 92 (-10830) := join (a:=0) (n:=32) (m:=60) (z:=14130) (w:=(-24960)) p65123x0_1 p65123x1_3
private theorem r65123 : Mixed 65123 65124 := rect_one (certify (K:=162) (blocks:=92) (s:=(-671)) (t:=(-10830)) (by decide +kernel) s65123x0_1 p65123x0_3 (by decide +kernel))
private theorem g65123 : Mixed 65124 65129 := from_sparse (skip_interval (n:=5) (w:=0x801808fa04) (by decide +kernel))
private theorem s65129x0_1 : Sum (candidate 65129) 1 162 (-667) := checked (by decide +kernel)
private theorem p65129x0_1 : Sum (page 65129) 0 32 14106 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65129x1_2 : Sum (page 65129) 32 32 (-11373) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65129x2_3 : Sum (page 65129) 64 28 (-13567) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65129x1_3 : Sum (page 65129) 32 60 (-24940) := join (a:=32) (n:=32) (m:=28) (z:=(-11373)) (w:=(-13567)) p65129x1_2 p65129x2_3
private theorem p65129x0_3 : Sum (page 65129) 0 92 (-10834) := join (a:=0) (n:=32) (m:=60) (z:=14106) (w:=(-24940)) p65129x0_1 p65129x1_3
private theorem r65129 : Mixed 65129 65130 := rect_one (certify (K:=162) (blocks:=92) (s:=(-667)) (t:=(-10834)) (by decide +kernel) s65129x0_1 p65129x0_3 (by decide +kernel))
private theorem g65129 : Mixed 65130 65141 := from_sparse (skip_interval (n:=11) (w:=0x1006021a8400a02048101602) (by decide +kernel))
private theorem s65141x0_1 : Sum (candidate 65141) 1 162 (-705) := checked (by decide +kernel)
private theorem p65141x0_1 : Sum (page 65141) 0 32 14141 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65141x1_2 : Sum (page 65141) 32 32 (-11389) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65141x2_3 : Sum (page 65141) 64 28 (-13548) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65141x1_3 : Sum (page 65141) 32 60 (-24937) := join (a:=32) (n:=32) (m:=28) (z:=(-11389)) (w:=(-13548)) p65141x1_2 p65141x2_3
private theorem p65141x0_3 : Sum (page 65141) 0 92 (-10796) := join (a:=0) (n:=32) (m:=60) (z:=14141) (w:=(-24937)) p65141x0_1 p65141x1_3
private theorem r65141 : Mixed 65141 65142 := rect_one (certify (K:=162) (blocks:=92) (s:=(-705)) (t:=(-10796)) (by decide +kernel) s65141x0_1 p65141x0_3 (by decide +kernel))
private theorem g65141 : Mixed 65142 65147 := from_sparse (skip_interval (n:=5) (w:=0x2018201a02) (by decide +kernel))
private theorem s65147x0_1 : Sum (candidate 65147) 1 162 (-716) := checked (by decide +kernel)
private theorem p65147x0_1 : Sum (page 65147) 0 32 14144 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65147x1_2 : Sum (page 65147) 32 32 (-11378) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65147x2_3 : Sum (page 65147) 64 28 (-13551) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65147x1_3 : Sum (page 65147) 32 60 (-24929) := join (a:=32) (n:=32) (m:=28) (z:=(-11378)) (w:=(-13551)) p65147x1_2 p65147x2_3
private theorem p65147x0_3 : Sum (page 65147) 0 92 (-10785) := join (a:=0) (n:=32) (m:=60) (z:=14144) (w:=(-24929)) p65147x0_1 p65147x1_3
private theorem r65147 : Mixed 65147 65148 := rect_one (certify (K:=162) (blocks:=92) (s:=(-716)) (t:=(-10785)) (by decide +kernel) s65147x0_1 p65147x0_3 (by decide +kernel))
private theorem g65147 : Mixed 65148 65167 := from_sparse (skip_interval (n:=19) (w:=0x80a040180822080b80806040280816800d8080e04) (by decide +kernel))
private theorem s65167x0_1 : Sum (candidate 65167) 1 162 (-699) := checked (by decide +kernel)
private theorem p65167x0_1 : Sum (page 65167) 0 32 14121 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65167x1_2 : Sum (page 65167) 32 32 (-11394) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65167x2_3 : Sum (page 65167) 64 28 (-13529) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65167x1_3 : Sum (page 65167) 32 60 (-24923) := join (a:=32) (n:=32) (m:=28) (z:=(-11394)) (w:=(-13529)) p65167x1_2 p65167x2_3
private theorem p65167x0_3 : Sum (page 65167) 0 92 (-10802) := join (a:=0) (n:=32) (m:=60) (z:=14121) (w:=(-24923)) p65167x0_1 p65167x1_3
private theorem r65167 : Mixed 65167 65168 := rect_one (certify (K:=162) (blocks:=92) (s:=(-699)) (t:=(-10802)) (by decide +kernel) s65167x0_1 p65167x0_3 (by decide +kernel))
private theorem g65167 : Mixed 65168 65171 := from_sparse (skip_interval (n:=3) (w:=0x81210) (by decide +kernel))
private theorem s65171x0_1 : Sum (candidate 65171) 1 162 (-718) := checked (by decide +kernel)
private theorem p65171x0_1 : Sum (page 65171) 0 32 14119 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65171x1_2 : Sum (page 65171) 32 32 (-11375) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65171x2_3 : Sum (page 65171) 64 28 (-13527) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65171x1_3 : Sum (page 65171) 32 60 (-24902) := join (a:=32) (n:=32) (m:=28) (z:=(-11375)) (w:=(-13527)) p65171x1_2 p65171x2_3
private theorem p65171x0_3 : Sum (page 65171) 0 92 (-10783) := join (a:=0) (n:=32) (m:=60) (z:=14119) (w:=(-24902)) p65171x0_1 p65171x1_3
private theorem r65171 : Mixed 65171 65172 := rect_one (certify (K:=162) (blocks:=92) (s:=(-718)) (t:=(-10783)) (by decide +kernel) s65171x0_1 p65171x0_3 (by decide +kernel))
private theorem g65171 : Mixed 65172 65173 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s65173x0_1 : Sum (candidate 65173) 1 162 (-720) := checked (by decide +kernel)
private theorem p65173x0_1 : Sum (page 65173) 0 32 14117 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65173x1_2 : Sum (page 65173) 32 32 (-11377) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65173x2_3 : Sum (page 65173) 64 28 (-13521) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65173x1_3 : Sum (page 65173) 32 60 (-24898) := join (a:=32) (n:=32) (m:=28) (z:=(-11377)) (w:=(-13521)) p65173x1_2 p65173x2_3
private theorem p65173x0_3 : Sum (page 65173) 0 92 (-10781) := join (a:=0) (n:=32) (m:=60) (z:=14117) (w:=(-24898)) p65173x0_1 p65173x1_3
private theorem r65173 : Mixed 65173 65174 := rect_one (certify (K:=162) (blocks:=92) (s:=(-720)) (t:=(-10781)) (by decide +kernel) s65173x0_1 p65173x0_3 (by decide +kernel))
private theorem g65173 : Mixed 65174 65179 := from_sparse (skip_interval (n:=5) (w:=0x2038200602) (by decide +kernel))
private theorem s65179x0_1 : Sum (candidate 65179) 1 162 (-699) := checked (by decide +kernel)
private theorem p65179x0_1 : Sum (page 65179) 0 32 14090 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65179x1_2 : Sum (page 65179) 32 32 (-11404) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65179x2_3 : Sum (page 65179) 64 28 (-13488) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65179x1_3 : Sum (page 65179) 32 60 (-24892) := join (a:=32) (n:=32) (m:=28) (z:=(-11404)) (w:=(-13488)) p65179x1_2 p65179x2_3
private theorem p65179x0_3 : Sum (page 65179) 0 92 (-10802) := join (a:=0) (n:=32) (m:=60) (z:=14090) (w:=(-24892)) p65179x0_1 p65179x1_3
private theorem r65179 : Mixed 65179 65180 := rect_one (certify (K:=162) (blocks:=92) (s:=(-699)) (t:=(-10802)) (by decide +kernel) s65179x0_1 p65179x0_3 (by decide +kernel))
private theorem g65179 : Mixed 65180 65183 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s65183x0_1 : Sum (candidate 65183) 1 162 (-688) := checked (by decide +kernel)
private theorem p65183x0_1 : Sum (page 65183) 0 32 14103 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65183x1_2 : Sum (page 65183) 32 32 (-11412) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65183x2_3 : Sum (page 65183) 64 28 (-13504) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65183x1_3 : Sum (page 65183) 32 60 (-24916) := join (a:=32) (n:=32) (m:=28) (z:=(-11412)) (w:=(-13504)) p65183x1_2 p65183x2_3
private theorem p65183x0_3 : Sum (page 65183) 0 92 (-10813) := join (a:=0) (n:=32) (m:=60) (z:=14103) (w:=(-24916)) p65183x0_1 p65183x1_3
private theorem r65183 : Mixed 65183 65184 := rect_one (certify (K:=162) (blocks:=92) (s:=(-688)) (t:=(-10813)) (by decide +kernel) s65183x0_1 p65183x0_3 (by decide +kernel))
private theorem g65183 : Mixed 65184 65203 := from_sparse (skip_interval (n:=19) (w:=0x8e210018081604028080608038082604048080a20) (by decide +kernel))
private theorem s65203x0_1 : Sum (candidate 65203) 1 162 (-751) := checked (by decide +kernel)
private theorem p65203x0_1 : Sum (page 65203) 0 32 14143 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65203x1_2 : Sum (page 65203) 32 32 (-11350) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65203x2_3 : Sum (page 65203) 64 28 (-13543) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65203x1_3 : Sum (page 65203) 32 60 (-24893) := join (a:=32) (n:=32) (m:=28) (z:=(-11350)) (w:=(-13543)) p65203x1_2 p65203x2_3
private theorem p65203x0_3 : Sum (page 65203) 0 92 (-10750) := join (a:=0) (n:=32) (m:=60) (z:=14143) (w:=(-24893)) p65203x0_1 p65203x1_3
private theorem r65203 : Mixed 65203 65204 := rect_one (certify (K:=162) (blocks:=92) (s:=(-751)) (t:=(-10750)) (by decide +kernel) s65203x0_1 p65203x0_3 (by decide +kernel))
private theorem g65203 : Mixed 65204 65213 := from_sparse (skip_interval (n:=9) (w:=0x4018087a0862808a204) (by decide +kernel))
private theorem s65213x0_1 : Sum (candidate 65213) 1 162 (-752) := checked (by decide +kernel)
private theorem p65213x0_1 : Sum (page 65213) 0 32 14162 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65213x1_2 : Sum (page 65213) 32 32 (-11371) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65213x2_3 : Sum (page 65213) 64 28 (-13540) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65213x1_3 : Sum (page 65213) 32 60 (-24911) := join (a:=32) (n:=32) (m:=28) (z:=(-11371)) (w:=(-13540)) p65213x1_2 p65213x2_3
private theorem p65213x0_3 : Sum (page 65213) 0 92 (-10749) := join (a:=0) (n:=32) (m:=60) (z:=14162) (w:=(-24911)) p65213x0_1 p65213x1_3
private theorem r65213 : Mixed 65213 65214 := rect_one (certify (K:=162) (blocks:=92) (s:=(-752)) (t:=(-10749)) (by decide +kernel) s65213x0_1 p65213x0_3 (by decide +kernel))
private theorem g65213 : Mixed 65214 65239 := from_sparse (skip_interval (n:=25) (w:=0x22c8100602038404a020181026020c8201202068106202019000a02) (by decide +kernel))
private theorem s65239x0_1 : Sum (candidate 65239) 1 162 (-684) := checked (by decide +kernel)
private theorem p65239x0_1 : Sum (page 65239) 0 32 14064 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65239x1_2 : Sum (page 65239) 32 32 (-11344) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65239x2_3 : Sum (page 65239) 64 28 (-13537) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65239x1_3 : Sum (page 65239) 32 60 (-24881) := join (a:=32) (n:=32) (m:=28) (z:=(-11344)) (w:=(-13537)) p65239x1_2 p65239x2_3
private theorem p65239x0_3 : Sum (page 65239) 0 92 (-10817) := join (a:=0) (n:=32) (m:=60) (z:=14064) (w:=(-24881)) p65239x0_1 p65239x1_3
private theorem r65239 : Mixed 65239 65240 := rect_one (certify (K:=162) (blocks:=92) (s:=(-684)) (t:=(-10817)) (by decide +kernel) s65239x0_1 p65239x0_3 (by decide +kernel))
private theorem g65239 : Mixed 65240 65257 := from_sparse (skip_interval (n:=17) (w:=0x80280806040b8088e20018080a041a8081208) (by decide +kernel))
private theorem s65257x0_1 : Sum (candidate 65257) 1 162 (-676) := checked (by decide +kernel)
private theorem p65257x0_1 : Sum (page 65257) 0 32 14134 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65257x1_2 : Sum (page 65257) 32 32 (-11381) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65257x2_3 : Sum (page 65257) 64 28 (-13578) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65257x1_3 : Sum (page 65257) 32 60 (-24959) := join (a:=32) (n:=32) (m:=28) (z:=(-11381)) (w:=(-13578)) p65257x1_2 p65257x2_3
private theorem p65257x0_3 : Sum (page 65257) 0 92 (-10825) := join (a:=0) (n:=32) (m:=60) (z:=14134) (w:=(-24959)) p65257x0_1 p65257x1_3
private theorem r65257 : Mixed 65257 65258 := rect_one (certify (K:=162) (blocks:=92) (s:=(-676)) (t:=(-10825)) (by decide +kernel) s65257x0_1 p65257x0_3 (by decide +kernel))
private theorem g65257 : Mixed 65258 65267 := from_sparse (skip_interval (n:=9) (w:=0x2018401602038103602) (by decide +kernel))
private theorem s65267x0_1 : Sum (candidate 65267) 1 162 (-687) := checked (by decide +kernel)
private theorem p65267x0_1 : Sum (page 65267) 0 32 14133 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65267x1_2 : Sum (page 65267) 32 32 (-11364) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65267x2_3 : Sum (page 65267) 64 28 (-13583) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65267x1_3 : Sum (page 65267) 32 60 (-24947) := join (a:=32) (n:=32) (m:=28) (z:=(-11364)) (w:=(-13583)) p65267x1_2 p65267x2_3
private theorem p65267x0_3 : Sum (page 65267) 0 92 (-10814) := join (a:=0) (n:=32) (m:=60) (z:=14133) (w:=(-24947)) p65267x0_1 p65267x1_3
private theorem r65267 : Mixed 65267 65268 := rect_one (certify (K:=162) (blocks:=92) (s:=(-687)) (t:=(-10814)) (by decide +kernel) s65267x0_1 p65267x0_3 (by decide +kernel))
private theorem g65267 : Mixed 65268 65269 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s65269x0_1 : Sum (candidate 65269) 1 162 (-692) := checked (by decide +kernel)
private theorem p65269x0_1 : Sum (page 65269) 0 32 14125 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65269x1_2 : Sum (page 65269) 32 32 (-11366) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65269x2_3 : Sum (page 65269) 64 28 (-13568) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65269x1_3 : Sum (page 65269) 32 60 (-24934) := join (a:=32) (n:=32) (m:=28) (z:=(-11366)) (w:=(-13568)) p65269x1_2 p65269x2_3
private theorem p65269x0_3 : Sum (page 65269) 0 92 (-10809) := join (a:=0) (n:=32) (m:=60) (z:=14125) (w:=(-24934)) p65269x0_1 p65269x1_3
private theorem r65269 : Mixed 65269 65270 := rect_one (certify (K:=162) (blocks:=92) (s:=(-692)) (t:=(-10809)) (by decide +kernel) s65269x0_1 p65269x0_3 (by decide +kernel))
private theorem g65269 : Mixed 65270 65287 := from_sparse (skip_interval (n:=17) (w:=0x202810060230bfc3a02048103202068200602) (by decide +kernel))
private theorem s65287x0_1 : Sum (candidate 65287) 1 162 (-639) := checked (by decide +kernel)
private theorem p65287x0_1 : Sum (page 65287) 0 32 14109 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65287x1_2 : Sum (page 65287) 32 32 (-11429) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65287x2_3 : Sum (page 65287) 64 28 (-13542) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65287x1_3 : Sum (page 65287) 32 60 (-24971) := join (a:=32) (n:=32) (m:=28) (z:=(-11429)) (w:=(-13542)) p65287x1_2 p65287x2_3
private theorem p65287x0_3 : Sum (page 65287) 0 92 (-10862) := join (a:=0) (n:=32) (m:=60) (z:=14109) (w:=(-24971)) p65287x0_1 p65287x1_3
private theorem r65287 : Mixed 65287 65288 := rect_one (certify (K:=162) (blocks:=92) (s:=(-639)) (t:=(-10862)) (by decide +kernel) s65287x0_1 p65287x0_3 (by decide +kernel))
private theorem g65287 : Mixed 65288 65293 := from_sparse (skip_interval (n:=5) (w:=0x4368080608) (by decide +kernel))
private theorem s65293x0_1 : Sum (candidate 65293) 1 162 (-633) := checked (by decide +kernel)
private theorem p65293x0_1 : Sum (page 65293) 0 32 14121 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65293x1_2 : Sum (page 65293) 32 32 (-11460) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65293x2_3 : Sum (page 65293) 64 28 (-13529) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65293x1_3 : Sum (page 65293) 32 60 (-24989) := join (a:=32) (n:=32) (m:=28) (z:=(-11460)) (w:=(-13529)) p65293x1_2 p65293x2_3
private theorem p65293x0_3 : Sum (page 65293) 0 92 (-10868) := join (a:=0) (n:=32) (m:=60) (z:=14121) (w:=(-24989)) p65293x0_1 p65293x1_3
private theorem r65293 : Mixed 65293 65294 := rect_one (certify (K:=162) (blocks:=92) (s:=(-633)) (t:=(-10868)) (by decide +kernel) s65293x0_1 p65293x0_3 (by decide +kernel))
private theorem g65293 : Mixed 65294 65309 := from_sparse (skip_interval (n:=15) (w:=0x100602028200e02018101a02088401202) (by decide +kernel))
private theorem s65309x0_1 : Sum (candidate 65309) 1 162 (-631) := checked (by decide +kernel)
private theorem p65309x0_1 : Sum (page 65309) 0 32 14059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65309x1_2 : Sum (page 65309) 32 32 (-11413) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65309x2_3 : Sum (page 65309) 64 28 (-13516) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65309x1_3 : Sum (page 65309) 32 60 (-24929) := join (a:=32) (n:=32) (m:=28) (z:=(-11413)) (w:=(-13516)) p65309x1_2 p65309x2_3
private theorem p65309x0_3 : Sum (page 65309) 0 92 (-10870) := join (a:=0) (n:=32) (m:=60) (z:=14059) (w:=(-24929)) p65309x0_1 p65309x1_3
private theorem r65309 : Mixed 65309 65310 := rect_one (certify (K:=162) (blocks:=92) (s:=(-631)) (t:=(-10870)) (by decide +kernel) s65309x0_1 p65309x0_3 (by decide +kernel))
private theorem g65309 : Mixed 65310 65323 := from_sparse (skip_interval (n:=13) (w:=0x2298200602188100a020d881e202) (by decide +kernel))
private theorem s65323x0_1 : Sum (candidate 65323) 1 162 (-728) := checked (by decide +kernel)
private theorem p65323x0_1 : Sum (page 65323) 0 32 14098 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65323x1_2 : Sum (page 65323) 32 32 (-11355) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65323x2_3 : Sum (page 65323) 64 28 (-13516) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65323x1_3 : Sum (page 65323) 32 60 (-24871) := join (a:=32) (n:=32) (m:=28) (z:=(-11355)) (w:=(-13516)) p65323x1_2 p65323x2_3
private theorem p65323x0_3 : Sum (page 65323) 0 92 (-10773) := join (a:=0) (n:=32) (m:=60) (z:=14098) (w:=(-24871)) p65323x0_1 p65323x1_3
private theorem r65323 : Mixed 65323 65324 := rect_one (certify (K:=162) (blocks:=92) (s:=(-728)) (t:=(-10773)) (by decide +kernel) s65323x0_1 p65323x0_3 (by decide +kernel))
private theorem g65323 : Mixed 65324 65327 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s65327x0_1 : Sum (candidate 65327) 1 162 (-715) := checked (by decide +kernel)
private theorem p65327x0_1 : Sum (page 65327) 0 32 14087 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65327x1_2 : Sum (page 65327) 32 32 (-11391) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65327x2_3 : Sum (page 65327) 64 28 (-13482) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65327x1_3 : Sum (page 65327) 32 60 (-24873) := join (a:=32) (n:=32) (m:=28) (z:=(-11391)) (w:=(-13482)) p65327x1_2 p65327x2_3
private theorem p65327x0_3 : Sum (page 65327) 0 92 (-10786) := join (a:=0) (n:=32) (m:=60) (z:=14087) (w:=(-24873)) p65327x0_1 p65327x1_3
private theorem r65327 : Mixed 65327 65328 := rect_one (certify (K:=162) (blocks:=92) (s:=(-715)) (t:=(-10786)) (by decide +kernel) s65327x0_1 p65327x0_3 (by decide +kernel))
private theorem g65327 : Mixed 65328 65353 := from_sparse (skip_interval (n:=25) (w:=0x8058081204328080a40018096a046f8080608028089e04048081610) (by decide +kernel))
private theorem s65353x0_1 : Sum (candidate 65353) 1 162 (-842) := checked (by decide +kernel)
private theorem p65353x0_1 : Sum (page 65353) 0 32 14110 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65353x1_2 : Sum (page 65353) 32 32 (-11319) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65353x2_3 : Sum (page 65353) 64 28 (-13450) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65353x1_3 : Sum (page 65353) 32 60 (-24769) := join (a:=32) (n:=32) (m:=28) (z:=(-11319)) (w:=(-13450)) p65353x1_2 p65353x2_3
private theorem p65353x0_3 : Sum (page 65353) 0 92 (-10659) := join (a:=0) (n:=32) (m:=60) (z:=14110) (w:=(-24769)) p65353x0_1 p65353x1_3
private theorem r65353 : Mixed 65353 65354 := rect_one (certify (K:=162) (blocks:=92) (s:=(-842)) (t:=(-10659)) (by decide +kernel) s65353x0_1 p65353x0_3 (by decide +kernel))
private theorem g65353 : Mixed 65354 65357 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s65357x0_1 : Sum (candidate 65357) 1 162 (-838) := checked (by decide +kernel)
private theorem p65357x0_1 : Sum (page 65357) 0 32 14095 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65357x1_2 : Sum (page 65357) 32 32 (-11293) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65357x2_3 : Sum (page 65357) 64 28 (-13465) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65357x1_3 : Sum (page 65357) 32 60 (-24758) := join (a:=32) (n:=32) (m:=28) (z:=(-11293)) (w:=(-13465)) p65357x1_2 p65357x2_3
private theorem p65357x0_3 : Sum (page 65357) 0 92 (-10663) := join (a:=0) (n:=32) (m:=60) (z:=14095) (w:=(-24758)) p65357x0_1 p65357x1_3
private theorem r65357 : Mixed 65357 65358 := rect_one (certify (K:=162) (blocks:=92) (s:=(-838)) (t:=(-10663)) (by decide +kernel) s65357x0_1 p65357x0_3 (by decide +kernel))
private theorem g65357 : Mixed 65358 65371 := from_sparse (skip_interval (n:=13) (w:=0x241821e602028114602018400e02) (by decide +kernel))
private theorem s65371x0_1 : Sum (candidate 65371) 1 162 (-822) := checked (by decide +kernel)
private theorem p65371x0_1 : Sum (page 65371) 0 32 14089 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65371x1_2 : Sum (page 65371) 32 32 (-11311) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65371x2_3 : Sum (page 65371) 64 28 (-13457) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65371x1_3 : Sum (page 65371) 32 60 (-24768) := join (a:=32) (n:=32) (m:=28) (z:=(-11311)) (w:=(-13457)) p65371x1_2 p65371x2_3
private theorem p65371x0_3 : Sum (page 65371) 0 92 (-10679) := join (a:=0) (n:=32) (m:=60) (z:=14089) (w:=(-24768)) p65371x0_1 p65371x1_3
private theorem r65371 : Mixed 65371 65372 := rect_one (certify (K:=162) (blocks:=92) (s:=(-822)) (t:=(-10679)) (by decide +kernel) s65371x0_1 p65371x0_3 (by decide +kernel))
private theorem g65371 : Mixed 65372 65381 := from_sparse (skip_interval (n:=9) (w:=0x4018081a203e8080604) (by decide +kernel))
private theorem s65381x0_1 : Sum (candidate 65381) 1 162 (-800) := checked (by decide +kernel)
private theorem p65381x0_1 : Sum (page 65381) 0 32 14078 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65381x1_2 : Sum (page 65381) 32 32 (-11306) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65381x2_3 : Sum (page 65381) 64 28 (-13473) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65381x1_3 : Sum (page 65381) 32 60 (-24779) := join (a:=32) (n:=32) (m:=28) (z:=(-11306)) (w:=(-13473)) p65381x1_2 p65381x2_3
private theorem p65381x0_3 : Sum (page 65381) 0 92 (-10701) := join (a:=0) (n:=32) (m:=60) (z:=14078) (w:=(-24779)) p65381x0_1 p65381x1_3
private theorem r65381 : Mixed 65381 65382 := rect_one (certify (K:=162) (blocks:=92) (s:=(-800)) (t:=(-10701)) (by decide +kernel) s65381x0_1 p65381x0_3 (by decide +kernel))
private theorem g65381 : Mixed 65382 65393 := from_sparse (skip_interval (n:=11) (w:=0x4006020b8100e02048212e02) (by decide +kernel))
private theorem s65393x0_1 : Sum (candidate 65393) 1 162 (-813) := checked (by decide +kernel)
private theorem p65393x0_1 : Sum (page 65393) 0 32 14075 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65393x1_2 : Sum (page 65393) 32 32 (-11333) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65393x2_3 : Sum (page 65393) 64 28 (-13430) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65393x1_3 : Sum (page 65393) 32 60 (-24763) := join (a:=32) (n:=32) (m:=28) (z:=(-11333)) (w:=(-13430)) p65393x1_2 p65393x2_3
private theorem p65393x0_3 : Sum (page 65393) 0 92 (-10688) := join (a:=0) (n:=32) (m:=60) (z:=14075) (w:=(-24763)) p65393x0_1 p65393x1_3
private theorem r65393 : Mixed 65393 65394 := rect_one (certify (K:=162) (blocks:=92) (s:=(-813)) (t:=(-10688)) (by decide +kernel) s65393x0_1 p65393x0_3 (by decide +kernel))
private theorem g65393 : Mixed 65394 65407 := from_sparse (skip_interval (n:=13) (w:=0x2028101202038202202018100a02) (by decide +kernel))
private theorem s65407x0_1 : Sum (candidate 65407) 1 162 (-852) := checked (by decide +kernel)
private theorem p65407x0_1 : Sum (page 65407) 0 32 14085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65407x1_2 : Sum (page 65407) 32 32 (-11309) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65407x2_3 : Sum (page 65407) 64 28 (-13425) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p65407x1_3 : Sum (page 65407) 32 60 (-24734) := join (a:=32) (n:=32) (m:=28) (z:=(-11309)) (w:=(-13425)) p65407x1_2 p65407x2_3
private theorem p65407x0_3 : Sum (page 65407) 0 92 (-10649) := join (a:=0) (n:=32) (m:=60) (z:=14085) (w:=(-24734)) p65407x0_1 p65407x1_3
private theorem r65407 : Mixed 65407 65408 := rect_one (certify (K:=162) (blocks:=92) (s:=(-852)) (t:=(-10649)) (by decide +kernel) s65407x0_1 p65407x0_3 (by decide +kernel))
private theorem g65407 : Mixed 65408 65413 := from_sparse (skip_interval (n:=5) (w:=0x44a8080680) (by decide +kernel))
private theorem h0_1 : Mixed 64891 64892 := r64891
private theorem h1_2 : Mixed 64892 64901 := g64891
private theorem h2_3 : Mixed 64901 64902 := r64901
private theorem h1_3 : Mixed 64892 64902 := mixed_join (b:=64901) h1_2 h2_3
private theorem h0_3 : Mixed 64891 64902 := mixed_join (b:=64892) h0_1 h1_3
private theorem h3_4 : Mixed 64902 64919 := g64901
private theorem h4_5 : Mixed 64919 64920 := r64919
private theorem h5_6 : Mixed 64920 64921 := g64919
private theorem h4_6 : Mixed 64919 64921 := mixed_join (b:=64920) h4_5 h5_6
private theorem h3_6 : Mixed 64902 64921 := mixed_join (b:=64919) h3_4 h4_6
private theorem h0_6 : Mixed 64891 64921 := mixed_join (b:=64902) h0_3 h3_6
private theorem h6_7 : Mixed 64921 64922 := r64921
private theorem h7_8 : Mixed 64922 64927 := g64921
private theorem h8_9 : Mixed 64927 64928 := r64927
private theorem h7_9 : Mixed 64922 64928 := mixed_join (b:=64927) h7_8 h8_9
private theorem h6_9 : Mixed 64921 64928 := mixed_join (b:=64922) h6_7 h7_9
private theorem h9_10 : Mixed 64928 64937 := g64927
private theorem h10_11 : Mixed 64937 64938 := r64937
private theorem h11_12 : Mixed 64938 64951 := g64937
private theorem h10_12 : Mixed 64937 64951 := mixed_join (b:=64938) h10_11 h11_12
private theorem h9_12 : Mixed 64928 64951 := mixed_join (b:=64937) h9_10 h10_12
private theorem h6_12 : Mixed 64921 64951 := mixed_join (b:=64928) h6_9 h9_12
private theorem h0_12 : Mixed 64891 64951 := mixed_join (b:=64921) h0_6 h6_12
private theorem h12_13 : Mixed 64951 64952 := r64951
private theorem h13_14 : Mixed 64952 64969 := g64951
private theorem h14_15 : Mixed 64969 64970 := r64969
private theorem h13_15 : Mixed 64952 64970 := mixed_join (b:=64969) h13_14 h14_15
private theorem h12_15 : Mixed 64951 64970 := mixed_join (b:=64952) h12_13 h13_15
private theorem h15_16 : Mixed 64970 64997 := g64969
private theorem h16_17 : Mixed 64997 64998 := r64997
private theorem h17_18 : Mixed 64998 65003 := g64997
private theorem h16_18 : Mixed 64997 65003 := mixed_join (b:=64998) h16_17 h17_18
private theorem h15_18 : Mixed 64970 65003 := mixed_join (b:=64997) h15_16 h16_18
private theorem h12_18 : Mixed 64951 65003 := mixed_join (b:=64970) h12_15 h15_18
private theorem h18_19 : Mixed 65003 65004 := r65003
private theorem h19_20 : Mixed 65004 65011 := g65003
private theorem h20_21 : Mixed 65011 65012 := r65011
private theorem h19_21 : Mixed 65004 65012 := mixed_join (b:=65011) h19_20 h20_21
private theorem h18_21 : Mixed 65003 65012 := mixed_join (b:=65004) h18_19 h19_21
private theorem h21_22 : Mixed 65012 65027 := g65011
private theorem h22_23 : Mixed 65027 65028 := r65027
private theorem h23_24 : Mixed 65028 65029 := g65027
private theorem h22_24 : Mixed 65027 65029 := mixed_join (b:=65028) h22_23 h23_24
private theorem h21_24 : Mixed 65012 65029 := mixed_join (b:=65027) h21_22 h22_24
private theorem h18_24 : Mixed 65003 65029 := mixed_join (b:=65012) h18_21 h21_24
private theorem h12_24 : Mixed 64951 65029 := mixed_join (b:=65003) h12_18 h18_24
private theorem h0_24 : Mixed 64891 65029 := mixed_join (b:=64951) h0_12 h12_24
private theorem h24_25 : Mixed 65029 65030 := r65029
private theorem h25_26 : Mixed 65030 65033 := g65029
private theorem h26_27 : Mixed 65033 65034 := r65033
private theorem h25_27 : Mixed 65030 65034 := mixed_join (b:=65033) h25_26 h26_27
private theorem h24_27 : Mixed 65029 65034 := mixed_join (b:=65030) h24_25 h25_27
private theorem h27_28 : Mixed 65034 65053 := g65033
private theorem h28_29 : Mixed 65053 65054 := r65053
private theorem h29_30 : Mixed 65054 65063 := g65053
private theorem h28_30 : Mixed 65053 65063 := mixed_join (b:=65054) h28_29 h29_30
private theorem h27_30 : Mixed 65034 65063 := mixed_join (b:=65053) h27_28 h28_30
private theorem h24_30 : Mixed 65029 65063 := mixed_join (b:=65034) h24_27 h27_30
private theorem h30_31 : Mixed 65063 65064 := r65063
private theorem h31_32 : Mixed 65064 65071 := g65063
private theorem h32_33 : Mixed 65071 65072 := r65071
private theorem h31_33 : Mixed 65064 65072 := mixed_join (b:=65071) h31_32 h32_33
private theorem h30_33 : Mixed 65063 65072 := mixed_join (b:=65064) h30_31 h31_33
private theorem h33_34 : Mixed 65072 65089 := g65071
private theorem h34_35 : Mixed 65089 65090 := r65089
private theorem h35_36 : Mixed 65090 65099 := g65089
private theorem h34_36 : Mixed 65089 65099 := mixed_join (b:=65090) h34_35 h35_36
private theorem h33_36 : Mixed 65072 65099 := mixed_join (b:=65089) h33_34 h34_36
private theorem h30_36 : Mixed 65063 65099 := mixed_join (b:=65072) h30_33 h33_36
private theorem h24_36 : Mixed 65029 65099 := mixed_join (b:=65063) h24_30 h30_36
private theorem h36_37 : Mixed 65099 65100 := r65099
private theorem h37_38 : Mixed 65100 65101 := g65099
private theorem h38_39 : Mixed 65101 65102 := r65101
private theorem h37_39 : Mixed 65100 65102 := mixed_join (b:=65101) h37_38 h38_39
private theorem h36_39 : Mixed 65099 65102 := mixed_join (b:=65100) h36_37 h37_39
private theorem h39_40 : Mixed 65102 65111 := g65101
private theorem h40_41 : Mixed 65111 65112 := r65111
private theorem h41_42 : Mixed 65112 65119 := g65111
private theorem h40_42 : Mixed 65111 65119 := mixed_join (b:=65112) h40_41 h41_42
private theorem h39_42 : Mixed 65102 65119 := mixed_join (b:=65111) h39_40 h40_42
private theorem h36_42 : Mixed 65099 65119 := mixed_join (b:=65102) h36_39 h39_42
private theorem h42_43 : Mixed 65119 65120 := r65119
private theorem h43_44 : Mixed 65120 65123 := g65119
private theorem h44_45 : Mixed 65123 65124 := r65123
private theorem h43_45 : Mixed 65120 65124 := mixed_join (b:=65123) h43_44 h44_45
private theorem h42_45 : Mixed 65119 65124 := mixed_join (b:=65120) h42_43 h43_45
private theorem h45_46 : Mixed 65124 65129 := g65123
private theorem h46_47 : Mixed 65129 65130 := r65129
private theorem h47_48 : Mixed 65130 65141 := g65129
private theorem h46_48 : Mixed 65129 65141 := mixed_join (b:=65130) h46_47 h47_48
private theorem h45_48 : Mixed 65124 65141 := mixed_join (b:=65129) h45_46 h46_48
private theorem h42_48 : Mixed 65119 65141 := mixed_join (b:=65124) h42_45 h45_48
private theorem h36_48 : Mixed 65099 65141 := mixed_join (b:=65119) h36_42 h42_48
private theorem h24_48 : Mixed 65029 65141 := mixed_join (b:=65099) h24_36 h36_48
private theorem h0_48 : Mixed 64891 65141 := mixed_join (b:=65029) h0_24 h24_48
private theorem h48_49 : Mixed 65141 65142 := r65141
private theorem h49_50 : Mixed 65142 65147 := g65141
private theorem h50_51 : Mixed 65147 65148 := r65147
private theorem h49_51 : Mixed 65142 65148 := mixed_join (b:=65147) h49_50 h50_51
private theorem h48_51 : Mixed 65141 65148 := mixed_join (b:=65142) h48_49 h49_51
private theorem h51_52 : Mixed 65148 65167 := g65147
private theorem h52_53 : Mixed 65167 65168 := r65167
private theorem h53_54 : Mixed 65168 65171 := g65167
private theorem h52_54 : Mixed 65167 65171 := mixed_join (b:=65168) h52_53 h53_54
private theorem h51_54 : Mixed 65148 65171 := mixed_join (b:=65167) h51_52 h52_54
private theorem h48_54 : Mixed 65141 65171 := mixed_join (b:=65148) h48_51 h51_54
private theorem h54_55 : Mixed 65171 65172 := r65171
private theorem h55_56 : Mixed 65172 65173 := g65171
private theorem h56_57 : Mixed 65173 65174 := r65173
private theorem h55_57 : Mixed 65172 65174 := mixed_join (b:=65173) h55_56 h56_57
private theorem h54_57 : Mixed 65171 65174 := mixed_join (b:=65172) h54_55 h55_57
private theorem h57_58 : Mixed 65174 65179 := g65173
private theorem h58_59 : Mixed 65179 65180 := r65179
private theorem h59_60 : Mixed 65180 65183 := g65179
private theorem h58_60 : Mixed 65179 65183 := mixed_join (b:=65180) h58_59 h59_60
private theorem h57_60 : Mixed 65174 65183 := mixed_join (b:=65179) h57_58 h58_60
private theorem h54_60 : Mixed 65171 65183 := mixed_join (b:=65174) h54_57 h57_60
private theorem h48_60 : Mixed 65141 65183 := mixed_join (b:=65171) h48_54 h54_60
private theorem h60_61 : Mixed 65183 65184 := r65183
private theorem h61_62 : Mixed 65184 65203 := g65183
private theorem h62_63 : Mixed 65203 65204 := r65203
private theorem h61_63 : Mixed 65184 65204 := mixed_join (b:=65203) h61_62 h62_63
private theorem h60_63 : Mixed 65183 65204 := mixed_join (b:=65184) h60_61 h61_63
private theorem h63_64 : Mixed 65204 65213 := g65203
private theorem h64_65 : Mixed 65213 65214 := r65213
private theorem h65_66 : Mixed 65214 65239 := g65213
private theorem h64_66 : Mixed 65213 65239 := mixed_join (b:=65214) h64_65 h65_66
private theorem h63_66 : Mixed 65204 65239 := mixed_join (b:=65213) h63_64 h64_66
private theorem h60_66 : Mixed 65183 65239 := mixed_join (b:=65204) h60_63 h63_66
private theorem h66_67 : Mixed 65239 65240 := r65239
private theorem h67_68 : Mixed 65240 65257 := g65239
private theorem h68_69 : Mixed 65257 65258 := r65257
private theorem h67_69 : Mixed 65240 65258 := mixed_join (b:=65257) h67_68 h68_69
private theorem h66_69 : Mixed 65239 65258 := mixed_join (b:=65240) h66_67 h67_69
private theorem h69_70 : Mixed 65258 65267 := g65257
private theorem h70_71 : Mixed 65267 65268 := r65267
private theorem h71_72 : Mixed 65268 65269 := g65267
private theorem h70_72 : Mixed 65267 65269 := mixed_join (b:=65268) h70_71 h71_72
private theorem h69_72 : Mixed 65258 65269 := mixed_join (b:=65267) h69_70 h70_72
private theorem h66_72 : Mixed 65239 65269 := mixed_join (b:=65258) h66_69 h69_72
private theorem h60_72 : Mixed 65183 65269 := mixed_join (b:=65239) h60_66 h66_72
private theorem h48_72 : Mixed 65141 65269 := mixed_join (b:=65183) h48_60 h60_72
private theorem h72_73 : Mixed 65269 65270 := r65269
private theorem h73_74 : Mixed 65270 65287 := g65269
private theorem h74_75 : Mixed 65287 65288 := r65287
private theorem h73_75 : Mixed 65270 65288 := mixed_join (b:=65287) h73_74 h74_75
private theorem h72_75 : Mixed 65269 65288 := mixed_join (b:=65270) h72_73 h73_75
private theorem h75_76 : Mixed 65288 65293 := g65287
private theorem h76_77 : Mixed 65293 65294 := r65293
private theorem h77_78 : Mixed 65294 65309 := g65293
private theorem h76_78 : Mixed 65293 65309 := mixed_join (b:=65294) h76_77 h77_78
private theorem h75_78 : Mixed 65288 65309 := mixed_join (b:=65293) h75_76 h76_78
private theorem h72_78 : Mixed 65269 65309 := mixed_join (b:=65288) h72_75 h75_78
private theorem h78_79 : Mixed 65309 65310 := r65309
private theorem h79_80 : Mixed 65310 65323 := g65309
private theorem h80_81 : Mixed 65323 65324 := r65323
private theorem h79_81 : Mixed 65310 65324 := mixed_join (b:=65323) h79_80 h80_81
private theorem h78_81 : Mixed 65309 65324 := mixed_join (b:=65310) h78_79 h79_81
private theorem h81_82 : Mixed 65324 65327 := g65323
private theorem h82_83 : Mixed 65327 65328 := r65327
private theorem h83_84 : Mixed 65328 65353 := g65327
private theorem h82_84 : Mixed 65327 65353 := mixed_join (b:=65328) h82_83 h83_84
private theorem h81_84 : Mixed 65324 65353 := mixed_join (b:=65327) h81_82 h82_84
private theorem h78_84 : Mixed 65309 65353 := mixed_join (b:=65324) h78_81 h81_84
private theorem h72_84 : Mixed 65269 65353 := mixed_join (b:=65309) h72_78 h78_84
private theorem h84_85 : Mixed 65353 65354 := r65353
private theorem h85_86 : Mixed 65354 65357 := g65353
private theorem h86_87 : Mixed 65357 65358 := r65357
private theorem h85_87 : Mixed 65354 65358 := mixed_join (b:=65357) h85_86 h86_87
private theorem h84_87 : Mixed 65353 65358 := mixed_join (b:=65354) h84_85 h85_87
private theorem h87_88 : Mixed 65358 65371 := g65357
private theorem h88_89 : Mixed 65371 65372 := r65371
private theorem h89_90 : Mixed 65372 65381 := g65371
private theorem h88_90 : Mixed 65371 65381 := mixed_join (b:=65372) h88_89 h89_90
private theorem h87_90 : Mixed 65358 65381 := mixed_join (b:=65371) h87_88 h88_90
private theorem h84_90 : Mixed 65353 65381 := mixed_join (b:=65358) h84_87 h87_90
private theorem h90_91 : Mixed 65381 65382 := r65381
private theorem h91_92 : Mixed 65382 65393 := g65381
private theorem h92_93 : Mixed 65393 65394 := r65393
private theorem h91_93 : Mixed 65382 65394 := mixed_join (b:=65393) h91_92 h92_93
private theorem h90_93 : Mixed 65381 65394 := mixed_join (b:=65382) h90_91 h91_93
private theorem h93_94 : Mixed 65394 65407 := g65393
private theorem h94_95 : Mixed 65407 65408 := r65407
private theorem h95_96 : Mixed 65408 65413 := g65407
private theorem h94_96 : Mixed 65407 65413 := mixed_join (b:=65408) h94_95 h95_96
private theorem h93_96 : Mixed 65394 65413 := mixed_join (b:=65407) h93_94 h94_96
private theorem h90_96 : Mixed 65381 65413 := mixed_join (b:=65394) h90_93 h93_96
private theorem h84_96 : Mixed 65353 65413 := mixed_join (b:=65381) h84_90 h90_96
private theorem h72_96 : Mixed 65269 65413 := mixed_join (b:=65353) h72_84 h84_96
private theorem h48_96 : Mixed 65141 65413 := mixed_join (b:=65269) h48_72 h72_96
private theorem h0_96 : Mixed 64891 65413 := mixed_join (b:=65141) h0_48 h48_96
public theorem rows : Mixed 64891 65413 := h0_96
end ButheNumeric.Rect.RectGroup137
