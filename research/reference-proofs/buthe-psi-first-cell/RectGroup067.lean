module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup067
private theorem s28871x0_1 : Sum (candidate 28871) 1 192 (-525) := checked (by decide +kernel)
private theorem s28871x1_2 : Sum (candidate 28871) 193 53 (-661) := checked (by decide +kernel)
private theorem s28871x0_2 : Sum (candidate 28871) 1 245 (-1186) := join (a:=1) (n:=192) (m:=53) (z:=(-525)) (w:=(-661)) s28871x0_1 s28871x1_2
private theorem p28871x0_1 : Sum (page 28871) 0 32 31897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28871x1_2 : Sum (page 28871) 32 32 (-25649) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28871x0_2 : Sum (page 28871) 0 64 6248 := join (a:=0) (n:=32) (m:=32) (z:=31897) (w:=(-25649)) p28871x0_1 p28871x1_2
private theorem p28871x2_3 : Sum (page 28871) 64 32 (-32797) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28871x3_4 : Sum (page 28871) 96 32 23299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28871x4_5 : Sum (page 28871) 128 10 (-18593) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28871x3_5 : Sum (page 28871) 96 42 4706 := join (a:=96) (n:=32) (m:=10) (z:=23299) (w:=(-18593)) p28871x3_4 p28871x4_5
private theorem p28871x2_5 : Sum (page 28871) 64 74 (-28091) := join (a:=64) (n:=32) (m:=42) (z:=(-32797)) (w:=4706) p28871x2_3 p28871x3_5
private theorem p28871x0_5 : Sum (page 28871) 0 138 (-21843) := join (a:=0) (n:=64) (m:=74) (z:=6248) (w:=(-28091)) p28871x0_2 p28871x2_5
private theorem r28871 : Mixed 28871 28872 := rect_one (certify (K:=245) (blocks:=138) (s:=(-1186)) (t:=(-21843)) (by decide +kernel) s28871x0_2 p28871x0_5 (by decide +kernel))
private theorem g28871 : Mixed 28872 28879 := from_sparse (skip_interval (n:=7) (w:=0x88604018081a08) (by decide +kernel))
private theorem s28879x0_1 : Sum (candidate 28879) 1 192 (-498) := checked (by decide +kernel)
private theorem s28879x1_2 : Sum (candidate 28879) 193 53 (-655) := checked (by decide +kernel)
private theorem s28879x0_2 : Sum (candidate 28879) 1 245 (-1153) := join (a:=1) (n:=192) (m:=53) (z:=(-498)) (w:=(-655)) s28879x0_1 s28879x1_2
private theorem p28879x0_1 : Sum (page 28879) 0 32 31833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28879x1_2 : Sum (page 28879) 32 32 (-25630) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28879x0_2 : Sum (page 28879) 0 64 6203 := join (a:=0) (n:=32) (m:=32) (z:=31833) (w:=(-25630)) p28879x0_1 p28879x1_2
private theorem p28879x2_3 : Sum (page 28879) 64 32 (-32754) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28879x3_4 : Sum (page 28879) 96 32 23254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28879x4_5 : Sum (page 28879) 128 10 (-18579) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28879x3_5 : Sum (page 28879) 96 42 4675 := join (a:=96) (n:=32) (m:=10) (z:=23254) (w:=(-18579)) p28879x3_4 p28879x4_5
private theorem p28879x2_5 : Sum (page 28879) 64 74 (-28079) := join (a:=64) (n:=32) (m:=42) (z:=(-32754)) (w:=4675) p28879x2_3 p28879x3_5
private theorem p28879x0_5 : Sum (page 28879) 0 138 (-21876) := join (a:=0) (n:=64) (m:=74) (z:=6203) (w:=(-28079)) p28879x0_2 p28879x2_5
private theorem r28879 : Mixed 28879 28880 := rect_one (certify (K:=245) (blocks:=138) (s:=(-1153)) (t:=(-21876)) (by decide +kernel) s28879x0_2 p28879x0_5 (by decide +kernel))
private theorem g28879 : Mixed 28880 28901 := from_sparse (skip_interval (n:=21) (w:=0x4048081620028080604538080e08018080a04088081210) (by decide +kernel))
private theorem s28901x0_1 : Sum (candidate 28901) 1 192 (-295) := checked (by decide +kernel)
private theorem s28901x1_2 : Sum (candidate 28901) 193 52 (-640) := checked (by decide +kernel)
private theorem s28901x0_2 : Sum (candidate 28901) 1 244 (-935) := join (a:=1) (n:=192) (m:=52) (z:=(-295)) (w:=(-640)) s28901x0_1 s28901x1_2
private theorem p28901x0_1 : Sum (page 28901) 0 32 31837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28901x1_2 : Sum (page 28901) 32 32 (-25652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28901x0_2 : Sum (page 28901) 0 64 6185 := join (a:=0) (n:=32) (m:=32) (z:=31837) (w:=(-25652)) p28901x0_1 p28901x1_2
private theorem p28901x2_3 : Sum (page 28901) 64 32 (-32827) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28901x3_4 : Sum (page 28901) 96 32 23204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28901x4_5 : Sum (page 28901) 128 10 (-18562) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28901x3_5 : Sum (page 28901) 96 42 4642 := join (a:=96) (n:=32) (m:=10) (z:=23204) (w:=(-18562)) p28901x3_4 p28901x4_5
private theorem p28901x2_5 : Sum (page 28901) 64 74 (-28185) := join (a:=64) (n:=32) (m:=42) (z:=(-32827)) (w:=4642) p28901x2_3 p28901x3_5
private theorem p28901x0_5 : Sum (page 28901) 0 138 (-22000) := join (a:=0) (n:=64) (m:=74) (z:=6185) (w:=(-28185)) p28901x0_2 p28901x2_5
private theorem r28901 : Mixed 28901 28902 := rect_one (certify (K:=244) (blocks:=138) (s:=(-935)) (t:=(-22000)) (by decide +kernel) s28901x0_2 p28901x0_5 (by decide +kernel))
private theorem g28901 : Mixed 28902 28909 := from_sparse (skip_interval (n:=7) (w:=0x111202018200e02) (by decide +kernel))
private theorem s28909x0_1 : Sum (candidate 28909) 1 192 (-363) := checked (by decide +kernel)
private theorem s28909x1_2 : Sum (candidate 28909) 193 52 (-661) := checked (by decide +kernel)
private theorem s28909x0_2 : Sum (candidate 28909) 1 244 (-1024) := join (a:=1) (n:=192) (m:=52) (z:=(-363)) (w:=(-661)) s28909x0_1 s28909x1_2
private theorem p28909x0_1 : Sum (page 28909) 0 32 31864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28909x1_2 : Sum (page 28909) 32 32 (-25572) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28909x0_2 : Sum (page 28909) 0 64 6292 := join (a:=0) (n:=32) (m:=32) (z:=31864) (w:=(-25572)) p28909x0_1 p28909x1_2
private theorem p28909x2_3 : Sum (page 28909) 64 32 (-32840) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28909x3_4 : Sum (page 28909) 96 32 23187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28909x4_5 : Sum (page 28909) 128 10 (-18550) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28909x3_5 : Sum (page 28909) 96 42 4637 := join (a:=96) (n:=32) (m:=10) (z:=23187) (w:=(-18550)) p28909x3_4 p28909x4_5
private theorem p28909x2_5 : Sum (page 28909) 64 74 (-28203) := join (a:=64) (n:=32) (m:=42) (z:=(-32840)) (w:=4637) p28909x2_3 p28909x3_5
private theorem p28909x0_5 : Sum (page 28909) 0 138 (-21911) := join (a:=0) (n:=64) (m:=74) (z:=6292) (w:=(-28203)) p28909x0_2 p28909x2_5
private theorem r28909 : Mixed 28909 28910 := rect_one (certify (K:=244) (blocks:=138) (s:=(-1024)) (t:=(-21911)) (by decide +kernel) s28909x0_2 p28909x0_5 (by decide +kernel))
private theorem g28909 : Mixed 28910 28921 := from_sparse (skip_interval (n:=11) (w:=0x20f2023b8100a020e8400602) (by decide +kernel))
private theorem s28921x0_1 : Sum (candidate 28921) 1 192 (-365) := checked (by decide +kernel)
private theorem s28921x1_2 : Sum (candidate 28921) 193 52 (-667) := checked (by decide +kernel)
private theorem s28921x0_2 : Sum (candidate 28921) 1 244 (-1032) := join (a:=1) (n:=192) (m:=52) (z:=(-365)) (w:=(-667)) s28921x0_1 s28921x1_2
private theorem p28921x0_1 : Sum (page 28921) 0 32 31850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28921x1_2 : Sum (page 28921) 32 32 (-25710) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28921x0_2 : Sum (page 28921) 0 64 6140 := join (a:=0) (n:=32) (m:=32) (z:=31850) (w:=(-25710)) p28921x0_1 p28921x1_2
private theorem p28921x2_3 : Sum (page 28921) 64 32 (-32714) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28921x3_4 : Sum (page 28921) 96 32 23211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28921x4_5 : Sum (page 28921) 128 10 (-18540) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28921x3_5 : Sum (page 28921) 96 42 4671 := join (a:=96) (n:=32) (m:=10) (z:=23211) (w:=(-18540)) p28921x3_4 p28921x4_5
private theorem p28921x2_5 : Sum (page 28921) 64 74 (-28043) := join (a:=64) (n:=32) (m:=42) (z:=(-32714)) (w:=4671) p28921x2_3 p28921x3_5
private theorem p28921x0_5 : Sum (page 28921) 0 138 (-21903) := join (a:=0) (n:=64) (m:=74) (z:=6140) (w:=(-28043)) p28921x0_2 p28921x2_5
private theorem r28921 : Mixed 28921 28922 := rect_one (certify (K:=244) (blocks:=138) (s:=(-1032)) (t:=(-21903)) (by decide +kernel) s28921x0_2 p28921x0_5 (by decide +kernel))
private theorem g28921 : Mixed 28922 28927 := from_sparse (skip_interval (n:=5) (w:=0x20c8100602) (by decide +kernel))
private theorem s28927x0_1 : Sum (candidate 28927) 1 192 (-368) := checked (by decide +kernel)
private theorem s28927x1_2 : Sum (candidate 28927) 193 52 (-723) := checked (by decide +kernel)
private theorem s28927x0_2 : Sum (candidate 28927) 1 244 (-1091) := join (a:=1) (n:=192) (m:=52) (z:=(-368)) (w:=(-723)) s28927x0_1 s28927x1_2
private theorem p28927x0_1 : Sum (page 28927) 0 32 31798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28927x1_2 : Sum (page 28927) 32 32 (-25648) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28927x0_2 : Sum (page 28927) 0 64 6150 := join (a:=0) (n:=32) (m:=32) (z:=31798) (w:=(-25648)) p28927x0_1 p28927x1_2
private theorem p28927x2_3 : Sum (page 28927) 64 32 (-32678) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28927x3_4 : Sum (page 28927) 96 32 23216 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28927x4_5 : Sum (page 28927) 128 10 (-18532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28927x3_5 : Sum (page 28927) 96 42 4684 := join (a:=96) (n:=32) (m:=10) (z:=23216) (w:=(-18532)) p28927x3_4 p28927x4_5
private theorem p28927x2_5 : Sum (page 28927) 64 74 (-27994) := join (a:=64) (n:=32) (m:=42) (z:=(-32678)) (w:=4684) p28927x2_3 p28927x3_5
private theorem p28927x0_5 : Sum (page 28927) 0 138 (-21844) := join (a:=0) (n:=64) (m:=74) (z:=6150) (w:=(-27994)) p28927x0_2 p28927x2_5
private theorem r28927 : Mixed 28927 28928 := rect_one (certify (K:=244) (blocks:=138) (s:=(-1091)) (t:=(-21844)) (by decide +kernel) s28927x0_2 p28927x0_5 (by decide +kernel))
private theorem g28927 : Mixed 28928 28933 := from_sparse (skip_interval (n:=5) (w:=0x4038080671) (by decide +kernel))
private theorem s28933x0_1 : Sum (candidate 28933) 1 192 (-371) := checked (by decide +kernel)
private theorem s28933x1_2 : Sum (candidate 28933) 193 52 (-752) := checked (by decide +kernel)
private theorem s28933x0_2 : Sum (candidate 28933) 1 244 (-1123) := join (a:=1) (n:=192) (m:=52) (z:=(-371)) (w:=(-752)) s28933x0_1 s28933x1_2
private theorem p28933x0_1 : Sum (page 28933) 0 32 31834 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28933x1_2 : Sum (page 28933) 32 32 (-25690) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28933x0_2 : Sum (page 28933) 0 64 6144 := join (a:=0) (n:=32) (m:=32) (z:=31834) (w:=(-25690)) p28933x0_1 p28933x1_2
private theorem p28933x2_3 : Sum (page 28933) 64 32 (-32700) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28933x3_4 : Sum (page 28933) 96 32 23261 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28933x4_5 : Sum (page 28933) 128 10 (-18517) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28933x3_5 : Sum (page 28933) 96 42 4744 := join (a:=96) (n:=32) (m:=10) (z:=23261) (w:=(-18517)) p28933x3_4 p28933x4_5
private theorem p28933x2_5 : Sum (page 28933) 64 74 (-27956) := join (a:=64) (n:=32) (m:=42) (z:=(-32700)) (w:=4744) p28933x2_3 p28933x3_5
private theorem p28933x0_5 : Sum (page 28933) 0 138 (-21812) := join (a:=0) (n:=64) (m:=74) (z:=6144) (w:=(-27956)) p28933x0_2 p28933x2_5
private theorem r28933 : Mixed 28933 28934 := rect_one (certify (K:=244) (blocks:=138) (s:=(-1123)) (t:=(-21812)) (by decide +kernel) s28933x0_2 p28933x0_5 (by decide +kernel))
private theorem g28933 : Mixed 28934 28949 := from_sparse (skip_interval (n:=15) (w:=0x10060202840ce02018105602098201202) (by decide +kernel))
private theorem s28949x0_1 : Sum (candidate 28949) 1 192 (-249) := checked (by decide +kernel)
private theorem s28949x1_2 : Sum (candidate 28949) 193 52 (-785) := checked (by decide +kernel)
private theorem s28949x0_2 : Sum (candidate 28949) 1 244 (-1034) := join (a:=1) (n:=192) (m:=52) (z:=(-249)) (w:=(-785)) s28949x0_1 s28949x1_2
private theorem p28949x0_1 : Sum (page 28949) 0 32 31801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28949x1_2 : Sum (page 28949) 32 32 (-25647) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28949x0_2 : Sum (page 28949) 0 64 6154 := join (a:=0) (n:=32) (m:=32) (z:=31801) (w:=(-25647)) p28949x0_1 p28949x1_2
private theorem p28949x2_3 : Sum (page 28949) 64 32 (-32717) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28949x3_4 : Sum (page 28949) 96 32 23198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28949x4_5 : Sum (page 28949) 128 10 (-18536) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28949x3_5 : Sum (page 28949) 96 42 4662 := join (a:=96) (n:=32) (m:=10) (z:=23198) (w:=(-18536)) p28949x3_4 p28949x4_5
private theorem p28949x2_5 : Sum (page 28949) 64 74 (-28055) := join (a:=64) (n:=32) (m:=42) (z:=(-32717)) (w:=4662) p28949x2_3 p28949x3_5
private theorem p28949x0_5 : Sum (page 28949) 0 138 (-21901) := join (a:=0) (n:=64) (m:=74) (z:=6154) (w:=(-28055)) p28949x0_2 p28949x2_5
private theorem r28949 : Mixed 28949 28950 := rect_one (certify (K:=244) (blocks:=138) (s:=(-1034)) (t:=(-21901)) (by decide +kernel) s28949x0_2 p28949x0_5 (by decide +kernel))
private theorem g28949 : Mixed 28950 28961 := from_sparse (skip_interval (n:=11) (w:=0x8006020b8100a02048201a02) (by decide +kernel))
private theorem s28961x0_1 : Sum (candidate 28961) 1 192 (-347) := checked (by decide +kernel)
private theorem s28961x1_2 : Sum (candidate 28961) 193 52 (-793) := checked (by decide +kernel)
private theorem s28961x0_2 : Sum (candidate 28961) 1 244 (-1140) := join (a:=1) (n:=192) (m:=52) (z:=(-347)) (w:=(-793)) s28961x0_1 s28961x1_2
private theorem p28961x0_1 : Sum (page 28961) 0 32 31812 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28961x1_2 : Sum (page 28961) 32 32 (-25584) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28961x0_2 : Sum (page 28961) 0 64 6228 := join (a:=0) (n:=32) (m:=32) (z:=31812) (w:=(-25584)) p28961x0_1 p28961x1_2
private theorem p28961x2_3 : Sum (page 28961) 64 32 (-32713) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28961x3_4 : Sum (page 28961) 96 32 23239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28961x4_5 : Sum (page 28961) 128 10 (-18549) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28961x3_5 : Sum (page 28961) 96 42 4690 := join (a:=96) (n:=32) (m:=10) (z:=23239) (w:=(-18549)) p28961x3_4 p28961x4_5
private theorem p28961x2_5 : Sum (page 28961) 64 74 (-28023) := join (a:=64) (n:=32) (m:=42) (z:=(-32713)) (w:=4690) p28961x2_3 p28961x3_5
private theorem p28961x0_5 : Sum (page 28961) 0 138 (-21795) := join (a:=0) (n:=64) (m:=74) (z:=6228) (w:=(-28023)) p28961x0_2 p28961x2_5
private theorem r28961 : Mixed 28961 28962 := rect_one (certify (K:=244) (blocks:=138) (s:=(-1140)) (t:=(-21795)) (by decide +kernel) s28961x0_2 p28961x0_5 (by decide +kernel))
private theorem g28961 : Mixed 28962 28979 := from_sparse (skip_interval (n:=17) (w:=0x20184032020381036021d820a602018101602) (by decide +kernel))
private theorem s28979x0_1 : Sum (candidate 28979) 1 192 (-298) := checked (by decide +kernel)
private theorem s28979x1_2 : Sum (candidate 28979) 193 52 (-751) := checked (by decide +kernel)
private theorem s28979x0_2 : Sum (candidate 28979) 1 244 (-1049) := join (a:=1) (n:=192) (m:=52) (z:=(-298)) (w:=(-751)) s28979x0_1 s28979x1_2
private theorem p28979x0_1 : Sum (page 28979) 0 32 31741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28979x1_2 : Sum (page 28979) 32 32 (-25607) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28979x0_2 : Sum (page 28979) 0 64 6134 := join (a:=0) (n:=32) (m:=32) (z:=31741) (w:=(-25607)) p28979x0_1 p28979x1_2
private theorem p28979x2_3 : Sum (page 28979) 64 32 (-32670) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28979x3_4 : Sum (page 28979) 96 32 23170 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28979x4_5 : Sum (page 28979) 128 10 (-18520) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28979x3_5 : Sum (page 28979) 96 42 4650 := join (a:=96) (n:=32) (m:=10) (z:=23170) (w:=(-18520)) p28979x3_4 p28979x4_5
private theorem p28979x2_5 : Sum (page 28979) 64 74 (-28020) := join (a:=64) (n:=32) (m:=42) (z:=(-32670)) (w:=4650) p28979x2_3 p28979x3_5
private theorem p28979x0_5 : Sum (page 28979) 0 138 (-21886) := join (a:=0) (n:=64) (m:=74) (z:=6134) (w:=(-28020)) p28979x0_2 p28979x2_5
private theorem r28979 : Mixed 28979 28980 := rect_one (certify (K:=244) (blocks:=138) (s:=(-1049)) (t:=(-21886)) (by decide +kernel) s28979x0_2 p28979x0_5 (by decide +kernel))
private theorem g28979 : Mixed 28980 29009 := from_sparse (skip_interval (n:=29) (w:=0x10048080a0406808060817808d604018089e401a8081204038080a08018089204) (by decide +kernel))
private theorem s29009x0_1 : Sum (candidate 29009) 1 192 (-343) := checked (by decide +kernel)
private theorem s29009x1_2 : Sum (candidate 29009) 193 51 (-639) := checked (by decide +kernel)
private theorem s29009x0_2 : Sum (candidate 29009) 1 243 (-982) := join (a:=1) (n:=192) (m:=51) (z:=(-343)) (w:=(-639)) s29009x0_1 s29009x1_2
private theorem p29009x0_1 : Sum (page 29009) 0 32 31784 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29009x1_2 : Sum (page 29009) 32 32 (-25607) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29009x0_2 : Sum (page 29009) 0 64 6177 := join (a:=0) (n:=32) (m:=32) (z:=31784) (w:=(-25607)) p29009x0_1 p29009x1_2
private theorem p29009x2_3 : Sum (page 29009) 64 32 (-32694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29009x3_4 : Sum (page 29009) 96 32 23118 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29009x4_5 : Sum (page 29009) 128 10 (-18460) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29009x3_5 : Sum (page 29009) 96 42 4658 := join (a:=96) (n:=32) (m:=10) (z:=23118) (w:=(-18460)) p29009x3_4 p29009x4_5
private theorem p29009x2_5 : Sum (page 29009) 64 74 (-28036) := join (a:=64) (n:=32) (m:=42) (z:=(-32694)) (w:=4658) p29009x2_3 p29009x3_5
private theorem p29009x0_5 : Sum (page 29009) 0 138 (-21859) := join (a:=0) (n:=64) (m:=74) (z:=6177) (w:=(-28036)) p29009x0_2 p29009x2_5
private theorem r29009 : Mixed 29009 29010 := rect_one (certify (K:=243) (blocks:=138) (s:=(-982)) (t:=(-21859)) (by decide +kernel) s29009x0_2 p29009x0_5 (by decide +kernel))
private theorem g29009 : Mixed 29010 29017 := from_sparse (skip_interval (n:=7) (w:=0x200a02018108602) (by decide +kernel))
private theorem s29017x0_1 : Sum (candidate 29017) 1 192 (-277) := checked (by decide +kernel)
private theorem s29017x1_2 : Sum (candidate 29017) 193 51 (-670) := checked (by decide +kernel)
private theorem s29017x0_2 : Sum (candidate 29017) 1 243 (-947) := join (a:=1) (n:=192) (m:=51) (z:=(-277)) (w:=(-670)) s29017x0_1 s29017x1_2
private theorem p29017x0_1 : Sum (page 29017) 0 32 31697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29017x1_2 : Sum (page 29017) 32 32 (-25540) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29017x0_2 : Sum (page 29017) 0 64 6157 := join (a:=0) (n:=32) (m:=32) (z:=31697) (w:=(-25540)) p29017x0_1 p29017x1_2
private theorem p29017x2_3 : Sum (page 29017) 64 32 (-32645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29017x3_4 : Sum (page 29017) 96 32 23106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29017x4_5 : Sum (page 29017) 128 10 (-18512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29017x3_5 : Sum (page 29017) 96 42 4594 := join (a:=96) (n:=32) (m:=10) (z:=23106) (w:=(-18512)) p29017x3_4 p29017x4_5
private theorem p29017x2_5 : Sum (page 29017) 64 74 (-28051) := join (a:=64) (n:=32) (m:=42) (z:=(-32645)) (w:=4594) p29017x2_3 p29017x3_5
private theorem p29017x0_5 : Sum (page 29017) 0 138 (-21894) := join (a:=0) (n:=64) (m:=74) (z:=6157) (w:=(-28051)) p29017x0_2 p29017x2_5
private theorem r29017 : Mixed 29017 29018 := rect_one (certify (K:=243) (blocks:=138) (s:=(-947)) (t:=(-21894)) (by decide +kernel) s29017x0_2 p29017x0_5 (by decide +kernel))
private theorem g29017 : Mixed 29018 29021 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s29021x0_1 : Sum (candidate 29021) 1 192 (-246) := checked (by decide +kernel)
private theorem s29021x1_2 : Sum (candidate 29021) 193 51 (-682) := checked (by decide +kernel)
private theorem s29021x0_2 : Sum (candidate 29021) 1 243 (-928) := join (a:=1) (n:=192) (m:=51) (z:=(-246)) (w:=(-682)) s29021x0_1 s29021x1_2
private theorem p29021x0_1 : Sum (page 29021) 0 32 31685 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29021x1_2 : Sum (page 29021) 32 32 (-25555) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29021x0_2 : Sum (page 29021) 0 64 6130 := join (a:=0) (n:=32) (m:=32) (z:=31685) (w:=(-25555)) p29021x0_1 p29021x1_2
private theorem p29021x2_3 : Sum (page 29021) 64 32 (-32664) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29021x3_4 : Sum (page 29021) 96 32 23102 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29021x4_5 : Sum (page 29021) 128 10 (-18481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29021x3_5 : Sum (page 29021) 96 42 4621 := join (a:=96) (n:=32) (m:=10) (z:=23102) (w:=(-18481)) p29021x3_4 p29021x4_5
private theorem p29021x2_5 : Sum (page 29021) 64 74 (-28043) := join (a:=64) (n:=32) (m:=42) (z:=(-32664)) (w:=4621) p29021x2_3 p29021x3_5
private theorem p29021x0_5 : Sum (page 29021) 0 138 (-21913) := join (a:=0) (n:=64) (m:=74) (z:=6130) (w:=(-28043)) p29021x0_2 p29021x2_5
private theorem r29021 : Mixed 29021 29022 := rect_one (certify (K:=243) (blocks:=138) (s:=(-928)) (t:=(-21913)) (by decide +kernel) s29021x0_2 p29021x0_5 (by decide +kernel))
private theorem g29021 : Mixed 29022 29023 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s29023x0_1 : Sum (candidate 29023) 1 192 (-289) := checked (by decide +kernel)
private theorem s29023x1_2 : Sum (candidate 29023) 193 51 (-683) := checked (by decide +kernel)
private theorem s29023x0_2 : Sum (candidate 29023) 1 243 (-972) := join (a:=1) (n:=192) (m:=51) (z:=(-289)) (w:=(-683)) s29023x0_1 s29023x1_2
private theorem p29023x0_1 : Sum (page 29023) 0 32 31719 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29023x1_2 : Sum (page 29023) 32 32 (-25568) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29023x0_2 : Sum (page 29023) 0 64 6151 := join (a:=0) (n:=32) (m:=32) (z:=31719) (w:=(-25568)) p29023x0_1 p29023x1_2
private theorem p29023x2_3 : Sum (page 29023) 64 32 (-32680) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29023x3_4 : Sum (page 29023) 96 32 23127 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29023x4_5 : Sum (page 29023) 128 10 (-18467) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29023x3_5 : Sum (page 29023) 96 42 4660 := join (a:=96) (n:=32) (m:=10) (z:=23127) (w:=(-18467)) p29023x3_4 p29023x4_5
private theorem p29023x2_5 : Sum (page 29023) 64 74 (-28020) := join (a:=64) (n:=32) (m:=42) (z:=(-32680)) (w:=4660) p29023x2_3 p29023x3_5
private theorem p29023x0_5 : Sum (page 29023) 0 138 (-21869) := join (a:=0) (n:=64) (m:=74) (z:=6151) (w:=(-28020)) p29023x0_2 p29023x2_5
private theorem r29023 : Mixed 29023 29024 := rect_one (certify (K:=243) (blocks:=138) (s:=(-972)) (t:=(-21869)) (by decide +kernel) s29023x0_2 p29023x0_5 (by decide +kernel))
private theorem g29023 : Mixed 29024 29027 := from_sparse (skip_interval (n:=3) (w:=0x83620) (by decide +kernel))
private theorem s29027x0_1 : Sum (candidate 29027) 1 192 (-279) := checked (by decide +kernel)
private theorem s29027x1_2 : Sum (candidate 29027) 193 51 (-677) := checked (by decide +kernel)
private theorem s29027x0_2 : Sum (candidate 29027) 1 243 (-956) := join (a:=1) (n:=192) (m:=51) (z:=(-279)) (w:=(-677)) s29027x0_1 s29027x1_2
private theorem p29027x0_1 : Sum (page 29027) 0 32 31718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29027x1_2 : Sum (page 29027) 32 32 (-25535) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29027x0_2 : Sum (page 29027) 0 64 6183 := join (a:=0) (n:=32) (m:=32) (z:=31718) (w:=(-25535)) p29027x0_1 p29027x1_2
private theorem p29027x2_3 : Sum (page 29027) 64 32 (-32747) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29027x3_4 : Sum (page 29027) 96 32 23113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29027x4_5 : Sum (page 29027) 128 10 (-18434) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29027x3_5 : Sum (page 29027) 96 42 4679 := join (a:=96) (n:=32) (m:=10) (z:=23113) (w:=(-18434)) p29027x3_4 p29027x4_5
private theorem p29027x2_5 : Sum (page 29027) 64 74 (-28068) := join (a:=64) (n:=32) (m:=42) (z:=(-32747)) (w:=4679) p29027x2_3 p29027x3_5
private theorem p29027x0_5 : Sum (page 29027) 0 138 (-21885) := join (a:=0) (n:=64) (m:=74) (z:=6183) (w:=(-28068)) p29027x0_2 p29027x2_5
private theorem r29027 : Mixed 29027 29028 := rect_one (certify (K:=243) (blocks:=138) (s:=(-956)) (t:=(-21885)) (by decide +kernel) s29027x0_2 p29027x0_5 (by decide +kernel))
private theorem g29027 : Mixed 29028 29033 := from_sparse (skip_interval (n:=5) (w:=0x8018080e04) (by decide +kernel))
private theorem s29033x0_1 : Sum (candidate 29033) 1 192 (-313) := checked (by decide +kernel)
private theorem s29033x1_2 : Sum (candidate 29033) 193 51 (-735) := checked (by decide +kernel)
private theorem s29033x0_2 : Sum (candidate 29033) 1 243 (-1048) := join (a:=1) (n:=192) (m:=51) (z:=(-313)) (w:=(-735)) s29033x0_1 s29033x1_2
private theorem p29033x0_1 : Sum (page 29033) 0 32 31731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29033x1_2 : Sum (page 29033) 32 32 (-25621) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29033x0_2 : Sum (page 29033) 0 64 6110 := join (a:=0) (n:=32) (m:=32) (z:=31731) (w:=(-25621)) p29033x0_1 p29033x1_2
private theorem p29033x2_3 : Sum (page 29033) 64 32 (-32592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29033x3_4 : Sum (page 29033) 96 32 23141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29033x4_5 : Sum (page 29033) 128 10 (-18452) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29033x3_5 : Sum (page 29033) 96 42 4689 := join (a:=96) (n:=32) (m:=10) (z:=23141) (w:=(-18452)) p29033x3_4 p29033x4_5
private theorem p29033x2_5 : Sum (page 29033) 64 74 (-27903) := join (a:=64) (n:=32) (m:=42) (z:=(-32592)) (w:=4689) p29033x2_3 p29033x3_5
private theorem p29033x0_5 : Sum (page 29033) 0 138 (-21793) := join (a:=0) (n:=64) (m:=74) (z:=6110) (w:=(-27903)) p29033x0_2 p29033x2_5
private theorem r29033 : Mixed 29033 29034 := rect_one (certify (K:=243) (blocks:=138) (s:=(-1048)) (t:=(-21793)) (by decide +kernel) s29033x0_2 p29033x0_5 (by decide +kernel))
private theorem g29033 : Mixed 29034 29059 := from_sparse (skip_interval (n:=25) (w:=0x218a000602088101602018203e02028101202388408e02018100a02) (by decide +kernel))
private theorem s29059x0_1 : Sum (candidate 29059) 1 192 (-326) := checked (by decide +kernel)
private theorem s29059x1_2 : Sum (candidate 29059) 193 51 (-776) := checked (by decide +kernel)
private theorem s29059x0_2 : Sum (candidate 29059) 1 243 (-1102) := join (a:=1) (n:=192) (m:=51) (z:=(-326)) (w:=(-776)) s29059x0_1 s29059x1_2
private theorem p29059x0_1 : Sum (page 29059) 0 32 31715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29059x1_2 : Sum (page 29059) 32 32 (-25530) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29059x0_2 : Sum (page 29059) 0 64 6185 := join (a:=0) (n:=32) (m:=32) (z:=31715) (w:=(-25530)) p29059x0_1 p29059x1_2
private theorem p29059x2_3 : Sum (page 29059) 64 32 (-32582) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29059x3_4 : Sum (page 29059) 96 32 23129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29059x4_5 : Sum (page 29059) 128 10 (-18471) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29059x3_5 : Sum (page 29059) 96 42 4658 := join (a:=96) (n:=32) (m:=10) (z:=23129) (w:=(-18471)) p29059x3_4 p29059x4_5
private theorem p29059x2_5 : Sum (page 29059) 64 74 (-27924) := join (a:=64) (n:=32) (m:=42) (z:=(-32582)) (w:=4658) p29059x2_3 p29059x3_5
private theorem p29059x0_5 : Sum (page 29059) 0 138 (-21739) := join (a:=0) (n:=64) (m:=74) (z:=6185) (w:=(-27924)) p29059x0_2 p29059x2_5
private theorem r29059 : Mixed 29059 29060 := rect_one (certify (K:=243) (blocks:=138) (s:=(-1102)) (t:=(-21739)) (by decide +kernel) s29059x0_2 p29059x0_5 (by decide +kernel))
private theorem g29059 : Mixed 29060 29063 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s29063x0_1 : Sum (candidate 29063) 1 192 (-308) := checked (by decide +kernel)
private theorem s29063x1_2 : Sum (candidate 29063) 193 51 (-764) := checked (by decide +kernel)
private theorem s29063x0_2 : Sum (candidate 29063) 1 243 (-1072) := join (a:=1) (n:=192) (m:=51) (z:=(-308)) (w:=(-764)) s29063x0_1 s29063x1_2
private theorem p29063x0_1 : Sum (page 29063) 0 32 31656 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29063x1_2 : Sum (page 29063) 32 32 (-25560) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29063x0_2 : Sum (page 29063) 0 64 6096 := join (a:=0) (n:=32) (m:=32) (z:=31656) (w:=(-25560)) p29063x0_1 p29063x1_2
private theorem p29063x2_3 : Sum (page 29063) 64 32 (-32567) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29063x3_4 : Sum (page 29063) 96 32 23171 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29063x4_5 : Sum (page 29063) 128 10 (-18469) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29063x3_5 : Sum (page 29063) 96 42 4702 := join (a:=96) (n:=32) (m:=10) (z:=23171) (w:=(-18469)) p29063x3_4 p29063x4_5
private theorem p29063x2_5 : Sum (page 29063) 64 74 (-27865) := join (a:=64) (n:=32) (m:=42) (z:=(-32567)) (w:=4702) p29063x2_3 p29063x3_5
private theorem p29063x0_5 : Sum (page 29063) 0 138 (-21769) := join (a:=0) (n:=64) (m:=74) (z:=6096) (w:=(-27865)) p29063x0_2 p29063x2_5
private theorem r29063 : Mixed 29063 29064 := rect_one (certify (K:=243) (blocks:=138) (s:=(-1072)) (t:=(-21769)) (by decide +kernel) s29063x0_2 p29063x0_5 (by decide +kernel))
private theorem g29063 : Mixed 29064 29077 := from_sparse (skip_interval (n:=13) (w:=0x40c8080610038085204018080a08) (by decide +kernel))
private theorem s29077x0_1 : Sum (candidate 29077) 1 192 (-236) := checked (by decide +kernel)
private theorem s29077x1_2 : Sum (candidate 29077) 193 51 (-854) := checked (by decide +kernel)
private theorem s29077x0_2 : Sum (candidate 29077) 1 243 (-1090) := join (a:=1) (n:=192) (m:=51) (z:=(-236)) (w:=(-854)) s29077x0_1 s29077x1_2
private theorem p29077x0_1 : Sum (page 29077) 0 32 31699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29077x1_2 : Sum (page 29077) 32 32 (-25522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29077x0_2 : Sum (page 29077) 0 64 6177 := join (a:=0) (n:=32) (m:=32) (z:=31699) (w:=(-25522)) p29077x0_1 p29077x1_2
private theorem p29077x2_3 : Sum (page 29077) 64 32 (-32589) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29077x3_4 : Sum (page 29077) 96 32 23127 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29077x4_5 : Sum (page 29077) 128 10 (-18466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29077x3_5 : Sum (page 29077) 96 42 4661 := join (a:=96) (n:=32) (m:=10) (z:=23127) (w:=(-18466)) p29077x3_4 p29077x4_5
private theorem p29077x2_5 : Sum (page 29077) 64 74 (-27928) := join (a:=64) (n:=32) (m:=42) (z:=(-32589)) (w:=4661) p29077x2_3 p29077x3_5
private theorem p29077x0_5 : Sum (page 29077) 0 138 (-21751) := join (a:=0) (n:=64) (m:=74) (z:=6177) (w:=(-27928)) p29077x0_2 p29077x2_5
private theorem r29077 : Mixed 29077 29078 := rect_one (certify (K:=243) (blocks:=138) (s:=(-1090)) (t:=(-21751)) (by decide +kernel) s29077x0_2 p29077x0_5 (by decide +kernel))
private theorem g29077 : Mixed 29078 29101 := from_sparse (skip_interval (n:=23) (w:=0x100e02048200a0217810060209880220201810fe0206820a202) (by decide +kernel))
private theorem s29101x0_1 : Sum (candidate 29101) 1 192 (-175) := checked (by decide +kernel)
private theorem s29101x1_2 : Sum (candidate 29101) 193 51 (-792) := checked (by decide +kernel)
private theorem s29101x0_2 : Sum (candidate 29101) 1 243 (-967) := join (a:=1) (n:=192) (m:=51) (z:=(-175)) (w:=(-792)) s29101x0_1 s29101x1_2
private theorem p29101x0_1 : Sum (page 29101) 0 32 31643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29101x1_2 : Sum (page 29101) 32 32 (-25583) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29101x0_2 : Sum (page 29101) 0 64 6060 := join (a:=0) (n:=32) (m:=32) (z:=31643) (w:=(-25583)) p29101x0_1 p29101x1_2
private theorem p29101x2_3 : Sum (page 29101) 64 32 (-32548) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29101x3_4 : Sum (page 29101) 96 32 23061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29101x4_5 : Sum (page 29101) 128 10 (-18447) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29101x3_5 : Sum (page 29101) 96 42 4614 := join (a:=96) (n:=32) (m:=10) (z:=23061) (w:=(-18447)) p29101x3_4 p29101x4_5
private theorem p29101x2_5 : Sum (page 29101) 64 74 (-27934) := join (a:=64) (n:=32) (m:=42) (z:=(-32548)) (w:=4614) p29101x2_3 p29101x3_5
private theorem p29101x0_5 : Sum (page 29101) 0 138 (-21874) := join (a:=0) (n:=64) (m:=74) (z:=6060) (w:=(-27934)) p29101x0_2 p29101x2_5
private theorem r29101 : Mixed 29101 29102 := rect_one (certify (K:=243) (blocks:=138) (s:=(-967)) (t:=(-21874)) (by decide +kernel) s29101x0_2 p29101x0_5 (by decide +kernel))
private theorem g29101 : Mixed 29102 29123 := from_sparse (skip_interval (n:=21) (w:=0x2019004a02058101202038205602018101a02028400602) (by decide +kernel))
private theorem s29123x0_1 : Sum (candidate 29123) 1 192 (-442) := checked (by decide +kernel)
private theorem s29123x1_2 : Sum (candidate 29123) 193 50 (-755) := checked (by decide +kernel)
private theorem s29123x0_2 : Sum (candidate 29123) 1 242 (-1197) := join (a:=1) (n:=192) (m:=50) (z:=(-442)) (w:=(-755)) s29123x0_1 s29123x1_2
private theorem p29123x0_1 : Sum (page 29123) 0 32 31629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29123x1_2 : Sum (page 29123) 32 32 (-25389) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29123x0_2 : Sum (page 29123) 0 64 6240 := join (a:=0) (n:=32) (m:=32) (z:=31629) (w:=(-25389)) p29123x0_1 p29123x1_2
private theorem p29123x2_3 : Sum (page 29123) 64 32 (-32452) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29123x3_4 : Sum (page 29123) 96 32 23046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29123x4_5 : Sum (page 29123) 128 10 (-18384) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29123x3_5 : Sum (page 29123) 96 42 4662 := join (a:=96) (n:=32) (m:=10) (z:=23046) (w:=(-18384)) p29123x3_4 p29123x4_5
private theorem p29123x2_5 : Sum (page 29123) 64 74 (-27790) := join (a:=64) (n:=32) (m:=42) (z:=(-32452)) (w:=4662) p29123x2_3 p29123x3_5
private theorem p29123x0_5 : Sum (page 29123) 0 138 (-21550) := join (a:=0) (n:=64) (m:=74) (z:=6240) (w:=(-27790)) p29123x0_2 p29123x2_5
private theorem r29123 : Mixed 29123 29124 := rect_one (certify (K:=242) (blocks:=138) (s:=(-1197)) (t:=(-21550)) (by decide +kernel) s29123x0_2 p29123x0_5 (by decide +kernel))
private theorem g29123 : Mixed 29124 29129 := from_sparse (skip_interval (n:=5) (w:=0x801808fa04) (by decide +kernel))
private theorem s29129x0_1 : Sum (candidate 29129) 1 192 (-354) := checked (by decide +kernel)
private theorem s29129x1_2 : Sum (candidate 29129) 193 50 (-764) := checked (by decide +kernel)
private theorem s29129x0_2 : Sum (candidate 29129) 1 242 (-1118) := join (a:=1) (n:=192) (m:=50) (z:=(-354)) (w:=(-764)) s29129x0_1 s29129x1_2
private theorem p29129x0_1 : Sum (page 29129) 0 32 31622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29129x1_2 : Sum (page 29129) 32 32 (-25462) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29129x0_2 : Sum (page 29129) 0 64 6160 := join (a:=0) (n:=32) (m:=32) (z:=31622) (w:=(-25462)) p29129x0_1 p29129x1_2
private theorem p29129x2_3 : Sum (page 29129) 64 32 (-32467) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29129x3_4 : Sum (page 29129) 96 32 23101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29129x4_5 : Sum (page 29129) 128 10 (-18423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29129x3_5 : Sum (page 29129) 96 42 4678 := join (a:=96) (n:=32) (m:=10) (z:=23101) (w:=(-18423)) p29129x3_4 p29129x4_5
private theorem p29129x2_5 : Sum (page 29129) 64 74 (-27789) := join (a:=64) (n:=32) (m:=42) (z:=(-32467)) (w:=4678) p29129x2_3 p29129x3_5
private theorem p29129x0_5 : Sum (page 29129) 0 138 (-21629) := join (a:=0) (n:=64) (m:=74) (z:=6160) (w:=(-27789)) p29129x0_2 p29129x2_5
private theorem r29129 : Mixed 29129 29130 := rect_one (certify (K:=242) (blocks:=138) (s:=(-1118)) (t:=(-21629)) (by decide +kernel) s29129x0_2 p29129x0_5 (by decide +kernel))
private theorem g29129 : Mixed 29130 29131 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s29131x0_1 : Sum (candidate 29131) 1 192 (-342) := checked (by decide +kernel)
private theorem s29131x1_2 : Sum (candidate 29131) 193 50 (-732) := checked (by decide +kernel)
private theorem s29131x0_2 : Sum (candidate 29131) 1 242 (-1074) := join (a:=1) (n:=192) (m:=50) (z:=(-342)) (w:=(-732)) s29131x0_1 s29131x1_2
private theorem p29131x0_1 : Sum (page 29131) 0 32 31649 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29131x1_2 : Sum (page 29131) 32 32 (-25532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29131x0_2 : Sum (page 29131) 0 64 6117 := join (a:=0) (n:=32) (m:=32) (z:=31649) (w:=(-25532)) p29131x0_1 p29131x1_2
private theorem p29131x2_3 : Sum (page 29131) 64 32 (-32491) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29131x3_4 : Sum (page 29131) 96 32 23126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29131x4_5 : Sum (page 29131) 128 10 (-18425) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29131x3_5 : Sum (page 29131) 96 42 4701 := join (a:=96) (n:=32) (m:=10) (z:=23126) (w:=(-18425)) p29131x3_4 p29131x4_5
private theorem p29131x2_5 : Sum (page 29131) 64 74 (-27790) := join (a:=64) (n:=32) (m:=42) (z:=(-32491)) (w:=4701) p29131x2_3 p29131x3_5
private theorem p29131x0_5 : Sum (page 29131) 0 138 (-21673) := join (a:=0) (n:=64) (m:=74) (z:=6117) (w:=(-27790)) p29131x0_2 p29131x2_5
private theorem r29131 : Mixed 29131 29132 := rect_one (certify (K:=242) (blocks:=138) (s:=(-1074)) (t:=(-21673)) (by decide +kernel) s29131x0_2 p29131x0_5 (by decide +kernel))
private theorem g29131 : Mixed 29132 29137 := from_sparse (skip_interval (n:=5) (w:=0x10028083604) (by decide +kernel))
private theorem s29137x0_1 : Sum (candidate 29137) 1 192 (-268) := checked (by decide +kernel)
private theorem s29137x1_2 : Sum (candidate 29137) 193 50 (-724) := checked (by decide +kernel)
private theorem s29137x0_2 : Sum (candidate 29137) 1 242 (-992) := join (a:=1) (n:=192) (m:=50) (z:=(-268)) (w:=(-724)) s29137x0_1 s29137x1_2
private theorem p29137x0_1 : Sum (page 29137) 0 32 31625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29137x1_2 : Sum (page 29137) 32 32 (-25546) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29137x0_2 : Sum (page 29137) 0 64 6079 := join (a:=0) (n:=32) (m:=32) (z:=31625) (w:=(-25546)) p29137x0_1 p29137x1_2
private theorem p29137x2_3 : Sum (page 29137) 64 32 (-32509) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29137x3_4 : Sum (page 29137) 96 32 23080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29137x4_5 : Sum (page 29137) 128 10 (-18405) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29137x3_5 : Sum (page 29137) 96 42 4675 := join (a:=96) (n:=32) (m:=10) (z:=23080) (w:=(-18405)) p29137x3_4 p29137x4_5
private theorem p29137x2_5 : Sum (page 29137) 64 74 (-27834) := join (a:=64) (n:=32) (m:=42) (z:=(-32509)) (w:=4675) p29137x2_3 p29137x3_5
private theorem p29137x0_5 : Sum (page 29137) 0 138 (-21755) := join (a:=0) (n:=64) (m:=74) (z:=6079) (w:=(-27834)) p29137x0_2 p29137x2_5
private theorem r29137 : Mixed 29137 29138 := rect_one (certify (K:=242) (blocks:=138) (s:=(-992)) (t:=(-21755)) (by decide +kernel) s29137x0_2 p29137x0_5 (by decide +kernel))
private theorem g29137 : Mixed 29138 29147 := from_sparse (skip_interval (n:=9) (w:=0x2018212e02038100602) (by decide +kernel))
private theorem s29147x0_1 : Sum (candidate 29147) 1 192 (-329) := checked (by decide +kernel)
private theorem s29147x1_2 : Sum (candidate 29147) 193 50 (-732) := checked (by decide +kernel)
private theorem s29147x0_2 : Sum (candidate 29147) 1 242 (-1061) := join (a:=1) (n:=192) (m:=50) (z:=(-329)) (w:=(-732)) s29147x0_1 s29147x1_2
private theorem p29147x0_1 : Sum (page 29147) 0 32 31603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29147x1_2 : Sum (page 29147) 32 32 (-25446) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29147x0_2 : Sum (page 29147) 0 64 6157 := join (a:=0) (n:=32) (m:=32) (z:=31603) (w:=(-25446)) p29147x0_1 p29147x1_2
private theorem p29147x2_3 : Sum (page 29147) 64 32 (-32530) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29147x3_4 : Sum (page 29147) 96 32 23075 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29147x4_5 : Sum (page 29147) 128 10 (-18388) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29147x3_5 : Sum (page 29147) 96 42 4687 := join (a:=96) (n:=32) (m:=10) (z:=23075) (w:=(-18388)) p29147x3_4 p29147x4_5
private theorem p29147x2_5 : Sum (page 29147) 64 74 (-27843) := join (a:=64) (n:=32) (m:=42) (z:=(-32530)) (w:=4687) p29147x2_3 p29147x3_5
private theorem p29147x0_5 : Sum (page 29147) 0 138 (-21686) := join (a:=0) (n:=64) (m:=74) (z:=6157) (w:=(-27843)) p29147x0_2 p29147x2_5
private theorem r29147 : Mixed 29147 29148 := rect_one (certify (K:=242) (blocks:=138) (s:=(-1061)) (t:=(-21686)) (by decide +kernel) s29147x0_2 p29147x0_5 (by decide +kernel))
private theorem g29147 : Mixed 29148 29153 := from_sparse (skip_interval (n:=5) (w:=0x2004808ce04) (by decide +kernel))
private theorem s29153x0_1 : Sum (candidate 29153) 1 192 (-281) := checked (by decide +kernel)
private theorem s29153x1_2 : Sum (candidate 29153) 193 50 (-784) := checked (by decide +kernel)
private theorem s29153x0_2 : Sum (candidate 29153) 1 242 (-1065) := join (a:=1) (n:=192) (m:=50) (z:=(-281)) (w:=(-784)) s29153x0_1 s29153x1_2
private theorem p29153x0_1 : Sum (page 29153) 0 32 31603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29153x1_2 : Sum (page 29153) 32 32 (-25462) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29153x0_2 : Sum (page 29153) 0 64 6141 := join (a:=0) (n:=32) (m:=32) (z:=31603) (w:=(-25462)) p29153x0_1 p29153x1_2
private theorem p29153x2_3 : Sum (page 29153) 64 32 (-32475) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29153x3_4 : Sum (page 29153) 96 32 23041 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29153x4_5 : Sum (page 29153) 128 10 (-18389) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29153x3_5 : Sum (page 29153) 96 42 4652 := join (a:=96) (n:=32) (m:=10) (z:=23041) (w:=(-18389)) p29153x3_4 p29153x4_5
private theorem p29153x2_5 : Sum (page 29153) 64 74 (-27823) := join (a:=64) (n:=32) (m:=42) (z:=(-32475)) (w:=4652) p29153x2_3 p29153x3_5
private theorem p29153x0_5 : Sum (page 29153) 0 138 (-21682) := join (a:=0) (n:=64) (m:=74) (z:=6141) (w:=(-27823)) p29153x0_2 p29153x2_5
private theorem r29153 : Mixed 29153 29154 := rect_one (certify (K:=242) (blocks:=138) (s:=(-1065)) (t:=(-21682)) (by decide +kernel) s29153x0_2 p29153x0_5 (by decide +kernel))
private theorem g29153 : Mixed 29154 29167 := from_sparse (skip_interval (n:=13) (w:=0x20281006023c8201a02018100a02) (by decide +kernel))
private theorem s29167x0_1 : Sum (candidate 29167) 1 192 (-215) := checked (by decide +kernel)
private theorem s29167x1_2 : Sum (candidate 29167) 193 50 (-763) := checked (by decide +kernel)
private theorem s29167x0_2 : Sum (candidate 29167) 1 242 (-978) := join (a:=1) (n:=192) (m:=50) (z:=(-215)) (w:=(-763)) s29167x0_1 s29167x1_2
private theorem p29167x0_1 : Sum (page 29167) 0 32 31540 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29167x1_2 : Sum (page 29167) 32 32 (-25437) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29167x0_2 : Sum (page 29167) 0 64 6103 := join (a:=0) (n:=32) (m:=32) (z:=31540) (w:=(-25437)) p29167x0_1 p29167x1_2
private theorem p29167x2_3 : Sum (page 29167) 64 32 (-32523) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29167x3_4 : Sum (page 29167) 96 32 23030 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29167x4_5 : Sum (page 29167) 128 10 (-18379) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29167x3_5 : Sum (page 29167) 96 42 4651 := join (a:=96) (n:=32) (m:=10) (z:=23030) (w:=(-18379)) p29167x3_4 p29167x4_5
private theorem p29167x2_5 : Sum (page 29167) 64 74 (-27872) := join (a:=64) (n:=32) (m:=42) (z:=(-32523)) (w:=4651) p29167x2_3 p29167x3_5
private theorem p29167x0_5 : Sum (page 29167) 0 138 (-21769) := join (a:=0) (n:=64) (m:=74) (z:=6103) (w:=(-27872)) p29167x0_2 p29167x2_5
private theorem r29167 : Mixed 29167 29168 := rect_one (certify (K:=242) (blocks:=138) (s:=(-978)) (t:=(-21769)) (by decide +kernel) s29167x0_2 p29167x0_5 (by decide +kernel))
private theorem g29167 : Mixed 29168 29173 := from_sparse (skip_interval (n:=5) (w:=0x40f8081210) (by decide +kernel))
private theorem s29173x0_1 : Sum (candidate 29173) 1 192 (-158) := checked (by decide +kernel)
private theorem s29173x1_2 : Sum (candidate 29173) 193 50 (-800) := checked (by decide +kernel)
private theorem s29173x0_2 : Sum (candidate 29173) 1 242 (-958) := join (a:=1) (n:=192) (m:=50) (z:=(-158)) (w:=(-800)) s29173x0_1 s29173x1_2
private theorem p29173x0_1 : Sum (page 29173) 0 32 31621 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29173x1_2 : Sum (page 29173) 32 32 (-25442) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29173x0_2 : Sum (page 29173) 0 64 6179 := join (a:=0) (n:=32) (m:=32) (z:=31621) (w:=(-25442)) p29173x0_1 p29173x1_2
private theorem p29173x2_3 : Sum (page 29173) 64 32 (-32588) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29173x3_4 : Sum (page 29173) 96 32 23012 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29173x4_5 : Sum (page 29173) 128 10 (-18392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29173x3_5 : Sum (page 29173) 96 42 4620 := join (a:=96) (n:=32) (m:=10) (z:=23012) (w:=(-18392)) p29173x3_4 p29173x4_5
private theorem p29173x2_5 : Sum (page 29173) 64 74 (-27968) := join (a:=64) (n:=32) (m:=42) (z:=(-32588)) (w:=4620) p29173x2_3 p29173x3_5
private theorem p29173x0_5 : Sum (page 29173) 0 138 (-21789) := join (a:=0) (n:=64) (m:=74) (z:=6179) (w:=(-27968)) p29173x0_2 p29173x2_5
private theorem r29173 : Mixed 29173 29174 := rect_one (certify (K:=242) (blocks:=138) (s:=(-958)) (t:=(-21789)) (by decide +kernel) s29173x0_2 p29173x0_5 (by decide +kernel))
private theorem g29173 : Mixed 29174 29179 := from_sparse (skip_interval (n:=5) (w:=0x2518200602) (by decide +kernel))
private theorem s29179x0_1 : Sum (candidate 29179) 1 192 (-203) := checked (by decide +kernel)
private theorem s29179x1_2 : Sum (candidate 29179) 193 50 (-816) := checked (by decide +kernel)
private theorem s29179x0_2 : Sum (candidate 29179) 1 242 (-1019) := join (a:=1) (n:=192) (m:=50) (z:=(-203)) (w:=(-816)) s29179x0_1 s29179x1_2
private theorem p29179x0_1 : Sum (page 29179) 0 32 31556 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29179x1_2 : Sum (page 29179) 32 32 (-25455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29179x0_2 : Sum (page 29179) 0 64 6101 := join (a:=0) (n:=32) (m:=32) (z:=31556) (w:=(-25455)) p29179x0_1 p29179x1_2
private theorem p29179x2_3 : Sum (page 29179) 64 32 (-32488) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29179x3_4 : Sum (page 29179) 96 32 23055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29179x4_5 : Sum (page 29179) 128 10 (-18396) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29179x3_5 : Sum (page 29179) 96 42 4659 := join (a:=96) (n:=32) (m:=10) (z:=23055) (w:=(-18396)) p29179x3_4 p29179x4_5
private theorem p29179x2_5 : Sum (page 29179) 64 74 (-27829) := join (a:=64) (n:=32) (m:=42) (z:=(-32488)) (w:=4659) p29179x2_3 p29179x3_5
private theorem p29179x0_5 : Sum (page 29179) 0 138 (-21728) := join (a:=0) (n:=64) (m:=74) (z:=6101) (w:=(-27829)) p29179x0_2 p29179x2_5
private theorem r29179 : Mixed 29179 29180 := rect_one (certify (K:=242) (blocks:=138) (s:=(-1019)) (t:=(-21728)) (by decide +kernel) s29179x0_2 p29179x0_5 (by decide +kernel))
private theorem g29179 : Mixed 29180 29191 := from_sparse (skip_interval (n:=11) (w:=0x8ca040d8080a39038080604) (by decide +kernel))
private theorem s29191x0_1 : Sum (candidate 29191) 1 192 (-183) := checked (by decide +kernel)
private theorem s29191x1_2 : Sum (candidate 29191) 193 50 (-908) := checked (by decide +kernel)
private theorem s29191x0_2 : Sum (candidate 29191) 1 242 (-1091) := join (a:=1) (n:=192) (m:=50) (z:=(-183)) (w:=(-908)) s29191x0_1 s29191x1_2
private theorem p29191x0_1 : Sum (page 29191) 0 32 31550 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29191x1_2 : Sum (page 29191) 32 32 (-25410) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29191x0_2 : Sum (page 29191) 0 64 6140 := join (a:=0) (n:=32) (m:=32) (z:=31550) (w:=(-25410)) p29191x0_1 p29191x1_2
private theorem p29191x2_3 : Sum (page 29191) 64 32 (-32415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29191x3_4 : Sum (page 29191) 96 32 23002 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29191x4_5 : Sum (page 29191) 128 10 (-18383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29191x3_5 : Sum (page 29191) 96 42 4619 := join (a:=96) (n:=32) (m:=10) (z:=23002) (w:=(-18383)) p29191x3_4 p29191x4_5
private theorem p29191x2_5 : Sum (page 29191) 64 74 (-27796) := join (a:=64) (n:=32) (m:=42) (z:=(-32415)) (w:=4619) p29191x2_3 p29191x3_5
private theorem p29191x0_5 : Sum (page 29191) 0 138 (-21656) := join (a:=0) (n:=64) (m:=74) (z:=6140) (w:=(-27796)) p29191x0_2 p29191x2_5
private theorem r29191 : Mixed 29191 29192 := rect_one (certify (K:=242) (blocks:=138) (s:=(-1091)) (t:=(-21656)) (by decide +kernel) s29191x0_2 p29191x0_5 (by decide +kernel))
private theorem g29191 : Mixed 29192 29201 := from_sparse (skip_interval (n:=9) (w:=0x10018080e04028080608) (by decide +kernel))
private theorem s29201x0_1 : Sum (candidate 29201) 1 192 (-172) := checked (by decide +kernel)
private theorem s29201x1_2 : Sum (candidate 29201) 193 50 (-921) := checked (by decide +kernel)
private theorem s29201x0_2 : Sum (candidate 29201) 1 242 (-1093) := join (a:=1) (n:=192) (m:=50) (z:=(-172)) (w:=(-921)) s29201x0_1 s29201x1_2
private theorem p29201x0_1 : Sum (page 29201) 0 32 31564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29201x1_2 : Sum (page 29201) 32 32 (-25443) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29201x0_2 : Sum (page 29201) 0 64 6121 := join (a:=0) (n:=32) (m:=32) (z:=31564) (w:=(-25443)) p29201x0_1 p29201x1_2
private theorem p29201x2_3 : Sum (page 29201) 64 32 (-32395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29201x3_4 : Sum (page 29201) 96 32 22993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29201x4_5 : Sum (page 29201) 128 10 (-18373) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29201x3_5 : Sum (page 29201) 96 42 4620 := join (a:=96) (n:=32) (m:=10) (z:=22993) (w:=(-18373)) p29201x3_4 p29201x4_5
private theorem p29201x2_5 : Sum (page 29201) 64 74 (-27775) := join (a:=64) (n:=32) (m:=42) (z:=(-32395)) (w:=4620) p29201x2_3 p29201x3_5
private theorem p29201x0_5 : Sum (page 29201) 0 138 (-21654) := join (a:=0) (n:=64) (m:=74) (z:=6121) (w:=(-27775)) p29201x0_2 p29201x2_5
private theorem r29201 : Mixed 29201 29202 := rect_one (certify (K:=242) (blocks:=138) (s:=(-1093)) (t:=(-21654)) (by decide +kernel) s29201x0_2 p29201x0_5 (by decide +kernel))
private theorem g29201 : Mixed 29202 29207 := from_sparse (skip_interval (n:=5) (w:=0x2048102602) (by decide +kernel))
private theorem s29207x0_1 : Sum (candidate 29207) 1 192 (-170) := checked (by decide +kernel)
private theorem s29207x1_2 : Sum (candidate 29207) 193 50 (-913) := checked (by decide +kernel)
private theorem s29207x0_2 : Sum (candidate 29207) 1 242 (-1083) := join (a:=1) (n:=192) (m:=50) (z:=(-170)) (w:=(-913)) s29207x0_1 s29207x1_2
private theorem p29207x0_1 : Sum (page 29207) 0 32 31512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29207x1_2 : Sum (page 29207) 32 32 (-25377) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29207x0_2 : Sum (page 29207) 0 64 6135 := join (a:=0) (n:=32) (m:=32) (z:=31512) (w:=(-25377)) p29207x0_1 p29207x1_2
private theorem p29207x2_3 : Sum (page 29207) 64 32 (-32401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29207x3_4 : Sum (page 29207) 96 32 22998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29207x4_5 : Sum (page 29207) 128 10 (-18396) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29207x3_5 : Sum (page 29207) 96 42 4602 := join (a:=96) (n:=32) (m:=10) (z:=22998) (w:=(-18396)) p29207x3_4 p29207x4_5
private theorem p29207x2_5 : Sum (page 29207) 64 74 (-27799) := join (a:=64) (n:=32) (m:=42) (z:=(-32401)) (w:=4602) p29207x2_3 p29207x3_5
private theorem p29207x0_5 : Sum (page 29207) 0 138 (-21664) := join (a:=0) (n:=64) (m:=74) (z:=6135) (w:=(-27799)) p29207x0_2 p29207x2_5
private theorem r29207 : Mixed 29207 29208 := rect_one (certify (K:=242) (blocks:=138) (s:=(-1083)) (t:=(-21664)) (by decide +kernel) s29207x0_2 p29207x0_5 (by decide +kernel))
private theorem g29207 : Mixed 29208 29209 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s29209x0_1 : Sum (candidate 29209) 1 192 (-145) := checked (by decide +kernel)
private theorem s29209x1_2 : Sum (candidate 29209) 193 50 (-911) := checked (by decide +kernel)
private theorem s29209x0_2 : Sum (candidate 29209) 1 242 (-1056) := join (a:=1) (n:=192) (m:=50) (z:=(-145)) (w:=(-911)) s29209x0_1 s29209x1_2
private theorem p29209x0_1 : Sum (page 29209) 0 32 31508 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29209x1_2 : Sum (page 29209) 32 32 (-25391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29209x0_2 : Sum (page 29209) 0 64 6117 := join (a:=0) (n:=32) (m:=32) (z:=31508) (w:=(-25391)) p29209x0_1 p29209x1_2
private theorem p29209x2_3 : Sum (page 29209) 64 32 (-32411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29209x3_4 : Sum (page 29209) 96 32 22987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29209x4_5 : Sum (page 29209) 128 10 (-18384) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29209x3_5 : Sum (page 29209) 96 42 4603 := join (a:=96) (n:=32) (m:=10) (z:=22987) (w:=(-18384)) p29209x3_4 p29209x4_5
private theorem p29209x2_5 : Sum (page 29209) 64 74 (-27808) := join (a:=64) (n:=32) (m:=42) (z:=(-32411)) (w:=4603) p29209x2_3 p29209x3_5
private theorem p29209x0_5 : Sum (page 29209) 0 138 (-21691) := join (a:=0) (n:=64) (m:=74) (z:=6117) (w:=(-27808)) p29209x0_2 p29209x2_5
private theorem r29209 : Mixed 29209 29210 := rect_one (certify (K:=242) (blocks:=138) (s:=(-1056)) (t:=(-21691)) (by decide +kernel) s29209x0_2 p29209x0_5 (by decide +kernel))
private theorem g29209 : Mixed 29210 29221 := from_sparse (skip_interval (n:=11) (w:=0x107a02018800a02418100602) (by decide +kernel))
private theorem s29221x0_1 : Sum (candidate 29221) 1 192 (-177) := checked (by decide +kernel)
private theorem s29221x1_2 : Sum (candidate 29221) 193 50 (-912) := checked (by decide +kernel)
private theorem s29221x0_2 : Sum (candidate 29221) 1 242 (-1089) := join (a:=1) (n:=192) (m:=50) (z:=(-177)) (w:=(-912)) s29221x0_1 s29221x1_2
private theorem p29221x0_1 : Sum (page 29221) 0 32 31524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29221x1_2 : Sum (page 29221) 32 32 (-25409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29221x0_2 : Sum (page 29221) 0 64 6115 := join (a:=0) (n:=32) (m:=32) (z:=31524) (w:=(-25409)) p29221x0_1 p29221x1_2
private theorem p29221x2_3 : Sum (page 29221) 64 32 (-32381) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29221x3_4 : Sum (page 29221) 96 32 22976 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29221x4_5 : Sum (page 29221) 128 10 (-18368) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29221x3_5 : Sum (page 29221) 96 42 4608 := join (a:=96) (n:=32) (m:=10) (z:=22976) (w:=(-18368)) p29221x3_4 p29221x4_5
private theorem p29221x2_5 : Sum (page 29221) 64 74 (-27773) := join (a:=64) (n:=32) (m:=42) (z:=(-32381)) (w:=4608) p29221x2_3 p29221x3_5
private theorem p29221x0_5 : Sum (page 29221) 0 138 (-21658) := join (a:=0) (n:=64) (m:=74) (z:=6115) (w:=(-27773)) p29221x0_2 p29221x2_5
private theorem r29221 : Mixed 29221 29222 := rect_one (certify (K:=242) (blocks:=138) (s:=(-1089)) (t:=(-21658)) (by decide +kernel) s29221x0_2 p29221x0_5 (by decide +kernel))
private theorem g29221 : Mixed 29222 29231 := from_sparse (skip_interval (n:=9) (w:=0x20181016020c8201202) (by decide +kernel))
private theorem s29231x0_1 : Sum (candidate 29231) 1 192 (-167) := checked (by decide +kernel)
private theorem s29231x1_2 : Sum (candidate 29231) 193 50 (-920) := checked (by decide +kernel)
private theorem s29231x0_2 : Sum (candidate 29231) 1 242 (-1087) := join (a:=1) (n:=192) (m:=50) (z:=(-167)) (w:=(-920)) s29231x0_1 s29231x1_2
private theorem p29231x0_1 : Sum (page 29231) 0 32 31528 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29231x1_2 : Sum (page 29231) 32 32 (-25411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29231x0_2 : Sum (page 29231) 0 64 6117 := join (a:=0) (n:=32) (m:=32) (z:=31528) (w:=(-25411)) p29231x0_1 p29231x1_2
private theorem p29231x2_3 : Sum (page 29231) 64 32 (-32447) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29231x3_4 : Sum (page 29231) 96 32 22998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29231x4_5 : Sum (page 29231) 128 10 (-18328) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29231x3_5 : Sum (page 29231) 96 42 4670 := join (a:=96) (n:=32) (m:=10) (z:=22998) (w:=(-18328)) p29231x3_4 p29231x4_5
private theorem p29231x2_5 : Sum (page 29231) 64 74 (-27777) := join (a:=64) (n:=32) (m:=42) (z:=(-32447)) (w:=4670) p29231x2_3 p29231x3_5
private theorem p29231x0_5 : Sum (page 29231) 0 138 (-21660) := join (a:=0) (n:=64) (m:=74) (z:=6117) (w:=(-27777)) p29231x0_2 p29231x2_5
private theorem r29231 : Mixed 29231 29232 := rect_one (certify (K:=242) (blocks:=138) (s:=(-1087)) (t:=(-21660)) (by decide +kernel) s29231x0_2 p29231x0_5 (by decide +kernel))
private theorem g29231 : Mixed 29232 29243 := from_sparse (skip_interval (n:=11) (w:=0x8a208038095204018082e10) (by decide +kernel))
private theorem s29243x0_1 : Sum (candidate 29243) 1 192 (-198) := checked (by decide +kernel)
private theorem s29243x1_2 : Sum (candidate 29243) 193 49 (-766) := checked (by decide +kernel)
private theorem s29243x0_2 : Sum (candidate 29243) 1 241 (-964) := join (a:=1) (n:=192) (m:=49) (z:=(-198)) (w:=(-766)) s29243x0_1 s29243x1_2
private theorem p29243x0_1 : Sum (page 29243) 0 32 31520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29243x1_2 : Sum (page 29243) 32 32 (-25366) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29243x0_2 : Sum (page 29243) 0 64 6154 := join (a:=0) (n:=32) (m:=32) (z:=31520) (w:=(-25366)) p29243x0_1 p29243x1_2
private theorem p29243x2_3 : Sum (page 29243) 64 32 (-32485) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29243x3_4 : Sum (page 29243) 96 32 22973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29243x4_5 : Sum (page 29243) 128 10 (-18331) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29243x3_5 : Sum (page 29243) 96 42 4642 := join (a:=96) (n:=32) (m:=10) (z:=22973) (w:=(-18331)) p29243x3_4 p29243x4_5
private theorem p29243x2_5 : Sum (page 29243) 64 74 (-27843) := join (a:=64) (n:=32) (m:=42) (z:=(-32485)) (w:=4642) p29243x2_3 p29243x3_5
private theorem p29243x0_5 : Sum (page 29243) 0 138 (-21689) := join (a:=0) (n:=64) (m:=74) (z:=6154) (w:=(-27843)) p29243x0_2 p29243x2_5
private theorem r29243 : Mixed 29243 29244 := rect_one (certify (K:=241) (blocks:=138) (s:=(-964)) (t:=(-21689)) (by decide +kernel) s29243x0_2 p29243x0_5 (by decide +kernel))
private theorem g29243 : Mixed 29244 29251 := from_sparse (skip_interval (n:=7) (w:=0x81640018080a04) (by decide +kernel))
private theorem s29251x0_1 : Sum (candidate 29251) 1 192 (-97) := checked (by decide +kernel)
private theorem s29251x1_2 : Sum (candidate 29251) 193 49 (-798) := checked (by decide +kernel)
private theorem s29251x0_2 : Sum (candidate 29251) 1 241 (-895) := join (a:=1) (n:=192) (m:=49) (z:=(-97)) (w:=(-798)) s29251x0_1 s29251x1_2
private theorem p29251x0_1 : Sum (page 29251) 0 32 31525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29251x1_2 : Sum (page 29251) 32 32 (-25432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29251x0_2 : Sum (page 29251) 0 64 6093 := join (a:=0) (n:=32) (m:=32) (z:=31525) (w:=(-25432)) p29251x0_1 p29251x1_2
private theorem p29251x2_3 : Sum (page 29251) 64 32 (-32454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29251x3_4 : Sum (page 29251) 96 32 22944 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29251x4_5 : Sum (page 29251) 128 10 (-18341) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29251x3_5 : Sum (page 29251) 96 42 4603 := join (a:=96) (n:=32) (m:=10) (z:=22944) (w:=(-18341)) p29251x3_4 p29251x4_5
private theorem p29251x2_5 : Sum (page 29251) 64 74 (-27851) := join (a:=64) (n:=32) (m:=42) (z:=(-32454)) (w:=4603) p29251x2_3 p29251x3_5
private theorem p29251x0_5 : Sum (page 29251) 0 138 (-21758) := join (a:=0) (n:=64) (m:=74) (z:=6093) (w:=(-27851)) p29251x0_2 p29251x2_5
private theorem r29251 : Mixed 29251 29252 := rect_one (certify (K:=241) (blocks:=138) (s:=(-895)) (t:=(-21758)) (by decide +kernel) s29251x0_2 p29251x0_5 (by decide +kernel))
private theorem g29251 : Mixed 29252 29269 := from_sparse (skip_interval (n:=17) (w:=0x4038080610068083a04048082208028080604) (by decide +kernel))
private theorem s29269x0_1 : Sum (candidate 29269) 1 192 (-253) := checked (by decide +kernel)
private theorem s29269x1_2 : Sum (candidate 29269) 193 51 (-963) := checked (by decide +kernel)
private theorem s29269x0_2 : Sum (candidate 29269) 1 243 (-1216) := join (a:=1) (n:=192) (m:=51) (z:=(-253)) (w:=(-963)) s29269x0_1 s29269x1_2
private theorem p29269x0_1 : Sum (page 29269) 0 32 31475 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29269x1_2 : Sum (page 29269) 32 32 (-25399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29269x0_2 : Sum (page 29269) 0 64 6076 := join (a:=0) (n:=32) (m:=32) (z:=31475) (w:=(-25399)) p29269x0_1 p29269x1_2
private theorem p29269x2_3 : Sum (page 29269) 64 32 (-32349) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29269x3_4 : Sum (page 29269) 96 32 22966 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29269x4_5 : Sum (page 29269) 128 9 (-14916) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29269x3_5 : Sum (page 29269) 96 41 8050 := join (a:=96) (n:=32) (m:=9) (z:=22966) (w:=(-14916)) p29269x3_4 p29269x4_5
private theorem p29269x2_5 : Sum (page 29269) 64 73 (-24299) := join (a:=64) (n:=32) (m:=41) (z:=(-32349)) (w:=8050) p29269x2_3 p29269x3_5
private theorem p29269x0_5 : Sum (page 29269) 0 137 (-18223) := join (a:=0) (n:=64) (m:=73) (z:=6076) (w:=(-24299)) p29269x0_2 p29269x2_5
private theorem r29269 : Mixed 29269 29270 := rect_one (certify (K:=243) (blocks:=137) (s:=(-1216)) (t:=(-18223)) (by decide +kernel) s29269x0_2 p29269x0_5 (by decide +kernel))
private theorem g29269 : Mixed 29270 29287 := from_sparse (skip_interval (n:=17) (w:=0x2028100602038802602048103202248200602) (by decide +kernel))
private theorem s29287x0_1 : Sum (candidate 29287) 1 192 (-263) := checked (by decide +kernel)
private theorem s29287x1_2 : Sum (candidate 29287) 193 51 (-1045) := checked (by decide +kernel)
private theorem s29287x0_2 : Sum (candidate 29287) 1 243 (-1308) := join (a:=1) (n:=192) (m:=51) (z:=(-263)) (w:=(-1045)) s29287x0_1 s29287x1_2
private theorem p29287x0_1 : Sum (page 29287) 0 32 31432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29287x1_2 : Sum (page 29287) 32 32 (-25312) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29287x0_2 : Sum (page 29287) 0 64 6120 := join (a:=0) (n:=32) (m:=32) (z:=31432) (w:=(-25312)) p29287x0_1 p29287x1_2
private theorem p29287x2_3 : Sum (page 29287) 64 32 (-32287) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29287x3_4 : Sum (page 29287) 96 32 22959 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29287x4_5 : Sum (page 29287) 128 9 (-14923) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29287x3_5 : Sum (page 29287) 96 41 8036 := join (a:=96) (n:=32) (m:=9) (z:=22959) (w:=(-14923)) p29287x3_4 p29287x4_5
private theorem p29287x2_5 : Sum (page 29287) 64 73 (-24251) := join (a:=64) (n:=32) (m:=41) (z:=(-32287)) (w:=8036) p29287x2_3 p29287x3_5
private theorem p29287x0_5 : Sum (page 29287) 0 137 (-18131) := join (a:=0) (n:=64) (m:=73) (z:=6120) (w:=(-24251)) p29287x0_2 p29287x2_5
private theorem r29287 : Mixed 29287 29288 := rect_one (certify (K:=243) (blocks:=137) (s:=(-1308)) (t:=(-18131)) (by decide +kernel) s29287x0_2 p29287x0_5 (by decide +kernel))
private theorem g29287 : Mixed 29288 29297 := from_sparse (skip_interval (n:=9) (w:=0x100d8081604088080608) (by decide +kernel))
private theorem s29297x0_1 : Sum (candidate 29297) 1 192 (-225) := checked (by decide +kernel)
private theorem s29297x1_2 : Sum (candidate 29297) 193 51 (-1020) := checked (by decide +kernel)
private theorem s29297x0_2 : Sum (candidate 29297) 1 243 (-1245) := join (a:=1) (n:=192) (m:=51) (z:=(-225)) (w:=(-1020)) s29297x0_1 s29297x1_2
private theorem p29297x0_1 : Sum (page 29297) 0 32 31419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29297x1_2 : Sum (page 29297) 32 32 (-25311) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29297x0_2 : Sum (page 29297) 0 64 6108 := join (a:=0) (n:=32) (m:=32) (z:=31419) (w:=(-25311)) p29297x0_1 p29297x1_2
private theorem p29297x2_3 : Sum (page 29297) 64 32 (-32355) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29297x3_4 : Sum (page 29297) 96 32 22992 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29297x4_5 : Sum (page 29297) 128 9 (-14939) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29297x3_5 : Sum (page 29297) 96 41 8053 := join (a:=96) (n:=32) (m:=9) (z:=22992) (w:=(-14939)) p29297x3_4 p29297x4_5
private theorem p29297x2_5 : Sum (page 29297) 64 73 (-24302) := join (a:=64) (n:=32) (m:=41) (z:=(-32355)) (w:=8053) p29297x2_3 p29297x3_5
private theorem p29297x0_5 : Sum (page 29297) 0 137 (-18194) := join (a:=0) (n:=64) (m:=73) (z:=6108) (w:=(-24302)) p29297x0_2 p29297x2_5
private theorem r29297 : Mixed 29297 29298 := rect_one (certify (K:=243) (blocks:=137) (s:=(-1245)) (t:=(-18194)) (by decide +kernel) s29297x0_2 p29297x0_5 (by decide +kernel))
private theorem g29297 : Mixed 29298 29303 := from_sparse (skip_interval (n:=5) (w:=0x201810a602) (by decide +kernel))
private theorem s29303x0_1 : Sum (candidate 29303) 1 192 (-175) := checked (by decide +kernel)
private theorem s29303x1_2 : Sum (candidate 29303) 193 51 (-1034) := checked (by decide +kernel)
private theorem s29303x0_2 : Sum (candidate 29303) 1 243 (-1209) := join (a:=1) (n:=192) (m:=51) (z:=(-175)) (w:=(-1034)) s29303x0_1 s29303x1_2
private theorem p29303x0_1 : Sum (page 29303) 0 32 31421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29303x1_2 : Sum (page 29303) 32 32 (-25381) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29303x0_2 : Sum (page 29303) 0 64 6040 := join (a:=0) (n:=32) (m:=32) (z:=31421) (w:=(-25381)) p29303x0_1 p29303x1_2
private theorem p29303x2_3 : Sum (page 29303) 64 32 (-32313) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29303x3_4 : Sum (page 29303) 96 32 22974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29303x4_5 : Sum (page 29303) 128 9 (-14931) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29303x3_5 : Sum (page 29303) 96 41 8043 := join (a:=96) (n:=32) (m:=9) (z:=22974) (w:=(-14931)) p29303x3_4 p29303x4_5
private theorem p29303x2_5 : Sum (page 29303) 64 73 (-24270) := join (a:=64) (n:=32) (m:=41) (z:=(-32313)) (w:=8043) p29303x2_3 p29303x3_5
private theorem p29303x0_5 : Sum (page 29303) 0 137 (-18230) := join (a:=0) (n:=64) (m:=73) (z:=6040) (w:=(-24270)) p29303x0_2 p29303x2_5
private theorem r29303 : Mixed 29303 29304 := rect_one (certify (K:=243) (blocks:=137) (s:=(-1209)) (t:=(-18230)) (by decide +kernel) s29303x0_2 p29303x0_5 (by decide +kernel))
private theorem g29303 : Mixed 29304 29311 := from_sparse (skip_interval (n:=7) (w:=0x80e04018080a08) (by decide +kernel))
private theorem s29311x0_1 : Sum (candidate 29311) 1 192 (-145) := checked (by decide +kernel)
private theorem s29311x1_2 : Sum (candidate 29311) 193 51 (-1035) := checked (by decide +kernel)
private theorem s29311x0_2 : Sum (candidate 29311) 1 243 (-1180) := join (a:=1) (n:=192) (m:=51) (z:=(-145)) (w:=(-1035)) s29311x0_1 s29311x1_2
private theorem p29311x0_1 : Sum (page 29311) 0 32 31436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29311x1_2 : Sum (page 29311) 32 32 (-25354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29311x0_2 : Sum (page 29311) 0 64 6082 := join (a:=0) (n:=32) (m:=32) (z:=31436) (w:=(-25354)) p29311x0_1 p29311x1_2
private theorem p29311x2_3 : Sum (page 29311) 64 32 (-32369) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29311x3_4 : Sum (page 29311) 96 32 22940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29311x4_5 : Sum (page 29311) 128 9 (-14912) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29311x3_5 : Sum (page 29311) 96 41 8028 := join (a:=96) (n:=32) (m:=9) (z:=22940) (w:=(-14912)) p29311x3_4 p29311x4_5
private theorem p29311x2_5 : Sum (page 29311) 64 73 (-24341) := join (a:=64) (n:=32) (m:=41) (z:=(-32369)) (w:=8028) p29311x2_3 p29311x3_5
private theorem p29311x0_5 : Sum (page 29311) 0 137 (-18259) := join (a:=0) (n:=64) (m:=73) (z:=6082) (w:=(-24341)) p29311x0_2 p29311x2_5
private theorem r29311 : Mixed 29311 29312 := rect_one (certify (K:=243) (blocks:=137) (s:=(-1180)) (t:=(-18259)) (by decide +kernel) s29311x0_2 p29311x0_5 (by decide +kernel))
private theorem g29311 : Mixed 29312 29327 := from_sparse (skip_interval (n:=15) (w:=0x8060403808da08018082604028081280) (by decide +kernel))
private theorem s29327x0_1 : Sum (candidate 29327) 1 192 (-64) := checked (by decide +kernel)
private theorem s29327x1_2 : Sum (candidate 29327) 193 51 (-1098) := checked (by decide +kernel)
private theorem s29327x0_2 : Sum (candidate 29327) 1 243 (-1162) := join (a:=1) (n:=192) (m:=51) (z:=(-64)) (w:=(-1098)) s29327x0_1 s29327x1_2
private theorem p29327x0_1 : Sum (page 29327) 0 32 31421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29327x1_2 : Sum (page 29327) 32 32 (-25349) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29327x0_2 : Sum (page 29327) 0 64 6072 := join (a:=0) (n:=32) (m:=32) (z:=31421) (w:=(-25349)) p29327x0_1 p29327x1_2
private theorem p29327x2_3 : Sum (page 29327) 64 32 (-32343) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29327x3_4 : Sum (page 29327) 96 32 22926 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29327x4_5 : Sum (page 29327) 128 9 (-14932) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29327x3_5 : Sum (page 29327) 96 41 7994 := join (a:=96) (n:=32) (m:=9) (z:=22926) (w:=(-14932)) p29327x3_4 p29327x4_5
private theorem p29327x2_5 : Sum (page 29327) 64 73 (-24349) := join (a:=64) (n:=32) (m:=41) (z:=(-32343)) (w:=7994) p29327x2_3 p29327x3_5
private theorem p29327x0_5 : Sum (page 29327) 0 137 (-18277) := join (a:=0) (n:=64) (m:=73) (z:=6072) (w:=(-24349)) p29327x0_2 p29327x2_5
private theorem r29327 : Mixed 29327 29328 := rect_one (certify (K:=243) (blocks:=137) (s:=(-1162)) (t:=(-18277)) (by decide +kernel) s29327x0_2 p29327x0_5 (by decide +kernel))
private theorem g29327 : Mixed 29328 29333 := from_sparse (skip_interval (n:=5) (w:=0x4048091610) (by decide +kernel))
private theorem s29333x0_1 : Sum (candidate 29333) 1 192 (-81) := checked (by decide +kernel)
private theorem s29333x1_2 : Sum (candidate 29333) 193 51 (-1158) := checked (by decide +kernel)
private theorem s29333x0_2 : Sum (candidate 29333) 1 243 (-1239) := join (a:=1) (n:=192) (m:=51) (z:=(-81)) (w:=(-1158)) s29333x0_1 s29333x1_2
private theorem p29333x0_1 : Sum (page 29333) 0 32 31404 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29333x1_2 : Sum (page 29333) 32 32 (-25280) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29333x0_2 : Sum (page 29333) 0 64 6124 := join (a:=0) (n:=32) (m:=32) (z:=31404) (w:=(-25280)) p29333x0_1 p29333x1_2
private theorem p29333x2_3 : Sum (page 29333) 64 32 (-32304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29333x3_4 : Sum (page 29333) 96 32 22879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29333x4_5 : Sum (page 29333) 128 9 (-14899) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29333x3_5 : Sum (page 29333) 96 41 7980 := join (a:=96) (n:=32) (m:=9) (z:=22879) (w:=(-14899)) p29333x3_4 p29333x4_5
private theorem p29333x2_5 : Sum (page 29333) 64 73 (-24324) := join (a:=64) (n:=32) (m:=41) (z:=(-32304)) (w:=7980) p29333x2_3 p29333x3_5
private theorem p29333x0_5 : Sum (page 29333) 0 137 (-18200) := join (a:=0) (n:=64) (m:=73) (z:=6124) (w:=(-24324)) p29333x0_2 p29333x2_5
private theorem r29333 : Mixed 29333 29334 := rect_one (certify (K:=243) (blocks:=137) (s:=(-1239)) (t:=(-18200)) (by decide +kernel) s29333x0_2 p29333x0_5 (by decide +kernel))
private theorem g29333 : Mixed 29334 29339 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s29339x0_1 : Sum (candidate 29339) 1 192 (-77) := checked (by decide +kernel)
private theorem s29339x1_2 : Sum (candidate 29339) 193 50 (-1086) := checked (by decide +kernel)
private theorem s29339x0_2 : Sum (candidate 29339) 1 242 (-1163) := join (a:=1) (n:=192) (m:=50) (z:=(-77)) (w:=(-1086)) s29339x0_1 s29339x1_2
private theorem p29339x0_1 : Sum (page 29339) 0 32 31371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29339x1_2 : Sum (page 29339) 32 32 (-25260) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29339x0_2 : Sum (page 29339) 0 64 6111 := join (a:=0) (n:=32) (m:=32) (z:=31371) (w:=(-25260)) p29339x0_1 p29339x1_2
private theorem p29339x2_3 : Sum (page 29339) 64 32 (-32268) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29339x3_4 : Sum (page 29339) 96 32 22849 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29339x4_5 : Sum (page 29339) 128 9 (-14888) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29339x3_5 : Sum (page 29339) 96 41 7961 := join (a:=96) (n:=32) (m:=9) (z:=22849) (w:=(-14888)) p29339x3_4 p29339x4_5
private theorem p29339x2_5 : Sum (page 29339) 64 73 (-24307) := join (a:=64) (n:=32) (m:=41) (z:=(-32268)) (w:=7961) p29339x2_3 p29339x3_5
private theorem p29339x0_5 : Sum (page 29339) 0 137 (-18196) := join (a:=0) (n:=64) (m:=73) (z:=6111) (w:=(-24307)) p29339x0_2 p29339x2_5
private theorem r29339 : Mixed 29339 29340 := rect_one (certify (K:=242) (blocks:=137) (s:=(-1163)) (t:=(-18196)) (by decide +kernel) s29339x0_2 p29339x0_5 (by decide +kernel))
private theorem g29339 : Mixed 29340 29347 := from_sparse (skip_interval (n:=7) (w:=0x80a20018081a04) (by decide +kernel))
private theorem s29347x0_1 : Sum (candidate 29347) 1 192 (-133) := checked (by decide +kernel)
private theorem s29347x1_2 : Sum (candidate 29347) 193 50 (-1106) := checked (by decide +kernel)
private theorem s29347x0_2 : Sum (candidate 29347) 1 242 (-1239) := join (a:=1) (n:=192) (m:=50) (z:=(-133)) (w:=(-1106)) s29347x0_1 s29347x1_2
private theorem p29347x0_1 : Sum (page 29347) 0 32 31408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29347x1_2 : Sum (page 29347) 32 32 (-25279) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29347x0_2 : Sum (page 29347) 0 64 6129 := join (a:=0) (n:=32) (m:=32) (z:=31408) (w:=(-25279)) p29347x0_1 p29347x1_2
private theorem p29347x2_3 : Sum (page 29347) 64 32 (-32223) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29347x3_4 : Sum (page 29347) 96 32 22831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29347x4_5 : Sum (page 29347) 128 9 (-14857) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29347x3_5 : Sum (page 29347) 96 41 7974 := join (a:=96) (n:=32) (m:=9) (z:=22831) (w:=(-14857)) p29347x3_4 p29347x4_5
private theorem p29347x2_5 : Sum (page 29347) 64 73 (-24249) := join (a:=64) (n:=32) (m:=41) (z:=(-32223)) (w:=7974) p29347x2_3 p29347x3_5
private theorem p29347x0_5 : Sum (page 29347) 0 137 (-18120) := join (a:=0) (n:=64) (m:=73) (z:=6129) (w:=(-24249)) p29347x0_2 p29347x2_5
private theorem r29347 : Mixed 29347 29348 := rect_one (certify (K:=242) (blocks:=137) (s:=(-1239)) (t:=(-18120)) (by decide +kernel) s29347x0_2 p29347x0_5 (by decide +kernel))
private theorem g29347 : Mixed 29348 29363 := from_sparse (skip_interval (n:=15) (w:=0x80610058083e04018092a08188083604) (by decide +kernel))
private theorem s29363x0_1 : Sum (candidate 29363) 1 192 (-175) := checked (by decide +kernel)
private theorem s29363x1_2 : Sum (candidate 29363) 193 50 (-1026) := checked (by decide +kernel)
private theorem s29363x0_2 : Sum (candidate 29363) 1 242 (-1201) := join (a:=1) (n:=192) (m:=50) (z:=(-175)) (w:=(-1026)) s29363x0_1 s29363x1_2
private theorem p29363x0_1 : Sum (page 29363) 0 32 31370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29363x1_2 : Sum (page 29363) 32 32 (-25291) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29363x0_2 : Sum (page 29363) 0 64 6079 := join (a:=0) (n:=32) (m:=32) (z:=31370) (w:=(-25291)) p29363x0_1 p29363x1_2
private theorem p29363x2_3 : Sum (page 29363) 64 32 (-32242) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29363x3_4 : Sum (page 29363) 96 32 22874 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29363x4_5 : Sum (page 29363) 128 9 (-14869) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29363x3_5 : Sum (page 29363) 96 41 8005 := join (a:=96) (n:=32) (m:=9) (z:=22874) (w:=(-14869)) p29363x3_4 p29363x4_5
private theorem p29363x2_5 : Sum (page 29363) 64 73 (-24237) := join (a:=64) (n:=32) (m:=41) (z:=(-32242)) (w:=8005) p29363x2_3 p29363x3_5
private theorem p29363x0_5 : Sum (page 29363) 0 137 (-18158) := join (a:=0) (n:=64) (m:=73) (z:=6079) (w:=(-24237)) p29363x0_2 p29363x2_5
private theorem r29363 : Mixed 29363 29364 := rect_one (certify (K:=242) (blocks:=137) (s:=(-1201)) (t:=(-18158)) (by decide +kernel) s29363x0_2 p29363x0_5 (by decide +kernel))
private theorem g29363 : Mixed 29364 29383 := from_sparse (skip_interval (n:=19) (w:=0x81604018083a401780806040b8085608048080a04) (by decide +kernel))
private theorem s29383x0_1 : Sum (candidate 29383) 1 192 (-145) := checked (by decide +kernel)
private theorem s29383x1_2 : Sum (candidate 29383) 193 50 (-1039) := checked (by decide +kernel)
private theorem s29383x0_2 : Sum (candidate 29383) 1 242 (-1184) := join (a:=1) (n:=192) (m:=50) (z:=(-145)) (w:=(-1039)) s29383x0_1 s29383x1_2
private theorem p29383x0_1 : Sum (page 29383) 0 32 31342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29383x1_2 : Sum (page 29383) 32 32 (-25267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29383x0_2 : Sum (page 29383) 0 64 6075 := join (a:=0) (n:=32) (m:=32) (z:=31342) (w:=(-25267)) p29383x0_1 p29383x1_2
private theorem p29383x2_3 : Sum (page 29383) 64 32 (-32257) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29383x3_4 : Sum (page 29383) 96 32 22858 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29383x4_5 : Sum (page 29383) 128 9 (-14851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29383x3_5 : Sum (page 29383) 96 41 8007 := join (a:=96) (n:=32) (m:=9) (z:=22858) (w:=(-14851)) p29383x3_4 p29383x4_5
private theorem p29383x2_5 : Sum (page 29383) 64 73 (-24250) := join (a:=64) (n:=32) (m:=41) (z:=(-32257)) (w:=8007) p29383x2_3 p29383x3_5
private theorem p29383x0_5 : Sum (page 29383) 0 137 (-18175) := join (a:=0) (n:=64) (m:=73) (z:=6075) (w:=(-24250)) p29383x0_2 p29383x2_5
private theorem r29383 : Mixed 29383 29384 := rect_one (certify (K:=242) (blocks:=137) (s:=(-1184)) (t:=(-18175)) (by decide +kernel) s29383x0_2 p29383x0_5 (by decide +kernel))
private theorem g29383 : Mixed 29384 29387 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem h0_1 : Mixed 28871 28872 := r28871
private theorem h1_2 : Mixed 28872 28879 := g28871
private theorem h2_3 : Mixed 28879 28880 := r28879
private theorem h1_3 : Mixed 28872 28880 := mixed_join (b:=28879) h1_2 h2_3
private theorem h0_3 : Mixed 28871 28880 := mixed_join (b:=28872) h0_1 h1_3
private theorem h3_4 : Mixed 28880 28901 := g28879
private theorem h4_5 : Mixed 28901 28902 := r28901
private theorem h5_6 : Mixed 28902 28909 := g28901
private theorem h4_6 : Mixed 28901 28909 := mixed_join (b:=28902) h4_5 h5_6
private theorem h3_6 : Mixed 28880 28909 := mixed_join (b:=28901) h3_4 h4_6
private theorem h0_6 : Mixed 28871 28909 := mixed_join (b:=28880) h0_3 h3_6
private theorem h6_7 : Mixed 28909 28910 := r28909
private theorem h7_8 : Mixed 28910 28921 := g28909
private theorem h8_9 : Mixed 28921 28922 := r28921
private theorem h7_9 : Mixed 28910 28922 := mixed_join (b:=28921) h7_8 h8_9
private theorem h6_9 : Mixed 28909 28922 := mixed_join (b:=28910) h6_7 h7_9
private theorem h9_10 : Mixed 28922 28927 := g28921
private theorem h10_11 : Mixed 28927 28928 := r28927
private theorem h11_12 : Mixed 28928 28933 := g28927
private theorem h10_12 : Mixed 28927 28933 := mixed_join (b:=28928) h10_11 h11_12
private theorem h9_12 : Mixed 28922 28933 := mixed_join (b:=28927) h9_10 h10_12
private theorem h6_12 : Mixed 28909 28933 := mixed_join (b:=28922) h6_9 h9_12
private theorem h0_12 : Mixed 28871 28933 := mixed_join (b:=28909) h0_6 h6_12
private theorem h12_13 : Mixed 28933 28934 := r28933
private theorem h13_14 : Mixed 28934 28949 := g28933
private theorem h14_15 : Mixed 28949 28950 := r28949
private theorem h13_15 : Mixed 28934 28950 := mixed_join (b:=28949) h13_14 h14_15
private theorem h12_15 : Mixed 28933 28950 := mixed_join (b:=28934) h12_13 h13_15
private theorem h15_16 : Mixed 28950 28961 := g28949
private theorem h16_17 : Mixed 28961 28962 := r28961
private theorem h17_18 : Mixed 28962 28979 := g28961
private theorem h16_18 : Mixed 28961 28979 := mixed_join (b:=28962) h16_17 h17_18
private theorem h15_18 : Mixed 28950 28979 := mixed_join (b:=28961) h15_16 h16_18
private theorem h12_18 : Mixed 28933 28979 := mixed_join (b:=28950) h12_15 h15_18
private theorem h18_19 : Mixed 28979 28980 := r28979
private theorem h19_20 : Mixed 28980 29009 := g28979
private theorem h20_21 : Mixed 29009 29010 := r29009
private theorem h19_21 : Mixed 28980 29010 := mixed_join (b:=29009) h19_20 h20_21
private theorem h18_21 : Mixed 28979 29010 := mixed_join (b:=28980) h18_19 h19_21
private theorem h21_22 : Mixed 29010 29017 := g29009
private theorem h22_23 : Mixed 29017 29018 := r29017
private theorem h23_24 : Mixed 29018 29021 := g29017
private theorem h22_24 : Mixed 29017 29021 := mixed_join (b:=29018) h22_23 h23_24
private theorem h21_24 : Mixed 29010 29021 := mixed_join (b:=29017) h21_22 h22_24
private theorem h18_24 : Mixed 28979 29021 := mixed_join (b:=29010) h18_21 h21_24
private theorem h12_24 : Mixed 28933 29021 := mixed_join (b:=28979) h12_18 h18_24
private theorem h0_24 : Mixed 28871 29021 := mixed_join (b:=28933) h0_12 h12_24
private theorem h24_25 : Mixed 29021 29022 := r29021
private theorem h25_26 : Mixed 29022 29023 := g29021
private theorem h26_27 : Mixed 29023 29024 := r29023
private theorem h25_27 : Mixed 29022 29024 := mixed_join (b:=29023) h25_26 h26_27
private theorem h24_27 : Mixed 29021 29024 := mixed_join (b:=29022) h24_25 h25_27
private theorem h27_28 : Mixed 29024 29027 := g29023
private theorem h28_29 : Mixed 29027 29028 := r29027
private theorem h29_30 : Mixed 29028 29033 := g29027
private theorem h28_30 : Mixed 29027 29033 := mixed_join (b:=29028) h28_29 h29_30
private theorem h27_30 : Mixed 29024 29033 := mixed_join (b:=29027) h27_28 h28_30
private theorem h24_30 : Mixed 29021 29033 := mixed_join (b:=29024) h24_27 h27_30
private theorem h30_31 : Mixed 29033 29034 := r29033
private theorem h31_32 : Mixed 29034 29059 := g29033
private theorem h32_33 : Mixed 29059 29060 := r29059
private theorem h31_33 : Mixed 29034 29060 := mixed_join (b:=29059) h31_32 h32_33
private theorem h30_33 : Mixed 29033 29060 := mixed_join (b:=29034) h30_31 h31_33
private theorem h33_34 : Mixed 29060 29063 := g29059
private theorem h34_35 : Mixed 29063 29064 := r29063
private theorem h35_36 : Mixed 29064 29077 := g29063
private theorem h34_36 : Mixed 29063 29077 := mixed_join (b:=29064) h34_35 h35_36
private theorem h33_36 : Mixed 29060 29077 := mixed_join (b:=29063) h33_34 h34_36
private theorem h30_36 : Mixed 29033 29077 := mixed_join (b:=29060) h30_33 h33_36
private theorem h24_36 : Mixed 29021 29077 := mixed_join (b:=29033) h24_30 h30_36
private theorem h36_37 : Mixed 29077 29078 := r29077
private theorem h37_38 : Mixed 29078 29101 := g29077
private theorem h38_39 : Mixed 29101 29102 := r29101
private theorem h37_39 : Mixed 29078 29102 := mixed_join (b:=29101) h37_38 h38_39
private theorem h36_39 : Mixed 29077 29102 := mixed_join (b:=29078) h36_37 h37_39
private theorem h39_40 : Mixed 29102 29123 := g29101
private theorem h40_41 : Mixed 29123 29124 := r29123
private theorem h41_42 : Mixed 29124 29129 := g29123
private theorem h40_42 : Mixed 29123 29129 := mixed_join (b:=29124) h40_41 h41_42
private theorem h39_42 : Mixed 29102 29129 := mixed_join (b:=29123) h39_40 h40_42
private theorem h36_42 : Mixed 29077 29129 := mixed_join (b:=29102) h36_39 h39_42
private theorem h42_43 : Mixed 29129 29130 := r29129
private theorem h43_44 : Mixed 29130 29131 := g29129
private theorem h44_45 : Mixed 29131 29132 := r29131
private theorem h43_45 : Mixed 29130 29132 := mixed_join (b:=29131) h43_44 h44_45
private theorem h42_45 : Mixed 29129 29132 := mixed_join (b:=29130) h42_43 h43_45
private theorem h45_46 : Mixed 29132 29137 := g29131
private theorem h46_47 : Mixed 29137 29138 := r29137
private theorem h47_48 : Mixed 29138 29147 := g29137
private theorem h46_48 : Mixed 29137 29147 := mixed_join (b:=29138) h46_47 h47_48
private theorem h45_48 : Mixed 29132 29147 := mixed_join (b:=29137) h45_46 h46_48
private theorem h42_48 : Mixed 29129 29147 := mixed_join (b:=29132) h42_45 h45_48
private theorem h36_48 : Mixed 29077 29147 := mixed_join (b:=29129) h36_42 h42_48
private theorem h24_48 : Mixed 29021 29147 := mixed_join (b:=29077) h24_36 h36_48
private theorem h0_48 : Mixed 28871 29147 := mixed_join (b:=29021) h0_24 h24_48
private theorem h48_49 : Mixed 29147 29148 := r29147
private theorem h49_50 : Mixed 29148 29153 := g29147
private theorem h50_51 : Mixed 29153 29154 := r29153
private theorem h49_51 : Mixed 29148 29154 := mixed_join (b:=29153) h49_50 h50_51
private theorem h48_51 : Mixed 29147 29154 := mixed_join (b:=29148) h48_49 h49_51
private theorem h51_52 : Mixed 29154 29167 := g29153
private theorem h52_53 : Mixed 29167 29168 := r29167
private theorem h53_54 : Mixed 29168 29173 := g29167
private theorem h52_54 : Mixed 29167 29173 := mixed_join (b:=29168) h52_53 h53_54
private theorem h51_54 : Mixed 29154 29173 := mixed_join (b:=29167) h51_52 h52_54
private theorem h48_54 : Mixed 29147 29173 := mixed_join (b:=29154) h48_51 h51_54
private theorem h54_55 : Mixed 29173 29174 := r29173
private theorem h55_56 : Mixed 29174 29179 := g29173
private theorem h56_57 : Mixed 29179 29180 := r29179
private theorem h55_57 : Mixed 29174 29180 := mixed_join (b:=29179) h55_56 h56_57
private theorem h54_57 : Mixed 29173 29180 := mixed_join (b:=29174) h54_55 h55_57
private theorem h57_58 : Mixed 29180 29191 := g29179
private theorem h58_59 : Mixed 29191 29192 := r29191
private theorem h59_60 : Mixed 29192 29201 := g29191
private theorem h58_60 : Mixed 29191 29201 := mixed_join (b:=29192) h58_59 h59_60
private theorem h57_60 : Mixed 29180 29201 := mixed_join (b:=29191) h57_58 h58_60
private theorem h54_60 : Mixed 29173 29201 := mixed_join (b:=29180) h54_57 h57_60
private theorem h48_60 : Mixed 29147 29201 := mixed_join (b:=29173) h48_54 h54_60
private theorem h60_61 : Mixed 29201 29202 := r29201
private theorem h61_62 : Mixed 29202 29207 := g29201
private theorem h62_63 : Mixed 29207 29208 := r29207
private theorem h61_63 : Mixed 29202 29208 := mixed_join (b:=29207) h61_62 h62_63
private theorem h60_63 : Mixed 29201 29208 := mixed_join (b:=29202) h60_61 h61_63
private theorem h63_64 : Mixed 29208 29209 := g29207
private theorem h64_65 : Mixed 29209 29210 := r29209
private theorem h65_66 : Mixed 29210 29221 := g29209
private theorem h64_66 : Mixed 29209 29221 := mixed_join (b:=29210) h64_65 h65_66
private theorem h63_66 : Mixed 29208 29221 := mixed_join (b:=29209) h63_64 h64_66
private theorem h60_66 : Mixed 29201 29221 := mixed_join (b:=29208) h60_63 h63_66
private theorem h66_67 : Mixed 29221 29222 := r29221
private theorem h67_68 : Mixed 29222 29231 := g29221
private theorem h68_69 : Mixed 29231 29232 := r29231
private theorem h67_69 : Mixed 29222 29232 := mixed_join (b:=29231) h67_68 h68_69
private theorem h66_69 : Mixed 29221 29232 := mixed_join (b:=29222) h66_67 h67_69
private theorem h69_70 : Mixed 29232 29243 := g29231
private theorem h70_71 : Mixed 29243 29244 := r29243
private theorem h71_72 : Mixed 29244 29251 := g29243
private theorem h70_72 : Mixed 29243 29251 := mixed_join (b:=29244) h70_71 h71_72
private theorem h69_72 : Mixed 29232 29251 := mixed_join (b:=29243) h69_70 h70_72
private theorem h66_72 : Mixed 29221 29251 := mixed_join (b:=29232) h66_69 h69_72
private theorem h60_72 : Mixed 29201 29251 := mixed_join (b:=29221) h60_66 h66_72
private theorem h48_72 : Mixed 29147 29251 := mixed_join (b:=29201) h48_60 h60_72
private theorem h72_73 : Mixed 29251 29252 := r29251
private theorem h73_74 : Mixed 29252 29269 := g29251
private theorem h74_75 : Mixed 29269 29270 := r29269
private theorem h73_75 : Mixed 29252 29270 := mixed_join (b:=29269) h73_74 h74_75
private theorem h72_75 : Mixed 29251 29270 := mixed_join (b:=29252) h72_73 h73_75
private theorem h75_76 : Mixed 29270 29287 := g29269
private theorem h76_77 : Mixed 29287 29288 := r29287
private theorem h77_78 : Mixed 29288 29297 := g29287
private theorem h76_78 : Mixed 29287 29297 := mixed_join (b:=29288) h76_77 h77_78
private theorem h75_78 : Mixed 29270 29297 := mixed_join (b:=29287) h75_76 h76_78
private theorem h72_78 : Mixed 29251 29297 := mixed_join (b:=29270) h72_75 h75_78
private theorem h78_79 : Mixed 29297 29298 := r29297
private theorem h79_80 : Mixed 29298 29303 := g29297
private theorem h80_81 : Mixed 29303 29304 := r29303
private theorem h79_81 : Mixed 29298 29304 := mixed_join (b:=29303) h79_80 h80_81
private theorem h78_81 : Mixed 29297 29304 := mixed_join (b:=29298) h78_79 h79_81
private theorem h81_82 : Mixed 29304 29311 := g29303
private theorem h82_83 : Mixed 29311 29312 := r29311
private theorem h83_84 : Mixed 29312 29327 := g29311
private theorem h82_84 : Mixed 29311 29327 := mixed_join (b:=29312) h82_83 h83_84
private theorem h81_84 : Mixed 29304 29327 := mixed_join (b:=29311) h81_82 h82_84
private theorem h78_84 : Mixed 29297 29327 := mixed_join (b:=29304) h78_81 h81_84
private theorem h72_84 : Mixed 29251 29327 := mixed_join (b:=29297) h72_78 h78_84
private theorem h84_85 : Mixed 29327 29328 := r29327
private theorem h85_86 : Mixed 29328 29333 := g29327
private theorem h86_87 : Mixed 29333 29334 := r29333
private theorem h85_87 : Mixed 29328 29334 := mixed_join (b:=29333) h85_86 h86_87
private theorem h84_87 : Mixed 29327 29334 := mixed_join (b:=29328) h84_85 h85_87
private theorem h87_88 : Mixed 29334 29339 := g29333
private theorem h88_89 : Mixed 29339 29340 := r29339
private theorem h89_90 : Mixed 29340 29347 := g29339
private theorem h88_90 : Mixed 29339 29347 := mixed_join (b:=29340) h88_89 h89_90
private theorem h87_90 : Mixed 29334 29347 := mixed_join (b:=29339) h87_88 h88_90
private theorem h84_90 : Mixed 29327 29347 := mixed_join (b:=29334) h84_87 h87_90
private theorem h90_91 : Mixed 29347 29348 := r29347
private theorem h91_92 : Mixed 29348 29363 := g29347
private theorem h92_93 : Mixed 29363 29364 := r29363
private theorem h91_93 : Mixed 29348 29364 := mixed_join (b:=29363) h91_92 h92_93
private theorem h90_93 : Mixed 29347 29364 := mixed_join (b:=29348) h90_91 h91_93
private theorem h93_94 : Mixed 29364 29383 := g29363
private theorem h94_95 : Mixed 29383 29384 := r29383
private theorem h95_96 : Mixed 29384 29387 := g29383
private theorem h94_96 : Mixed 29383 29387 := mixed_join (b:=29384) h94_95 h95_96
private theorem h93_96 : Mixed 29364 29387 := mixed_join (b:=29383) h93_94 h94_96
private theorem h90_96 : Mixed 29347 29387 := mixed_join (b:=29364) h90_93 h93_96
private theorem h84_96 : Mixed 29327 29387 := mixed_join (b:=29347) h84_90 h90_96
private theorem h72_96 : Mixed 29251 29387 := mixed_join (b:=29327) h72_84 h84_96
private theorem h48_96 : Mixed 29147 29387 := mixed_join (b:=29251) h48_72 h72_96
private theorem h0_96 : Mixed 28871 29387 := mixed_join (b:=29147) h0_48 h48_96
public theorem rows : Mixed 28871 29387 := h0_96
end ButheNumeric.Rect.RectGroup067
