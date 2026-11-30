module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup077
private theorem s33791x0_1 : Sum (candidate 33791) 1 192 98 := checked (by decide +kernel)
private theorem s33791x1_2 : Sum (candidate 33791) 193 33 (-1782) := checked (by decide +kernel)
private theorem s33791x0_2 : Sum (candidate 33791) 1 225 (-1684) := join (a:=1) (n:=192) (m:=33) (z:=98) (w:=(-1782)) s33791x0_1 s33791x1_2
private theorem p33791x0_1 : Sum (page 33791) 0 32 27184 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33791x1_2 : Sum (page 33791) 32 32 (-21877) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33791x0_2 : Sum (page 33791) 0 64 5307 := join (a:=0) (n:=32) (m:=32) (z:=27184) (w:=(-21877)) p33791x0_1 p33791x1_2
private theorem p33791x2_3 : Sum (page 33791) 64 32 (-28016) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33791x3_4 : Sum (page 33791) 96 32 19894 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33791x2_4 : Sum (page 33791) 64 64 (-8122) := join (a:=64) (n:=32) (m:=32) (z:=(-28016)) (w:=19894) p33791x2_3 p33791x3_4
private theorem p33791x0_4 : Sum (page 33791) 0 128 (-2815) := join (a:=0) (n:=64) (m:=64) (z:=5307) (w:=(-8122)) p33791x0_2 p33791x2_4
private theorem r33791 : Mixed 33791 33792 := rect_one (certify (K:=225) (blocks:=128) (s:=(-1684)) (t:=(-2815)) (by decide +kernel) s33791x0_2 p33791x0_4 (by decide +kernel))
private theorem g33791 : Mixed 33792 33797 := from_sparse (skip_interval (n:=5) (w:=0x4048085e21) (by decide +kernel))
private theorem s33797x0_1 : Sum (candidate 33797) 1 192 82 := checked (by decide +kernel)
private theorem s33797x1_2 : Sum (candidate 33797) 193 33 (-1780) := checked (by decide +kernel)
private theorem s33797x0_2 : Sum (candidate 33797) 1 225 (-1698) := join (a:=1) (n:=192) (m:=33) (z:=82) (w:=(-1780)) s33797x0_1 s33797x1_2
private theorem p33797x0_1 : Sum (page 33797) 0 32 27199 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33797x1_2 : Sum (page 33797) 32 32 (-21853) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33797x0_2 : Sum (page 33797) 0 64 5346 := join (a:=0) (n:=32) (m:=32) (z:=27199) (w:=(-21853)) p33797x0_1 p33797x1_2
private theorem p33797x2_3 : Sum (page 33797) 64 32 (-28003) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33797x3_4 : Sum (page 33797) 96 32 19856 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33797x2_4 : Sum (page 33797) 64 64 (-8147) := join (a:=64) (n:=32) (m:=32) (z:=(-28003)) (w:=19856) p33797x2_3 p33797x3_4
private theorem p33797x0_4 : Sum (page 33797) 0 128 (-2801) := join (a:=0) (n:=64) (m:=64) (z:=5346) (w:=(-8147)) p33797x0_2 p33797x2_4
private theorem r33797 : Mixed 33797 33798 := rect_one (certify (K:=225) (blocks:=128) (s:=(-1698)) (t:=(-2801)) (by decide +kernel) s33797x0_2 p33797x0_4 (by decide +kernel))
private theorem g33797 : Mixed 33798 33809 := from_sparse (skip_interval (n:=11) (w:=0x400602028100e02018209202) (by decide +kernel))
private theorem s33809x0_1 : Sum (candidate 33809) 1 192 149 := checked (by decide +kernel)
private theorem s33809x1_2 : Sum (candidate 33809) 193 33 (-1827) := checked (by decide +kernel)
private theorem s33809x0_2 : Sum (candidate 33809) 1 225 (-1678) := join (a:=1) (n:=192) (m:=33) (z:=149) (w:=(-1827)) s33809x0_1 s33809x1_2
private theorem p33809x0_1 : Sum (page 33809) 0 32 27246 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33809x1_2 : Sum (page 33809) 32 32 (-21902) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33809x0_2 : Sum (page 33809) 0 64 5344 := join (a:=0) (n:=32) (m:=32) (z:=27246) (w:=(-21902)) p33809x0_1 p33809x1_2
private theorem p33809x2_3 : Sum (page 33809) 64 32 (-27996) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33809x3_4 : Sum (page 33809) 96 32 19831 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33809x2_4 : Sum (page 33809) 64 64 (-8165) := join (a:=64) (n:=32) (m:=32) (z:=(-27996)) (w:=19831) p33809x2_3 p33809x3_4
private theorem p33809x0_4 : Sum (page 33809) 0 128 (-2821) := join (a:=0) (n:=64) (m:=64) (z:=5344) (w:=(-8165)) p33809x0_2 p33809x2_4
private theorem r33809 : Mixed 33809 33810 := rect_one (certify (K:=225) (blocks:=128) (s:=(-1678)) (t:=(-2821)) (by decide +kernel) s33809x0_2 p33809x0_4 (by decide +kernel))
private theorem g33809 : Mixed 33810 33811 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s33811x0_1 : Sum (candidate 33811) 1 192 157 := checked (by decide +kernel)
private theorem s33811x1_2 : Sum (candidate 33811) 193 33 (-1812) := checked (by decide +kernel)
private theorem s33811x0_2 : Sum (candidate 33811) 1 225 (-1655) := join (a:=1) (n:=192) (m:=33) (z:=157) (w:=(-1812)) s33811x0_1 s33811x1_2
private theorem p33811x0_1 : Sum (page 33811) 0 32 27237 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33811x1_2 : Sum (page 33811) 32 32 (-21914) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33811x0_2 : Sum (page 33811) 0 64 5323 := join (a:=0) (n:=32) (m:=32) (z:=27237) (w:=(-21914)) p33811x0_1 p33811x1_2
private theorem p33811x2_3 : Sum (page 33811) 64 32 (-27989) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33811x3_4 : Sum (page 33811) 96 32 19822 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33811x2_4 : Sum (page 33811) 64 64 (-8167) := join (a:=64) (n:=32) (m:=32) (z:=(-27989)) (w:=19822) p33811x2_3 p33811x3_4
private theorem p33811x0_4 : Sum (page 33811) 0 128 (-2844) := join (a:=0) (n:=64) (m:=64) (z:=5323) (w:=(-8167)) p33811x0_2 p33811x2_4
private theorem r33811 : Mixed 33811 33812 := rect_one (certify (K:=225) (blocks:=128) (s:=(-1655)) (t:=(-2844)) (by decide +kernel) s33811x0_2 p33811x0_4 (by decide +kernel))
private theorem g33811 : Mixed 33812 33827 := from_sparse (skip_interval (n:=15) (w:=0x806204a8083e04018080e08028081204) (by decide +kernel))
private theorem s33827x0_1 : Sum (candidate 33827) 1 192 261 := checked (by decide +kernel)
private theorem s33827x1_2 : Sum (candidate 33827) 193 33 (-1825) := checked (by decide +kernel)
private theorem s33827x0_2 : Sum (candidate 33827) 1 225 (-1564) := join (a:=1) (n:=192) (m:=33) (z:=261) (w:=(-1825)) s33827x0_1 s33827x1_2
private theorem p33827x0_1 : Sum (page 33827) 0 32 27193 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33827x1_2 : Sum (page 33827) 32 32 (-21941) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33827x0_2 : Sum (page 33827) 0 64 5252 := join (a:=0) (n:=32) (m:=32) (z:=27193) (w:=(-21941)) p33827x0_1 p33827x1_2
private theorem p33827x2_3 : Sum (page 33827) 64 32 (-27969) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33827x3_4 : Sum (page 33827) 96 32 19782 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33827x2_4 : Sum (page 33827) 64 64 (-8187) := join (a:=64) (n:=32) (m:=32) (z:=(-27969)) (w:=19782) p33827x2_3 p33827x3_4
private theorem p33827x0_4 : Sum (page 33827) 0 128 (-2935) := join (a:=0) (n:=64) (m:=64) (z:=5252) (w:=(-8187)) p33827x0_2 p33827x2_4
private theorem r33827 : Mixed 33827 33828 := rect_one (certify (K:=225) (blocks:=128) (s:=(-1564)) (t:=(-2935)) (by decide +kernel) s33827x0_2 p33827x0_4 (by decide +kernel))
private theorem g33827 : Mixed 33828 33829 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s33829x0_1 : Sum (candidate 33829) 1 192 221 := checked (by decide +kernel)
private theorem s33829x1_2 : Sum (candidate 33829) 193 33 (-1802) := checked (by decide +kernel)
private theorem s33829x0_2 : Sum (candidate 33829) 1 225 (-1581) := join (a:=1) (n:=192) (m:=33) (z:=221) (w:=(-1802)) s33829x0_1 s33829x1_2
private theorem p33829x0_1 : Sum (page 33829) 0 32 27204 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33829x1_2 : Sum (page 33829) 32 32 (-21966) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33829x0_2 : Sum (page 33829) 0 64 5238 := join (a:=0) (n:=32) (m:=32) (z:=27204) (w:=(-21966)) p33829x0_1 p33829x1_2
private theorem p33829x2_3 : Sum (page 33829) 64 32 (-27948) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33829x3_4 : Sum (page 33829) 96 32 19792 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33829x2_4 : Sum (page 33829) 64 64 (-8156) := join (a:=64) (n:=32) (m:=32) (z:=(-27948)) (w:=19792) p33829x2_3 p33829x3_4
private theorem p33829x0_4 : Sum (page 33829) 0 128 (-2918) := join (a:=0) (n:=64) (m:=64) (z:=5238) (w:=(-8156)) p33829x0_2 p33829x2_4
private theorem r33829 : Mixed 33829 33830 := rect_one (certify (K:=225) (blocks:=128) (s:=(-1581)) (t:=(-2918)) (by decide +kernel) s33829x0_2 p33829x0_4 (by decide +kernel))
private theorem g33829 : Mixed 33830 33851 := from_sparse (skip_interval (n:=21) (w:=0x2048201602028100602158401a02018100a020b8203602) (by decide +kernel))
private theorem s33851x0_1 : Sum (candidate 33851) 1 192 141 := checked (by decide +kernel)
private theorem s33851x1_2 : Sum (candidate 33851) 193 33 (-1796) := checked (by decide +kernel)
private theorem s33851x0_2 : Sum (candidate 33851) 1 225 (-1655) := join (a:=1) (n:=192) (m:=33) (z:=141) (w:=(-1796)) s33851x0_1 s33851x1_2
private theorem p33851x0_1 : Sum (page 33851) 0 32 27225 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33851x1_2 : Sum (page 33851) 32 32 (-21855) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33851x0_2 : Sum (page 33851) 0 64 5370 := join (a:=0) (n:=32) (m:=32) (z:=27225) (w:=(-21855)) p33851x0_1 p33851x1_2
private theorem p33851x2_3 : Sum (page 33851) 64 32 (-28043) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33851x3_4 : Sum (page 33851) 96 32 19829 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33851x2_4 : Sum (page 33851) 64 64 (-8214) := join (a:=64) (n:=32) (m:=32) (z:=(-28043)) (w:=19829) p33851x2_3 p33851x3_4
private theorem p33851x0_4 : Sum (page 33851) 0 128 (-2844) := join (a:=0) (n:=64) (m:=64) (z:=5370) (w:=(-8214)) p33851x0_2 p33851x2_4
private theorem r33851 : Mixed 33851 33852 := rect_one (certify (K:=225) (blocks:=128) (s:=(-1655)) (t:=(-2844)) (by decide +kernel) s33851x0_2 p33851x0_4 (by decide +kernel))
private theorem g33851 : Mixed 33852 33857 := from_sparse (skip_interval (n:=5) (w:=0x4001808c204) (by decide +kernel))
private theorem s33857x0_1 : Sum (candidate 33857) 1 192 223 := checked (by decide +kernel)
private theorem s33857x1_2 : Sum (candidate 33857) 193 33 (-1786) := checked (by decide +kernel)
private theorem s33857x0_2 : Sum (candidate 33857) 1 225 (-1563) := join (a:=1) (n:=192) (m:=33) (z:=223) (w:=(-1786)) s33857x0_1 s33857x1_2
private theorem p33857x0_1 : Sum (page 33857) 0 32 27197 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33857x1_2 : Sum (page 33857) 32 32 (-21895) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33857x0_2 : Sum (page 33857) 0 64 5302 := join (a:=0) (n:=32) (m:=32) (z:=27197) (w:=(-21895)) p33857x0_1 p33857x1_2
private theorem p33857x2_3 : Sum (page 33857) 64 32 (-28056) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33857x3_4 : Sum (page 33857) 96 32 19818 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33857x2_4 : Sum (page 33857) 64 64 (-8238) := join (a:=64) (n:=32) (m:=32) (z:=(-28056)) (w:=19818) p33857x2_3 p33857x3_4
private theorem p33857x0_4 : Sum (page 33857) 0 128 (-2936) := join (a:=0) (n:=64) (m:=64) (z:=5302) (w:=(-8238)) p33857x0_2 p33857x2_4
private theorem r33857 : Mixed 33857 33858 := rect_one (certify (K:=225) (blocks:=128) (s:=(-1563)) (t:=(-2936)) (by decide +kernel) s33857x0_2 p33857x0_4 (by decide +kernel))
private theorem g33857 : Mixed 33858 33863 := from_sparse (skip_interval (n:=5) (w:=0x2018106202) (by decide +kernel))
private theorem s33863x0_1 : Sum (candidate 33863) 1 192 118 := checked (by decide +kernel)
private theorem s33863x1_2 : Sum (candidate 33863) 193 33 (-1771) := checked (by decide +kernel)
private theorem s33863x0_2 : Sum (candidate 33863) 1 225 (-1653) := join (a:=1) (n:=192) (m:=33) (z:=118) (w:=(-1771)) s33863x0_1 s33863x1_2
private theorem p33863x0_1 : Sum (page 33863) 0 32 27225 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33863x1_2 : Sum (page 33863) 32 32 (-21925) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33863x0_2 : Sum (page 33863) 0 64 5300 := join (a:=0) (n:=32) (m:=32) (z:=27225) (w:=(-21925)) p33863x0_1 p33863x1_2
private theorem p33863x2_3 : Sum (page 33863) 64 32 (-28006) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33863x3_4 : Sum (page 33863) 96 32 19860 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33863x2_4 : Sum (page 33863) 64 64 (-8146) := join (a:=64) (n:=32) (m:=32) (z:=(-28006)) (w:=19860) p33863x2_3 p33863x3_4
private theorem p33863x0_4 : Sum (page 33863) 0 128 (-2846) := join (a:=0) (n:=64) (m:=64) (z:=5300) (w:=(-8146)) p33863x0_2 p33863x2_4
private theorem r33863 : Mixed 33863 33864 := rect_one (certify (K:=225) (blocks:=128) (s:=(-1653)) (t:=(-2846)) (by decide +kernel) s33863x0_2 p33863x0_4 (by decide +kernel))
private theorem g33863 : Mixed 33864 33871 := from_sparse (skip_interval (n:=7) (w:=0x81604048080a08) (by decide +kernel))
private theorem s33871x0_1 : Sum (candidate 33871) 1 192 70 := checked (by decide +kernel)
private theorem s33871x1_2 : Sum (candidate 33871) 193 33 (-1756) := checked (by decide +kernel)
private theorem s33871x0_2 : Sum (candidate 33871) 1 225 (-1686) := join (a:=1) (n:=192) (m:=33) (z:=70) (w:=(-1756)) s33871x0_1 s33871x1_2
private theorem p33871x0_1 : Sum (page 33871) 0 32 27123 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33871x1_2 : Sum (page 33871) 32 32 (-21882) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33871x0_2 : Sum (page 33871) 0 64 5241 := join (a:=0) (n:=32) (m:=32) (z:=27123) (w:=(-21882)) p33871x0_1 p33871x1_2
private theorem p33871x2_3 : Sum (page 33871) 64 32 (-27931) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33871x3_4 : Sum (page 33871) 96 32 19877 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33871x2_4 : Sum (page 33871) 64 64 (-8054) := join (a:=64) (n:=32) (m:=32) (z:=(-27931)) (w:=19877) p33871x2_3 p33871x3_4
private theorem p33871x0_4 : Sum (page 33871) 0 128 (-2813) := join (a:=0) (n:=64) (m:=64) (z:=5241) (w:=(-8054)) p33871x0_2 p33871x2_4
private theorem r33871 : Mixed 33871 33872 := rect_one (certify (K:=225) (blocks:=128) (s:=(-1686)) (t:=(-2813)) (by decide +kernel) s33871x0_2 p33871x0_4 (by decide +kernel))
private theorem g33871 : Mixed 33872 33889 := from_sparse (skip_interval (n:=17) (w:=0x200380836040f80822080180826043e8080610) (by decide +kernel))
private theorem s33889x0_1 : Sum (candidate 33889) 1 192 33 := checked (by decide +kernel)
private theorem s33889x1_2 : Sum (candidate 33889) 193 33 (-1698) := checked (by decide +kernel)
private theorem s33889x0_2 : Sum (candidate 33889) 1 225 (-1665) := join (a:=1) (n:=192) (m:=33) (z:=33) (w:=(-1698)) s33889x0_1 s33889x1_2
private theorem p33889x0_1 : Sum (page 33889) 0 32 27179 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33889x1_2 : Sum (page 33889) 32 32 (-21899) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33889x0_2 : Sum (page 33889) 0 64 5280 := join (a:=0) (n:=32) (m:=32) (z:=27179) (w:=(-21899)) p33889x0_1 p33889x1_2
private theorem p33889x2_3 : Sum (page 33889) 64 32 (-27971) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33889x3_4 : Sum (page 33889) 96 32 19857 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33889x2_4 : Sum (page 33889) 64 64 (-8114) := join (a:=64) (n:=32) (m:=32) (z:=(-27971)) (w:=19857) p33889x2_3 p33889x3_4
private theorem p33889x0_4 : Sum (page 33889) 0 128 (-2834) := join (a:=0) (n:=64) (m:=64) (z:=5280) (w:=(-8114)) p33889x0_2 p33889x2_4
private theorem r33889 : Mixed 33889 33890 := rect_one (certify (K:=225) (blocks:=128) (s:=(-1665)) (t:=(-2834)) (by decide +kernel) s33889x0_2 p33889x0_4 (by decide +kernel))
private theorem g33889 : Mixed 33890 33893 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s33893x0_1 : Sum (candidate 33893) 1 192 (-8) := checked (by decide +kernel)
private theorem s33893x1_2 : Sum (candidate 33893) 193 33 (-1698) := checked (by decide +kernel)
private theorem s33893x0_2 : Sum (candidate 33893) 1 225 (-1706) := join (a:=1) (n:=192) (m:=33) (z:=(-8)) (w:=(-1698)) s33893x0_1 s33893x1_2
private theorem p33893x0_1 : Sum (page 33893) 0 32 27173 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33893x1_2 : Sum (page 33893) 32 32 (-21880) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33893x0_2 : Sum (page 33893) 0 64 5293 := join (a:=0) (n:=32) (m:=32) (z:=27173) (w:=(-21880)) p33893x0_1 p33893x1_2
private theorem p33893x2_3 : Sum (page 33893) 64 32 (-27940) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33893x3_4 : Sum (page 33893) 96 32 19854 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33893x2_4 : Sum (page 33893) 64 64 (-8086) := join (a:=64) (n:=32) (m:=32) (z:=(-27940)) (w:=19854) p33893x2_3 p33893x3_4
private theorem p33893x0_4 : Sum (page 33893) 0 128 (-2793) := join (a:=0) (n:=64) (m:=64) (z:=5293) (w:=(-8086)) p33893x0_2 p33893x2_4
private theorem r33893 : Mixed 33893 33894 := rect_one (certify (K:=225) (blocks:=128) (s:=(-1706)) (t:=(-2793)) (by decide +kernel) s33893x0_2 p33893x0_4 (by decide +kernel))
private theorem g33893 : Mixed 33894 33911 := from_sparse (skip_interval (n:=17) (w:=0x201810520202840120203810da02018200a02) (by decide +kernel))
private theorem s33911x0_1 : Sum (candidate 33911) 1 192 (-15) := checked (by decide +kernel)
private theorem s33911x1_2 : Sum (candidate 33911) 193 32 (-1695) := checked (by decide +kernel)
private theorem s33911x0_2 : Sum (candidate 33911) 1 224 (-1710) := join (a:=1) (n:=192) (m:=32) (z:=(-15)) (w:=(-1695)) s33911x0_1 s33911x1_2
private theorem p33911x0_1 : Sum (page 33911) 0 32 27115 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33911x1_2 : Sum (page 33911) 32 32 (-21900) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33911x0_2 : Sum (page 33911) 0 64 5215 := join (a:=0) (n:=32) (m:=32) (z:=27115) (w:=(-21900)) p33911x0_1 p33911x1_2
private theorem p33911x2_3 : Sum (page 33911) 64 32 (-27870) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33911x3_4 : Sum (page 33911) 96 32 19886 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33911x2_4 : Sum (page 33911) 64 64 (-7984) := join (a:=64) (n:=32) (m:=32) (z:=(-27870)) (w:=19886) p33911x2_3 p33911x3_4
private theorem p33911x0_4 : Sum (page 33911) 0 128 (-2769) := join (a:=0) (n:=64) (m:=64) (z:=5215) (w:=(-7984)) p33911x0_2 p33911x2_4
private theorem r33911 : Mixed 33911 33912 := rect_one (certify (K:=224) (blocks:=128) (s:=(-1710)) (t:=(-2769)) (by decide +kernel) s33911x0_2 p33911x0_4 (by decide +kernel))
private theorem g33911 : Mixed 33912 33923 := from_sparse (skip_interval (n:=11) (w:=0x81280358081a04018081608) (by decide +kernel))
private theorem s33923x0_1 : Sum (candidate 33923) 1 192 47 := checked (by decide +kernel)
private theorem s33923x1_2 : Sum (candidate 33923) 193 32 (-1706) := checked (by decide +kernel)
private theorem s33923x0_2 : Sum (candidate 33923) 1 224 (-1659) := join (a:=1) (n:=192) (m:=32) (z:=47) (w:=(-1706)) s33923x0_1 s33923x1_2
private theorem p33923x0_1 : Sum (page 33923) 0 32 27214 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33923x1_2 : Sum (page 33923) 32 32 (-21930) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33923x0_2 : Sum (page 33923) 0 64 5284 := join (a:=0) (n:=32) (m:=32) (z:=27214) (w:=(-21930)) p33923x0_1 p33923x1_2
private theorem p33923x2_3 : Sum (page 33923) 64 32 (-27917) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33923x3_4 : Sum (page 33923) 96 32 19813 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33923x2_4 : Sum (page 33923) 64 64 (-8104) := join (a:=64) (n:=32) (m:=32) (z:=(-27917)) (w:=19813) p33923x2_3 p33923x3_4
private theorem p33923x0_4 : Sum (page 33923) 0 128 (-2820) := join (a:=0) (n:=64) (m:=64) (z:=5284) (w:=(-8104)) p33923x0_2 p33923x2_4
private theorem r33923 : Mixed 33923 33924 := rect_one (certify (K:=224) (blocks:=128) (s:=(-1659)) (t:=(-2820)) (by decide +kernel) s33923x0_2 p33923x0_4 (by decide +kernel))
private theorem g33923 : Mixed 33924 33931 := from_sparse (skip_interval (n:=7) (w:=0x80e08018083204) (by decide +kernel))
private theorem s33931x0_1 : Sum (candidate 33931) 1 192 58 := checked (by decide +kernel)
private theorem s33931x1_2 : Sum (candidate 33931) 193 32 (-1663) := checked (by decide +kernel)
private theorem s33931x0_2 : Sum (candidate 33931) 1 224 (-1605) := join (a:=1) (n:=192) (m:=32) (z:=58) (w:=(-1663)) s33931x0_1 s33931x1_2
private theorem p33931x0_1 : Sum (page 33931) 0 32 27127 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33931x1_2 : Sum (page 33931) 32 32 (-21865) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33931x0_2 : Sum (page 33931) 0 64 5262 := join (a:=0) (n:=32) (m:=32) (z:=27127) (w:=(-21865)) p33931x0_1 p33931x1_2
private theorem p33931x2_3 : Sum (page 33931) 64 32 (-27905) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33931x3_4 : Sum (page 33931) 96 32 19769 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33931x2_4 : Sum (page 33931) 64 64 (-8136) := join (a:=64) (n:=32) (m:=32) (z:=(-27905)) (w:=19769) p33931x2_3 p33931x3_4
private theorem p33931x0_4 : Sum (page 33931) 0 128 (-2874) := join (a:=0) (n:=64) (m:=64) (z:=5262) (w:=(-8136)) p33931x0_2 p33931x2_4
private theorem r33931 : Mixed 33931 33932 := rect_one (certify (K:=224) (blocks:=128) (s:=(-1605)) (t:=(-2874)) (by decide +kernel) s33931x0_2 p33931x0_4 (by decide +kernel))
private theorem g33931 : Mixed 33932 33937 := from_sparse (skip_interval (n:=5) (w:=0x10028080604) (by decide +kernel))
private theorem s33937x0_1 : Sum (candidate 33937) 1 192 60 := checked (by decide +kernel)
private theorem s33937x1_2 : Sum (candidate 33937) 193 32 (-1676) := checked (by decide +kernel)
private theorem s33937x0_2 : Sum (candidate 33937) 1 224 (-1616) := join (a:=1) (n:=192) (m:=32) (z:=60) (w:=(-1676)) s33937x0_1 s33937x1_2
private theorem p33937x0_1 : Sum (page 33937) 0 32 27112 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33937x1_2 : Sum (page 33937) 32 32 (-21824) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33937x0_2 : Sum (page 33937) 0 64 5288 := join (a:=0) (n:=32) (m:=32) (z:=27112) (w:=(-21824)) p33937x0_1 p33937x1_2
private theorem p33937x2_3 : Sum (page 33937) 64 32 (-27894) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33937x3_4 : Sum (page 33937) 96 32 19743 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33937x2_4 : Sum (page 33937) 64 64 (-8151) := join (a:=64) (n:=32) (m:=32) (z:=(-27894)) (w:=19743) p33937x2_3 p33937x3_4
private theorem p33937x0_4 : Sum (page 33937) 0 128 (-2863) := join (a:=0) (n:=64) (m:=64) (z:=5288) (w:=(-8151)) p33937x0_2 p33937x2_4
private theorem r33937 : Mixed 33937 33938 := rect_one (certify (K:=224) (blocks:=128) (s:=(-1616)) (t:=(-2863)) (by decide +kernel) s33937x0_2 p33937x0_4 (by decide +kernel))
private theorem g33937 : Mixed 33938 33941 := from_sparse (skip_interval (n:=3) (w:=0x10a202) (by decide +kernel))
private theorem s33941x0_1 : Sum (candidate 33941) 1 192 113 := checked (by decide +kernel)
private theorem s33941x1_2 : Sum (candidate 33941) 193 32 (-1724) := checked (by decide +kernel)
private theorem s33941x0_2 : Sum (candidate 33941) 1 224 (-1611) := join (a:=1) (n:=192) (m:=32) (z:=113) (w:=(-1724)) s33941x0_1 s33941x1_2
private theorem p33941x0_1 : Sum (page 33941) 0 32 27141 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33941x1_2 : Sum (page 33941) 32 32 (-21884) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33941x0_2 : Sum (page 33941) 0 64 5257 := join (a:=0) (n:=32) (m:=32) (z:=27141) (w:=(-21884)) p33941x0_1 p33941x1_2
private theorem p33941x2_3 : Sum (page 33941) 64 32 (-27890) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33941x3_4 : Sum (page 33941) 96 32 19765 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33941x2_4 : Sum (page 33941) 64 64 (-8125) := join (a:=64) (n:=32) (m:=32) (z:=(-27890)) (w:=19765) p33941x2_3 p33941x3_4
private theorem p33941x0_4 : Sum (page 33941) 0 128 (-2868) := join (a:=0) (n:=64) (m:=64) (z:=5257) (w:=(-8125)) p33941x0_2 p33941x2_4
private theorem r33941 : Mixed 33941 33942 := rect_one (certify (K:=224) (blocks:=128) (s:=(-1611)) (t:=(-2868)) (by decide +kernel) s33941x0_2 p33941x0_4 (by decide +kernel))
private theorem g33941 : Mixed 33942 33961 := from_sparse (skip_interval (n:=19) (w:=0x203a02048100a0209880060208810a602018200e02) (by decide +kernel))
private theorem s33961x0_1 : Sum (candidate 33961) 1 192 115 := checked (by decide +kernel)
private theorem s33961x1_2 : Sum (candidate 33961) 193 32 (-1694) := checked (by decide +kernel)
private theorem s33961x0_2 : Sum (candidate 33961) 1 224 (-1579) := join (a:=1) (n:=192) (m:=32) (z:=115) (w:=(-1694)) s33961x0_1 s33961x1_2
private theorem p33961x0_1 : Sum (page 33961) 0 32 27086 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33961x1_2 : Sum (page 33961) 32 32 (-21754) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33961x0_2 : Sum (page 33961) 0 64 5332 := join (a:=0) (n:=32) (m:=32) (z:=27086) (w:=(-21754)) p33961x0_1 p33961x1_2
private theorem p33961x2_3 : Sum (page 33961) 64 32 (-27939) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33961x3_4 : Sum (page 33961) 96 32 19707 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33961x2_4 : Sum (page 33961) 64 64 (-8232) := join (a:=64) (n:=32) (m:=32) (z:=(-27939)) (w:=19707) p33961x2_3 p33961x3_4
private theorem p33961x0_4 : Sum (page 33961) 0 128 (-2900) := join (a:=0) (n:=64) (m:=64) (z:=5332) (w:=(-8232)) p33961x0_2 p33961x2_4
private theorem r33961 : Mixed 33961 33962 := rect_one (certify (K:=224) (blocks:=128) (s:=(-1579)) (t:=(-2900)) (by decide +kernel) s33961x0_2 p33961x0_4 (by decide +kernel))
private theorem g33961 : Mixed 33962 33967 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s33967x0_1 : Sum (candidate 33967) 1 192 108 := checked (by decide +kernel)
private theorem s33967x1_2 : Sum (candidate 33967) 193 32 (-1697) := checked (by decide +kernel)
private theorem s33967x0_2 : Sum (candidate 33967) 1 224 (-1589) := join (a:=1) (n:=192) (m:=32) (z:=108) (w:=(-1697)) s33967x0_1 s33967x1_2
private theorem p33967x0_1 : Sum (page 33967) 0 32 27118 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33967x1_2 : Sum (page 33967) 32 32 (-21855) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33967x0_2 : Sum (page 33967) 0 64 5263 := join (a:=0) (n:=32) (m:=32) (z:=27118) (w:=(-21855)) p33967x0_1 p33967x1_2
private theorem p33967x2_3 : Sum (page 33967) 64 32 (-27908) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33967x3_4 : Sum (page 33967) 96 32 19755 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33967x2_4 : Sum (page 33967) 64 64 (-8153) := join (a:=64) (n:=32) (m:=32) (z:=(-27908)) (w:=19755) p33967x2_3 p33967x3_4
private theorem p33967x0_4 : Sum (page 33967) 0 128 (-2890) := join (a:=0) (n:=64) (m:=64) (z:=5263) (w:=(-8153)) p33967x0_2 p33967x2_4
private theorem r33967 : Mixed 33967 33968 := rect_one (certify (K:=224) (blocks:=128) (s:=(-1589)) (t:=(-2890)) (by decide +kernel) s33967x0_2 p33967x0_4 (by decide +kernel))
private theorem g33967 : Mixed 33968 33997 := from_sparse (skip_interval (n:=29) (w:=0x4028083608098085204018080a40088080604058087a08048086a04038080610) (by decide +kernel))
private theorem s33997x0_1 : Sum (candidate 33997) 1 192 67 := checked (by decide +kernel)
private theorem s33997x1_2 : Sum (candidate 33997) 193 32 (-1734) := checked (by decide +kernel)
private theorem s33997x0_2 : Sum (candidate 33997) 1 224 (-1667) := join (a:=1) (n:=192) (m:=32) (z:=67) (w:=(-1734)) s33997x0_1 s33997x1_2
private theorem p33997x0_1 : Sum (page 33997) 0 32 27024 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33997x1_2 : Sum (page 33997) 32 32 (-21779) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33997x0_2 : Sum (page 33997) 0 64 5245 := join (a:=0) (n:=32) (m:=32) (z:=27024) (w:=(-21779)) p33997x0_1 p33997x1_2
private theorem p33997x2_3 : Sum (page 33997) 64 32 (-27809) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33997x3_4 : Sum (page 33997) 96 32 19752 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p33997x2_4 : Sum (page 33997) 64 64 (-8057) := join (a:=64) (n:=32) (m:=32) (z:=(-27809)) (w:=19752) p33997x2_3 p33997x3_4
private theorem p33997x0_4 : Sum (page 33997) 0 128 (-2812) := join (a:=0) (n:=64) (m:=64) (z:=5245) (w:=(-8057)) p33997x0_2 p33997x2_4
private theorem r33997 : Mixed 33997 33998 := rect_one (certify (K:=224) (blocks:=128) (s:=(-1667)) (t:=(-2812)) (by decide +kernel) s33997x0_2 p33997x0_4 (by decide +kernel))
private theorem g33997 : Mixed 33998 34019 := from_sparse (skip_interval (n:=21) (w:=0x2018800a02038101202238203e02018104a023c8400602) (by decide +kernel))
private theorem s34019x0_1 : Sum (candidate 34019) 1 192 3 := checked (by decide +kernel)
private theorem s34019x1_2 : Sum (candidate 34019) 193 32 (-1687) := checked (by decide +kernel)
private theorem s34019x0_2 : Sum (candidate 34019) 1 224 (-1684) := join (a:=1) (n:=192) (m:=32) (z:=3) (w:=(-1687)) s34019x0_1 s34019x1_2
private theorem p34019x0_1 : Sum (page 34019) 0 32 27057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34019x1_2 : Sum (page 34019) 32 32 (-21838) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34019x0_2 : Sum (page 34019) 0 64 5219 := join (a:=0) (n:=32) (m:=32) (z:=27057) (w:=(-21838)) p34019x0_1 p34019x1_2
private theorem p34019x2_3 : Sum (page 34019) 64 32 (-27805) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34019x3_4 : Sum (page 34019) 96 32 19791 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34019x2_4 : Sum (page 34019) 64 64 (-8014) := join (a:=64) (n:=32) (m:=32) (z:=(-27805)) (w:=19791) p34019x2_3 p34019x3_4
private theorem p34019x0_4 : Sum (page 34019) 0 128 (-2795) := join (a:=0) (n:=64) (m:=64) (z:=5219) (w:=(-8014)) p34019x0_2 p34019x2_4
private theorem r34019 : Mixed 34019 34020 := rect_one (certify (K:=224) (blocks:=128) (s:=(-1684)) (t:=(-2795)) (by decide +kernel) s34019x0_2 p34019x0_4 (by decide +kernel))
private theorem g34019 : Mixed 34020 34031 := from_sparse (skip_interval (n:=11) (w:=0x81204038083208018081a04) (by decide +kernel))
private theorem s34031x0_1 : Sum (candidate 34031) 1 192 (-23) := checked (by decide +kernel)
private theorem s34031x1_2 : Sum (candidate 34031) 193 32 (-1656) := checked (by decide +kernel)
private theorem s34031x0_2 : Sum (candidate 34031) 1 224 (-1679) := join (a:=1) (n:=192) (m:=32) (z:=(-23)) (w:=(-1656)) s34031x0_1 s34031x1_2
private theorem p34031x0_1 : Sum (page 34031) 0 32 27095 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34031x1_2 : Sum (page 34031) 32 32 (-21859) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34031x0_2 : Sum (page 34031) 0 64 5236 := join (a:=0) (n:=32) (m:=32) (z:=27095) (w:=(-21859)) p34031x0_1 p34031x1_2
private theorem p34031x2_3 : Sum (page 34031) 64 32 (-27780) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34031x3_4 : Sum (page 34031) 96 32 19744 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34031x2_4 : Sum (page 34031) 64 64 (-8036) := join (a:=64) (n:=32) (m:=32) (z:=(-27780)) (w:=19744) p34031x2_3 p34031x3_4
private theorem p34031x0_4 : Sum (page 34031) 0 128 (-2800) := join (a:=0) (n:=64) (m:=64) (z:=5236) (w:=(-8036)) p34031x0_2 p34031x2_4
private theorem r34031 : Mixed 34031 34032 := rect_one (certify (K:=224) (blocks:=128) (s:=(-1679)) (t:=(-2800)) (by decide +kernel) s34031x0_2 p34031x0_4 (by decide +kernel))
private theorem g34031 : Mixed 34032 34033 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s34033x0_1 : Sum (candidate 34033) 1 192 (-29) := checked (by decide +kernel)
private theorem s34033x1_2 : Sum (candidate 34033) 193 32 (-1652) := checked (by decide +kernel)
private theorem s34033x0_2 : Sum (candidate 34033) 1 224 (-1681) := join (a:=1) (n:=192) (m:=32) (z:=(-29)) (w:=(-1652)) s34033x0_1 s34033x1_2
private theorem p34033x0_1 : Sum (page 34033) 0 32 27140 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34033x1_2 : Sum (page 34033) 32 32 (-21891) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34033x0_2 : Sum (page 34033) 0 64 5249 := join (a:=0) (n:=32) (m:=32) (z:=27140) (w:=(-21891)) p34033x0_1 p34033x1_2
private theorem p34033x2_3 : Sum (page 34033) 64 32 (-27799) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34033x3_4 : Sum (page 34033) 96 32 19752 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34033x2_4 : Sum (page 34033) 64 64 (-8047) := join (a:=64) (n:=32) (m:=32) (z:=(-27799)) (w:=19752) p34033x2_3 p34033x3_4
private theorem p34033x0_4 : Sum (page 34033) 0 128 (-2798) := join (a:=0) (n:=64) (m:=64) (z:=5249) (w:=(-8047)) p34033x0_2 p34033x2_4
private theorem r34033 : Mixed 34033 34034 := rect_one (certify (K:=224) (blocks:=128) (s:=(-1681)) (t:=(-2798)) (by decide +kernel) s34033x0_2 p34033x0_4 (by decide +kernel))
private theorem g34033 : Mixed 34034 34039 := from_sparse (skip_interval (n:=5) (w:=0x2328100602) (by decide +kernel))
private theorem s34039x0_1 : Sum (candidate 34039) 1 192 (-95) := checked (by decide +kernel)
private theorem s34039x1_2 : Sum (candidate 34039) 193 32 (-1643) := checked (by decide +kernel)
private theorem s34039x0_2 : Sum (candidate 34039) 1 224 (-1738) := join (a:=1) (n:=192) (m:=32) (z:=(-95)) (w:=(-1643)) s34039x0_1 s34039x1_2
private theorem p34039x0_1 : Sum (page 34039) 0 32 27047 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34039x1_2 : Sum (page 34039) 32 32 (-21787) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34039x0_2 : Sum (page 34039) 0 64 5260 := join (a:=0) (n:=32) (m:=32) (z:=27047) (w:=(-21787)) p34039x0_1 p34039x1_2
private theorem p34039x2_3 : Sum (page 34039) 64 32 (-27779) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34039x3_4 : Sum (page 34039) 96 32 19778 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34039x2_4 : Sum (page 34039) 64 64 (-8001) := join (a:=64) (n:=32) (m:=32) (z:=(-27779)) (w:=19778) p34039x2_3 p34039x3_4
private theorem p34039x0_4 : Sum (page 34039) 0 128 (-2741) := join (a:=0) (n:=64) (m:=64) (z:=5260) (w:=(-8001)) p34039x0_2 p34039x2_4
private theorem r34039 : Mixed 34039 34040 := rect_one (certify (K:=224) (blocks:=128) (s:=(-1738)) (t:=(-2741)) (by decide +kernel) s34039x0_2 p34039x0_4 (by decide +kernel))
private theorem g34039 : Mixed 34040 34057 := from_sparse (skip_interval (n:=17) (w:=0x8028080604088089e850d8080a041d8080608) (by decide +kernel))
private theorem s34057x0_1 : Sum (candidate 34057) 1 192 (-37) := checked (by decide +kernel)
private theorem s34057x1_2 : Sum (candidate 34057) 193 33 (-1622) := checked (by decide +kernel)
private theorem s34057x0_2 : Sum (candidate 34057) 1 225 (-1659) := join (a:=1) (n:=192) (m:=33) (z:=(-37)) (w:=(-1622)) s34057x0_1 s34057x1_2
private theorem p34057x0_1 : Sum (page 34057) 0 32 27041 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34057x1_2 : Sum (page 34057) 32 32 (-21821) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34057x0_2 : Sum (page 34057) 0 64 5220 := join (a:=0) (n:=32) (m:=32) (z:=27041) (w:=(-21821)) p34057x0_1 p34057x1_2
private theorem p34057x2_3 : Sum (page 34057) 64 32 (-27821) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34057x3_4 : Sum (page 34057) 96 31 22686 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34057x2_4 : Sum (page 34057) 64 63 (-5135) := join (a:=64) (n:=32) (m:=31) (z:=(-27821)) (w:=22686) p34057x2_3 p34057x3_4
private theorem p34057x0_4 : Sum (page 34057) 0 127 85 := join (a:=0) (n:=64) (m:=63) (z:=5220) (w:=(-5135)) p34057x0_2 p34057x2_4
private theorem r34057 : Mixed 34057 34058 := rect_one (certify (K:=225) (blocks:=127) (s:=(-1659)) (t:=85) (by decide +kernel) s34057x0_2 p34057x0_4 (by decide +kernel))
private theorem g34057 : Mixed 34058 34061 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s34061x0_1 : Sum (candidate 34061) 1 192 (-59) := checked (by decide +kernel)
private theorem s34061x1_2 : Sum (candidate 34061) 193 33 (-1622) := checked (by decide +kernel)
private theorem s34061x0_2 : Sum (candidate 34061) 1 225 (-1681) := join (a:=1) (n:=192) (m:=33) (z:=(-59)) (w:=(-1622)) s34061x0_1 s34061x1_2
private theorem p34061x0_1 : Sum (page 34061) 0 32 27013 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34061x1_2 : Sum (page 34061) 32 32 (-21749) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34061x0_2 : Sum (page 34061) 0 64 5264 := join (a:=0) (n:=32) (m:=32) (z:=27013) (w:=(-21749)) p34061x0_1 p34061x1_2
private theorem p34061x2_3 : Sum (page 34061) 64 32 (-27825) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34061x3_4 : Sum (page 34061) 96 31 22668 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34061x2_4 : Sum (page 34061) 64 63 (-5157) := join (a:=64) (n:=32) (m:=31) (z:=(-27825)) (w:=22668) p34061x2_3 p34061x3_4
private theorem p34061x0_4 : Sum (page 34061) 0 127 107 := join (a:=0) (n:=64) (m:=63) (z:=5264) (w:=(-5157)) p34061x0_2 p34061x2_4
private theorem r34061 : Mixed 34061 34062 := rect_one (certify (K:=225) (blocks:=127) (s:=(-1681)) (t:=107) (by decide +kernel) s34061x0_2 p34061x0_4 (by decide +kernel))
private theorem g34061 : Mixed 34062 34123 := from_sparse (skip_interval (n:=61) (w:=0x24a8201202368100a02019000e020b8100602028208602288101a0203840060233810920201820b202028101202568806a02018103202068200602038101602048402e02) (by decide +kernel))
private theorem s34123x0_1 : Sum (candidate 34123) 1 192 (-13) := checked (by decide +kernel)
private theorem s34123x1_2 : Sum (candidate 34123) 193 33 (-1634) := checked (by decide +kernel)
private theorem s34123x0_2 : Sum (candidate 34123) 1 225 (-1647) := join (a:=1) (n:=192) (m:=33) (z:=(-13)) (w:=(-1634)) s34123x0_1 s34123x1_2
private theorem p34123x0_1 : Sum (page 34123) 0 32 27021 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34123x1_2 : Sum (page 34123) 32 32 (-21804) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34123x0_2 : Sum (page 34123) 0 64 5217 := join (a:=0) (n:=32) (m:=32) (z:=27021) (w:=(-21804)) p34123x0_1 p34123x1_2
private theorem p34123x2_3 : Sum (page 34123) 64 32 (-27731) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34123x3_4 : Sum (page 34123) 96 31 22587 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34123x2_4 : Sum (page 34123) 64 63 (-5144) := join (a:=64) (n:=32) (m:=31) (z:=(-27731)) (w:=22587) p34123x2_3 p34123x3_4
private theorem p34123x0_4 : Sum (page 34123) 0 127 73 := join (a:=0) (n:=64) (m:=63) (z:=5217) (w:=(-5144)) p34123x0_2 p34123x2_4
private theorem r34123 : Mixed 34123 34124 := rect_one (certify (K:=225) (blocks:=127) (s:=(-1647)) (t:=73) (by decide +kernel) s34123x0_2 p34123x0_4 (by decide +kernel))
private theorem g34123 : Mixed 34124 34127 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s34127x0_1 : Sum (candidate 34127) 1 192 (-28) := checked (by decide +kernel)
private theorem s34127x1_2 : Sum (candidate 34127) 193 33 (-1647) := checked (by decide +kernel)
private theorem s34127x0_2 : Sum (candidate 34127) 1 225 (-1675) := join (a:=1) (n:=192) (m:=33) (z:=(-28)) (w:=(-1647)) s34127x0_1 s34127x1_2
private theorem p34127x0_1 : Sum (page 34127) 0 32 26936 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34127x1_2 : Sum (page 34127) 32 32 (-21725) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34127x0_2 : Sum (page 34127) 0 64 5211 := join (a:=0) (n:=32) (m:=32) (z:=26936) (w:=(-21725)) p34127x0_1 p34127x1_2
private theorem p34127x2_3 : Sum (page 34127) 64 32 (-27703) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34127x3_4 : Sum (page 34127) 96 31 22593 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34127x2_4 : Sum (page 34127) 64 63 (-5110) := join (a:=64) (n:=32) (m:=31) (z:=(-27703)) (w:=22593) p34127x2_3 p34127x3_4
private theorem p34127x0_4 : Sum (page 34127) 0 127 101 := join (a:=0) (n:=64) (m:=63) (z:=5211) (w:=(-5110)) p34127x0_2 p34127x2_4
private theorem r34127 : Mixed 34127 34128 := rect_one (certify (K:=225) (blocks:=127) (s:=(-1675)) (t:=101) (by decide +kernel) s34127x0_2 p34127x0_4 (by decide +kernel))
private theorem g34127 : Mixed 34128 34129 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s34129x0_1 : Sum (candidate 34129) 1 192 (-31) := checked (by decide +kernel)
private theorem s34129x1_2 : Sum (candidate 34129) 193 33 (-1668) := checked (by decide +kernel)
private theorem s34129x0_2 : Sum (candidate 34129) 1 225 (-1699) := join (a:=1) (n:=192) (m:=33) (z:=(-31)) (w:=(-1668)) s34129x0_1 s34129x1_2
private theorem p34129x0_1 : Sum (page 34129) 0 32 26932 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34129x1_2 : Sum (page 34129) 32 32 (-21690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34129x0_2 : Sum (page 34129) 0 64 5242 := join (a:=0) (n:=32) (m:=32) (z:=26932) (w:=(-21690)) p34129x0_1 p34129x1_2
private theorem p34129x2_3 : Sum (page 34129) 64 32 (-27690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34129x3_4 : Sum (page 34129) 96 31 22573 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34129x2_4 : Sum (page 34129) 64 63 (-5117) := join (a:=64) (n:=32) (m:=31) (z:=(-27690)) (w:=22573) p34129x2_3 p34129x3_4
private theorem p34129x0_4 : Sum (page 34129) 0 127 125 := join (a:=0) (n:=64) (m:=63) (z:=5242) (w:=(-5117)) p34129x0_2 p34129x2_4
private theorem r34129 : Mixed 34129 34130 := rect_one (certify (K:=225) (blocks:=127) (s:=(-1699)) (t:=125) (by decide +kernel) s34129x0_2 p34129x0_4 (by decide +kernel))
private theorem g34129 : Mixed 34130 34141 := from_sparse (skip_interval (n:=11) (w:=0x100e02048200a02058100602) (by decide +kernel))
private theorem s34141x0_1 : Sum (candidate 34141) 1 192 (-9) := checked (by decide +kernel)
private theorem s34141x1_2 : Sum (candidate 34141) 193 33 (-1678) := checked (by decide +kernel)
private theorem s34141x0_2 : Sum (candidate 34141) 1 225 (-1687) := join (a:=1) (n:=192) (m:=33) (z:=(-9)) (w:=(-1678)) s34141x0_1 s34141x1_2
private theorem p34141x0_1 : Sum (page 34141) 0 32 27007 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34141x1_2 : Sum (page 34141) 32 32 (-21740) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34141x0_2 : Sum (page 34141) 0 64 5267 := join (a:=0) (n:=32) (m:=32) (z:=27007) (w:=(-21740)) p34141x0_1 p34141x1_2
private theorem p34141x2_3 : Sum (page 34141) 64 32 (-27734) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34141x3_4 : Sum (page 34141) 96 31 22580 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34141x2_4 : Sum (page 34141) 64 63 (-5154) := join (a:=64) (n:=32) (m:=31) (z:=(-27734)) (w:=22580) p34141x2_3 p34141x3_4
private theorem p34141x0_4 : Sum (page 34141) 0 127 113 := join (a:=0) (n:=64) (m:=63) (z:=5267) (w:=(-5154)) p34141x0_2 p34141x2_4
private theorem r34141 : Mixed 34141 34142 := rect_one (certify (K:=225) (blocks:=127) (s:=(-1687)) (t:=113) (by decide +kernel) s34141x0_2 p34141x0_4 (by decide +kernel))
private theorem g34141 : Mixed 34142 34147 := from_sparse (skip_interval (n:=5) (w:=0x2028800602) (by decide +kernel))
private theorem s34147x0_1 : Sum (candidate 34147) 1 192 81 := checked (by decide +kernel)
private theorem s34147x1_2 : Sum (candidate 34147) 193 33 (-1680) := checked (by decide +kernel)
private theorem s34147x0_2 : Sum (candidate 34147) 1 225 (-1599) := join (a:=1) (n:=192) (m:=33) (z:=81) (w:=(-1680)) s34147x0_1 s34147x1_2
private theorem p34147x0_1 : Sum (page 34147) 0 32 26925 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34147x1_2 : Sum (page 34147) 32 32 (-21713) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34147x0_2 : Sum (page 34147) 0 64 5212 := join (a:=0) (n:=32) (m:=32) (z:=26925) (w:=(-21713)) p34147x0_1 p34147x1_2
private theorem p34147x2_3 : Sum (page 34147) 64 32 (-27742) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34147x3_4 : Sum (page 34147) 96 31 22555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34147x2_4 : Sum (page 34147) 64 63 (-5187) := join (a:=64) (n:=32) (m:=31) (z:=(-27742)) (w:=22555) p34147x2_3 p34147x3_4
private theorem p34147x0_4 : Sum (page 34147) 0 127 25 := join (a:=0) (n:=64) (m:=63) (z:=5212) (w:=(-5187)) p34147x0_2 p34147x2_4
private theorem r34147 : Mixed 34147 34148 := rect_one (certify (K:=225) (blocks:=127) (s:=(-1599)) (t:=25) (by decide +kernel) s34147x0_2 p34147x0_4 (by decide +kernel))
private theorem g34147 : Mixed 34148 34157 := from_sparse (skip_interval (n:=9) (w:=0x40d8086208068080604) (by decide +kernel))
private theorem s34157x0_1 : Sum (candidate 34157) 1 192 61 := checked (by decide +kernel)
private theorem s34157x1_2 : Sum (candidate 34157) 193 33 (-1720) := checked (by decide +kernel)
private theorem s34157x0_2 : Sum (candidate 34157) 1 225 (-1659) := join (a:=1) (n:=192) (m:=33) (z:=61) (w:=(-1720)) s34157x0_1 s34157x1_2
private theorem p34157x0_1 : Sum (page 34157) 0 32 26981 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34157x1_2 : Sum (page 34157) 32 32 (-21729) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34157x0_2 : Sum (page 34157) 0 64 5252 := join (a:=0) (n:=32) (m:=32) (z:=26981) (w:=(-21729)) p34157x0_1 p34157x1_2
private theorem p34157x2_3 : Sum (page 34157) 64 32 (-27735) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34157x3_4 : Sum (page 34157) 96 31 22568 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34157x2_4 : Sum (page 34157) 64 63 (-5167) := join (a:=64) (n:=32) (m:=31) (z:=(-27735)) (w:=22568) p34157x2_3 p34157x3_4
private theorem p34157x0_4 : Sum (page 34157) 0 127 85 := join (a:=0) (n:=64) (m:=63) (z:=5252) (w:=(-5167)) p34157x0_2 p34157x2_4
private theorem r34157 : Mixed 34157 34158 := rect_one (certify (K:=225) (blocks:=127) (s:=(-1659)) (t:=85) (by decide +kernel) s34157x0_2 p34157x0_4 (by decide +kernel))
private theorem g34157 : Mixed 34158 34159 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s34159x0_1 : Sum (candidate 34159) 1 192 57 := checked (by decide +kernel)
private theorem s34159x1_2 : Sum (candidate 34159) 193 33 (-1713) := checked (by decide +kernel)
private theorem s34159x0_2 : Sum (candidate 34159) 1 225 (-1656) := join (a:=1) (n:=192) (m:=33) (z:=57) (w:=(-1713)) s34159x0_1 s34159x1_2
private theorem p34159x0_1 : Sum (page 34159) 0 32 27010 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34159x1_2 : Sum (page 34159) 32 32 (-21784) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34159x0_2 : Sum (page 34159) 0 64 5226 := join (a:=0) (n:=32) (m:=32) (z:=27010) (w:=(-21784)) p34159x0_1 p34159x1_2
private theorem p34159x2_3 : Sum (page 34159) 64 32 (-27707) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34159x3_4 : Sum (page 34159) 96 31 22563 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34159x2_4 : Sum (page 34159) 64 63 (-5144) := join (a:=64) (n:=32) (m:=31) (z:=(-27707)) (w:=22563) p34159x2_3 p34159x3_4
private theorem p34159x0_4 : Sum (page 34159) 0 127 82 := join (a:=0) (n:=64) (m:=63) (z:=5226) (w:=(-5144)) p34159x0_2 p34159x2_4
private theorem r34159 : Mixed 34159 34160 := rect_one (certify (K:=225) (blocks:=127) (s:=(-1656)) (t:=82) (by decide +kernel) s34159x0_2 p34159x0_4 (by decide +kernel))
private theorem g34159 : Mixed 34160 34171 := from_sparse (skip_interval (n:=11) (w:=0x85e08018080a043f8080610) (by decide +kernel))
private theorem s34171x0_1 : Sum (candidate 34171) 1 192 20 := checked (by decide +kernel)
private theorem s34171x1_2 : Sum (candidate 34171) 193 33 (-1649) := checked (by decide +kernel)
private theorem s34171x0_2 : Sum (candidate 34171) 1 225 (-1629) := join (a:=1) (n:=192) (m:=33) (z:=20) (w:=(-1649)) s34171x0_1 s34171x1_2
private theorem p34171x0_1 : Sum (page 34171) 0 32 26904 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34171x1_2 : Sum (page 34171) 32 32 (-21674) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34171x0_2 : Sum (page 34171) 0 64 5230 := join (a:=0) (n:=32) (m:=32) (z:=26904) (w:=(-21674)) p34171x0_1 p34171x1_2
private theorem p34171x2_3 : Sum (page 34171) 64 32 (-27776) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34171x3_4 : Sum (page 34171) 96 31 22601 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34171x2_4 : Sum (page 34171) 64 63 (-5175) := join (a:=64) (n:=32) (m:=31) (z:=(-27776)) (w:=22601) p34171x2_3 p34171x3_4
private theorem p34171x0_4 : Sum (page 34171) 0 127 55 := join (a:=0) (n:=64) (m:=63) (z:=5230) (w:=(-5175)) p34171x0_2 p34171x2_4
private theorem r34171 : Mixed 34171 34172 := rect_one (certify (K:=225) (blocks:=127) (s:=(-1629)) (t:=55) (by decide +kernel) s34171x0_2 p34171x0_4 (by decide +kernel))
private theorem g34171 : Mixed 34172 34183 := from_sparse (skip_interval (n:=11) (w:=0x80e040180816800c8081204) (by decide +kernel))
private theorem s34183x0_1 : Sum (candidate 34183) 1 192 (-43) := checked (by decide +kernel)
private theorem s34183x1_2 : Sum (candidate 34183) 193 32 (-1620) := checked (by decide +kernel)
private theorem s34183x0_2 : Sum (candidate 34183) 1 224 (-1663) := join (a:=1) (n:=192) (m:=32) (z:=(-43)) (w:=(-1620)) s34183x0_1 s34183x1_2
private theorem p34183x0_1 : Sum (page 34183) 0 32 26978 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34183x1_2 : Sum (page 34183) 32 32 (-21718) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34183x0_2 : Sum (page 34183) 0 64 5260 := join (a:=0) (n:=32) (m:=32) (z:=26978) (w:=(-21718)) p34183x0_1 p34183x1_2
private theorem p34183x2_3 : Sum (page 34183) 64 32 (-27745) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34183x3_4 : Sum (page 34183) 96 31 22581 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34183x2_4 : Sum (page 34183) 64 63 (-5164) := join (a:=64) (n:=32) (m:=31) (z:=(-27745)) (w:=22581) p34183x2_3 p34183x3_4
private theorem p34183x0_4 : Sum (page 34183) 0 127 96 := join (a:=0) (n:=64) (m:=63) (z:=5260) (w:=(-5164)) p34183x0_2 p34183x2_4
private theorem r34183 : Mixed 34183 34184 := rect_one (certify (K:=224) (blocks:=127) (s:=(-1663)) (t:=96) (by decide +kernel) s34183x0_2 p34183x0_4 (by decide +kernel))
private theorem g34183 : Mixed 34184 34211 := from_sparse (skip_interval (n:=27) (w:=0x83620278080a04018082e08058080604028083e10048096604088080608) (by decide +kernel))
private theorem s34211x0_1 : Sum (candidate 34211) 1 192 (-117) := checked (by decide +kernel)
private theorem s34211x1_2 : Sum (candidate 34211) 193 32 (-1598) := checked (by decide +kernel)
private theorem s34211x0_2 : Sum (candidate 34211) 1 224 (-1715) := join (a:=1) (n:=192) (m:=32) (z:=(-117)) (w:=(-1598)) s34211x0_1 s34211x1_2
private theorem p34211x0_1 : Sum (page 34211) 0 32 26920 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34211x1_2 : Sum (page 34211) 32 32 (-21680) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34211x0_2 : Sum (page 34211) 0 64 5240 := join (a:=0) (n:=32) (m:=32) (z:=26920) (w:=(-21680)) p34211x0_1 p34211x1_2
private theorem p34211x2_3 : Sum (page 34211) 64 32 (-27668) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34211x3_4 : Sum (page 34211) 96 31 22576 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34211x2_4 : Sum (page 34211) 64 63 (-5092) := join (a:=64) (n:=32) (m:=31) (z:=(-27668)) (w:=22576) p34211x2_3 p34211x3_4
private theorem p34211x0_4 : Sum (page 34211) 0 127 148 := join (a:=0) (n:=64) (m:=63) (z:=5240) (w:=(-5092)) p34211x0_2 p34211x2_4
private theorem r34211 : Mixed 34211 34212 := rect_one (certify (K:=224) (blocks:=127) (s:=(-1715)) (t:=148) (by decide +kernel) s34211x0_2 p34211x0_4 (by decide +kernel))
private theorem g34211 : Mixed 34212 34213 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s34213x0_1 : Sum (candidate 34213) 1 192 (-107) := checked (by decide +kernel)
private theorem s34213x1_2 : Sum (candidate 34213) 193 32 (-1593) := checked (by decide +kernel)
private theorem s34213x0_2 : Sum (candidate 34213) 1 224 (-1700) := join (a:=1) (n:=192) (m:=32) (z:=(-107)) (w:=(-1593)) s34213x0_1 s34213x1_2
private theorem p34213x0_1 : Sum (page 34213) 0 32 26921 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34213x1_2 : Sum (page 34213) 32 32 (-21672) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34213x0_2 : Sum (page 34213) 0 64 5249 := join (a:=0) (n:=32) (m:=32) (z:=26921) (w:=(-21672)) p34213x0_1 p34213x1_2
private theorem p34213x2_3 : Sum (page 34213) 64 32 (-27667) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34213x3_4 : Sum (page 34213) 96 31 22551 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34213x2_4 : Sum (page 34213) 64 63 (-5116) := join (a:=64) (n:=32) (m:=31) (z:=(-27667)) (w:=22551) p34213x2_3 p34213x3_4
private theorem p34213x0_4 : Sum (page 34213) 0 127 133 := join (a:=0) (n:=64) (m:=63) (z:=5249) (w:=(-5116)) p34213x0_2 p34213x2_4
private theorem r34213 : Mixed 34213 34214 := rect_one (certify (K:=224) (blocks:=127) (s:=(-1700)) (t:=133) (by decide +kernel) s34213x0_2 p34213x0_4 (by decide +kernel))
private theorem g34213 : Mixed 34214 34217 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s34217x0_1 : Sum (candidate 34217) 1 192 (-77) := checked (by decide +kernel)
private theorem s34217x1_2 : Sum (candidate 34217) 193 32 (-1567) := checked (by decide +kernel)
private theorem s34217x0_2 : Sum (candidate 34217) 1 224 (-1644) := join (a:=1) (n:=192) (m:=32) (z:=(-77)) (w:=(-1567)) s34217x0_1 s34217x1_2
private theorem p34217x0_1 : Sum (page 34217) 0 32 26882 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34217x1_2 : Sum (page 34217) 32 32 (-21697) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34217x0_2 : Sum (page 34217) 0 64 5185 := join (a:=0) (n:=32) (m:=32) (z:=26882) (w:=(-21697)) p34217x0_1 p34217x1_2
private theorem p34217x2_3 : Sum (page 34217) 64 32 (-27664) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34217x3_4 : Sum (page 34217) 96 31 22556 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34217x2_4 : Sum (page 34217) 64 63 (-5108) := join (a:=64) (n:=32) (m:=31) (z:=(-27664)) (w:=22556) p34217x2_3 p34217x3_4
private theorem p34217x0_4 : Sum (page 34217) 0 127 77 := join (a:=0) (n:=64) (m:=63) (z:=5185) (w:=(-5108)) p34217x0_2 p34217x2_4
private theorem r34217 : Mixed 34217 34218 := rect_one (certify (K:=224) (blocks:=127) (s:=(-1644)) (t:=77) (by decide +kernel) s34217x0_2 p34217x0_4 (by decide +kernel))
private theorem g34217 : Mixed 34218 34231 := from_sparse (skip_interval (n:=13) (w:=0x20681012020c8400e02018102602) (by decide +kernel))
private theorem s34231x0_1 : Sum (candidate 34231) 1 192 (-155) := checked (by decide +kernel)
private theorem s34231x1_2 : Sum (candidate 34231) 193 32 (-1528) := checked (by decide +kernel)
private theorem s34231x0_2 : Sum (candidate 34231) 1 224 (-1683) := join (a:=1) (n:=192) (m:=32) (z:=(-155)) (w:=(-1528)) s34231x0_1 s34231x1_2
private theorem p34231x0_1 : Sum (page 34231) 0 32 26935 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34231x1_2 : Sum (page 34231) 32 32 (-21706) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34231x0_2 : Sum (page 34231) 0 64 5229 := join (a:=0) (n:=32) (m:=32) (z:=26935) (w:=(-21706)) p34231x0_1 p34231x1_2
private theorem p34231x2_3 : Sum (page 34231) 64 32 (-27661) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34231x3_4 : Sum (page 34231) 96 31 22548 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34231x2_4 : Sum (page 34231) 64 63 (-5113) := join (a:=64) (n:=32) (m:=31) (z:=(-27661)) (w:=22548) p34231x2_3 p34231x3_4
private theorem p34231x0_4 : Sum (page 34231) 0 127 116 := join (a:=0) (n:=64) (m:=63) (z:=5229) (w:=(-5113)) p34231x0_2 p34231x2_4
private theorem r34231 : Mixed 34231 34232 := rect_one (certify (K:=224) (blocks:=127) (s:=(-1683)) (t:=116) (by decide +kernel) s34231x0_2 p34231x0_4 (by decide +kernel))
private theorem g34231 : Mixed 34232 34253 := from_sparse (skip_interval (n:=21) (w:=0x4018083a080b80812043c808c240018080e04028080608) (by decide +kernel))
private theorem s34253x0_1 : Sum (candidate 34253) 1 192 (-154) := checked (by decide +kernel)
private theorem s34253x1_2 : Sum (candidate 34253) 193 32 (-1512) := checked (by decide +kernel)
private theorem s34253x0_2 : Sum (candidate 34253) 1 224 (-1666) := join (a:=1) (n:=192) (m:=32) (z:=(-154)) (w:=(-1512)) s34253x0_1 s34253x1_2
private theorem p34253x0_1 : Sum (page 34253) 0 32 26910 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34253x1_2 : Sum (page 34253) 32 32 (-21633) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34253x0_2 : Sum (page 34253) 0 64 5277 := join (a:=0) (n:=32) (m:=32) (z:=26910) (w:=(-21633)) p34253x0_1 p34253x1_2
private theorem p34253x2_3 : Sum (page 34253) 64 32 (-27669) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34253x3_4 : Sum (page 34253) 96 31 22491 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34253x2_4 : Sum (page 34253) 64 63 (-5178) := join (a:=64) (n:=32) (m:=31) (z:=(-27669)) (w:=22491) p34253x2_3 p34253x3_4
private theorem p34253x0_4 : Sum (page 34253) 0 127 99 := join (a:=0) (n:=64) (m:=63) (z:=5277) (w:=(-5178)) p34253x0_2 p34253x2_4
private theorem r34253 : Mixed 34253 34254 := rect_one (certify (K:=224) (blocks:=127) (s:=(-1666)) (t:=99) (by decide +kernel) s34253x0_2 p34253x0_4 (by decide +kernel))
private theorem g34253 : Mixed 34254 34259 := from_sparse (skip_interval (n:=5) (w:=0x2018400a02) (by decide +kernel))
private theorem s34259x0_1 : Sum (candidate 34259) 1 192 (-101) := checked (by decide +kernel)
private theorem s34259x1_2 : Sum (candidate 34259) 193 32 (-1558) := checked (by decide +kernel)
private theorem s34259x0_2 : Sum (candidate 34259) 1 224 (-1659) := join (a:=1) (n:=192) (m:=32) (z:=(-101)) (w:=(-1558)) s34259x0_1 s34259x1_2
private theorem p34259x0_1 : Sum (page 34259) 0 32 26892 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34259x1_2 : Sum (page 34259) 32 32 (-21668) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34259x0_2 : Sum (page 34259) 0 64 5224 := join (a:=0) (n:=32) (m:=32) (z:=26892) (w:=(-21668)) p34259x0_1 p34259x1_2
private theorem p34259x2_3 : Sum (page 34259) 64 32 (-27642) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34259x3_4 : Sum (page 34259) 96 31 22510 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34259x2_4 : Sum (page 34259) 64 63 (-5132) := join (a:=64) (n:=32) (m:=31) (z:=(-27642)) (w:=22510) p34259x2_3 p34259x3_4
private theorem p34259x0_4 : Sum (page 34259) 0 127 92 := join (a:=0) (n:=64) (m:=63) (z:=5224) (w:=(-5132)) p34259x0_2 p34259x2_4
private theorem r34259 : Mixed 34259 34260 := rect_one (certify (K:=224) (blocks:=127) (s:=(-1659)) (t:=92) (by decide +kernel) s34259x0_2 p34259x0_4 (by decide +kernel))
private theorem g34259 : Mixed 34260 34261 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s34261x0_1 : Sum (candidate 34261) 1 192 (-43) := checked (by decide +kernel)
private theorem s34261x1_2 : Sum (candidate 34261) 193 32 (-1577) := checked (by decide +kernel)
private theorem s34261x0_2 : Sum (candidate 34261) 1 224 (-1620) := join (a:=1) (n:=192) (m:=32) (z:=(-43)) (w:=(-1577)) s34261x0_1 s34261x1_2
private theorem p34261x0_1 : Sum (page 34261) 0 32 26880 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34261x1_2 : Sum (page 34261) 32 32 (-21653) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34261x0_2 : Sum (page 34261) 0 64 5227 := join (a:=0) (n:=32) (m:=32) (z:=26880) (w:=(-21653)) p34261x0_1 p34261x1_2
private theorem p34261x2_3 : Sum (page 34261) 64 32 (-27648) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34261x3_4 : Sum (page 34261) 96 31 22474 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34261x2_4 : Sum (page 34261) 64 63 (-5174) := join (a:=64) (n:=32) (m:=31) (z:=(-27648)) (w:=22474) p34261x2_3 p34261x3_4
private theorem p34261x0_4 : Sum (page 34261) 0 127 53 := join (a:=0) (n:=64) (m:=63) (z:=5227) (w:=(-5174)) p34261x0_2 p34261x2_4
private theorem r34261 : Mixed 34261 34262 := rect_one (certify (K:=224) (blocks:=127) (s:=(-1620)) (t:=53) (by decide +kernel) s34261x0_2 p34261x0_4 (by decide +kernel))
private theorem g34261 : Mixed 34262 34267 := from_sparse (skip_interval (n:=5) (w:=0x2028205e02) (by decide +kernel))
private theorem s34267x0_1 : Sum (candidate 34267) 1 192 (-31) := checked (by decide +kernel)
private theorem s34267x1_2 : Sum (candidate 34267) 193 32 (-1573) := checked (by decide +kernel)
private theorem s34267x0_2 : Sum (candidate 34267) 1 224 (-1604) := join (a:=1) (n:=192) (m:=32) (z:=(-31)) (w:=(-1573)) s34267x0_1 s34267x1_2
private theorem p34267x0_1 : Sum (page 34267) 0 32 26898 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34267x1_2 : Sum (page 34267) 32 32 (-21690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34267x0_2 : Sum (page 34267) 0 64 5208 := join (a:=0) (n:=32) (m:=32) (z:=26898) (w:=(-21690)) p34267x0_1 p34267x1_2
private theorem p34267x2_3 : Sum (page 34267) 64 32 (-27648) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34267x3_4 : Sum (page 34267) 96 31 22477 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34267x2_4 : Sum (page 34267) 64 63 (-5171) := join (a:=64) (n:=32) (m:=31) (z:=(-27648)) (w:=22477) p34267x2_3 p34267x3_4
private theorem p34267x0_4 : Sum (page 34267) 0 127 37 := join (a:=0) (n:=64) (m:=63) (z:=5208) (w:=(-5171)) p34267x0_2 p34267x2_4
private theorem r34267 : Mixed 34267 34268 := rect_one (certify (K:=224) (blocks:=127) (s:=(-1604)) (t:=37) (by decide +kernel) s34267x0_2 p34267x0_4 (by decide +kernel))
private theorem g34267 : Mixed 34268 34273 := from_sparse (skip_interval (n:=5) (w:=0x20158080604) (by decide +kernel))
private theorem s34273x0_1 : Sum (candidate 34273) 1 192 8 := checked (by decide +kernel)
private theorem s34273x1_2 : Sum (candidate 34273) 193 32 (-1575) := checked (by decide +kernel)
private theorem s34273x0_2 : Sum (candidate 34273) 1 224 (-1567) := join (a:=1) (n:=192) (m:=32) (z:=8) (w:=(-1575)) s34273x0_1 s34273x1_2
private theorem p34273x0_1 : Sum (page 34273) 0 32 26887 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34273x1_2 : Sum (page 34273) 32 32 (-21675) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34273x0_2 : Sum (page 34273) 0 64 5212 := join (a:=0) (n:=32) (m:=32) (z:=26887) (w:=(-21675)) p34273x0_1 p34273x1_2
private theorem p34273x2_3 : Sum (page 34273) 64 32 (-27642) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34273x3_4 : Sum (page 34273) 96 31 22430 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34273x2_4 : Sum (page 34273) 64 63 (-5212) := join (a:=64) (n:=32) (m:=31) (z:=(-27642)) (w:=22430) p34273x2_3 p34273x3_4
private theorem p34273x0_4 : Sum (page 34273) 0 127 0 := join (a:=0) (n:=64) (m:=63) (z:=5212) (w:=(-5212)) p34273x0_2 p34273x2_4
private theorem r34273 : Mixed 34273 34274 := rect_one (certify (K:=224) (blocks:=127) (s:=(-1567)) (t:=0) (by decide +kernel) s34273x0_2 p34273x0_4 (by decide +kernel))
private theorem g34273 : Mixed 34274 34283 := from_sparse (skip_interval (n:=9) (w:=0x2048200e024b8100602) (by decide +kernel))
private theorem s34283x0_1 : Sum (candidate 34283) 1 192 37 := checked (by decide +kernel)
private theorem s34283x1_2 : Sum (candidate 34283) 193 32 (-1591) := checked (by decide +kernel)
private theorem s34283x0_2 : Sum (candidate 34283) 1 224 (-1554) := join (a:=1) (n:=192) (m:=32) (z:=37) (w:=(-1591)) s34283x0_1 s34283x1_2
private theorem p34283x0_1 : Sum (page 34283) 0 32 26771 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34283x1_2 : Sum (page 34283) 32 32 (-21617) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34283x0_2 : Sum (page 34283) 0 64 5154 := join (a:=0) (n:=32) (m:=32) (z:=26771) (w:=(-21617)) p34283x0_1 p34283x1_2
private theorem p34283x2_3 : Sum (page 34283) 64 32 (-27641) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34283x3_4 : Sum (page 34283) 96 31 22474 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34283x2_4 : Sum (page 34283) 64 63 (-5167) := join (a:=64) (n:=32) (m:=31) (z:=(-27641)) (w:=22474) p34283x2_3 p34283x3_4
private theorem p34283x0_4 : Sum (page 34283) 0 127 (-13) := join (a:=0) (n:=64) (m:=63) (z:=5154) (w:=(-5167)) p34283x0_2 p34283x2_4
private theorem r34283 : Mixed 34283 34284 := rect_one (certify (K:=224) (blocks:=127) (s:=(-1554)) (t:=(-13)) (by decide +kernel) s34283x0_2 p34283x0_4 (by decide +kernel))
private theorem g34283 : Mixed 34284 34297 := from_sparse (skip_interval (n:=13) (w:=0x80280806041a8082210018080a04) (by decide +kernel))
private theorem s34297x0_1 : Sum (candidate 34297) 1 192 32 := checked (by decide +kernel)
private theorem s34297x1_2 : Sum (candidate 34297) 193 32 (-1642) := checked (by decide +kernel)
private theorem s34297x0_2 : Sum (candidate 34297) 1 224 (-1610) := join (a:=1) (n:=192) (m:=32) (z:=32) (w:=(-1642)) s34297x0_1 s34297x1_2
private theorem p34297x0_1 : Sum (page 34297) 0 32 26853 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34297x1_2 : Sum (page 34297) 32 32 (-21642) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34297x0_2 : Sum (page 34297) 0 64 5211 := join (a:=0) (n:=32) (m:=32) (z:=26853) (w:=(-21642)) p34297x0_1 p34297x1_2
private theorem p34297x2_3 : Sum (page 34297) 64 32 (-27631) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34297x3_4 : Sum (page 34297) 96 31 22463 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34297x2_4 : Sum (page 34297) 64 63 (-5168) := join (a:=64) (n:=32) (m:=31) (z:=(-27631)) (w:=22463) p34297x2_3 p34297x3_4
private theorem p34297x0_4 : Sum (page 34297) 0 127 43 := join (a:=0) (n:=64) (m:=63) (z:=5211) (w:=(-5168)) p34297x0_2 p34297x2_4
private theorem r34297 : Mixed 34297 34298 := rect_one (certify (K:=224) (blocks:=127) (s:=(-1610)) (t:=43) (by decide +kernel) s34297x0_2 p34297x0_4 (by decide +kernel))
private theorem g34297 : Mixed 34298 34301 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s34301x0_1 : Sum (candidate 34301) 1 192 30 := checked (by decide +kernel)
private theorem s34301x1_2 : Sum (candidate 34301) 193 32 (-1654) := checked (by decide +kernel)
private theorem s34301x0_2 : Sum (candidate 34301) 1 224 (-1624) := join (a:=1) (n:=192) (m:=32) (z:=30) (w:=(-1654)) s34301x0_1 s34301x1_2
private theorem p34301x0_1 : Sum (page 34301) 0 32 26865 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34301x1_2 : Sum (page 34301) 32 32 (-21621) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34301x0_2 : Sum (page 34301) 0 64 5244 := join (a:=0) (n:=32) (m:=32) (z:=26865) (w:=(-21621)) p34301x0_1 p34301x1_2
private theorem p34301x2_3 : Sum (page 34301) 64 32 (-27649) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34301x3_4 : Sum (page 34301) 96 31 22462 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34301x2_4 : Sum (page 34301) 64 63 (-5187) := join (a:=64) (n:=32) (m:=31) (z:=(-27649)) (w:=22462) p34301x2_3 p34301x3_4
private theorem p34301x0_4 : Sum (page 34301) 0 127 57 := join (a:=0) (n:=64) (m:=63) (z:=5244) (w:=(-5187)) p34301x0_2 p34301x2_4
private theorem r34301 : Mixed 34301 34302 := rect_one (certify (K:=224) (blocks:=127) (s:=(-1624)) (t:=57) (by decide +kernel) s34301x0_2 p34301x0_4 (by decide +kernel))
private theorem g34301 : Mixed 34302 34303 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s34303x0_1 : Sum (candidate 34303) 1 192 49 := checked (by decide +kernel)
private theorem s34303x1_2 : Sum (candidate 34303) 193 32 (-1648) := checked (by decide +kernel)
private theorem s34303x0_2 : Sum (candidate 34303) 1 224 (-1599) := join (a:=1) (n:=192) (m:=32) (z:=49) (w:=(-1648)) s34303x0_1 s34303x1_2
private theorem p34303x0_1 : Sum (page 34303) 0 32 26846 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34303x1_2 : Sum (page 34303) 32 32 (-21660) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34303x0_2 : Sum (page 34303) 0 64 5186 := join (a:=0) (n:=32) (m:=32) (z:=26846) (w:=(-21660)) p34303x0_1 p34303x1_2
private theorem p34303x2_3 : Sum (page 34303) 64 32 (-27632) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34303x3_4 : Sum (page 34303) 96 31 22478 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34303x2_4 : Sum (page 34303) 64 63 (-5154) := join (a:=64) (n:=32) (m:=31) (z:=(-27632)) (w:=22478) p34303x2_3 p34303x3_4
private theorem p34303x0_4 : Sum (page 34303) 0 127 32 := join (a:=0) (n:=64) (m:=63) (z:=5186) (w:=(-5154)) p34303x0_2 p34303x2_4
private theorem r34303 : Mixed 34303 34304 := rect_one (certify (K:=224) (blocks:=127) (s:=(-1599)) (t:=32) (by decide +kernel) s34303x0_2 p34303x0_4 (by decide +kernel))
private theorem g34303 : Mixed 34304 34313 := from_sparse (skip_interval (n:=9) (w:=0x8018081604038080643) (by decide +kernel))
private theorem h0_1 : Mixed 33791 33792 := r33791
private theorem h1_2 : Mixed 33792 33797 := g33791
private theorem h2_3 : Mixed 33797 33798 := r33797
private theorem h1_3 : Mixed 33792 33798 := mixed_join (b:=33797) h1_2 h2_3
private theorem h0_3 : Mixed 33791 33798 := mixed_join (b:=33792) h0_1 h1_3
private theorem h3_4 : Mixed 33798 33809 := g33797
private theorem h4_5 : Mixed 33809 33810 := r33809
private theorem h5_6 : Mixed 33810 33811 := g33809
private theorem h4_6 : Mixed 33809 33811 := mixed_join (b:=33810) h4_5 h5_6
private theorem h3_6 : Mixed 33798 33811 := mixed_join (b:=33809) h3_4 h4_6
private theorem h0_6 : Mixed 33791 33811 := mixed_join (b:=33798) h0_3 h3_6
private theorem h6_7 : Mixed 33811 33812 := r33811
private theorem h7_8 : Mixed 33812 33827 := g33811
private theorem h8_9 : Mixed 33827 33828 := r33827
private theorem h7_9 : Mixed 33812 33828 := mixed_join (b:=33827) h7_8 h8_9
private theorem h6_9 : Mixed 33811 33828 := mixed_join (b:=33812) h6_7 h7_9
private theorem h9_10 : Mixed 33828 33829 := g33827
private theorem h10_11 : Mixed 33829 33830 := r33829
private theorem h11_12 : Mixed 33830 33851 := g33829
private theorem h10_12 : Mixed 33829 33851 := mixed_join (b:=33830) h10_11 h11_12
private theorem h9_12 : Mixed 33828 33851 := mixed_join (b:=33829) h9_10 h10_12
private theorem h6_12 : Mixed 33811 33851 := mixed_join (b:=33828) h6_9 h9_12
private theorem h0_12 : Mixed 33791 33851 := mixed_join (b:=33811) h0_6 h6_12
private theorem h12_13 : Mixed 33851 33852 := r33851
private theorem h13_14 : Mixed 33852 33857 := g33851
private theorem h14_15 : Mixed 33857 33858 := r33857
private theorem h13_15 : Mixed 33852 33858 := mixed_join (b:=33857) h13_14 h14_15
private theorem h12_15 : Mixed 33851 33858 := mixed_join (b:=33852) h12_13 h13_15
private theorem h15_16 : Mixed 33858 33863 := g33857
private theorem h16_17 : Mixed 33863 33864 := r33863
private theorem h17_18 : Mixed 33864 33871 := g33863
private theorem h16_18 : Mixed 33863 33871 := mixed_join (b:=33864) h16_17 h17_18
private theorem h15_18 : Mixed 33858 33871 := mixed_join (b:=33863) h15_16 h16_18
private theorem h12_18 : Mixed 33851 33871 := mixed_join (b:=33858) h12_15 h15_18
private theorem h18_19 : Mixed 33871 33872 := r33871
private theorem h19_20 : Mixed 33872 33889 := g33871
private theorem h20_21 : Mixed 33889 33890 := r33889
private theorem h19_21 : Mixed 33872 33890 := mixed_join (b:=33889) h19_20 h20_21
private theorem h18_21 : Mixed 33871 33890 := mixed_join (b:=33872) h18_19 h19_21
private theorem h21_22 : Mixed 33890 33893 := g33889
private theorem h22_23 : Mixed 33893 33894 := r33893
private theorem h23_24 : Mixed 33894 33911 := g33893
private theorem h22_24 : Mixed 33893 33911 := mixed_join (b:=33894) h22_23 h23_24
private theorem h21_24 : Mixed 33890 33911 := mixed_join (b:=33893) h21_22 h22_24
private theorem h18_24 : Mixed 33871 33911 := mixed_join (b:=33890) h18_21 h21_24
private theorem h12_24 : Mixed 33851 33911 := mixed_join (b:=33871) h12_18 h18_24
private theorem h0_24 : Mixed 33791 33911 := mixed_join (b:=33851) h0_12 h12_24
private theorem h24_25 : Mixed 33911 33912 := r33911
private theorem h25_26 : Mixed 33912 33923 := g33911
private theorem h26_27 : Mixed 33923 33924 := r33923
private theorem h25_27 : Mixed 33912 33924 := mixed_join (b:=33923) h25_26 h26_27
private theorem h24_27 : Mixed 33911 33924 := mixed_join (b:=33912) h24_25 h25_27
private theorem h27_28 : Mixed 33924 33931 := g33923
private theorem h28_29 : Mixed 33931 33932 := r33931
private theorem h29_30 : Mixed 33932 33937 := g33931
private theorem h28_30 : Mixed 33931 33937 := mixed_join (b:=33932) h28_29 h29_30
private theorem h27_30 : Mixed 33924 33937 := mixed_join (b:=33931) h27_28 h28_30
private theorem h24_30 : Mixed 33911 33937 := mixed_join (b:=33924) h24_27 h27_30
private theorem h30_31 : Mixed 33937 33938 := r33937
private theorem h31_32 : Mixed 33938 33941 := g33937
private theorem h32_33 : Mixed 33941 33942 := r33941
private theorem h31_33 : Mixed 33938 33942 := mixed_join (b:=33941) h31_32 h32_33
private theorem h30_33 : Mixed 33937 33942 := mixed_join (b:=33938) h30_31 h31_33
private theorem h33_34 : Mixed 33942 33961 := g33941
private theorem h34_35 : Mixed 33961 33962 := r33961
private theorem h35_36 : Mixed 33962 33967 := g33961
private theorem h34_36 : Mixed 33961 33967 := mixed_join (b:=33962) h34_35 h35_36
private theorem h33_36 : Mixed 33942 33967 := mixed_join (b:=33961) h33_34 h34_36
private theorem h30_36 : Mixed 33937 33967 := mixed_join (b:=33942) h30_33 h33_36
private theorem h24_36 : Mixed 33911 33967 := mixed_join (b:=33937) h24_30 h30_36
private theorem h36_37 : Mixed 33967 33968 := r33967
private theorem h37_38 : Mixed 33968 33997 := g33967
private theorem h38_39 : Mixed 33997 33998 := r33997
private theorem h37_39 : Mixed 33968 33998 := mixed_join (b:=33997) h37_38 h38_39
private theorem h36_39 : Mixed 33967 33998 := mixed_join (b:=33968) h36_37 h37_39
private theorem h39_40 : Mixed 33998 34019 := g33997
private theorem h40_41 : Mixed 34019 34020 := r34019
private theorem h41_42 : Mixed 34020 34031 := g34019
private theorem h40_42 : Mixed 34019 34031 := mixed_join (b:=34020) h40_41 h41_42
private theorem h39_42 : Mixed 33998 34031 := mixed_join (b:=34019) h39_40 h40_42
private theorem h36_42 : Mixed 33967 34031 := mixed_join (b:=33998) h36_39 h39_42
private theorem h42_43 : Mixed 34031 34032 := r34031
private theorem h43_44 : Mixed 34032 34033 := g34031
private theorem h44_45 : Mixed 34033 34034 := r34033
private theorem h43_45 : Mixed 34032 34034 := mixed_join (b:=34033) h43_44 h44_45
private theorem h42_45 : Mixed 34031 34034 := mixed_join (b:=34032) h42_43 h43_45
private theorem h45_46 : Mixed 34034 34039 := g34033
private theorem h46_47 : Mixed 34039 34040 := r34039
private theorem h47_48 : Mixed 34040 34057 := g34039
private theorem h46_48 : Mixed 34039 34057 := mixed_join (b:=34040) h46_47 h47_48
private theorem h45_48 : Mixed 34034 34057 := mixed_join (b:=34039) h45_46 h46_48
private theorem h42_48 : Mixed 34031 34057 := mixed_join (b:=34034) h42_45 h45_48
private theorem h36_48 : Mixed 33967 34057 := mixed_join (b:=34031) h36_42 h42_48
private theorem h24_48 : Mixed 33911 34057 := mixed_join (b:=33967) h24_36 h36_48
private theorem h0_48 : Mixed 33791 34057 := mixed_join (b:=33911) h0_24 h24_48
private theorem h48_49 : Mixed 34057 34058 := r34057
private theorem h49_50 : Mixed 34058 34061 := g34057
private theorem h50_51 : Mixed 34061 34062 := r34061
private theorem h49_51 : Mixed 34058 34062 := mixed_join (b:=34061) h49_50 h50_51
private theorem h48_51 : Mixed 34057 34062 := mixed_join (b:=34058) h48_49 h49_51
private theorem h51_52 : Mixed 34062 34123 := g34061
private theorem h52_53 : Mixed 34123 34124 := r34123
private theorem h53_54 : Mixed 34124 34127 := g34123
private theorem h52_54 : Mixed 34123 34127 := mixed_join (b:=34124) h52_53 h53_54
private theorem h51_54 : Mixed 34062 34127 := mixed_join (b:=34123) h51_52 h52_54
private theorem h48_54 : Mixed 34057 34127 := mixed_join (b:=34062) h48_51 h51_54
private theorem h54_55 : Mixed 34127 34128 := r34127
private theorem h55_56 : Mixed 34128 34129 := g34127
private theorem h56_57 : Mixed 34129 34130 := r34129
private theorem h55_57 : Mixed 34128 34130 := mixed_join (b:=34129) h55_56 h56_57
private theorem h54_57 : Mixed 34127 34130 := mixed_join (b:=34128) h54_55 h55_57
private theorem h57_58 : Mixed 34130 34141 := g34129
private theorem h58_59 : Mixed 34141 34142 := r34141
private theorem h59_60 : Mixed 34142 34147 := g34141
private theorem h58_60 : Mixed 34141 34147 := mixed_join (b:=34142) h58_59 h59_60
private theorem h57_60 : Mixed 34130 34147 := mixed_join (b:=34141) h57_58 h58_60
private theorem h54_60 : Mixed 34127 34147 := mixed_join (b:=34130) h54_57 h57_60
private theorem h48_60 : Mixed 34057 34147 := mixed_join (b:=34127) h48_54 h54_60
private theorem h60_61 : Mixed 34147 34148 := r34147
private theorem h61_62 : Mixed 34148 34157 := g34147
private theorem h62_63 : Mixed 34157 34158 := r34157
private theorem h61_63 : Mixed 34148 34158 := mixed_join (b:=34157) h61_62 h62_63
private theorem h60_63 : Mixed 34147 34158 := mixed_join (b:=34148) h60_61 h61_63
private theorem h63_64 : Mixed 34158 34159 := g34157
private theorem h64_65 : Mixed 34159 34160 := r34159
private theorem h65_66 : Mixed 34160 34171 := g34159
private theorem h64_66 : Mixed 34159 34171 := mixed_join (b:=34160) h64_65 h65_66
private theorem h63_66 : Mixed 34158 34171 := mixed_join (b:=34159) h63_64 h64_66
private theorem h60_66 : Mixed 34147 34171 := mixed_join (b:=34158) h60_63 h63_66
private theorem h66_67 : Mixed 34171 34172 := r34171
private theorem h67_68 : Mixed 34172 34183 := g34171
private theorem h68_69 : Mixed 34183 34184 := r34183
private theorem h67_69 : Mixed 34172 34184 := mixed_join (b:=34183) h67_68 h68_69
private theorem h66_69 : Mixed 34171 34184 := mixed_join (b:=34172) h66_67 h67_69
private theorem h69_70 : Mixed 34184 34211 := g34183
private theorem h70_71 : Mixed 34211 34212 := r34211
private theorem h71_72 : Mixed 34212 34213 := g34211
private theorem h70_72 : Mixed 34211 34213 := mixed_join (b:=34212) h70_71 h71_72
private theorem h69_72 : Mixed 34184 34213 := mixed_join (b:=34211) h69_70 h70_72
private theorem h66_72 : Mixed 34171 34213 := mixed_join (b:=34184) h66_69 h69_72
private theorem h60_72 : Mixed 34147 34213 := mixed_join (b:=34171) h60_66 h66_72
private theorem h48_72 : Mixed 34057 34213 := mixed_join (b:=34147) h48_60 h60_72
private theorem h72_73 : Mixed 34213 34214 := r34213
private theorem h73_74 : Mixed 34214 34217 := g34213
private theorem h74_75 : Mixed 34217 34218 := r34217
private theorem h73_75 : Mixed 34214 34218 := mixed_join (b:=34217) h73_74 h74_75
private theorem h72_75 : Mixed 34213 34218 := mixed_join (b:=34214) h72_73 h73_75
private theorem h75_76 : Mixed 34218 34231 := g34217
private theorem h76_77 : Mixed 34231 34232 := r34231
private theorem h77_78 : Mixed 34232 34253 := g34231
private theorem h76_78 : Mixed 34231 34253 := mixed_join (b:=34232) h76_77 h77_78
private theorem h75_78 : Mixed 34218 34253 := mixed_join (b:=34231) h75_76 h76_78
private theorem h72_78 : Mixed 34213 34253 := mixed_join (b:=34218) h72_75 h75_78
private theorem h78_79 : Mixed 34253 34254 := r34253
private theorem h79_80 : Mixed 34254 34259 := g34253
private theorem h80_81 : Mixed 34259 34260 := r34259
private theorem h79_81 : Mixed 34254 34260 := mixed_join (b:=34259) h79_80 h80_81
private theorem h78_81 : Mixed 34253 34260 := mixed_join (b:=34254) h78_79 h79_81
private theorem h81_82 : Mixed 34260 34261 := g34259
private theorem h82_83 : Mixed 34261 34262 := r34261
private theorem h83_84 : Mixed 34262 34267 := g34261
private theorem h82_84 : Mixed 34261 34267 := mixed_join (b:=34262) h82_83 h83_84
private theorem h81_84 : Mixed 34260 34267 := mixed_join (b:=34261) h81_82 h82_84
private theorem h78_84 : Mixed 34253 34267 := mixed_join (b:=34260) h78_81 h81_84
private theorem h72_84 : Mixed 34213 34267 := mixed_join (b:=34253) h72_78 h78_84
private theorem h84_85 : Mixed 34267 34268 := r34267
private theorem h85_86 : Mixed 34268 34273 := g34267
private theorem h86_87 : Mixed 34273 34274 := r34273
private theorem h85_87 : Mixed 34268 34274 := mixed_join (b:=34273) h85_86 h86_87
private theorem h84_87 : Mixed 34267 34274 := mixed_join (b:=34268) h84_85 h85_87
private theorem h87_88 : Mixed 34274 34283 := g34273
private theorem h88_89 : Mixed 34283 34284 := r34283
private theorem h89_90 : Mixed 34284 34297 := g34283
private theorem h88_90 : Mixed 34283 34297 := mixed_join (b:=34284) h88_89 h89_90
private theorem h87_90 : Mixed 34274 34297 := mixed_join (b:=34283) h87_88 h88_90
private theorem h84_90 : Mixed 34267 34297 := mixed_join (b:=34274) h84_87 h87_90
private theorem h90_91 : Mixed 34297 34298 := r34297
private theorem h91_92 : Mixed 34298 34301 := g34297
private theorem h92_93 : Mixed 34301 34302 := r34301
private theorem h91_93 : Mixed 34298 34302 := mixed_join (b:=34301) h91_92 h92_93
private theorem h90_93 : Mixed 34297 34302 := mixed_join (b:=34298) h90_91 h91_93
private theorem h93_94 : Mixed 34302 34303 := g34301
private theorem h94_95 : Mixed 34303 34304 := r34303
private theorem h95_96 : Mixed 34304 34313 := g34303
private theorem h94_96 : Mixed 34303 34313 := mixed_join (b:=34304) h94_95 h95_96
private theorem h93_96 : Mixed 34302 34313 := mixed_join (b:=34303) h93_94 h94_96
private theorem h90_96 : Mixed 34297 34313 := mixed_join (b:=34302) h90_93 h93_96
private theorem h84_96 : Mixed 34267 34313 := mixed_join (b:=34297) h84_90 h90_96
private theorem h72_96 : Mixed 34213 34313 := mixed_join (b:=34267) h72_84 h84_96
private theorem h48_96 : Mixed 34057 34313 := mixed_join (b:=34213) h48_72 h72_96
private theorem h0_96 : Mixed 33791 34313 := mixed_join (b:=34057) h0_48 h48_96
public theorem rows : Mixed 33791 34313 := h0_96
end ButheNumeric.Rect.RectGroup077
