module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup083
private theorem s36833x0_1 : Sum (candidate 36833) 1 192 (-776) := checked (by decide +kernel)
private theorem s36833x1_2 : Sum (candidate 36833) 193 23 (-466) := checked (by decide +kernel)
private theorem s36833x0_2 : Sum (candidate 36833) 1 215 (-1242) := join (a:=1) (n:=192) (m:=23) (z:=(-776)) (w:=(-466)) s36833x0_1 s36833x1_2
private theorem p36833x0_1 : Sum (page 36833) 0 32 24986 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36833x1_2 : Sum (page 36833) 32 32 (-20140) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36833x0_2 : Sum (page 36833) 0 64 4846 := join (a:=0) (n:=32) (m:=32) (z:=24986) (w:=(-20140)) p36833x0_1 p36833x1_2
private theorem p36833x2_3 : Sum (page 36833) 64 32 (-25744) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36833x3_4 : Sum (page 36833) 96 27 24076 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36833x2_4 : Sum (page 36833) 64 59 (-1668) := join (a:=64) (n:=32) (m:=27) (z:=(-25744)) (w:=24076) p36833x2_3 p36833x3_4
private theorem p36833x0_4 : Sum (page 36833) 0 123 3178 := join (a:=0) (n:=64) (m:=59) (z:=4846) (w:=(-1668)) p36833x0_2 p36833x2_4
private theorem r36833 : Mixed 36833 36834 := rect_one (certify (K:=215) (blocks:=123) (s:=(-1242)) (t:=3178) (by decide +kernel) s36833x0_2 p36833x0_4 (by decide +kernel))
private theorem g36833 : Mixed 36834 36847 := from_sparse (skip_interval (n:=13) (w:=0x2028100602038201602048100a02) (by decide +kernel))
private theorem s36847x0_1 : Sum (candidate 36847) 1 192 (-836) := checked (by decide +kernel)
private theorem s36847x1_2 : Sum (candidate 36847) 193 23 (-459) := checked (by decide +kernel)
private theorem s36847x0_2 : Sum (candidate 36847) 1 215 (-1295) := join (a:=1) (n:=192) (m:=23) (z:=(-836)) (w:=(-459)) s36847x0_1 s36847x1_2
private theorem p36847x0_1 : Sum (page 36847) 0 32 24989 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36847x1_2 : Sum (page 36847) 32 32 (-20131) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36847x0_2 : Sum (page 36847) 0 64 4858 := join (a:=0) (n:=32) (m:=32) (z:=24989) (w:=(-20131)) p36847x0_1 p36847x1_2
private theorem p36847x2_3 : Sum (page 36847) 64 32 (-25715) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36847x3_4 : Sum (page 36847) 96 27 24088 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36847x2_4 : Sum (page 36847) 64 59 (-1627) := join (a:=64) (n:=32) (m:=27) (z:=(-25715)) (w:=24088) p36847x2_3 p36847x3_4
private theorem p36847x0_4 : Sum (page 36847) 0 123 3231 := join (a:=0) (n:=64) (m:=59) (z:=4858) (w:=(-1627)) p36847x0_2 p36847x2_4
private theorem r36847 : Mixed 36847 36848 := rect_one (certify (K:=215) (blocks:=123) (s:=(-1295)) (t:=3231) (by decide +kernel) s36847x0_2 p36847x0_4 (by decide +kernel))
private theorem g36847 : Mixed 36848 36857 := from_sparse (skip_interval (n:=9) (w:=0x8288091204158080610) (by decide +kernel))
private theorem s36857x0_1 : Sum (candidate 36857) 1 192 (-833) := checked (by decide +kernel)
private theorem s36857x1_2 : Sum (candidate 36857) 193 23 (-429) := checked (by decide +kernel)
private theorem s36857x0_2 : Sum (candidate 36857) 1 215 (-1262) := join (a:=1) (n:=192) (m:=23) (z:=(-833)) (w:=(-429)) s36857x0_1 s36857x1_2
private theorem p36857x0_1 : Sum (page 36857) 0 32 24995 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36857x1_2 : Sum (page 36857) 32 32 (-20136) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36857x0_2 : Sum (page 36857) 0 64 4859 := join (a:=0) (n:=32) (m:=32) (z:=24995) (w:=(-20136)) p36857x0_1 p36857x1_2
private theorem p36857x2_3 : Sum (page 36857) 64 32 (-25731) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36857x3_4 : Sum (page 36857) 96 27 24070 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36857x2_4 : Sum (page 36857) 64 59 (-1661) := join (a:=64) (n:=32) (m:=27) (z:=(-25731)) (w:=24070) p36857x2_3 p36857x3_4
private theorem p36857x0_4 : Sum (page 36857) 0 123 3198 := join (a:=0) (n:=64) (m:=59) (z:=4859) (w:=(-1661)) p36857x0_2 p36857x2_4
private theorem r36857 : Mixed 36857 36858 := rect_one (certify (K:=215) (blocks:=123) (s:=(-1262)) (t:=3198) (by decide +kernel) s36857x0_2 p36857x0_4 (by decide +kernel))
private theorem g36857 : Mixed 36858 36871 := from_sparse (skip_interval (n:=13) (w:=0x2038100602028257e02018103a02) (by decide +kernel))
private theorem s36871x0_1 : Sum (candidate 36871) 1 192 (-865) := checked (by decide +kernel)
private theorem s36871x1_2 : Sum (candidate 36871) 193 23 (-426) := checked (by decide +kernel)
private theorem s36871x0_2 : Sum (candidate 36871) 1 215 (-1291) := join (a:=1) (n:=192) (m:=23) (z:=(-865)) (w:=(-426)) s36871x0_1 s36871x1_2
private theorem p36871x0_1 : Sum (page 36871) 0 32 25013 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36871x1_2 : Sum (page 36871) 32 32 (-20198) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36871x0_2 : Sum (page 36871) 0 64 4815 := join (a:=0) (n:=32) (m:=32) (z:=25013) (w:=(-20198)) p36871x0_1 p36871x1_2
private theorem p36871x2_3 : Sum (page 36871) 64 32 (-25727) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36871x3_4 : Sum (page 36871) 96 27 24139 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36871x2_4 : Sum (page 36871) 64 59 (-1588) := join (a:=64) (n:=32) (m:=27) (z:=(-25727)) (w:=24139) p36871x2_3 p36871x3_4
private theorem p36871x0_4 : Sum (page 36871) 0 123 3227 := join (a:=0) (n:=64) (m:=59) (z:=4815) (w:=(-1588)) p36871x0_2 p36871x2_4
private theorem r36871 : Mixed 36871 36872 := rect_one (certify (K:=215) (blocks:=123) (s:=(-1291)) (t:=3227) (by decide +kernel) s36871x0_2 p36871x0_4 (by decide +kernel))
private theorem g36871 : Mixed 36872 36877 := from_sparse (skip_interval (n:=5) (w:=0x41d8081208) (by decide +kernel))
private theorem s36877x0_1 : Sum (candidate 36877) 1 192 (-900) := checked (by decide +kernel)
private theorem s36877x1_2 : Sum (candidate 36877) 193 23 (-383) := checked (by decide +kernel)
private theorem s36877x0_2 : Sum (candidate 36877) 1 215 (-1283) := join (a:=1) (n:=192) (m:=23) (z:=(-900)) (w:=(-383)) s36877x0_1 s36877x1_2
private theorem p36877x0_1 : Sum (page 36877) 0 32 24985 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36877x1_2 : Sum (page 36877) 32 32 (-20134) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36877x0_2 : Sum (page 36877) 0 64 4851 := join (a:=0) (n:=32) (m:=32) (z:=24985) (w:=(-20134)) p36877x0_1 p36877x1_2
private theorem p36877x2_3 : Sum (page 36877) 64 32 (-25722) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36877x3_4 : Sum (page 36877) 96 27 24090 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36877x2_4 : Sum (page 36877) 64 59 (-1632) := join (a:=64) (n:=32) (m:=27) (z:=(-25722)) (w:=24090) p36877x2_3 p36877x3_4
private theorem p36877x0_4 : Sum (page 36877) 0 123 3219 := join (a:=0) (n:=64) (m:=59) (z:=4851) (w:=(-1632)) p36877x0_2 p36877x2_4
private theorem r36877 : Mixed 36877 36878 := rect_one (certify (K:=215) (blocks:=123) (s:=(-1283)) (t:=3219) (by decide +kernel) s36877x0_2 p36877x0_4 (by decide +kernel))
private theorem g36877 : Mixed 36878 36887 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02068400602) (by decide +kernel))
private theorem s36887x0_1 : Sum (candidate 36887) 1 192 (-939) := checked (by decide +kernel)
private theorem s36887x1_2 : Sum (candidate 36887) 193 23 (-338) := checked (by decide +kernel)
private theorem s36887x0_2 : Sum (candidate 36887) 1 215 (-1277) := join (a:=1) (n:=192) (m:=23) (z:=(-939)) (w:=(-338)) s36887x0_1 s36887x1_2
private theorem p36887x0_1 : Sum (page 36887) 0 32 24932 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36887x1_2 : Sum (page 36887) 32 32 (-20123) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36887x0_2 : Sum (page 36887) 0 64 4809 := join (a:=0) (n:=32) (m:=32) (z:=24932) (w:=(-20123)) p36887x0_1 p36887x1_2
private theorem p36887x2_3 : Sum (page 36887) 64 32 (-25681) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36887x3_4 : Sum (page 36887) 96 27 24085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36887x2_4 : Sum (page 36887) 64 59 (-1596) := join (a:=64) (n:=32) (m:=27) (z:=(-25681)) (w:=24085) p36887x2_3 p36887x3_4
private theorem p36887x0_4 : Sum (page 36887) 0 123 3213 := join (a:=0) (n:=64) (m:=59) (z:=4809) (w:=(-1596)) p36887x0_2 p36887x2_4
private theorem r36887 : Mixed 36887 36888 := rect_one (certify (K:=215) (blocks:=123) (s:=(-1277)) (t:=3213) (by decide +kernel) s36887x0_2 p36887x0_4 (by decide +kernel))
private theorem g36887 : Mixed 36888 36899 := from_sparse (skip_interval (n:=11) (w:=0x80620028089e04048084a08) (by decide +kernel))
private theorem s36899x0_1 : Sum (candidate 36899) 1 192 (-999) := checked (by decide +kernel)
private theorem s36899x1_2 : Sum (candidate 36899) 193 24 (-297) := checked (by decide +kernel)
private theorem s36899x0_2 : Sum (candidate 36899) 1 216 (-1296) := join (a:=1) (n:=192) (m:=24) (z:=(-999)) (w:=(-297)) s36899x0_1 s36899x1_2
private theorem p36899x0_1 : Sum (page 36899) 0 32 24970 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36899x1_2 : Sum (page 36899) 32 32 (-20109) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36899x0_2 : Sum (page 36899) 0 64 4861 := join (a:=0) (n:=32) (m:=32) (z:=24970) (w:=(-20109)) p36899x0_1 p36899x1_2
private theorem p36899x2_3 : Sum (page 36899) 64 32 (-25644) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36899x3_4 : Sum (page 36899) 96 26 27048 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36899x2_4 : Sum (page 36899) 64 58 1404 := join (a:=64) (n:=32) (m:=26) (z:=(-25644)) (w:=27048) p36899x2_3 p36899x3_4
private theorem p36899x0_4 : Sum (page 36899) 0 122 6265 := join (a:=0) (n:=64) (m:=58) (z:=4861) (w:=1404) p36899x0_2 p36899x2_4
private theorem r36899 : Mixed 36899 36900 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1296)) (t:=6265) (by decide +kernel) s36899x0_2 p36899x0_4 (by decide +kernel))
private theorem g36899 : Mixed 36900 36901 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s36901x0_1 : Sum (candidate 36901) 1 192 (-1013) := checked (by decide +kernel)
private theorem s36901x1_2 : Sum (candidate 36901) 193 24 (-311) := checked (by decide +kernel)
private theorem s36901x0_2 : Sum (candidate 36901) 1 216 (-1324) := join (a:=1) (n:=192) (m:=24) (z:=(-1013)) (w:=(-311)) s36901x0_1 s36901x1_2
private theorem p36901x0_1 : Sum (page 36901) 0 32 24977 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36901x1_2 : Sum (page 36901) 32 32 (-20110) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36901x0_2 : Sum (page 36901) 0 64 4867 := join (a:=0) (n:=32) (m:=32) (z:=24977) (w:=(-20110)) p36901x0_1 p36901x1_2
private theorem p36901x2_3 : Sum (page 36901) 64 32 (-25632) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36901x3_4 : Sum (page 36901) 96 26 27058 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36901x2_4 : Sum (page 36901) 64 58 1426 := join (a:=64) (n:=32) (m:=26) (z:=(-25632)) (w:=27058) p36901x2_3 p36901x3_4
private theorem p36901x0_4 : Sum (page 36901) 0 122 6293 := join (a:=0) (n:=64) (m:=58) (z:=4867) (w:=1426) p36901x0_2 p36901x2_4
private theorem r36901 : Mixed 36901 36902 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1324)) (t:=6293) (by decide +kernel) s36901x0_2 p36901x0_4 (by decide +kernel))
private theorem g36901 : Mixed 36902 36913 := from_sparse (skip_interval (n:=11) (w:=0x400e020d8101a02028200602) (by decide +kernel))
private theorem s36913x0_1 : Sum (candidate 36913) 1 192 (-941) := checked (by decide +kernel)
private theorem s36913x1_2 : Sum (candidate 36913) 193 24 (-326) := checked (by decide +kernel)
private theorem s36913x0_2 : Sum (candidate 36913) 1 216 (-1267) := join (a:=1) (n:=192) (m:=24) (z:=(-941)) (w:=(-326)) s36913x0_1 s36913x1_2
private theorem p36913x0_1 : Sum (page 36913) 0 32 24956 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36913x1_2 : Sum (page 36913) 32 32 (-20125) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36913x0_2 : Sum (page 36913) 0 64 4831 := join (a:=0) (n:=32) (m:=32) (z:=24956) (w:=(-20125)) p36913x0_1 p36913x1_2
private theorem p36913x2_3 : Sum (page 36913) 64 32 (-25606) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36913x3_4 : Sum (page 36913) 96 26 27011 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36913x2_4 : Sum (page 36913) 64 58 1405 := join (a:=64) (n:=32) (m:=26) (z:=(-25606)) (w:=27011) p36913x2_3 p36913x3_4
private theorem p36913x0_4 : Sum (page 36913) 0 122 6236 := join (a:=0) (n:=64) (m:=58) (z:=4831) (w:=1405) p36913x0_2 p36913x2_4
private theorem r36913 : Mixed 36913 36914 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1267)) (t:=6236) (by decide +kernel) s36913x0_2 p36913x0_4 (by decide +kernel))
private theorem g36913 : Mixed 36914 36919 := from_sparse (skip_interval (n:=5) (w:=0x2098100602) (by decide +kernel))
private theorem s36919x0_1 : Sum (candidate 36919) 1 192 (-952) := checked (by decide +kernel)
private theorem s36919x1_2 : Sum (candidate 36919) 193 24 (-304) := checked (by decide +kernel)
private theorem s36919x0_2 : Sum (candidate 36919) 1 216 (-1256) := join (a:=1) (n:=192) (m:=24) (z:=(-952)) (w:=(-304)) s36919x0_1 s36919x1_2
private theorem p36919x0_1 : Sum (page 36919) 0 32 24950 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36919x1_2 : Sum (page 36919) 32 32 (-20162) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36919x0_2 : Sum (page 36919) 0 64 4788 := join (a:=0) (n:=32) (m:=32) (z:=24950) (w:=(-20162)) p36919x0_1 p36919x1_2
private theorem p36919x2_3 : Sum (page 36919) 64 32 (-25580) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36919x3_4 : Sum (page 36919) 96 26 27017 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36919x2_4 : Sum (page 36919) 64 58 1437 := join (a:=64) (n:=32) (m:=26) (z:=(-25580)) (w:=27017) p36919x2_3 p36919x3_4
private theorem p36919x0_4 : Sum (page 36919) 0 122 6225 := join (a:=0) (n:=64) (m:=58) (z:=4788) (w:=1437) p36919x0_2 p36919x2_4
private theorem r36919 : Mixed 36919 36920 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1256)) (t:=6225) (by decide +kernel) s36919x0_2 p36919x0_4 (by decide +kernel))
private theorem g36919 : Mixed 36920 36923 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s36923x0_1 : Sum (candidate 36923) 1 192 (-949) := checked (by decide +kernel)
private theorem s36923x1_2 : Sum (candidate 36923) 193 24 (-305) := checked (by decide +kernel)
private theorem s36923x0_2 : Sum (candidate 36923) 1 216 (-1254) := join (a:=1) (n:=192) (m:=24) (z:=(-949)) (w:=(-305)) s36923x0_1 s36923x1_2
private theorem p36923x0_1 : Sum (page 36923) 0 32 24914 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36923x1_2 : Sum (page 36923) 32 32 (-20105) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36923x0_2 : Sum (page 36923) 0 64 4809 := join (a:=0) (n:=32) (m:=32) (z:=24914) (w:=(-20105)) p36923x0_1 p36923x1_2
private theorem p36923x2_3 : Sum (page 36923) 64 32 (-25590) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36923x3_4 : Sum (page 36923) 96 26 27004 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36923x2_4 : Sum (page 36923) 64 58 1414 := join (a:=64) (n:=32) (m:=26) (z:=(-25590)) (w:=27004) p36923x2_3 p36923x3_4
private theorem p36923x0_4 : Sum (page 36923) 0 122 6223 := join (a:=0) (n:=64) (m:=58) (z:=4809) (w:=1414) p36923x0_2 p36923x2_4
private theorem r36923 : Mixed 36923 36924 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1254)) (t:=6223) (by decide +kernel) s36923x0_2 p36923x0_4 (by decide +kernel))
private theorem g36923 : Mixed 36924 36929 := from_sparse (skip_interval (n:=5) (w:=0x40048083204) (by decide +kernel))
private theorem s36929x0_1 : Sum (candidate 36929) 1 192 (-974) := checked (by decide +kernel)
private theorem s36929x1_2 : Sum (candidate 36929) 193 24 (-311) := checked (by decide +kernel)
private theorem s36929x0_2 : Sum (candidate 36929) 1 216 (-1285) := join (a:=1) (n:=192) (m:=24) (z:=(-974)) (w:=(-311)) s36929x0_1 s36929x1_2
private theorem p36929x0_1 : Sum (page 36929) 0 32 24929 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36929x1_2 : Sum (page 36929) 32 32 (-20097) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36929x0_2 : Sum (page 36929) 0 64 4832 := join (a:=0) (n:=32) (m:=32) (z:=24929) (w:=(-20097)) p36929x0_1 p36929x1_2
private theorem p36929x2_3 : Sum (page 36929) 64 32 (-25609) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36929x3_4 : Sum (page 36929) 96 26 27031 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36929x2_4 : Sum (page 36929) 64 58 1422 := join (a:=64) (n:=32) (m:=26) (z:=(-25609)) (w:=27031) p36929x2_3 p36929x3_4
private theorem p36929x0_4 : Sum (page 36929) 0 122 6254 := join (a:=0) (n:=64) (m:=58) (z:=4832) (w:=1422) p36929x0_2 p36929x2_4
private theorem r36929 : Mixed 36929 36930 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1285)) (t:=6254) (by decide +kernel) s36929x0_2 p36929x0_4 (by decide +kernel))
private theorem g36929 : Mixed 36930 36931 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s36931x0_1 : Sum (candidate 36931) 1 192 (-958) := checked (by decide +kernel)
private theorem s36931x1_2 : Sum (candidate 36931) 193 24 (-322) := checked (by decide +kernel)
private theorem s36931x0_2 : Sum (candidate 36931) 1 216 (-1280) := join (a:=1) (n:=192) (m:=24) (z:=(-958)) (w:=(-322)) s36931x0_1 s36931x1_2
private theorem p36931x0_1 : Sum (page 36931) 0 32 24926 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36931x1_2 : Sum (page 36931) 32 32 (-20078) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36931x0_2 : Sum (page 36931) 0 64 4848 := join (a:=0) (n:=32) (m:=32) (z:=24926) (w:=(-20078)) p36931x0_1 p36931x1_2
private theorem p36931x2_3 : Sum (page 36931) 64 32 (-25628) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36931x3_4 : Sum (page 36931) 96 26 27029 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36931x2_4 : Sum (page 36931) 64 58 1401 := join (a:=64) (n:=32) (m:=26) (z:=(-25628)) (w:=27029) p36931x2_3 p36931x3_4
private theorem p36931x0_4 : Sum (page 36931) 0 122 6249 := join (a:=0) (n:=64) (m:=58) (z:=4848) (w:=1401) p36931x0_2 p36931x2_4
private theorem r36931 : Mixed 36931 36932 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1280)) (t:=6249) (by decide +kernel) s36931x0_2 p36931x0_4 (by decide +kernel))
private theorem g36931 : Mixed 36932 36943 := from_sparse (skip_interval (n:=11) (w:=0x82204018085608028080604) (by decide +kernel))
private theorem s36943x0_1 : Sum (candidate 36943) 1 192 (-944) := checked (by decide +kernel)
private theorem s36943x1_2 : Sum (candidate 36943) 193 24 (-324) := checked (by decide +kernel)
private theorem s36943x0_2 : Sum (candidate 36943) 1 216 (-1268) := join (a:=1) (n:=192) (m:=24) (z:=(-944)) (w:=(-324)) s36943x0_1 s36943x1_2
private theorem p36943x0_1 : Sum (page 36943) 0 32 24946 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36943x1_2 : Sum (page 36943) 32 32 (-20108) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36943x0_2 : Sum (page 36943) 0 64 4838 := join (a:=0) (n:=32) (m:=32) (z:=24946) (w:=(-20108)) p36943x0_1 p36943x1_2
private theorem p36943x2_3 : Sum (page 36943) 64 32 (-25589) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36943x3_4 : Sum (page 36943) 96 26 26988 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36943x2_4 : Sum (page 36943) 64 58 1399 := join (a:=64) (n:=32) (m:=26) (z:=(-25589)) (w:=26988) p36943x2_3 p36943x3_4
private theorem p36943x0_4 : Sum (page 36943) 0 122 6237 := join (a:=0) (n:=64) (m:=58) (z:=4838) (w:=1399) p36943x0_2 p36943x2_4
private theorem r36943 : Mixed 36943 36944 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1268)) (t:=6237) (by decide +kernel) s36943x0_2 p36943x0_4 (by decide +kernel))
private theorem g36943 : Mixed 36944 36947 := from_sparse (skip_interval (n:=3) (w:=0x81210) (by decide +kernel))
private theorem s36947x0_1 : Sum (candidate 36947) 1 192 (-948) := checked (by decide +kernel)
private theorem s36947x1_2 : Sum (candidate 36947) 193 24 (-324) := checked (by decide +kernel)
private theorem s36947x0_2 : Sum (candidate 36947) 1 216 (-1272) := join (a:=1) (n:=192) (m:=24) (z:=(-948)) (w:=(-324)) s36947x0_1 s36947x1_2
private theorem p36947x0_1 : Sum (page 36947) 0 32 24963 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36947x1_2 : Sum (page 36947) 32 32 (-20088) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36947x0_2 : Sum (page 36947) 0 64 4875 := join (a:=0) (n:=32) (m:=32) (z:=24963) (w:=(-20088)) p36947x0_1 p36947x1_2
private theorem p36947x2_3 : Sum (page 36947) 64 32 (-25616) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36947x3_4 : Sum (page 36947) 96 26 26982 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36947x2_4 : Sum (page 36947) 64 58 1366 := join (a:=64) (n:=32) (m:=26) (z:=(-25616)) (w:=26982) p36947x2_3 p36947x3_4
private theorem p36947x0_4 : Sum (page 36947) 0 122 6241 := join (a:=0) (n:=64) (m:=58) (z:=4875) (w:=1366) p36947x0_2 p36947x2_4
private theorem r36947 : Mixed 36947 36948 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1272)) (t:=6241) (by decide +kernel) s36947x0_2 p36947x0_4 (by decide +kernel))
private theorem g36947 : Mixed 36948 36973 := from_sparse (skip_interval (n:=25) (w:=0x4058080608038080a040d8082e20068080604028080e08018081604) (by decide +kernel))
private theorem s36973x0_1 : Sum (candidate 36973) 1 192 (-888) := checked (by decide +kernel)
private theorem s36973x1_2 : Sum (candidate 36973) 193 24 (-318) := checked (by decide +kernel)
private theorem s36973x0_2 : Sum (candidate 36973) 1 216 (-1206) := join (a:=1) (n:=192) (m:=24) (z:=(-888)) (w:=(-318)) s36973x0_1 s36973x1_2
private theorem p36973x0_1 : Sum (page 36973) 0 32 24876 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36973x1_2 : Sum (page 36973) 32 32 (-20082) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36973x0_2 : Sum (page 36973) 0 64 4794 := join (a:=0) (n:=32) (m:=32) (z:=24876) (w:=(-20082)) p36973x0_1 p36973x1_2
private theorem p36973x2_3 : Sum (page 36973) 64 32 (-25638) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36973x3_4 : Sum (page 36973) 96 26 27019 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36973x2_4 : Sum (page 36973) 64 58 1381 := join (a:=64) (n:=32) (m:=26) (z:=(-25638)) (w:=27019) p36973x2_3 p36973x3_4
private theorem p36973x0_4 : Sum (page 36973) 0 122 6175 := join (a:=0) (n:=64) (m:=58) (z:=4794) (w:=1381) p36973x0_2 p36973x2_4
private theorem r36973 : Mixed 36973 36974 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1206)) (t:=6175) (by decide +kernel) s36973x0_2 p36973x0_4 (by decide +kernel))
private theorem g36973 : Mixed 36974 36979 := from_sparse (skip_interval (n:=5) (w:=0x2338400602) (by decide +kernel))
private theorem s36979x0_1 : Sum (candidate 36979) 1 192 (-853) := checked (by decide +kernel)
private theorem s36979x1_2 : Sum (candidate 36979) 193 24 (-326) := checked (by decide +kernel)
private theorem s36979x0_2 : Sum (candidate 36979) 1 216 (-1179) := join (a:=1) (n:=192) (m:=24) (z:=(-853)) (w:=(-326)) s36979x0_1 s36979x1_2
private theorem p36979x0_1 : Sum (page 36979) 0 32 24945 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36979x1_2 : Sum (page 36979) 32 32 (-20122) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36979x0_2 : Sum (page 36979) 0 64 4823 := join (a:=0) (n:=32) (m:=32) (z:=24945) (w:=(-20122)) p36979x0_1 p36979x1_2
private theorem p36979x2_3 : Sum (page 36979) 64 32 (-25684) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36979x3_4 : Sum (page 36979) 96 26 27009 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36979x2_4 : Sum (page 36979) 64 58 1325 := join (a:=64) (n:=32) (m:=26) (z:=(-25684)) (w:=27009) p36979x2_3 p36979x3_4
private theorem p36979x0_4 : Sum (page 36979) 0 122 6148 := join (a:=0) (n:=64) (m:=58) (z:=4823) (w:=1325) p36979x0_2 p36979x2_4
private theorem r36979 : Mixed 36979 36980 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1179)) (t:=6148) (by decide +kernel) s36979x0_2 p36979x0_4 (by decide +kernel))
private theorem g36979 : Mixed 36980 36997 := from_sparse (skip_interval (n:=17) (w:=0x4028080680238085e04018080a080f8081204) (by decide +kernel))
private theorem s36997x0_1 : Sum (candidate 36997) 1 192 (-901) := checked (by decide +kernel)
private theorem s36997x1_2 : Sum (candidate 36997) 193 24 (-333) := checked (by decide +kernel)
private theorem s36997x0_2 : Sum (candidate 36997) 1 216 (-1234) := join (a:=1) (n:=192) (m:=24) (z:=(-901)) (w:=(-333)) s36997x0_1 s36997x1_2
private theorem p36997x0_1 : Sum (page 36997) 0 32 24898 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36997x1_2 : Sum (page 36997) 32 32 (-20054) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36997x0_2 : Sum (page 36997) 0 64 4844 := join (a:=0) (n:=32) (m:=32) (z:=24898) (w:=(-20054)) p36997x0_1 p36997x1_2
private theorem p36997x2_3 : Sum (page 36997) 64 32 (-25624) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36997x3_4 : Sum (page 36997) 96 26 26983 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36997x2_4 : Sum (page 36997) 64 58 1359 := join (a:=64) (n:=32) (m:=26) (z:=(-25624)) (w:=26983) p36997x2_3 p36997x3_4
private theorem p36997x0_4 : Sum (page 36997) 0 122 6203 := join (a:=0) (n:=64) (m:=58) (z:=4844) (w:=1359) p36997x0_2 p36997x2_4
private theorem r36997 : Mixed 36997 36998 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1234)) (t:=6203) (by decide +kernel) s36997x0_2 p36997x0_4 (by decide +kernel))
private theorem g36997 : Mixed 36998 37003 := from_sparse (skip_interval (n:=5) (w:=0x2518201202) (by decide +kernel))
private theorem s37003x0_1 : Sum (candidate 37003) 1 192 (-893) := checked (by decide +kernel)
private theorem s37003x1_2 : Sum (candidate 37003) 193 24 (-367) := checked (by decide +kernel)
private theorem s37003x0_2 : Sum (candidate 37003) 1 216 (-1260) := join (a:=1) (n:=192) (m:=24) (z:=(-893)) (w:=(-367)) s37003x0_1 s37003x1_2
private theorem p37003x0_1 : Sum (page 37003) 0 32 24879 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37003x1_2 : Sum (page 37003) 32 32 (-20028) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37003x0_2 : Sum (page 37003) 0 64 4851 := join (a:=0) (n:=32) (m:=32) (z:=24879) (w:=(-20028)) p37003x0_1 p37003x1_2
private theorem p37003x2_3 : Sum (page 37003) 64 32 (-25597) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37003x3_4 : Sum (page 37003) 96 26 26975 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37003x2_4 : Sum (page 37003) 64 58 1378 := join (a:=64) (n:=32) (m:=26) (z:=(-25597)) (w:=26975) p37003x2_3 p37003x3_4
private theorem p37003x0_4 : Sum (page 37003) 0 122 6229 := join (a:=0) (n:=64) (m:=58) (z:=4851) (w:=1378) p37003x0_2 p37003x2_4
private theorem r37003 : Mixed 37003 37004 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1260)) (t:=6229) (by decide +kernel) s37003x0_2 p37003x0_4 (by decide +kernel))
private theorem g37003 : Mixed 37004 37013 := from_sparse (skip_interval (n:=9) (w:=0x4018080e100b8080604) (by decide +kernel))
private theorem s37013x0_1 : Sum (candidate 37013) 1 192 (-899) := checked (by decide +kernel)
private theorem s37013x1_2 : Sum (candidate 37013) 193 24 (-336) := checked (by decide +kernel)
private theorem s37013x0_2 : Sum (candidate 37013) 1 216 (-1235) := join (a:=1) (n:=192) (m:=24) (z:=(-899)) (w:=(-336)) s37013x0_1 s37013x1_2
private theorem p37013x0_1 : Sum (page 37013) 0 32 24842 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37013x1_2 : Sum (page 37013) 32 32 (-20061) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37013x0_2 : Sum (page 37013) 0 64 4781 := join (a:=0) (n:=32) (m:=32) (z:=24842) (w:=(-20061)) p37013x0_1 p37013x1_2
private theorem p37013x2_3 : Sum (page 37013) 64 32 (-25593) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37013x3_4 : Sum (page 37013) 96 26 27016 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37013x2_4 : Sum (page 37013) 64 58 1423 := join (a:=64) (n:=32) (m:=26) (z:=(-25593)) (w:=27016) p37013x2_3 p37013x3_4
private theorem p37013x0_4 : Sum (page 37013) 0 122 6204 := join (a:=0) (n:=64) (m:=58) (z:=4781) (w:=1423) p37013x0_2 p37013x2_4
private theorem r37013 : Mixed 37013 37014 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1235)) (t:=6204) (by decide +kernel) s37013x0_2 p37013x0_4 (by decide +kernel))
private theorem g37013 : Mixed 37014 37019 := from_sparse (skip_interval (n:=5) (w:=0x2288200a02) (by decide +kernel))
private theorem s37019x0_1 : Sum (candidate 37019) 1 192 (-955) := checked (by decide +kernel)
private theorem s37019x1_2 : Sum (candidate 37019) 193 24 (-329) := checked (by decide +kernel)
private theorem s37019x0_2 : Sum (candidate 37019) 1 216 (-1284) := join (a:=1) (n:=192) (m:=24) (z:=(-955)) (w:=(-329)) s37019x0_1 s37019x1_2
private theorem p37019x0_1 : Sum (page 37019) 0 32 24858 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37019x1_2 : Sum (page 37019) 32 32 (-20051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37019x0_2 : Sum (page 37019) 0 64 4807 := join (a:=0) (n:=32) (m:=32) (z:=24858) (w:=(-20051)) p37019x0_1 p37019x1_2
private theorem p37019x2_3 : Sum (page 37019) 64 32 (-25586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37019x3_4 : Sum (page 37019) 96 26 27032 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37019x2_4 : Sum (page 37019) 64 58 1446 := join (a:=64) (n:=32) (m:=26) (z:=(-25586)) (w:=27032) p37019x2_3 p37019x3_4
private theorem p37019x0_4 : Sum (page 37019) 0 122 6253 := join (a:=0) (n:=64) (m:=58) (z:=4807) (w:=1446) p37019x0_2 p37019x2_4
private theorem r37019 : Mixed 37019 37020 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1284)) (t:=6253) (by decide +kernel) s37019x0_2 p37019x0_4 (by decide +kernel))
private theorem g37019 : Mixed 37020 37021 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s37021x0_1 : Sum (candidate 37021) 1 192 (-967) := checked (by decide +kernel)
private theorem s37021x1_2 : Sum (candidate 37021) 193 24 (-348) := checked (by decide +kernel)
private theorem s37021x0_2 : Sum (candidate 37021) 1 216 (-1315) := join (a:=1) (n:=192) (m:=24) (z:=(-967)) (w:=(-348)) s37021x0_1 s37021x1_2
private theorem p37021x0_1 : Sum (page 37021) 0 32 24869 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37021x1_2 : Sum (page 37021) 32 32 (-20009) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37021x0_2 : Sum (page 37021) 0 64 4860 := join (a:=0) (n:=32) (m:=32) (z:=24869) (w:=(-20009)) p37021x0_1 p37021x1_2
private theorem p37021x2_3 : Sum (page 37021) 64 32 (-25587) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37021x3_4 : Sum (page 37021) 96 26 27011 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37021x2_4 : Sum (page 37021) 64 58 1424 := join (a:=64) (n:=32) (m:=26) (z:=(-25587)) (w:=27011) p37021x2_3 p37021x3_4
private theorem p37021x0_4 : Sum (page 37021) 0 122 6284 := join (a:=0) (n:=64) (m:=58) (z:=4860) (w:=1424) p37021x0_2 p37021x2_4
private theorem r37021 : Mixed 37021 37022 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1315)) (t:=6284) (by decide +kernel) s37021x0_2 p37021x0_4 (by decide +kernel))
private theorem g37021 : Mixed 37022 37039 := from_sparse (skip_interval (n:=17) (w:=0x20381012020e8202602018107a020c8800602) (by decide +kernel))
private theorem s37039x0_1 : Sum (candidate 37039) 1 192 (-1031) := checked (by decide +kernel)
private theorem s37039x1_2 : Sum (candidate 37039) 193 24 (-309) := checked (by decide +kernel)
private theorem s37039x0_2 : Sum (candidate 37039) 1 216 (-1340) := join (a:=1) (n:=192) (m:=24) (z:=(-1031)) (w:=(-309)) s37039x0_1 s37039x1_2
private theorem p37039x0_1 : Sum (page 37039) 0 32 24929 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37039x1_2 : Sum (page 37039) 32 32 (-20076) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37039x0_2 : Sum (page 37039) 0 64 4853 := join (a:=0) (n:=32) (m:=32) (z:=24929) (w:=(-20076)) p37039x0_1 p37039x1_2
private theorem p37039x2_3 : Sum (page 37039) 64 32 (-25515) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37039x3_4 : Sum (page 37039) 96 26 26971 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37039x2_4 : Sum (page 37039) 64 58 1456 := join (a:=64) (n:=32) (m:=26) (z:=(-25515)) (w:=26971) p37039x2_3 p37039x3_4
private theorem p37039x0_4 : Sum (page 37039) 0 122 6309 := join (a:=0) (n:=64) (m:=58) (z:=4853) (w:=1456) p37039x0_2 p37039x2_4
private theorem r37039 : Mixed 37039 37040 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1340)) (t:=6309) (by decide +kernel) s37039x0_2 p37039x0_4 (by decide +kernel))
private theorem g37039 : Mixed 37040 37049 := from_sparse (skip_interval (n:=9) (w:=0x8018080a04088080610) (by decide +kernel))
private theorem s37049x0_1 : Sum (candidate 37049) 1 192 (-993) := checked (by decide +kernel)
private theorem s37049x1_2 : Sum (candidate 37049) 193 24 (-301) := checked (by decide +kernel)
private theorem s37049x0_2 : Sum (candidate 37049) 1 216 (-1294) := join (a:=1) (n:=192) (m:=24) (z:=(-993)) (w:=(-301)) s37049x0_1 s37049x1_2
private theorem p37049x0_1 : Sum (page 37049) 0 32 24799 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37049x1_2 : Sum (page 37049) 32 32 (-20008) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37049x0_2 : Sum (page 37049) 0 64 4791 := join (a:=0) (n:=32) (m:=32) (z:=24799) (w:=(-20008)) p37049x0_1 p37049x1_2
private theorem p37049x2_3 : Sum (page 37049) 64 32 (-25505) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37049x3_4 : Sum (page 37049) 96 26 26977 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37049x2_4 : Sum (page 37049) 64 58 1472 := join (a:=64) (n:=32) (m:=26) (z:=(-25505)) (w:=26977) p37049x2_3 p37049x3_4
private theorem p37049x0_4 : Sum (page 37049) 0 122 6263 := join (a:=0) (n:=64) (m:=58) (z:=4791) (w:=1472) p37049x0_2 p37049x2_4
private theorem r37049 : Mixed 37049 37050 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1294)) (t:=6263) (by decide +kernel) s37049x0_2 p37049x0_4 (by decide +kernel))
private theorem g37049 : Mixed 37050 37057 := from_sparse (skip_interval (n:=7) (w:=0x1000a02048100e02) (by decide +kernel))
private theorem s37057x0_1 : Sum (candidate 37057) 1 192 (-975) := checked (by decide +kernel)
private theorem s37057x1_2 : Sum (candidate 37057) 193 24 (-291) := checked (by decide +kernel)
private theorem s37057x0_2 : Sum (candidate 37057) 1 216 (-1266) := join (a:=1) (n:=192) (m:=24) (z:=(-975)) (w:=(-291)) s37057x0_1 s37057x1_2
private theorem p37057x0_1 : Sum (page 37057) 0 32 24873 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37057x1_2 : Sum (page 37057) 32 32 (-19997) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37057x0_2 : Sum (page 37057) 0 64 4876 := join (a:=0) (n:=32) (m:=32) (z:=24873) (w:=(-19997)) p37057x0_1 p37057x1_2
private theorem p37057x2_3 : Sum (page 37057) 64 32 (-25523) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37057x3_4 : Sum (page 37057) 96 26 26882 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37057x2_4 : Sum (page 37057) 64 58 1359 := join (a:=64) (n:=32) (m:=26) (z:=(-25523)) (w:=26882) p37057x2_3 p37057x3_4
private theorem p37057x0_4 : Sum (page 37057) 0 122 6235 := join (a:=0) (n:=64) (m:=58) (z:=4876) (w:=1359) p37057x0_2 p37057x2_4
private theorem r37057 : Mixed 37057 37058 := rect_one (certify (K:=216) (blocks:=122) (s:=(-1266)) (t:=6235) (by decide +kernel) s37057x0_2 p37057x0_4 (by decide +kernel))
private theorem g37057 : Mixed 37058 37061 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s37061x0_1 : Sum (candidate 37061) 1 192 (-951) := checked (by decide +kernel)
private theorem s37061x1_2 : Sum (candidate 37061) 193 23 (-290) := checked (by decide +kernel)
private theorem s37061x0_2 : Sum (candidate 37061) 1 215 (-1241) := join (a:=1) (n:=192) (m:=23) (z:=(-951)) (w:=(-290)) s37061x0_1 s37061x1_2
private theorem p37061x0_1 : Sum (page 37061) 0 32 24806 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37061x1_2 : Sum (page 37061) 32 32 (-19999) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37061x0_2 : Sum (page 37061) 0 64 4807 := join (a:=0) (n:=32) (m:=32) (z:=24806) (w:=(-19999)) p37061x0_1 p37061x1_2
private theorem p37061x2_3 : Sum (page 37061) 64 32 (-25521) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37061x3_4 : Sum (page 37061) 96 26 26901 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37061x2_4 : Sum (page 37061) 64 58 1380 := join (a:=64) (n:=32) (m:=26) (z:=(-25521)) (w:=26901) p37061x2_3 p37061x3_4
private theorem p37061x0_4 : Sum (page 37061) 0 122 6187 := join (a:=0) (n:=64) (m:=58) (z:=4807) (w:=1380) p37061x0_2 p37061x2_4
private theorem r37061 : Mixed 37061 37062 := rect_one (certify (K:=215) (blocks:=122) (s:=(-1241)) (t:=6187) (by decide +kernel) s37061x0_2 p37061x0_4 (by decide +kernel))
private theorem g37061 : Mixed 37062 37087 := from_sparse (skip_interval (n:=25) (w:=0x2028100602058200e0201810320241840360209810ca02018201a02) (by decide +kernel))
private theorem s37087x0_1 : Sum (candidate 37087) 1 192 (-1009) := checked (by decide +kernel)
private theorem s37087x1_2 : Sum (candidate 37087) 193 23 (-238) := checked (by decide +kernel)
private theorem s37087x0_2 : Sum (candidate 37087) 1 215 (-1247) := join (a:=1) (n:=192) (m:=23) (z:=(-1009)) (w:=(-238)) s37087x0_1 s37087x1_2
private theorem p37087x0_1 : Sum (page 37087) 0 32 24830 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37087x1_2 : Sum (page 37087) 32 32 (-20011) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37087x0_2 : Sum (page 37087) 0 64 4819 := join (a:=0) (n:=32) (m:=32) (z:=24830) (w:=(-20011)) p37087x0_1 p37087x1_2
private theorem p37087x2_3 : Sum (page 37087) 64 32 (-25536) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37087x3_4 : Sum (page 37087) 96 26 26910 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37087x2_4 : Sum (page 37087) 64 58 1374 := join (a:=64) (n:=32) (m:=26) (z:=(-25536)) (w:=26910) p37087x2_3 p37087x3_4
private theorem p37087x0_4 : Sum (page 37087) 0 122 6193 := join (a:=0) (n:=64) (m:=58) (z:=4819) (w:=1374) p37087x0_2 p37087x2_4
private theorem r37087 : Mixed 37087 37088 := rect_one (certify (K:=215) (blocks:=122) (s:=(-1247)) (t:=6193) (by decide +kernel) s37087x0_2 p37087x0_4 (by decide +kernel))
private theorem g37087 : Mixed 37088 37097 := from_sparse (skip_interval (n:=9) (w:=0x80180862040e8081220) (by decide +kernel))
private theorem s37097x0_1 : Sum (candidate 37097) 1 192 (-910) := checked (by decide +kernel)
private theorem s37097x1_2 : Sum (candidate 37097) 193 23 (-252) := checked (by decide +kernel)
private theorem s37097x0_2 : Sum (candidate 37097) 1 215 (-1162) := join (a:=1) (n:=192) (m:=23) (z:=(-910)) (w:=(-252)) s37097x0_1 s37097x1_2
private theorem p37097x0_1 : Sum (page 37097) 0 32 24766 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37097x1_2 : Sum (page 37097) 32 32 (-20008) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37097x0_2 : Sum (page 37097) 0 64 4758 := join (a:=0) (n:=32) (m:=32) (z:=24766) (w:=(-20008)) p37097x0_1 p37097x1_2
private theorem p37097x2_3 : Sum (page 37097) 64 32 (-25530) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37097x3_4 : Sum (page 37097) 96 26 26880 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37097x2_4 : Sum (page 37097) 64 58 1350 := join (a:=64) (n:=32) (m:=26) (z:=(-25530)) (w:=26880) p37097x2_3 p37097x3_4
private theorem p37097x0_4 : Sum (page 37097) 0 122 6108 := join (a:=0) (n:=64) (m:=58) (z:=4758) (w:=1350) p37097x0_2 p37097x2_4
private theorem r37097 : Mixed 37097 37098 := rect_one (certify (K:=215) (blocks:=122) (s:=(-1162)) (t:=6108) (by decide +kernel) s37097x0_2 p37097x0_4 (by decide +kernel))
private theorem g37097 : Mixed 37098 37117 := from_sparse (skip_interval (n:=19) (w:=0x100a02018202202158101202028401602018102e02) (by decide +kernel))
private theorem s37117x0_1 : Sum (candidate 37117) 1 192 (-1052) := checked (by decide +kernel)
private theorem s37117x1_2 : Sum (candidate 37117) 193 23 (-245) := checked (by decide +kernel)
private theorem s37117x0_2 : Sum (candidate 37117) 1 215 (-1297) := join (a:=1) (n:=192) (m:=23) (z:=(-1052)) (w:=(-245)) s37117x0_1 s37117x1_2
private theorem p37117x0_1 : Sum (page 37117) 0 32 24859 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37117x1_2 : Sum (page 37117) 32 32 (-19993) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37117x0_2 : Sum (page 37117) 0 64 4866 := join (a:=0) (n:=32) (m:=32) (z:=24859) (w:=(-19993)) p37117x0_1 p37117x1_2
private theorem p37117x2_3 : Sum (page 37117) 64 32 (-25531) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37117x3_4 : Sum (page 37117) 96 26 26908 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37117x2_4 : Sum (page 37117) 64 58 1377 := join (a:=64) (n:=32) (m:=26) (z:=(-25531)) (w:=26908) p37117x2_3 p37117x3_4
private theorem p37117x0_4 : Sum (page 37117) 0 122 6243 := join (a:=0) (n:=64) (m:=58) (z:=4866) (w:=1377) p37117x0_2 p37117x2_4
private theorem r37117 : Mixed 37117 37118 := rect_one (certify (K:=215) (blocks:=122) (s:=(-1297)) (t:=6243) (by decide +kernel) s37117x0_2 p37117x0_4 (by decide +kernel))
private theorem g37117 : Mixed 37118 37123 := from_sparse (skip_interval (n:=5) (w:=0x203a440602) (by decide +kernel))
private theorem s37123x0_1 : Sum (candidate 37123) 1 192 (-1083) := checked (by decide +kernel)
private theorem s37123x1_2 : Sum (candidate 37123) 193 23 (-240) := checked (by decide +kernel)
private theorem s37123x0_2 : Sum (candidate 37123) 1 215 (-1323) := join (a:=1) (n:=192) (m:=23) (z:=(-1083)) (w:=(-240)) s37123x0_1 s37123x1_2
private theorem p37123x0_1 : Sum (page 37123) 0 32 24821 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37123x1_2 : Sum (page 37123) 32 32 (-19970) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37123x0_2 : Sum (page 37123) 0 64 4851 := join (a:=0) (n:=32) (m:=32) (z:=24821) (w:=(-19970)) p37123x0_1 p37123x1_2
private theorem p37123x2_3 : Sum (page 37123) 64 32 (-25508) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37123x3_4 : Sum (page 37123) 96 26 26926 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37123x2_4 : Sum (page 37123) 64 58 1418 := join (a:=64) (n:=32) (m:=26) (z:=(-25508)) (w:=26926) p37123x2_3 p37123x3_4
private theorem p37123x0_4 : Sum (page 37123) 0 122 6269 := join (a:=0) (n:=64) (m:=58) (z:=4851) (w:=1418) p37123x0_2 p37123x2_4
private theorem r37123 : Mixed 37123 37124 := rect_one (certify (K:=215) (blocks:=122) (s:=(-1323)) (t:=6269) (by decide +kernel) s37123x0_2 p37123x0_4 (by decide +kernel))
private theorem g37123 : Mixed 37124 37139 := from_sparse (skip_interval (n:=15) (w:=0x80610028088e0401808d608448083604) (by decide +kernel))
private theorem s37139x0_1 : Sum (candidate 37139) 1 192 (-1005) := checked (by decide +kernel)
private theorem s37139x1_2 : Sum (candidate 37139) 193 23 (-219) := checked (by decide +kernel)
private theorem s37139x0_2 : Sum (candidate 37139) 1 215 (-1224) := join (a:=1) (n:=192) (m:=23) (z:=(-1005)) (w:=(-219)) s37139x0_1 s37139x1_2
private theorem p37139x0_1 : Sum (page 37139) 0 32 24728 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37139x1_2 : Sum (page 37139) 32 32 (-19925) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37139x0_2 : Sum (page 37139) 0 64 4803 := join (a:=0) (n:=32) (m:=32) (z:=24728) (w:=(-19925)) p37139x0_1 p37139x1_2
private theorem p37139x2_3 : Sum (page 37139) 64 32 (-25532) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37139x3_4 : Sum (page 37139) 96 26 26899 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37139x2_4 : Sum (page 37139) 64 58 1367 := join (a:=64) (n:=32) (m:=26) (z:=(-25532)) (w:=26899) p37139x2_3 p37139x3_4
private theorem p37139x0_4 : Sum (page 37139) 0 122 6170 := join (a:=0) (n:=64) (m:=58) (z:=4803) (w:=1367) p37139x0_2 p37139x2_4
private theorem r37139 : Mixed 37139 37140 := rect_one (certify (K:=215) (blocks:=122) (s:=(-1224)) (t:=6170) (by decide +kernel) s37139x0_2 p37139x0_4 (by decide +kernel))
private theorem g37139 : Mixed 37140 37159 := from_sparse (skip_interval (n:=19) (w:=0x89204018086a203080806043c8080a08048081a04) (by decide +kernel))
private theorem s37159x0_1 : Sum (candidate 37159) 1 192 (-1022) := checked (by decide +kernel)
private theorem s37159x1_2 : Sum (candidate 37159) 193 23 (-242) := checked (by decide +kernel)
private theorem s37159x0_2 : Sum (candidate 37159) 1 215 (-1264) := join (a:=1) (n:=192) (m:=23) (z:=(-1022)) (w:=(-242)) s37159x0_1 s37159x1_2
private theorem p37159x0_1 : Sum (page 37159) 0 32 24831 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37159x1_2 : Sum (page 37159) 32 32 (-20031) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37159x0_2 : Sum (page 37159) 0 64 4800 := join (a:=0) (n:=32) (m:=32) (z:=24831) (w:=(-20031)) p37159x0_1 p37159x1_2
private theorem p37159x2_3 : Sum (page 37159) 64 32 (-25451) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37159x3_4 : Sum (page 37159) 96 26 26861 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37159x2_4 : Sum (page 37159) 64 58 1410 := join (a:=64) (n:=32) (m:=26) (z:=(-25451)) (w:=26861) p37159x2_3 p37159x3_4
private theorem p37159x0_4 : Sum (page 37159) 0 122 6210 := join (a:=0) (n:=64) (m:=58) (z:=4800) (w:=1410) p37159x0_2 p37159x2_4
private theorem r37159 : Mixed 37159 37160 := rect_one (certify (K:=215) (blocks:=122) (s:=(-1264)) (t:=6210) (by decide +kernel) s37159x0_2 p37159x0_4 (by decide +kernel))
private theorem g37159 : Mixed 37160 37171 := from_sparse (skip_interval (n:=11) (w:=0x81610018080a04038081208) (by decide +kernel))
private theorem s37171x0_1 : Sum (candidate 37171) 1 192 (-1018) := checked (by decide +kernel)
private theorem s37171x1_2 : Sum (candidate 37171) 193 23 (-262) := checked (by decide +kernel)
private theorem s37171x0_2 : Sum (candidate 37171) 1 215 (-1280) := join (a:=1) (n:=192) (m:=23) (z:=(-1018)) (w:=(-262)) s37171x0_1 s37171x1_2
private theorem p37171x0_1 : Sum (page 37171) 0 32 24764 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37171x1_2 : Sum (page 37171) 32 32 (-19996) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37171x0_2 : Sum (page 37171) 0 64 4768 := join (a:=0) (n:=32) (m:=32) (z:=24764) (w:=(-19996)) p37171x0_1 p37171x1_2
private theorem p37171x2_3 : Sum (page 37171) 64 32 (-25449) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37171x3_4 : Sum (page 37171) 96 26 26907 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37171x2_4 : Sum (page 37171) 64 58 1458 := join (a:=64) (n:=32) (m:=26) (z:=(-25449)) (w:=26907) p37171x2_3 p37171x3_4
private theorem p37171x0_4 : Sum (page 37171) 0 122 6226 := join (a:=0) (n:=64) (m:=58) (z:=4768) (w:=1458) p37171x0_2 p37171x2_4
private theorem r37171 : Mixed 37171 37172 := rect_one (certify (K:=215) (blocks:=122) (s:=(-1280)) (t:=6226) (by decide +kernel) s37171x0_2 p37171x0_4 (by decide +kernel))
private theorem g37171 : Mixed 37172 37181 := from_sparse (skip_interval (n:=9) (w:=0x4088080e080c8080604) (by decide +kernel))
private theorem s37181x0_1 : Sum (candidate 37181) 1 192 (-971) := checked (by decide +kernel)
private theorem s37181x1_2 : Sum (candidate 37181) 193 23 (-266) := checked (by decide +kernel)
private theorem s37181x0_2 : Sum (candidate 37181) 1 215 (-1237) := join (a:=1) (n:=192) (m:=23) (z:=(-971)) (w:=(-266)) s37181x0_1 s37181x1_2
private theorem p37181x0_1 : Sum (page 37181) 0 32 24731 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37181x1_2 : Sum (page 37181) 32 32 (-19974) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37181x0_2 : Sum (page 37181) 0 64 4757 := join (a:=0) (n:=32) (m:=32) (z:=24731) (w:=(-19974)) p37181x0_1 p37181x1_2
private theorem p37181x2_3 : Sum (page 37181) 64 32 (-25462) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37181x3_4 : Sum (page 37181) 96 26 26888 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37181x2_4 : Sum (page 37181) 64 58 1426 := join (a:=64) (n:=32) (m:=26) (z:=(-25462)) (w:=26888) p37181x2_3 p37181x3_4
private theorem p37181x0_4 : Sum (page 37181) 0 122 6183 := join (a:=0) (n:=64) (m:=58) (z:=4757) (w:=1426) p37181x0_2 p37181x2_4
private theorem r37181 : Mixed 37181 37182 := rect_one (certify (K:=215) (blocks:=122) (s:=(-1237)) (t:=6183) (by decide +kernel) s37181x0_2 p37181x0_4 (by decide +kernel))
private theorem g37181 : Mixed 37182 37189 := from_sparse (skip_interval (n:=7) (w:=0x10520201900ce02) (by decide +kernel))
private theorem s37189x0_1 : Sum (candidate 37189) 1 192 (-1035) := checked (by decide +kernel)
private theorem s37189x1_2 : Sum (candidate 37189) 193 23 (-281) := checked (by decide +kernel)
private theorem s37189x0_2 : Sum (candidate 37189) 1 215 (-1316) := join (a:=1) (n:=192) (m:=23) (z:=(-1035)) (w:=(-281)) s37189x0_1 s37189x1_2
private theorem p37189x0_1 : Sum (page 37189) 0 32 24761 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37189x1_2 : Sum (page 37189) 32 32 (-19897) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37189x0_2 : Sum (page 37189) 0 64 4864 := join (a:=0) (n:=32) (m:=32) (z:=24761) (w:=(-19897)) p37189x0_1 p37189x1_2
private theorem p37189x2_3 : Sum (page 37189) 64 32 (-25481) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37189x3_4 : Sum (page 37189) 96 26 26879 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37189x2_4 : Sum (page 37189) 64 58 1398 := join (a:=64) (n:=32) (m:=26) (z:=(-25481)) (w:=26879) p37189x2_3 p37189x3_4
private theorem p37189x0_4 : Sum (page 37189) 0 122 6262 := join (a:=0) (n:=64) (m:=58) (z:=4864) (w:=1398) p37189x0_2 p37189x2_4
private theorem r37189 : Mixed 37189 37190 := rect_one (certify (K:=215) (blocks:=122) (s:=(-1316)) (t:=6262) (by decide +kernel) s37189x0_2 p37189x0_4 (by decide +kernel))
private theorem g37189 : Mixed 37190 37199 := from_sparse (skip_interval (n:=9) (w:=0x2048100a02068200602) (by decide +kernel))
private theorem s37199x0_1 : Sum (candidate 37199) 1 192 (-1042) := checked (by decide +kernel)
private theorem s37199x1_2 : Sum (candidate 37199) 193 23 (-259) := checked (by decide +kernel)
private theorem s37199x0_2 : Sum (candidate 37199) 1 215 (-1301) := join (a:=1) (n:=192) (m:=23) (z:=(-1042)) (w:=(-259)) s37199x0_1 s37199x1_2
private theorem p37199x0_1 : Sum (page 37199) 0 32 24762 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37199x1_2 : Sum (page 37199) 32 32 (-19927) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37199x0_2 : Sum (page 37199) 0 64 4835 := join (a:=0) (n:=32) (m:=32) (z:=24762) (w:=(-19927)) p37199x0_1 p37199x1_2
private theorem p37199x2_3 : Sum (page 37199) 64 32 (-25428) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37199x3_4 : Sum (page 37199) 96 26 26840 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37199x2_4 : Sum (page 37199) 64 58 1412 := join (a:=64) (n:=32) (m:=26) (z:=(-25428)) (w:=26840) p37199x2_3 p37199x3_4
private theorem p37199x0_4 : Sum (page 37199) 0 122 6247 := join (a:=0) (n:=64) (m:=58) (z:=4835) (w:=1412) p37199x0_2 p37199x2_4
private theorem r37199 : Mixed 37199 37200 := rect_one (certify (K:=215) (blocks:=122) (s:=(-1301)) (t:=6247) (by decide +kernel) s37199x0_2 p37199x0_4 (by decide +kernel))
private theorem g37199 : Mixed 37200 37201 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s37201x0_1 : Sum (candidate 37201) 1 192 (-985) := checked (by decide +kernel)
private theorem s37201x1_2 : Sum (candidate 37201) 193 23 (-243) := checked (by decide +kernel)
private theorem s37201x0_2 : Sum (candidate 37201) 1 215 (-1228) := join (a:=1) (n:=192) (m:=23) (z:=(-985)) (w:=(-243)) s37201x0_1 s37201x1_2
private theorem p37201x0_1 : Sum (page 37201) 0 32 24752 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37201x1_2 : Sum (page 37201) 32 32 (-19957) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37201x0_2 : Sum (page 37201) 0 64 4795 := join (a:=0) (n:=32) (m:=32) (z:=24752) (w:=(-19957)) p37201x0_1 p37201x1_2
private theorem p37201x2_3 : Sum (page 37201) 64 32 (-25431) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37201x3_4 : Sum (page 37201) 96 26 26810 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37201x2_4 : Sum (page 37201) 64 58 1379 := join (a:=64) (n:=32) (m:=26) (z:=(-25431)) (w:=26810) p37201x2_3 p37201x3_4
private theorem p37201x0_4 : Sum (page 37201) 0 122 6174 := join (a:=0) (n:=64) (m:=58) (z:=4795) (w:=1379) p37201x0_2 p37201x2_4
private theorem r37201 : Mixed 37201 37202 := rect_one (certify (K:=215) (blocks:=122) (s:=(-1228)) (t:=6174) (by decide +kernel) s37201x0_2 p37201x0_4 (by decide +kernel))
private theorem g37201 : Mixed 37202 37217 := from_sparse (skip_interval (n:=15) (w:=0x80120205810fe02018203a02028100602) (by decide +kernel))
private theorem s37217x0_1 : Sum (candidate 37217) 1 192 (-984) := checked (by decide +kernel)
private theorem s37217x1_2 : Sum (candidate 37217) 193 23 (-240) := checked (by decide +kernel)
private theorem s37217x0_2 : Sum (candidate 37217) 1 215 (-1224) := join (a:=1) (n:=192) (m:=23) (z:=(-984)) (w:=(-240)) s37217x0_1 s37217x1_2
private theorem p37217x0_1 : Sum (page 37217) 0 32 24755 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37217x1_2 : Sum (page 37217) 32 32 (-19987) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37217x0_2 : Sum (page 37217) 0 64 4768 := join (a:=0) (n:=32) (m:=32) (z:=24755) (w:=(-19987)) p37217x0_1 p37217x1_2
private theorem p37217x2_3 : Sum (page 37217) 64 32 (-25432) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37217x3_4 : Sum (page 37217) 96 26 26834 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37217x2_4 : Sum (page 37217) 64 58 1402 := join (a:=64) (n:=32) (m:=26) (z:=(-25432)) (w:=26834) p37217x2_3 p37217x3_4
private theorem p37217x0_4 : Sum (page 37217) 0 122 6170 := join (a:=0) (n:=64) (m:=58) (z:=4768) (w:=1402) p37217x0_2 p37217x2_4
private theorem r37217 : Mixed 37217 37218 := rect_one (certify (K:=215) (blocks:=122) (s:=(-1224)) (t:=6170) (by decide +kernel) s37217x0_2 p37217x0_4 (by decide +kernel))
private theorem g37217 : Mixed 37218 37223 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s37223x0_1 : Sum (candidate 37223) 1 192 (-944) := checked (by decide +kernel)
private theorem s37223x1_2 : Sum (candidate 37223) 193 23 (-216) := checked (by decide +kernel)
private theorem s37223x0_2 : Sum (candidate 37223) 1 215 (-1160) := join (a:=1) (n:=192) (m:=23) (z:=(-944)) (w:=(-216)) s37223x0_1 s37223x1_2
private theorem p37223x0_1 : Sum (page 37223) 0 32 24692 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37223x1_2 : Sum (page 37223) 32 32 (-19988) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37223x0_2 : Sum (page 37223) 0 64 4704 := join (a:=0) (n:=32) (m:=32) (z:=24692) (w:=(-19988)) p37223x0_1 p37223x1_2
private theorem p37223x2_3 : Sum (page 37223) 64 32 (-25423) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37223x3_4 : Sum (page 37223) 96 26 26825 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37223x2_4 : Sum (page 37223) 64 58 1402 := join (a:=64) (n:=32) (m:=26) (z:=(-25423)) (w:=26825) p37223x2_3 p37223x3_4
private theorem p37223x0_4 : Sum (page 37223) 0 122 6106 := join (a:=0) (n:=64) (m:=58) (z:=4704) (w:=1402) p37223x0_2 p37223x2_4
private theorem r37223 : Mixed 37223 37224 := rect_one (certify (K:=215) (blocks:=122) (s:=(-1160)) (t:=6106) (by decide +kernel) s37223x0_2 p37223x0_4 (by decide +kernel))
private theorem g37223 : Mixed 37224 37243 := from_sparse (skip_interval (n:=19) (w:=0x94e08018082e040280836100f8087604018083208) (by decide +kernel))
private theorem s37243x0_1 : Sum (candidate 37243) 1 192 (-998) := checked (by decide +kernel)
private theorem s37243x1_2 : Sum (candidate 37243) 193 22 (-198) := checked (by decide +kernel)
private theorem s37243x0_2 : Sum (candidate 37243) 1 214 (-1196) := join (a:=1) (n:=192) (m:=22) (z:=(-998)) (w:=(-198)) s37243x0_1 s37243x1_2
private theorem p37243x0_1 : Sum (page 37243) 0 32 24750 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37243x1_2 : Sum (page 37243) 32 32 (-19924) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37243x0_2 : Sum (page 37243) 0 64 4826 := join (a:=0) (n:=32) (m:=32) (z:=24750) (w:=(-19924)) p37243x0_1 p37243x1_2
private theorem p37243x2_3 : Sum (page 37243) 64 32 (-25478) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37243x3_4 : Sum (page 37243) 96 26 26771 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37243x2_4 : Sum (page 37243) 64 58 1293 := join (a:=64) (n:=32) (m:=26) (z:=(-25478)) (w:=26771) p37243x2_3 p37243x3_4
private theorem p37243x0_4 : Sum (page 37243) 0 122 6119 := join (a:=0) (n:=64) (m:=58) (z:=4826) (w:=1293) p37243x0_2 p37243x2_4
private theorem r37243 : Mixed 37243 37244 := rect_one (certify (K:=214) (blocks:=122) (s:=(-1196)) (t:=6119) (by decide +kernel) s37243x0_2 p37243x0_4 (by decide +kernel))
private theorem g37243 : Mixed 37244 37249 := from_sparse (skip_interval (n:=5) (w:=0x80038080604) (by decide +kernel))
private theorem s37249x0_1 : Sum (candidate 37249) 1 192 (-1053) := checked (by decide +kernel)
private theorem s37249x1_2 : Sum (candidate 37249) 193 22 (-170) := checked (by decide +kernel)
private theorem s37249x0_2 : Sum (candidate 37249) 1 214 (-1223) := join (a:=1) (n:=192) (m:=22) (z:=(-1053)) (w:=(-170)) s37249x0_1 s37249x1_2
private theorem p37249x0_1 : Sum (page 37249) 0 32 24736 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37249x1_2 : Sum (page 37249) 32 32 (-19937) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37249x0_2 : Sum (page 37249) 0 64 4799 := join (a:=0) (n:=32) (m:=32) (z:=24736) (w:=(-19937)) p37249x0_1 p37249x1_2
private theorem p37249x2_3 : Sum (page 37249) 64 32 (-25463) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37249x3_4 : Sum (page 37249) 96 26 26810 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37249x2_4 : Sum (page 37249) 64 58 1347 := join (a:=64) (n:=32) (m:=26) (z:=(-25463)) (w:=26810) p37249x2_3 p37249x3_4
private theorem p37249x0_4 : Sum (page 37249) 0 122 6146 := join (a:=0) (n:=64) (m:=58) (z:=4799) (w:=1347) p37249x0_2 p37249x2_4
private theorem r37249 : Mixed 37249 37250 := rect_one (certify (K:=214) (blocks:=122) (s:=(-1223)) (t:=6146) (by decide +kernel) s37249x0_2 p37249x0_4 (by decide +kernel))
private theorem g37249 : Mixed 37250 37253 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s37253x0_1 : Sum (candidate 37253) 1 192 (-1029) := checked (by decide +kernel)
private theorem s37253x1_2 : Sum (candidate 37253) 193 22 (-165) := checked (by decide +kernel)
private theorem s37253x0_2 : Sum (candidate 37253) 1 214 (-1194) := join (a:=1) (n:=192) (m:=22) (z:=(-1029)) (w:=(-165)) s37253x0_1 s37253x1_2
private theorem p37253x0_1 : Sum (page 37253) 0 32 24719 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37253x1_2 : Sum (page 37253) 32 32 (-19959) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37253x0_2 : Sum (page 37253) 0 64 4760 := join (a:=0) (n:=32) (m:=32) (z:=24719) (w:=(-19959)) p37253x0_1 p37253x1_2
private theorem p37253x2_3 : Sum (page 37253) 64 32 (-25455) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37253x3_4 : Sum (page 37253) 96 26 26812 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37253x2_4 : Sum (page 37253) 64 58 1357 := join (a:=64) (n:=32) (m:=26) (z:=(-25455)) (w:=26812) p37253x2_3 p37253x3_4
private theorem p37253x0_4 : Sum (page 37253) 0 122 6117 := join (a:=0) (n:=64) (m:=58) (z:=4760) (w:=1357) p37253x0_2 p37253x2_4
private theorem r37253 : Mixed 37253 37254 := rect_one (certify (K:=214) (blocks:=122) (s:=(-1194)) (t:=6117) (by decide +kernel) s37253x0_2 p37253x0_4 (by decide +kernel))
private theorem g37253 : Mixed 37254 37273 := from_sparse (skip_interval (n:=19) (w:=0x201a0204810a602028400602038102602018200a02) (by decide +kernel))
private theorem s37273x0_1 : Sum (candidate 37273) 1 192 (-1047) := checked (by decide +kernel)
private theorem s37273x1_2 : Sum (candidate 37273) 193 22 (-156) := checked (by decide +kernel)
private theorem s37273x0_2 : Sum (candidate 37273) 1 214 (-1203) := join (a:=1) (n:=192) (m:=22) (z:=(-1047)) (w:=(-156)) s37273x0_1 s37273x1_2
private theorem p37273x0_1 : Sum (page 37273) 0 32 24680 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37273x1_2 : Sum (page 37273) 32 32 (-19965) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37273x0_2 : Sum (page 37273) 0 64 4715 := join (a:=0) (n:=32) (m:=32) (z:=24680) (w:=(-19965)) p37273x0_1 p37273x1_2
private theorem p37273x2_3 : Sum (page 37273) 64 32 (-25394) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37273x3_4 : Sum (page 37273) 96 26 26805 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37273x2_4 : Sum (page 37273) 64 58 1411 := join (a:=64) (n:=32) (m:=26) (z:=(-25394)) (w:=26805) p37273x2_3 p37273x3_4
private theorem p37273x0_4 : Sum (page 37273) 0 122 6126 := join (a:=0) (n:=64) (m:=58) (z:=4715) (w:=1411) p37273x0_2 p37273x2_4
private theorem r37273 : Mixed 37273 37274 := rect_one (certify (K:=214) (blocks:=122) (s:=(-1203)) (t:=6126) (by decide +kernel) s37273x0_2 p37273x0_4 (by decide +kernel))
private theorem g37273 : Mixed 37274 37277 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s37277x0_1 : Sum (candidate 37277) 1 192 (-1076) := checked (by decide +kernel)
private theorem s37277x1_2 : Sum (candidate 37277) 193 22 (-155) := checked (by decide +kernel)
private theorem s37277x0_2 : Sum (candidate 37277) 1 214 (-1231) := join (a:=1) (n:=192) (m:=22) (z:=(-1076)) (w:=(-155)) s37277x0_1 s37277x1_2
private theorem p37277x0_1 : Sum (page 37277) 0 32 24731 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37277x1_2 : Sum (page 37277) 32 32 (-19933) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37277x0_2 : Sum (page 37277) 0 64 4798 := join (a:=0) (n:=32) (m:=32) (z:=24731) (w:=(-19933)) p37277x0_1 p37277x1_2
private theorem p37277x2_3 : Sum (page 37277) 64 32 (-25447) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37277x3_4 : Sum (page 37277) 96 26 26803 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37277x2_4 : Sum (page 37277) 64 58 1356 := join (a:=64) (n:=32) (m:=26) (z:=(-25447)) (w:=26803) p37277x2_3 p37277x3_4
private theorem p37277x0_4 : Sum (page 37277) 0 122 6154 := join (a:=0) (n:=64) (m:=58) (z:=4798) (w:=1356) p37277x0_2 p37277x2_4
private theorem r37277 : Mixed 37277 37278 := rect_one (certify (K:=214) (blocks:=122) (s:=(-1231)) (t:=6154) (by decide +kernel) s37277x0_2 p37277x0_4 (by decide +kernel))
private theorem g37277 : Mixed 37278 37307 := from_sparse (skip_interval (n:=29) (w:=0x2048200e02058100602068400a0201810b202188203602028102e02018801602) (by decide +kernel))
private theorem s37307x0_1 : Sum (candidate 37307) 1 192 (-1197) := checked (by decide +kernel)
private theorem s37307x1_2 : Sum (candidate 37307) 193 22 (-156) := checked (by decide +kernel)
private theorem s37307x0_2 : Sum (candidate 37307) 1 214 (-1353) := join (a:=1) (n:=192) (m:=22) (z:=(-1197)) (w:=(-156)) s37307x0_1 s37307x1_2
private theorem p37307x0_1 : Sum (page 37307) 0 32 24690 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37307x1_2 : Sum (page 37307) 32 32 (-19874) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37307x0_2 : Sum (page 37307) 0 64 4816 := join (a:=0) (n:=32) (m:=32) (z:=24690) (w:=(-19874)) p37307x0_1 p37307x1_2
private theorem p37307x2_3 : Sum (page 37307) 64 32 (-25308) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37307x3_4 : Sum (page 37307) 96 26 26768 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37307x2_4 : Sum (page 37307) 64 58 1460 := join (a:=64) (n:=32) (m:=26) (z:=(-25308)) (w:=26768) p37307x2_3 p37307x3_4
private theorem p37307x0_4 : Sum (page 37307) 0 122 6276 := join (a:=0) (n:=64) (m:=58) (z:=4816) (w:=1460) p37307x0_2 p37307x2_4
private theorem r37307 : Mixed 37307 37308 := rect_one (certify (K:=214) (blocks:=122) (s:=(-1353)) (t:=6276) (by decide +kernel) s37307x0_2 p37307x0_4 (by decide +kernel))
private theorem g37307 : Mixed 37308 37309 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s37309x0_1 : Sum (candidate 37309) 1 192 (-1206) := checked (by decide +kernel)
private theorem s37309x1_2 : Sum (candidate 37309) 193 22 (-165) := checked (by decide +kernel)
private theorem s37309x0_2 : Sum (candidate 37309) 1 214 (-1371) := join (a:=1) (n:=192) (m:=22) (z:=(-1206)) (w:=(-165)) s37309x0_1 s37309x1_2
private theorem p37309x0_1 : Sum (page 37309) 0 32 24664 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37309x1_2 : Sum (page 37309) 32 32 (-19897) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37309x0_2 : Sum (page 37309) 0 64 4767 := join (a:=0) (n:=32) (m:=32) (z:=24664) (w:=(-19897)) p37309x0_1 p37309x1_2
private theorem p37309x2_3 : Sum (page 37309) 64 32 (-25275) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37309x3_4 : Sum (page 37309) 96 26 26802 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37309x2_4 : Sum (page 37309) 64 58 1527 := join (a:=64) (n:=32) (m:=26) (z:=(-25275)) (w:=26802) p37309x2_3 p37309x3_4
private theorem p37309x0_4 : Sum (page 37309) 0 122 6294 := join (a:=0) (n:=64) (m:=58) (z:=4767) (w:=1527) p37309x0_2 p37309x2_4
private theorem r37309 : Mixed 37309 37310 := rect_one (certify (K:=214) (blocks:=122) (s:=(-1371)) (t:=6294) (by decide +kernel) s37309x0_2 p37309x0_4 (by decide +kernel))
private theorem g37309 : Mixed 37310 37313 := from_sparse (skip_interval (n:=3) (w:=0x1000602) (by decide +kernel))
private theorem s37313x0_1 : Sum (candidate 37313) 1 192 (-1150) := checked (by decide +kernel)
private theorem s37313x1_2 : Sum (candidate 37313) 193 22 (-150) := checked (by decide +kernel)
private theorem s37313x0_2 : Sum (candidate 37313) 1 214 (-1300) := join (a:=1) (n:=192) (m:=22) (z:=(-1150)) (w:=(-150)) s37313x0_1 s37313x1_2
private theorem p37313x0_1 : Sum (page 37313) 0 32 24661 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37313x1_2 : Sum (page 37313) 32 32 (-19936) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37313x0_2 : Sum (page 37313) 0 64 4725 := join (a:=0) (n:=32) (m:=32) (z:=24661) (w:=(-19936)) p37313x0_1 p37313x1_2
private theorem p37313x2_3 : Sum (page 37313) 64 32 (-25294) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37313x3_4 : Sum (page 37313) 96 26 26792 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37313x2_4 : Sum (page 37313) 64 58 1498 := join (a:=64) (n:=32) (m:=26) (z:=(-25294)) (w:=26792) p37313x2_3 p37313x3_4
private theorem p37313x0_4 : Sum (page 37313) 0 122 6223 := join (a:=0) (n:=64) (m:=58) (z:=4725) (w:=1498) p37313x0_2 p37313x2_4
private theorem r37313 : Mixed 37313 37314 := rect_one (certify (K:=214) (blocks:=122) (s:=(-1300)) (t:=6223) (by decide +kernel) s37313x0_2 p37313x0_4 (by decide +kernel))
private theorem g37313 : Mixed 37314 37321 := from_sparse (skip_interval (n:=7) (w:=0x208602018100a02) (by decide +kernel))
private theorem s37321x0_1 : Sum (candidate 37321) 1 192 (-1183) := checked (by decide +kernel)
private theorem s37321x1_2 : Sum (candidate 37321) 193 22 (-128) := checked (by decide +kernel)
private theorem s37321x0_2 : Sum (candidate 37321) 1 214 (-1311) := join (a:=1) (n:=192) (m:=22) (z:=(-1183)) (w:=(-128)) s37321x0_1 s37321x1_2
private theorem p37321x0_1 : Sum (page 37321) 0 32 24672 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37321x1_2 : Sum (page 37321) 32 32 (-19912) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37321x0_2 : Sum (page 37321) 0 64 4760 := join (a:=0) (n:=32) (m:=32) (z:=24672) (w:=(-19912)) p37321x0_1 p37321x1_2
private theorem p37321x2_3 : Sum (page 37321) 64 32 (-25314) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37321x3_4 : Sum (page 37321) 96 26 26788 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37321x2_4 : Sum (page 37321) 64 58 1474 := join (a:=64) (n:=32) (m:=26) (z:=(-25314)) (w:=26788) p37321x2_3 p37321x3_4
private theorem p37321x0_4 : Sum (page 37321) 0 122 6234 := join (a:=0) (n:=64) (m:=58) (z:=4760) (w:=1474) p37321x0_2 p37321x2_4
private theorem r37321 : Mixed 37321 37322 := rect_one (certify (K:=214) (blocks:=122) (s:=(-1311)) (t:=6234) (by decide +kernel) s37321x0_2 p37321x0_4 (by decide +kernel))
private theorem g37321 : Mixed 37322 37337 := from_sparse (skip_interval (n:=15) (w:=0x200602128100e020184146020c8101202) (by decide +kernel))
private theorem h0_1 : Mixed 36833 36834 := r36833
private theorem h1_2 : Mixed 36834 36847 := g36833
private theorem h2_3 : Mixed 36847 36848 := r36847
private theorem h1_3 : Mixed 36834 36848 := mixed_join (b:=36847) h1_2 h2_3
private theorem h0_3 : Mixed 36833 36848 := mixed_join (b:=36834) h0_1 h1_3
private theorem h3_4 : Mixed 36848 36857 := g36847
private theorem h4_5 : Mixed 36857 36858 := r36857
private theorem h5_6 : Mixed 36858 36871 := g36857
private theorem h4_6 : Mixed 36857 36871 := mixed_join (b:=36858) h4_5 h5_6
private theorem h3_6 : Mixed 36848 36871 := mixed_join (b:=36857) h3_4 h4_6
private theorem h0_6 : Mixed 36833 36871 := mixed_join (b:=36848) h0_3 h3_6
private theorem h6_7 : Mixed 36871 36872 := r36871
private theorem h7_8 : Mixed 36872 36877 := g36871
private theorem h8_9 : Mixed 36877 36878 := r36877
private theorem h7_9 : Mixed 36872 36878 := mixed_join (b:=36877) h7_8 h8_9
private theorem h6_9 : Mixed 36871 36878 := mixed_join (b:=36872) h6_7 h7_9
private theorem h9_10 : Mixed 36878 36887 := g36877
private theorem h10_11 : Mixed 36887 36888 := r36887
private theorem h11_12 : Mixed 36888 36899 := g36887
private theorem h10_12 : Mixed 36887 36899 := mixed_join (b:=36888) h10_11 h11_12
private theorem h9_12 : Mixed 36878 36899 := mixed_join (b:=36887) h9_10 h10_12
private theorem h6_12 : Mixed 36871 36899 := mixed_join (b:=36878) h6_9 h9_12
private theorem h0_12 : Mixed 36833 36899 := mixed_join (b:=36871) h0_6 h6_12
private theorem h12_13 : Mixed 36899 36900 := r36899
private theorem h13_14 : Mixed 36900 36901 := g36899
private theorem h14_15 : Mixed 36901 36902 := r36901
private theorem h13_15 : Mixed 36900 36902 := mixed_join (b:=36901) h13_14 h14_15
private theorem h12_15 : Mixed 36899 36902 := mixed_join (b:=36900) h12_13 h13_15
private theorem h15_16 : Mixed 36902 36913 := g36901
private theorem h16_17 : Mixed 36913 36914 := r36913
private theorem h17_18 : Mixed 36914 36919 := g36913
private theorem h16_18 : Mixed 36913 36919 := mixed_join (b:=36914) h16_17 h17_18
private theorem h15_18 : Mixed 36902 36919 := mixed_join (b:=36913) h15_16 h16_18
private theorem h12_18 : Mixed 36899 36919 := mixed_join (b:=36902) h12_15 h15_18
private theorem h18_19 : Mixed 36919 36920 := r36919
private theorem h19_20 : Mixed 36920 36923 := g36919
private theorem h20_21 : Mixed 36923 36924 := r36923
private theorem h19_21 : Mixed 36920 36924 := mixed_join (b:=36923) h19_20 h20_21
private theorem h18_21 : Mixed 36919 36924 := mixed_join (b:=36920) h18_19 h19_21
private theorem h21_22 : Mixed 36924 36929 := g36923
private theorem h22_23 : Mixed 36929 36930 := r36929
private theorem h23_24 : Mixed 36930 36931 := g36929
private theorem h22_24 : Mixed 36929 36931 := mixed_join (b:=36930) h22_23 h23_24
private theorem h21_24 : Mixed 36924 36931 := mixed_join (b:=36929) h21_22 h22_24
private theorem h18_24 : Mixed 36919 36931 := mixed_join (b:=36924) h18_21 h21_24
private theorem h12_24 : Mixed 36899 36931 := mixed_join (b:=36919) h12_18 h18_24
private theorem h0_24 : Mixed 36833 36931 := mixed_join (b:=36899) h0_12 h12_24
private theorem h24_25 : Mixed 36931 36932 := r36931
private theorem h25_26 : Mixed 36932 36943 := g36931
private theorem h26_27 : Mixed 36943 36944 := r36943
private theorem h25_27 : Mixed 36932 36944 := mixed_join (b:=36943) h25_26 h26_27
private theorem h24_27 : Mixed 36931 36944 := mixed_join (b:=36932) h24_25 h25_27
private theorem h27_28 : Mixed 36944 36947 := g36943
private theorem h28_29 : Mixed 36947 36948 := r36947
private theorem h29_30 : Mixed 36948 36973 := g36947
private theorem h28_30 : Mixed 36947 36973 := mixed_join (b:=36948) h28_29 h29_30
private theorem h27_30 : Mixed 36944 36973 := mixed_join (b:=36947) h27_28 h28_30
private theorem h24_30 : Mixed 36931 36973 := mixed_join (b:=36944) h24_27 h27_30
private theorem h30_31 : Mixed 36973 36974 := r36973
private theorem h31_32 : Mixed 36974 36979 := g36973
private theorem h32_33 : Mixed 36979 36980 := r36979
private theorem h31_33 : Mixed 36974 36980 := mixed_join (b:=36979) h31_32 h32_33
private theorem h30_33 : Mixed 36973 36980 := mixed_join (b:=36974) h30_31 h31_33
private theorem h33_34 : Mixed 36980 36997 := g36979
private theorem h34_35 : Mixed 36997 36998 := r36997
private theorem h35_36 : Mixed 36998 37003 := g36997
private theorem h34_36 : Mixed 36997 37003 := mixed_join (b:=36998) h34_35 h35_36
private theorem h33_36 : Mixed 36980 37003 := mixed_join (b:=36997) h33_34 h34_36
private theorem h30_36 : Mixed 36973 37003 := mixed_join (b:=36980) h30_33 h33_36
private theorem h24_36 : Mixed 36931 37003 := mixed_join (b:=36973) h24_30 h30_36
private theorem h36_37 : Mixed 37003 37004 := r37003
private theorem h37_38 : Mixed 37004 37013 := g37003
private theorem h38_39 : Mixed 37013 37014 := r37013
private theorem h37_39 : Mixed 37004 37014 := mixed_join (b:=37013) h37_38 h38_39
private theorem h36_39 : Mixed 37003 37014 := mixed_join (b:=37004) h36_37 h37_39
private theorem h39_40 : Mixed 37014 37019 := g37013
private theorem h40_41 : Mixed 37019 37020 := r37019
private theorem h41_42 : Mixed 37020 37021 := g37019
private theorem h40_42 : Mixed 37019 37021 := mixed_join (b:=37020) h40_41 h41_42
private theorem h39_42 : Mixed 37014 37021 := mixed_join (b:=37019) h39_40 h40_42
private theorem h36_42 : Mixed 37003 37021 := mixed_join (b:=37014) h36_39 h39_42
private theorem h42_43 : Mixed 37021 37022 := r37021
private theorem h43_44 : Mixed 37022 37039 := g37021
private theorem h44_45 : Mixed 37039 37040 := r37039
private theorem h43_45 : Mixed 37022 37040 := mixed_join (b:=37039) h43_44 h44_45
private theorem h42_45 : Mixed 37021 37040 := mixed_join (b:=37022) h42_43 h43_45
private theorem h45_46 : Mixed 37040 37049 := g37039
private theorem h46_47 : Mixed 37049 37050 := r37049
private theorem h47_48 : Mixed 37050 37057 := g37049
private theorem h46_48 : Mixed 37049 37057 := mixed_join (b:=37050) h46_47 h47_48
private theorem h45_48 : Mixed 37040 37057 := mixed_join (b:=37049) h45_46 h46_48
private theorem h42_48 : Mixed 37021 37057 := mixed_join (b:=37040) h42_45 h45_48
private theorem h36_48 : Mixed 37003 37057 := mixed_join (b:=37021) h36_42 h42_48
private theorem h24_48 : Mixed 36931 37057 := mixed_join (b:=37003) h24_36 h36_48
private theorem h0_48 : Mixed 36833 37057 := mixed_join (b:=36931) h0_24 h24_48
private theorem h48_49 : Mixed 37057 37058 := r37057
private theorem h49_50 : Mixed 37058 37061 := g37057
private theorem h50_51 : Mixed 37061 37062 := r37061
private theorem h49_51 : Mixed 37058 37062 := mixed_join (b:=37061) h49_50 h50_51
private theorem h48_51 : Mixed 37057 37062 := mixed_join (b:=37058) h48_49 h49_51
private theorem h51_52 : Mixed 37062 37087 := g37061
private theorem h52_53 : Mixed 37087 37088 := r37087
private theorem h53_54 : Mixed 37088 37097 := g37087
private theorem h52_54 : Mixed 37087 37097 := mixed_join (b:=37088) h52_53 h53_54
private theorem h51_54 : Mixed 37062 37097 := mixed_join (b:=37087) h51_52 h52_54
private theorem h48_54 : Mixed 37057 37097 := mixed_join (b:=37062) h48_51 h51_54
private theorem h54_55 : Mixed 37097 37098 := r37097
private theorem h55_56 : Mixed 37098 37117 := g37097
private theorem h56_57 : Mixed 37117 37118 := r37117
private theorem h55_57 : Mixed 37098 37118 := mixed_join (b:=37117) h55_56 h56_57
private theorem h54_57 : Mixed 37097 37118 := mixed_join (b:=37098) h54_55 h55_57
private theorem h57_58 : Mixed 37118 37123 := g37117
private theorem h58_59 : Mixed 37123 37124 := r37123
private theorem h59_60 : Mixed 37124 37139 := g37123
private theorem h58_60 : Mixed 37123 37139 := mixed_join (b:=37124) h58_59 h59_60
private theorem h57_60 : Mixed 37118 37139 := mixed_join (b:=37123) h57_58 h58_60
private theorem h54_60 : Mixed 37097 37139 := mixed_join (b:=37118) h54_57 h57_60
private theorem h48_60 : Mixed 37057 37139 := mixed_join (b:=37097) h48_54 h54_60
private theorem h60_61 : Mixed 37139 37140 := r37139
private theorem h61_62 : Mixed 37140 37159 := g37139
private theorem h62_63 : Mixed 37159 37160 := r37159
private theorem h61_63 : Mixed 37140 37160 := mixed_join (b:=37159) h61_62 h62_63
private theorem h60_63 : Mixed 37139 37160 := mixed_join (b:=37140) h60_61 h61_63
private theorem h63_64 : Mixed 37160 37171 := g37159
private theorem h64_65 : Mixed 37171 37172 := r37171
private theorem h65_66 : Mixed 37172 37181 := g37171
private theorem h64_66 : Mixed 37171 37181 := mixed_join (b:=37172) h64_65 h65_66
private theorem h63_66 : Mixed 37160 37181 := mixed_join (b:=37171) h63_64 h64_66
private theorem h60_66 : Mixed 37139 37181 := mixed_join (b:=37160) h60_63 h63_66
private theorem h66_67 : Mixed 37181 37182 := r37181
private theorem h67_68 : Mixed 37182 37189 := g37181
private theorem h68_69 : Mixed 37189 37190 := r37189
private theorem h67_69 : Mixed 37182 37190 := mixed_join (b:=37189) h67_68 h68_69
private theorem h66_69 : Mixed 37181 37190 := mixed_join (b:=37182) h66_67 h67_69
private theorem h69_70 : Mixed 37190 37199 := g37189
private theorem h70_71 : Mixed 37199 37200 := r37199
private theorem h71_72 : Mixed 37200 37201 := g37199
private theorem h70_72 : Mixed 37199 37201 := mixed_join (b:=37200) h70_71 h71_72
private theorem h69_72 : Mixed 37190 37201 := mixed_join (b:=37199) h69_70 h70_72
private theorem h66_72 : Mixed 37181 37201 := mixed_join (b:=37190) h66_69 h69_72
private theorem h60_72 : Mixed 37139 37201 := mixed_join (b:=37181) h60_66 h66_72
private theorem h48_72 : Mixed 37057 37201 := mixed_join (b:=37139) h48_60 h60_72
private theorem h72_73 : Mixed 37201 37202 := r37201
private theorem h73_74 : Mixed 37202 37217 := g37201
private theorem h74_75 : Mixed 37217 37218 := r37217
private theorem h73_75 : Mixed 37202 37218 := mixed_join (b:=37217) h73_74 h74_75
private theorem h72_75 : Mixed 37201 37218 := mixed_join (b:=37202) h72_73 h73_75
private theorem h75_76 : Mixed 37218 37223 := g37217
private theorem h76_77 : Mixed 37223 37224 := r37223
private theorem h77_78 : Mixed 37224 37243 := g37223
private theorem h76_78 : Mixed 37223 37243 := mixed_join (b:=37224) h76_77 h77_78
private theorem h75_78 : Mixed 37218 37243 := mixed_join (b:=37223) h75_76 h76_78
private theorem h72_78 : Mixed 37201 37243 := mixed_join (b:=37218) h72_75 h75_78
private theorem h78_79 : Mixed 37243 37244 := r37243
private theorem h79_80 : Mixed 37244 37249 := g37243
private theorem h80_81 : Mixed 37249 37250 := r37249
private theorem h79_81 : Mixed 37244 37250 := mixed_join (b:=37249) h79_80 h80_81
private theorem h78_81 : Mixed 37243 37250 := mixed_join (b:=37244) h78_79 h79_81
private theorem h81_82 : Mixed 37250 37253 := g37249
private theorem h82_83 : Mixed 37253 37254 := r37253
private theorem h83_84 : Mixed 37254 37273 := g37253
private theorem h82_84 : Mixed 37253 37273 := mixed_join (b:=37254) h82_83 h83_84
private theorem h81_84 : Mixed 37250 37273 := mixed_join (b:=37253) h81_82 h82_84
private theorem h78_84 : Mixed 37243 37273 := mixed_join (b:=37250) h78_81 h81_84
private theorem h72_84 : Mixed 37201 37273 := mixed_join (b:=37243) h72_78 h78_84
private theorem h84_85 : Mixed 37273 37274 := r37273
private theorem h85_86 : Mixed 37274 37277 := g37273
private theorem h86_87 : Mixed 37277 37278 := r37277
private theorem h85_87 : Mixed 37274 37278 := mixed_join (b:=37277) h85_86 h86_87
private theorem h84_87 : Mixed 37273 37278 := mixed_join (b:=37274) h84_85 h85_87
private theorem h87_88 : Mixed 37278 37307 := g37277
private theorem h88_89 : Mixed 37307 37308 := r37307
private theorem h89_90 : Mixed 37308 37309 := g37307
private theorem h88_90 : Mixed 37307 37309 := mixed_join (b:=37308) h88_89 h89_90
private theorem h87_90 : Mixed 37278 37309 := mixed_join (b:=37307) h87_88 h88_90
private theorem h84_90 : Mixed 37273 37309 := mixed_join (b:=37278) h84_87 h87_90
private theorem h90_91 : Mixed 37309 37310 := r37309
private theorem h91_92 : Mixed 37310 37313 := g37309
private theorem h92_93 : Mixed 37313 37314 := r37313
private theorem h91_93 : Mixed 37310 37314 := mixed_join (b:=37313) h91_92 h92_93
private theorem h90_93 : Mixed 37309 37314 := mixed_join (b:=37310) h90_91 h91_93
private theorem h93_94 : Mixed 37314 37321 := g37313
private theorem h94_95 : Mixed 37321 37322 := r37321
private theorem h95_96 : Mixed 37322 37337 := g37321
private theorem h94_96 : Mixed 37321 37337 := mixed_join (b:=37322) h94_95 h95_96
private theorem h93_96 : Mixed 37314 37337 := mixed_join (b:=37321) h93_94 h94_96
private theorem h90_96 : Mixed 37309 37337 := mixed_join (b:=37314) h90_93 h93_96
private theorem h84_96 : Mixed 37273 37337 := mixed_join (b:=37309) h84_90 h90_96
private theorem h72_96 : Mixed 37201 37337 := mixed_join (b:=37273) h72_84 h84_96
private theorem h48_96 : Mixed 37057 37337 := mixed_join (b:=37201) h48_72 h72_96
private theorem h0_96 : Mixed 36833 37337 := mixed_join (b:=37057) h0_48 h48_96
public theorem rows : Mixed 36833 37337 := h0_96
end ButheNumeric.Rect.RectGroup083
