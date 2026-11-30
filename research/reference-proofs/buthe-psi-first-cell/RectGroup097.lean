module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup097
private theorem s43969x0_1 : Sum (candidate 43969) 1 192 (-304) := checked (by decide +kernel)
private theorem s43969x1_2 : Sum (candidate 43969) 193 6 541 := checked (by decide +kernel)
private theorem s43969x0_2 : Sum (candidate 43969) 1 198 237 := join (a:=1) (n:=192) (m:=6) (z:=(-304)) (w:=541) s43969x0_1 s43969x1_2
private theorem p43969x0_1 : Sum (page 43969) 0 32 20969 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43969x1_2 : Sum (page 43969) 32 32 (-16866) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43969x0_2 : Sum (page 43969) 0 64 4103 := join (a:=0) (n:=32) (m:=32) (z:=20969) (w:=(-16866)) p43969x0_1 p43969x1_2
private theorem p43969x2_3 : Sum (page 43969) 64 32 (-21591) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43969x3_4 : Sum (page 43969) 96 16 35270 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43969x2_4 : Sum (page 43969) 64 48 13679 := join (a:=64) (n:=32) (m:=16) (z:=(-21591)) (w:=35270) p43969x2_3 p43969x3_4
private theorem p43969x0_4 : Sum (page 43969) 0 112 17782 := join (a:=0) (n:=64) (m:=48) (z:=4103) (w:=13679) p43969x0_2 p43969x2_4
private theorem r43969 : Mixed 43969 43970 := rect_one (certify (K:=198) (blocks:=112) (s:=237) (t:=17782) (by decide +kernel) s43969x0_2 p43969x0_4 (by decide +kernel))
private theorem g43969 : Mixed 43970 43973 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s43973x0_1 : Sum (candidate 43973) 1 192 (-270) := checked (by decide +kernel)
private theorem s43973x1_2 : Sum (candidate 43973) 193 6 526 := checked (by decide +kernel)
private theorem s43973x0_2 : Sum (candidate 43973) 1 198 256 := join (a:=1) (n:=192) (m:=6) (z:=(-270)) (w:=526) s43973x0_1 s43973x1_2
private theorem p43973x0_1 : Sum (page 43973) 0 32 20926 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43973x1_2 : Sum (page 43973) 32 32 (-16851) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43973x0_2 : Sum (page 43973) 0 64 4075 := join (a:=0) (n:=32) (m:=32) (z:=20926) (w:=(-16851)) p43973x0_1 p43973x1_2
private theorem p43973x2_3 : Sum (page 43973) 64 32 (-21576) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43973x3_4 : Sum (page 43973) 96 16 35264 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43973x2_4 : Sum (page 43973) 64 48 13688 := join (a:=64) (n:=32) (m:=16) (z:=(-21576)) (w:=35264) p43973x2_3 p43973x3_4
private theorem p43973x0_4 : Sum (page 43973) 0 112 17763 := join (a:=0) (n:=64) (m:=48) (z:=4075) (w:=13688) p43973x0_2 p43973x2_4
private theorem r43973 : Mixed 43973 43974 := rect_one (certify (K:=198) (blocks:=112) (s:=256) (t:=17763) (by decide +kernel) s43973x0_2 p43973x0_4 (by decide +kernel))
private theorem g43973 : Mixed 43974 43987 := from_sparse (skip_interval (n:=13) (w:=0x2028416a02038101a02018203202) (by decide +kernel))
private theorem s43987x0_1 : Sum (candidate 43987) 1 192 (-252) := checked (by decide +kernel)
private theorem s43987x1_2 : Sum (candidate 43987) 193 6 511 := checked (by decide +kernel)
private theorem s43987x0_2 : Sum (candidate 43987) 1 198 259 := join (a:=1) (n:=192) (m:=6) (z:=(-252)) (w:=511) s43987x0_1 s43987x1_2
private theorem p43987x0_1 : Sum (page 43987) 0 32 20920 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43987x1_2 : Sum (page 43987) 32 32 (-16937) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43987x0_2 : Sum (page 43987) 0 64 3983 := join (a:=0) (n:=32) (m:=32) (z:=20920) (w:=(-16937)) p43987x0_1 p43987x1_2
private theorem p43987x2_3 : Sum (page 43987) 64 32 (-21576) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43987x3_4 : Sum (page 43987) 96 16 35353 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43987x2_4 : Sum (page 43987) 64 48 13777 := join (a:=64) (n:=32) (m:=16) (z:=(-21576)) (w:=35353) p43987x2_3 p43987x3_4
private theorem p43987x0_4 : Sum (page 43987) 0 112 17760 := join (a:=0) (n:=64) (m:=48) (z:=3983) (w:=13777) p43987x0_2 p43987x2_4
private theorem r43987 : Mixed 43987 43988 := rect_one (certify (K:=198) (blocks:=112) (s:=259) (t:=17760) (by decide +kernel) s43987x0_2 p43987x0_4 (by decide +kernel))
private theorem g43987 : Mixed 43988 43991 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s43991x0_1 : Sum (candidate 43991) 1 192 (-242) := checked (by decide +kernel)
private theorem s43991x1_2 : Sum (candidate 43991) 193 6 508 := checked (by decide +kernel)
private theorem s43991x0_2 : Sum (candidate 43991) 1 198 266 := join (a:=1) (n:=192) (m:=6) (z:=(-242)) (w:=508) s43991x0_1 s43991x1_2
private theorem p43991x0_1 : Sum (page 43991) 0 32 20933 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43991x1_2 : Sum (page 43991) 32 32 (-16958) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43991x0_2 : Sum (page 43991) 0 64 3975 := join (a:=0) (n:=32) (m:=32) (z:=20933) (w:=(-16958)) p43991x0_1 p43991x1_2
private theorem p43991x2_3 : Sum (page 43991) 64 32 (-21549) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43991x3_4 : Sum (page 43991) 96 16 35327 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43991x2_4 : Sum (page 43991) 64 48 13778 := join (a:=64) (n:=32) (m:=16) (z:=(-21549)) (w:=35327) p43991x2_3 p43991x3_4
private theorem p43991x0_4 : Sum (page 43991) 0 112 17753 := join (a:=0) (n:=64) (m:=48) (z:=3975) (w:=13778) p43991x0_2 p43991x2_4
private theorem r43991 : Mixed 43991 43992 := rect_one (certify (K:=198) (blocks:=112) (s:=266) (t:=17753) (by decide +kernel) s43991x0_2 p43991x0_4 (by decide +kernel))
private theorem g43991 : Mixed 43992 43997 := from_sparse (skip_interval (n:=5) (w:=0x4018083a08) (by decide +kernel))
private theorem s43997x0_1 : Sum (candidate 43997) 1 192 (-235) := checked (by decide +kernel)
private theorem s43997x1_2 : Sum (candidate 43997) 193 6 511 := checked (by decide +kernel)
private theorem s43997x0_2 : Sum (candidate 43997) 1 198 276 := join (a:=1) (n:=192) (m:=6) (z:=(-235)) (w:=511) s43997x0_1 s43997x1_2
private theorem p43997x0_1 : Sum (page 43997) 0 32 20903 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43997x1_2 : Sum (page 43997) 32 32 (-16934) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43997x0_2 : Sum (page 43997) 0 64 3969 := join (a:=0) (n:=32) (m:=32) (z:=20903) (w:=(-16934)) p43997x0_1 p43997x1_2
private theorem p43997x2_3 : Sum (page 43997) 64 32 (-21529) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43997x3_4 : Sum (page 43997) 96 16 35303 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43997x2_4 : Sum (page 43997) 64 48 13774 := join (a:=64) (n:=32) (m:=16) (z:=(-21529)) (w:=35303) p43997x2_3 p43997x3_4
private theorem p43997x0_4 : Sum (page 43997) 0 112 17743 := join (a:=0) (n:=64) (m:=48) (z:=3969) (w:=13774) p43997x0_2 p43997x2_4
private theorem r43997 : Mixed 43997 43998 := rect_one (certify (K:=198) (blocks:=112) (s:=276) (t:=17743) (by decide +kernel) s43997x0_2 p43997x0_4 (by decide +kernel))
private theorem g43997 : Mixed 43998 44017 := from_sparse (skip_interval (n:=19) (w:=0x400a02018101602038200602028109e02048802e02) (by decide +kernel))
private theorem s44017x0_1 : Sum (candidate 44017) 1 192 (-334) := checked (by decide +kernel)
private theorem s44017x1_2 : Sum (candidate 44017) 193 6 524 := checked (by decide +kernel)
private theorem s44017x0_2 : Sum (candidate 44017) 1 198 190 := join (a:=1) (n:=192) (m:=6) (z:=(-334)) (w:=524) s44017x0_1 s44017x1_2
private theorem p44017x0_1 : Sum (page 44017) 0 32 20958 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44017x1_2 : Sum (page 44017) 32 32 (-16879) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44017x0_2 : Sum (page 44017) 0 64 4079 := join (a:=0) (n:=32) (m:=32) (z:=20958) (w:=(-16879)) p44017x0_1 p44017x1_2
private theorem p44017x2_3 : Sum (page 44017) 64 32 (-21507) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44017x3_4 : Sum (page 44017) 96 16 35257 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44017x2_4 : Sum (page 44017) 64 48 13750 := join (a:=64) (n:=32) (m:=16) (z:=(-21507)) (w:=35257) p44017x2_3 p44017x3_4
private theorem p44017x0_4 : Sum (page 44017) 0 112 17829 := join (a:=0) (n:=64) (m:=48) (z:=4079) (w:=13750) p44017x0_2 p44017x2_4
private theorem r44017 : Mixed 44017 44018 := rect_one (certify (K:=198) (blocks:=112) (s:=190) (t:=17829) (by decide +kernel) s44017x0_2 p44017x0_4 (by decide +kernel))
private theorem g44017 : Mixed 44018 44021 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s44021x0_1 : Sum (candidate 44021) 1 192 (-373) := checked (by decide +kernel)
private theorem s44021x1_2 : Sum (candidate 44021) 193 6 524 := checked (by decide +kernel)
private theorem s44021x0_2 : Sum (candidate 44021) 1 198 151 := join (a:=1) (n:=192) (m:=6) (z:=(-373)) (w:=524) s44021x0_1 s44021x1_2
private theorem p44021x0_1 : Sum (page 44021) 0 32 20923 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44021x1_2 : Sum (page 44021) 32 32 (-16844) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44021x0_2 : Sum (page 44021) 0 64 4079 := join (a:=0) (n:=32) (m:=32) (z:=20923) (w:=(-16844)) p44021x0_1 p44021x1_2
private theorem p44021x2_3 : Sum (page 44021) 64 32 (-21482) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44021x3_4 : Sum (page 44021) 96 16 35271 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44021x2_4 : Sum (page 44021) 64 48 13789 := join (a:=64) (n:=32) (m:=16) (z:=(-21482)) (w:=35271) p44021x2_3 p44021x3_4
private theorem p44021x0_4 : Sum (page 44021) 0 112 17868 := join (a:=0) (n:=64) (m:=48) (z:=4079) (w:=13789) p44021x0_2 p44021x2_4
private theorem r44021 : Mixed 44021 44022 := rect_one (certify (K:=198) (blocks:=112) (s:=151) (t:=17868) (by decide +kernel) s44021x0_2 p44021x0_4 (by decide +kernel))
private theorem g44021 : Mixed 44022 44027 := from_sparse (skip_interval (n:=5) (w:=0x2018200e02) (by decide +kernel))
private theorem s44027x0_1 : Sum (candidate 44027) 1 192 (-379) := checked (by decide +kernel)
private theorem s44027x1_2 : Sum (candidate 44027) 193 6 519 := checked (by decide +kernel)
private theorem s44027x0_2 : Sum (candidate 44027) 1 198 140 := join (a:=1) (n:=192) (m:=6) (z:=(-379)) (w:=519) s44027x0_1 s44027x1_2
private theorem p44027x0_1 : Sum (page 44027) 0 32 20908 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44027x1_2 : Sum (page 44027) 32 32 (-16800) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44027x0_2 : Sum (page 44027) 0 64 4108 := join (a:=0) (n:=32) (m:=32) (z:=20908) (w:=(-16800)) p44027x0_1 p44027x1_2
private theorem p44027x2_3 : Sum (page 44027) 64 32 (-21490) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44027x3_4 : Sum (page 44027) 96 16 35261 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44027x2_4 : Sum (page 44027) 64 48 13771 := join (a:=64) (n:=32) (m:=16) (z:=(-21490)) (w:=35261) p44027x2_3 p44027x3_4
private theorem p44027x0_4 : Sum (page 44027) 0 112 17879 := join (a:=0) (n:=64) (m:=48) (z:=4108) (w:=13771) p44027x0_2 p44027x2_4
private theorem r44027 : Mixed 44027 44028 := rect_one (certify (K:=198) (blocks:=112) (s:=140) (t:=17879) (by decide +kernel) s44027x0_2 p44027x0_4 (by decide +kernel))
private theorem g44027 : Mixed 44028 44029 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s44029x0_1 : Sum (candidate 44029) 1 192 (-379) := checked (by decide +kernel)
private theorem s44029x1_2 : Sum (candidate 44029) 193 6 519 := checked (by decide +kernel)
private theorem s44029x0_2 : Sum (candidate 44029) 1 198 140 := join (a:=1) (n:=192) (m:=6) (z:=(-379)) (w:=519) s44029x0_1 s44029x1_2
private theorem p44029x0_1 : Sum (page 44029) 0 32 20922 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44029x1_2 : Sum (page 44029) 32 32 (-16809) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44029x0_2 : Sum (page 44029) 0 64 4113 := join (a:=0) (n:=32) (m:=32) (z:=20922) (w:=(-16809)) p44029x0_1 p44029x1_2
private theorem p44029x2_3 : Sum (page 44029) 64 32 (-21509) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44029x3_4 : Sum (page 44029) 96 16 35275 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44029x2_4 : Sum (page 44029) 64 48 13766 := join (a:=64) (n:=32) (m:=16) (z:=(-21509)) (w:=35275) p44029x2_3 p44029x3_4
private theorem p44029x0_4 : Sum (page 44029) 0 112 17879 := join (a:=0) (n:=64) (m:=48) (z:=4113) (w:=13766) p44029x0_2 p44029x2_4
private theorem r44029 : Mixed 44029 44030 := rect_one (certify (K:=198) (blocks:=112) (s:=140) (t:=17879) (by decide +kernel) s44029x0_2 p44029x0_4 (by decide +kernel))
private theorem g44029 : Mixed 44030 44041 := from_sparse (skip_interval (n:=11) (w:=0x205e020d8100a02058ac0602) (by decide +kernel))
private theorem s44041x0_1 : Sum (candidate 44041) 1 192 (-392) := checked (by decide +kernel)
private theorem s44041x1_2 : Sum (candidate 44041) 193 5 431 := checked (by decide +kernel)
private theorem s44041x0_2 : Sum (candidate 44041) 1 197 39 := join (a:=1) (n:=192) (m:=5) (z:=(-392)) (w:=431) s44041x0_1 s44041x1_2
private theorem p44041x0_1 : Sum (page 44041) 0 32 20881 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44041x1_2 : Sum (page 44041) 32 32 (-16716) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44041x0_2 : Sum (page 44041) 0 64 4165 := join (a:=0) (n:=32) (m:=32) (z:=20881) (w:=(-16716)) p44041x0_1 p44041x1_2
private theorem p44041x2_3 : Sum (page 44041) 64 32 (-21525) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44041x3_4 : Sum (page 44041) 96 16 35249 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44041x2_4 : Sum (page 44041) 64 48 13724 := join (a:=64) (n:=32) (m:=16) (z:=(-21525)) (w:=35249) p44041x2_3 p44041x3_4
private theorem p44041x0_4 : Sum (page 44041) 0 112 17889 := join (a:=0) (n:=64) (m:=48) (z:=4165) (w:=13724) p44041x0_2 p44041x2_4
private theorem r44041 : Mixed 44041 44042 := rect_one (certify (K:=197) (blocks:=112) (s:=39) (t:=17889) (by decide +kernel) s44041x0_2 p44041x0_4 (by decide +kernel))
private theorem g44041 : Mixed 44042 44053 := from_sparse (skip_interval (n:=11) (w:=0x106202018402202028100602) (by decide +kernel))
private theorem s44053x0_1 : Sum (candidate 44053) 1 192 (-320) := checked (by decide +kernel)
private theorem s44053x1_2 : Sum (candidate 44053) 193 5 450 := checked (by decide +kernel)
private theorem s44053x0_2 : Sum (candidate 44053) 1 197 130 := join (a:=1) (n:=192) (m:=5) (z:=(-320)) (w:=450) s44053x0_1 s44053x1_2
private theorem p44053x0_1 : Sum (page 44053) 0 32 20895 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44053x1_2 : Sum (page 44053) 32 32 (-16832) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44053x0_2 : Sum (page 44053) 0 64 4063 := join (a:=0) (n:=32) (m:=32) (z:=20895) (w:=(-16832)) p44053x0_1 p44053x1_2
private theorem p44053x2_3 : Sum (page 44053) 64 32 (-21477) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44053x3_4 : Sum (page 44053) 96 16 35212 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44053x2_4 : Sum (page 44053) 64 48 13735 := join (a:=64) (n:=32) (m:=16) (z:=(-21477)) (w:=35212) p44053x2_3 p44053x3_4
private theorem p44053x0_4 : Sum (page 44053) 0 112 17798 := join (a:=0) (n:=64) (m:=48) (z:=4063) (w:=13735) p44053x0_2 p44053x2_4
private theorem r44053 : Mixed 44053 44054 := rect_one (certify (K:=197) (blocks:=112) (s:=130) (t:=17798) (by decide +kernel) s44053x0_2 p44053x0_4 (by decide +kernel))
private theorem g44053 : Mixed 44054 44059 := from_sparse (skip_interval (n:=5) (w:=0x2068201202) (by decide +kernel))
private theorem s44059x0_1 : Sum (candidate 44059) 1 192 (-323) := checked (by decide +kernel)
private theorem s44059x1_2 : Sum (candidate 44059) 193 5 453 := checked (by decide +kernel)
private theorem s44059x0_2 : Sum (candidate 44059) 1 197 130 := join (a:=1) (n:=192) (m:=5) (z:=(-323)) (w:=453) s44059x0_1 s44059x1_2
private theorem p44059x0_1 : Sum (page 44059) 0 32 20914 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44059x1_2 : Sum (page 44059) 32 32 (-16900) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44059x0_2 : Sum (page 44059) 0 64 4014 := join (a:=0) (n:=32) (m:=32) (z:=20914) (w:=(-16900)) p44059x0_1 p44059x1_2
private theorem p44059x2_3 : Sum (page 44059) 64 32 (-21418) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44059x3_4 : Sum (page 44059) 96 16 35202 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44059x2_4 : Sum (page 44059) 64 48 13784 := join (a:=64) (n:=32) (m:=16) (z:=(-21418)) (w:=35202) p44059x2_3 p44059x3_4
private theorem p44059x0_4 : Sum (page 44059) 0 112 17798 := join (a:=0) (n:=64) (m:=48) (z:=4014) (w:=13784) p44059x0_2 p44059x2_4
private theorem r44059 : Mixed 44059 44060 := rect_one (certify (K:=197) (blocks:=112) (s:=130) (t:=17798) (by decide +kernel) s44059x0_2 p44059x0_4 (by decide +kernel))
private theorem g44059 : Mixed 44060 44071 := from_sparse (skip_interval (n:=11) (w:=0x8fe04018080a20458080604) (by decide +kernel))
private theorem s44071x0_1 : Sum (candidate 44071) 1 192 (-256) := checked (by decide +kernel)
private theorem s44071x1_2 : Sum (candidate 44071) 193 5 453 := checked (by decide +kernel)
private theorem s44071x0_2 : Sum (candidate 44071) 1 197 197 := join (a:=1) (n:=192) (m:=5) (z:=(-256)) (w:=453) s44071x0_1 s44071x1_2
private theorem p44071x0_1 : Sum (page 44071) 0 32 20909 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44071x1_2 : Sum (page 44071) 32 32 (-16905) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44071x0_2 : Sum (page 44071) 0 64 4004 := join (a:=0) (n:=32) (m:=32) (z:=20909) (w:=(-16905)) p44071x0_1 p44071x1_2
private theorem p44071x2_3 : Sum (page 44071) 64 32 (-21440) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44071x3_4 : Sum (page 44071) 96 16 35167 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44071x2_4 : Sum (page 44071) 64 48 13727 := join (a:=64) (n:=32) (m:=16) (z:=(-21440)) (w:=35167) p44071x2_3 p44071x3_4
private theorem p44071x0_4 : Sum (page 44071) 0 112 17731 := join (a:=0) (n:=64) (m:=48) (z:=4004) (w:=13727) p44071x0_2 p44071x2_4
private theorem r44071 : Mixed 44071 44072 := rect_one (certify (K:=197) (blocks:=112) (s:=197) (t:=17731) (by decide +kernel) s44071x0_2 p44071x0_4 (by decide +kernel))
private theorem g44071 : Mixed 44072 44087 := from_sparse (skip_interval (n:=15) (w:=0x806040680822100180816040c8081208) (by decide +kernel))
private theorem s44087x0_1 : Sum (candidate 44087) 1 192 (-309) := checked (by decide +kernel)
private theorem s44087x1_2 : Sum (candidate 44087) 193 5 476 := checked (by decide +kernel)
private theorem s44087x0_2 : Sum (candidate 44087) 1 197 167 := join (a:=1) (n:=192) (m:=5) (z:=(-309)) (w:=476) s44087x0_1 s44087x1_2
private theorem p44087x0_1 : Sum (page 44087) 0 32 20910 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44087x1_2 : Sum (page 44087) 32 32 (-16902) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44087x0_2 : Sum (page 44087) 0 64 4008 := join (a:=0) (n:=32) (m:=32) (z:=20910) (w:=(-16902)) p44087x0_1 p44087x1_2
private theorem p44087x2_3 : Sum (page 44087) 64 32 (-21392) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44087x3_4 : Sum (page 44087) 96 16 35145 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44087x2_4 : Sum (page 44087) 64 48 13753 := join (a:=64) (n:=32) (m:=16) (z:=(-21392)) (w:=35145) p44087x2_3 p44087x3_4
private theorem p44087x0_4 : Sum (page 44087) 0 112 17761 := join (a:=0) (n:=64) (m:=48) (z:=4008) (w:=13753) p44087x0_2 p44087x2_4
private theorem r44087 : Mixed 44087 44088 := rect_one (certify (K:=197) (blocks:=112) (s:=167) (t:=17761) (by decide +kernel) s44087x0_2 p44087x0_4 (by decide +kernel))
private theorem g44087 : Mixed 44088 44089 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s44089x0_1 : Sum (candidate 44089) 1 192 (-328) := checked (by decide +kernel)
private theorem s44089x1_2 : Sum (candidate 44089) 193 5 477 := checked (by decide +kernel)
private theorem s44089x0_2 : Sum (candidate 44089) 1 197 149 := join (a:=1) (n:=192) (m:=5) (z:=(-328)) (w:=477) s44089x0_1 s44089x1_2
private theorem p44089x0_1 : Sum (page 44089) 0 32 20932 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44089x1_2 : Sum (page 44089) 32 32 (-16888) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44089x0_2 : Sum (page 44089) 0 64 4044 := join (a:=0) (n:=32) (m:=32) (z:=20932) (w:=(-16888)) p44089x0_1 p44089x1_2
private theorem p44089x2_3 : Sum (page 44089) 64 32 (-21412) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44089x3_4 : Sum (page 44089) 96 16 35147 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44089x2_4 : Sum (page 44089) 64 48 13735 := join (a:=64) (n:=32) (m:=16) (z:=(-21412)) (w:=35147) p44089x2_3 p44089x3_4
private theorem p44089x0_4 : Sum (page 44089) 0 112 17779 := join (a:=0) (n:=64) (m:=48) (z:=4044) (w:=13735) p44089x0_2 p44089x2_4
private theorem r44089 : Mixed 44089 44090 := rect_one (certify (K:=197) (blocks:=112) (s:=149) (t:=17779) (by decide +kernel) s44089x0_2 p44089x0_4 (by decide +kernel))
private theorem g44089 : Mixed 44090 44101 := from_sparse (skip_interval (n:=11) (w:=0x101602019000a02038103602) (by decide +kernel))
private theorem s44101x0_1 : Sum (candidate 44101) 1 192 (-148) := checked (by decide +kernel)
private theorem s44101x1_2 : Sum (candidate 44101) 193 5 472 := checked (by decide +kernel)
private theorem s44101x0_2 : Sum (candidate 44101) 1 197 324 := join (a:=1) (n:=192) (m:=5) (z:=(-148)) (w:=472) s44101x0_1 s44101x1_2
private theorem p44101x0_1 : Sum (page 44101) 0 32 20806 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44101x1_2 : Sum (page 44101) 32 32 (-16862) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44101x0_2 : Sum (page 44101) 0 64 3944 := join (a:=0) (n:=32) (m:=32) (z:=20806) (w:=(-16862)) p44101x0_1 p44101x1_2
private theorem p44101x2_3 : Sum (page 44101) 64 32 (-21436) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44101x3_4 : Sum (page 44101) 96 16 35096 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44101x2_4 : Sum (page 44101) 64 48 13660 := join (a:=64) (n:=32) (m:=16) (z:=(-21436)) (w:=35096) p44101x2_3 p44101x3_4
private theorem p44101x0_4 : Sum (page 44101) 0 112 17604 := join (a:=0) (n:=64) (m:=48) (z:=3944) (w:=13660) p44101x0_2 p44101x2_4
private theorem r44101 : Mixed 44101 44102 := rect_one (certify (K:=197) (blocks:=112) (s:=324) (t:=17604) (by decide +kernel) s44101x0_2 p44101x0_4 (by decide +kernel))
private theorem g44101 : Mixed 44102 44111 := from_sparse (skip_interval (n:=9) (w:=0x2048100e02028200602) (by decide +kernel))
private theorem s44111x0_1 : Sum (candidate 44111) 1 192 (-217) := checked (by decide +kernel)
private theorem s44111x1_2 : Sum (candidate 44111) 193 5 472 := checked (by decide +kernel)
private theorem s44111x0_2 : Sum (candidate 44111) 1 197 255 := join (a:=1) (n:=192) (m:=5) (z:=(-217)) (w:=472) s44111x0_1 s44111x1_2
private theorem p44111x0_1 : Sum (page 44111) 0 32 20848 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44111x1_2 : Sum (page 44111) 32 32 (-16796) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44111x0_2 : Sum (page 44111) 0 64 4052 := join (a:=0) (n:=32) (m:=32) (z:=20848) (w:=(-16796)) p44111x0_1 p44111x1_2
private theorem p44111x2_3 : Sum (page 44111) 64 32 (-21457) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44111x3_4 : Sum (page 44111) 96 16 35078 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44111x2_4 : Sum (page 44111) 64 48 13621 := join (a:=64) (n:=32) (m:=16) (z:=(-21457)) (w:=35078) p44111x2_3 p44111x3_4
private theorem p44111x0_4 : Sum (page 44111) 0 112 17673 := join (a:=0) (n:=64) (m:=48) (z:=4052) (w:=13621) p44111x0_2 p44111x2_4
private theorem r44111 : Mixed 44111 44112 := rect_one (certify (K:=197) (blocks:=112) (s:=255) (t:=17673) (by decide +kernel) s44111x0_2 p44111x0_4 (by decide +kernel))
private theorem g44111 : Mixed 44112 44119 := from_sparse (skip_interval (n:=7) (w:=0x93a04018083e10) (by decide +kernel))
private theorem s44119x0_1 : Sum (candidate 44119) 1 192 (-243) := checked (by decide +kernel)
private theorem s44119x1_2 : Sum (candidate 44119) 193 5 465 := checked (by decide +kernel)
private theorem s44119x0_2 : Sum (candidate 44119) 1 197 222 := join (a:=1) (n:=192) (m:=5) (z:=(-243)) (w:=465) s44119x0_1 s44119x1_2
private theorem p44119x0_1 : Sum (page 44119) 0 32 20855 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44119x1_2 : Sum (page 44119) 32 32 (-16728) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44119x0_2 : Sum (page 44119) 0 64 4127 := join (a:=0) (n:=32) (m:=32) (z:=20855) (w:=(-16728)) p44119x0_1 p44119x1_2
private theorem p44119x2_3 : Sum (page 44119) 64 32 (-21488) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44119x3_4 : Sum (page 44119) 96 16 35067 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44119x2_4 : Sum (page 44119) 64 48 13579 := join (a:=64) (n:=32) (m:=16) (z:=(-21488)) (w:=35067) p44119x2_3 p44119x3_4
private theorem p44119x0_4 : Sum (page 44119) 0 112 17706 := join (a:=0) (n:=64) (m:=48) (z:=4127) (w:=13579) p44119x0_2 p44119x2_4
private theorem r44119 : Mixed 44119 44120 := rect_one (certify (K:=197) (blocks:=112) (s:=222) (t:=17706) (by decide +kernel) s44119x0_2 p44119x0_4 (by decide +kernel))
private theorem g44119 : Mixed 44120 44123 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s44123x0_1 : Sum (candidate 44123) 1 192 (-212) := checked (by decide +kernel)
private theorem s44123x1_2 : Sum (candidate 44123) 193 5 459 := checked (by decide +kernel)
private theorem s44123x0_2 : Sum (candidate 44123) 1 197 247 := join (a:=1) (n:=192) (m:=5) (z:=(-212)) (w:=459) s44123x0_1 s44123x1_2
private theorem p44123x0_1 : Sum (page 44123) 0 32 20891 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44123x1_2 : Sum (page 44123) 32 32 (-16769) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44123x0_2 : Sum (page 44123) 0 64 4122 := join (a:=0) (n:=32) (m:=32) (z:=20891) (w:=(-16769)) p44123x0_1 p44123x1_2
private theorem p44123x2_3 : Sum (page 44123) 64 32 (-21522) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44123x3_4 : Sum (page 44123) 96 16 35081 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44123x2_4 : Sum (page 44123) 64 48 13559 := join (a:=64) (n:=32) (m:=16) (z:=(-21522)) (w:=35081) p44123x2_3 p44123x3_4
private theorem p44123x0_4 : Sum (page 44123) 0 112 17681 := join (a:=0) (n:=64) (m:=48) (z:=4122) (w:=13559) p44123x0_2 p44123x2_4
private theorem r44123 : Mixed 44123 44124 := rect_one (certify (K:=197) (blocks:=112) (s:=247) (t:=17681) (by decide +kernel) s44123x0_2 p44123x0_4 (by decide +kernel))
private theorem g44123 : Mixed 44124 44129 := from_sparse (skip_interval (n:=5) (w:=0x2004808fa04) (by decide +kernel))
private theorem s44129x0_1 : Sum (candidate 44129) 1 192 (-217) := checked (by decide +kernel)
private theorem s44129x1_2 : Sum (candidate 44129) 193 5 462 := checked (by decide +kernel)
private theorem s44129x0_2 : Sum (candidate 44129) 1 197 245 := join (a:=1) (n:=192) (m:=5) (z:=(-217)) (w:=462) s44129x0_1 s44129x1_2
private theorem p44129x0_1 : Sum (page 44129) 0 32 20879 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44129x1_2 : Sum (page 44129) 32 32 (-16793) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44129x0_2 : Sum (page 44129) 0 64 4086 := join (a:=0) (n:=32) (m:=32) (z:=20879) (w:=(-16793)) p44129x0_1 p44129x1_2
private theorem p44129x2_3 : Sum (page 44129) 64 32 (-21493) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44129x3_4 : Sum (page 44129) 96 16 35090 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44129x2_4 : Sum (page 44129) 64 48 13597 := join (a:=64) (n:=32) (m:=16) (z:=(-21493)) (w:=35090) p44129x2_3 p44129x3_4
private theorem p44129x0_4 : Sum (page 44129) 0 112 17683 := join (a:=0) (n:=64) (m:=48) (z:=4086) (w:=13597) p44129x0_2 p44129x2_4
private theorem r44129 : Mixed 44129 44130 := rect_one (certify (K:=197) (blocks:=112) (s:=245) (t:=17683) (by decide +kernel) s44129x0_2 p44129x0_4 (by decide +kernel))
private theorem g44129 : Mixed 44130 44131 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s44131x0_1 : Sum (candidate 44131) 1 192 (-207) := checked (by decide +kernel)
private theorem s44131x1_2 : Sum (candidate 44131) 193 5 459 := checked (by decide +kernel)
private theorem s44131x0_2 : Sum (candidate 44131) 1 197 252 := join (a:=1) (n:=192) (m:=5) (z:=(-207)) (w:=459) s44131x0_1 s44131x1_2
private theorem p44131x0_1 : Sum (page 44131) 0 32 20866 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44131x1_2 : Sum (page 44131) 32 32 (-16772) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44131x0_2 : Sum (page 44131) 0 64 4094 := join (a:=0) (n:=32) (m:=32) (z:=20866) (w:=(-16772)) p44131x0_1 p44131x1_2
private theorem p44131x2_3 : Sum (page 44131) 64 32 (-21506) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44131x3_4 : Sum (page 44131) 96 16 35088 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44131x2_4 : Sum (page 44131) 64 48 13582 := join (a:=64) (n:=32) (m:=16) (z:=(-21506)) (w:=35088) p44131x2_3 p44131x3_4
private theorem p44131x0_4 : Sum (page 44131) 0 112 17676 := join (a:=0) (n:=64) (m:=48) (z:=4094) (w:=13582) p44131x0_2 p44131x2_4
private theorem r44131 : Mixed 44131 44132 := rect_one (certify (K:=197) (blocks:=112) (s:=252) (t:=17676) (by decide +kernel) s44131x0_2 p44131x0_4 (by decide +kernel))
private theorem g44131 : Mixed 44132 44159 := from_sparse (skip_interval (n:=27) (w:=0x8060402808860801808620441808a210058084a04018082608028080604) (by decide +kernel))
private theorem s44159x0_1 : Sum (candidate 44159) 1 192 (-184) := checked (by decide +kernel)
private theorem s44159x1_2 : Sum (candidate 44159) 193 5 460 := checked (by decide +kernel)
private theorem s44159x0_2 : Sum (candidate 44159) 1 197 276 := join (a:=1) (n:=192) (m:=5) (z:=(-184)) (w:=460) s44159x0_1 s44159x1_2
private theorem p44159x0_1 : Sum (page 44159) 0 32 20843 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44159x1_2 : Sum (page 44159) 32 32 (-16787) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44159x0_2 : Sum (page 44159) 0 64 4056 := join (a:=0) (n:=32) (m:=32) (z:=20843) (w:=(-16787)) p44159x0_1 p44159x1_2
private theorem p44159x2_3 : Sum (page 44159) 64 32 (-21490) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44159x3_4 : Sum (page 44159) 96 16 35086 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44159x2_4 : Sum (page 44159) 64 48 13596 := join (a:=64) (n:=32) (m:=16) (z:=(-21490)) (w:=35086) p44159x2_3 p44159x3_4
private theorem p44159x0_4 : Sum (page 44159) 0 112 17652 := join (a:=0) (n:=64) (m:=48) (z:=4056) (w:=13596) p44159x0_2 p44159x2_4
private theorem r44159 : Mixed 44159 44160 := rect_one (certify (K:=197) (blocks:=112) (s:=276) (t:=17652) (by decide +kernel) s44159x0_2 p44159x0_4 (by decide +kernel))
private theorem g44159 : Mixed 44160 44171 := from_sparse (skip_interval (n:=11) (w:=0x806080e8080a04048081a80) (by decide +kernel))
private theorem s44171x0_1 : Sum (candidate 44171) 1 192 (-151) := checked (by decide +kernel)
private theorem s44171x1_2 : Sum (candidate 44171) 193 5 452 := checked (by decide +kernel)
private theorem s44171x0_2 : Sum (candidate 44171) 1 197 301 := join (a:=1) (n:=192) (m:=5) (z:=(-151)) (w:=452) s44171x0_1 s44171x1_2
private theorem p44171x0_1 : Sum (page 44171) 0 32 20783 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44171x1_2 : Sum (page 44171) 32 32 (-16772) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44171x0_2 : Sum (page 44171) 0 64 4011 := join (a:=0) (n:=32) (m:=32) (z:=20783) (w:=(-16772)) p44171x0_1 p44171x1_2
private theorem p44171x2_3 : Sum (page 44171) 64 32 (-21448) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44171x3_4 : Sum (page 44171) 96 16 35064 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44171x2_4 : Sum (page 44171) 64 48 13616 := join (a:=64) (n:=32) (m:=16) (z:=(-21448)) (w:=35064) p44171x2_3 p44171x3_4
private theorem p44171x0_4 : Sum (page 44171) 0 112 17627 := join (a:=0) (n:=64) (m:=48) (z:=4011) (w:=13616) p44171x0_2 p44171x2_4
private theorem r44171 : Mixed 44171 44172 := rect_one (certify (K:=197) (blocks:=112) (s:=301) (t:=17627) (by decide +kernel) s44171x0_2 p44171x0_4 (by decide +kernel))
private theorem g44171 : Mixed 44172 44179 := from_sparse (skip_interval (n:=7) (w:=0x80e10018094604) (by decide +kernel))
private theorem s44179x0_1 : Sum (candidate 44179) 1 192 (-176) := checked (by decide +kernel)
private theorem s44179x1_2 : Sum (candidate 44179) 193 5 438 := checked (by decide +kernel)
private theorem s44179x0_2 : Sum (candidate 44179) 1 197 262 := join (a:=1) (n:=192) (m:=5) (z:=(-176)) (w:=438) s44179x0_1 s44179x1_2
private theorem p44179x0_1 : Sum (page 44179) 0 32 20859 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44179x1_2 : Sum (page 44179) 32 32 (-16845) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44179x0_2 : Sum (page 44179) 0 64 4014 := join (a:=0) (n:=32) (m:=32) (z:=20859) (w:=(-16845)) p44179x0_1 p44179x1_2
private theorem p44179x2_3 : Sum (page 44179) 64 32 (-21443) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44179x3_4 : Sum (page 44179) 96 16 35095 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44179x2_4 : Sum (page 44179) 64 48 13652 := join (a:=64) (n:=32) (m:=16) (z:=(-21443)) (w:=35095) p44179x2_3 p44179x3_4
private theorem p44179x0_4 : Sum (page 44179) 0 112 17666 := join (a:=0) (n:=64) (m:=48) (z:=4014) (w:=13652) p44179x0_2 p44179x2_4
private theorem r44179 : Mixed 44179 44180 := rect_one (certify (K:=197) (blocks:=112) (s:=262) (t:=17666) (by decide +kernel) s44179x0_2 p44179x0_4 (by decide +kernel))
private theorem g44179 : Mixed 44180 44189 := from_sparse (skip_interval (n:=9) (w:=0x4018080a08088081204) (by decide +kernel))
private theorem s44189x0_1 : Sum (candidate 44189) 1 192 (-257) := checked (by decide +kernel)
private theorem s44189x1_2 : Sum (candidate 44189) 193 5 440 := checked (by decide +kernel)
private theorem s44189x0_2 : Sum (candidate 44189) 1 197 183 := join (a:=1) (n:=192) (m:=5) (z:=(-257)) (w:=440) s44189x0_1 s44189x1_2
private theorem p44189x0_1 : Sum (page 44189) 0 32 20837 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44189x1_2 : Sum (page 44189) 32 32 (-16774) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44189x0_2 : Sum (page 44189) 0 64 4063 := join (a:=0) (n:=32) (m:=32) (z:=20837) (w:=(-16774)) p44189x0_1 p44189x1_2
private theorem p44189x2_3 : Sum (page 44189) 64 32 (-21439) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44189x3_4 : Sum (page 44189) 96 16 35121 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44189x2_4 : Sum (page 44189) 64 48 13682 := join (a:=64) (n:=32) (m:=16) (z:=(-21439)) (w:=35121) p44189x2_3 p44189x3_4
private theorem p44189x0_4 : Sum (page 44189) 0 112 17745 := join (a:=0) (n:=64) (m:=48) (z:=4063) (w:=13682) p44189x0_2 p44189x2_4
private theorem r44189 : Mixed 44189 44190 := rect_one (certify (K:=197) (blocks:=112) (s:=183) (t:=17745) (by decide +kernel) s44189x0_2 p44189x0_4 (by decide +kernel))
private theorem g44189 : Mixed 44190 44201 := from_sparse (skip_interval (n:=11) (w:=0x203602608100a02018800e02) (by decide +kernel))
private theorem s44201x0_1 : Sum (candidate 44201) 1 192 (-266) := checked (by decide +kernel)
private theorem s44201x1_2 : Sum (candidate 44201) 193 5 436 := checked (by decide +kernel)
private theorem s44201x0_2 : Sum (candidate 44201) 1 197 170 := join (a:=1) (n:=192) (m:=5) (z:=(-266)) (w:=436) s44201x0_1 s44201x1_2
private theorem p44201x0_1 : Sum (page 44201) 0 32 20902 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44201x1_2 : Sum (page 44201) 32 32 (-16873) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44201x0_2 : Sum (page 44201) 0 64 4029 := join (a:=0) (n:=32) (m:=32) (z:=20902) (w:=(-16873)) p44201x0_1 p44201x1_2
private theorem p44201x2_3 : Sum (page 44201) 64 32 (-21413) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44201x3_4 : Sum (page 44201) 96 16 35142 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44201x2_4 : Sum (page 44201) 64 48 13729 := join (a:=64) (n:=32) (m:=16) (z:=(-21413)) (w:=35142) p44201x2_3 p44201x3_4
private theorem p44201x0_4 : Sum (page 44201) 0 112 17758 := join (a:=0) (n:=64) (m:=48) (z:=4029) (w:=13729) p44201x0_2 p44201x2_4
private theorem r44201 : Mixed 44201 44202 := rect_one (certify (K:=197) (blocks:=112) (s:=170) (t:=17758) (by decide +kernel) s44201x0_2 p44201x0_4 (by decide +kernel))
private theorem g44201 : Mixed 44202 44203 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s44203x0_1 : Sum (candidate 44203) 1 192 (-263) := checked (by decide +kernel)
private theorem s44203x1_2 : Sum (candidate 44203) 193 5 435 := checked (by decide +kernel)
private theorem s44203x0_2 : Sum (candidate 44203) 1 197 172 := join (a:=1) (n:=192) (m:=5) (z:=(-263)) (w:=435) s44203x0_1 s44203x1_2
private theorem p44203x0_1 : Sum (page 44203) 0 32 20841 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44203x1_2 : Sum (page 44203) 32 32 (-16818) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44203x0_2 : Sum (page 44203) 0 64 4023 := join (a:=0) (n:=32) (m:=32) (z:=20841) (w:=(-16818)) p44203x0_1 p44203x1_2
private theorem p44203x2_3 : Sum (page 44203) 64 32 (-21418) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44203x3_4 : Sum (page 44203) 96 16 35151 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44203x2_4 : Sum (page 44203) 64 48 13733 := join (a:=64) (n:=32) (m:=16) (z:=(-21418)) (w:=35151) p44203x2_3 p44203x3_4
private theorem p44203x0_4 : Sum (page 44203) 0 112 17756 := join (a:=0) (n:=64) (m:=48) (z:=4023) (w:=13733) p44203x0_2 p44203x2_4
private theorem r44203 : Mixed 44203 44204 := rect_one (certify (K:=197) (blocks:=112) (s:=172) (t:=17756) (by decide +kernel) s44203x0_2 p44203x0_4 (by decide +kernel))
private theorem g44203 : Mixed 44204 44207 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s44207x0_1 : Sum (candidate 44207) 1 192 (-254) := checked (by decide +kernel)
private theorem s44207x1_2 : Sum (candidate 44207) 193 5 436 := checked (by decide +kernel)
private theorem s44207x0_2 : Sum (candidate 44207) 1 197 182 := join (a:=1) (n:=192) (m:=5) (z:=(-254)) (w:=436) s44207x0_1 s44207x1_2
private theorem p44207x0_1 : Sum (page 44207) 0 32 20810 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44207x1_2 : Sum (page 44207) 32 32 (-16799) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44207x0_2 : Sum (page 44207) 0 64 4011 := join (a:=0) (n:=32) (m:=32) (z:=20810) (w:=(-16799)) p44207x0_1 p44207x1_2
private theorem p44207x2_3 : Sum (page 44207) 64 32 (-21389) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44207x3_4 : Sum (page 44207) 96 16 35124 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44207x2_4 : Sum (page 44207) 64 48 13735 := join (a:=64) (n:=32) (m:=16) (z:=(-21389)) (w:=35124) p44207x2_3 p44207x3_4
private theorem p44207x0_4 : Sum (page 44207) 0 112 17746 := join (a:=0) (n:=64) (m:=48) (z:=4011) (w:=13735) p44207x0_2 p44207x2_4
private theorem r44207 : Mixed 44207 44208 := rect_one (certify (K:=197) (blocks:=112) (s:=182) (t:=17746) (by decide +kernel) s44207x0_2 p44207x0_4 (by decide +kernel))
private theorem g44207 : Mixed 44208 44221 := from_sparse (skip_interval (n:=13) (w:=0x4038081208028081a04018081610) (by decide +kernel))
private theorem s44221x0_1 : Sum (candidate 44221) 1 192 (-219) := checked (by decide +kernel)
private theorem s44221x1_2 : Sum (candidate 44221) 193 5 436 := checked (by decide +kernel)
private theorem s44221x0_2 : Sum (candidate 44221) 1 197 217 := join (a:=1) (n:=192) (m:=5) (z:=(-219)) (w:=436) s44221x0_1 s44221x1_2
private theorem p44221x0_1 : Sum (page 44221) 0 32 20763 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44221x1_2 : Sum (page 44221) 32 32 (-16774) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44221x0_2 : Sum (page 44221) 0 64 3989 := join (a:=0) (n:=32) (m:=32) (z:=20763) (w:=(-16774)) p44221x0_1 p44221x1_2
private theorem p44221x2_3 : Sum (page 44221) 64 32 (-21379) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44221x3_4 : Sum (page 44221) 96 16 35101 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44221x2_4 : Sum (page 44221) 64 48 13722 := join (a:=64) (n:=32) (m:=16) (z:=(-21379)) (w:=35101) p44221x2_3 p44221x3_4
private theorem p44221x0_4 : Sum (page 44221) 0 112 17711 := join (a:=0) (n:=64) (m:=48) (z:=3989) (w:=13722) p44221x0_2 p44221x2_4
private theorem r44221 : Mixed 44221 44222 := rect_one (certify (K:=197) (blocks:=112) (s:=217) (t:=17711) (by decide +kernel) s44221x0_2 p44221x0_4 (by decide +kernel))
private theorem g44221 : Mixed 44222 44249 := from_sparse (skip_interval (n:=27) (w:=0x200602028112e02018401a020f8101202038201602018105e020c9000602) (by decide +kernel))
private theorem s44249x0_1 : Sum (candidate 44249) 1 192 (-329) := checked (by decide +kernel)
private theorem s44249x1_2 : Sum (candidate 44249) 193 5 447 := checked (by decide +kernel)
private theorem s44249x0_2 : Sum (candidate 44249) 1 197 118 := join (a:=1) (n:=192) (m:=5) (z:=(-329)) (w:=447) s44249x0_1 s44249x1_2
private theorem p44249x0_1 : Sum (page 44249) 0 32 20840 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44249x1_2 : Sum (page 44249) 32 32 (-16768) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44249x0_2 : Sum (page 44249) 0 64 4072 := join (a:=0) (n:=32) (m:=32) (z:=20840) (w:=(-16768)) p44249x0_1 p44249x1_2
private theorem p44249x2_3 : Sum (page 44249) 64 32 (-21371) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44249x3_4 : Sum (page 44249) 96 16 35109 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44249x2_4 : Sum (page 44249) 64 48 13738 := join (a:=64) (n:=32) (m:=16) (z:=(-21371)) (w:=35109) p44249x2_3 p44249x3_4
private theorem p44249x0_4 : Sum (page 44249) 0 112 17810 := join (a:=0) (n:=64) (m:=48) (z:=4072) (w:=13738) p44249x0_2 p44249x2_4
private theorem r44249 : Mixed 44249 44250 := rect_one (certify (K:=197) (blocks:=112) (s:=118) (t:=17810) (by decide +kernel) s44249x0_2 p44249x0_4 (by decide +kernel))
private theorem g44249 : Mixed 44250 44257 := from_sparse (skip_interval (n:=7) (w:=0x800a020d8102202) (by decide +kernel))
private theorem s44257x0_1 : Sum (candidate 44257) 1 192 (-317) := checked (by decide +kernel)
private theorem s44257x1_2 : Sum (candidate 44257) 193 5 445 := checked (by decide +kernel)
private theorem s44257x0_2 : Sum (candidate 44257) 1 197 128 := join (a:=1) (n:=192) (m:=5) (z:=(-317)) (w:=445) s44257x0_1 s44257x1_2
private theorem p44257x0_1 : Sum (page 44257) 0 32 20861 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44257x1_2 : Sum (page 44257) 32 32 (-16751) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44257x0_2 : Sum (page 44257) 0 64 4110 := join (a:=0) (n:=32) (m:=32) (z:=20861) (w:=(-16751)) p44257x0_1 p44257x1_2
private theorem p44257x2_3 : Sum (page 44257) 64 32 (-21374) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44257x3_4 : Sum (page 44257) 96 16 35064 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44257x2_4 : Sum (page 44257) 64 48 13690 := join (a:=64) (n:=32) (m:=16) (z:=(-21374)) (w:=35064) p44257x2_3 p44257x3_4
private theorem p44257x0_4 : Sum (page 44257) 0 112 17800 := join (a:=0) (n:=64) (m:=48) (z:=4110) (w:=13690) p44257x0_2 p44257x2_4
private theorem r44257 : Mixed 44257 44258 := rect_one (certify (K:=197) (blocks:=112) (s:=128) (t:=17800) (by decide +kernel) s44257x0_2 p44257x0_4 (by decide +kernel))
private theorem g44257 : Mixed 44258 44263 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s44263x0_1 : Sum (candidate 44263) 1 192 (-289) := checked (by decide +kernel)
private theorem s44263x1_2 : Sum (candidate 44263) 193 4 349 := checked (by decide +kernel)
private theorem s44263x0_2 : Sum (candidate 44263) 1 196 60 := join (a:=1) (n:=192) (m:=4) (z:=(-289)) (w:=349) s44263x0_1 s44263x1_2
private theorem p44263x0_1 : Sum (page 44263) 0 32 20834 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44263x1_2 : Sum (page 44263) 32 32 (-16703) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44263x0_2 : Sum (page 44263) 0 64 4131 := join (a:=0) (n:=32) (m:=32) (z:=20834) (w:=(-16703)) p44263x0_1 p44263x1_2
private theorem p44263x2_3 : Sum (page 44263) 64 32 (-21386) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44263x3_4 : Sum (page 44263) 96 16 35032 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44263x2_4 : Sum (page 44263) 64 48 13646 := join (a:=64) (n:=32) (m:=16) (z:=(-21386)) (w:=35032) p44263x2_3 p44263x3_4
private theorem p44263x0_4 : Sum (page 44263) 0 112 17777 := join (a:=0) (n:=64) (m:=48) (z:=4131) (w:=13646) p44263x0_2 p44263x2_4
private theorem r44263 : Mixed 44263 44264 := rect_one (certify (K:=196) (blocks:=112) (s:=60) (t:=17777) (by decide +kernel) s44263x0_2 p44263x0_4 (by decide +kernel))
private theorem g44263 : Mixed 44264 44267 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s44267x0_1 : Sum (candidate 44267) 1 192 (-275) := checked (by decide +kernel)
private theorem s44267x1_2 : Sum (candidate 44267) 193 4 353 := checked (by decide +kernel)
private theorem s44267x0_2 : Sum (candidate 44267) 1 196 78 := join (a:=1) (n:=192) (m:=4) (z:=(-275)) (w:=353) s44267x0_1 s44267x1_2
private theorem p44267x0_1 : Sum (page 44267) 0 32 20760 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44267x1_2 : Sum (page 44267) 32 32 (-16669) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44267x0_2 : Sum (page 44267) 0 64 4091 := join (a:=0) (n:=32) (m:=32) (z:=20760) (w:=(-16669)) p44267x0_1 p44267x1_2
private theorem p44267x2_3 : Sum (page 44267) 64 32 (-21356) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44267x3_4 : Sum (page 44267) 96 16 35024 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44267x2_4 : Sum (page 44267) 64 48 13668 := join (a:=64) (n:=32) (m:=16) (z:=(-21356)) (w:=35024) p44267x2_3 p44267x3_4
private theorem p44267x0_4 : Sum (page 44267) 0 112 17759 := join (a:=0) (n:=64) (m:=48) (z:=4091) (w:=13668) p44267x0_2 p44267x2_4
private theorem r44267 : Mixed 44267 44268 := rect_one (certify (K:=196) (blocks:=112) (s:=78) (t:=17759) (by decide +kernel) s44267x0_2 p44267x0_4 (by decide +kernel))
private theorem g44267 : Mixed 44268 44269 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s44269x0_1 : Sum (candidate 44269) 1 192 (-235) := checked (by decide +kernel)
private theorem s44269x1_2 : Sum (candidate 44269) 193 4 355 := checked (by decide +kernel)
private theorem s44269x0_2 : Sum (candidate 44269) 1 196 120 := join (a:=1) (n:=192) (m:=4) (z:=(-235)) (w:=355) s44269x0_1 s44269x1_2
private theorem p44269x0_1 : Sum (page 44269) 0 32 20764 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44269x1_2 : Sum (page 44269) 32 32 (-16711) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44269x0_2 : Sum (page 44269) 0 64 4053 := join (a:=0) (n:=32) (m:=32) (z:=20764) (w:=(-16711)) p44269x0_1 p44269x1_2
private theorem p44269x2_3 : Sum (page 44269) 64 32 (-21350) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44269x3_4 : Sum (page 44269) 96 16 35014 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44269x2_4 : Sum (page 44269) 64 48 13664 := join (a:=64) (n:=32) (m:=16) (z:=(-21350)) (w:=35014) p44269x2_3 p44269x3_4
private theorem p44269x0_4 : Sum (page 44269) 0 112 17717 := join (a:=0) (n:=64) (m:=48) (z:=4053) (w:=13664) p44269x0_2 p44269x2_4
private theorem r44269 : Mixed 44269 44270 := rect_one (certify (K:=196) (blocks:=112) (s:=120) (t:=17717) (by decide +kernel) s44269x0_2 p44269x0_4 (by decide +kernel))
private theorem g44269 : Mixed 44270 44273 := from_sparse (skip_interval (n:=3) (w:=0x401202) (by decide +kernel))
private theorem s44273x0_1 : Sum (candidate 44273) 1 192 (-250) := checked (by decide +kernel)
private theorem s44273x1_2 : Sum (candidate 44273) 193 4 361 := checked (by decide +kernel)
private theorem s44273x0_2 : Sum (candidate 44273) 1 196 111 := join (a:=1) (n:=192) (m:=4) (z:=(-250)) (w:=361) s44273x0_1 s44273x1_2
private theorem p44273x0_1 : Sum (page 44273) 0 32 20771 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44273x1_2 : Sum (page 44273) 32 32 (-16693) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44273x0_2 : Sum (page 44273) 0 64 4078 := join (a:=0) (n:=32) (m:=32) (z:=20771) (w:=(-16693)) p44273x0_1 p44273x1_2
private theorem p44273x2_3 : Sum (page 44273) 64 32 (-21360) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44273x3_4 : Sum (page 44273) 96 16 35008 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44273x2_4 : Sum (page 44273) 64 48 13648 := join (a:=64) (n:=32) (m:=16) (z:=(-21360)) (w:=35008) p44273x2_3 p44273x3_4
private theorem p44273x0_4 : Sum (page 44273) 0 112 17726 := join (a:=0) (n:=64) (m:=48) (z:=4078) (w:=13648) p44273x0_2 p44273x2_4
private theorem r44273 : Mixed 44273 44274 := rect_one (certify (K:=196) (blocks:=112) (s:=111) (t:=17726) (by decide +kernel) s44273x0_2 p44273x0_4 (by decide +kernel))
private theorem g44273 : Mixed 44274 44279 := from_sparse (skip_interval (n:=5) (w:=0x2018103202) (by decide +kernel))
private theorem s44279x0_1 : Sum (candidate 44279) 1 192 (-213) := checked (by decide +kernel)
private theorem s44279x1_2 : Sum (candidate 44279) 193 4 370 := checked (by decide +kernel)
private theorem s44279x0_2 : Sum (candidate 44279) 1 196 157 := join (a:=1) (n:=192) (m:=4) (z:=(-213)) (w:=370) s44279x0_1 s44279x1_2
private theorem p44279x0_1 : Sum (page 44279) 0 32 20765 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44279x1_2 : Sum (page 44279) 32 32 (-16772) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44279x0_2 : Sum (page 44279) 0 64 3993 := join (a:=0) (n:=32) (m:=32) (z:=20765) (w:=(-16772)) p44279x0_1 p44279x1_2
private theorem p44279x2_3 : Sum (page 44279) 64 32 (-21322) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44279x3_4 : Sum (page 44279) 96 16 35009 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44279x2_4 : Sum (page 44279) 64 48 13687 := join (a:=64) (n:=32) (m:=16) (z:=(-21322)) (w:=35009) p44279x2_3 p44279x3_4
private theorem p44279x0_4 : Sum (page 44279) 0 112 17680 := join (a:=0) (n:=64) (m:=48) (z:=3993) (w:=13687) p44279x0_2 p44279x2_4
private theorem r44279 : Mixed 44279 44280 := rect_one (certify (K:=196) (blocks:=112) (s:=157) (t:=17680) (by decide +kernel) s44279x0_2 p44279x0_4 (by decide +kernel))
private theorem g44279 : Mixed 44280 44281 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s44281x0_1 : Sum (candidate 44281) 1 192 (-189) := checked (by decide +kernel)
private theorem s44281x1_2 : Sum (candidate 44281) 193 4 370 := checked (by decide +kernel)
private theorem s44281x0_2 : Sum (candidate 44281) 1 196 181 := join (a:=1) (n:=192) (m:=4) (z:=(-189)) (w:=370) s44281x0_1 s44281x1_2
private theorem p44281x0_1 : Sum (page 44281) 0 32 20746 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44281x1_2 : Sum (page 44281) 32 32 (-16769) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44281x0_2 : Sum (page 44281) 0 64 3977 := join (a:=0) (n:=32) (m:=32) (z:=20746) (w:=(-16769)) p44281x0_1 p44281x1_2
private theorem p44281x2_3 : Sum (page 44281) 64 32 (-21334) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44281x3_4 : Sum (page 44281) 96 16 35013 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44281x2_4 : Sum (page 44281) 64 48 13679 := join (a:=64) (n:=32) (m:=16) (z:=(-21334)) (w:=35013) p44281x2_3 p44281x3_4
private theorem p44281x0_4 : Sum (page 44281) 0 112 17656 := join (a:=0) (n:=64) (m:=48) (z:=3977) (w:=13679) p44281x0_2 p44281x2_4
private theorem r44281 : Mixed 44281 44282 := rect_one (certify (K:=196) (blocks:=112) (s:=181) (t:=17656) (by decide +kernel) s44281x0_2 p44281x0_4 (by decide +kernel))
private theorem g44281 : Mixed 44282 44293 := from_sparse (skip_interval (n:=11) (w:=0x101a0204ab48602028100602) (by decide +kernel))
private theorem s44293x0_1 : Sum (candidate 44293) 1 192 (-166) := checked (by decide +kernel)
private theorem s44293x1_2 : Sum (candidate 44293) 193 4 369 := checked (by decide +kernel)
private theorem s44293x0_2 : Sum (candidate 44293) 1 196 203 := join (a:=1) (n:=192) (m:=4) (z:=(-166)) (w:=369) s44293x0_1 s44293x1_2
private theorem p44293x0_1 : Sum (page 44293) 0 32 20796 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44293x1_2 : Sum (page 44293) 32 32 (-16728) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44293x0_2 : Sum (page 44293) 0 64 4068 := join (a:=0) (n:=32) (m:=32) (z:=20796) (w:=(-16728)) p44293x0_1 p44293x1_2
private theorem p44293x2_3 : Sum (page 44293) 64 32 (-21409) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44293x3_4 : Sum (page 44293) 96 16 34975 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44293x2_4 : Sum (page 44293) 64 48 13566 := join (a:=64) (n:=32) (m:=16) (z:=(-21409)) (w:=34975) p44293x2_3 p44293x3_4
private theorem p44293x0_4 : Sum (page 44293) 0 112 17634 := join (a:=0) (n:=64) (m:=48) (z:=4068) (w:=13566) p44293x0_2 p44293x2_4
private theorem r44293 : Mixed 44293 44294 := rect_one (certify (K:=196) (blocks:=112) (s:=203) (t:=17634) (by decide +kernel) s44293x0_2 p44293x0_4 (by decide +kernel))
private theorem g44293 : Mixed 44294 44351 := from_sparse (skip_interval (n:=57) (w:=0x2018107a0202820120205810ca02018400a0215810060230820260204810fe020b8800602038100a020182092021d810a202028400e02018103e02058200602) (by decide +kernel))
private theorem s44351x0_1 : Sum (candidate 44351) 1 192 (-55) := checked (by decide +kernel)
private theorem s44351x1_2 : Sum (candidate 44351) 193 4 374 := checked (by decide +kernel)
private theorem s44351x0_2 : Sum (candidate 44351) 1 196 319 := join (a:=1) (n:=192) (m:=4) (z:=(-55)) (w:=374) s44351x0_1 s44351x1_2
private theorem p44351x0_1 : Sum (page 44351) 0 32 20791 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44351x1_2 : Sum (page 44351) 32 32 (-16795) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44351x0_2 : Sum (page 44351) 0 64 3996 := join (a:=0) (n:=32) (m:=32) (z:=20791) (w:=(-16795)) p44351x0_1 p44351x1_2
private theorem p44351x2_3 : Sum (page 44351) 64 32 (-21403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44351x3_4 : Sum (page 44351) 96 16 34925 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44351x2_4 : Sum (page 44351) 64 48 13522 := join (a:=64) (n:=32) (m:=16) (z:=(-21403)) (w:=34925) p44351x2_3 p44351x3_4
private theorem p44351x0_4 : Sum (page 44351) 0 112 17518 := join (a:=0) (n:=64) (m:=48) (z:=3996) (w:=13522) p44351x0_2 p44351x2_4
private theorem r44351 : Mixed 44351 44352 := rect_one (certify (K:=196) (blocks:=112) (s:=319) (t:=17518) (by decide +kernel) s44351x0_2 p44351x0_4 (by decide +kernel))
private theorem g44351 : Mixed 44352 44357 := from_sparse (skip_interval (n:=5) (w:=0x4018082240) (by decide +kernel))
private theorem s44357x0_1 : Sum (candidate 44357) 1 192 (-60) := checked (by decide +kernel)
private theorem s44357x1_2 : Sum (candidate 44357) 193 4 376 := checked (by decide +kernel)
private theorem s44357x0_2 : Sum (candidate 44357) 1 196 316 := join (a:=1) (n:=192) (m:=4) (z:=(-60)) (w:=376) s44357x0_1 s44357x1_2
private theorem p44357x0_1 : Sum (page 44357) 0 32 20755 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44357x1_2 : Sum (page 44357) 32 32 (-16772) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44357x0_2 : Sum (page 44357) 0 64 3983 := join (a:=0) (n:=32) (m:=32) (z:=20755) (w:=(-16772)) p44357x0_1 p44357x1_2
private theorem p44357x2_3 : Sum (page 44357) 64 32 (-21372) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44357x3_4 : Sum (page 44357) 96 16 34910 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44357x2_4 : Sum (page 44357) 64 48 13538 := join (a:=64) (n:=32) (m:=16) (z:=(-21372)) (w:=34910) p44357x2_3 p44357x3_4
private theorem p44357x0_4 : Sum (page 44357) 0 112 17521 := join (a:=0) (n:=64) (m:=48) (z:=3983) (w:=13538) p44357x0_2 p44357x2_4
private theorem r44357 : Mixed 44357 44358 := rect_one (certify (K:=196) (blocks:=112) (s:=316) (t:=17521) (by decide +kernel) s44357x0_2 p44357x0_4 (by decide +kernel))
private theorem g44357 : Mixed 44358 44371 := from_sparse (skip_interval (n:=13) (w:=0x20684006020281016020d8200e02) (by decide +kernel))
private theorem s44371x0_1 : Sum (candidate 44371) 1 192 (-165) := checked (by decide +kernel)
private theorem s44371x1_2 : Sum (candidate 44371) 193 4 371 := checked (by decide +kernel)
private theorem s44371x0_2 : Sum (candidate 44371) 1 196 206 := join (a:=1) (n:=192) (m:=4) (z:=(-165)) (w:=371) s44371x0_1 s44371x1_2
private theorem p44371x0_1 : Sum (page 44371) 0 32 20754 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44371x1_2 : Sum (page 44371) 32 32 (-16714) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44371x0_2 : Sum (page 44371) 0 64 4040 := join (a:=0) (n:=32) (m:=32) (z:=20754) (w:=(-16714)) p44371x0_1 p44371x1_2
private theorem p44371x2_3 : Sum (page 44371) 64 32 (-21352) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44371x3_4 : Sum (page 44371) 96 16 34943 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44371x2_4 : Sum (page 44371) 64 48 13591 := join (a:=64) (n:=32) (m:=16) (z:=(-21352)) (w:=34943) p44371x2_3 p44371x3_4
private theorem p44371x0_4 : Sum (page 44371) 0 112 17631 := join (a:=0) (n:=64) (m:=48) (z:=4040) (w:=13591) p44371x0_2 p44371x2_4
private theorem r44371 : Mixed 44371 44372 := rect_one (certify (K:=196) (blocks:=112) (s:=206) (t:=17631) (by decide +kernel) s44371x0_2 p44371x0_4 (by decide +kernel))
private theorem g44371 : Mixed 44372 44381 := from_sparse (skip_interval (n:=9) (w:=0x4048098e08238080604) (by decide +kernel))
private theorem s44381x0_1 : Sum (candidate 44381) 1 192 (-201) := checked (by decide +kernel)
private theorem s44381x1_2 : Sum (candidate 44381) 193 4 372 := checked (by decide +kernel)
private theorem s44381x0_2 : Sum (candidate 44381) 1 196 171 := join (a:=1) (n:=192) (m:=4) (z:=(-201)) (w:=372) s44381x0_1 s44381x1_2
private theorem p44381x0_1 : Sum (page 44381) 0 32 20743 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44381x1_2 : Sum (page 44381) 32 32 (-16692) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44381x0_2 : Sum (page 44381) 0 64 4051 := join (a:=0) (n:=32) (m:=32) (z:=20743) (w:=(-16692)) p44381x0_1 p44381x1_2
private theorem p44381x2_3 : Sum (page 44381) 64 32 (-21291) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44381x3_4 : Sum (page 44381) 96 16 34906 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44381x2_4 : Sum (page 44381) 64 48 13615 := join (a:=64) (n:=32) (m:=16) (z:=(-21291)) (w:=34906) p44381x2_3 p44381x3_4
private theorem p44381x0_4 : Sum (page 44381) 0 112 17666 := join (a:=0) (n:=64) (m:=48) (z:=4051) (w:=13615) p44381x0_2 p44381x2_4
private theorem r44381 : Mixed 44381 44382 := rect_one (certify (K:=196) (blocks:=112) (s:=171) (t:=17666) (by decide +kernel) s44381x0_2 p44381x0_4 (by decide +kernel))
private theorem g44381 : Mixed 44382 44383 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s44383x0_1 : Sum (candidate 44383) 1 192 (-210) := checked (by decide +kernel)
private theorem s44383x1_2 : Sum (candidate 44383) 193 4 376 := checked (by decide +kernel)
private theorem s44383x0_2 : Sum (candidate 44383) 1 196 166 := join (a:=1) (n:=192) (m:=4) (z:=(-210)) (w:=376) s44383x0_1 s44383x1_2
private theorem p44383x0_1 : Sum (page 44383) 0 32 20724 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44383x1_2 : Sum (page 44383) 32 32 (-16691) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44383x0_2 : Sum (page 44383) 0 64 4033 := join (a:=0) (n:=32) (m:=32) (z:=20724) (w:=(-16691)) p44383x0_1 p44383x1_2
private theorem p44383x2_3 : Sum (page 44383) 64 32 (-21273) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44383x3_4 : Sum (page 44383) 96 16 34911 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44383x2_4 : Sum (page 44383) 64 48 13638 := join (a:=64) (n:=32) (m:=16) (z:=(-21273)) (w:=34911) p44383x2_3 p44383x3_4
private theorem p44383x0_4 : Sum (page 44383) 0 112 17671 := join (a:=0) (n:=64) (m:=48) (z:=4033) (w:=13638) p44383x0_2 p44383x2_4
private theorem r44383 : Mixed 44383 44384 := rect_one (certify (K:=196) (blocks:=112) (s:=166) (t:=17671) (by decide +kernel) s44383x0_2 p44383x0_4 (by decide +kernel))
private theorem g44383 : Mixed 44384 44389 := from_sparse (skip_interval (n:=5) (w:=0x4038080620) (by decide +kernel))
private theorem s44389x0_1 : Sum (candidate 44389) 1 192 (-253) := checked (by decide +kernel)
private theorem s44389x1_2 : Sum (candidate 44389) 193 4 368 := checked (by decide +kernel)
private theorem s44389x0_2 : Sum (candidate 44389) 1 196 115 := join (a:=1) (n:=192) (m:=4) (z:=(-253)) (w:=368) s44389x0_1 s44389x1_2
private theorem p44389x0_1 : Sum (page 44389) 0 32 20756 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44389x1_2 : Sum (page 44389) 32 32 (-16682) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44389x0_2 : Sum (page 44389) 0 64 4074 := join (a:=0) (n:=32) (m:=32) (z:=20756) (w:=(-16682)) p44389x0_1 p44389x1_2
private theorem p44389x2_3 : Sum (page 44389) 64 32 (-21256) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44389x3_4 : Sum (page 44389) 96 16 34904 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44389x2_4 : Sum (page 44389) 64 48 13648 := join (a:=64) (n:=32) (m:=16) (z:=(-21256)) (w:=34904) p44389x2_3 p44389x3_4
private theorem p44389x0_4 : Sum (page 44389) 0 112 17722 := join (a:=0) (n:=64) (m:=48) (z:=4074) (w:=13648) p44389x0_2 p44389x2_4
private theorem r44389 : Mixed 44389 44390 := rect_one (certify (K:=196) (blocks:=112) (s:=115) (t:=17722) (by decide +kernel) s44389x0_2 p44389x0_4 (by decide +kernel))
private theorem g44389 : Mixed 44390 44417 := from_sparse (skip_interval (n:=27) (w:=0x20036020b810b20201820f202028100602038403a02048100a02338200602) (by decide +kernel))
private theorem s44417x0_1 : Sum (candidate 44417) 1 192 (-179) := checked (by decide +kernel)
private theorem s44417x1_2 : Sum (candidate 44417) 193 4 358 := checked (by decide +kernel)
private theorem s44417x0_2 : Sum (candidate 44417) 1 196 179 := join (a:=1) (n:=192) (m:=4) (z:=(-179)) (w:=358) s44417x0_1 s44417x1_2
private theorem p44417x0_1 : Sum (page 44417) 0 32 20670 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44417x1_2 : Sum (page 44417) 32 32 (-16662) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44417x0_2 : Sum (page 44417) 0 64 4008 := join (a:=0) (n:=32) (m:=32) (z:=20670) (w:=(-16662)) p44417x0_1 p44417x1_2
private theorem p44417x2_3 : Sum (page 44417) 64 32 (-21310) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44417x3_4 : Sum (page 44417) 96 16 34960 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44417x2_4 : Sum (page 44417) 64 48 13650 := join (a:=64) (n:=32) (m:=16) (z:=(-21310)) (w:=34960) p44417x2_3 p44417x3_4
private theorem p44417x0_4 : Sum (page 44417) 0 112 17658 := join (a:=0) (n:=64) (m:=48) (z:=4008) (w:=13650) p44417x0_2 p44417x2_4
private theorem r44417 : Mixed 44417 44418 := rect_one (certify (K:=196) (blocks:=112) (s:=179) (t:=17658) (by decide +kernel) s44417x0_2 p44417x0_4 (by decide +kernel))
private theorem g44417 : Mixed 44418 44449 := from_sparse (skip_interval (n:=31) (w:=0x815202018106202098200602128100a02048413a020381006020c8203e02018105602) (by decide +kernel))
private theorem s44449x0_1 : Sum (candidate 44449) 1 192 (-155) := checked (by decide +kernel)
private theorem s44449x1_2 : Sum (candidate 44449) 193 4 347 := checked (by decide +kernel)
private theorem s44449x0_2 : Sum (candidate 44449) 1 196 192 := join (a:=1) (n:=192) (m:=4) (z:=(-155)) (w:=347) s44449x0_1 s44449x1_2
private theorem p44449x0_1 : Sum (page 44449) 0 32 20733 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44449x1_2 : Sum (page 44449) 32 32 (-16730) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44449x0_2 : Sum (page 44449) 0 64 4003 := join (a:=0) (n:=32) (m:=32) (z:=20733) (w:=(-16730)) p44449x0_1 p44449x1_2
private theorem p44449x2_3 : Sum (page 44449) 64 32 (-21291) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44449x3_4 : Sum (page 44449) 96 16 34933 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44449x2_4 : Sum (page 44449) 64 48 13642 := join (a:=64) (n:=32) (m:=16) (z:=(-21291)) (w:=34933) p44449x2_3 p44449x3_4
private theorem p44449x0_4 : Sum (page 44449) 0 112 17645 := join (a:=0) (n:=64) (m:=48) (z:=4003) (w:=13642) p44449x0_2 p44449x2_4
private theorem r44449 : Mixed 44449 44450 := rect_one (certify (K:=196) (blocks:=112) (s:=192) (t:=17645) (by decide +kernel) s44449x0_2 p44449x0_4 (by decide +kernel))
private theorem g44449 : Mixed 44450 44453 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s44453x0_1 : Sum (candidate 44453) 1 192 (-155) := checked (by decide +kernel)
private theorem s44453x1_2 : Sum (candidate 44453) 193 4 349 := checked (by decide +kernel)
private theorem s44453x0_2 : Sum (candidate 44453) 1 196 194 := join (a:=1) (n:=192) (m:=4) (z:=(-155)) (w:=349) s44453x0_1 s44453x1_2
private theorem p44453x0_1 : Sum (page 44453) 0 32 20762 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44453x1_2 : Sum (page 44453) 32 32 (-16776) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44453x0_2 : Sum (page 44453) 0 64 3986 := join (a:=0) (n:=32) (m:=32) (z:=20762) (w:=(-16776)) p44453x0_1 p44453x1_2
private theorem p44453x2_3 : Sum (page 44453) 64 32 (-21286) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44453x3_4 : Sum (page 44453) 96 16 34943 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44453x2_4 : Sum (page 44453) 64 48 13657 := join (a:=64) (n:=32) (m:=16) (z:=(-21286)) (w:=34943) p44453x2_3 p44453x3_4
private theorem p44453x0_4 : Sum (page 44453) 0 112 17643 := join (a:=0) (n:=64) (m:=48) (z:=3986) (w:=13657) p44453x0_2 p44453x2_4
private theorem r44453 : Mixed 44453 44454 := rect_one (certify (K:=196) (blocks:=112) (s:=194) (t:=17643) (by decide +kernel) s44453x0_2 p44453x0_4 (by decide +kernel))
private theorem g44453 : Mixed 44454 44483 := from_sparse (skip_interval (n:=29) (w:=0x2019002602278100602058200e021e8106a02028400602568102e02018200a02) (by decide +kernel))
private theorem s44483x0_1 : Sum (candidate 44483) 1 192 (-99) := checked (by decide +kernel)
private theorem s44483x1_2 : Sum (candidate 44483) 193 4 356 := checked (by decide +kernel)
private theorem s44483x0_2 : Sum (candidate 44483) 1 196 257 := join (a:=1) (n:=192) (m:=4) (z:=(-99)) (w:=356) s44483x0_1 s44483x1_2
private theorem p44483x0_1 : Sum (page 44483) 0 32 20718 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44483x1_2 : Sum (page 44483) 32 32 (-16675) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44483x0_2 : Sum (page 44483) 0 64 4043 := join (a:=0) (n:=32) (m:=32) (z:=20718) (w:=(-16675)) p44483x0_1 p44483x1_2
private theorem p44483x2_3 : Sum (page 44483) 64 32 (-21317) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44483x3_4 : Sum (page 44483) 96 16 34854 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44483x2_4 : Sum (page 44483) 64 48 13537 := join (a:=64) (n:=32) (m:=16) (z:=(-21317)) (w:=34854) p44483x2_3 p44483x3_4
private theorem p44483x0_4 : Sum (page 44483) 0 112 17580 := join (a:=0) (n:=64) (m:=48) (z:=4043) (w:=13537) p44483x0_2 p44483x2_4
private theorem r44483 : Mixed 44483 44484 := rect_one (certify (K:=196) (blocks:=112) (s:=257) (t:=17580) (by decide +kernel) s44483x0_2 p44483x0_4 (by decide +kernel))
private theorem g44483 : Mixed 44484 44491 := from_sparse (skip_interval (n:=7) (w:=0x82208048080a04) (by decide +kernel))
private theorem h0_1 : Mixed 43969 43970 := r43969
private theorem h1_2 : Mixed 43970 43973 := g43969
private theorem h2_3 : Mixed 43973 43974 := r43973
private theorem h1_3 : Mixed 43970 43974 := mixed_join (b:=43973) h1_2 h2_3
private theorem h0_3 : Mixed 43969 43974 := mixed_join (b:=43970) h0_1 h1_3
private theorem h3_4 : Mixed 43974 43987 := g43973
private theorem h4_5 : Mixed 43987 43988 := r43987
private theorem h5_6 : Mixed 43988 43991 := g43987
private theorem h4_6 : Mixed 43987 43991 := mixed_join (b:=43988) h4_5 h5_6
private theorem h3_6 : Mixed 43974 43991 := mixed_join (b:=43987) h3_4 h4_6
private theorem h0_6 : Mixed 43969 43991 := mixed_join (b:=43974) h0_3 h3_6
private theorem h6_7 : Mixed 43991 43992 := r43991
private theorem h7_8 : Mixed 43992 43997 := g43991
private theorem h8_9 : Mixed 43997 43998 := r43997
private theorem h7_9 : Mixed 43992 43998 := mixed_join (b:=43997) h7_8 h8_9
private theorem h6_9 : Mixed 43991 43998 := mixed_join (b:=43992) h6_7 h7_9
private theorem h9_10 : Mixed 43998 44017 := g43997
private theorem h10_11 : Mixed 44017 44018 := r44017
private theorem h11_12 : Mixed 44018 44021 := g44017
private theorem h10_12 : Mixed 44017 44021 := mixed_join (b:=44018) h10_11 h11_12
private theorem h9_12 : Mixed 43998 44021 := mixed_join (b:=44017) h9_10 h10_12
private theorem h6_12 : Mixed 43991 44021 := mixed_join (b:=43998) h6_9 h9_12
private theorem h0_12 : Mixed 43969 44021 := mixed_join (b:=43991) h0_6 h6_12
private theorem h12_13 : Mixed 44021 44022 := r44021
private theorem h13_14 : Mixed 44022 44027 := g44021
private theorem h14_15 : Mixed 44027 44028 := r44027
private theorem h13_15 : Mixed 44022 44028 := mixed_join (b:=44027) h13_14 h14_15
private theorem h12_15 : Mixed 44021 44028 := mixed_join (b:=44022) h12_13 h13_15
private theorem h15_16 : Mixed 44028 44029 := g44027
private theorem h16_17 : Mixed 44029 44030 := r44029
private theorem h17_18 : Mixed 44030 44041 := g44029
private theorem h16_18 : Mixed 44029 44041 := mixed_join (b:=44030) h16_17 h17_18
private theorem h15_18 : Mixed 44028 44041 := mixed_join (b:=44029) h15_16 h16_18
private theorem h12_18 : Mixed 44021 44041 := mixed_join (b:=44028) h12_15 h15_18
private theorem h18_19 : Mixed 44041 44042 := r44041
private theorem h19_20 : Mixed 44042 44053 := g44041
private theorem h20_21 : Mixed 44053 44054 := r44053
private theorem h19_21 : Mixed 44042 44054 := mixed_join (b:=44053) h19_20 h20_21
private theorem h18_21 : Mixed 44041 44054 := mixed_join (b:=44042) h18_19 h19_21
private theorem h21_22 : Mixed 44054 44059 := g44053
private theorem h22_23 : Mixed 44059 44060 := r44059
private theorem h23_24 : Mixed 44060 44071 := g44059
private theorem h22_24 : Mixed 44059 44071 := mixed_join (b:=44060) h22_23 h23_24
private theorem h21_24 : Mixed 44054 44071 := mixed_join (b:=44059) h21_22 h22_24
private theorem h18_24 : Mixed 44041 44071 := mixed_join (b:=44054) h18_21 h21_24
private theorem h12_24 : Mixed 44021 44071 := mixed_join (b:=44041) h12_18 h18_24
private theorem h0_24 : Mixed 43969 44071 := mixed_join (b:=44021) h0_12 h12_24
private theorem h24_25 : Mixed 44071 44072 := r44071
private theorem h25_26 : Mixed 44072 44087 := g44071
private theorem h26_27 : Mixed 44087 44088 := r44087
private theorem h25_27 : Mixed 44072 44088 := mixed_join (b:=44087) h25_26 h26_27
private theorem h24_27 : Mixed 44071 44088 := mixed_join (b:=44072) h24_25 h25_27
private theorem h27_28 : Mixed 44088 44089 := g44087
private theorem h28_29 : Mixed 44089 44090 := r44089
private theorem h29_30 : Mixed 44090 44101 := g44089
private theorem h28_30 : Mixed 44089 44101 := mixed_join (b:=44090) h28_29 h29_30
private theorem h27_30 : Mixed 44088 44101 := mixed_join (b:=44089) h27_28 h28_30
private theorem h24_30 : Mixed 44071 44101 := mixed_join (b:=44088) h24_27 h27_30
private theorem h30_31 : Mixed 44101 44102 := r44101
private theorem h31_32 : Mixed 44102 44111 := g44101
private theorem h32_33 : Mixed 44111 44112 := r44111
private theorem h31_33 : Mixed 44102 44112 := mixed_join (b:=44111) h31_32 h32_33
private theorem h30_33 : Mixed 44101 44112 := mixed_join (b:=44102) h30_31 h31_33
private theorem h33_34 : Mixed 44112 44119 := g44111
private theorem h34_35 : Mixed 44119 44120 := r44119
private theorem h35_36 : Mixed 44120 44123 := g44119
private theorem h34_36 : Mixed 44119 44123 := mixed_join (b:=44120) h34_35 h35_36
private theorem h33_36 : Mixed 44112 44123 := mixed_join (b:=44119) h33_34 h34_36
private theorem h30_36 : Mixed 44101 44123 := mixed_join (b:=44112) h30_33 h33_36
private theorem h24_36 : Mixed 44071 44123 := mixed_join (b:=44101) h24_30 h30_36
private theorem h36_37 : Mixed 44123 44124 := r44123
private theorem h37_38 : Mixed 44124 44129 := g44123
private theorem h38_39 : Mixed 44129 44130 := r44129
private theorem h37_39 : Mixed 44124 44130 := mixed_join (b:=44129) h37_38 h38_39
private theorem h36_39 : Mixed 44123 44130 := mixed_join (b:=44124) h36_37 h37_39
private theorem h39_40 : Mixed 44130 44131 := g44129
private theorem h40_41 : Mixed 44131 44132 := r44131
private theorem h41_42 : Mixed 44132 44159 := g44131
private theorem h40_42 : Mixed 44131 44159 := mixed_join (b:=44132) h40_41 h41_42
private theorem h39_42 : Mixed 44130 44159 := mixed_join (b:=44131) h39_40 h40_42
private theorem h36_42 : Mixed 44123 44159 := mixed_join (b:=44130) h36_39 h39_42
private theorem h42_43 : Mixed 44159 44160 := r44159
private theorem h43_44 : Mixed 44160 44171 := g44159
private theorem h44_45 : Mixed 44171 44172 := r44171
private theorem h43_45 : Mixed 44160 44172 := mixed_join (b:=44171) h43_44 h44_45
private theorem h42_45 : Mixed 44159 44172 := mixed_join (b:=44160) h42_43 h43_45
private theorem h45_46 : Mixed 44172 44179 := g44171
private theorem h46_47 : Mixed 44179 44180 := r44179
private theorem h47_48 : Mixed 44180 44189 := g44179
private theorem h46_48 : Mixed 44179 44189 := mixed_join (b:=44180) h46_47 h47_48
private theorem h45_48 : Mixed 44172 44189 := mixed_join (b:=44179) h45_46 h46_48
private theorem h42_48 : Mixed 44159 44189 := mixed_join (b:=44172) h42_45 h45_48
private theorem h36_48 : Mixed 44123 44189 := mixed_join (b:=44159) h36_42 h42_48
private theorem h24_48 : Mixed 44071 44189 := mixed_join (b:=44123) h24_36 h36_48
private theorem h0_48 : Mixed 43969 44189 := mixed_join (b:=44071) h0_24 h24_48
private theorem h48_49 : Mixed 44189 44190 := r44189
private theorem h49_50 : Mixed 44190 44201 := g44189
private theorem h50_51 : Mixed 44201 44202 := r44201
private theorem h49_51 : Mixed 44190 44202 := mixed_join (b:=44201) h49_50 h50_51
private theorem h48_51 : Mixed 44189 44202 := mixed_join (b:=44190) h48_49 h49_51
private theorem h51_52 : Mixed 44202 44203 := g44201
private theorem h52_53 : Mixed 44203 44204 := r44203
private theorem h53_54 : Mixed 44204 44207 := g44203
private theorem h52_54 : Mixed 44203 44207 := mixed_join (b:=44204) h52_53 h53_54
private theorem h51_54 : Mixed 44202 44207 := mixed_join (b:=44203) h51_52 h52_54
private theorem h48_54 : Mixed 44189 44207 := mixed_join (b:=44202) h48_51 h51_54
private theorem h54_55 : Mixed 44207 44208 := r44207
private theorem h55_56 : Mixed 44208 44221 := g44207
private theorem h56_57 : Mixed 44221 44222 := r44221
private theorem h55_57 : Mixed 44208 44222 := mixed_join (b:=44221) h55_56 h56_57
private theorem h54_57 : Mixed 44207 44222 := mixed_join (b:=44208) h54_55 h55_57
private theorem h57_58 : Mixed 44222 44249 := g44221
private theorem h58_59 : Mixed 44249 44250 := r44249
private theorem h59_60 : Mixed 44250 44257 := g44249
private theorem h58_60 : Mixed 44249 44257 := mixed_join (b:=44250) h58_59 h59_60
private theorem h57_60 : Mixed 44222 44257 := mixed_join (b:=44249) h57_58 h58_60
private theorem h54_60 : Mixed 44207 44257 := mixed_join (b:=44222) h54_57 h57_60
private theorem h48_60 : Mixed 44189 44257 := mixed_join (b:=44207) h48_54 h54_60
private theorem h60_61 : Mixed 44257 44258 := r44257
private theorem h61_62 : Mixed 44258 44263 := g44257
private theorem h62_63 : Mixed 44263 44264 := r44263
private theorem h61_63 : Mixed 44258 44264 := mixed_join (b:=44263) h61_62 h62_63
private theorem h60_63 : Mixed 44257 44264 := mixed_join (b:=44258) h60_61 h61_63
private theorem h63_64 : Mixed 44264 44267 := g44263
private theorem h64_65 : Mixed 44267 44268 := r44267
private theorem h65_66 : Mixed 44268 44269 := g44267
private theorem h64_66 : Mixed 44267 44269 := mixed_join (b:=44268) h64_65 h65_66
private theorem h63_66 : Mixed 44264 44269 := mixed_join (b:=44267) h63_64 h64_66
private theorem h60_66 : Mixed 44257 44269 := mixed_join (b:=44264) h60_63 h63_66
private theorem h66_67 : Mixed 44269 44270 := r44269
private theorem h67_68 : Mixed 44270 44273 := g44269
private theorem h68_69 : Mixed 44273 44274 := r44273
private theorem h67_69 : Mixed 44270 44274 := mixed_join (b:=44273) h67_68 h68_69
private theorem h66_69 : Mixed 44269 44274 := mixed_join (b:=44270) h66_67 h67_69
private theorem h69_70 : Mixed 44274 44279 := g44273
private theorem h70_71 : Mixed 44279 44280 := r44279
private theorem h71_72 : Mixed 44280 44281 := g44279
private theorem h70_72 : Mixed 44279 44281 := mixed_join (b:=44280) h70_71 h71_72
private theorem h69_72 : Mixed 44274 44281 := mixed_join (b:=44279) h69_70 h70_72
private theorem h66_72 : Mixed 44269 44281 := mixed_join (b:=44274) h66_69 h69_72
private theorem h60_72 : Mixed 44257 44281 := mixed_join (b:=44269) h60_66 h66_72
private theorem h48_72 : Mixed 44189 44281 := mixed_join (b:=44257) h48_60 h60_72
private theorem h72_73 : Mixed 44281 44282 := r44281
private theorem h73_74 : Mixed 44282 44293 := g44281
private theorem h74_75 : Mixed 44293 44294 := r44293
private theorem h73_75 : Mixed 44282 44294 := mixed_join (b:=44293) h73_74 h74_75
private theorem h72_75 : Mixed 44281 44294 := mixed_join (b:=44282) h72_73 h73_75
private theorem h75_76 : Mixed 44294 44351 := g44293
private theorem h76_77 : Mixed 44351 44352 := r44351
private theorem h77_78 : Mixed 44352 44357 := g44351
private theorem h76_78 : Mixed 44351 44357 := mixed_join (b:=44352) h76_77 h77_78
private theorem h75_78 : Mixed 44294 44357 := mixed_join (b:=44351) h75_76 h76_78
private theorem h72_78 : Mixed 44281 44357 := mixed_join (b:=44294) h72_75 h75_78
private theorem h78_79 : Mixed 44357 44358 := r44357
private theorem h79_80 : Mixed 44358 44371 := g44357
private theorem h80_81 : Mixed 44371 44372 := r44371
private theorem h79_81 : Mixed 44358 44372 := mixed_join (b:=44371) h79_80 h80_81
private theorem h78_81 : Mixed 44357 44372 := mixed_join (b:=44358) h78_79 h79_81
private theorem h81_82 : Mixed 44372 44381 := g44371
private theorem h82_83 : Mixed 44381 44382 := r44381
private theorem h83_84 : Mixed 44382 44383 := g44381
private theorem h82_84 : Mixed 44381 44383 := mixed_join (b:=44382) h82_83 h83_84
private theorem h81_84 : Mixed 44372 44383 := mixed_join (b:=44381) h81_82 h82_84
private theorem h78_84 : Mixed 44357 44383 := mixed_join (b:=44372) h78_81 h81_84
private theorem h72_84 : Mixed 44281 44383 := mixed_join (b:=44357) h72_78 h78_84
private theorem h84_85 : Mixed 44383 44384 := r44383
private theorem h85_86 : Mixed 44384 44389 := g44383
private theorem h86_87 : Mixed 44389 44390 := r44389
private theorem h85_87 : Mixed 44384 44390 := mixed_join (b:=44389) h85_86 h86_87
private theorem h84_87 : Mixed 44383 44390 := mixed_join (b:=44384) h84_85 h85_87
private theorem h87_88 : Mixed 44390 44417 := g44389
private theorem h88_89 : Mixed 44417 44418 := r44417
private theorem h89_90 : Mixed 44418 44449 := g44417
private theorem h88_90 : Mixed 44417 44449 := mixed_join (b:=44418) h88_89 h89_90
private theorem h87_90 : Mixed 44390 44449 := mixed_join (b:=44417) h87_88 h88_90
private theorem h84_90 : Mixed 44383 44449 := mixed_join (b:=44390) h84_87 h87_90
private theorem h90_91 : Mixed 44449 44450 := r44449
private theorem h91_92 : Mixed 44450 44453 := g44449
private theorem h92_93 : Mixed 44453 44454 := r44453
private theorem h91_93 : Mixed 44450 44454 := mixed_join (b:=44453) h91_92 h92_93
private theorem h90_93 : Mixed 44449 44454 := mixed_join (b:=44450) h90_91 h91_93
private theorem h93_94 : Mixed 44454 44483 := g44453
private theorem h94_95 : Mixed 44483 44484 := r44483
private theorem h95_96 : Mixed 44484 44491 := g44483
private theorem h94_96 : Mixed 44483 44491 := mixed_join (b:=44484) h94_95 h95_96
private theorem h93_96 : Mixed 44454 44491 := mixed_join (b:=44483) h93_94 h94_96
private theorem h90_96 : Mixed 44449 44491 := mixed_join (b:=44454) h90_93 h93_96
private theorem h84_96 : Mixed 44383 44491 := mixed_join (b:=44449) h84_90 h90_96
private theorem h72_96 : Mixed 44281 44491 := mixed_join (b:=44383) h72_84 h84_96
private theorem h48_96 : Mixed 44189 44491 := mixed_join (b:=44281) h48_72 h72_96
private theorem h0_96 : Mixed 43969 44491 := mixed_join (b:=44189) h0_48 h48_96
public theorem rows : Mixed 43969 44491 := h0_96
end ButheNumeric.Rect.RectGroup097
