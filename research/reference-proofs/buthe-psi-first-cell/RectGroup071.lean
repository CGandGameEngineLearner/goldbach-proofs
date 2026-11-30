module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup071
private theorem s30931x0_1 : Sum (candidate 30931) 1 192 708 := checked (by decide +kernel)
private theorem s30931x1_2 : Sum (candidate 30931) 193 43 (-2318) := checked (by decide +kernel)
private theorem s30931x0_2 : Sum (candidate 30931) 1 235 (-1610) := join (a:=1) (n:=192) (m:=43) (z:=708) (w:=(-2318)) s30931x0_1 s30931x1_2
private theorem p30931x0_1 : Sum (page 30931) 0 32 29751 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30931x1_2 : Sum (page 30931) 32 32 (-23993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30931x0_2 : Sum (page 30931) 0 64 5758 := join (a:=0) (n:=32) (m:=32) (z:=29751) (w:=(-23993)) p30931x0_1 p30931x1_2
private theorem p30931x2_3 : Sum (page 30931) 64 32 (-30573) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30931x3_4 : Sum (page 30931) 96 32 21708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30931x4_5 : Sum (page 30931) 128 6 (-10322) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30931x3_5 : Sum (page 30931) 96 38 11386 := join (a:=96) (n:=32) (m:=6) (z:=21708) (w:=(-10322)) p30931x3_4 p30931x4_5
private theorem p30931x2_5 : Sum (page 30931) 64 70 (-19187) := join (a:=64) (n:=32) (m:=38) (z:=(-30573)) (w:=11386) p30931x2_3 p30931x3_5
private theorem p30931x0_5 : Sum (page 30931) 0 134 (-13429) := join (a:=0) (n:=64) (m:=70) (z:=5758) (w:=(-19187)) p30931x0_2 p30931x2_5
private theorem r30931 : Mixed 30931 30932 := rect_one (certify (K:=235) (blocks:=134) (s:=(-1610)) (t:=(-13429)) (by decide +kernel) s30931x0_2 p30931x0_5 (by decide +kernel))
private theorem g30931 : Mixed 30932 30937 := from_sparse (skip_interval (n:=5) (w:=0x8028081204) (by decide +kernel))
private theorem s30937x0_1 : Sum (candidate 30937) 1 192 719 := checked (by decide +kernel)
private theorem s30937x1_2 : Sum (candidate 30937) 193 43 (-2378) := checked (by decide +kernel)
private theorem s30937x0_2 : Sum (candidate 30937) 1 235 (-1659) := join (a:=1) (n:=192) (m:=43) (z:=719) (w:=(-2378)) s30937x0_1 s30937x1_2
private theorem p30937x0_1 : Sum (page 30937) 0 32 29758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30937x1_2 : Sum (page 30937) 32 32 (-24011) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30937x0_2 : Sum (page 30937) 0 64 5747 := join (a:=0) (n:=32) (m:=32) (z:=29758) (w:=(-24011)) p30937x0_1 p30937x1_2
private theorem p30937x2_3 : Sum (page 30937) 64 32 (-30552) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30937x3_4 : Sum (page 30937) 96 32 21733 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30937x4_5 : Sum (page 30937) 128 6 (-10308) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30937x3_5 : Sum (page 30937) 96 38 11425 := join (a:=96) (n:=32) (m:=6) (z:=21733) (w:=(-10308)) p30937x3_4 p30937x4_5
private theorem p30937x2_5 : Sum (page 30937) 64 70 (-19127) := join (a:=64) (n:=32) (m:=38) (z:=(-30552)) (w:=11425) p30937x2_3 p30937x3_5
private theorem p30937x0_5 : Sum (page 30937) 0 134 (-13380) := join (a:=0) (n:=64) (m:=70) (z:=5747) (w:=(-19127)) p30937x0_2 p30937x2_5
private theorem r30937 : Mixed 30937 30938 := rect_one (certify (K:=235) (blocks:=134) (s:=(-1659)) (t:=(-13380)) (by decide +kernel) s30937x0_2 p30937x0_5 (by decide +kernel))
private theorem g30937 : Mixed 30938 30941 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s30941x0_1 : Sum (candidate 30941) 1 192 738 := checked (by decide +kernel)
private theorem s30941x1_2 : Sum (candidate 30941) 193 43 (-2405) := checked (by decide +kernel)
private theorem s30941x0_2 : Sum (candidate 30941) 1 235 (-1667) := join (a:=1) (n:=192) (m:=43) (z:=738) (w:=(-2405)) s30941x0_1 s30941x1_2
private theorem p30941x0_1 : Sum (page 30941) 0 32 29775 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30941x1_2 : Sum (page 30941) 32 32 (-24029) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30941x0_2 : Sum (page 30941) 0 64 5746 := join (a:=0) (n:=32) (m:=32) (z:=29775) (w:=(-24029)) p30941x0_1 p30941x1_2
private theorem p30941x2_3 : Sum (page 30941) 64 32 (-30547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30941x3_4 : Sum (page 30941) 96 32 21738 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30941x4_5 : Sum (page 30941) 128 6 (-10309) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30941x3_5 : Sum (page 30941) 96 38 11429 := join (a:=96) (n:=32) (m:=6) (z:=21738) (w:=(-10309)) p30941x3_4 p30941x4_5
private theorem p30941x2_5 : Sum (page 30941) 64 70 (-19118) := join (a:=64) (n:=32) (m:=38) (z:=(-30547)) (w:=11429) p30941x2_3 p30941x3_5
private theorem p30941x0_5 : Sum (page 30941) 0 134 (-13372) := join (a:=0) (n:=64) (m:=70) (z:=5746) (w:=(-19118)) p30941x0_2 p30941x2_5
private theorem r30941 : Mixed 30941 30942 := rect_one (certify (K:=235) (blocks:=134) (s:=(-1667)) (t:=(-13372)) (by decide +kernel) s30941x0_2 p30941x0_5 (by decide +kernel))
private theorem g30941 : Mixed 30942 30949 := from_sparse (skip_interval (n:=7) (w:=0x100e02018801602) (by decide +kernel))
private theorem s30949x0_1 : Sum (candidate 30949) 1 192 692 := checked (by decide +kernel)
private theorem s30949x1_2 : Sum (candidate 30949) 193 43 (-2371) := checked (by decide +kernel)
private theorem s30949x0_2 : Sum (candidate 30949) 1 235 (-1679) := join (a:=1) (n:=192) (m:=43) (z:=692) (w:=(-2371)) s30949x0_1 s30949x1_2
private theorem p30949x0_1 : Sum (page 30949) 0 32 29781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30949x1_2 : Sum (page 30949) 32 32 (-23965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30949x0_2 : Sum (page 30949) 0 64 5816 := join (a:=0) (n:=32) (m:=32) (z:=29781) (w:=(-23965)) p30949x0_1 p30949x1_2
private theorem p30949x2_3 : Sum (page 30949) 64 32 (-30620) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30949x3_4 : Sum (page 30949) 96 32 21749 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30949x4_5 : Sum (page 30949) 128 6 (-10305) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30949x3_5 : Sum (page 30949) 96 38 11444 := join (a:=96) (n:=32) (m:=6) (z:=21749) (w:=(-10305)) p30949x3_4 p30949x4_5
private theorem p30949x2_5 : Sum (page 30949) 64 70 (-19176) := join (a:=64) (n:=32) (m:=38) (z:=(-30620)) (w:=11444) p30949x2_3 p30949x3_5
private theorem p30949x0_5 : Sum (page 30949) 0 134 (-13360) := join (a:=0) (n:=64) (m:=70) (z:=5816) (w:=(-19176)) p30949x0_2 p30949x2_5
private theorem r30949 : Mixed 30949 30950 := rect_one (certify (K:=235) (blocks:=134) (s:=(-1679)) (t:=(-13360)) (by decide +kernel) s30949x0_2 p30949x0_5 (by decide +kernel))
private theorem g30949 : Mixed 30950 30971 := from_sparse (skip_interval (n:=21) (w:=0x20d8215a0202810060203840a602018100a02068201202) (by decide +kernel))
private theorem s30971x0_1 : Sum (candidate 30971) 1 192 715 := checked (by decide +kernel)
private theorem s30971x1_2 : Sum (candidate 30971) 193 43 (-2357) := checked (by decide +kernel)
private theorem s30971x0_2 : Sum (candidate 30971) 1 235 (-1642) := join (a:=1) (n:=192) (m:=43) (z:=715) (w:=(-2357)) s30971x0_1 s30971x1_2
private theorem p30971x0_1 : Sum (page 30971) 0 32 29717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30971x1_2 : Sum (page 30971) 32 32 (-23994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30971x0_2 : Sum (page 30971) 0 64 5723 := join (a:=0) (n:=32) (m:=32) (z:=29717) (w:=(-23994)) p30971x0_1 p30971x1_2
private theorem p30971x2_3 : Sum (page 30971) 64 32 (-30586) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30971x3_4 : Sum (page 30971) 96 32 21757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30971x4_5 : Sum (page 30971) 128 6 (-10291) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30971x3_5 : Sum (page 30971) 96 38 11466 := join (a:=96) (n:=32) (m:=6) (z:=21757) (w:=(-10291)) p30971x3_4 p30971x4_5
private theorem p30971x2_5 : Sum (page 30971) 64 70 (-19120) := join (a:=64) (n:=32) (m:=38) (z:=(-30586)) (w:=11466) p30971x2_3 p30971x3_5
private theorem p30971x0_5 : Sum (page 30971) 0 134 (-13397) := join (a:=0) (n:=64) (m:=70) (z:=5723) (w:=(-19120)) p30971x0_2 p30971x2_5
private theorem r30971 : Mixed 30971 30972 := rect_one (certify (K:=235) (blocks:=134) (s:=(-1642)) (t:=(-13397)) (by decide +kernel) s30971x0_2 p30971x0_5 (by decide +kernel))
private theorem g30971 : Mixed 30972 30977 := from_sparse (skip_interval (n:=5) (w:=0x79018085e04) (by decide +kernel))
private theorem s30977x0_1 : Sum (candidate 30977) 1 192 758 := checked (by decide +kernel)
private theorem s30977x1_2 : Sum (candidate 30977) 193 43 (-2355) := checked (by decide +kernel)
private theorem s30977x0_2 : Sum (candidate 30977) 1 235 (-1597) := join (a:=1) (n:=192) (m:=43) (z:=758) (w:=(-2355)) s30977x0_1 s30977x1_2
private theorem p30977x0_1 : Sum (page 30977) 0 32 29745 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30977x1_2 : Sum (page 30977) 32 32 (-24021) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30977x0_2 : Sum (page 30977) 0 64 5724 := join (a:=0) (n:=32) (m:=32) (z:=29745) (w:=(-24021)) p30977x0_1 p30977x1_2
private theorem p30977x2_3 : Sum (page 30977) 64 32 (-30612) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30977x3_4 : Sum (page 30977) 96 32 21724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30977x4_5 : Sum (page 30977) 128 6 (-10278) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30977x3_5 : Sum (page 30977) 96 38 11446 := join (a:=96) (n:=32) (m:=6) (z:=21724) (w:=(-10278)) p30977x3_4 p30977x4_5
private theorem p30977x2_5 : Sum (page 30977) 64 70 (-19166) := join (a:=64) (n:=32) (m:=38) (z:=(-30612)) (w:=11446) p30977x2_3 p30977x3_5
private theorem p30977x0_5 : Sum (page 30977) 0 134 (-13442) := join (a:=0) (n:=64) (m:=70) (z:=5724) (w:=(-19166)) p30977x0_2 p30977x2_5
private theorem r30977 : Mixed 30977 30978 := rect_one (certify (K:=235) (blocks:=134) (s:=(-1597)) (t:=(-13442)) (by decide +kernel) s30977x0_2 p30977x0_5 (by decide +kernel))
private theorem g30977 : Mixed 30978 30983 := from_sparse (skip_interval (n:=5) (w:=0x2018101a02) (by decide +kernel))
private theorem s30983x0_1 : Sum (candidate 30983) 1 192 691 := checked (by decide +kernel)
private theorem s30983x1_2 : Sum (candidate 30983) 193 43 (-2321) := checked (by decide +kernel)
private theorem s30983x0_2 : Sum (candidate 30983) 1 235 (-1630) := join (a:=1) (n:=192) (m:=43) (z:=691) (w:=(-2321)) s30983x0_1 s30983x1_2
private theorem p30983x0_1 : Sum (page 30983) 0 32 29701 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30983x1_2 : Sum (page 30983) 32 32 (-23990) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30983x0_2 : Sum (page 30983) 0 64 5711 := join (a:=0) (n:=32) (m:=32) (z:=29701) (w:=(-23990)) p30983x0_1 p30983x1_2
private theorem p30983x2_3 : Sum (page 30983) 64 32 (-30567) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30983x3_4 : Sum (page 30983) 96 32 21729 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30983x4_5 : Sum (page 30983) 128 6 (-10282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30983x3_5 : Sum (page 30983) 96 38 11447 := join (a:=96) (n:=32) (m:=6) (z:=21729) (w:=(-10282)) p30983x3_4 p30983x4_5
private theorem p30983x2_5 : Sum (page 30983) 64 70 (-19120) := join (a:=64) (n:=32) (m:=38) (z:=(-30567)) (w:=11447) p30983x2_3 p30983x3_5
private theorem p30983x0_5 : Sum (page 30983) 0 134 (-13409) := join (a:=0) (n:=64) (m:=70) (z:=5711) (w:=(-19120)) p30983x0_2 p30983x2_5
private theorem r30983 : Mixed 30983 30984 := rect_one (certify (K:=235) (blocks:=134) (s:=(-1630)) (t:=(-13409)) (by decide +kernel) s30983x0_2 p30983x0_5 (by decide +kernel))
private theorem g30983 : Mixed 30984 31013 := from_sparse (skip_interval (n:=29) (w:=0x4018081620328081204038083a08018091604028080610088080e04048080a08) (by decide +kernel))
private theorem s31013x0_1 : Sum (candidate 31013) 1 192 744 := checked (by decide +kernel)
private theorem s31013x1_2 : Sum (candidate 31013) 193 42 (-2351) := checked (by decide +kernel)
private theorem s31013x0_2 : Sum (candidate 31013) 1 234 (-1607) := join (a:=1) (n:=192) (m:=42) (z:=744) (w:=(-2351)) s31013x0_1 s31013x1_2
private theorem p31013x0_1 : Sum (page 31013) 0 32 29690 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31013x1_2 : Sum (page 31013) 32 32 (-23863) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31013x0_2 : Sum (page 31013) 0 64 5827 := join (a:=0) (n:=32) (m:=32) (z:=29690) (w:=(-23863)) p31013x0_1 p31013x1_2
private theorem p31013x2_3 : Sum (page 31013) 64 32 (-30476) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31013x3_4 : Sum (page 31013) 96 32 21588 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31013x4_5 : Sum (page 31013) 128 6 (-10307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31013x3_5 : Sum (page 31013) 96 38 11281 := join (a:=96) (n:=32) (m:=6) (z:=21588) (w:=(-10307)) p31013x3_4 p31013x4_5
private theorem p31013x2_5 : Sum (page 31013) 64 70 (-19195) := join (a:=64) (n:=32) (m:=38) (z:=(-30476)) (w:=11281) p31013x2_3 p31013x3_5
private theorem p31013x0_5 : Sum (page 31013) 0 134 (-13368) := join (a:=0) (n:=64) (m:=70) (z:=5827) (w:=(-19195)) p31013x0_2 p31013x2_5
private theorem r31013 : Mixed 31013 31014 := rect_one (certify (K:=234) (blocks:=134) (s:=(-1607)) (t:=(-13368)) (by decide +kernel) s31013x0_2 p31013x0_5 (by decide +kernel))
private theorem g31013 : Mixed 31014 31019 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s31019x0_1 : Sum (candidate 31019) 1 192 754 := checked (by decide +kernel)
private theorem s31019x1_2 : Sum (candidate 31019) 193 42 (-2370) := checked (by decide +kernel)
private theorem s31019x0_2 : Sum (candidate 31019) 1 234 (-1616) := join (a:=1) (n:=192) (m:=42) (z:=754) (w:=(-2370)) s31019x0_1 s31019x1_2
private theorem p31019x0_1 : Sum (page 31019) 0 32 29703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31019x1_2 : Sum (page 31019) 32 32 (-23914) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31019x0_2 : Sum (page 31019) 0 64 5789 := join (a:=0) (n:=32) (m:=32) (z:=29703) (w:=(-23914)) p31019x0_1 p31019x1_2
private theorem p31019x2_3 : Sum (page 31019) 64 32 (-30454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31019x3_4 : Sum (page 31019) 96 32 21604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31019x4_5 : Sum (page 31019) 128 6 (-10298) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31019x3_5 : Sum (page 31019) 96 38 11306 := join (a:=96) (n:=32) (m:=6) (z:=21604) (w:=(-10298)) p31019x3_4 p31019x4_5
private theorem p31019x2_5 : Sum (page 31019) 64 70 (-19148) := join (a:=64) (n:=32) (m:=38) (z:=(-30454)) (w:=11306) p31019x2_3 p31019x3_5
private theorem p31019x0_5 : Sum (page 31019) 0 134 (-13359) := join (a:=0) (n:=64) (m:=70) (z:=5789) (w:=(-19148)) p31019x0_2 p31019x2_5
private theorem r31019 : Mixed 31019 31020 := rect_one (certify (K:=234) (blocks:=134) (s:=(-1616)) (t:=(-13359)) (by decide +kernel) s31019x0_2 p31019x0_5 (by decide +kernel))
private theorem g31019 : Mixed 31020 31033 := from_sparse (skip_interval (n:=13) (w:=0x8038080604098083210288088604) (by decide +kernel))
private theorem s31033x0_1 : Sum (candidate 31033) 1 192 744 := checked (by decide +kernel)
private theorem s31033x1_2 : Sum (candidate 31033) 193 42 (-2289) := checked (by decide +kernel)
private theorem s31033x0_2 : Sum (candidate 31033) 1 234 (-1545) := join (a:=1) (n:=192) (m:=42) (z:=744) (w:=(-2289)) s31033x0_1 s31033x1_2
private theorem p31033x0_1 : Sum (page 31033) 0 32 29689 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31033x1_2 : Sum (page 31033) 32 32 (-23997) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31033x0_2 : Sum (page 31033) 0 64 5692 := join (a:=0) (n:=32) (m:=32) (z:=29689) (w:=(-23997)) p31033x0_1 p31033x1_2
private theorem p31033x2_3 : Sum (page 31033) 64 32 (-30558) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31033x3_4 : Sum (page 31033) 96 32 21725 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31033x4_5 : Sum (page 31033) 128 6 (-10289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31033x3_5 : Sum (page 31033) 96 38 11436 := join (a:=96) (n:=32) (m:=6) (z:=21725) (w:=(-10289)) p31033x3_4 p31033x4_5
private theorem p31033x2_5 : Sum (page 31033) 64 70 (-19122) := join (a:=64) (n:=32) (m:=38) (z:=(-30558)) (w:=11436) p31033x2_3 p31033x3_5
private theorem p31033x0_5 : Sum (page 31033) 0 134 (-13430) := join (a:=0) (n:=64) (m:=70) (z:=5692) (w:=(-19122)) p31033x0_2 p31033x2_5
private theorem r31033 : Mixed 31033 31034 := rect_one (certify (K:=234) (blocks:=134) (s:=(-1545)) (t:=(-13430)) (by decide +kernel) s31033x0_2 p31033x0_5 (by decide +kernel))
private theorem g31033 : Mixed 31034 31039 := from_sparse (skip_interval (n:=5) (w:=0x2148100602) (by decide +kernel))
private theorem s31039x0_1 : Sum (candidate 31039) 1 192 746 := checked (by decide +kernel)
private theorem s31039x1_2 : Sum (candidate 31039) 193 42 (-2316) := checked (by decide +kernel)
private theorem s31039x0_2 : Sum (candidate 31039) 1 234 (-1570) := join (a:=1) (n:=192) (m:=42) (z:=746) (w:=(-2316)) s31039x0_1 s31039x1_2
private theorem p31039x0_1 : Sum (page 31039) 0 32 29660 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31039x1_2 : Sum (page 31039) 32 32 (-23913) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31039x0_2 : Sum (page 31039) 0 64 5747 := join (a:=0) (n:=32) (m:=32) (z:=29660) (w:=(-23913)) p31039x0_1 p31039x1_2
private theorem p31039x2_3 : Sum (page 31039) 64 32 (-30561) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31039x3_4 : Sum (page 31039) 96 32 21687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31039x4_5 : Sum (page 31039) 128 6 (-10278) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31039x3_5 : Sum (page 31039) 96 38 11409 := join (a:=96) (n:=32) (m:=6) (z:=21687) (w:=(-10278)) p31039x3_4 p31039x4_5
private theorem p31039x2_5 : Sum (page 31039) 64 70 (-19152) := join (a:=64) (n:=32) (m:=38) (z:=(-30561)) (w:=11409) p31039x2_3 p31039x3_5
private theorem p31039x0_5 : Sum (page 31039) 0 134 (-13405) := join (a:=0) (n:=64) (m:=70) (z:=5747) (w:=(-19152)) p31039x0_2 p31039x2_5
private theorem r31039 : Mixed 31039 31040 := rect_one (certify (K:=234) (blocks:=134) (s:=(-1570)) (t:=(-13405)) (by decide +kernel) s31039x0_2 p31039x0_5 (by decide +kernel))
private theorem g31039 : Mixed 31040 31051 := from_sparse (skip_interval (n:=11) (w:=0x87a08018080a04128081240) (by decide +kernel))
private theorem s31051x0_1 : Sum (candidate 31051) 1 192 701 := checked (by decide +kernel)
private theorem s31051x1_2 : Sum (candidate 31051) 193 44 (-2407) := checked (by decide +kernel)
private theorem s31051x0_2 : Sum (candidate 31051) 1 236 (-1706) := join (a:=1) (n:=192) (m:=44) (z:=701) (w:=(-2407)) s31051x0_1 s31051x1_2
private theorem p31051x0_1 : Sum (page 31051) 0 32 29636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31051x1_2 : Sum (page 31051) 32 32 (-23870) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31051x0_2 : Sum (page 31051) 0 64 5766 := join (a:=0) (n:=32) (m:=32) (z:=29636) (w:=(-23870)) p31051x0_1 p31051x1_2
private theorem p31051x2_3 : Sum (page 31051) 64 32 (-30543) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31051x3_4 : Sum (page 31051) 96 32 21684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31051x4_5 : Sum (page 31051) 128 5 (-392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31051x3_5 : Sum (page 31051) 96 37 21292 := join (a:=96) (n:=32) (m:=5) (z:=21684) (w:=(-392)) p31051x3_4 p31051x4_5
private theorem p31051x2_5 : Sum (page 31051) 64 69 (-9251) := join (a:=64) (n:=32) (m:=37) (z:=(-30543)) (w:=21292) p31051x2_3 p31051x3_5
private theorem p31051x0_5 : Sum (page 31051) 0 133 (-3485) := join (a:=0) (n:=64) (m:=69) (z:=5766) (w:=(-9251)) p31051x0_2 p31051x2_5
private theorem r31051 : Mixed 31051 31052 := rect_one (certify (K:=236) (blocks:=133) (s:=(-1706)) (t:=(-3485)) (by decide +kernel) s31051x0_2 p31051x0_5 (by decide +kernel))
private theorem g31051 : Mixed 31052 31063 := from_sparse (skip_interval (n:=11) (w:=0x8b204048081a10028080604) (by decide +kernel))
private theorem s31063x0_1 : Sum (candidate 31063) 1 192 688 := checked (by decide +kernel)
private theorem s31063x1_2 : Sum (candidate 31063) 193 44 (-2439) := checked (by decide +kernel)
private theorem s31063x0_2 : Sum (candidate 31063) 1 236 (-1751) := join (a:=1) (n:=192) (m:=44) (z:=688) (w:=(-2439)) s31063x0_1 s31063x1_2
private theorem p31063x0_1 : Sum (page 31063) 0 32 29640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31063x1_2 : Sum (page 31063) 32 32 (-23881) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31063x0_2 : Sum (page 31063) 0 64 5759 := join (a:=0) (n:=32) (m:=32) (z:=29640) (w:=(-23881)) p31063x0_1 p31063x1_2
private theorem p31063x2_3 : Sum (page 31063) 64 32 (-30470) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31063x3_4 : Sum (page 31063) 96 32 21664 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31063x4_5 : Sum (page 31063) 128 5 (-393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31063x3_5 : Sum (page 31063) 96 37 21271 := join (a:=96) (n:=32) (m:=5) (z:=21664) (w:=(-393)) p31063x3_4 p31063x4_5
private theorem p31063x2_5 : Sum (page 31063) 64 69 (-9199) := join (a:=64) (n:=32) (m:=37) (z:=(-30470)) (w:=21271) p31063x2_3 p31063x3_5
private theorem p31063x0_5 : Sum (page 31063) 0 133 (-3440) := join (a:=0) (n:=64) (m:=69) (z:=5759) (w:=(-9199)) p31063x0_2 p31063x2_5
private theorem r31063 : Mixed 31063 31064 := rect_one (certify (K:=236) (blocks:=133) (s:=(-1751)) (t:=(-3440)) (by decide +kernel) s31063x0_2 p31063x0_5 (by decide +kernel))
private theorem g31063 : Mixed 31064 31069 := from_sparse (skip_interval (n:=5) (w:=0x4178080608) (by decide +kernel))
private theorem s31069x0_1 : Sum (candidate 31069) 1 192 615 := checked (by decide +kernel)
private theorem s31069x1_2 : Sum (candidate 31069) 193 44 (-2392) := checked (by decide +kernel)
private theorem s31069x0_2 : Sum (candidate 31069) 1 236 (-1777) := join (a:=1) (n:=192) (m:=44) (z:=615) (w:=(-2392)) s31069x0_1 s31069x1_2
private theorem p31069x0_1 : Sum (page 31069) 0 32 29636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31069x1_2 : Sum (page 31069) 32 32 (-23857) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31069x0_2 : Sum (page 31069) 0 64 5779 := join (a:=0) (n:=32) (m:=32) (z:=29636) (w:=(-23857)) p31069x0_1 p31069x1_2
private theorem p31069x2_3 : Sum (page 31069) 64 32 (-30426) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31069x3_4 : Sum (page 31069) 96 32 21631 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31069x4_5 : Sum (page 31069) 128 5 (-398) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31069x3_5 : Sum (page 31069) 96 37 21233 := join (a:=96) (n:=32) (m:=5) (z:=21631) (w:=(-398)) p31069x3_4 p31069x4_5
private theorem p31069x2_5 : Sum (page 31069) 64 69 (-9193) := join (a:=64) (n:=32) (m:=37) (z:=(-30426)) (w:=21233) p31069x2_3 p31069x3_5
private theorem p31069x0_5 : Sum (page 31069) 0 133 (-3414) := join (a:=0) (n:=64) (m:=69) (z:=5779) (w:=(-9193)) p31069x0_2 p31069x2_5
private theorem r31069 : Mixed 31069 31070 := rect_one (certify (K:=236) (blocks:=133) (s:=(-1777)) (t:=(-3414)) (by decide +kernel) s31069x0_2 p31069x0_5 (by decide +kernel))
private theorem g31069 : Mixed 31070 31079 := from_sparse (skip_interval (n:=9) (w:=0x20d8103202038800602) (by decide +kernel))
private theorem s31079x0_1 : Sum (candidate 31079) 1 192 732 := checked (by decide +kernel)
private theorem s31079x1_2 : Sum (candidate 31079) 193 44 (-2441) := checked (by decide +kernel)
private theorem s31079x0_2 : Sum (candidate 31079) 1 236 (-1709) := join (a:=1) (n:=192) (m:=44) (z:=732) (w:=(-2441)) s31079x0_1 s31079x1_2
private theorem p31079x0_1 : Sum (page 31079) 0 32 29649 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31079x1_2 : Sum (page 31079) 32 32 (-23917) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31079x0_2 : Sum (page 31079) 0 64 5732 := join (a:=0) (n:=32) (m:=32) (z:=29649) (w:=(-23917)) p31079x0_1 p31079x1_2
private theorem p31079x2_3 : Sum (page 31079) 64 32 (-30473) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31079x3_4 : Sum (page 31079) 96 32 21658 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31079x4_5 : Sum (page 31079) 128 5 (-399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31079x3_5 : Sum (page 31079) 96 37 21259 := join (a:=96) (n:=32) (m:=5) (z:=21658) (w:=(-399)) p31079x3_4 p31079x4_5
private theorem p31079x2_5 : Sum (page 31079) 64 69 (-9214) := join (a:=64) (n:=32) (m:=37) (z:=(-30473)) (w:=21259) p31079x2_3 p31079x3_5
private theorem p31079x0_5 : Sum (page 31079) 0 133 (-3482) := join (a:=0) (n:=64) (m:=69) (z:=5732) (w:=(-9214)) p31079x0_2 p31079x2_5
private theorem r31079 : Mixed 31079 31080 := rect_one (certify (K:=236) (blocks:=133) (s:=(-1709)) (t:=(-3482)) (by decide +kernel) s31079x0_2 p31079x0_5 (by decide +kernel))
private theorem g31079 : Mixed 31080 31081 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s31081x0_1 : Sum (candidate 31081) 1 192 737 := checked (by decide +kernel)
private theorem s31081x1_2 : Sum (candidate 31081) 193 44 (-2456) := checked (by decide +kernel)
private theorem s31081x0_2 : Sum (candidate 31081) 1 236 (-1719) := join (a:=1) (n:=192) (m:=44) (z:=737) (w:=(-2456)) s31081x0_1 s31081x1_2
private theorem p31081x0_1 : Sum (page 31081) 0 32 29622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31081x1_2 : Sum (page 31081) 32 32 (-23870) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31081x0_2 : Sum (page 31081) 0 64 5752 := join (a:=0) (n:=32) (m:=32) (z:=29622) (w:=(-23870)) p31081x0_1 p31081x1_2
private theorem p31081x2_3 : Sum (page 31081) 64 32 (-30487) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31081x3_4 : Sum (page 31081) 96 32 21664 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31081x4_5 : Sum (page 31081) 128 5 (-401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31081x3_5 : Sum (page 31081) 96 37 21263 := join (a:=96) (n:=32) (m:=5) (z:=21664) (w:=(-401)) p31081x3_4 p31081x4_5
private theorem p31081x2_5 : Sum (page 31081) 64 69 (-9224) := join (a:=64) (n:=32) (m:=37) (z:=(-30487)) (w:=21263) p31081x2_3 p31081x3_5
private theorem p31081x0_5 : Sum (page 31081) 0 133 (-3472) := join (a:=0) (n:=64) (m:=69) (z:=5752) (w:=(-9224)) p31081x0_2 p31081x2_5
private theorem r31081 : Mixed 31081 31082 := rect_one (certify (K:=236) (blocks:=133) (s:=(-1719)) (t:=(-3472)) (by decide +kernel) s31081x0_2 p31081x0_5 (by decide +kernel))
private theorem g31081 : Mixed 31082 31091 := from_sparse (skip_interval (n:=9) (w:=0x2018400e02028100602) (by decide +kernel))
private theorem s31091x0_1 : Sum (candidate 31091) 1 192 757 := checked (by decide +kernel)
private theorem s31091x1_2 : Sum (candidate 31091) 193 44 (-2498) := checked (by decide +kernel)
private theorem s31091x0_2 : Sum (candidate 31091) 1 236 (-1741) := join (a:=1) (n:=192) (m:=44) (z:=757) (w:=(-2498)) s31091x0_1 s31091x1_2
private theorem p31091x0_1 : Sum (page 31091) 0 32 29635 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31091x1_2 : Sum (page 31091) 32 32 (-23925) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31091x0_2 : Sum (page 31091) 0 64 5710 := join (a:=0) (n:=32) (m:=32) (z:=29635) (w:=(-23925)) p31091x0_1 p31091x1_2
private theorem p31091x2_3 : Sum (page 31091) 64 32 (-30419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31091x3_4 : Sum (page 31091) 96 32 21660 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31091x4_5 : Sum (page 31091) 128 5 (-401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31091x3_5 : Sum (page 31091) 96 37 21259 := join (a:=96) (n:=32) (m:=5) (z:=21660) (w:=(-401)) p31091x3_4 p31091x4_5
private theorem p31091x2_5 : Sum (page 31091) 64 69 (-9160) := join (a:=64) (n:=32) (m:=37) (z:=(-30419)) (w:=21259) p31091x2_3 p31091x3_5
private theorem p31091x0_5 : Sum (page 31091) 0 133 (-3450) := join (a:=0) (n:=64) (m:=69) (z:=5710) (w:=(-9160)) p31091x0_2 p31091x2_5
private theorem r31091 : Mixed 31091 31092 := rect_one (certify (K:=236) (blocks:=133) (s:=(-1741)) (t:=(-3450)) (by decide +kernel) s31091x0_2 p31091x0_5 (by decide +kernel))
private theorem g31091 : Mixed 31092 31121 := from_sparse (skip_interval (n:=29) (w:=0x10018084a040280812081a8081a04018080a8009808060444808f208048082204) (by decide +kernel))
private theorem s31121x0_1 : Sum (candidate 31121) 1 192 808 := checked (by decide +kernel)
private theorem s31121x1_2 : Sum (candidate 31121) 193 43 (-2407) := checked (by decide +kernel)
private theorem s31121x0_2 : Sum (candidate 31121) 1 235 (-1599) := join (a:=1) (n:=192) (m:=43) (z:=808) (w:=(-2407)) s31121x0_1 s31121x1_2
private theorem p31121x0_1 : Sum (page 31121) 0 32 29555 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31121x1_2 : Sum (page 31121) 32 32 (-23826) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31121x0_2 : Sum (page 31121) 0 64 5729 := join (a:=0) (n:=32) (m:=32) (z:=29555) (w:=(-23826)) p31121x0_1 p31121x1_2
private theorem p31121x2_3 : Sum (page 31121) 64 32 (-30444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31121x3_4 : Sum (page 31121) 96 32 21546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31121x4_5 : Sum (page 31121) 128 5 (-401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31121x3_5 : Sum (page 31121) 96 37 21145 := join (a:=96) (n:=32) (m:=5) (z:=21546) (w:=(-401)) p31121x3_4 p31121x4_5
private theorem p31121x2_5 : Sum (page 31121) 64 69 (-9299) := join (a:=64) (n:=32) (m:=37) (z:=(-30444)) (w:=21145) p31121x2_3 p31121x3_5
private theorem p31121x0_5 : Sum (page 31121) 0 133 (-3570) := join (a:=0) (n:=64) (m:=69) (z:=5729) (w:=(-9299)) p31121x0_2 p31121x2_5
private theorem r31121 : Mixed 31121 31122 := rect_one (certify (K:=235) (blocks:=133) (s:=(-1599)) (t:=(-3570)) (by decide +kernel) s31121x0_2 p31121x0_5 (by decide +kernel))
private theorem g31121 : Mixed 31122 31123 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s31123x0_1 : Sum (candidate 31123) 1 192 833 := checked (by decide +kernel)
private theorem s31123x1_2 : Sum (candidate 31123) 193 43 (-2433) := checked (by decide +kernel)
private theorem s31123x0_2 : Sum (candidate 31123) 1 235 (-1600) := join (a:=1) (n:=192) (m:=43) (z:=833) (w:=(-2433)) s31123x0_1 s31123x1_2
private theorem p31123x0_1 : Sum (page 31123) 0 32 29559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31123x1_2 : Sum (page 31123) 32 32 (-23847) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31123x0_2 : Sum (page 31123) 0 64 5712 := join (a:=0) (n:=32) (m:=32) (z:=29559) (w:=(-23847)) p31123x0_1 p31123x1_2
private theorem p31123x2_3 : Sum (page 31123) 64 32 (-30432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31123x3_4 : Sum (page 31123) 96 32 21556 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31123x4_5 : Sum (page 31123) 128 5 (-405) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31123x3_5 : Sum (page 31123) 96 37 21151 := join (a:=96) (n:=32) (m:=5) (z:=21556) (w:=(-405)) p31123x3_4 p31123x4_5
private theorem p31123x2_5 : Sum (page 31123) 64 69 (-9281) := join (a:=64) (n:=32) (m:=37) (z:=(-30432)) (w:=21151) p31123x2_3 p31123x3_5
private theorem p31123x0_5 : Sum (page 31123) 0 133 (-3569) := join (a:=0) (n:=64) (m:=69) (z:=5712) (w:=(-9281)) p31123x0_2 p31123x2_5
private theorem r31123 : Mixed 31123 31124 := rect_one (certify (K:=235) (blocks:=133) (s:=(-1600)) (t:=(-3569)) (by decide +kernel) s31123x0_2 p31123x0_5 (by decide +kernel))
private theorem g31123 : Mixed 31124 31139 := from_sparse (skip_interval (n:=15) (w:=0x806200280946040d8080e08088080604) (by decide +kernel))
private theorem s31139x0_1 : Sum (candidate 31139) 1 192 673 := checked (by decide +kernel)
private theorem s31139x1_2 : Sum (candidate 31139) 193 43 (-2443) := checked (by decide +kernel)
private theorem s31139x0_2 : Sum (candidate 31139) 1 235 (-1770) := join (a:=1) (n:=192) (m:=43) (z:=673) (w:=(-2443)) s31139x0_1 s31139x1_2
private theorem p31139x0_1 : Sum (page 31139) 0 32 29612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31139x1_2 : Sum (page 31139) 32 32 (-23765) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31139x0_2 : Sum (page 31139) 0 64 5847 := join (a:=0) (n:=32) (m:=32) (z:=29612) (w:=(-23765)) p31139x0_1 p31139x1_2
private theorem p31139x2_3 : Sum (page 31139) 64 32 (-30365) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31139x3_4 : Sum (page 31139) 96 32 21543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31139x4_5 : Sum (page 31139) 128 5 (-424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31139x3_5 : Sum (page 31139) 96 37 21119 := join (a:=96) (n:=32) (m:=5) (z:=21543) (w:=(-424)) p31139x3_4 p31139x4_5
private theorem p31139x2_5 : Sum (page 31139) 64 69 (-9246) := join (a:=64) (n:=32) (m:=37) (z:=(-30365)) (w:=21119) p31139x2_3 p31139x3_5
private theorem p31139x0_5 : Sum (page 31139) 0 133 (-3399) := join (a:=0) (n:=64) (m:=69) (z:=5847) (w:=(-9246)) p31139x0_2 p31139x2_5
private theorem r31139 : Mixed 31139 31140 := rect_one (certify (K:=235) (blocks:=133) (s:=(-1770)) (t:=(-3399)) (by decide +kernel) s31139x0_2 p31139x0_5 (by decide +kernel))
private theorem g31139 : Mixed 31140 31147 := from_sparse (skip_interval (n:=7) (w:=0x80a08018081604) (by decide +kernel))
private theorem s31147x0_1 : Sum (candidate 31147) 1 192 823 := checked (by decide +kernel)
private theorem s31147x1_2 : Sum (candidate 31147) 193 43 (-2422) := checked (by decide +kernel)
private theorem s31147x0_2 : Sum (candidate 31147) 1 235 (-1599) := join (a:=1) (n:=192) (m:=43) (z:=823) (w:=(-2422)) s31147x0_1 s31147x1_2
private theorem p31147x0_1 : Sum (page 31147) 0 32 29530 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31147x1_2 : Sum (page 31147) 32 32 (-23854) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31147x0_2 : Sum (page 31147) 0 64 5676 := join (a:=0) (n:=32) (m:=32) (z:=29530) (w:=(-23854)) p31147x0_1 p31147x1_2
private theorem p31147x2_3 : Sum (page 31147) 64 32 (-30437) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31147x3_4 : Sum (page 31147) 96 32 21605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31147x4_5 : Sum (page 31147) 128 5 (-414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31147x3_5 : Sum (page 31147) 96 37 21191 := join (a:=96) (n:=32) (m:=5) (z:=21605) (w:=(-414)) p31147x3_4 p31147x4_5
private theorem p31147x2_5 : Sum (page 31147) 64 69 (-9246) := join (a:=64) (n:=32) (m:=37) (z:=(-30437)) (w:=21191) p31147x2_3 p31147x3_5
private theorem p31147x0_5 : Sum (page 31147) 0 133 (-3570) := join (a:=0) (n:=64) (m:=69) (z:=5676) (w:=(-9246)) p31147x0_2 p31147x2_5
private theorem r31147 : Mixed 31147 31148 := rect_one (certify (K:=235) (blocks:=133) (s:=(-1599)) (t:=(-3570)) (by decide +kernel) s31147x0_2 p31147x0_5 (by decide +kernel))
private theorem g31147 : Mixed 31148 31151 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s31151x0_1 : Sum (candidate 31151) 1 192 846 := checked (by decide +kernel)
private theorem s31151x1_2 : Sum (candidate 31151) 193 43 (-2455) := checked (by decide +kernel)
private theorem s31151x0_2 : Sum (candidate 31151) 1 235 (-1609) := join (a:=1) (n:=192) (m:=43) (z:=846) (w:=(-2455)) s31151x0_1 s31151x1_2
private theorem p31151x0_1 : Sum (page 31151) 0 32 29514 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31151x1_2 : Sum (page 31151) 32 32 (-23907) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31151x0_2 : Sum (page 31151) 0 64 5607 := join (a:=0) (n:=32) (m:=32) (z:=29514) (w:=(-23907)) p31151x0_1 p31151x1_2
private theorem p31151x2_3 : Sum (page 31151) 64 32 (-30423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31151x3_4 : Sum (page 31151) 96 32 21661 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31151x4_5 : Sum (page 31151) 128 5 (-405) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31151x3_5 : Sum (page 31151) 96 37 21256 := join (a:=96) (n:=32) (m:=5) (z:=21661) (w:=(-405)) p31151x3_4 p31151x4_5
private theorem p31151x2_5 : Sum (page 31151) 64 69 (-9167) := join (a:=64) (n:=32) (m:=37) (z:=(-30423)) (w:=21256) p31151x2_3 p31151x3_5
private theorem p31151x0_5 : Sum (page 31151) 0 133 (-3560) := join (a:=0) (n:=64) (m:=69) (z:=5607) (w:=(-9167)) p31151x0_2 p31151x2_5
private theorem r31151 : Mixed 31151 31152 := rect_one (certify (K:=235) (blocks:=133) (s:=(-1609)) (t:=(-3560)) (by decide +kernel) s31151x0_2 p31151x0_5 (by decide +kernel))
private theorem g31151 : Mixed 31152 31153 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s31153x0_1 : Sum (candidate 31153) 1 192 790 := checked (by decide +kernel)
private theorem s31153x1_2 : Sum (candidate 31153) 193 43 (-2452) := checked (by decide +kernel)
private theorem s31153x0_2 : Sum (candidate 31153) 1 235 (-1662) := join (a:=1) (n:=192) (m:=43) (z:=790) (w:=(-2452)) s31153x0_1 s31153x1_2
private theorem p31153x0_1 : Sum (page 31153) 0 32 29547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31153x1_2 : Sum (page 31153) 32 32 (-23885) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31153x0_2 : Sum (page 31153) 0 64 5662 := join (a:=0) (n:=32) (m:=32) (z:=29547) (w:=(-23885)) p31153x0_1 p31153x1_2
private theorem p31153x2_3 : Sum (page 31153) 64 32 (-30418) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31153x3_4 : Sum (page 31153) 96 32 21657 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31153x4_5 : Sum (page 31153) 128 5 (-408) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31153x3_5 : Sum (page 31153) 96 37 21249 := join (a:=96) (n:=32) (m:=5) (z:=21657) (w:=(-408)) p31153x3_4 p31153x4_5
private theorem p31153x2_5 : Sum (page 31153) 64 69 (-9169) := join (a:=64) (n:=32) (m:=37) (z:=(-30418)) (w:=21249) p31153x2_3 p31153x3_5
private theorem p31153x0_5 : Sum (page 31153) 0 133 (-3507) := join (a:=0) (n:=64) (m:=69) (z:=5662) (w:=(-9169)) p31153x0_2 p31153x2_5
private theorem r31153 : Mixed 31153 31154 := rect_one (certify (K:=235) (blocks:=133) (s:=(-1662)) (t:=(-3507)) (by decide +kernel) s31153x0_2 p31153x0_5 (by decide +kernel))
private theorem g31153 : Mixed 31154 31159 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s31159x0_1 : Sum (candidate 31159) 1 192 763 := checked (by decide +kernel)
private theorem s31159x1_2 : Sum (candidate 31159) 193 43 (-2477) := checked (by decide +kernel)
private theorem s31159x0_2 : Sum (candidate 31159) 1 235 (-1714) := join (a:=1) (n:=192) (m:=43) (z:=763) (w:=(-2477)) s31159x0_1 s31159x1_2
private theorem p31159x0_1 : Sum (page 31159) 0 32 29566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31159x1_2 : Sum (page 31159) 32 32 (-23849) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31159x0_2 : Sum (page 31159) 0 64 5717 := join (a:=0) (n:=32) (m:=32) (z:=29566) (w:=(-23849)) p31159x0_1 p31159x1_2
private theorem p31159x2_3 : Sum (page 31159) 64 32 (-30353) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31159x3_4 : Sum (page 31159) 96 32 21593 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31159x4_5 : Sum (page 31159) 128 5 (-412) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31159x3_5 : Sum (page 31159) 96 37 21181 := join (a:=96) (n:=32) (m:=5) (z:=21593) (w:=(-412)) p31159x3_4 p31159x4_5
private theorem p31159x2_5 : Sum (page 31159) 64 69 (-9172) := join (a:=64) (n:=32) (m:=37) (z:=(-30353)) (w:=21181) p31159x2_3 p31159x3_5
private theorem p31159x0_5 : Sum (page 31159) 0 133 (-3455) := join (a:=0) (n:=64) (m:=69) (z:=5717) (w:=(-9172)) p31159x0_2 p31159x2_5
private theorem r31159 : Mixed 31159 31160 := rect_one (certify (K:=235) (blocks:=133) (s:=(-1714)) (t:=(-3455)) (by decide +kernel) s31159x0_2 p31159x0_5 (by decide +kernel))
private theorem g31159 : Mixed 31160 31177 := from_sparse (skip_interval (n:=17) (w:=0x80c8080604038088e40048080a04058080608) (by decide +kernel))
private theorem s31177x0_1 : Sum (candidate 31177) 1 192 702 := checked (by decide +kernel)
private theorem s31177x1_2 : Sum (candidate 31177) 193 43 (-2454) := checked (by decide +kernel)
private theorem s31177x0_2 : Sum (candidate 31177) 1 235 (-1752) := join (a:=1) (n:=192) (m:=43) (z:=702) (w:=(-2454)) s31177x0_1 s31177x1_2
private theorem p31177x0_1 : Sum (page 31177) 0 32 29492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31177x1_2 : Sum (page 31177) 32 32 (-23733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31177x0_2 : Sum (page 31177) 0 64 5759 := join (a:=0) (n:=32) (m:=32) (z:=29492) (w:=(-23733)) p31177x0_1 p31177x1_2
private theorem p31177x2_3 : Sum (page 31177) 64 32 (-30371) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31177x3_4 : Sum (page 31177) 96 32 21594 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31177x4_5 : Sum (page 31177) 128 5 (-399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31177x3_5 : Sum (page 31177) 96 37 21195 := join (a:=96) (n:=32) (m:=5) (z:=21594) (w:=(-399)) p31177x3_4 p31177x4_5
private theorem p31177x2_5 : Sum (page 31177) 64 69 (-9176) := join (a:=64) (n:=32) (m:=37) (z:=(-30371)) (w:=21195) p31177x2_3 p31177x3_5
private theorem p31177x0_5 : Sum (page 31177) 0 133 (-3417) := join (a:=0) (n:=64) (m:=69) (z:=5759) (w:=(-9176)) p31177x0_2 p31177x2_5
private theorem r31177 : Mixed 31177 31178 := rect_one (certify (K:=235) (blocks:=133) (s:=(-1752)) (t:=(-3417)) (by decide +kernel) s31177x0_2 p31177x0_5 (by decide +kernel))
private theorem g31177 : Mixed 31178 31181 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s31181x0_1 : Sum (candidate 31181) 1 192 725 := checked (by decide +kernel)
private theorem s31181x1_2 : Sum (candidate 31181) 193 43 (-2448) := checked (by decide +kernel)
private theorem s31181x0_2 : Sum (candidate 31181) 1 235 (-1723) := join (a:=1) (n:=192) (m:=43) (z:=725) (w:=(-2448)) s31181x0_1 s31181x1_2
private theorem p31181x0_1 : Sum (page 31181) 0 32 29564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31181x1_2 : Sum (page 31181) 32 32 (-23775) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31181x0_2 : Sum (page 31181) 0 64 5789 := join (a:=0) (n:=32) (m:=32) (z:=29564) (w:=(-23775)) p31181x0_1 p31181x1_2
private theorem p31181x2_3 : Sum (page 31181) 64 32 (-30388) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31181x3_4 : Sum (page 31181) 96 32 21547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31181x4_5 : Sum (page 31181) 128 5 (-394) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31181x3_5 : Sum (page 31181) 96 37 21153 := join (a:=96) (n:=32) (m:=5) (z:=21547) (w:=(-394)) p31181x3_4 p31181x4_5
private theorem p31181x2_5 : Sum (page 31181) 64 69 (-9235) := join (a:=64) (n:=32) (m:=37) (z:=(-30388)) (w:=21153) p31181x2_3 p31181x3_5
private theorem p31181x0_5 : Sum (page 31181) 0 133 (-3446) := join (a:=0) (n:=64) (m:=69) (z:=5789) (w:=(-9235)) p31181x0_2 p31181x2_5
private theorem r31181 : Mixed 31181 31182 := rect_one (certify (K:=235) (blocks:=133) (s:=(-1723)) (t:=(-3446)) (by decide +kernel) s31181x0_2 p31181x0_5 (by decide +kernel))
private theorem g31181 : Mixed 31182 31183 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s31183x0_1 : Sum (candidate 31183) 1 192 753 := checked (by decide +kernel)
private theorem s31183x1_2 : Sum (candidate 31183) 193 43 (-2443) := checked (by decide +kernel)
private theorem s31183x0_2 : Sum (candidate 31183) 1 235 (-1690) := join (a:=1) (n:=192) (m:=43) (z:=753) (w:=(-2443)) s31183x0_1 s31183x1_2
private theorem p31183x0_1 : Sum (page 31183) 0 32 29546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31183x1_2 : Sum (page 31183) 32 32 (-23755) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31183x0_2 : Sum (page 31183) 0 64 5791 := join (a:=0) (n:=32) (m:=32) (z:=29546) (w:=(-23755)) p31183x0_1 p31183x1_2
private theorem p31183x2_3 : Sum (page 31183) 64 32 (-30391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31183x3_4 : Sum (page 31183) 96 32 21513 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31183x4_5 : Sum (page 31183) 128 5 (-392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31183x3_5 : Sum (page 31183) 96 37 21121 := join (a:=96) (n:=32) (m:=5) (z:=21513) (w:=(-392)) p31183x3_4 p31183x4_5
private theorem p31183x2_5 : Sum (page 31183) 64 69 (-9270) := join (a:=64) (n:=32) (m:=37) (z:=(-30391)) (w:=21121) p31183x2_3 p31183x3_5
private theorem p31183x0_5 : Sum (page 31183) 0 133 (-3479) := join (a:=0) (n:=64) (m:=69) (z:=5791) (w:=(-9270)) p31183x0_2 p31183x2_5
private theorem r31183 : Mixed 31183 31184 := rect_one (certify (K:=235) (blocks:=133) (s:=(-1690)) (t:=(-3479)) (by decide +kernel) s31183x0_2 p31183x0_5 (by decide +kernel))
private theorem g31183 : Mixed 31184 31189 := from_sparse (skip_interval (n:=5) (w:=0x406808a210) (by decide +kernel))
private theorem s31189x0_1 : Sum (candidate 31189) 1 192 801 := checked (by decide +kernel)
private theorem s31189x1_2 : Sum (candidate 31189) 193 43 (-2429) := checked (by decide +kernel)
private theorem s31189x0_2 : Sum (candidate 31189) 1 235 (-1628) := join (a:=1) (n:=192) (m:=43) (z:=801) (w:=(-2429)) s31189x0_1 s31189x1_2
private theorem p31189x0_1 : Sum (page 31189) 0 32 29570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31189x1_2 : Sum (page 31189) 32 32 (-23809) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31189x0_2 : Sum (page 31189) 0 64 5761 := join (a:=0) (n:=32) (m:=32) (z:=29570) (w:=(-23809)) p31189x0_1 p31189x1_2
private theorem p31189x2_3 : Sum (page 31189) 64 32 (-30422) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31189x3_4 : Sum (page 31189) 96 32 21524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31189x4_5 : Sum (page 31189) 128 5 (-404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31189x3_5 : Sum (page 31189) 96 37 21120 := join (a:=96) (n:=32) (m:=5) (z:=21524) (w:=(-404)) p31189x3_4 p31189x4_5
private theorem p31189x2_5 : Sum (page 31189) 64 69 (-9302) := join (a:=64) (n:=32) (m:=37) (z:=(-30422)) (w:=21120) p31189x2_3 p31189x3_5
private theorem p31189x0_5 : Sum (page 31189) 0 133 (-3541) := join (a:=0) (n:=64) (m:=69) (z:=5761) (w:=(-9302)) p31189x0_2 p31189x2_5
private theorem r31189 : Mixed 31189 31190 := rect_one (certify (K:=235) (blocks:=133) (s:=(-1628)) (t:=(-3541)) (by decide +kernel) s31189x0_2 p31189x0_5 (by decide +kernel))
private theorem g31189 : Mixed 31190 31193 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s31193x0_1 : Sum (candidate 31193) 1 192 863 := checked (by decide +kernel)
private theorem s31193x1_2 : Sum (candidate 31193) 193 43 (-2433) := checked (by decide +kernel)
private theorem s31193x0_2 : Sum (candidate 31193) 1 235 (-1570) := join (a:=1) (n:=192) (m:=43) (z:=863) (w:=(-2433)) s31193x0_1 s31193x1_2
private theorem p31193x0_1 : Sum (page 31193) 0 32 29488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31193x1_2 : Sum (page 31193) 32 32 (-23840) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31193x0_2 : Sum (page 31193) 0 64 5648 := join (a:=0) (n:=32) (m:=32) (z:=29488) (w:=(-23840)) p31193x0_1 p31193x1_2
private theorem p31193x2_3 : Sum (page 31193) 64 32 (-30394) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31193x3_4 : Sum (page 31193) 96 32 21552 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31193x4_5 : Sum (page 31193) 128 5 (-405) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31193x3_5 : Sum (page 31193) 96 37 21147 := join (a:=96) (n:=32) (m:=5) (z:=21552) (w:=(-405)) p31193x3_4 p31193x4_5
private theorem p31193x2_5 : Sum (page 31193) 64 69 (-9247) := join (a:=64) (n:=32) (m:=37) (z:=(-30394)) (w:=21147) p31193x2_3 p31193x3_5
private theorem p31193x0_5 : Sum (page 31193) 0 133 (-3599) := join (a:=0) (n:=64) (m:=69) (z:=5648) (w:=(-9247)) p31193x0_2 p31193x2_5
private theorem r31193 : Mixed 31193 31194 := rect_one (certify (K:=235) (blocks:=133) (s:=(-1570)) (t:=(-3599)) (by decide +kernel) s31193x0_2 p31193x0_5 (by decide +kernel))
private theorem g31193 : Mixed 31194 31219 := from_sparse (skip_interval (n:=25) (w:=0x2098400602068107602018201602028101202148800e02018100a02) (by decide +kernel))
private theorem s31219x0_1 : Sum (candidate 31219) 1 192 751 := checked (by decide +kernel)
private theorem s31219x1_2 : Sum (candidate 31219) 193 43 (-2418) := checked (by decide +kernel)
private theorem s31219x0_2 : Sum (candidate 31219) 1 235 (-1667) := join (a:=1) (n:=192) (m:=43) (z:=751) (w:=(-2418)) s31219x0_1 s31219x1_2
private theorem p31219x0_1 : Sum (page 31219) 0 32 29520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31219x1_2 : Sum (page 31219) 32 32 (-23795) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31219x0_2 : Sum (page 31219) 0 64 5725 := join (a:=0) (n:=32) (m:=32) (z:=29520) (w:=(-23795)) p31219x0_1 p31219x1_2
private theorem p31219x2_3 : Sum (page 31219) 64 32 (-30320) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31219x3_4 : Sum (page 31219) 96 32 21501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31219x4_5 : Sum (page 31219) 128 5 (-408) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31219x3_5 : Sum (page 31219) 96 37 21093 := join (a:=96) (n:=32) (m:=5) (z:=21501) (w:=(-408)) p31219x3_4 p31219x4_5
private theorem p31219x2_5 : Sum (page 31219) 64 69 (-9227) := join (a:=64) (n:=32) (m:=37) (z:=(-30320)) (w:=21093) p31219x2_3 p31219x3_5
private theorem p31219x0_5 : Sum (page 31219) 0 133 (-3502) := join (a:=0) (n:=64) (m:=69) (z:=5725) (w:=(-9227)) p31219x0_2 p31219x2_5
private theorem r31219 : Mixed 31219 31220 := rect_one (certify (K:=235) (blocks:=133) (s:=(-1667)) (t:=(-3502)) (by decide +kernel) s31219x0_2 p31219x0_5 (by decide +kernel))
private theorem g31219 : Mixed 31220 31223 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s31223x0_1 : Sum (candidate 31223) 1 192 749 := checked (by decide +kernel)
private theorem s31223x1_2 : Sum (candidate 31223) 193 43 (-2464) := checked (by decide +kernel)
private theorem s31223x0_2 : Sum (candidate 31223) 1 235 (-1715) := join (a:=1) (n:=192) (m:=43) (z:=749) (w:=(-2464)) s31223x0_1 s31223x1_2
private theorem p31223x0_1 : Sum (page 31223) 0 32 29511 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31223x1_2 : Sum (page 31223) 32 32 (-23765) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31223x0_2 : Sum (page 31223) 0 64 5746 := join (a:=0) (n:=32) (m:=32) (z:=29511) (w:=(-23765)) p31223x0_1 p31223x1_2
private theorem p31223x2_3 : Sum (page 31223) 64 32 (-30304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31223x3_4 : Sum (page 31223) 96 32 21509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31223x4_5 : Sum (page 31223) 128 5 (-405) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31223x3_5 : Sum (page 31223) 96 37 21104 := join (a:=96) (n:=32) (m:=5) (z:=21509) (w:=(-405)) p31223x3_4 p31223x4_5
private theorem p31223x2_5 : Sum (page 31223) 64 69 (-9200) := join (a:=64) (n:=32) (m:=37) (z:=(-30304)) (w:=21104) p31223x2_3 p31223x3_5
private theorem p31223x0_5 : Sum (page 31223) 0 133 (-3454) := join (a:=0) (n:=64) (m:=69) (z:=5746) (w:=(-9200)) p31223x0_2 p31223x2_5
private theorem r31223 : Mixed 31223 31224 := rect_one (certify (K:=235) (blocks:=133) (s:=(-1715)) (t:=(-3454)) (by decide +kernel) s31223x0_2 p31223x0_5 (by decide +kernel))
private theorem g31223 : Mixed 31224 31231 := from_sparse (skip_interval (n:=7) (w:=0x81604018083208) (by decide +kernel))
private theorem s31231x0_1 : Sum (candidate 31231) 1 192 781 := checked (by decide +kernel)
private theorem s31231x1_2 : Sum (candidate 31231) 193 43 (-2474) := checked (by decide +kernel)
private theorem s31231x0_2 : Sum (candidate 31231) 1 235 (-1693) := join (a:=1) (n:=192) (m:=43) (z:=781) (w:=(-2474)) s31231x0_1 s31231x1_2
private theorem p31231x0_1 : Sum (page 31231) 0 32 29469 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31231x1_2 : Sum (page 31231) 32 32 (-23744) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31231x0_2 : Sum (page 31231) 0 64 5725 := join (a:=0) (n:=32) (m:=32) (z:=29469) (w:=(-23744)) p31231x0_1 p31231x1_2
private theorem p31231x2_3 : Sum (page 31231) 64 32 (-30340) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31231x3_4 : Sum (page 31231) 96 32 21533 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31231x4_5 : Sum (page 31231) 128 5 (-394) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31231x3_5 : Sum (page 31231) 96 37 21139 := join (a:=96) (n:=32) (m:=5) (z:=21533) (w:=(-394)) p31231x3_4 p31231x4_5
private theorem p31231x2_5 : Sum (page 31231) 64 69 (-9201) := join (a:=64) (n:=32) (m:=37) (z:=(-30340)) (w:=21139) p31231x2_3 p31231x3_5
private theorem p31231x0_5 : Sum (page 31231) 0 133 (-3476) := join (a:=0) (n:=64) (m:=69) (z:=5725) (w:=(-9201)) p31231x0_2 p31231x2_5
private theorem r31231 : Mixed 31231 31232 := rect_one (certify (K:=235) (blocks:=133) (s:=(-1693)) (t:=(-3476)) (by decide +kernel) s31231x0_2 p31231x0_5 (by decide +kernel))
private theorem g31231 : Mixed 31232 31237 := from_sparse (skip_interval (n:=5) (w:=0x402808063d) (by decide +kernel))
private theorem s31237x0_1 : Sum (candidate 31237) 1 192 746 := checked (by decide +kernel)
private theorem s31237x1_2 : Sum (candidate 31237) 193 43 (-2451) := checked (by decide +kernel)
private theorem s31237x0_2 : Sum (candidate 31237) 1 235 (-1705) := join (a:=1) (n:=192) (m:=43) (z:=746) (w:=(-2451)) s31237x0_1 s31237x1_2
private theorem p31237x0_1 : Sum (page 31237) 0 32 29496 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31237x1_2 : Sum (page 31237) 32 32 (-23742) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31237x0_2 : Sum (page 31237) 0 64 5754 := join (a:=0) (n:=32) (m:=32) (z:=29496) (w:=(-23742)) p31237x0_1 p31237x1_2
private theorem p31237x2_3 : Sum (page 31237) 64 32 (-30337) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31237x3_4 : Sum (page 31237) 96 32 21500 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31237x4_5 : Sum (page 31237) 128 5 (-381) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31237x3_5 : Sum (page 31237) 96 37 21119 := join (a:=96) (n:=32) (m:=5) (z:=21500) (w:=(-381)) p31237x3_4 p31237x4_5
private theorem p31237x2_5 : Sum (page 31237) 64 69 (-9218) := join (a:=64) (n:=32) (m:=37) (z:=(-30337)) (w:=21119) p31237x2_3 p31237x3_5
private theorem p31237x0_5 : Sum (page 31237) 0 133 (-3464) := join (a:=0) (n:=64) (m:=69) (z:=5754) (w:=(-9218)) p31237x0_2 p31237x2_5
private theorem r31237 : Mixed 31237 31238 := rect_one (certify (K:=235) (blocks:=133) (s:=(-1705)) (t:=(-3464)) (by decide +kernel) s31237x0_2 p31237x0_5 (by decide +kernel))
private theorem g31237 : Mixed 31238 31247 := from_sparse (skip_interval (n:=9) (w:=0x2018113a02038203602) (by decide +kernel))
private theorem s31247x0_1 : Sum (candidate 31247) 1 192 789 := checked (by decide +kernel)
private theorem s31247x1_2 : Sum (candidate 31247) 193 42 (-2408) := checked (by decide +kernel)
private theorem s31247x0_2 : Sum (candidate 31247) 1 234 (-1619) := join (a:=1) (n:=192) (m:=42) (z:=789) (w:=(-2408)) s31247x0_1 s31247x1_2
private theorem p31247x0_1 : Sum (page 31247) 0 32 29437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31247x1_2 : Sum (page 31247) 32 32 (-23783) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31247x0_2 : Sum (page 31247) 0 64 5654 := join (a:=0) (n:=32) (m:=32) (z:=29437) (w:=(-23783)) p31247x0_1 p31247x1_2
private theorem p31247x2_3 : Sum (page 31247) 64 32 (-30313) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31247x3_4 : Sum (page 31247) 96 32 21532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31247x4_5 : Sum (page 31247) 128 5 (-401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31247x3_5 : Sum (page 31247) 96 37 21131 := join (a:=96) (n:=32) (m:=5) (z:=21532) (w:=(-401)) p31247x3_4 p31247x4_5
private theorem p31247x2_5 : Sum (page 31247) 64 69 (-9182) := join (a:=64) (n:=32) (m:=37) (z:=(-30313)) (w:=21131) p31247x2_3 p31247x3_5
private theorem p31247x0_5 : Sum (page 31247) 0 133 (-3528) := join (a:=0) (n:=64) (m:=69) (z:=5654) (w:=(-9182)) p31247x0_2 p31247x2_5
private theorem r31247 : Mixed 31247 31248 := rect_one (certify (K:=234) (blocks:=133) (s:=(-1619)) (t:=(-3528)) (by decide +kernel) s31247x0_2 p31247x0_5 (by decide +kernel))
private theorem g31247 : Mixed 31248 31249 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s31249x0_1 : Sum (candidate 31249) 1 192 780 := checked (by decide +kernel)
private theorem s31249x1_2 : Sum (candidate 31249) 193 42 (-2402) := checked (by decide +kernel)
private theorem s31249x0_2 : Sum (candidate 31249) 1 234 (-1622) := join (a:=1) (n:=192) (m:=42) (z:=780) (w:=(-2402)) s31249x0_1 s31249x1_2
private theorem p31249x0_1 : Sum (page 31249) 0 32 29470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31249x1_2 : Sum (page 31249) 32 32 (-23770) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31249x0_2 : Sum (page 31249) 0 64 5700 := join (a:=0) (n:=32) (m:=32) (z:=29470) (w:=(-23770)) p31249x0_1 p31249x1_2
private theorem p31249x2_3 : Sum (page 31249) 64 32 (-30349) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31249x3_4 : Sum (page 31249) 96 32 21528 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31249x4_5 : Sum (page 31249) 128 5 (-404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31249x3_5 : Sum (page 31249) 96 37 21124 := join (a:=96) (n:=32) (m:=5) (z:=21528) (w:=(-404)) p31249x3_4 p31249x4_5
private theorem p31249x2_5 : Sum (page 31249) 64 69 (-9225) := join (a:=64) (n:=32) (m:=37) (z:=(-30349)) (w:=21124) p31249x2_3 p31249x3_5
private theorem p31249x0_5 : Sum (page 31249) 0 133 (-3525) := join (a:=0) (n:=64) (m:=69) (z:=5700) (w:=(-9225)) p31249x0_2 p31249x2_5
private theorem r31249 : Mixed 31249 31250 := rect_one (certify (K:=234) (blocks:=133) (s:=(-1622)) (t:=(-3525)) (by decide +kernel) s31249x0_2 p31249x0_5 (by decide +kernel))
private theorem g31249 : Mixed 31250 31253 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s31253x0_1 : Sum (candidate 31253) 1 192 757 := checked (by decide +kernel)
private theorem s31253x1_2 : Sum (candidate 31253) 193 42 (-2388) := checked (by decide +kernel)
private theorem s31253x0_2 : Sum (candidate 31253) 1 234 (-1631) := join (a:=1) (n:=192) (m:=42) (z:=757) (w:=(-2388)) s31253x0_1 s31253x1_2
private theorem p31253x0_1 : Sum (page 31253) 0 32 29460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31253x1_2 : Sum (page 31253) 32 32 (-23745) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31253x0_2 : Sum (page 31253) 0 64 5715 := join (a:=0) (n:=32) (m:=32) (z:=29460) (w:=(-23745)) p31253x0_1 p31253x1_2
private theorem p31253x2_3 : Sum (page 31253) 64 32 (-30303) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31253x3_4 : Sum (page 31253) 96 32 21475 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31253x4_5 : Sum (page 31253) 128 5 (-403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31253x3_5 : Sum (page 31253) 96 37 21072 := join (a:=96) (n:=32) (m:=5) (z:=21475) (w:=(-403)) p31253x3_4 p31253x4_5
private theorem p31253x2_5 : Sum (page 31253) 64 69 (-9231) := join (a:=64) (n:=32) (m:=37) (z:=(-30303)) (w:=21072) p31253x2_3 p31253x3_5
private theorem p31253x0_5 : Sum (page 31253) 0 133 (-3516) := join (a:=0) (n:=64) (m:=69) (z:=5715) (w:=(-9231)) p31253x0_2 p31253x2_5
private theorem r31253 : Mixed 31253 31254 := rect_one (certify (K:=234) (blocks:=133) (s:=(-1631)) (t:=(-3516)) (by decide +kernel) s31253x0_2 p31253x0_5 (by decide +kernel))
private theorem g31253 : Mixed 31254 31259 := from_sparse (skip_interval (n:=5) (w:=0x2048200a02) (by decide +kernel))
private theorem s31259x0_1 : Sum (candidate 31259) 1 192 760 := checked (by decide +kernel)
private theorem s31259x1_2 : Sum (candidate 31259) 193 42 (-2413) := checked (by decide +kernel)
private theorem s31259x0_2 : Sum (candidate 31259) 1 234 (-1653) := join (a:=1) (n:=192) (m:=42) (z:=760) (w:=(-2413)) s31259x0_1 s31259x1_2
private theorem p31259x0_1 : Sum (page 31259) 0 32 29422 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31259x1_2 : Sum (page 31259) 32 32 (-23708) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31259x0_2 : Sum (page 31259) 0 64 5714 := join (a:=0) (n:=32) (m:=32) (z:=29422) (w:=(-23708)) p31259x0_1 p31259x1_2
private theorem p31259x2_3 : Sum (page 31259) 64 32 (-30265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31259x3_4 : Sum (page 31259) 96 32 21476 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31259x4_5 : Sum (page 31259) 128 5 (-419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31259x3_5 : Sum (page 31259) 96 37 21057 := join (a:=96) (n:=32) (m:=5) (z:=21476) (w:=(-419)) p31259x3_4 p31259x4_5
private theorem p31259x2_5 : Sum (page 31259) 64 69 (-9208) := join (a:=64) (n:=32) (m:=37) (z:=(-30265)) (w:=21057) p31259x2_3 p31259x3_5
private theorem p31259x0_5 : Sum (page 31259) 0 133 (-3494) := join (a:=0) (n:=64) (m:=69) (z:=5714) (w:=(-9208)) p31259x0_2 p31259x2_5
private theorem r31259 : Mixed 31259 31260 := rect_one (certify (K:=234) (blocks:=133) (s:=(-1653)) (t:=(-3494)) (by decide +kernel) s31259x0_2 p31259x0_5 (by decide +kernel))
private theorem g31259 : Mixed 31260 31267 := from_sparse (skip_interval (n:=7) (w:=0x80a20018085604) (by decide +kernel))
private theorem s31267x0_1 : Sum (candidate 31267) 1 192 767 := checked (by decide +kernel)
private theorem s31267x1_2 : Sum (candidate 31267) 193 42 (-2450) := checked (by decide +kernel)
private theorem s31267x0_2 : Sum (candidate 31267) 1 234 (-1683) := join (a:=1) (n:=192) (m:=42) (z:=767) (w:=(-2450)) s31267x0_1 s31267x1_2
private theorem p31267x0_1 : Sum (page 31267) 0 32 29448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31267x1_2 : Sum (page 31267) 32 32 (-23675) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31267x0_2 : Sum (page 31267) 0 64 5773 := join (a:=0) (n:=32) (m:=32) (z:=29448) (w:=(-23675)) p31267x0_1 p31267x1_2
private theorem p31267x2_3 : Sum (page 31267) 64 32 (-30289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31267x3_4 : Sum (page 31267) 96 32 21477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31267x4_5 : Sum (page 31267) 128 5 (-425) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31267x3_5 : Sum (page 31267) 96 37 21052 := join (a:=96) (n:=32) (m:=5) (z:=21477) (w:=(-425)) p31267x3_4 p31267x4_5
private theorem p31267x2_5 : Sum (page 31267) 64 69 (-9237) := join (a:=64) (n:=32) (m:=37) (z:=(-30289)) (w:=21052) p31267x2_3 p31267x3_5
private theorem p31267x0_5 : Sum (page 31267) 0 133 (-3464) := join (a:=0) (n:=64) (m:=69) (z:=5773) (w:=(-9237)) p31267x0_2 p31267x2_5
private theorem r31267 : Mixed 31267 31268 := rect_one (certify (K:=234) (blocks:=133) (s:=(-1683)) (t:=(-3464)) (by decide +kernel) s31267x0_2 p31267x0_5 (by decide +kernel))
private theorem g31267 : Mixed 31268 31271 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s31271x0_1 : Sum (candidate 31271) 1 192 712 := checked (by decide +kernel)
private theorem s31271x1_2 : Sum (candidate 31271) 193 42 (-2451) := checked (by decide +kernel)
private theorem s31271x0_2 : Sum (candidate 31271) 1 234 (-1739) := join (a:=1) (n:=192) (m:=42) (z:=712) (w:=(-2451)) s31271x0_1 s31271x1_2
private theorem p31271x0_1 : Sum (page 31271) 0 32 29512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31271x1_2 : Sum (page 31271) 32 32 (-23717) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31271x0_2 : Sum (page 31271) 0 64 5795 := join (a:=0) (n:=32) (m:=32) (z:=29512) (w:=(-23717)) p31271x0_1 p31271x1_2
private theorem p31271x2_3 : Sum (page 31271) 64 32 (-30295) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31271x3_4 : Sum (page 31271) 96 32 21514 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31271x4_5 : Sum (page 31271) 128 5 (-422) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31271x3_5 : Sum (page 31271) 96 37 21092 := join (a:=96) (n:=32) (m:=5) (z:=21514) (w:=(-422)) p31271x3_4 p31271x4_5
private theorem p31271x2_5 : Sum (page 31271) 64 69 (-9203) := join (a:=64) (n:=32) (m:=37) (z:=(-30295)) (w:=21092) p31271x2_3 p31271x3_5
private theorem p31271x0_5 : Sum (page 31271) 0 133 (-3408) := join (a:=0) (n:=64) (m:=69) (z:=5795) (w:=(-9203)) p31271x0_2 p31271x2_5
private theorem r31271 : Mixed 31271 31272 := rect_one (certify (K:=234) (blocks:=133) (s:=(-1739)) (t:=(-3408)) (by decide +kernel) s31271x0_2 p31271x0_5 (by decide +kernel))
private theorem g31271 : Mixed 31272 31277 := from_sparse (skip_interval (n:=5) (w:=0x4048081608) (by decide +kernel))
private theorem s31277x0_1 : Sum (candidate 31277) 1 192 823 := checked (by decide +kernel)
private theorem s31277x1_2 : Sum (candidate 31277) 193 42 (-2460) := checked (by decide +kernel)
private theorem s31277x0_2 : Sum (candidate 31277) 1 234 (-1637) := join (a:=1) (n:=192) (m:=42) (z:=823) (w:=(-2460)) s31277x0_1 s31277x1_2
private theorem p31277x0_1 : Sum (page 31277) 0 32 29399 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31277x1_2 : Sum (page 31277) 32 32 (-23775) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31277x0_2 : Sum (page 31277) 0 64 5624 := join (a:=0) (n:=32) (m:=32) (z:=29399) (w:=(-23775)) p31277x0_1 p31277x1_2
private theorem p31277x2_3 : Sum (page 31277) 64 32 (-30278) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31277x3_4 : Sum (page 31277) 96 32 21560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31277x4_5 : Sum (page 31277) 128 5 (-416) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31277x3_5 : Sum (page 31277) 96 37 21144 := join (a:=96) (n:=32) (m:=5) (z:=21560) (w:=(-416)) p31277x3_4 p31277x4_5
private theorem p31277x2_5 : Sum (page 31277) 64 69 (-9134) := join (a:=64) (n:=32) (m:=37) (z:=(-30278)) (w:=21144) p31277x2_3 p31277x3_5
private theorem p31277x0_5 : Sum (page 31277) 0 133 (-3510) := join (a:=0) (n:=64) (m:=69) (z:=5624) (w:=(-9134)) p31277x0_2 p31277x2_5
private theorem r31277 : Mixed 31277 31278 := rect_one (certify (K:=234) (blocks:=133) (s:=(-1637)) (t:=(-3510)) (by decide +kernel) s31277x0_2 p31277x0_5 (by decide +kernel))
private theorem g31277 : Mixed 31278 31307 := from_sparse (skip_interval (n:=29) (w:=0x2018202e02388100602039000a020d8101a02218200602028100e02018403e02) (by decide +kernel))
private theorem s31307x0_1 : Sum (candidate 31307) 1 192 837 := checked (by decide +kernel)
private theorem s31307x1_2 : Sum (candidate 31307) 193 42 (-2468) := checked (by decide +kernel)
private theorem s31307x0_2 : Sum (candidate 31307) 1 234 (-1631) := join (a:=1) (n:=192) (m:=42) (z:=837) (w:=(-2468)) s31307x0_1 s31307x1_2
private theorem p31307x0_1 : Sum (page 31307) 0 32 29379 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31307x1_2 : Sum (page 31307) 32 32 (-23690) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31307x0_2 : Sum (page 31307) 0 64 5689 := join (a:=0) (n:=32) (m:=32) (z:=29379) (w:=(-23690)) p31307x0_1 p31307x1_2
private theorem p31307x2_3 : Sum (page 31307) 64 32 (-30226) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31307x3_4 : Sum (page 31307) 96 32 21417 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31307x4_5 : Sum (page 31307) 128 5 (-396) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31307x3_5 : Sum (page 31307) 96 37 21021 := join (a:=96) (n:=32) (m:=5) (z:=21417) (w:=(-396)) p31307x3_4 p31307x4_5
private theorem p31307x2_5 : Sum (page 31307) 64 69 (-9205) := join (a:=64) (n:=32) (m:=37) (z:=(-30226)) (w:=21021) p31307x2_3 p31307x3_5
private theorem p31307x0_5 : Sum (page 31307) 0 133 (-3516) := join (a:=0) (n:=64) (m:=69) (z:=5689) (w:=(-9205)) p31307x0_2 p31307x2_5
private theorem r31307 : Mixed 31307 31308 := rect_one (certify (K:=234) (blocks:=133) (s:=(-1631)) (t:=(-3516)) (by decide +kernel) s31307x0_2 p31307x0_5 (by decide +kernel))
private theorem g31307 : Mixed 31308 31319 := from_sparse (skip_interval (n:=11) (w:=0x80604028095a10048090604) (by decide +kernel))
private theorem s31319x0_1 : Sum (candidate 31319) 1 192 834 := checked (by decide +kernel)
private theorem s31319x1_2 : Sum (candidate 31319) 193 42 (-2506) := checked (by decide +kernel)
private theorem s31319x0_2 : Sum (candidate 31319) 1 234 (-1672) := join (a:=1) (n:=192) (m:=42) (z:=834) (w:=(-2506)) s31319x0_1 s31319x1_2
private theorem p31319x0_1 : Sum (page 31319) 0 32 29384 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31319x1_2 : Sum (page 31319) 32 32 (-23672) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31319x0_2 : Sum (page 31319) 0 64 5712 := join (a:=0) (n:=32) (m:=32) (z:=29384) (w:=(-23672)) p31319x0_1 p31319x1_2
private theorem p31319x2_3 : Sum (page 31319) 64 32 (-30221) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31319x3_4 : Sum (page 31319) 96 32 21438 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31319x4_5 : Sum (page 31319) 128 5 (-404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31319x3_5 : Sum (page 31319) 96 37 21034 := join (a:=96) (n:=32) (m:=5) (z:=21438) (w:=(-404)) p31319x3_4 p31319x4_5
private theorem p31319x2_5 : Sum (page 31319) 64 69 (-9187) := join (a:=64) (n:=32) (m:=37) (z:=(-30221)) (w:=21034) p31319x2_3 p31319x3_5
private theorem p31319x0_5 : Sum (page 31319) 0 133 (-3475) := join (a:=0) (n:=64) (m:=69) (z:=5712) (w:=(-9187)) p31319x0_2 p31319x2_5
private theorem r31319 : Mixed 31319 31320 := rect_one (certify (K:=234) (blocks:=133) (s:=(-1672)) (t:=(-3475)) (by decide +kernel) s31319x0_2 p31319x0_5 (by decide +kernel))
private theorem g31319 : Mixed 31320 31321 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s31321x0_1 : Sum (candidate 31321) 1 192 820 := checked (by decide +kernel)
private theorem s31321x1_2 : Sum (candidate 31321) 193 42 (-2496) := checked (by decide +kernel)
private theorem s31321x0_2 : Sum (candidate 31321) 1 234 (-1676) := join (a:=1) (n:=192) (m:=42) (z:=820) (w:=(-2496)) s31321x0_1 s31321x1_2
private theorem p31321x0_1 : Sum (page 31321) 0 32 29412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31321x1_2 : Sum (page 31321) 32 32 (-23659) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31321x0_2 : Sum (page 31321) 0 64 5753 := join (a:=0) (n:=32) (m:=32) (z:=29412) (w:=(-23659)) p31321x0_1 p31321x1_2
private theorem p31321x2_3 : Sum (page 31321) 64 32 (-30264) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31321x3_4 : Sum (page 31321) 96 32 21444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31321x4_5 : Sum (page 31321) 128 5 (-404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31321x3_5 : Sum (page 31321) 96 37 21040 := join (a:=96) (n:=32) (m:=5) (z:=21444) (w:=(-404)) p31321x3_4 p31321x4_5
private theorem p31321x2_5 : Sum (page 31321) 64 69 (-9224) := join (a:=64) (n:=32) (m:=37) (z:=(-30264)) (w:=21040) p31321x2_3 p31321x3_5
private theorem p31321x0_5 : Sum (page 31321) 0 133 (-3471) := join (a:=0) (n:=64) (m:=69) (z:=5753) (w:=(-9224)) p31321x0_2 p31321x2_5
private theorem r31321 : Mixed 31321 31322 := rect_one (certify (K:=234) (blocks:=133) (s:=(-1676)) (t:=(-3471)) (by decide +kernel) s31321x0_2 p31321x0_5 (by decide +kernel))
private theorem g31321 : Mixed 31322 31327 := from_sparse (skip_interval (n:=5) (w:=0x20c8100602) (by decide +kernel))
private theorem s31327x0_1 : Sum (candidate 31327) 1 192 803 := checked (by decide +kernel)
private theorem s31327x1_2 : Sum (candidate 31327) 193 42 (-2525) := checked (by decide +kernel)
private theorem s31327x0_2 : Sum (candidate 31327) 1 234 (-1722) := join (a:=1) (n:=192) (m:=42) (z:=803) (w:=(-2525)) s31327x0_1 s31327x1_2
private theorem p31327x0_1 : Sum (page 31327) 0 32 29416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31327x1_2 : Sum (page 31327) 32 32 (-23647) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31327x0_2 : Sum (page 31327) 0 64 5769 := join (a:=0) (n:=32) (m:=32) (z:=29416) (w:=(-23647)) p31327x0_1 p31327x1_2
private theorem p31327x2_3 : Sum (page 31327) 64 32 (-30269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31327x3_4 : Sum (page 31327) 96 32 21470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31327x4_5 : Sum (page 31327) 128 5 (-395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31327x3_5 : Sum (page 31327) 96 37 21075 := join (a:=96) (n:=32) (m:=5) (z:=21470) (w:=(-395)) p31327x3_4 p31327x4_5
private theorem p31327x2_5 : Sum (page 31327) 64 69 (-9194) := join (a:=64) (n:=32) (m:=37) (z:=(-30269)) (w:=21075) p31327x2_3 p31327x3_5
private theorem p31327x0_5 : Sum (page 31327) 0 133 (-3425) := join (a:=0) (n:=64) (m:=69) (z:=5769) (w:=(-9194)) p31327x0_2 p31327x2_5
private theorem r31327 : Mixed 31327 31328 := rect_one (certify (K:=234) (blocks:=133) (s:=(-1722)) (t:=(-3425)) (by decide +kernel) s31327x0_2 p31327x0_5 (by decide +kernel))
private theorem g31327 : Mixed 31328 31333 := from_sparse (skip_interval (n:=5) (w:=0x4088081220) (by decide +kernel))
private theorem s31333x0_1 : Sum (candidate 31333) 1 192 801 := checked (by decide +kernel)
private theorem s31333x1_2 : Sum (candidate 31333) 193 42 (-2517) := checked (by decide +kernel)
private theorem s31333x0_2 : Sum (candidate 31333) 1 234 (-1716) := join (a:=1) (n:=192) (m:=42) (z:=801) (w:=(-2517)) s31333x0_1 s31333x1_2
private theorem p31333x0_1 : Sum (page 31333) 0 32 29398 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31333x1_2 : Sum (page 31333) 32 32 (-23632) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31333x0_2 : Sum (page 31333) 0 64 5766 := join (a:=0) (n:=32) (m:=32) (z:=29398) (w:=(-23632)) p31333x0_1 p31333x1_2
private theorem p31333x2_3 : Sum (page 31333) 64 32 (-30239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31333x3_4 : Sum (page 31333) 96 32 21431 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31333x4_5 : Sum (page 31333) 128 5 (-389) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31333x3_5 : Sum (page 31333) 96 37 21042 := join (a:=96) (n:=32) (m:=5) (z:=21431) (w:=(-389)) p31333x3_4 p31333x4_5
private theorem p31333x2_5 : Sum (page 31333) 64 69 (-9197) := join (a:=64) (n:=32) (m:=37) (z:=(-30239)) (w:=21042) p31333x2_3 p31333x3_5
private theorem p31333x0_5 : Sum (page 31333) 0 133 (-3431) := join (a:=0) (n:=64) (m:=69) (z:=5766) (w:=(-9197)) p31333x0_2 p31333x2_5
private theorem r31333 : Mixed 31333 31334 := rect_one (certify (K:=234) (blocks:=133) (s:=(-1716)) (t:=(-3431)) (by decide +kernel) s31333x0_2 p31333x0_5 (by decide +kernel))
private theorem g31333 : Mixed 31334 31337 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s31337x0_1 : Sum (candidate 31337) 1 192 798 := checked (by decide +kernel)
private theorem s31337x1_2 : Sum (candidate 31337) 193 42 (-2492) := checked (by decide +kernel)
private theorem s31337x0_2 : Sum (candidate 31337) 1 234 (-1694) := join (a:=1) (n:=192) (m:=42) (z:=798) (w:=(-2492)) s31337x0_1 s31337x1_2
private theorem p31337x0_1 : Sum (page 31337) 0 32 29326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31337x1_2 : Sum (page 31337) 32 32 (-23636) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31337x0_2 : Sum (page 31337) 0 64 5690 := join (a:=0) (n:=32) (m:=32) (z:=29326) (w:=(-23636)) p31337x0_1 p31337x1_2
private theorem p31337x2_3 : Sum (page 31337) 64 32 (-30245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31337x3_4 : Sum (page 31337) 96 32 21502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31337x4_5 : Sum (page 31337) 128 5 (-400) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31337x3_5 : Sum (page 31337) 96 37 21102 := join (a:=96) (n:=32) (m:=5) (z:=21502) (w:=(-400)) p31337x3_4 p31337x4_5
private theorem p31337x2_5 : Sum (page 31337) 64 69 (-9143) := join (a:=64) (n:=32) (m:=37) (z:=(-30245)) (w:=21102) p31337x2_3 p31337x3_5
private theorem p31337x0_5 : Sum (page 31337) 0 133 (-3453) := join (a:=0) (n:=64) (m:=69) (z:=5690) (w:=(-9143)) p31337x0_2 p31337x2_5
private theorem r31337 : Mixed 31337 31338 := rect_one (certify (K:=234) (blocks:=133) (s:=(-1694)) (t:=(-3453)) (by decide +kernel) s31337x0_2 p31337x0_5 (by decide +kernel))
private theorem g31337 : Mixed 31338 31357 := from_sparse (skip_interval (n:=19) (w:=0x100a0201820d6020b8105602028401a02018100e02) (by decide +kernel))
private theorem s31357x0_1 : Sum (candidate 31357) 1 192 848 := checked (by decide +kernel)
private theorem s31357x1_2 : Sum (candidate 31357) 193 42 (-2467) := checked (by decide +kernel)
private theorem s31357x0_2 : Sum (candidate 31357) 1 234 (-1619) := join (a:=1) (n:=192) (m:=42) (z:=848) (w:=(-2467)) s31357x0_1 s31357x1_2
private theorem p31357x0_1 : Sum (page 31357) 0 32 29384 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31357x1_2 : Sum (page 31357) 32 32 (-23706) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31357x0_2 : Sum (page 31357) 0 64 5678 := join (a:=0) (n:=32) (m:=32) (z:=29384) (w:=(-23706)) p31357x0_1 p31357x1_2
private theorem p31357x2_3 : Sum (page 31357) 64 32 (-30227) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31357x3_4 : Sum (page 31357) 96 32 21425 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31357x4_5 : Sum (page 31357) 128 5 (-404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31357x3_5 : Sum (page 31357) 96 37 21021 := join (a:=96) (n:=32) (m:=5) (z:=21425) (w:=(-404)) p31357x3_4 p31357x4_5
private theorem p31357x2_5 : Sum (page 31357) 64 69 (-9206) := join (a:=64) (n:=32) (m:=37) (z:=(-30227)) (w:=21021) p31357x2_3 p31357x3_5
private theorem p31357x0_5 : Sum (page 31357) 0 133 (-3528) := join (a:=0) (n:=64) (m:=69) (z:=5678) (w:=(-9206)) p31357x0_2 p31357x2_5
private theorem r31357 : Mixed 31357 31358 := rect_one (certify (K:=234) (blocks:=133) (s:=(-1619)) (t:=(-3528)) (by decide +kernel) s31357x0_2 p31357x0_5 (by decide +kernel))
private theorem g31357 : Mixed 31358 31379 := from_sparse (skip_interval (n:=21) (w:=0x201840fa02448100602068200e02048109e0205a000602) (by decide +kernel))
private theorem s31379x0_1 : Sum (candidate 31379) 1 192 780 := checked (by decide +kernel)
private theorem s31379x1_2 : Sum (candidate 31379) 193 41 (-2467) := checked (by decide +kernel)
private theorem s31379x0_2 : Sum (candidate 31379) 1 233 (-1687) := join (a:=1) (n:=192) (m:=41) (z:=780) (w:=(-2467)) s31379x0_1 s31379x1_2
private theorem p31379x0_1 : Sum (page 31379) 0 32 29385 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31379x1_2 : Sum (page 31379) 32 32 (-23656) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31379x0_2 : Sum (page 31379) 0 64 5729 := join (a:=0) (n:=32) (m:=32) (z:=29385) (w:=(-23656)) p31379x0_1 p31379x1_2
private theorem p31379x2_3 : Sum (page 31379) 64 32 (-30203) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31379x3_4 : Sum (page 31379) 96 32 21433 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31379x4_5 : Sum (page 31379) 128 5 (-397) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31379x3_5 : Sum (page 31379) 96 37 21036 := join (a:=96) (n:=32) (m:=5) (z:=21433) (w:=(-397)) p31379x3_4 p31379x4_5
private theorem p31379x2_5 : Sum (page 31379) 64 69 (-9167) := join (a:=64) (n:=32) (m:=37) (z:=(-30203)) (w:=21036) p31379x2_3 p31379x3_5
private theorem p31379x0_5 : Sum (page 31379) 0 133 (-3438) := join (a:=0) (n:=64) (m:=69) (z:=5729) (w:=(-9167)) p31379x0_2 p31379x2_5
private theorem r31379 : Mixed 31379 31380 := rect_one (certify (K:=233) (blocks:=133) (s:=(-1687)) (t:=(-3438)) (by decide +kernel) s31379x0_2 p31379x0_5 (by decide +kernel))
private theorem g31379 : Mixed 31380 31387 := from_sparse (skip_interval (n:=7) (w:=0x80a08048080e04) (by decide +kernel))
private theorem h0_1 : Mixed 30931 30932 := r30931
private theorem h1_2 : Mixed 30932 30937 := g30931
private theorem h2_3 : Mixed 30937 30938 := r30937
private theorem h1_3 : Mixed 30932 30938 := mixed_join (b:=30937) h1_2 h2_3
private theorem h0_3 : Mixed 30931 30938 := mixed_join (b:=30932) h0_1 h1_3
private theorem h3_4 : Mixed 30938 30941 := g30937
private theorem h4_5 : Mixed 30941 30942 := r30941
private theorem h5_6 : Mixed 30942 30949 := g30941
private theorem h4_6 : Mixed 30941 30949 := mixed_join (b:=30942) h4_5 h5_6
private theorem h3_6 : Mixed 30938 30949 := mixed_join (b:=30941) h3_4 h4_6
private theorem h0_6 : Mixed 30931 30949 := mixed_join (b:=30938) h0_3 h3_6
private theorem h6_7 : Mixed 30949 30950 := r30949
private theorem h7_8 : Mixed 30950 30971 := g30949
private theorem h8_9 : Mixed 30971 30972 := r30971
private theorem h7_9 : Mixed 30950 30972 := mixed_join (b:=30971) h7_8 h8_9
private theorem h6_9 : Mixed 30949 30972 := mixed_join (b:=30950) h6_7 h7_9
private theorem h9_10 : Mixed 30972 30977 := g30971
private theorem h10_11 : Mixed 30977 30978 := r30977
private theorem h11_12 : Mixed 30978 30983 := g30977
private theorem h10_12 : Mixed 30977 30983 := mixed_join (b:=30978) h10_11 h11_12
private theorem h9_12 : Mixed 30972 30983 := mixed_join (b:=30977) h9_10 h10_12
private theorem h6_12 : Mixed 30949 30983 := mixed_join (b:=30972) h6_9 h9_12
private theorem h0_12 : Mixed 30931 30983 := mixed_join (b:=30949) h0_6 h6_12
private theorem h12_13 : Mixed 30983 30984 := r30983
private theorem h13_14 : Mixed 30984 31013 := g30983
private theorem h14_15 : Mixed 31013 31014 := r31013
private theorem h13_15 : Mixed 30984 31014 := mixed_join (b:=31013) h13_14 h14_15
private theorem h12_15 : Mixed 30983 31014 := mixed_join (b:=30984) h12_13 h13_15
private theorem h15_16 : Mixed 31014 31019 := g31013
private theorem h16_17 : Mixed 31019 31020 := r31019
private theorem h17_18 : Mixed 31020 31033 := g31019
private theorem h16_18 : Mixed 31019 31033 := mixed_join (b:=31020) h16_17 h17_18
private theorem h15_18 : Mixed 31014 31033 := mixed_join (b:=31019) h15_16 h16_18
private theorem h12_18 : Mixed 30983 31033 := mixed_join (b:=31014) h12_15 h15_18
private theorem h18_19 : Mixed 31033 31034 := r31033
private theorem h19_20 : Mixed 31034 31039 := g31033
private theorem h20_21 : Mixed 31039 31040 := r31039
private theorem h19_21 : Mixed 31034 31040 := mixed_join (b:=31039) h19_20 h20_21
private theorem h18_21 : Mixed 31033 31040 := mixed_join (b:=31034) h18_19 h19_21
private theorem h21_22 : Mixed 31040 31051 := g31039
private theorem h22_23 : Mixed 31051 31052 := r31051
private theorem h23_24 : Mixed 31052 31063 := g31051
private theorem h22_24 : Mixed 31051 31063 := mixed_join (b:=31052) h22_23 h23_24
private theorem h21_24 : Mixed 31040 31063 := mixed_join (b:=31051) h21_22 h22_24
private theorem h18_24 : Mixed 31033 31063 := mixed_join (b:=31040) h18_21 h21_24
private theorem h12_24 : Mixed 30983 31063 := mixed_join (b:=31033) h12_18 h18_24
private theorem h0_24 : Mixed 30931 31063 := mixed_join (b:=30983) h0_12 h12_24
private theorem h24_25 : Mixed 31063 31064 := r31063
private theorem h25_26 : Mixed 31064 31069 := g31063
private theorem h26_27 : Mixed 31069 31070 := r31069
private theorem h25_27 : Mixed 31064 31070 := mixed_join (b:=31069) h25_26 h26_27
private theorem h24_27 : Mixed 31063 31070 := mixed_join (b:=31064) h24_25 h25_27
private theorem h27_28 : Mixed 31070 31079 := g31069
private theorem h28_29 : Mixed 31079 31080 := r31079
private theorem h29_30 : Mixed 31080 31081 := g31079
private theorem h28_30 : Mixed 31079 31081 := mixed_join (b:=31080) h28_29 h29_30
private theorem h27_30 : Mixed 31070 31081 := mixed_join (b:=31079) h27_28 h28_30
private theorem h24_30 : Mixed 31063 31081 := mixed_join (b:=31070) h24_27 h27_30
private theorem h30_31 : Mixed 31081 31082 := r31081
private theorem h31_32 : Mixed 31082 31091 := g31081
private theorem h32_33 : Mixed 31091 31092 := r31091
private theorem h31_33 : Mixed 31082 31092 := mixed_join (b:=31091) h31_32 h32_33
private theorem h30_33 : Mixed 31081 31092 := mixed_join (b:=31082) h30_31 h31_33
private theorem h33_34 : Mixed 31092 31121 := g31091
private theorem h34_35 : Mixed 31121 31122 := r31121
private theorem h35_36 : Mixed 31122 31123 := g31121
private theorem h34_36 : Mixed 31121 31123 := mixed_join (b:=31122) h34_35 h35_36
private theorem h33_36 : Mixed 31092 31123 := mixed_join (b:=31121) h33_34 h34_36
private theorem h30_36 : Mixed 31081 31123 := mixed_join (b:=31092) h30_33 h33_36
private theorem h24_36 : Mixed 31063 31123 := mixed_join (b:=31081) h24_30 h30_36
private theorem h36_37 : Mixed 31123 31124 := r31123
private theorem h37_38 : Mixed 31124 31139 := g31123
private theorem h38_39 : Mixed 31139 31140 := r31139
private theorem h37_39 : Mixed 31124 31140 := mixed_join (b:=31139) h37_38 h38_39
private theorem h36_39 : Mixed 31123 31140 := mixed_join (b:=31124) h36_37 h37_39
private theorem h39_40 : Mixed 31140 31147 := g31139
private theorem h40_41 : Mixed 31147 31148 := r31147
private theorem h41_42 : Mixed 31148 31151 := g31147
private theorem h40_42 : Mixed 31147 31151 := mixed_join (b:=31148) h40_41 h41_42
private theorem h39_42 : Mixed 31140 31151 := mixed_join (b:=31147) h39_40 h40_42
private theorem h36_42 : Mixed 31123 31151 := mixed_join (b:=31140) h36_39 h39_42
private theorem h42_43 : Mixed 31151 31152 := r31151
private theorem h43_44 : Mixed 31152 31153 := g31151
private theorem h44_45 : Mixed 31153 31154 := r31153
private theorem h43_45 : Mixed 31152 31154 := mixed_join (b:=31153) h43_44 h44_45
private theorem h42_45 : Mixed 31151 31154 := mixed_join (b:=31152) h42_43 h43_45
private theorem h45_46 : Mixed 31154 31159 := g31153
private theorem h46_47 : Mixed 31159 31160 := r31159
private theorem h47_48 : Mixed 31160 31177 := g31159
private theorem h46_48 : Mixed 31159 31177 := mixed_join (b:=31160) h46_47 h47_48
private theorem h45_48 : Mixed 31154 31177 := mixed_join (b:=31159) h45_46 h46_48
private theorem h42_48 : Mixed 31151 31177 := mixed_join (b:=31154) h42_45 h45_48
private theorem h36_48 : Mixed 31123 31177 := mixed_join (b:=31151) h36_42 h42_48
private theorem h24_48 : Mixed 31063 31177 := mixed_join (b:=31123) h24_36 h36_48
private theorem h0_48 : Mixed 30931 31177 := mixed_join (b:=31063) h0_24 h24_48
private theorem h48_49 : Mixed 31177 31178 := r31177
private theorem h49_50 : Mixed 31178 31181 := g31177
private theorem h50_51 : Mixed 31181 31182 := r31181
private theorem h49_51 : Mixed 31178 31182 := mixed_join (b:=31181) h49_50 h50_51
private theorem h48_51 : Mixed 31177 31182 := mixed_join (b:=31178) h48_49 h49_51
private theorem h51_52 : Mixed 31182 31183 := g31181
private theorem h52_53 : Mixed 31183 31184 := r31183
private theorem h53_54 : Mixed 31184 31189 := g31183
private theorem h52_54 : Mixed 31183 31189 := mixed_join (b:=31184) h52_53 h53_54
private theorem h51_54 : Mixed 31182 31189 := mixed_join (b:=31183) h51_52 h52_54
private theorem h48_54 : Mixed 31177 31189 := mixed_join (b:=31182) h48_51 h51_54
private theorem h54_55 : Mixed 31189 31190 := r31189
private theorem h55_56 : Mixed 31190 31193 := g31189
private theorem h56_57 : Mixed 31193 31194 := r31193
private theorem h55_57 : Mixed 31190 31194 := mixed_join (b:=31193) h55_56 h56_57
private theorem h54_57 : Mixed 31189 31194 := mixed_join (b:=31190) h54_55 h55_57
private theorem h57_58 : Mixed 31194 31219 := g31193
private theorem h58_59 : Mixed 31219 31220 := r31219
private theorem h59_60 : Mixed 31220 31223 := g31219
private theorem h58_60 : Mixed 31219 31223 := mixed_join (b:=31220) h58_59 h59_60
private theorem h57_60 : Mixed 31194 31223 := mixed_join (b:=31219) h57_58 h58_60
private theorem h54_60 : Mixed 31189 31223 := mixed_join (b:=31194) h54_57 h57_60
private theorem h48_60 : Mixed 31177 31223 := mixed_join (b:=31189) h48_54 h54_60
private theorem h60_61 : Mixed 31223 31224 := r31223
private theorem h61_62 : Mixed 31224 31231 := g31223
private theorem h62_63 : Mixed 31231 31232 := r31231
private theorem h61_63 : Mixed 31224 31232 := mixed_join (b:=31231) h61_62 h62_63
private theorem h60_63 : Mixed 31223 31232 := mixed_join (b:=31224) h60_61 h61_63
private theorem h63_64 : Mixed 31232 31237 := g31231
private theorem h64_65 : Mixed 31237 31238 := r31237
private theorem h65_66 : Mixed 31238 31247 := g31237
private theorem h64_66 : Mixed 31237 31247 := mixed_join (b:=31238) h64_65 h65_66
private theorem h63_66 : Mixed 31232 31247 := mixed_join (b:=31237) h63_64 h64_66
private theorem h60_66 : Mixed 31223 31247 := mixed_join (b:=31232) h60_63 h63_66
private theorem h66_67 : Mixed 31247 31248 := r31247
private theorem h67_68 : Mixed 31248 31249 := g31247
private theorem h68_69 : Mixed 31249 31250 := r31249
private theorem h67_69 : Mixed 31248 31250 := mixed_join (b:=31249) h67_68 h68_69
private theorem h66_69 : Mixed 31247 31250 := mixed_join (b:=31248) h66_67 h67_69
private theorem h69_70 : Mixed 31250 31253 := g31249
private theorem h70_71 : Mixed 31253 31254 := r31253
private theorem h71_72 : Mixed 31254 31259 := g31253
private theorem h70_72 : Mixed 31253 31259 := mixed_join (b:=31254) h70_71 h71_72
private theorem h69_72 : Mixed 31250 31259 := mixed_join (b:=31253) h69_70 h70_72
private theorem h66_72 : Mixed 31247 31259 := mixed_join (b:=31250) h66_69 h69_72
private theorem h60_72 : Mixed 31223 31259 := mixed_join (b:=31247) h60_66 h66_72
private theorem h48_72 : Mixed 31177 31259 := mixed_join (b:=31223) h48_60 h60_72
private theorem h72_73 : Mixed 31259 31260 := r31259
private theorem h73_74 : Mixed 31260 31267 := g31259
private theorem h74_75 : Mixed 31267 31268 := r31267
private theorem h73_75 : Mixed 31260 31268 := mixed_join (b:=31267) h73_74 h74_75
private theorem h72_75 : Mixed 31259 31268 := mixed_join (b:=31260) h72_73 h73_75
private theorem h75_76 : Mixed 31268 31271 := g31267
private theorem h76_77 : Mixed 31271 31272 := r31271
private theorem h77_78 : Mixed 31272 31277 := g31271
private theorem h76_78 : Mixed 31271 31277 := mixed_join (b:=31272) h76_77 h77_78
private theorem h75_78 : Mixed 31268 31277 := mixed_join (b:=31271) h75_76 h76_78
private theorem h72_78 : Mixed 31259 31277 := mixed_join (b:=31268) h72_75 h75_78
private theorem h78_79 : Mixed 31277 31278 := r31277
private theorem h79_80 : Mixed 31278 31307 := g31277
private theorem h80_81 : Mixed 31307 31308 := r31307
private theorem h79_81 : Mixed 31278 31308 := mixed_join (b:=31307) h79_80 h80_81
private theorem h78_81 : Mixed 31277 31308 := mixed_join (b:=31278) h78_79 h79_81
private theorem h81_82 : Mixed 31308 31319 := g31307
private theorem h82_83 : Mixed 31319 31320 := r31319
private theorem h83_84 : Mixed 31320 31321 := g31319
private theorem h82_84 : Mixed 31319 31321 := mixed_join (b:=31320) h82_83 h83_84
private theorem h81_84 : Mixed 31308 31321 := mixed_join (b:=31319) h81_82 h82_84
private theorem h78_84 : Mixed 31277 31321 := mixed_join (b:=31308) h78_81 h81_84
private theorem h72_84 : Mixed 31259 31321 := mixed_join (b:=31277) h72_78 h78_84
private theorem h84_85 : Mixed 31321 31322 := r31321
private theorem h85_86 : Mixed 31322 31327 := g31321
private theorem h86_87 : Mixed 31327 31328 := r31327
private theorem h85_87 : Mixed 31322 31328 := mixed_join (b:=31327) h85_86 h86_87
private theorem h84_87 : Mixed 31321 31328 := mixed_join (b:=31322) h84_85 h85_87
private theorem h87_88 : Mixed 31328 31333 := g31327
private theorem h88_89 : Mixed 31333 31334 := r31333
private theorem h89_90 : Mixed 31334 31337 := g31333
private theorem h88_90 : Mixed 31333 31337 := mixed_join (b:=31334) h88_89 h89_90
private theorem h87_90 : Mixed 31328 31337 := mixed_join (b:=31333) h87_88 h88_90
private theorem h84_90 : Mixed 31321 31337 := mixed_join (b:=31328) h84_87 h87_90
private theorem h90_91 : Mixed 31337 31338 := r31337
private theorem h91_92 : Mixed 31338 31357 := g31337
private theorem h92_93 : Mixed 31357 31358 := r31357
private theorem h91_93 : Mixed 31338 31358 := mixed_join (b:=31357) h91_92 h92_93
private theorem h90_93 : Mixed 31337 31358 := mixed_join (b:=31338) h90_91 h91_93
private theorem h93_94 : Mixed 31358 31379 := g31357
private theorem h94_95 : Mixed 31379 31380 := r31379
private theorem h95_96 : Mixed 31380 31387 := g31379
private theorem h94_96 : Mixed 31379 31387 := mixed_join (b:=31380) h94_95 h95_96
private theorem h93_96 : Mixed 31358 31387 := mixed_join (b:=31379) h93_94 h94_96
private theorem h90_96 : Mixed 31337 31387 := mixed_join (b:=31358) h90_93 h93_96
private theorem h84_96 : Mixed 31321 31387 := mixed_join (b:=31337) h84_90 h90_96
private theorem h72_96 : Mixed 31259 31387 := mixed_join (b:=31321) h72_84 h84_96
private theorem h48_96 : Mixed 31177 31387 := mixed_join (b:=31259) h48_72 h72_96
private theorem h0_96 : Mixed 30931 31387 := mixed_join (b:=31177) h0_48 h48_96
public theorem rows : Mixed 30931 31387 := h0_96
end ButheNumeric.Rect.RectGroup071
