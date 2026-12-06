module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup050
private theorem s20743x0_1 : Sum (candidate 20743) 1 192 287 := checked (by decide +kernel)
private theorem s20743x1_2 : Sum (candidate 20743) 193 96 891 := checked (by decide +kernel)
private theorem s20743x0_2 : Sum (candidate 20743) 1 288 1178 := join (a:=1) (n:=192) (m:=96) (z:=287) (w:=891) s20743x0_1 s20743x1_2
private theorem p20743x0_1 : Sum (page 20743) 0 32 44418 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20743x1_2 : Sum (page 20743) 32 32 (-35825) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20743x2_3 : Sum (page 20743) 64 32 (-45710) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20743x1_3 : Sum (page 20743) 32 64 (-81535) := join (a:=32) (n:=32) (m:=32) (z:=(-35825)) (w:=(-45710)) p20743x1_2 p20743x2_3
private theorem p20743x0_3 : Sum (page 20743) 0 96 (-37117) := join (a:=0) (n:=32) (m:=64) (z:=44418) (w:=(-81535)) p20743x0_1 p20743x1_3
private theorem p20743x3_4 : Sum (page 20743) 96 32 32424 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20743x4_5 : Sum (page 20743) 128 32 4783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20743x5_6 : Sum (page 20743) 160 3 8237 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20743x4_6 : Sum (page 20743) 128 35 13020 := join (a:=128) (n:=32) (m:=3) (z:=4783) (w:=8237) p20743x4_5 p20743x5_6
private theorem p20743x3_6 : Sum (page 20743) 96 67 45444 := join (a:=96) (n:=32) (m:=35) (z:=32424) (w:=13020) p20743x3_4 p20743x4_6
private theorem p20743x0_6 : Sum (page 20743) 0 163 8327 := join (a:=0) (n:=96) (m:=67) (z:=(-37117)) (w:=45444) p20743x0_3 p20743x3_6
private theorem r20743 : Mixed 20743 20744 := rect_one (certify (K:=288) (blocks:=163) (s:=1178) (t:=8327) (by decide +kernel) s20743x0_2 p20743x0_6 (by decide +kernel))
private theorem g20743 : Mixed 20744 20747 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s20747x0_1 : Sum (candidate 20747) 1 192 256 := checked (by decide +kernel)
private theorem s20747x1_2 : Sum (candidate 20747) 193 96 869 := checked (by decide +kernel)
private theorem s20747x0_2 : Sum (candidate 20747) 1 288 1125 := join (a:=1) (n:=192) (m:=96) (z:=256) (w:=869) s20747x0_1 s20747x1_2
private theorem p20747x0_1 : Sum (page 20747) 0 32 44380 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20747x1_2 : Sum (page 20747) 32 32 (-35807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20747x2_3 : Sum (page 20747) 64 32 (-45617) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20747x1_3 : Sum (page 20747) 32 64 (-81424) := join (a:=32) (n:=32) (m:=32) (z:=(-35807)) (w:=(-45617)) p20747x1_2 p20747x2_3
private theorem p20747x0_3 : Sum (page 20747) 0 96 (-37044) := join (a:=0) (n:=32) (m:=64) (z:=44380) (w:=(-81424)) p20747x0_1 p20747x1_3
private theorem p20747x3_4 : Sum (page 20747) 96 32 32394 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20747x4_5 : Sum (page 20747) 128 32 4810 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20747x5_6 : Sum (page 20747) 160 3 8220 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20747x4_6 : Sum (page 20747) 128 35 13030 := join (a:=128) (n:=32) (m:=3) (z:=4810) (w:=8220) p20747x4_5 p20747x5_6
private theorem p20747x3_6 : Sum (page 20747) 96 67 45424 := join (a:=96) (n:=32) (m:=35) (z:=32394) (w:=13030) p20747x3_4 p20747x4_6
private theorem p20747x0_6 : Sum (page 20747) 0 163 8380 := join (a:=0) (n:=96) (m:=67) (z:=(-37044)) (w:=45424) p20747x0_3 p20747x3_6
private theorem r20747 : Mixed 20747 20748 := rect_one (certify (K:=288) (blocks:=163) (s:=1125) (t:=8380) (by decide +kernel) s20747x0_2 p20747x0_6 (by decide +kernel))
private theorem g20747 : Mixed 20748 20749 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s20749x0_1 : Sum (candidate 20749) 1 192 299 := checked (by decide +kernel)
private theorem s20749x1_2 : Sum (candidate 20749) 193 96 839 := checked (by decide +kernel)
private theorem s20749x0_2 : Sum (candidate 20749) 1 288 1138 := join (a:=1) (n:=192) (m:=96) (z:=299) (w:=839) s20749x0_1 s20749x1_2
private theorem p20749x0_1 : Sum (page 20749) 0 32 44306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20749x1_2 : Sum (page 20749) 32 32 (-35739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20749x2_3 : Sum (page 20749) 64 32 (-45624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20749x1_3 : Sum (page 20749) 32 64 (-81363) := join (a:=32) (n:=32) (m:=32) (z:=(-35739)) (w:=(-45624)) p20749x1_2 p20749x2_3
private theorem p20749x0_3 : Sum (page 20749) 0 96 (-37057) := join (a:=0) (n:=32) (m:=64) (z:=44306) (w:=(-81363)) p20749x0_1 p20749x1_3
private theorem p20749x3_4 : Sum (page 20749) 96 32 32411 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20749x4_5 : Sum (page 20749) 128 32 4810 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20749x5_6 : Sum (page 20749) 160 3 8203 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20749x4_6 : Sum (page 20749) 128 35 13013 := join (a:=128) (n:=32) (m:=3) (z:=4810) (w:=8203) p20749x4_5 p20749x5_6
private theorem p20749x3_6 : Sum (page 20749) 96 67 45424 := join (a:=96) (n:=32) (m:=35) (z:=32411) (w:=13013) p20749x3_4 p20749x4_6
private theorem p20749x0_6 : Sum (page 20749) 0 163 8367 := join (a:=0) (n:=96) (m:=67) (z:=(-37057)) (w:=45424) p20749x0_3 p20749x3_6
private theorem r20749 : Mixed 20749 20750 := rect_one (certify (K:=288) (blocks:=163) (s:=1138) (t:=8367) (by decide +kernel) s20749x0_2 p20749x0_6 (by decide +kernel))
private theorem g20749 : Mixed 20750 20753 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s20753x0_1 : Sum (candidate 20753) 1 192 330 := checked (by decide +kernel)
private theorem s20753x1_2 : Sum (candidate 20753) 193 96 804 := checked (by decide +kernel)
private theorem s20753x0_2 : Sum (candidate 20753) 1 288 1134 := join (a:=1) (n:=192) (m:=96) (z:=330) (w:=804) s20753x0_1 s20753x1_2
private theorem p20753x0_1 : Sum (page 20753) 0 32 44401 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20753x1_2 : Sum (page 20753) 32 32 (-35766) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20753x2_3 : Sum (page 20753) 64 32 (-45619) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20753x1_3 : Sum (page 20753) 32 64 (-81385) := join (a:=32) (n:=32) (m:=32) (z:=(-35766)) (w:=(-45619)) p20753x1_2 p20753x2_3
private theorem p20753x0_3 : Sum (page 20753) 0 96 (-36984) := join (a:=0) (n:=32) (m:=64) (z:=44401) (w:=(-81385)) p20753x0_1 p20753x1_3
private theorem p20753x3_4 : Sum (page 20753) 96 32 32428 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20753x4_5 : Sum (page 20753) 128 32 4723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20753x5_6 : Sum (page 20753) 160 3 8204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20753x4_6 : Sum (page 20753) 128 35 12927 := join (a:=128) (n:=32) (m:=3) (z:=4723) (w:=8204) p20753x4_5 p20753x5_6
private theorem p20753x3_6 : Sum (page 20753) 96 67 45355 := join (a:=96) (n:=32) (m:=35) (z:=32428) (w:=12927) p20753x3_4 p20753x4_6
private theorem p20753x0_6 : Sum (page 20753) 0 163 8371 := join (a:=0) (n:=96) (m:=67) (z:=(-36984)) (w:=45355) p20753x0_3 p20753x3_6
private theorem r20753 : Mixed 20753 20754 := rect_one (certify (K:=288) (blocks:=163) (s:=1134) (t:=8371) (by decide +kernel) s20753x0_2 p20753x0_6 (by decide +kernel))
private theorem g20753 : Mixed 20754 20759 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s20759x0_1 : Sum (candidate 20759) 1 192 366 := checked (by decide +kernel)
private theorem s20759x1_2 : Sum (candidate 20759) 193 96 820 := checked (by decide +kernel)
private theorem s20759x0_2 : Sum (candidate 20759) 1 288 1186 := join (a:=1) (n:=192) (m:=96) (z:=366) (w:=820) s20759x0_1 s20759x1_2
private theorem p20759x0_1 : Sum (page 20759) 0 32 44307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20759x1_2 : Sum (page 20759) 32 32 (-35693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20759x2_3 : Sum (page 20759) 64 32 (-45616) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20759x1_3 : Sum (page 20759) 32 64 (-81309) := join (a:=32) (n:=32) (m:=32) (z:=(-35693)) (w:=(-45616)) p20759x1_2 p20759x2_3
private theorem p20759x0_3 : Sum (page 20759) 0 96 (-37002) := join (a:=0) (n:=32) (m:=64) (z:=44307) (w:=(-81309)) p20759x0_1 p20759x1_3
private theorem p20759x3_4 : Sum (page 20759) 96 32 32365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20759x4_5 : Sum (page 20759) 128 32 4757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20759x5_6 : Sum (page 20759) 160 3 8199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20759x4_6 : Sum (page 20759) 128 35 12956 := join (a:=128) (n:=32) (m:=3) (z:=4757) (w:=8199) p20759x4_5 p20759x5_6
private theorem p20759x3_6 : Sum (page 20759) 96 67 45321 := join (a:=96) (n:=32) (m:=35) (z:=32365) (w:=12956) p20759x3_4 p20759x4_6
private theorem p20759x0_6 : Sum (page 20759) 0 163 8319 := join (a:=0) (n:=96) (m:=67) (z:=(-37002)) (w:=45321) p20759x0_3 p20759x3_6
private theorem r20759 : Mixed 20759 20760 := rect_one (certify (K:=288) (blocks:=163) (s:=1186) (t:=8319) (by decide +kernel) s20759x0_2 p20759x0_6 (by decide +kernel))
private theorem g20759 : Mixed 20760 20771 := from_sparse (skip_interval (n:=11) (w:=0x80620098080a040d8081a08) (by decide +kernel))
private theorem s20771x0_1 : Sum (candidate 20771) 1 192 195 := checked (by decide +kernel)
private theorem s20771x1_2 : Sum (candidate 20771) 193 96 932 := checked (by decide +kernel)
private theorem s20771x0_2 : Sum (candidate 20771) 1 288 1127 := join (a:=1) (n:=192) (m:=96) (z:=195) (w:=932) s20771x0_1 s20771x1_2
private theorem p20771x0_1 : Sum (page 20771) 0 32 44323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20771x1_2 : Sum (page 20771) 32 32 (-35728) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20771x2_3 : Sum (page 20771) 64 32 (-45657) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20771x1_3 : Sum (page 20771) 32 64 (-81385) := join (a:=32) (n:=32) (m:=32) (z:=(-35728)) (w:=(-45657)) p20771x1_2 p20771x2_3
private theorem p20771x0_3 : Sum (page 20771) 0 96 (-37062) := join (a:=0) (n:=32) (m:=64) (z:=44323) (w:=(-81385)) p20771x0_1 p20771x1_3
private theorem p20771x3_4 : Sum (page 20771) 96 32 32387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20771x4_5 : Sum (page 20771) 128 32 4828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20771x5_6 : Sum (page 20771) 160 3 8225 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20771x4_6 : Sum (page 20771) 128 35 13053 := join (a:=128) (n:=32) (m:=3) (z:=4828) (w:=8225) p20771x4_5 p20771x5_6
private theorem p20771x3_6 : Sum (page 20771) 96 67 45440 := join (a:=96) (n:=32) (m:=35) (z:=32387) (w:=13053) p20771x3_4 p20771x4_6
private theorem p20771x0_6 : Sum (page 20771) 0 163 8378 := join (a:=0) (n:=96) (m:=67) (z:=(-37062)) (w:=45440) p20771x0_3 p20771x3_6
private theorem r20771 : Mixed 20771 20772 := rect_one (certify (K:=288) (blocks:=163) (s:=1127) (t:=8378) (by decide +kernel) s20771x0_2 p20771x0_6 (by decide +kernel))
private theorem g20771 : Mixed 20772 20773 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s20773x0_1 : Sum (candidate 20773) 1 192 197 := checked (by decide +kernel)
private theorem s20773x1_2 : Sum (candidate 20773) 193 96 929 := checked (by decide +kernel)
private theorem s20773x0_2 : Sum (candidate 20773) 1 288 1126 := join (a:=1) (n:=192) (m:=96) (z:=197) (w:=929) s20773x0_1 s20773x1_2
private theorem p20773x0_1 : Sum (page 20773) 0 32 44269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20773x1_2 : Sum (page 20773) 32 32 (-35708) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20773x2_3 : Sum (page 20773) 64 32 (-45632) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20773x1_3 : Sum (page 20773) 32 64 (-81340) := join (a:=32) (n:=32) (m:=32) (z:=(-35708)) (w:=(-45632)) p20773x1_2 p20773x2_3
private theorem p20773x0_3 : Sum (page 20773) 0 96 (-37071) := join (a:=0) (n:=32) (m:=64) (z:=44269) (w:=(-81340)) p20773x0_1 p20773x1_3
private theorem p20773x3_4 : Sum (page 20773) 96 32 32389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20773x4_5 : Sum (page 20773) 128 32 4855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20773x5_6 : Sum (page 20773) 160 3 8206 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20773x4_6 : Sum (page 20773) 128 35 13061 := join (a:=128) (n:=32) (m:=3) (z:=4855) (w:=8206) p20773x4_5 p20773x5_6
private theorem p20773x3_6 : Sum (page 20773) 96 67 45450 := join (a:=96) (n:=32) (m:=35) (z:=32389) (w:=13061) p20773x3_4 p20773x4_6
private theorem p20773x0_6 : Sum (page 20773) 0 163 8379 := join (a:=0) (n:=96) (m:=67) (z:=(-37071)) (w:=45450) p20773x0_3 p20773x3_6
private theorem r20773 : Mixed 20773 20774 := rect_one (certify (K:=288) (blocks:=163) (s:=1126) (t:=8379) (by decide +kernel) s20773x0_2 p20773x0_6 (by decide +kernel))
private theorem g20773 : Mixed 20774 20789 := from_sparse (skip_interval (n:=15) (w:=0x100602028400e02048101602278200602) (by decide +kernel))
private theorem s20789x0_1 : Sum (candidate 20789) 1 192 254 := checked (by decide +kernel)
private theorem s20789x1_2 : Sum (candidate 20789) 193 96 899 := checked (by decide +kernel)
private theorem s20789x0_2 : Sum (candidate 20789) 1 288 1153 := join (a:=1) (n:=192) (m:=96) (z:=254) (w:=899) s20789x0_1 s20789x1_2
private theorem p20789x0_1 : Sum (page 20789) 0 32 44266 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20789x1_2 : Sum (page 20789) 32 32 (-35719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20789x2_3 : Sum (page 20789) 64 32 (-45543) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20789x1_3 : Sum (page 20789) 32 64 (-81262) := join (a:=32) (n:=32) (m:=32) (z:=(-35719)) (w:=(-45543)) p20789x1_2 p20789x2_3
private theorem p20789x0_3 : Sum (page 20789) 0 96 (-36996) := join (a:=0) (n:=32) (m:=64) (z:=44266) (w:=(-81262)) p20789x0_1 p20789x1_3
private theorem p20789x3_4 : Sum (page 20789) 96 32 32323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20789x4_5 : Sum (page 20789) 128 32 4819 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20789x5_6 : Sum (page 20789) 160 3 8206 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20789x4_6 : Sum (page 20789) 128 35 13025 := join (a:=128) (n:=32) (m:=3) (z:=4819) (w:=8206) p20789x4_5 p20789x5_6
private theorem p20789x3_6 : Sum (page 20789) 96 67 45348 := join (a:=96) (n:=32) (m:=35) (z:=32323) (w:=13025) p20789x3_4 p20789x4_6
private theorem p20789x0_6 : Sum (page 20789) 0 163 8352 := join (a:=0) (n:=96) (m:=67) (z:=(-36996)) (w:=45348) p20789x0_3 p20789x3_6
private theorem r20789 : Mixed 20789 20790 := rect_one (certify (K:=288) (blocks:=163) (s:=1153) (t:=8352) (by decide +kernel) s20789x0_2 p20789x0_6 (by decide +kernel))
private theorem g20789 : Mixed 20790 20807 := from_sparse (skip_interval (n:=17) (w:=0x2018108e02059001202038100a02018202202) (by decide +kernel))
private theorem s20807x0_1 : Sum (candidate 20807) 1 192 396 := checked (by decide +kernel)
private theorem s20807x1_2 : Sum (candidate 20807) 193 95 822 := checked (by decide +kernel)
private theorem s20807x0_2 : Sum (candidate 20807) 1 287 1218 := join (a:=1) (n:=192) (m:=95) (z:=396) (w:=822) s20807x0_1 s20807x1_2
private theorem p20807x0_1 : Sum (page 20807) 0 32 44273 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20807x1_2 : Sum (page 20807) 32 32 (-35652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20807x2_3 : Sum (page 20807) 64 32 (-45603) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20807x1_3 : Sum (page 20807) 32 64 (-81255) := join (a:=32) (n:=32) (m:=32) (z:=(-35652)) (w:=(-45603)) p20807x1_2 p20807x2_3
private theorem p20807x0_3 : Sum (page 20807) 0 96 (-36982) := join (a:=0) (n:=32) (m:=64) (z:=44273) (w:=(-81255)) p20807x0_1 p20807x1_3
private theorem p20807x3_4 : Sum (page 20807) 96 32 32289 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20807x4_5 : Sum (page 20807) 128 32 4749 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20807x5_6 : Sum (page 20807) 160 3 8198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20807x4_6 : Sum (page 20807) 128 35 12947 := join (a:=128) (n:=32) (m:=3) (z:=4749) (w:=8198) p20807x4_5 p20807x5_6
private theorem p20807x3_6 : Sum (page 20807) 96 67 45236 := join (a:=96) (n:=32) (m:=35) (z:=32289) (w:=12947) p20807x3_4 p20807x4_6
private theorem p20807x0_6 : Sum (page 20807) 0 163 8254 := join (a:=0) (n:=96) (m:=67) (z:=(-36982)) (w:=45236) p20807x0_3 p20807x3_6
private theorem r20807 : Mixed 20807 20808 := rect_one (certify (K:=287) (blocks:=163) (s:=1218) (t:=8254) (by decide +kernel) s20807x0_2 p20807x0_6 (by decide +kernel))
private theorem g20807 : Mixed 20808 20809 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s20809x0_1 : Sum (candidate 20809) 1 192 314 := checked (by decide +kernel)
private theorem s20809x1_2 : Sum (candidate 20809) 193 95 852 := checked (by decide +kernel)
private theorem s20809x0_2 : Sum (candidate 20809) 1 287 1166 := join (a:=1) (n:=192) (m:=95) (z:=314) (w:=852) s20809x0_1 s20809x1_2
private theorem p20809x0_1 : Sum (page 20809) 0 32 44262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20809x1_2 : Sum (page 20809) 32 32 (-35694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20809x2_3 : Sum (page 20809) 64 32 (-45549) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20809x1_3 : Sum (page 20809) 32 64 (-81243) := join (a:=32) (n:=32) (m:=32) (z:=(-35694)) (w:=(-45549)) p20809x1_2 p20809x2_3
private theorem p20809x0_3 : Sum (page 20809) 0 96 (-36981) := join (a:=0) (n:=32) (m:=64) (z:=44262) (w:=(-81243)) p20809x0_1 p20809x1_3
private theorem p20809x3_4 : Sum (page 20809) 96 32 32314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20809x4_5 : Sum (page 20809) 128 32 4779 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20809x5_6 : Sum (page 20809) 160 3 8194 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20809x4_6 : Sum (page 20809) 128 35 12973 := join (a:=128) (n:=32) (m:=3) (z:=4779) (w:=8194) p20809x4_5 p20809x5_6
private theorem p20809x3_6 : Sum (page 20809) 96 67 45287 := join (a:=96) (n:=32) (m:=35) (z:=32314) (w:=12973) p20809x3_4 p20809x4_6
private theorem p20809x0_6 : Sum (page 20809) 0 163 8306 := join (a:=0) (n:=96) (m:=67) (z:=(-36981)) (w:=45287) p20809x0_3 p20809x3_6
private theorem r20809 : Mixed 20809 20810 := rect_one (certify (K:=287) (blocks:=163) (s:=1166) (t:=8306) (by decide +kernel) s20809x0_2 p20809x0_6 (by decide +kernel))
private theorem g20809 : Mixed 20810 20849 := from_sparse (skip_interval (n:=39) (w:=0x400602028102602018200e02218101202298804a020181076020c820060217810da02288400a02068100602) (by decide +kernel))
private theorem s20849x0_1 : Sum (candidate 20849) 1 192 120 := checked (by decide +kernel)
private theorem s20849x1_2 : Sum (candidate 20849) 193 95 831 := checked (by decide +kernel)
private theorem s20849x0_2 : Sum (candidate 20849) 1 287 951 := join (a:=1) (n:=192) (m:=95) (z:=120) (w:=831) s20849x0_1 s20849x1_2
private theorem p20849x0_1 : Sum (page 20849) 0 32 44146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20849x1_2 : Sum (page 20849) 32 32 (-35594) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20849x2_3 : Sum (page 20849) 64 32 (-45344) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20849x1_3 : Sum (page 20849) 32 64 (-80938) := join (a:=32) (n:=32) (m:=32) (z:=(-35594)) (w:=(-45344)) p20849x1_2 p20849x2_3
private theorem p20849x0_3 : Sum (page 20849) 0 96 (-36792) := join (a:=0) (n:=32) (m:=64) (z:=44146) (w:=(-80938)) p20849x0_1 p20849x1_3
private theorem p20849x3_4 : Sum (page 20849) 96 32 32287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20849x4_5 : Sum (page 20849) 128 32 4843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20849x5_6 : Sum (page 20849) 160 3 8183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20849x4_6 : Sum (page 20849) 128 35 13026 := join (a:=128) (n:=32) (m:=3) (z:=4843) (w:=8183) p20849x4_5 p20849x5_6
private theorem p20849x3_6 : Sum (page 20849) 96 67 45313 := join (a:=96) (n:=32) (m:=35) (z:=32287) (w:=13026) p20849x3_4 p20849x4_6
private theorem p20849x0_6 : Sum (page 20849) 0 163 8521 := join (a:=0) (n:=96) (m:=67) (z:=(-36792)) (w:=45313) p20849x0_3 p20849x3_6
private theorem r20849 : Mixed 20849 20850 := rect_one (certify (K:=287) (blocks:=163) (s:=951) (t:=8521) (by decide +kernel) s20849x0_2 p20849x0_6 (by decide +kernel))
private theorem g20849 : Mixed 20850 20857 := from_sparse (skip_interval (n:=7) (w:=0x200a02048103a02) (by decide +kernel))
private theorem s20857x0_1 : Sum (candidate 20857) 1 192 251 := checked (by decide +kernel)
private theorem s20857x1_2 : Sum (candidate 20857) 193 95 926 := checked (by decide +kernel)
private theorem s20857x0_2 : Sum (candidate 20857) 1 287 1177 := join (a:=1) (n:=192) (m:=95) (z:=251) (w:=926) s20857x0_1 s20857x1_2
private theorem p20857x0_1 : Sum (page 20857) 0 32 44121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20857x1_2 : Sum (page 20857) 32 32 (-35617) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20857x2_3 : Sum (page 20857) 64 32 (-45398) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20857x1_3 : Sum (page 20857) 32 64 (-81015) := join (a:=32) (n:=32) (m:=32) (z:=(-35617)) (w:=(-45398)) p20857x1_2 p20857x2_3
private theorem p20857x0_3 : Sum (page 20857) 0 96 (-36894) := join (a:=0) (n:=32) (m:=64) (z:=44121) (w:=(-81015)) p20857x0_1 p20857x1_3
private theorem p20857x3_4 : Sum (page 20857) 96 32 32214 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20857x4_5 : Sum (page 20857) 128 32 4792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20857x5_6 : Sum (page 20857) 160 3 8183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20857x4_6 : Sum (page 20857) 128 35 12975 := join (a:=128) (n:=32) (m:=3) (z:=4792) (w:=8183) p20857x4_5 p20857x5_6
private theorem p20857x3_6 : Sum (page 20857) 96 67 45189 := join (a:=96) (n:=32) (m:=35) (z:=32214) (w:=12975) p20857x3_4 p20857x4_6
private theorem p20857x0_6 : Sum (page 20857) 0 163 8295 := join (a:=0) (n:=96) (m:=67) (z:=(-36894)) (w:=45189) p20857x0_3 p20857x3_6
private theorem r20857 : Mixed 20857 20858 := rect_one (certify (K:=287) (blocks:=163) (s:=1177) (t:=8295) (by decide +kernel) s20857x0_2 p20857x0_6 (by decide +kernel))
private theorem g20857 : Mixed 20858 20873 := from_sparse (skip_interval (n:=15) (w:=0x203602148100e0201a003e020b8100602) (by decide +kernel))
private theorem s20873x0_1 : Sum (candidate 20873) 1 192 272 := checked (by decide +kernel)
private theorem s20873x1_2 : Sum (candidate 20873) 193 95 862 := checked (by decide +kernel)
private theorem s20873x0_2 : Sum (candidate 20873) 1 287 1134 := join (a:=1) (n:=192) (m:=95) (z:=272) (w:=862) s20873x0_1 s20873x1_2
private theorem p20873x0_1 : Sum (page 20873) 0 32 44205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20873x1_2 : Sum (page 20873) 32 32 (-35627) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20873x2_3 : Sum (page 20873) 64 32 (-45413) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20873x1_3 : Sum (page 20873) 32 64 (-81040) := join (a:=32) (n:=32) (m:=32) (z:=(-35627)) (w:=(-45413)) p20873x1_2 p20873x2_3
private theorem p20873x0_3 : Sum (page 20873) 0 96 (-36835) := join (a:=0) (n:=32) (m:=64) (z:=44205) (w:=(-81040)) p20873x0_1 p20873x1_3
private theorem p20873x3_4 : Sum (page 20873) 96 32 32222 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20873x4_5 : Sum (page 20873) 128 32 4761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20873x5_6 : Sum (page 20873) 160 3 8190 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20873x4_6 : Sum (page 20873) 128 35 12951 := join (a:=128) (n:=32) (m:=3) (z:=4761) (w:=8190) p20873x4_5 p20873x5_6
private theorem p20873x3_6 : Sum (page 20873) 96 67 45173 := join (a:=96) (n:=32) (m:=35) (z:=32222) (w:=12951) p20873x3_4 p20873x4_6
private theorem p20873x0_6 : Sum (page 20873) 0 163 8338 := join (a:=0) (n:=96) (m:=67) (z:=(-36835)) (w:=45173) p20873x0_3 p20873x3_6
private theorem r20873 : Mixed 20873 20874 := rect_one (certify (K:=287) (blocks:=163) (s:=1134) (t:=8338) (by decide +kernel) s20873x0_2 p20873x0_6 (by decide +kernel))
private theorem g20873 : Mixed 20874 20879 := from_sparse (skip_interval (n:=5) (w:=0x201810fa02) (by decide +kernel))
private theorem s20879x0_1 : Sum (candidate 20879) 1 192 256 := checked (by decide +kernel)
private theorem s20879x1_2 : Sum (candidate 20879) 193 94 885 := checked (by decide +kernel)
private theorem s20879x0_2 : Sum (candidate 20879) 1 286 1141 := join (a:=1) (n:=192) (m:=94) (z:=256) (w:=885) s20879x0_1 s20879x1_2
private theorem p20879x0_1 : Sum (page 20879) 0 32 44097 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20879x1_2 : Sum (page 20879) 32 32 (-35551) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20879x2_3 : Sum (page 20879) 64 32 (-45344) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20879x1_3 : Sum (page 20879) 32 64 (-80895) := join (a:=32) (n:=32) (m:=32) (z:=(-35551)) (w:=(-45344)) p20879x1_2 p20879x2_3
private theorem p20879x0_3 : Sum (page 20879) 0 96 (-36798) := join (a:=0) (n:=32) (m:=64) (z:=44097) (w:=(-80895)) p20879x0_1 p20879x1_3
private theorem p20879x3_4 : Sum (page 20879) 96 32 32235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20879x4_5 : Sum (page 20879) 128 32 4692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20879x5_6 : Sum (page 20879) 160 3 8169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20879x4_6 : Sum (page 20879) 128 35 12861 := join (a:=128) (n:=32) (m:=3) (z:=4692) (w:=8169) p20879x4_5 p20879x5_6
private theorem p20879x3_6 : Sum (page 20879) 96 67 45096 := join (a:=96) (n:=32) (m:=35) (z:=32235) (w:=12861) p20879x3_4 p20879x4_6
private theorem p20879x0_6 : Sum (page 20879) 0 163 8298 := join (a:=0) (n:=96) (m:=67) (z:=(-36798)) (w:=45096) p20879x0_3 p20879x3_6
private theorem r20879 : Mixed 20879 20880 := rect_one (certify (K:=286) (blocks:=163) (s:=1141) (t:=8298) (by decide +kernel) s20879x0_2 p20879x0_6 (by decide +kernel))
private theorem g20879 : Mixed 20880 20887 := from_sparse (skip_interval (n:=7) (w:=0x80a04018080e10) (by decide +kernel))
private theorem s20887x0_1 : Sum (candidate 20887) 1 192 300 := checked (by decide +kernel)
private theorem s20887x1_2 : Sum (candidate 20887) 193 94 876 := checked (by decide +kernel)
private theorem s20887x0_2 : Sum (candidate 20887) 1 286 1176 := join (a:=1) (n:=192) (m:=94) (z:=300) (w:=876) s20887x0_1 s20887x1_2
private theorem p20887x0_1 : Sum (page 20887) 0 32 44087 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20887x1_2 : Sum (page 20887) 32 32 (-35507) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20887x2_3 : Sum (page 20887) 64 32 (-45332) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20887x1_3 : Sum (page 20887) 32 64 (-80839) := join (a:=32) (n:=32) (m:=32) (z:=(-35507)) (w:=(-45332)) p20887x1_2 p20887x2_3
private theorem p20887x0_3 : Sum (page 20887) 0 96 (-36752) := join (a:=0) (n:=32) (m:=64) (z:=44087) (w:=(-80839)) p20887x0_1 p20887x1_3
private theorem p20887x3_4 : Sum (page 20887) 96 32 32131 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20887x4_5 : Sum (page 20887) 128 32 4708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20887x5_6 : Sum (page 20887) 160 3 8176 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20887x4_6 : Sum (page 20887) 128 35 12884 := join (a:=128) (n:=32) (m:=3) (z:=4708) (w:=8176) p20887x4_5 p20887x5_6
private theorem p20887x3_6 : Sum (page 20887) 96 67 45015 := join (a:=96) (n:=32) (m:=35) (z:=32131) (w:=12884) p20887x3_4 p20887x4_6
private theorem p20887x0_6 : Sum (page 20887) 0 163 8263 := join (a:=0) (n:=96) (m:=67) (z:=(-36752)) (w:=45015) p20887x0_3 p20887x3_6
private theorem r20887 : Mixed 20887 20888 := rect_one (certify (K:=286) (blocks:=163) (s:=1176) (t:=8263) (by decide +kernel) s20887x0_2 p20887x0_6 (by decide +kernel))
private theorem g20887 : Mixed 20888 20897 := from_sparse (skip_interval (n:=9) (w:=0x20018082204068081208) (by decide +kernel))
private theorem s20897x0_1 : Sum (candidate 20897) 1 192 230 := checked (by decide +kernel)
private theorem s20897x1_2 : Sum (candidate 20897) 193 94 907 := checked (by decide +kernel)
private theorem s20897x0_2 : Sum (candidate 20897) 1 286 1137 := join (a:=1) (n:=192) (m:=94) (z:=230) (w:=907) s20897x0_1 s20897x1_2
private theorem p20897x0_1 : Sum (page 20897) 0 32 44098 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20897x1_2 : Sum (page 20897) 32 32 (-35578) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20897x2_3 : Sum (page 20897) 64 32 (-45383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20897x1_3 : Sum (page 20897) 32 64 (-80961) := join (a:=32) (n:=32) (m:=32) (z:=(-35578)) (w:=(-45383)) p20897x1_2 p20897x2_3
private theorem p20897x0_3 : Sum (page 20897) 0 96 (-36863) := join (a:=0) (n:=32) (m:=64) (z:=44098) (w:=(-80961)) p20897x0_1 p20897x1_3
private theorem p20897x3_4 : Sum (page 20897) 96 32 32201 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20897x4_5 : Sum (page 20897) 128 32 4815 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20897x5_6 : Sum (page 20897) 160 3 8149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20897x4_6 : Sum (page 20897) 128 35 12964 := join (a:=128) (n:=32) (m:=3) (z:=4815) (w:=8149) p20897x4_5 p20897x5_6
private theorem p20897x3_6 : Sum (page 20897) 96 67 45165 := join (a:=96) (n:=32) (m:=35) (z:=32201) (w:=12964) p20897x3_4 p20897x4_6
private theorem p20897x0_6 : Sum (page 20897) 0 163 8302 := join (a:=0) (n:=96) (m:=67) (z:=(-36863)) (w:=45165) p20897x0_3 p20897x3_6
private theorem r20897 : Mixed 20897 20898 := rect_one (certify (K:=286) (blocks:=163) (s:=1137) (t:=8302) (by decide +kernel) s20897x0_2 p20897x0_6 (by decide +kernel))
private theorem g20897 : Mixed 20898 20899 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s20899x0_1 : Sum (candidate 20899) 1 192 256 := checked (by decide +kernel)
private theorem s20899x1_2 : Sum (candidate 20899) 193 94 918 := checked (by decide +kernel)
private theorem s20899x0_2 : Sum (candidate 20899) 1 286 1174 := join (a:=1) (n:=192) (m:=94) (z:=256) (w:=918) s20899x0_1 s20899x1_2
private theorem p20899x0_1 : Sum (page 20899) 0 32 44049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20899x1_2 : Sum (page 20899) 32 32 (-35514) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20899x2_3 : Sum (page 20899) 64 32 (-45416) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20899x1_3 : Sum (page 20899) 32 64 (-80930) := join (a:=32) (n:=32) (m:=32) (z:=(-35514)) (w:=(-45416)) p20899x1_2 p20899x2_3
private theorem p20899x0_3 : Sum (page 20899) 0 96 (-36881) := join (a:=0) (n:=32) (m:=64) (z:=44049) (w:=(-80930)) p20899x0_1 p20899x1_3
private theorem p20899x3_4 : Sum (page 20899) 96 32 32163 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20899x4_5 : Sum (page 20899) 128 32 4831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20899x5_6 : Sum (page 20899) 160 3 8152 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20899x4_6 : Sum (page 20899) 128 35 12983 := join (a:=128) (n:=32) (m:=3) (z:=4831) (w:=8152) p20899x4_5 p20899x5_6
private theorem p20899x3_6 : Sum (page 20899) 96 67 45146 := join (a:=96) (n:=32) (m:=35) (z:=32163) (w:=12983) p20899x3_4 p20899x4_6
private theorem p20899x0_6 : Sum (page 20899) 0 163 8265 := join (a:=0) (n:=96) (m:=67) (z:=(-36881)) (w:=45146) p20899x0_3 p20899x3_6
private theorem r20899 : Mixed 20899 20900 := rect_one (certify (K:=286) (blocks:=163) (s:=1174) (t:=8265) (by decide +kernel) s20899x0_2 p20899x0_6 (by decide +kernel))
private theorem g20899 : Mixed 20900 20903 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s20903x0_1 : Sum (candidate 20903) 1 192 182 := checked (by decide +kernel)
private theorem s20903x1_2 : Sum (candidate 20903) 193 94 925 := checked (by decide +kernel)
private theorem s20903x0_2 : Sum (candidate 20903) 1 286 1107 := join (a:=1) (n:=192) (m:=94) (z:=182) (w:=925) s20903x0_1 s20903x1_2
private theorem p20903x0_1 : Sum (page 20903) 0 32 44053 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20903x1_2 : Sum (page 20903) 32 32 (-35454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20903x2_3 : Sum (page 20903) 64 32 (-45401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20903x1_3 : Sum (page 20903) 32 64 (-80855) := join (a:=32) (n:=32) (m:=32) (z:=(-35454)) (w:=(-45401)) p20903x1_2 p20903x2_3
private theorem p20903x0_3 : Sum (page 20903) 0 96 (-36802) := join (a:=0) (n:=32) (m:=64) (z:=44053) (w:=(-80855)) p20903x0_1 p20903x1_3
private theorem p20903x3_4 : Sum (page 20903) 96 32 32159 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20903x4_5 : Sum (page 20903) 128 32 4825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20903x5_6 : Sum (page 20903) 160 3 8150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20903x4_6 : Sum (page 20903) 128 35 12975 := join (a:=128) (n:=32) (m:=3) (z:=4825) (w:=8150) p20903x4_5 p20903x5_6
private theorem p20903x3_6 : Sum (page 20903) 96 67 45134 := join (a:=96) (n:=32) (m:=35) (z:=32159) (w:=12975) p20903x3_4 p20903x4_6
private theorem p20903x0_6 : Sum (page 20903) 0 163 8332 := join (a:=0) (n:=96) (m:=67) (z:=(-36802)) (w:=45134) p20903x0_3 p20903x3_6
private theorem r20903 : Mixed 20903 20904 := rect_one (certify (K:=286) (blocks:=163) (s:=1107) (t:=8332) (by decide +kernel) s20903x0_2 p20903x0_6 (by decide +kernel))
private theorem g20903 : Mixed 20904 20921 := from_sparse (skip_interval (n:=17) (w:=0x8018081a04028080610058080e04048080a08) (by decide +kernel))
private theorem s20921x0_1 : Sum (candidate 20921) 1 192 334 := checked (by decide +kernel)
private theorem s20921x1_2 : Sum (candidate 20921) 193 94 817 := checked (by decide +kernel)
private theorem s20921x0_2 : Sum (candidate 20921) 1 286 1151 := join (a:=1) (n:=192) (m:=94) (z:=334) (w:=817) s20921x0_1 s20921x1_2
private theorem p20921x0_1 : Sum (page 20921) 0 32 43985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20921x1_2 : Sum (page 20921) 32 32 (-35455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20921x2_3 : Sum (page 20921) 64 32 (-45297) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20921x1_3 : Sum (page 20921) 32 64 (-80752) := join (a:=32) (n:=32) (m:=32) (z:=(-35455)) (w:=(-45297)) p20921x1_2 p20921x2_3
private theorem p20921x0_3 : Sum (page 20921) 0 96 (-36767) := join (a:=0) (n:=32) (m:=64) (z:=43985) (w:=(-80752)) p20921x0_1 p20921x1_3
private theorem p20921x3_4 : Sum (page 20921) 96 32 32141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20921x4_5 : Sum (page 20921) 128 32 4759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20921x5_6 : Sum (page 20921) 160 3 8155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20921x4_6 : Sum (page 20921) 128 35 12914 := join (a:=128) (n:=32) (m:=3) (z:=4759) (w:=8155) p20921x4_5 p20921x5_6
private theorem p20921x3_6 : Sum (page 20921) 96 67 45055 := join (a:=96) (n:=32) (m:=35) (z:=32141) (w:=12914) p20921x3_4 p20921x4_6
private theorem p20921x0_6 : Sum (page 20921) 0 163 8288 := join (a:=0) (n:=96) (m:=67) (z:=(-36767)) (w:=45055) p20921x0_3 p20921x3_6
private theorem r20921 : Mixed 20921 20922 := rect_one (certify (K:=286) (blocks:=163) (s:=1151) (t:=8288) (by decide +kernel) s20921x0_2 p20921x0_6 (by decide +kernel))
private theorem g20921 : Mixed 20922 20929 := from_sparse (skip_interval (n:=7) (w:=0x10022020d8107a02) (by decide +kernel))
private theorem s20929x0_1 : Sum (candidate 20929) 1 192 220 := checked (by decide +kernel)
private theorem s20929x1_2 : Sum (candidate 20929) 193 96 936 := checked (by decide +kernel)
private theorem s20929x0_2 : Sum (candidate 20929) 1 288 1156 := join (a:=1) (n:=192) (m:=96) (z:=220) (w:=936) s20929x0_1 s20929x1_2
private theorem p20929x0_1 : Sum (page 20929) 0 32 43995 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20929x1_2 : Sum (page 20929) 32 32 (-35443) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20929x2_3 : Sum (page 20929) 64 32 (-45256) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20929x1_3 : Sum (page 20929) 32 64 (-80699) := join (a:=32) (n:=32) (m:=32) (z:=(-35443)) (w:=(-45256)) p20929x1_2 p20929x2_3
private theorem p20929x0_3 : Sum (page 20929) 0 96 (-36704) := join (a:=0) (n:=32) (m:=64) (z:=43995) (w:=(-80699)) p20929x0_1 p20929x1_3
private theorem p20929x3_4 : Sum (page 20929) 96 32 32153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20929x4_5 : Sum (page 20929) 128 32 4758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20929x5_6 : Sum (page 20929) 160 2 11022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20929x4_6 : Sum (page 20929) 128 34 15780 := join (a:=128) (n:=32) (m:=2) (z:=4758) (w:=11022) p20929x4_5 p20929x5_6
private theorem p20929x3_6 : Sum (page 20929) 96 66 47933 := join (a:=96) (n:=32) (m:=34) (z:=32153) (w:=15780) p20929x3_4 p20929x4_6
private theorem p20929x0_6 : Sum (page 20929) 0 162 11229 := join (a:=0) (n:=96) (m:=66) (z:=(-36704)) (w:=47933) p20929x0_3 p20929x3_6
private theorem r20929 : Mixed 20929 20930 := rect_one (certify (K:=288) (blocks:=162) (s:=1156) (t:=11229) (by decide +kernel) s20929x0_2 p20929x0_6 (by decide +kernel))
private theorem g20929 : Mixed 20930 20939 := from_sparse (skip_interval (n:=9) (w:=0x2018200a023c8100602) (by decide +kernel))
private theorem s20939x0_1 : Sum (candidate 20939) 1 192 262 := checked (by decide +kernel)
private theorem s20939x1_2 : Sum (candidate 20939) 193 95 965 := checked (by decide +kernel)
private theorem s20939x0_2 : Sum (candidate 20939) 1 287 1227 := join (a:=1) (n:=192) (m:=95) (z:=262) (w:=965) s20939x0_1 s20939x1_2
private theorem p20939x0_1 : Sum (page 20939) 0 32 43967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20939x1_2 : Sum (page 20939) 32 32 (-35463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20939x2_3 : Sum (page 20939) 64 32 (-45266) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20939x1_3 : Sum (page 20939) 32 64 (-80729) := join (a:=32) (n:=32) (m:=32) (z:=(-35463)) (w:=(-45266)) p20939x1_2 p20939x2_3
private theorem p20939x0_3 : Sum (page 20939) 0 96 (-36762) := join (a:=0) (n:=32) (m:=64) (z:=43967) (w:=(-80729)) p20939x0_1 p20939x1_3
private theorem p20939x3_4 : Sum (page 20939) 96 32 32125 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20939x4_5 : Sum (page 20939) 128 32 4731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20939x5_6 : Sum (page 20939) 160 2 11021 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20939x4_6 : Sum (page 20939) 128 34 15752 := join (a:=128) (n:=32) (m:=2) (z:=4731) (w:=11021) p20939x4_5 p20939x5_6
private theorem p20939x3_6 : Sum (page 20939) 96 66 47877 := join (a:=96) (n:=32) (m:=34) (z:=32125) (w:=15752) p20939x3_4 p20939x4_6
private theorem p20939x0_6 : Sum (page 20939) 0 162 11115 := join (a:=0) (n:=96) (m:=66) (z:=(-36762)) (w:=47877) p20939x0_3 p20939x3_6
private theorem r20939 : Mixed 20939 20940 := rect_one (certify (K:=287) (blocks:=162) (s:=1227) (t:=11115) (by decide +kernel) s20939x0_2 p20939x0_6 (by decide +kernel))
private theorem g20939 : Mixed 20940 20947 := from_sparse (skip_interval (n:=7) (w:=0x80a10048085604) (by decide +kernel))
private theorem s20947x0_1 : Sum (candidate 20947) 1 192 284 := checked (by decide +kernel)
private theorem s20947x1_2 : Sum (candidate 20947) 193 95 946 := checked (by decide +kernel)
private theorem s20947x0_2 : Sum (candidate 20947) 1 287 1230 := join (a:=1) (n:=192) (m:=95) (z:=284) (w:=946) s20947x0_1 s20947x1_2
private theorem p20947x0_1 : Sum (page 20947) 0 32 43923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20947x1_2 : Sum (page 20947) 32 32 (-35375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20947x2_3 : Sum (page 20947) 64 32 (-45274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20947x1_3 : Sum (page 20947) 32 64 (-80649) := join (a:=32) (n:=32) (m:=32) (z:=(-35375)) (w:=(-45274)) p20947x1_2 p20947x2_3
private theorem p20947x0_3 : Sum (page 20947) 0 96 (-36726) := join (a:=0) (n:=32) (m:=64) (z:=43923) (w:=(-80649)) p20947x0_1 p20947x1_3
private theorem p20947x3_4 : Sum (page 20947) 96 32 32093 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20947x4_5 : Sum (page 20947) 128 32 4721 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20947x5_6 : Sum (page 20947) 160 2 11024 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20947x4_6 : Sum (page 20947) 128 34 15745 := join (a:=128) (n:=32) (m:=2) (z:=4721) (w:=11024) p20947x4_5 p20947x5_6
private theorem p20947x3_6 : Sum (page 20947) 96 66 47838 := join (a:=96) (n:=32) (m:=34) (z:=32093) (w:=15745) p20947x3_4 p20947x4_6
private theorem p20947x0_6 : Sum (page 20947) 0 162 11112 := join (a:=0) (n:=96) (m:=66) (z:=(-36726)) (w:=47838) p20947x0_3 p20947x3_6
private theorem r20947 : Mixed 20947 20948 := rect_one (certify (K:=287) (blocks:=162) (s:=1230) (t:=11112) (by decide +kernel) s20947x0_2 p20947x0_6 (by decide +kernel))
private theorem g20947 : Mixed 20948 20959 := from_sparse (skip_interval (n:=11) (w:=0x82604018082e08038080604) (by decide +kernel))
private theorem s20959x0_1 : Sum (candidate 20959) 1 192 206 := checked (by decide +kernel)
private theorem s20959x1_2 : Sum (candidate 20959) 193 95 1036 := checked (by decide +kernel)
private theorem s20959x0_2 : Sum (candidate 20959) 1 287 1242 := join (a:=1) (n:=192) (m:=95) (z:=206) (w:=1036) s20959x0_1 s20959x1_2
private theorem p20959x0_1 : Sum (page 20959) 0 32 43944 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20959x1_2 : Sum (page 20959) 32 32 (-35472) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20959x2_3 : Sum (page 20959) 64 32 (-45194) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20959x1_3 : Sum (page 20959) 32 64 (-80666) := join (a:=32) (n:=32) (m:=32) (z:=(-35472)) (w:=(-45194)) p20959x1_2 p20959x2_3
private theorem p20959x0_3 : Sum (page 20959) 0 96 (-36722) := join (a:=0) (n:=32) (m:=64) (z:=43944) (w:=(-80666)) p20959x0_1 p20959x1_3
private theorem p20959x3_4 : Sum (page 20959) 96 32 32019 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20959x4_5 : Sum (page 20959) 128 32 4806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20959x5_6 : Sum (page 20959) 160 2 10997 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20959x4_6 : Sum (page 20959) 128 34 15803 := join (a:=128) (n:=32) (m:=2) (z:=4806) (w:=10997) p20959x4_5 p20959x5_6
private theorem p20959x3_6 : Sum (page 20959) 96 66 47822 := join (a:=96) (n:=32) (m:=34) (z:=32019) (w:=15803) p20959x3_4 p20959x4_6
private theorem p20959x0_6 : Sum (page 20959) 0 162 11100 := join (a:=0) (n:=96) (m:=66) (z:=(-36722)) (w:=47822) p20959x0_3 p20959x3_6
private theorem r20959 : Mixed 20959 20960 := rect_one (certify (K:=287) (blocks:=162) (s:=1242) (t:=11100) (by decide +kernel) s20959x0_2 p20959x0_6 (by decide +kernel))
private theorem g20959 : Mixed 20960 20963 := from_sparse (skip_interval (n:=3) (w:=0x81220) (by decide +kernel))
private theorem s20963x0_1 : Sum (candidate 20963) 1 192 215 := checked (by decide +kernel)
private theorem s20963x1_2 : Sum (candidate 20963) 193 95 990 := checked (by decide +kernel)
private theorem s20963x0_2 : Sum (candidate 20963) 1 287 1205 := join (a:=1) (n:=192) (m:=95) (z:=215) (w:=990) s20963x0_1 s20963x1_2
private theorem p20963x0_1 : Sum (page 20963) 0 32 43912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20963x1_2 : Sum (page 20963) 32 32 (-35417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20963x2_3 : Sum (page 20963) 64 32 (-45197) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20963x1_3 : Sum (page 20963) 32 64 (-80614) := join (a:=32) (n:=32) (m:=32) (z:=(-35417)) (w:=(-45197)) p20963x1_2 p20963x2_3
private theorem p20963x0_3 : Sum (page 20963) 0 96 (-36702) := join (a:=0) (n:=32) (m:=64) (z:=43912) (w:=(-80614)) p20963x0_1 p20963x1_3
private theorem p20963x3_4 : Sum (page 20963) 96 32 32043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20963x4_5 : Sum (page 20963) 128 32 4811 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20963x5_6 : Sum (page 20963) 160 2 10985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20963x4_6 : Sum (page 20963) 128 34 15796 := join (a:=128) (n:=32) (m:=2) (z:=4811) (w:=10985) p20963x4_5 p20963x5_6
private theorem p20963x3_6 : Sum (page 20963) 96 66 47839 := join (a:=96) (n:=32) (m:=34) (z:=32043) (w:=15796) p20963x3_4 p20963x4_6
private theorem p20963x0_6 : Sum (page 20963) 0 162 11137 := join (a:=0) (n:=96) (m:=66) (z:=(-36702)) (w:=47839) p20963x0_3 p20963x3_6
private theorem r20963 : Mixed 20963 20964 := rect_one (certify (K:=287) (blocks:=162) (s:=1205) (t:=11137) (by decide +kernel) s20963x0_2 p20963x0_6 (by decide +kernel))
private theorem g20963 : Mixed 20964 20981 := from_sparse (skip_interval (n:=17) (w:=0x42880816100c8080604218081a08018080a04) (by decide +kernel))
private theorem s20981x0_1 : Sum (candidate 20981) 1 192 241 := checked (by decide +kernel)
private theorem s20981x1_2 : Sum (candidate 20981) 193 95 974 := checked (by decide +kernel)
private theorem s20981x0_2 : Sum (candidate 20981) 1 287 1215 := join (a:=1) (n:=192) (m:=95) (z:=241) (w:=974) s20981x0_1 s20981x1_2
private theorem p20981x0_1 : Sum (page 20981) 0 32 43918 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20981x1_2 : Sum (page 20981) 32 32 (-35451) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20981x2_3 : Sum (page 20981) 64 32 (-45215) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20981x1_3 : Sum (page 20981) 32 64 (-80666) := join (a:=32) (n:=32) (m:=32) (z:=(-35451)) (w:=(-45215)) p20981x1_2 p20981x2_3
private theorem p20981x0_3 : Sum (page 20981) 0 96 (-36748) := join (a:=0) (n:=32) (m:=64) (z:=43918) (w:=(-80666)) p20981x0_1 p20981x1_3
private theorem p20981x3_4 : Sum (page 20981) 96 32 32124 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20981x4_5 : Sum (page 20981) 128 32 4768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20981x5_6 : Sum (page 20981) 160 2 10983 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20981x4_6 : Sum (page 20981) 128 34 15751 := join (a:=128) (n:=32) (m:=2) (z:=4768) (w:=10983) p20981x4_5 p20981x5_6
private theorem p20981x3_6 : Sum (page 20981) 96 66 47875 := join (a:=96) (n:=32) (m:=34) (z:=32124) (w:=15751) p20981x3_4 p20981x4_6
private theorem p20981x0_6 : Sum (page 20981) 0 162 11127 := join (a:=0) (n:=96) (m:=66) (z:=(-36748)) (w:=47875) p20981x0_3 p20981x3_6
private theorem r20981 : Mixed 20981 20982 := rect_one (certify (K:=287) (blocks:=162) (s:=1215) (t:=11127) (by decide +kernel) s20981x0_2 p20981x0_6 (by decide +kernel))
private theorem g20981 : Mixed 20982 20983 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s20983x0_1 : Sum (candidate 20983) 1 192 203 := checked (by decide +kernel)
private theorem s20983x1_2 : Sum (candidate 20983) 193 95 986 := checked (by decide +kernel)
private theorem s20983x0_2 : Sum (candidate 20983) 1 287 1189 := join (a:=1) (n:=192) (m:=95) (z:=203) (w:=986) s20983x0_1 s20983x1_2
private theorem p20983x0_1 : Sum (page 20983) 0 32 43890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20983x1_2 : Sum (page 20983) 32 32 (-35443) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20983x2_3 : Sum (page 20983) 64 32 (-45164) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20983x1_3 : Sum (page 20983) 32 64 (-80607) := join (a:=32) (n:=32) (m:=32) (z:=(-35443)) (w:=(-45164)) p20983x1_2 p20983x2_3
private theorem p20983x0_3 : Sum (page 20983) 0 96 (-36717) := join (a:=0) (n:=32) (m:=64) (z:=43890) (w:=(-80607)) p20983x0_1 p20983x1_3
private theorem p20983x3_4 : Sum (page 20983) 96 32 32114 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20983x4_5 : Sum (page 20983) 128 32 4770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20983x5_6 : Sum (page 20983) 160 2 10986 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20983x4_6 : Sum (page 20983) 128 34 15756 := join (a:=128) (n:=32) (m:=2) (z:=4770) (w:=10986) p20983x4_5 p20983x5_6
private theorem p20983x3_6 : Sum (page 20983) 96 66 47870 := join (a:=96) (n:=32) (m:=34) (z:=32114) (w:=15756) p20983x3_4 p20983x4_6
private theorem p20983x0_6 : Sum (page 20983) 0 162 11153 := join (a:=0) (n:=96) (m:=66) (z:=(-36717)) (w:=47870) p20983x0_3 p20983x3_6
private theorem r20983 : Mixed 20983 20984 := rect_one (certify (K:=287) (blocks:=162) (s:=1189) (t:=11153) (by decide +kernel) s20983x0_2 p20983x0_6 (by decide +kernel))
private theorem g20983 : Mixed 20984 21001 := from_sparse (skip_interval (n:=17) (w:=0x8058081204028080e290180916040f8080608) (by decide +kernel))
private theorem s21001x0_1 : Sum (candidate 21001) 1 192 276 := checked (by decide +kernel)
private theorem s21001x1_2 : Sum (candidate 21001) 193 95 1002 := checked (by decide +kernel)
private theorem s21001x0_2 : Sum (candidate 21001) 1 287 1278 := join (a:=1) (n:=192) (m:=95) (z:=276) (w:=1002) s21001x0_1 s21001x1_2
private theorem p21001x0_1 : Sum (page 21001) 0 32 43862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21001x1_2 : Sum (page 21001) 32 32 (-35359) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21001x2_3 : Sum (page 21001) 64 32 (-45158) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21001x1_3 : Sum (page 21001) 32 64 (-80517) := join (a:=32) (n:=32) (m:=32) (z:=(-35359)) (w:=(-45158)) p21001x1_2 p21001x2_3
private theorem p21001x0_3 : Sum (page 21001) 0 96 (-36655) := join (a:=0) (n:=32) (m:=64) (z:=43862) (w:=(-80517)) p21001x0_1 p21001x1_3
private theorem p21001x3_4 : Sum (page 21001) 96 32 32014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21001x4_5 : Sum (page 21001) 128 32 4726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21001x5_6 : Sum (page 21001) 160 2 10979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21001x4_6 : Sum (page 21001) 128 34 15705 := join (a:=128) (n:=32) (m:=2) (z:=4726) (w:=10979) p21001x4_5 p21001x5_6
private theorem p21001x3_6 : Sum (page 21001) 96 66 47719 := join (a:=96) (n:=32) (m:=34) (z:=32014) (w:=15705) p21001x3_4 p21001x4_6
private theorem p21001x0_6 : Sum (page 21001) 0 162 11064 := join (a:=0) (n:=96) (m:=66) (z:=(-36655)) (w:=47719) p21001x0_3 p21001x3_6
private theorem r21001 : Mixed 21001 21002 := rect_one (certify (K:=287) (blocks:=162) (s:=1278) (t:=11064) (by decide +kernel) s21001x0_2 p21001x0_6 (by decide +kernel))
private theorem g21001 : Mixed 21002 21011 := from_sparse (skip_interval (n:=9) (w:=0x2018400e02028100602) (by decide +kernel))
private theorem s21011x0_1 : Sum (candidate 21011) 1 192 430 := checked (by decide +kernel)
private theorem s21011x1_2 : Sum (candidate 21011) 193 94 895 := checked (by decide +kernel)
private theorem s21011x0_2 : Sum (candidate 21011) 1 286 1325 := join (a:=1) (n:=192) (m:=94) (z:=430) (w:=895) s21011x0_1 s21011x1_2
private theorem p21011x0_1 : Sum (page 21011) 0 32 43862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21011x1_2 : Sum (page 21011) 32 32 (-35351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21011x2_3 : Sum (page 21011) 64 32 (-45163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21011x1_3 : Sum (page 21011) 32 64 (-80514) := join (a:=32) (n:=32) (m:=32) (z:=(-35351)) (w:=(-45163)) p21011x1_2 p21011x2_3
private theorem p21011x0_3 : Sum (page 21011) 0 96 (-36652) := join (a:=0) (n:=32) (m:=64) (z:=43862) (w:=(-80514)) p21011x0_1 p21011x1_3
private theorem p21011x3_4 : Sum (page 21011) 96 32 31932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21011x4_5 : Sum (page 21011) 128 32 4716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21011x5_6 : Sum (page 21011) 160 2 10978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21011x4_6 : Sum (page 21011) 128 34 15694 := join (a:=128) (n:=32) (m:=2) (z:=4716) (w:=10978) p21011x4_5 p21011x5_6
private theorem p21011x3_6 : Sum (page 21011) 96 66 47626 := join (a:=96) (n:=32) (m:=34) (z:=31932) (w:=15694) p21011x3_4 p21011x4_6
private theorem p21011x0_6 : Sum (page 21011) 0 162 10974 := join (a:=0) (n:=96) (m:=66) (z:=(-36652)) (w:=47626) p21011x0_3 p21011x3_6
private theorem r21011 : Mixed 21011 21012 := rect_one (certify (K:=286) (blocks:=162) (s:=1325) (t:=10974) (by decide +kernel) s21011x0_2 p21011x0_6 (by decide +kernel))
private theorem g21011 : Mixed 21012 21013 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s21013x0_1 : Sum (candidate 21013) 1 192 397 := checked (by decide +kernel)
private theorem s21013x1_2 : Sum (candidate 21013) 193 94 897 := checked (by decide +kernel)
private theorem s21013x0_2 : Sum (candidate 21013) 1 286 1294 := join (a:=1) (n:=192) (m:=94) (z:=397) (w:=897) s21013x0_1 s21013x1_2
private theorem p21013x0_1 : Sum (page 21013) 0 32 43807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21013x1_2 : Sum (page 21013) 32 32 (-35279) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21013x2_3 : Sum (page 21013) 64 32 (-45136) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21013x1_3 : Sum (page 21013) 32 64 (-80415) := join (a:=32) (n:=32) (m:=32) (z:=(-35279)) (w:=(-45136)) p21013x1_2 p21013x2_3
private theorem p21013x0_3 : Sum (page 21013) 0 96 (-36608) := join (a:=0) (n:=32) (m:=64) (z:=43807) (w:=(-80415)) p21013x0_1 p21013x1_3
private theorem p21013x3_4 : Sum (page 21013) 96 32 31899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21013x4_5 : Sum (page 21013) 128 32 4724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21013x5_6 : Sum (page 21013) 160 2 10990 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21013x4_6 : Sum (page 21013) 128 34 15714 := join (a:=128) (n:=32) (m:=2) (z:=4724) (w:=10990) p21013x4_5 p21013x5_6
private theorem p21013x3_6 : Sum (page 21013) 96 66 47613 := join (a:=96) (n:=32) (m:=34) (z:=31899) (w:=15714) p21013x3_4 p21013x4_6
private theorem p21013x0_6 : Sum (page 21013) 0 162 11005 := join (a:=0) (n:=96) (m:=66) (z:=(-36608)) (w:=47613) p21013x0_3 p21013x3_6
private theorem r21013 : Mixed 21013 21014 := rect_one (certify (K:=286) (blocks:=162) (s:=1294) (t:=11005) (by decide +kernel) s21013x0_2 p21013x0_6 (by decide +kernel))
private theorem g21013 : Mixed 21014 21017 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s21017x0_1 : Sum (candidate 21017) 1 192 303 := checked (by decide +kernel)
private theorem s21017x1_2 : Sum (candidate 21017) 193 94 877 := checked (by decide +kernel)
private theorem s21017x0_2 : Sum (candidate 21017) 1 286 1180 := join (a:=1) (n:=192) (m:=94) (z:=303) (w:=877) s21017x0_1 s21017x1_2
private theorem p21017x0_1 : Sum (page 21017) 0 32 43848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21017x1_2 : Sum (page 21017) 32 32 (-35320) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21017x2_3 : Sum (page 21017) 64 32 (-45019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21017x1_3 : Sum (page 21017) 32 64 (-80339) := join (a:=32) (n:=32) (m:=32) (z:=(-35320)) (w:=(-45019)) p21017x1_2 p21017x2_3
private theorem p21017x0_3 : Sum (page 21017) 0 96 (-36491) := join (a:=0) (n:=32) (m:=64) (z:=43848) (w:=(-80339)) p21017x0_1 p21017x1_3
private theorem p21017x3_4 : Sum (page 21017) 96 32 31915 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21017x4_5 : Sum (page 21017) 128 32 4708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21017x5_6 : Sum (page 21017) 160 2 10987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21017x4_6 : Sum (page 21017) 128 34 15695 := join (a:=128) (n:=32) (m:=2) (z:=4708) (w:=10987) p21017x4_5 p21017x5_6
private theorem p21017x3_6 : Sum (page 21017) 96 66 47610 := join (a:=96) (n:=32) (m:=34) (z:=31915) (w:=15695) p21017x3_4 p21017x4_6
private theorem p21017x0_6 : Sum (page 21017) 0 162 11119 := join (a:=0) (n:=96) (m:=66) (z:=(-36491)) (w:=47610) p21017x0_3 p21017x3_6
private theorem r21017 : Mixed 21017 21018 := rect_one (certify (K:=286) (blocks:=162) (s:=1180) (t:=11119) (by decide +kernel) s21017x0_2 p21017x0_6 (by decide +kernel))
private theorem g21017 : Mixed 21018 21019 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s21019x0_1 : Sum (candidate 21019) 1 192 266 := checked (by decide +kernel)
private theorem s21019x1_2 : Sum (candidate 21019) 193 94 902 := checked (by decide +kernel)
private theorem s21019x0_2 : Sum (candidate 21019) 1 286 1168 := join (a:=1) (n:=192) (m:=94) (z:=266) (w:=902) s21019x0_1 s21019x1_2
private theorem p21019x0_1 : Sum (page 21019) 0 32 43813 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21019x1_2 : Sum (page 21019) 32 32 (-35261) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21019x2_3 : Sum (page 21019) 64 32 (-45050) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21019x1_3 : Sum (page 21019) 32 64 (-80311) := join (a:=32) (n:=32) (m:=32) (z:=(-35261)) (w:=(-45050)) p21019x1_2 p21019x2_3
private theorem p21019x0_3 : Sum (page 21019) 0 96 (-36498) := join (a:=0) (n:=32) (m:=64) (z:=43813) (w:=(-80311)) p21019x0_1 p21019x1_3
private theorem p21019x3_4 : Sum (page 21019) 96 32 31917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21019x4_5 : Sum (page 21019) 128 32 4729 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21019x5_6 : Sum (page 21019) 160 2 10983 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21019x4_6 : Sum (page 21019) 128 34 15712 := join (a:=128) (n:=32) (m:=2) (z:=4729) (w:=10983) p21019x4_5 p21019x5_6
private theorem p21019x3_6 : Sum (page 21019) 96 66 47629 := join (a:=96) (n:=32) (m:=34) (z:=31917) (w:=15712) p21019x3_4 p21019x4_6
private theorem p21019x0_6 : Sum (page 21019) 0 162 11131 := join (a:=0) (n:=96) (m:=66) (z:=(-36498)) (w:=47629) p21019x0_3 p21019x3_6
private theorem r21019 : Mixed 21019 21020 := rect_one (certify (K:=286) (blocks:=162) (s:=1168) (t:=11131) (by decide +kernel) s21019x0_2 p21019x0_6 (by decide +kernel))
private theorem g21019 : Mixed 21020 21023 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s21023x0_1 : Sum (candidate 21023) 1 192 281 := checked (by decide +kernel)
private theorem s21023x1_2 : Sum (candidate 21023) 193 94 870 := checked (by decide +kernel)
private theorem s21023x0_2 : Sum (candidate 21023) 1 286 1151 := join (a:=1) (n:=192) (m:=94) (z:=281) (w:=870) s21023x0_1 s21023x1_2
private theorem p21023x0_1 : Sum (page 21023) 0 32 43790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21023x1_2 : Sum (page 21023) 32 32 (-35255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21023x2_3 : Sum (page 21023) 64 32 (-45028) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21023x1_3 : Sum (page 21023) 32 64 (-80283) := join (a:=32) (n:=32) (m:=32) (z:=(-35255)) (w:=(-45028)) p21023x1_2 p21023x2_3
private theorem p21023x0_3 : Sum (page 21023) 0 96 (-36493) := join (a:=0) (n:=32) (m:=64) (z:=43790) (w:=(-80283)) p21023x0_1 p21023x1_3
private theorem p21023x3_4 : Sum (page 21023) 96 32 31934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21023x4_5 : Sum (page 21023) 128 32 4732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21023x5_6 : Sum (page 21023) 160 2 10975 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21023x4_6 : Sum (page 21023) 128 34 15707 := join (a:=128) (n:=32) (m:=2) (z:=4732) (w:=10975) p21023x4_5 p21023x5_6
private theorem p21023x3_6 : Sum (page 21023) 96 66 47641 := join (a:=96) (n:=32) (m:=34) (z:=31934) (w:=15707) p21023x3_4 p21023x4_6
private theorem p21023x0_6 : Sum (page 21023) 0 162 11148 := join (a:=0) (n:=96) (m:=66) (z:=(-36493)) (w:=47641) p21023x0_3 p21023x3_6
private theorem r21023 : Mixed 21023 21024 := rect_one (certify (K:=286) (blocks:=162) (s:=1151) (t:=11148) (by decide +kernel) s21023x0_2 p21023x0_6 (by decide +kernel))
private theorem g21023 : Mixed 21024 21031 := from_sparse (skip_interval (n:=7) (w:=0x82204018083220) (by decide +kernel))
private theorem s21031x0_1 : Sum (candidate 21031) 1 192 253 := checked (by decide +kernel)
private theorem s21031x1_2 : Sum (candidate 21031) 193 94 922 := checked (by decide +kernel)
private theorem s21031x0_2 : Sum (candidate 21031) 1 286 1175 := join (a:=1) (n:=192) (m:=94) (z:=253) (w:=922) s21031x0_1 s21031x1_2
private theorem p21031x0_1 : Sum (page 21031) 0 32 43792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21031x1_2 : Sum (page 21031) 32 32 (-35321) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21031x2_3 : Sum (page 21031) 64 32 (-45075) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21031x1_3 : Sum (page 21031) 32 64 (-80396) := join (a:=32) (n:=32) (m:=32) (z:=(-35321)) (w:=(-45075)) p21031x1_2 p21031x2_3
private theorem p21031x0_3 : Sum (page 21031) 0 96 (-36604) := join (a:=0) (n:=32) (m:=64) (z:=43792) (w:=(-80396)) p21031x0_1 p21031x1_3
private theorem p21031x3_4 : Sum (page 21031) 96 32 32013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21031x4_5 : Sum (page 21031) 128 32 4753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21031x5_6 : Sum (page 21031) 160 2 10962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21031x4_6 : Sum (page 21031) 128 34 15715 := join (a:=128) (n:=32) (m:=2) (z:=4753) (w:=10962) p21031x4_5 p21031x5_6
private theorem p21031x3_6 : Sum (page 21031) 96 66 47728 := join (a:=96) (n:=32) (m:=34) (z:=32013) (w:=15715) p21031x3_4 p21031x4_6
private theorem p21031x0_6 : Sum (page 21031) 0 162 11124 := join (a:=0) (n:=96) (m:=66) (z:=(-36604)) (w:=47728) p21031x0_3 p21031x3_6
private theorem r21031 : Mixed 21031 21032 := rect_one (certify (K:=286) (blocks:=162) (s:=1175) (t:=11124) (by decide +kernel) s21031x0_2 p21031x0_6 (by decide +kernel))
private theorem g21031 : Mixed 21032 21059 := from_sparse (skip_interval (n:=27) (w:=0x80640028084a04048080e08068080604058086a1001808da04028083608) (by decide +kernel))
private theorem s21059x0_1 : Sum (candidate 21059) 1 192 293 := checked (by decide +kernel)
private theorem s21059x1_2 : Sum (candidate 21059) 193 94 930 := checked (by decide +kernel)
private theorem s21059x0_2 : Sum (candidate 21059) 1 286 1223 := join (a:=1) (n:=192) (m:=94) (z:=293) (w:=930) s21059x0_1 s21059x1_2
private theorem p21059x0_1 : Sum (page 21059) 0 32 43712 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21059x1_2 : Sum (page 21059) 32 32 (-35237) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21059x2_3 : Sum (page 21059) 64 32 (-44964) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21059x1_3 : Sum (page 21059) 32 64 (-80201) := join (a:=32) (n:=32) (m:=32) (z:=(-35237)) (w:=(-44964)) p21059x1_2 p21059x2_3
private theorem p21059x0_3 : Sum (page 21059) 0 96 (-36489) := join (a:=0) (n:=32) (m:=64) (z:=43712) (w:=(-80201)) p21059x0_1 p21059x1_3
private theorem p21059x3_4 : Sum (page 21059) 96 32 31874 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21059x4_5 : Sum (page 21059) 128 32 4743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21059x5_6 : Sum (page 21059) 160 2 10948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21059x4_6 : Sum (page 21059) 128 34 15691 := join (a:=128) (n:=32) (m:=2) (z:=4743) (w:=10948) p21059x4_5 p21059x5_6
private theorem p21059x3_6 : Sum (page 21059) 96 66 47565 := join (a:=96) (n:=32) (m:=34) (z:=31874) (w:=15691) p21059x3_4 p21059x4_6
private theorem p21059x0_6 : Sum (page 21059) 0 162 11076 := join (a:=0) (n:=96) (m:=66) (z:=(-36489)) (w:=47565) p21059x0_3 p21059x3_6
private theorem r21059 : Mixed 21059 21060 := rect_one (certify (K:=286) (blocks:=162) (s:=1223) (t:=11076) (by decide +kernel) s21059x0_2 p21059x0_6 (by decide +kernel))
private theorem g21059 : Mixed 21060 21061 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s21061x0_1 : Sum (candidate 21061) 1 192 302 := checked (by decide +kernel)
private theorem s21061x1_2 : Sum (candidate 21061) 193 94 942 := checked (by decide +kernel)
private theorem s21061x0_2 : Sum (candidate 21061) 1 286 1244 := join (a:=1) (n:=192) (m:=94) (z:=302) (w:=942) s21061x0_1 s21061x1_2
private theorem p21061x0_1 : Sum (page 21061) 0 32 43772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21061x1_2 : Sum (page 21061) 32 32 (-35199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21061x2_3 : Sum (page 21061) 64 32 (-45010) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21061x1_3 : Sum (page 21061) 32 64 (-80209) := join (a:=32) (n:=32) (m:=32) (z:=(-35199)) (w:=(-45010)) p21061x1_2 p21061x2_3
private theorem p21061x0_3 : Sum (page 21061) 0 96 (-36437) := join (a:=0) (n:=32) (m:=64) (z:=43772) (w:=(-80209)) p21061x0_1 p21061x1_3
private theorem p21061x3_4 : Sum (page 21061) 96 32 31835 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21061x4_5 : Sum (page 21061) 128 32 4715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21061x5_6 : Sum (page 21061) 160 2 10942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21061x4_6 : Sum (page 21061) 128 34 15657 := join (a:=128) (n:=32) (m:=2) (z:=4715) (w:=10942) p21061x4_5 p21061x5_6
private theorem p21061x3_6 : Sum (page 21061) 96 66 47492 := join (a:=96) (n:=32) (m:=34) (z:=31835) (w:=15657) p21061x3_4 p21061x4_6
private theorem p21061x0_6 : Sum (page 21061) 0 162 11055 := join (a:=0) (n:=96) (m:=66) (z:=(-36437)) (w:=47492) p21061x0_3 p21061x3_6
private theorem r21061 : Mixed 21061 21062 := rect_one (certify (K:=286) (blocks:=162) (s:=1244) (t:=11055) (by decide +kernel) s21061x0_2 p21061x0_6 (by decide +kernel))
private theorem g21061 : Mixed 21062 21067 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s21067x0_1 : Sum (candidate 21067) 1 192 317 := checked (by decide +kernel)
private theorem s21067x1_2 : Sum (candidate 21067) 193 94 963 := checked (by decide +kernel)
private theorem s21067x0_2 : Sum (candidate 21067) 1 286 1280 := join (a:=1) (n:=192) (m:=94) (z:=317) (w:=963) s21067x0_1 s21067x1_2
private theorem p21067x0_1 : Sum (page 21067) 0 32 43703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21067x1_2 : Sum (page 21067) 32 32 (-35284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21067x2_3 : Sum (page 21067) 64 32 (-44973) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21067x1_3 : Sum (page 21067) 32 64 (-80257) := join (a:=32) (n:=32) (m:=32) (z:=(-35284)) (w:=(-44973)) p21067x1_2 p21067x2_3
private theorem p21067x0_3 : Sum (page 21067) 0 96 (-36554) := join (a:=0) (n:=32) (m:=64) (z:=43703) (w:=(-80257)) p21067x0_1 p21067x1_3
private theorem p21067x3_4 : Sum (page 21067) 96 32 31870 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21067x4_5 : Sum (page 21067) 128 32 4772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21067x5_6 : Sum (page 21067) 160 2 10931 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21067x4_6 : Sum (page 21067) 128 34 15703 := join (a:=128) (n:=32) (m:=2) (z:=4772) (w:=10931) p21067x4_5 p21067x5_6
private theorem p21067x3_6 : Sum (page 21067) 96 66 47573 := join (a:=96) (n:=32) (m:=34) (z:=31870) (w:=15703) p21067x3_4 p21067x4_6
private theorem p21067x0_6 : Sum (page 21067) 0 162 11019 := join (a:=0) (n:=96) (m:=66) (z:=(-36554)) (w:=47573) p21067x0_3 p21067x3_6
private theorem r21067 : Mixed 21067 21068 := rect_one (certify (K:=286) (blocks:=162) (s:=1280) (t:=11019) (by decide +kernel) s21067x0_2 p21067x0_6 (by decide +kernel))
private theorem g21067 : Mixed 21068 21089 := from_sparse (skip_interval (n:=21) (w:=0x200d8080a040e8080608358080e04018081a10098081204) (by decide +kernel))
private theorem s21089x0_1 : Sum (candidate 21089) 1 192 169 := checked (by decide +kernel)
private theorem s21089x1_2 : Sum (candidate 21089) 193 93 959 := checked (by decide +kernel)
private theorem s21089x0_2 : Sum (candidate 21089) 1 285 1128 := join (a:=1) (n:=192) (m:=93) (z:=169) (w:=959) s21089x0_1 s21089x1_2
private theorem p21089x0_1 : Sum (page 21089) 0 32 43633 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21089x1_2 : Sum (page 21089) 32 32 (-35277) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21089x2_3 : Sum (page 21089) 64 32 (-44856) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21089x1_3 : Sum (page 21089) 32 64 (-80133) := join (a:=32) (n:=32) (m:=32) (z:=(-35277)) (w:=(-44856)) p21089x1_2 p21089x2_3
private theorem p21089x0_3 : Sum (page 21089) 0 96 (-36500) := join (a:=0) (n:=32) (m:=64) (z:=43633) (w:=(-80133)) p21089x0_1 p21089x1_3
private theorem p21089x3_4 : Sum (page 21089) 96 32 31955 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21089x4_5 : Sum (page 21089) 128 32 4720 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21089x5_6 : Sum (page 21089) 160 2 10953 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21089x4_6 : Sum (page 21089) 128 34 15673 := join (a:=128) (n:=32) (m:=2) (z:=4720) (w:=10953) p21089x4_5 p21089x5_6
private theorem p21089x3_6 : Sum (page 21089) 96 66 47628 := join (a:=96) (n:=32) (m:=34) (z:=31955) (w:=15673) p21089x3_4 p21089x4_6
private theorem p21089x0_6 : Sum (page 21089) 0 162 11128 := join (a:=0) (n:=96) (m:=66) (z:=(-36500)) (w:=47628) p21089x0_3 p21089x3_6
private theorem r21089 : Mixed 21089 21090 := rect_one (certify (K:=285) (blocks:=162) (s:=1128) (t:=11128) (by decide +kernel) s21089x0_2 p21089x0_6 (by decide +kernel))
private theorem g21089 : Mixed 21090 21101 := from_sparse (skip_interval (n:=11) (w:=0x100602248200a02018100e02) (by decide +kernel))
private theorem s21101x0_1 : Sum (candidate 21101) 1 192 217 := checked (by decide +kernel)
private theorem s21101x1_2 : Sum (candidate 21101) 193 93 933 := checked (by decide +kernel)
private theorem s21101x0_2 : Sum (candidate 21101) 1 285 1150 := join (a:=1) (n:=192) (m:=93) (z:=217) (w:=933) s21101x0_1 s21101x1_2
private theorem p21101x0_1 : Sum (page 21101) 0 32 43630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21101x1_2 : Sum (page 21101) 32 32 (-35120) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21101x2_3 : Sum (page 21101) 64 32 (-44875) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21101x1_3 : Sum (page 21101) 32 64 (-79995) := join (a:=32) (n:=32) (m:=32) (z:=(-35120)) (w:=(-44875)) p21101x1_2 p21101x2_3
private theorem p21101x0_3 : Sum (page 21101) 0 96 (-36365) := join (a:=0) (n:=32) (m:=64) (z:=43630) (w:=(-79995)) p21101x0_1 p21101x1_3
private theorem p21101x3_4 : Sum (page 21101) 96 32 31880 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21101x4_5 : Sum (page 21101) 128 32 4665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21101x5_6 : Sum (page 21101) 160 2 10926 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21101x4_6 : Sum (page 21101) 128 34 15591 := join (a:=128) (n:=32) (m:=2) (z:=4665) (w:=10926) p21101x4_5 p21101x5_6
private theorem p21101x3_6 : Sum (page 21101) 96 66 47471 := join (a:=96) (n:=32) (m:=34) (z:=31880) (w:=15591) p21101x3_4 p21101x4_6
private theorem p21101x0_6 : Sum (page 21101) 0 162 11106 := join (a:=0) (n:=96) (m:=66) (z:=(-36365)) (w:=47471) p21101x0_3 p21101x3_6
private theorem r21101 : Mixed 21101 21102 := rect_one (certify (K:=285) (blocks:=162) (s:=1150) (t:=11106) (by decide +kernel) s21101x0_2 p21101x0_6 (by decide +kernel))
private theorem g21101 : Mixed 21102 21107 := from_sparse (skip_interval (n:=5) (w:=0x2048405e02) (by decide +kernel))
private theorem s21107x0_1 : Sum (candidate 21107) 1 192 282 := checked (by decide +kernel)
private theorem s21107x1_2 : Sum (candidate 21107) 193 93 914 := checked (by decide +kernel)
private theorem s21107x0_2 : Sum (candidate 21107) 1 285 1196 := join (a:=1) (n:=192) (m:=93) (z:=282) (w:=914) s21107x0_1 s21107x1_2
private theorem p21107x0_1 : Sum (page 21107) 0 32 43643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21107x1_2 : Sum (page 21107) 32 32 (-35171) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21107x2_3 : Sum (page 21107) 64 32 (-44852) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21107x1_3 : Sum (page 21107) 32 64 (-80023) := join (a:=32) (n:=32) (m:=32) (z:=(-35171)) (w:=(-44852)) p21107x1_2 p21107x2_3
private theorem p21107x0_3 : Sum (page 21107) 0 96 (-36380) := join (a:=0) (n:=32) (m:=64) (z:=43643) (w:=(-80023)) p21107x0_1 p21107x1_3
private theorem p21107x3_4 : Sum (page 21107) 96 32 31834 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21107x4_5 : Sum (page 21107) 128 32 4687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21107x5_6 : Sum (page 21107) 160 2 10919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21107x4_6 : Sum (page 21107) 128 34 15606 := join (a:=128) (n:=32) (m:=2) (z:=4687) (w:=10919) p21107x4_5 p21107x5_6
private theorem p21107x3_6 : Sum (page 21107) 96 66 47440 := join (a:=96) (n:=32) (m:=34) (z:=31834) (w:=15606) p21107x3_4 p21107x4_6
private theorem p21107x0_6 : Sum (page 21107) 0 162 11060 := join (a:=0) (n:=96) (m:=66) (z:=(-36380)) (w:=47440) p21107x0_3 p21107x3_6
private theorem r21107 : Mixed 21107 21108 := rect_one (certify (K:=285) (blocks:=162) (s:=1196) (t:=11060) (by decide +kernel) s21107x0_2 p21107x0_6 (by decide +kernel))
private theorem g21107 : Mixed 21108 21121 := from_sparse (skip_interval (n:=13) (w:=0x80188080604028085608018081604) (by decide +kernel))
private theorem s21121x0_1 : Sum (candidate 21121) 1 192 327 := checked (by decide +kernel)
private theorem s21121x1_2 : Sum (candidate 21121) 193 93 956 := checked (by decide +kernel)
private theorem s21121x0_2 : Sum (candidate 21121) 1 285 1283 := join (a:=1) (n:=192) (m:=93) (z:=327) (w:=956) s21121x0_1 s21121x1_2
private theorem p21121x0_1 : Sum (page 21121) 0 32 43611 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21121x1_2 : Sum (page 21121) 32 32 (-35194) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21121x2_3 : Sum (page 21121) 64 32 (-44904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21121x1_3 : Sum (page 21121) 32 64 (-80098) := join (a:=32) (n:=32) (m:=32) (z:=(-35194)) (w:=(-44904)) p21121x1_2 p21121x2_3
private theorem p21121x0_3 : Sum (page 21121) 0 96 (-36487) := join (a:=0) (n:=32) (m:=64) (z:=43611) (w:=(-80098)) p21121x0_1 p21121x1_3
private theorem p21121x3_4 : Sum (page 21121) 96 32 31802 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21121x4_5 : Sum (page 21121) 128 32 4759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21121x5_6 : Sum (page 21121) 160 2 10899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21121x4_6 : Sum (page 21121) 128 34 15658 := join (a:=128) (n:=32) (m:=2) (z:=4759) (w:=10899) p21121x4_5 p21121x5_6
private theorem p21121x3_6 : Sum (page 21121) 96 66 47460 := join (a:=96) (n:=32) (m:=34) (z:=31802) (w:=15658) p21121x3_4 p21121x4_6
private theorem p21121x0_6 : Sum (page 21121) 0 162 10973 := join (a:=0) (n:=96) (m:=66) (z:=(-36487)) (w:=47460) p21121x0_3 p21121x3_6
private theorem r21121 : Mixed 21121 21122 := rect_one (certify (K:=285) (blocks:=162) (s:=1283) (t:=10973) (by decide +kernel) s21121x0_2 p21121x0_6 (by decide +kernel))
private theorem g21121 : Mixed 21122 21139 := from_sparse (skip_interval (n:=17) (w:=0x20b8400602038101602018204a023e8101202) (by decide +kernel))
private theorem s21139x0_1 : Sum (candidate 21139) 1 192 228 := checked (by decide +kernel)
private theorem s21139x1_2 : Sum (candidate 21139) 193 93 922 := checked (by decide +kernel)
private theorem s21139x0_2 : Sum (candidate 21139) 1 285 1150 := join (a:=1) (n:=192) (m:=93) (z:=228) (w:=922) s21139x0_1 s21139x1_2
private theorem p21139x0_1 : Sum (page 21139) 0 32 43582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21139x1_2 : Sum (page 21139) 32 32 (-35165) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21139x2_3 : Sum (page 21139) 64 32 (-44786) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21139x1_3 : Sum (page 21139) 32 64 (-79951) := join (a:=32) (n:=32) (m:=32) (z:=(-35165)) (w:=(-44786)) p21139x1_2 p21139x2_3
private theorem p21139x0_3 : Sum (page 21139) 0 96 (-36369) := join (a:=0) (n:=32) (m:=64) (z:=43582) (w:=(-79951)) p21139x0_1 p21139x1_3
private theorem p21139x3_4 : Sum (page 21139) 96 32 31836 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21139x4_5 : Sum (page 21139) 128 32 4748 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21139x5_6 : Sum (page 21139) 160 2 10891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21139x4_6 : Sum (page 21139) 128 34 15639 := join (a:=128) (n:=32) (m:=2) (z:=4748) (w:=10891) p21139x4_5 p21139x5_6
private theorem p21139x3_6 : Sum (page 21139) 96 66 47475 := join (a:=96) (n:=32) (m:=34) (z:=31836) (w:=15639) p21139x3_4 p21139x4_6
private theorem p21139x0_6 : Sum (page 21139) 0 162 11106 := join (a:=0) (n:=96) (m:=66) (z:=(-36369)) (w:=47475) p21139x0_3 p21139x3_6
private theorem r21139 : Mixed 21139 21140 := rect_one (certify (K:=285) (blocks:=162) (s:=1150) (t:=11106) (by decide +kernel) s21139x0_2 p21139x0_6 (by decide +kernel))
private theorem g21139 : Mixed 21140 21143 := from_sparse (skip_interval (n:=3) (w:=0x83a04) (by decide +kernel))
private theorem s21143x0_1 : Sum (candidate 21143) 1 192 199 := checked (by decide +kernel)
private theorem s21143x1_2 : Sum (candidate 21143) 193 93 960 := checked (by decide +kernel)
private theorem s21143x0_2 : Sum (candidate 21143) 1 285 1159 := join (a:=1) (n:=192) (m:=93) (z:=199) (w:=960) s21143x0_1 s21143x1_2
private theorem p21143x0_1 : Sum (page 21143) 0 32 43519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21143x1_2 : Sum (page 21143) 32 32 (-35104) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21143x2_3 : Sum (page 21143) 64 32 (-44757) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21143x1_3 : Sum (page 21143) 32 64 (-79861) := join (a:=32) (n:=32) (m:=32) (z:=(-35104)) (w:=(-44757)) p21143x1_2 p21143x2_3
private theorem p21143x0_3 : Sum (page 21143) 0 96 (-36342) := join (a:=0) (n:=32) (m:=64) (z:=43519) (w:=(-79861)) p21143x0_1 p21143x1_3
private theorem p21143x3_4 : Sum (page 21143) 96 32 31816 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21143x4_5 : Sum (page 21143) 128 32 4719 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21143x5_6 : Sum (page 21143) 160 2 10904 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21143x4_6 : Sum (page 21143) 128 34 15623 := join (a:=128) (n:=32) (m:=2) (z:=4719) (w:=10904) p21143x4_5 p21143x5_6
private theorem p21143x3_6 : Sum (page 21143) 96 66 47439 := join (a:=96) (n:=32) (m:=34) (z:=31816) (w:=15623) p21143x3_4 p21143x4_6
private theorem p21143x0_6 : Sum (page 21143) 0 162 11097 := join (a:=0) (n:=96) (m:=66) (z:=(-36342)) (w:=47439) p21143x0_3 p21143x3_6
private theorem r21143 : Mixed 21143 21144 := rect_one (certify (K:=285) (blocks:=162) (s:=1159) (t:=11097) (by decide +kernel) s21143x0_2 p21143x0_6 (by decide +kernel))
private theorem g21143 : Mixed 21144 21149 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s21149x0_1 : Sum (candidate 21149) 1 192 129 := checked (by decide +kernel)
private theorem s21149x1_2 : Sum (candidate 21149) 193 93 980 := checked (by decide +kernel)
private theorem s21149x0_2 : Sum (candidate 21149) 1 285 1109 := join (a:=1) (n:=192) (m:=93) (z:=129) (w:=980) s21149x0_1 s21149x1_2
private theorem p21149x0_1 : Sum (page 21149) 0 32 43562 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21149x1_2 : Sum (page 21149) 32 32 (-35044) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21149x2_3 : Sum (page 21149) 64 32 (-44781) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21149x1_3 : Sum (page 21149) 32 64 (-79825) := join (a:=32) (n:=32) (m:=32) (z:=(-35044)) (w:=(-44781)) p21149x1_2 p21149x2_3
private theorem p21149x0_3 : Sum (page 21149) 0 96 (-36263) := join (a:=0) (n:=32) (m:=64) (z:=43562) (w:=(-79825)) p21149x0_1 p21149x1_3
private theorem p21149x3_4 : Sum (page 21149) 96 32 31829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21149x4_5 : Sum (page 21149) 128 32 4671 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21149x5_6 : Sum (page 21149) 160 2 10910 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21149x4_6 : Sum (page 21149) 128 34 15581 := join (a:=128) (n:=32) (m:=2) (z:=4671) (w:=10910) p21149x4_5 p21149x5_6
private theorem p21149x3_6 : Sum (page 21149) 96 66 47410 := join (a:=96) (n:=32) (m:=34) (z:=31829) (w:=15581) p21149x3_4 p21149x4_6
private theorem p21149x0_6 : Sum (page 21149) 0 162 11147 := join (a:=0) (n:=96) (m:=66) (z:=(-36263)) (w:=47410) p21149x0_3 p21149x3_6
private theorem r21149 : Mixed 21149 21150 := rect_one (certify (K:=285) (blocks:=162) (s:=1109) (t:=11147) (by decide +kernel) s21149x0_2 p21149x0_6 (by decide +kernel))
private theorem g21149 : Mixed 21150 21157 := from_sparse (skip_interval (n:=7) (w:=0x100a02018801a02) (by decide +kernel))
private theorem s21157x0_1 : Sum (candidate 21157) 1 192 383 := checked (by decide +kernel)
private theorem s21157x1_2 : Sum (candidate 21157) 193 92 886 := checked (by decide +kernel)
private theorem s21157x0_2 : Sum (candidate 21157) 1 284 1269 := join (a:=1) (n:=192) (m:=92) (z:=383) (w:=886) s21157x0_1 s21157x1_2
private theorem p21157x0_1 : Sum (page 21157) 0 32 43505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21157x1_2 : Sum (page 21157) 32 32 (-35068) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21157x2_3 : Sum (page 21157) 64 32 (-44872) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21157x1_3 : Sum (page 21157) 32 64 (-79940) := join (a:=32) (n:=32) (m:=32) (z:=(-35068)) (w:=(-44872)) p21157x1_2 p21157x2_3
private theorem p21157x0_3 : Sum (page 21157) 0 96 (-36435) := join (a:=0) (n:=32) (m:=64) (z:=43505) (w:=(-79940)) p21157x0_1 p21157x1_3
private theorem p21157x3_4 : Sum (page 21157) 96 32 31779 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21157x4_5 : Sum (page 21157) 128 32 4697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21157x5_6 : Sum (page 21157) 160 2 10903 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21157x4_6 : Sum (page 21157) 128 34 15600 := join (a:=128) (n:=32) (m:=2) (z:=4697) (w:=10903) p21157x4_5 p21157x5_6
private theorem p21157x3_6 : Sum (page 21157) 96 66 47379 := join (a:=96) (n:=32) (m:=34) (z:=31779) (w:=15600) p21157x3_4 p21157x4_6
private theorem p21157x0_6 : Sum (page 21157) 0 162 10944 := join (a:=0) (n:=96) (m:=66) (z:=(-36435)) (w:=47379) p21157x0_3 p21157x3_6
private theorem r21157 : Mixed 21157 21158 := rect_one (certify (K:=284) (blocks:=162) (s:=1269) (t:=10944) (by decide +kernel) s21157x0_2 p21157x0_6 (by decide +kernel))
private theorem g21157 : Mixed 21158 21163 := from_sparse (skip_interval (n:=5) (w:=0x2038201202) (by decide +kernel))
private theorem s21163x0_1 : Sum (candidate 21163) 1 192 319 := checked (by decide +kernel)
private theorem s21163x1_2 : Sum (candidate 21163) 193 92 886 := checked (by decide +kernel)
private theorem s21163x0_2 : Sum (candidate 21163) 1 284 1205 := join (a:=1) (n:=192) (m:=92) (z:=319) (w:=886) s21163x0_1 s21163x1_2
private theorem p21163x0_1 : Sum (page 21163) 0 32 43510 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21163x1_2 : Sum (page 21163) 32 32 (-35085) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21163x2_3 : Sum (page 21163) 64 32 (-44776) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21163x1_3 : Sum (page 21163) 32 64 (-79861) := join (a:=32) (n:=32) (m:=32) (z:=(-35085)) (w:=(-44776)) p21163x1_2 p21163x2_3
private theorem p21163x0_3 : Sum (page 21163) 0 96 (-36351) := join (a:=0) (n:=32) (m:=64) (z:=43510) (w:=(-79861)) p21163x0_1 p21163x1_3
private theorem p21163x3_4 : Sum (page 21163) 96 32 31781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21163x4_5 : Sum (page 21163) 128 32 4668 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21163x5_6 : Sum (page 21163) 160 2 10910 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21163x4_6 : Sum (page 21163) 128 34 15578 := join (a:=128) (n:=32) (m:=2) (z:=4668) (w:=10910) p21163x4_5 p21163x5_6
private theorem p21163x3_6 : Sum (page 21163) 96 66 47359 := join (a:=96) (n:=32) (m:=34) (z:=31781) (w:=15578) p21163x3_4 p21163x4_6
private theorem p21163x0_6 : Sum (page 21163) 0 162 11008 := join (a:=0) (n:=96) (m:=66) (z:=(-36351)) (w:=47359) p21163x0_3 p21163x3_6
private theorem r21163 : Mixed 21163 21164 := rect_one (certify (K:=284) (blocks:=162) (s:=1205) (t:=11008) (by decide +kernel) s21163x0_2 p21163x0_6 (by decide +kernel))
private theorem g21163 : Mixed 21164 21169 := from_sparse (skip_interval (n:=5) (w:=0x101e8080604) (by decide +kernel))
private theorem s21169x0_1 : Sum (candidate 21169) 1 192 352 := checked (by decide +kernel)
private theorem s21169x1_2 : Sum (candidate 21169) 193 92 934 := checked (by decide +kernel)
private theorem s21169x0_2 : Sum (candidate 21169) 1 284 1286 := join (a:=1) (n:=192) (m:=92) (z:=352) (w:=934) s21169x0_1 s21169x1_2
private theorem p21169x0_1 : Sum (page 21169) 0 32 43499 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21169x1_2 : Sum (page 21169) 32 32 (-35033) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21169x2_3 : Sum (page 21169) 64 32 (-44792) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21169x1_3 : Sum (page 21169) 32 64 (-79825) := join (a:=32) (n:=32) (m:=32) (z:=(-35033)) (w:=(-44792)) p21169x1_2 p21169x2_3
private theorem p21169x0_3 : Sum (page 21169) 0 96 (-36326) := join (a:=0) (n:=32) (m:=64) (z:=43499) (w:=(-79825)) p21169x0_1 p21169x1_3
private theorem p21169x3_4 : Sum (page 21169) 96 32 31721 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21169x4_5 : Sum (page 21169) 128 32 4632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21169x5_6 : Sum (page 21169) 160 2 10900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21169x4_6 : Sum (page 21169) 128 34 15532 := join (a:=128) (n:=32) (m:=2) (z:=4632) (w:=10900) p21169x4_5 p21169x5_6
private theorem p21169x3_6 : Sum (page 21169) 96 66 47253 := join (a:=96) (n:=32) (m:=34) (z:=31721) (w:=15532) p21169x3_4 p21169x4_6
private theorem p21169x0_6 : Sum (page 21169) 0 162 10927 := join (a:=0) (n:=96) (m:=66) (z:=(-36326)) (w:=47253) p21169x0_3 p21169x3_6
private theorem r21169 : Mixed 21169 21170 := rect_one (certify (K:=284) (blocks:=162) (s:=1286) (t:=10927) (by decide +kernel) s21169x0_2 p21169x0_6 (by decide +kernel))
private theorem g21169 : Mixed 21170 21179 := from_sparse (skip_interval (n:=9) (w:=0x20482032020f8100602) (by decide +kernel))
private theorem s21179x0_1 : Sum (candidate 21179) 1 192 167 := checked (by decide +kernel)
private theorem s21179x1_2 : Sum (candidate 21179) 193 92 1010 := checked (by decide +kernel)
private theorem s21179x0_2 : Sum (candidate 21179) 1 284 1177 := join (a:=1) (n:=192) (m:=92) (z:=167) (w:=1010) s21179x0_1 s21179x1_2
private theorem p21179x0_1 : Sum (page 21179) 0 32 43465 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21179x1_2 : Sum (page 21179) 32 32 (-35031) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21179x2_3 : Sum (page 21179) 64 32 (-44693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21179x1_3 : Sum (page 21179) 32 64 (-79724) := join (a:=32) (n:=32) (m:=32) (z:=(-35031)) (w:=(-44693)) p21179x1_2 p21179x2_3
private theorem p21179x0_3 : Sum (page 21179) 0 96 (-36259) := join (a:=0) (n:=32) (m:=64) (z:=43465) (w:=(-79724)) p21179x0_1 p21179x1_3
private theorem p21179x3_4 : Sum (page 21179) 96 32 31709 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21179x4_5 : Sum (page 21179) 128 32 4705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21179x5_6 : Sum (page 21179) 160 2 10881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21179x4_6 : Sum (page 21179) 128 34 15586 := join (a:=128) (n:=32) (m:=2) (z:=4705) (w:=10881) p21179x4_5 p21179x5_6
private theorem p21179x3_6 : Sum (page 21179) 96 66 47295 := join (a:=96) (n:=32) (m:=34) (z:=31709) (w:=15586) p21179x3_4 p21179x4_6
private theorem p21179x0_6 : Sum (page 21179) 0 162 11036 := join (a:=0) (n:=96) (m:=66) (z:=(-36259)) (w:=47295) p21179x0_3 p21179x3_6
private theorem r21179 : Mixed 21179 21180 := rect_one (certify (K:=284) (blocks:=162) (s:=1177) (t:=11036) (by decide +kernel) s21179x0_2 p21179x0_6 (by decide +kernel))
private theorem g21179 : Mixed 21180 21187 := from_sparse (skip_interval (n:=7) (w:=0x80a40018087604) (by decide +kernel))
private theorem s21187x0_1 : Sum (candidate 21187) 1 192 205 := checked (by decide +kernel)
private theorem s21187x1_2 : Sum (candidate 21187) 193 92 973 := checked (by decide +kernel)
private theorem s21187x0_2 : Sum (candidate 21187) 1 284 1178 := join (a:=1) (n:=192) (m:=92) (z:=205) (w:=973) s21187x0_1 s21187x1_2
private theorem p21187x0_1 : Sum (page 21187) 0 32 43485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21187x1_2 : Sum (page 21187) 32 32 (-35027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21187x2_3 : Sum (page 21187) 64 32 (-44755) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21187x1_3 : Sum (page 21187) 32 64 (-79782) := join (a:=32) (n:=32) (m:=32) (z:=(-35027)) (w:=(-44755)) p21187x1_2 p21187x2_3
private theorem p21187x0_3 : Sum (page 21187) 0 96 (-36297) := join (a:=0) (n:=32) (m:=64) (z:=43485) (w:=(-79782)) p21187x0_1 p21187x1_3
private theorem p21187x3_4 : Sum (page 21187) 96 32 31710 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21187x4_5 : Sum (page 21187) 128 32 4758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21187x5_6 : Sum (page 21187) 160 2 10864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21187x4_6 : Sum (page 21187) 128 34 15622 := join (a:=128) (n:=32) (m:=2) (z:=4758) (w:=10864) p21187x4_5 p21187x5_6
private theorem p21187x3_6 : Sum (page 21187) 96 66 47332 := join (a:=96) (n:=32) (m:=34) (z:=31710) (w:=15622) p21187x3_4 p21187x4_6
private theorem p21187x0_6 : Sum (page 21187) 0 162 11035 := join (a:=0) (n:=96) (m:=66) (z:=(-36297)) (w:=47332) p21187x0_3 p21187x3_6
private theorem r21187 : Mixed 21187 21188 := rect_one (certify (K:=284) (blocks:=162) (s:=1178) (t:=11035) (by decide +kernel) s21187x0_2 p21187x0_6 (by decide +kernel))
private theorem g21187 : Mixed 21188 21191 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem h0_1 : Mixed 20743 20744 := r20743
private theorem h1_2 : Mixed 20744 20747 := g20743
private theorem h2_3 : Mixed 20747 20748 := r20747
private theorem h1_3 : Mixed 20744 20748 := mixed_join (b:=20747) h1_2 h2_3
private theorem h0_3 : Mixed 20743 20748 := mixed_join (b:=20744) h0_1 h1_3
private theorem h3_4 : Mixed 20748 20749 := g20747
private theorem h4_5 : Mixed 20749 20750 := r20749
private theorem h5_6 : Mixed 20750 20753 := g20749
private theorem h4_6 : Mixed 20749 20753 := mixed_join (b:=20750) h4_5 h5_6
private theorem h3_6 : Mixed 20748 20753 := mixed_join (b:=20749) h3_4 h4_6
private theorem h0_6 : Mixed 20743 20753 := mixed_join (b:=20748) h0_3 h3_6
private theorem h6_7 : Mixed 20753 20754 := r20753
private theorem h7_8 : Mixed 20754 20759 := g20753
private theorem h8_9 : Mixed 20759 20760 := r20759
private theorem h7_9 : Mixed 20754 20760 := mixed_join (b:=20759) h7_8 h8_9
private theorem h6_9 : Mixed 20753 20760 := mixed_join (b:=20754) h6_7 h7_9
private theorem h9_10 : Mixed 20760 20771 := g20759
private theorem h10_11 : Mixed 20771 20772 := r20771
private theorem h11_12 : Mixed 20772 20773 := g20771
private theorem h10_12 : Mixed 20771 20773 := mixed_join (b:=20772) h10_11 h11_12
private theorem h9_12 : Mixed 20760 20773 := mixed_join (b:=20771) h9_10 h10_12
private theorem h6_12 : Mixed 20753 20773 := mixed_join (b:=20760) h6_9 h9_12
private theorem h0_12 : Mixed 20743 20773 := mixed_join (b:=20753) h0_6 h6_12
private theorem h12_13 : Mixed 20773 20774 := r20773
private theorem h13_14 : Mixed 20774 20789 := g20773
private theorem h14_15 : Mixed 20789 20790 := r20789
private theorem h13_15 : Mixed 20774 20790 := mixed_join (b:=20789) h13_14 h14_15
private theorem h12_15 : Mixed 20773 20790 := mixed_join (b:=20774) h12_13 h13_15
private theorem h15_16 : Mixed 20790 20807 := g20789
private theorem h16_17 : Mixed 20807 20808 := r20807
private theorem h17_18 : Mixed 20808 20809 := g20807
private theorem h16_18 : Mixed 20807 20809 := mixed_join (b:=20808) h16_17 h17_18
private theorem h15_18 : Mixed 20790 20809 := mixed_join (b:=20807) h15_16 h16_18
private theorem h12_18 : Mixed 20773 20809 := mixed_join (b:=20790) h12_15 h15_18
private theorem h18_19 : Mixed 20809 20810 := r20809
private theorem h19_20 : Mixed 20810 20849 := g20809
private theorem h20_21 : Mixed 20849 20850 := r20849
private theorem h19_21 : Mixed 20810 20850 := mixed_join (b:=20849) h19_20 h20_21
private theorem h18_21 : Mixed 20809 20850 := mixed_join (b:=20810) h18_19 h19_21
private theorem h21_22 : Mixed 20850 20857 := g20849
private theorem h22_23 : Mixed 20857 20858 := r20857
private theorem h23_24 : Mixed 20858 20873 := g20857
private theorem h22_24 : Mixed 20857 20873 := mixed_join (b:=20858) h22_23 h23_24
private theorem h21_24 : Mixed 20850 20873 := mixed_join (b:=20857) h21_22 h22_24
private theorem h18_24 : Mixed 20809 20873 := mixed_join (b:=20850) h18_21 h21_24
private theorem h12_24 : Mixed 20773 20873 := mixed_join (b:=20809) h12_18 h18_24
private theorem h0_24 : Mixed 20743 20873 := mixed_join (b:=20773) h0_12 h12_24
private theorem h24_25 : Mixed 20873 20874 := r20873
private theorem h25_26 : Mixed 20874 20879 := g20873
private theorem h26_27 : Mixed 20879 20880 := r20879
private theorem h25_27 : Mixed 20874 20880 := mixed_join (b:=20879) h25_26 h26_27
private theorem h24_27 : Mixed 20873 20880 := mixed_join (b:=20874) h24_25 h25_27
private theorem h27_28 : Mixed 20880 20887 := g20879
private theorem h28_29 : Mixed 20887 20888 := r20887
private theorem h29_30 : Mixed 20888 20897 := g20887
private theorem h28_30 : Mixed 20887 20897 := mixed_join (b:=20888) h28_29 h29_30
private theorem h27_30 : Mixed 20880 20897 := mixed_join (b:=20887) h27_28 h28_30
private theorem h24_30 : Mixed 20873 20897 := mixed_join (b:=20880) h24_27 h27_30
private theorem h30_31 : Mixed 20897 20898 := r20897
private theorem h31_32 : Mixed 20898 20899 := g20897
private theorem h32_33 : Mixed 20899 20900 := r20899
private theorem h31_33 : Mixed 20898 20900 := mixed_join (b:=20899) h31_32 h32_33
private theorem h30_33 : Mixed 20897 20900 := mixed_join (b:=20898) h30_31 h31_33
private theorem h33_34 : Mixed 20900 20903 := g20899
private theorem h34_35 : Mixed 20903 20904 := r20903
private theorem h35_36 : Mixed 20904 20921 := g20903
private theorem h34_36 : Mixed 20903 20921 := mixed_join (b:=20904) h34_35 h35_36
private theorem h33_36 : Mixed 20900 20921 := mixed_join (b:=20903) h33_34 h34_36
private theorem h30_36 : Mixed 20897 20921 := mixed_join (b:=20900) h30_33 h33_36
private theorem h24_36 : Mixed 20873 20921 := mixed_join (b:=20897) h24_30 h30_36
private theorem h36_37 : Mixed 20921 20922 := r20921
private theorem h37_38 : Mixed 20922 20929 := g20921
private theorem h38_39 : Mixed 20929 20930 := r20929
private theorem h37_39 : Mixed 20922 20930 := mixed_join (b:=20929) h37_38 h38_39
private theorem h36_39 : Mixed 20921 20930 := mixed_join (b:=20922) h36_37 h37_39
private theorem h39_40 : Mixed 20930 20939 := g20929
private theorem h40_41 : Mixed 20939 20940 := r20939
private theorem h41_42 : Mixed 20940 20947 := g20939
private theorem h40_42 : Mixed 20939 20947 := mixed_join (b:=20940) h40_41 h41_42
private theorem h39_42 : Mixed 20930 20947 := mixed_join (b:=20939) h39_40 h40_42
private theorem h36_42 : Mixed 20921 20947 := mixed_join (b:=20930) h36_39 h39_42
private theorem h42_43 : Mixed 20947 20948 := r20947
private theorem h43_44 : Mixed 20948 20959 := g20947
private theorem h44_45 : Mixed 20959 20960 := r20959
private theorem h43_45 : Mixed 20948 20960 := mixed_join (b:=20959) h43_44 h44_45
private theorem h42_45 : Mixed 20947 20960 := mixed_join (b:=20948) h42_43 h43_45
private theorem h45_46 : Mixed 20960 20963 := g20959
private theorem h46_47 : Mixed 20963 20964 := r20963
private theorem h47_48 : Mixed 20964 20981 := g20963
private theorem h46_48 : Mixed 20963 20981 := mixed_join (b:=20964) h46_47 h47_48
private theorem h45_48 : Mixed 20960 20981 := mixed_join (b:=20963) h45_46 h46_48
private theorem h42_48 : Mixed 20947 20981 := mixed_join (b:=20960) h42_45 h45_48
private theorem h36_48 : Mixed 20921 20981 := mixed_join (b:=20947) h36_42 h42_48
private theorem h24_48 : Mixed 20873 20981 := mixed_join (b:=20921) h24_36 h36_48
private theorem h0_48 : Mixed 20743 20981 := mixed_join (b:=20873) h0_24 h24_48
private theorem h48_49 : Mixed 20981 20982 := r20981
private theorem h49_50 : Mixed 20982 20983 := g20981
private theorem h50_51 : Mixed 20983 20984 := r20983
private theorem h49_51 : Mixed 20982 20984 := mixed_join (b:=20983) h49_50 h50_51
private theorem h48_51 : Mixed 20981 20984 := mixed_join (b:=20982) h48_49 h49_51
private theorem h51_52 : Mixed 20984 21001 := g20983
private theorem h52_53 : Mixed 21001 21002 := r21001
private theorem h53_54 : Mixed 21002 21011 := g21001
private theorem h52_54 : Mixed 21001 21011 := mixed_join (b:=21002) h52_53 h53_54
private theorem h51_54 : Mixed 20984 21011 := mixed_join (b:=21001) h51_52 h52_54
private theorem h48_54 : Mixed 20981 21011 := mixed_join (b:=20984) h48_51 h51_54
private theorem h54_55 : Mixed 21011 21012 := r21011
private theorem h55_56 : Mixed 21012 21013 := g21011
private theorem h56_57 : Mixed 21013 21014 := r21013
private theorem h55_57 : Mixed 21012 21014 := mixed_join (b:=21013) h55_56 h56_57
private theorem h54_57 : Mixed 21011 21014 := mixed_join (b:=21012) h54_55 h55_57
private theorem h57_58 : Mixed 21014 21017 := g21013
private theorem h58_59 : Mixed 21017 21018 := r21017
private theorem h59_60 : Mixed 21018 21019 := g21017
private theorem h58_60 : Mixed 21017 21019 := mixed_join (b:=21018) h58_59 h59_60
private theorem h57_60 : Mixed 21014 21019 := mixed_join (b:=21017) h57_58 h58_60
private theorem h54_60 : Mixed 21011 21019 := mixed_join (b:=21014) h54_57 h57_60
private theorem h48_60 : Mixed 20981 21019 := mixed_join (b:=21011) h48_54 h54_60
private theorem h60_61 : Mixed 21019 21020 := r21019
private theorem h61_62 : Mixed 21020 21023 := g21019
private theorem h62_63 : Mixed 21023 21024 := r21023
private theorem h61_63 : Mixed 21020 21024 := mixed_join (b:=21023) h61_62 h62_63
private theorem h60_63 : Mixed 21019 21024 := mixed_join (b:=21020) h60_61 h61_63
private theorem h63_64 : Mixed 21024 21031 := g21023
private theorem h64_65 : Mixed 21031 21032 := r21031
private theorem h65_66 : Mixed 21032 21059 := g21031
private theorem h64_66 : Mixed 21031 21059 := mixed_join (b:=21032) h64_65 h65_66
private theorem h63_66 : Mixed 21024 21059 := mixed_join (b:=21031) h63_64 h64_66
private theorem h60_66 : Mixed 21019 21059 := mixed_join (b:=21024) h60_63 h63_66
private theorem h66_67 : Mixed 21059 21060 := r21059
private theorem h67_68 : Mixed 21060 21061 := g21059
private theorem h68_69 : Mixed 21061 21062 := r21061
private theorem h67_69 : Mixed 21060 21062 := mixed_join (b:=21061) h67_68 h68_69
private theorem h66_69 : Mixed 21059 21062 := mixed_join (b:=21060) h66_67 h67_69
private theorem h69_70 : Mixed 21062 21067 := g21061
private theorem h70_71 : Mixed 21067 21068 := r21067
private theorem h71_72 : Mixed 21068 21089 := g21067
private theorem h70_72 : Mixed 21067 21089 := mixed_join (b:=21068) h70_71 h71_72
private theorem h69_72 : Mixed 21062 21089 := mixed_join (b:=21067) h69_70 h70_72
private theorem h66_72 : Mixed 21059 21089 := mixed_join (b:=21062) h66_69 h69_72
private theorem h60_72 : Mixed 21019 21089 := mixed_join (b:=21059) h60_66 h66_72
private theorem h48_72 : Mixed 20981 21089 := mixed_join (b:=21019) h48_60 h60_72
private theorem h72_73 : Mixed 21089 21090 := r21089
private theorem h73_74 : Mixed 21090 21101 := g21089
private theorem h74_75 : Mixed 21101 21102 := r21101
private theorem h73_75 : Mixed 21090 21102 := mixed_join (b:=21101) h73_74 h74_75
private theorem h72_75 : Mixed 21089 21102 := mixed_join (b:=21090) h72_73 h73_75
private theorem h75_76 : Mixed 21102 21107 := g21101
private theorem h76_77 : Mixed 21107 21108 := r21107
private theorem h77_78 : Mixed 21108 21121 := g21107
private theorem h76_78 : Mixed 21107 21121 := mixed_join (b:=21108) h76_77 h77_78
private theorem h75_78 : Mixed 21102 21121 := mixed_join (b:=21107) h75_76 h76_78
private theorem h72_78 : Mixed 21089 21121 := mixed_join (b:=21102) h72_75 h75_78
private theorem h78_79 : Mixed 21121 21122 := r21121
private theorem h79_80 : Mixed 21122 21139 := g21121
private theorem h80_81 : Mixed 21139 21140 := r21139
private theorem h79_81 : Mixed 21122 21140 := mixed_join (b:=21139) h79_80 h80_81
private theorem h78_81 : Mixed 21121 21140 := mixed_join (b:=21122) h78_79 h79_81
private theorem h81_82 : Mixed 21140 21143 := g21139
private theorem h82_83 : Mixed 21143 21144 := r21143
private theorem h83_84 : Mixed 21144 21149 := g21143
private theorem h82_84 : Mixed 21143 21149 := mixed_join (b:=21144) h82_83 h83_84
private theorem h81_84 : Mixed 21140 21149 := mixed_join (b:=21143) h81_82 h82_84
private theorem h78_84 : Mixed 21121 21149 := mixed_join (b:=21140) h78_81 h81_84
private theorem h72_84 : Mixed 21089 21149 := mixed_join (b:=21121) h72_78 h78_84
private theorem h84_85 : Mixed 21149 21150 := r21149
private theorem h85_86 : Mixed 21150 21157 := g21149
private theorem h86_87 : Mixed 21157 21158 := r21157
private theorem h85_87 : Mixed 21150 21158 := mixed_join (b:=21157) h85_86 h86_87
private theorem h84_87 : Mixed 21149 21158 := mixed_join (b:=21150) h84_85 h85_87
private theorem h87_88 : Mixed 21158 21163 := g21157
private theorem h88_89 : Mixed 21163 21164 := r21163
private theorem h89_90 : Mixed 21164 21169 := g21163
private theorem h88_90 : Mixed 21163 21169 := mixed_join (b:=21164) h88_89 h89_90
private theorem h87_90 : Mixed 21158 21169 := mixed_join (b:=21163) h87_88 h88_90
private theorem h84_90 : Mixed 21149 21169 := mixed_join (b:=21158) h84_87 h87_90
private theorem h90_91 : Mixed 21169 21170 := r21169
private theorem h91_92 : Mixed 21170 21179 := g21169
private theorem h92_93 : Mixed 21179 21180 := r21179
private theorem h91_93 : Mixed 21170 21180 := mixed_join (b:=21179) h91_92 h92_93
private theorem h90_93 : Mixed 21169 21180 := mixed_join (b:=21170) h90_91 h91_93
private theorem h93_94 : Mixed 21180 21187 := g21179
private theorem h94_95 : Mixed 21187 21188 := r21187
private theorem h95_96 : Mixed 21188 21191 := g21187
private theorem h94_96 : Mixed 21187 21191 := mixed_join (b:=21188) h94_95 h95_96
private theorem h93_96 : Mixed 21180 21191 := mixed_join (b:=21187) h93_94 h94_96
private theorem h90_96 : Mixed 21169 21191 := mixed_join (b:=21180) h90_93 h93_96
private theorem h84_96 : Mixed 21149 21191 := mixed_join (b:=21169) h84_90 h90_96
private theorem h72_96 : Mixed 21089 21191 := mixed_join (b:=21149) h72_84 h84_96
private theorem h48_96 : Mixed 20981 21191 := mixed_join (b:=21089) h48_72 h72_96
private theorem h0_96 : Mixed 20743 21191 := mixed_join (b:=20981) h0_48 h48_96
public theorem rows : Mixed 20743 21191 := h0_96
end ButheNumeric.Rect.RectGroup050
