module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup061
private theorem s25997x0_1 : Sum (candidate 25997) 1 192 (-1158) := checked (by decide +kernel)
private theorem s25997x1_2 : Sum (candidate 25997) 193 65 871 := checked (by decide +kernel)
private theorem s25997x0_2 : Sum (candidate 25997) 1 257 (-287) := join (a:=1) (n:=192) (m:=65) (z:=(-1158)) (w:=871) s25997x0_1 s25997x1_2
private theorem p25997x0_1 : Sum (page 25997) 0 32 35416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25997x1_2 : Sum (page 25997) 32 32 (-28601) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25997x0_2 : Sum (page 25997) 0 64 6815 := join (a:=0) (n:=32) (m:=32) (z:=35416) (w:=(-28601)) p25997x0_1 p25997x1_2
private theorem p25997x2_3 : Sum (page 25997) 64 32 (-36389) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25997x3_4 : Sum (page 25997) 96 32 25876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25997x4_5 : Sum (page 25997) 128 18 (-13747) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25997x3_5 : Sum (page 25997) 96 50 12129 := join (a:=96) (n:=32) (m:=18) (z:=25876) (w:=(-13747)) p25997x3_4 p25997x4_5
private theorem p25997x2_5 : Sum (page 25997) 64 82 (-24260) := join (a:=64) (n:=32) (m:=50) (z:=(-36389)) (w:=12129) p25997x2_3 p25997x3_5
private theorem p25997x0_5 : Sum (page 25997) 0 146 (-17445) := join (a:=0) (n:=64) (m:=82) (z:=6815) (w:=(-24260)) p25997x0_2 p25997x2_5
private theorem r25997 : Mixed 25997 25998 := rect_one (certify (K:=257) (blocks:=146) (s:=(-287)) (t:=(-17445)) (by decide +kernel) s25997x0_2 p25997x0_5 (by decide +kernel))
private theorem g25997 : Mixed 25998 25999 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s25999x0_1 : Sum (candidate 25999) 1 192 (-1116) := checked (by decide +kernel)
private theorem s25999x1_2 : Sum (candidate 25999) 193 65 906 := checked (by decide +kernel)
private theorem s25999x0_2 : Sum (candidate 25999) 1 257 (-210) := join (a:=1) (n:=192) (m:=65) (z:=(-1116)) (w:=906) s25999x0_1 s25999x1_2
private theorem p25999x0_1 : Sum (page 25999) 0 32 35399 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25999x1_2 : Sum (page 25999) 32 32 (-28637) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25999x0_2 : Sum (page 25999) 0 64 6762 := join (a:=0) (n:=32) (m:=32) (z:=35399) (w:=(-28637)) p25999x0_1 p25999x1_2
private theorem p25999x2_3 : Sum (page 25999) 64 32 (-36410) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25999x3_4 : Sum (page 25999) 96 32 25886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25999x4_5 : Sum (page 25999) 128 18 (-13760) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25999x3_5 : Sum (page 25999) 96 50 12126 := join (a:=96) (n:=32) (m:=18) (z:=25886) (w:=(-13760)) p25999x3_4 p25999x4_5
private theorem p25999x2_5 : Sum (page 25999) 64 82 (-24284) := join (a:=64) (n:=32) (m:=50) (z:=(-36410)) (w:=12126) p25999x2_3 p25999x3_5
private theorem p25999x0_5 : Sum (page 25999) 0 146 (-17522) := join (a:=0) (n:=64) (m:=82) (z:=6762) (w:=(-24284)) p25999x0_2 p25999x2_5
private theorem r25999 : Mixed 25999 26000 := rect_one (certify (K:=257) (blocks:=146) (s:=(-210)) (t:=(-17522)) (by decide +kernel) s25999x0_2 p25999x0_5 (by decide +kernel))
private theorem g25999 : Mixed 26000 26003 := from_sparse (skip_interval (n:=3) (w:=0x8d610) (by decide +kernel))
private theorem s26003x0_1 : Sum (candidate 26003) 1 192 (-1165) := checked (by decide +kernel)
private theorem s26003x1_2 : Sum (candidate 26003) 193 65 831 := checked (by decide +kernel)
private theorem s26003x0_2 : Sum (candidate 26003) 1 257 (-334) := join (a:=1) (n:=192) (m:=65) (z:=(-1165)) (w:=831) s26003x0_1 s26003x1_2
private theorem p26003x0_1 : Sum (page 26003) 0 32 35393 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26003x1_2 : Sum (page 26003) 32 32 (-28544) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26003x0_2 : Sum (page 26003) 0 64 6849 := join (a:=0) (n:=32) (m:=32) (z:=35393) (w:=(-28544)) p26003x0_1 p26003x1_2
private theorem p26003x2_3 : Sum (page 26003) 64 32 (-36392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26003x3_4 : Sum (page 26003) 96 32 25868 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26003x4_5 : Sum (page 26003) 128 18 (-13723) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26003x3_5 : Sum (page 26003) 96 50 12145 := join (a:=96) (n:=32) (m:=18) (z:=25868) (w:=(-13723)) p26003x3_4 p26003x4_5
private theorem p26003x2_5 : Sum (page 26003) 64 82 (-24247) := join (a:=64) (n:=32) (m:=50) (z:=(-36392)) (w:=12145) p26003x2_3 p26003x3_5
private theorem p26003x0_5 : Sum (page 26003) 0 146 (-17398) := join (a:=0) (n:=64) (m:=82) (z:=6849) (w:=(-24247)) p26003x0_2 p26003x2_5
private theorem r26003 : Mixed 26003 26004 := rect_one (certify (K:=257) (blocks:=146) (s:=(-334)) (t:=(-17398)) (by decide +kernel) s26003x0_2 p26003x0_5 (by decide +kernel))
private theorem g26003 : Mixed 26004 26017 := from_sparse (skip_interval (n:=13) (w:=0x20028080604098083e08018080a04) (by decide +kernel))
private theorem s26017x0_1 : Sum (candidate 26017) 1 192 (-1180) := checked (by decide +kernel)
private theorem s26017x1_2 : Sum (candidate 26017) 193 65 898 := checked (by decide +kernel)
private theorem s26017x0_2 : Sum (candidate 26017) 1 257 (-282) := join (a:=1) (n:=192) (m:=65) (z:=(-1180)) (w:=898) s26017x0_1 s26017x1_2
private theorem p26017x0_1 : Sum (page 26017) 0 32 35355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26017x1_2 : Sum (page 26017) 32 32 (-28505) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26017x0_2 : Sum (page 26017) 0 64 6850 := join (a:=0) (n:=32) (m:=32) (z:=35355) (w:=(-28505)) p26017x0_1 p26017x1_2
private theorem p26017x2_3 : Sum (page 26017) 64 32 (-36380) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26017x3_4 : Sum (page 26017) 96 32 25854 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26017x4_5 : Sum (page 26017) 128 18 (-13774) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26017x3_5 : Sum (page 26017) 96 50 12080 := join (a:=96) (n:=32) (m:=18) (z:=25854) (w:=(-13774)) p26017x3_4 p26017x4_5
private theorem p26017x2_5 : Sum (page 26017) 64 82 (-24300) := join (a:=64) (n:=32) (m:=50) (z:=(-36380)) (w:=12080) p26017x2_3 p26017x3_5
private theorem p26017x0_5 : Sum (page 26017) 0 146 (-17450) := join (a:=0) (n:=64) (m:=82) (z:=6850) (w:=(-24300)) p26017x0_2 p26017x2_5
private theorem r26017 : Mixed 26017 26018 := rect_one (certify (K:=257) (blocks:=146) (s:=(-282)) (t:=(-17450)) (by decide +kernel) s26017x0_2 p26017x0_5 (by decide +kernel))
private theorem g26017 : Mixed 26018 26021 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s26021x0_1 : Sum (candidate 26021) 1 192 (-1159) := checked (by decide +kernel)
private theorem s26021x1_2 : Sum (candidate 26021) 193 65 866 := checked (by decide +kernel)
private theorem s26021x0_2 : Sum (candidate 26021) 1 257 (-293) := join (a:=1) (n:=192) (m:=65) (z:=(-1159)) (w:=866) s26021x0_1 s26021x1_2
private theorem p26021x0_1 : Sum (page 26021) 0 32 35395 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26021x1_2 : Sum (page 26021) 32 32 (-28493) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26021x0_2 : Sum (page 26021) 0 64 6902 := join (a:=0) (n:=32) (m:=32) (z:=35395) (w:=(-28493)) p26021x0_1 p26021x1_2
private theorem p26021x2_3 : Sum (page 26021) 64 32 (-36422) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26021x3_4 : Sum (page 26021) 96 32 25845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26021x4_5 : Sum (page 26021) 128 18 (-13764) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26021x3_5 : Sum (page 26021) 96 50 12081 := join (a:=96) (n:=32) (m:=18) (z:=25845) (w:=(-13764)) p26021x3_4 p26021x4_5
private theorem p26021x2_5 : Sum (page 26021) 64 82 (-24341) := join (a:=64) (n:=32) (m:=50) (z:=(-36422)) (w:=12081) p26021x2_3 p26021x3_5
private theorem p26021x0_5 : Sum (page 26021) 0 146 (-17439) := join (a:=0) (n:=64) (m:=82) (z:=6902) (w:=(-24341)) p26021x0_2 p26021x2_5
private theorem r26021 : Mixed 26021 26022 := rect_one (certify (K:=257) (blocks:=146) (s:=(-293)) (t:=(-17439)) (by decide +kernel) s26021x0_2 p26021x0_5 (by decide +kernel))
private theorem g26021 : Mixed 26022 26029 := from_sparse (skip_interval (n:=7) (w:=0x102202018206a02) (by decide +kernel))
private theorem s26029x0_1 : Sum (candidate 26029) 1 192 (-1172) := checked (by decide +kernel)
private theorem s26029x1_2 : Sum (candidate 26029) 193 64 944 := checked (by decide +kernel)
private theorem s26029x0_2 : Sum (candidate 26029) 1 256 (-228) := join (a:=1) (n:=192) (m:=64) (z:=(-1172)) (w:=944) s26029x0_1 s26029x1_2
private theorem p26029x0_1 : Sum (page 26029) 0 32 35390 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26029x1_2 : Sum (page 26029) 32 32 (-28509) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26029x0_2 : Sum (page 26029) 0 64 6881 := join (a:=0) (n:=32) (m:=32) (z:=35390) (w:=(-28509)) p26029x0_1 p26029x1_2
private theorem p26029x2_3 : Sum (page 26029) 64 32 (-36411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26029x3_4 : Sum (page 26029) 96 32 25841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26029x4_5 : Sum (page 26029) 128 18 (-13746) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26029x3_5 : Sum (page 26029) 96 50 12095 := join (a:=96) (n:=32) (m:=18) (z:=25841) (w:=(-13746)) p26029x3_4 p26029x4_5
private theorem p26029x2_5 : Sum (page 26029) 64 82 (-24316) := join (a:=64) (n:=32) (m:=50) (z:=(-36411)) (w:=12095) p26029x2_3 p26029x3_5
private theorem p26029x0_5 : Sum (page 26029) 0 146 (-17435) := join (a:=0) (n:=64) (m:=82) (z:=6881) (w:=(-24316)) p26029x0_2 p26029x2_5
private theorem r26029 : Mixed 26029 26030 := rect_one (certify (K:=256) (blocks:=146) (s:=(-228)) (t:=(-17435)) (by decide +kernel) s26029x0_2 p26029x0_5 (by decide +kernel))
private theorem g26029 : Mixed 26030 26041 := from_sparse (skip_interval (n:=11) (w:=0x201a02048100a02038400602) (by decide +kernel))
private theorem s26041x0_1 : Sum (candidate 26041) 1 192 (-1199) := checked (by decide +kernel)
private theorem s26041x1_2 : Sum (candidate 26041) 193 64 991 := checked (by decide +kernel)
private theorem s26041x0_2 : Sum (candidate 26041) 1 256 (-208) := join (a:=1) (n:=192) (m:=64) (z:=(-1199)) (w:=991) s26041x0_1 s26041x1_2
private theorem p26041x0_1 : Sum (page 26041) 0 32 35402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26041x1_2 : Sum (page 26041) 32 32 (-28522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26041x0_2 : Sum (page 26041) 0 64 6880 := join (a:=0) (n:=32) (m:=32) (z:=35402) (w:=(-28522)) p26041x0_1 p26041x1_2
private theorem p26041x2_3 : Sum (page 26041) 64 32 (-36397) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26041x3_4 : Sum (page 26041) 96 32 25838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26041x4_5 : Sum (page 26041) 128 18 (-13776) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26041x3_5 : Sum (page 26041) 96 50 12062 := join (a:=96) (n:=32) (m:=18) (z:=25838) (w:=(-13776)) p26041x3_4 p26041x4_5
private theorem p26041x2_5 : Sum (page 26041) 64 82 (-24335) := join (a:=64) (n:=32) (m:=50) (z:=(-36397)) (w:=12062) p26041x2_3 p26041x3_5
private theorem p26041x0_5 : Sum (page 26041) 0 146 (-17455) := join (a:=0) (n:=64) (m:=82) (z:=6880) (w:=(-24335)) p26041x0_2 p26041x2_5
private theorem r26041 : Mixed 26041 26042 := rect_one (certify (K:=256) (blocks:=146) (s:=(-208)) (t:=(-17455)) (by decide +kernel) s26041x0_2 p26041x0_5 (by decide +kernel))
private theorem g26041 : Mixed 26042 26053 := from_sparse (skip_interval (n:=11) (w:=0x10da02019000e02028100602) (by decide +kernel))
private theorem s26053x0_1 : Sum (candidate 26053) 1 192 (-1223) := checked (by decide +kernel)
private theorem s26053x1_2 : Sum (candidate 26053) 193 64 937 := checked (by decide +kernel)
private theorem s26053x0_2 : Sum (candidate 26053) 1 256 (-286) := join (a:=1) (n:=192) (m:=64) (z:=(-1223)) (w:=937) s26053x0_1 s26053x1_2
private theorem p26053x0_1 : Sum (page 26053) 0 32 35352 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26053x1_2 : Sum (page 26053) 32 32 (-28463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26053x0_2 : Sum (page 26053) 0 64 6889 := join (a:=0) (n:=32) (m:=32) (z:=35352) (w:=(-28463)) p26053x0_1 p26053x1_2
private theorem p26053x2_3 : Sum (page 26053) 64 32 (-36355) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26053x3_4 : Sum (page 26053) 96 32 25794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26053x4_5 : Sum (page 26053) 128 18 (-13705) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26053x3_5 : Sum (page 26053) 96 50 12089 := join (a:=96) (n:=32) (m:=18) (z:=25794) (w:=(-13705)) p26053x3_4 p26053x4_5
private theorem p26053x2_5 : Sum (page 26053) 64 82 (-24266) := join (a:=64) (n:=32) (m:=50) (z:=(-36355)) (w:=12089) p26053x2_3 p26053x3_5
private theorem p26053x0_5 : Sum (page 26053) 0 146 (-17377) := join (a:=0) (n:=64) (m:=82) (z:=6889) (w:=(-24266)) p26053x0_2 p26053x2_5
private theorem r26053 : Mixed 26053 26054 := rect_one (certify (K:=256) (blocks:=146) (s:=(-286)) (t:=(-17377)) (by decide +kernel) s26053x0_2 p26053x0_5 (by decide +kernel))
private theorem g26053 : Mixed 26054 26083 := from_sparse (skip_interval (n:=29) (w:=0x20588006022c8103202048203e02418100602028408602018101602238203602) (by decide +kernel))
private theorem s26083x0_1 : Sum (candidate 26083) 1 192 (-1166) := checked (by decide +kernel)
private theorem s26083x1_2 : Sum (candidate 26083) 193 64 854 := checked (by decide +kernel)
private theorem s26083x0_2 : Sum (candidate 26083) 1 256 (-312) := join (a:=1) (n:=192) (m:=64) (z:=(-1166)) (w:=854) s26083x0_1 s26083x1_2
private theorem p26083x0_1 : Sum (page 26083) 0 32 35300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26083x1_2 : Sum (page 26083) 32 32 (-28333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26083x0_2 : Sum (page 26083) 0 64 6967 := join (a:=0) (n:=32) (m:=32) (z:=35300) (w:=(-28333)) p26083x0_1 p26083x1_2
private theorem p26083x2_3 : Sum (page 26083) 64 32 (-36346) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26083x3_4 : Sum (page 26083) 96 32 25751 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26083x4_5 : Sum (page 26083) 128 18 (-13723) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26083x3_5 : Sum (page 26083) 96 50 12028 := join (a:=96) (n:=32) (m:=18) (z:=25751) (w:=(-13723)) p26083x3_4 p26083x4_5
private theorem p26083x2_5 : Sum (page 26083) 64 82 (-24318) := join (a:=64) (n:=32) (m:=50) (z:=(-36346)) (w:=12028) p26083x2_3 p26083x3_5
private theorem p26083x0_5 : Sum (page 26083) 0 146 (-17351) := join (a:=0) (n:=64) (m:=82) (z:=6967) (w:=(-24318)) p26083x0_2 p26083x2_5
private theorem r26083 : Mixed 26083 26084 := rect_one (certify (K:=256) (blocks:=146) (s:=(-312)) (t:=(-17351)) (by decide +kernel) s26083x0_2 p26083x0_5 (by decide +kernel))
private theorem g26083 : Mixed 26084 26099 := from_sparse (skip_interval (n:=15) (w:=0x8061002808c204048080e08098080604) (by decide +kernel))
private theorem s26099x0_1 : Sum (candidate 26099) 1 192 (-1116) := checked (by decide +kernel)
private theorem s26099x1_2 : Sum (candidate 26099) 193 64 893 := checked (by decide +kernel)
private theorem s26099x0_2 : Sum (candidate 26099) 1 256 (-223) := join (a:=1) (n:=192) (m:=64) (z:=(-1116)) (w:=893) s26099x0_1 s26099x1_2
private theorem p26099x0_1 : Sum (page 26099) 0 32 35258 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26099x1_2 : Sum (page 26099) 32 32 (-28485) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26099x0_2 : Sum (page 26099) 0 64 6773 := join (a:=0) (n:=32) (m:=32) (z:=35258) (w:=(-28485)) p26099x0_1 p26099x1_2
private theorem p26099x2_3 : Sum (page 26099) 64 32 (-36296) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26099x3_4 : Sum (page 26099) 96 32 25765 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26099x4_5 : Sum (page 26099) 128 18 (-13682) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26099x3_5 : Sum (page 26099) 96 50 12083 := join (a:=96) (n:=32) (m:=18) (z:=25765) (w:=(-13682)) p26099x3_4 p26099x4_5
private theorem p26099x2_5 : Sum (page 26099) 64 82 (-24213) := join (a:=64) (n:=32) (m:=50) (z:=(-36296)) (w:=12083) p26099x2_3 p26099x3_5
private theorem p26099x0_5 : Sum (page 26099) 0 146 (-17440) := join (a:=0) (n:=64) (m:=82) (z:=6773) (w:=(-24213)) p26099x0_2 p26099x2_5
private theorem r26099 : Mixed 26099 26100 := rect_one (certify (K:=256) (blocks:=146) (s:=(-223)) (t:=(-17440)) (by decide +kernel) s26099x0_2 p26099x0_5 (by decide +kernel))
private theorem g26099 : Mixed 26100 26107 := from_sparse (skip_interval (n:=7) (w:=0x80a08018085604) (by decide +kernel))
private theorem s26107x0_1 : Sum (candidate 26107) 1 192 (-1170) := checked (by decide +kernel)
private theorem s26107x1_2 : Sum (candidate 26107) 193 64 888 := checked (by decide +kernel)
private theorem s26107x0_2 : Sum (candidate 26107) 1 256 (-282) := join (a:=1) (n:=192) (m:=64) (z:=(-1170)) (w:=888) s26107x0_1 s26107x1_2
private theorem p26107x0_1 : Sum (page 26107) 0 32 35272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26107x1_2 : Sum (page 26107) 32 32 (-28357) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26107x0_2 : Sum (page 26107) 0 64 6915 := join (a:=0) (n:=32) (m:=32) (z:=35272) (w:=(-28357)) p26107x0_1 p26107x1_2
private theorem p26107x2_3 : Sum (page 26107) 64 32 (-36367) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26107x3_4 : Sum (page 26107) 96 32 25761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26107x4_5 : Sum (page 26107) 128 18 (-13690) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26107x3_5 : Sum (page 26107) 96 50 12071 := join (a:=96) (n:=32) (m:=18) (z:=25761) (w:=(-13690)) p26107x3_4 p26107x4_5
private theorem p26107x2_5 : Sum (page 26107) 64 82 (-24296) := join (a:=64) (n:=32) (m:=50) (z:=(-36367)) (w:=12071) p26107x2_3 p26107x3_5
private theorem p26107x0_5 : Sum (page 26107) 0 146 (-17381) := join (a:=0) (n:=64) (m:=82) (z:=6915) (w:=(-24296)) p26107x0_2 p26107x2_5
private theorem r26107 : Mixed 26107 26108 := rect_one (certify (K:=256) (blocks:=146) (s:=(-282)) (t:=(-17381)) (by decide +kernel) s26107x0_2 p26107x0_5 (by decide +kernel))
private theorem g26107 : Mixed 26108 26111 := from_sparse (skip_interval (n:=3) (w:=0x83604) (by decide +kernel))
private theorem s26111x0_1 : Sum (candidate 26111) 1 192 (-1148) := checked (by decide +kernel)
private theorem s26111x1_2 : Sum (candidate 26111) 193 64 928 := checked (by decide +kernel)
private theorem s26111x0_2 : Sum (candidate 26111) 1 256 (-220) := join (a:=1) (n:=192) (m:=64) (z:=(-1148)) (w:=928) s26111x0_1 s26111x1_2
private theorem p26111x0_1 : Sum (page 26111) 0 32 35257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26111x1_2 : Sum (page 26111) 32 32 (-28366) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26111x0_2 : Sum (page 26111) 0 64 6891 := join (a:=0) (n:=32) (m:=32) (z:=35257) (w:=(-28366)) p26111x0_1 p26111x1_2
private theorem p26111x2_3 : Sum (page 26111) 64 32 (-36376) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26111x3_4 : Sum (page 26111) 96 32 25753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26111x4_5 : Sum (page 26111) 128 18 (-13711) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26111x3_5 : Sum (page 26111) 96 50 12042 := join (a:=96) (n:=32) (m:=18) (z:=25753) (w:=(-13711)) p26111x3_4 p26111x4_5
private theorem p26111x2_5 : Sum (page 26111) 64 82 (-24334) := join (a:=64) (n:=32) (m:=50) (z:=(-36376)) (w:=12042) p26111x2_3 p26111x3_5
private theorem p26111x0_5 : Sum (page 26111) 0 146 (-17443) := join (a:=0) (n:=64) (m:=82) (z:=6891) (w:=(-24334)) p26111x0_2 p26111x2_5
private theorem r26111 : Mixed 26111 26112 := rect_one (certify (K:=256) (blocks:=146) (s:=(-220)) (t:=(-17443)) (by decide +kernel) s26111x0_2 p26111x0_5 (by decide +kernel))
private theorem g26111 : Mixed 26112 26113 := from_sparse (skip_interval (n:=1) (w:=0x33) (by decide +kernel))
private theorem s26113x0_1 : Sum (candidate 26113) 1 192 (-1096) := checked (by decide +kernel)
private theorem s26113x1_2 : Sum (candidate 26113) 193 64 920 := checked (by decide +kernel)
private theorem s26113x0_2 : Sum (candidate 26113) 1 256 (-176) := join (a:=1) (n:=192) (m:=64) (z:=(-1096)) (w:=920) s26113x0_1 s26113x1_2
private theorem p26113x0_1 : Sum (page 26113) 0 32 35275 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26113x1_2 : Sum (page 26113) 32 32 (-28444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26113x0_2 : Sum (page 26113) 0 64 6831 := join (a:=0) (n:=32) (m:=32) (z:=35275) (w:=(-28444)) p26113x0_1 p26113x1_2
private theorem p26113x2_3 : Sum (page 26113) 64 32 (-36369) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26113x3_4 : Sum (page 26113) 96 32 25766 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26113x4_5 : Sum (page 26113) 128 18 (-13715) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26113x3_5 : Sum (page 26113) 96 50 12051 := join (a:=96) (n:=32) (m:=18) (z:=25766) (w:=(-13715)) p26113x3_4 p26113x4_5
private theorem p26113x2_5 : Sum (page 26113) 64 82 (-24318) := join (a:=64) (n:=32) (m:=50) (z:=(-36369)) (w:=12051) p26113x2_3 p26113x3_5
private theorem p26113x0_5 : Sum (page 26113) 0 146 (-17487) := join (a:=0) (n:=64) (m:=82) (z:=6831) (w:=(-24318)) p26113x0_2 p26113x2_5
private theorem r26113 : Mixed 26113 26114 := rect_one (certify (K:=256) (blocks:=146) (s:=(-176)) (t:=(-17487)) (by decide +kernel) s26113x0_2 p26113x0_5 (by decide +kernel))
private theorem g26113 : Mixed 26114 26119 := from_sparse (skip_interval (n:=5) (w:=0x2188100602) (by decide +kernel))
private theorem s26119x0_1 : Sum (candidate 26119) 1 192 (-1071) := checked (by decide +kernel)
private theorem s26119x1_2 : Sum (candidate 26119) 193 64 846 := checked (by decide +kernel)
private theorem s26119x0_2 : Sum (candidate 26119) 1 256 (-225) := join (a:=1) (n:=192) (m:=64) (z:=(-1071)) (w:=846) s26119x0_1 s26119x1_2
private theorem p26119x0_1 : Sum (page 26119) 0 32 35272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26119x1_2 : Sum (page 26119) 32 32 (-28473) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26119x0_2 : Sum (page 26119) 0 64 6799 := join (a:=0) (n:=32) (m:=32) (z:=35272) (w:=(-28473)) p26119x0_1 p26119x1_2
private theorem p26119x2_3 : Sum (page 26119) 64 32 (-36272) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26119x3_4 : Sum (page 26119) 96 32 25748 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26119x4_5 : Sum (page 26119) 128 18 (-13713) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26119x3_5 : Sum (page 26119) 96 50 12035 := join (a:=96) (n:=32) (m:=18) (z:=25748) (w:=(-13713)) p26119x3_4 p26119x4_5
private theorem p26119x2_5 : Sum (page 26119) 64 82 (-24237) := join (a:=64) (n:=32) (m:=50) (z:=(-36272)) (w:=12035) p26119x2_3 p26119x3_5
private theorem p26119x0_5 : Sum (page 26119) 0 146 (-17438) := join (a:=0) (n:=64) (m:=82) (z:=6799) (w:=(-24237)) p26119x0_2 p26119x2_5
private theorem r26119 : Mixed 26119 26120 := rect_one (certify (K:=256) (blocks:=146) (s:=(-225)) (t:=(-17438)) (by decide +kernel) s26119x0_2 p26119x0_5 (by decide +kernel))
private theorem g26119 : Mixed 26120 26141 := from_sparse (skip_interval (n:=21) (w:=0x401808760802808060403808221004808fa044b8080608) (by decide +kernel))
private theorem s26141x0_1 : Sum (candidate 26141) 1 192 (-1181) := checked (by decide +kernel)
private theorem s26141x1_2 : Sum (candidate 26141) 193 65 811 := checked (by decide +kernel)
private theorem s26141x0_2 : Sum (candidate 26141) 1 257 (-370) := join (a:=1) (n:=192) (m:=65) (z:=(-1181)) (w:=811) s26141x0_1 s26141x1_2
private theorem p26141x0_1 : Sum (page 26141) 0 32 35220 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26141x1_2 : Sum (page 26141) 32 32 (-28364) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26141x0_2 : Sum (page 26141) 0 64 6856 := join (a:=0) (n:=32) (m:=32) (z:=35220) (w:=(-28364)) p26141x0_1 p26141x1_2
private theorem p26141x2_3 : Sum (page 26141) 64 32 (-36233) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26141x3_4 : Sum (page 26141) 96 32 25727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26141x4_5 : Sum (page 26141) 128 17 (-8058) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26141x3_5 : Sum (page 26141) 96 49 17669 := join (a:=96) (n:=32) (m:=17) (z:=25727) (w:=(-8058)) p26141x3_4 p26141x4_5
private theorem p26141x2_5 : Sum (page 26141) 64 81 (-18564) := join (a:=64) (n:=32) (m:=49) (z:=(-36233)) (w:=17669) p26141x2_3 p26141x3_5
private theorem p26141x0_5 : Sum (page 26141) 0 145 (-11708) := join (a:=0) (n:=64) (m:=81) (z:=6856) (w:=(-18564)) p26141x0_2 p26141x2_5
private theorem r26141 : Mixed 26141 26142 := rect_one (certify (K:=257) (blocks:=145) (s:=(-370)) (t:=(-11708)) (by decide +kernel) s26141x0_2 p26141x0_5 (by decide +kernel))
private theorem g26141 : Mixed 26142 26153 := from_sparse (skip_interval (n:=11) (w:=0x200602278101602048801a02) (by decide +kernel))
private theorem s26153x0_1 : Sum (candidate 26153) 1 192 (-1214) := checked (by decide +kernel)
private theorem s26153x1_2 : Sum (candidate 26153) 193 65 861 := checked (by decide +kernel)
private theorem s26153x0_2 : Sum (candidate 26153) 1 257 (-353) := join (a:=1) (n:=192) (m:=65) (z:=(-1214)) (w:=861) s26153x0_1 s26153x1_2
private theorem p26153x0_1 : Sum (page 26153) 0 32 35247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26153x1_2 : Sum (page 26153) 32 32 (-28360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26153x0_2 : Sum (page 26153) 0 64 6887 := join (a:=0) (n:=32) (m:=32) (z:=35247) (w:=(-28360)) p26153x0_1 p26153x1_2
private theorem p26153x2_3 : Sum (page 26153) 64 32 (-36255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26153x3_4 : Sum (page 26153) 96 32 25662 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26153x4_5 : Sum (page 26153) 128 17 (-8019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26153x3_5 : Sum (page 26153) 96 49 17643 := join (a:=96) (n:=32) (m:=17) (z:=25662) (w:=(-8019)) p26153x3_4 p26153x4_5
private theorem p26153x2_5 : Sum (page 26153) 64 81 (-18612) := join (a:=64) (n:=32) (m:=49) (z:=(-36255)) (w:=17643) p26153x2_3 p26153x3_5
private theorem p26153x0_5 : Sum (page 26153) 0 145 (-11725) := join (a:=0) (n:=64) (m:=81) (z:=6887) (w:=(-18612)) p26153x0_2 p26153x2_5
private theorem r26153 : Mixed 26153 26154 := rect_one (certify (K:=257) (blocks:=145) (s:=(-353)) (t:=(-11725)) (by decide +kernel) s26153x0_2 p26153x0_5 (by decide +kernel))
private theorem g26153 : Mixed 26154 26161 := from_sparse (skip_interval (n:=7) (w:=0x400e02018100a02) (by decide +kernel))
private theorem s26161x0_1 : Sum (candidate 26161) 1 192 (-1155) := checked (by decide +kernel)
private theorem s26161x1_2 : Sum (candidate 26161) 193 65 866 := checked (by decide +kernel)
private theorem s26161x0_2 : Sum (candidate 26161) 1 257 (-289) := join (a:=1) (n:=192) (m:=65) (z:=(-1155)) (w:=866) s26161x0_1 s26161x1_2
private theorem p26161x0_1 : Sum (page 26161) 0 32 35168 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26161x1_2 : Sum (page 26161) 32 32 (-28342) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26161x0_2 : Sum (page 26161) 0 64 6826 := join (a:=0) (n:=32) (m:=32) (z:=35168) (w:=(-28342)) p26161x0_1 p26161x1_2
private theorem p26161x2_3 : Sum (page 26161) 64 32 (-36260) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26161x3_4 : Sum (page 26161) 96 32 25648 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26161x4_5 : Sum (page 26161) 128 17 (-8003) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26161x3_5 : Sum (page 26161) 96 49 17645 := join (a:=96) (n:=32) (m:=17) (z:=25648) (w:=(-8003)) p26161x3_4 p26161x4_5
private theorem p26161x2_5 : Sum (page 26161) 64 81 (-18615) := join (a:=64) (n:=32) (m:=49) (z:=(-36260)) (w:=17645) p26161x2_3 p26161x3_5
private theorem p26161x0_5 : Sum (page 26161) 0 145 (-11789) := join (a:=0) (n:=64) (m:=81) (z:=6826) (w:=(-18615)) p26161x0_2 p26161x2_5
private theorem r26161 : Mixed 26161 26162 := rect_one (certify (K:=257) (blocks:=145) (s:=(-289)) (t:=(-11789)) (by decide +kernel) s26161x0_2 p26161x0_5 (by decide +kernel))
private theorem g26161 : Mixed 26162 26171 := from_sparse (skip_interval (n:=9) (w:=0x201821120202810a202) (by decide +kernel))
private theorem s26171x0_1 : Sum (candidate 26171) 1 192 (-1125) := checked (by decide +kernel)
private theorem s26171x1_2 : Sum (candidate 26171) 193 65 892 := checked (by decide +kernel)
private theorem s26171x0_2 : Sum (candidate 26171) 1 257 (-233) := join (a:=1) (n:=192) (m:=65) (z:=(-1125)) (w:=892) s26171x0_1 s26171x1_2
private theorem p26171x0_1 : Sum (page 26171) 0 32 35130 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26171x1_2 : Sum (page 26171) 32 32 (-28349) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26171x0_2 : Sum (page 26171) 0 64 6781 := join (a:=0) (n:=32) (m:=32) (z:=35130) (w:=(-28349)) p26171x0_1 p26171x1_2
private theorem p26171x2_3 : Sum (page 26171) 64 32 (-36292) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26171x3_4 : Sum (page 26171) 96 32 25689 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26171x4_5 : Sum (page 26171) 128 17 (-8023) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26171x3_5 : Sum (page 26171) 96 49 17666 := join (a:=96) (n:=32) (m:=17) (z:=25689) (w:=(-8023)) p26171x3_4 p26171x4_5
private theorem p26171x2_5 : Sum (page 26171) 64 81 (-18626) := join (a:=64) (n:=32) (m:=49) (z:=(-36292)) (w:=17666) p26171x2_3 p26171x3_5
private theorem p26171x0_5 : Sum (page 26171) 0 145 (-11845) := join (a:=0) (n:=64) (m:=81) (z:=6781) (w:=(-18626)) p26171x0_2 p26171x2_5
private theorem r26171 : Mixed 26171 26172 := rect_one (certify (K:=257) (blocks:=145) (s:=(-233)) (t:=(-11845)) (by decide +kernel) s26171x0_2 p26171x0_5 (by decide +kernel))
private theorem g26171 : Mixed 26172 26177 := from_sparse (skip_interval (n:=5) (w:=0x40018080e04) (by decide +kernel))
private theorem s26177x0_1 : Sum (candidate 26177) 1 192 (-1196) := checked (by decide +kernel)
private theorem s26177x1_2 : Sum (candidate 26177) 193 65 909 := checked (by decide +kernel)
private theorem s26177x0_2 : Sum (candidate 26177) 1 257 (-287) := join (a:=1) (n:=192) (m:=65) (z:=(-1196)) (w:=909) s26177x0_1 s26177x1_2
private theorem p26177x0_1 : Sum (page 26177) 0 32 35218 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26177x1_2 : Sum (page 26177) 32 32 (-28389) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26177x0_2 : Sum (page 26177) 0 64 6829 := join (a:=0) (n:=32) (m:=32) (z:=35218) (w:=(-28389)) p26177x0_1 p26177x1_2
private theorem p26177x2_3 : Sum (page 26177) 64 32 (-36269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26177x3_4 : Sum (page 26177) 96 32 25671 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26177x4_5 : Sum (page 26177) 128 17 (-8022) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26177x3_5 : Sum (page 26177) 96 49 17649 := join (a:=96) (n:=32) (m:=17) (z:=25671) (w:=(-8022)) p26177x3_4 p26177x4_5
private theorem p26177x2_5 : Sum (page 26177) 64 81 (-18620) := join (a:=64) (n:=32) (m:=49) (z:=(-36269)) (w:=17649) p26177x2_3 p26177x3_5
private theorem p26177x0_5 : Sum (page 26177) 0 145 (-11791) := join (a:=0) (n:=64) (m:=81) (z:=6829) (w:=(-18620)) p26177x0_2 p26177x2_5
private theorem r26177 : Mixed 26177 26178 := rect_one (certify (K:=257) (blocks:=145) (s:=(-287)) (t:=(-11791)) (by decide +kernel) s26177x0_2 p26177x0_5 (by decide +kernel))
private theorem g26177 : Mixed 26178 26183 := from_sparse (skip_interval (n:=5) (w:=0x2048105e02) (by decide +kernel))
private theorem s26183x0_1 : Sum (candidate 26183) 1 192 (-1263) := checked (by decide +kernel)
private theorem s26183x1_2 : Sum (candidate 26183) 193 65 850 := checked (by decide +kernel)
private theorem s26183x0_2 : Sum (candidate 26183) 1 257 (-413) := join (a:=1) (n:=192) (m:=65) (z:=(-1263)) (w:=850) s26183x0_1 s26183x1_2
private theorem p26183x0_1 : Sum (page 26183) 0 32 35146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26183x1_2 : Sum (page 26183) 32 32 (-28294) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26183x0_2 : Sum (page 26183) 0 64 6852 := join (a:=0) (n:=32) (m:=32) (z:=35146) (w:=(-28294)) p26183x0_1 p26183x1_2
private theorem p26183x2_3 : Sum (page 26183) 64 32 (-36136) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26183x3_4 : Sum (page 26183) 96 32 25669 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26183x4_5 : Sum (page 26183) 128 17 (-8050) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26183x3_5 : Sum (page 26183) 96 49 17619 := join (a:=96) (n:=32) (m:=17) (z:=25669) (w:=(-8050)) p26183x3_4 p26183x4_5
private theorem p26183x2_5 : Sum (page 26183) 64 81 (-18517) := join (a:=64) (n:=32) (m:=49) (z:=(-36136)) (w:=17619) p26183x2_3 p26183x3_5
private theorem p26183x0_5 : Sum (page 26183) 0 145 (-11665) := join (a:=0) (n:=64) (m:=81) (z:=6852) (w:=(-18517)) p26183x0_2 p26183x2_5
private theorem r26183 : Mixed 26183 26184 := rect_one (certify (K:=257) (blocks:=145) (s:=(-413)) (t:=(-11665)) (by decide +kernel) s26183x0_2 p26183x0_5 (by decide +kernel))
private theorem g26183 : Mixed 26184 26189 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s26189x0_1 : Sum (candidate 26189) 1 192 (-1328) := checked (by decide +kernel)
private theorem s26189x1_2 : Sum (candidate 26189) 193 65 762 := checked (by decide +kernel)
private theorem s26189x0_2 : Sum (candidate 26189) 1 257 (-566) := join (a:=1) (n:=192) (m:=65) (z:=(-1328)) (w:=762) s26189x0_1 s26189x1_2
private theorem p26189x0_1 : Sum (page 26189) 0 32 35184 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26189x1_2 : Sum (page 26189) 32 32 (-28354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26189x0_2 : Sum (page 26189) 0 64 6830 := join (a:=0) (n:=32) (m:=32) (z:=35184) (w:=(-28354)) p26189x0_1 p26189x1_2
private theorem p26189x2_3 : Sum (page 26189) 64 32 (-36013) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26189x3_4 : Sum (page 26189) 96 32 25705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26189x4_5 : Sum (page 26189) 128 17 (-8034) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26189x3_5 : Sum (page 26189) 96 49 17671 := join (a:=96) (n:=32) (m:=17) (z:=25705) (w:=(-8034)) p26189x3_4 p26189x4_5
private theorem p26189x2_5 : Sum (page 26189) 64 81 (-18342) := join (a:=64) (n:=32) (m:=49) (z:=(-36013)) (w:=17671) p26189x2_3 p26189x3_5
private theorem p26189x0_5 : Sum (page 26189) 0 145 (-11512) := join (a:=0) (n:=64) (m:=81) (z:=6830) (w:=(-18342)) p26189x0_2 p26189x2_5
private theorem r26189 : Mixed 26189 26190 := rect_one (certify (K:=257) (blocks:=145) (s:=(-566)) (t:=(-11512)) (by decide +kernel) s26189x0_2 p26189x0_5 (by decide +kernel))
private theorem g26189 : Mixed 26190 26203 := from_sparse (skip_interval (n:=13) (w:=0x2038201202088100a02018401602) (by decide +kernel))
private theorem s26203x0_1 : Sum (candidate 26203) 1 192 (-1138) := checked (by decide +kernel)
private theorem s26203x1_2 : Sum (candidate 26203) 193 65 821 := checked (by decide +kernel)
private theorem s26203x0_2 : Sum (candidate 26203) 1 257 (-317) := join (a:=1) (n:=192) (m:=65) (z:=(-1138)) (w:=821) s26203x0_1 s26203x1_2
private theorem p26203x0_1 : Sum (page 26203) 0 32 35083 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26203x1_2 : Sum (page 26203) 32 32 (-28342) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26203x0_2 : Sum (page 26203) 0 64 6741 := join (a:=0) (n:=32) (m:=32) (z:=35083) (w:=(-28342)) p26203x0_1 p26203x1_2
private theorem p26203x2_3 : Sum (page 26203) 64 32 (-36149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26203x3_4 : Sum (page 26203) 96 32 25700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26203x4_5 : Sum (page 26203) 128 17 (-8053) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26203x3_5 : Sum (page 26203) 96 49 17647 := join (a:=96) (n:=32) (m:=17) (z:=25700) (w:=(-8053)) p26203x3_4 p26203x4_5
private theorem p26203x2_5 : Sum (page 26203) 64 81 (-18502) := join (a:=64) (n:=32) (m:=49) (z:=(-36149)) (w:=17647) p26203x2_3 p26203x3_5
private theorem p26203x0_5 : Sum (page 26203) 0 145 (-11761) := join (a:=0) (n:=64) (m:=81) (z:=6741) (w:=(-18502)) p26203x0_2 p26203x2_5
private theorem r26203 : Mixed 26203 26204 := rect_one (certify (K:=257) (blocks:=145) (s:=(-317)) (t:=(-11761)) (by decide +kernel) s26203x0_2 p26203x0_5 (by decide +kernel))
private theorem g26203 : Mixed 26204 26209 := from_sparse (skip_interval (n:=5) (w:=0x20248080604) (by decide +kernel))
private theorem s26209x0_1 : Sum (candidate 26209) 1 192 (-1135) := checked (by decide +kernel)
private theorem s26209x1_2 : Sum (candidate 26209) 193 64 845 := checked (by decide +kernel)
private theorem s26209x0_2 : Sum (candidate 26209) 1 256 (-290) := join (a:=1) (n:=192) (m:=64) (z:=(-1135)) (w:=845) s26209x0_1 s26209x1_2
private theorem p26209x0_1 : Sum (page 26209) 0 32 35134 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26209x1_2 : Sum (page 26209) 32 32 (-28314) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26209x0_2 : Sum (page 26209) 0 64 6820 := join (a:=0) (n:=32) (m:=32) (z:=35134) (w:=(-28314)) p26209x0_1 p26209x1_2
private theorem p26209x2_3 : Sum (page 26209) 64 32 (-36183) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26209x3_4 : Sum (page 26209) 96 32 25681 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26209x4_5 : Sum (page 26209) 128 17 (-8059) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26209x3_5 : Sum (page 26209) 96 49 17622 := join (a:=96) (n:=32) (m:=17) (z:=25681) (w:=(-8059)) p26209x3_4 p26209x4_5
private theorem p26209x2_5 : Sum (page 26209) 64 81 (-18561) := join (a:=64) (n:=32) (m:=49) (z:=(-36183)) (w:=17622) p26209x2_3 p26209x3_5
private theorem p26209x0_5 : Sum (page 26209) 0 145 (-11741) := join (a:=0) (n:=64) (m:=81) (z:=6820) (w:=(-18561)) p26209x0_2 p26209x2_5
private theorem r26209 : Mixed 26209 26210 := rect_one (certify (K:=256) (blocks:=145) (s:=(-290)) (t:=(-11741)) (by decide +kernel) s26209x0_2 p26209x0_5 (by decide +kernel))
private theorem g26209 : Mixed 26210 26227 := from_sparse (skip_interval (n:=17) (w:=0x20c8400602068113a020d8200a02058100602) (by decide +kernel))
private theorem s26227x0_1 : Sum (candidate 26227) 1 192 (-1092) := checked (by decide +kernel)
private theorem s26227x1_2 : Sum (candidate 26227) 193 64 866 := checked (by decide +kernel)
private theorem s26227x0_2 : Sum (candidate 26227) 1 256 (-226) := join (a:=1) (n:=192) (m:=64) (z:=(-1092)) (w:=866) s26227x0_1 s26227x1_2
private theorem p26227x0_1 : Sum (page 26227) 0 32 35133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26227x1_2 : Sum (page 26227) 32 32 (-28313) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26227x0_2 : Sum (page 26227) 0 64 6820 := join (a:=0) (n:=32) (m:=32) (z:=35133) (w:=(-28313)) p26227x0_1 p26227x1_2
private theorem p26227x2_3 : Sum (page 26227) 64 32 (-36192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26227x3_4 : Sum (page 26227) 96 32 25621 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26227x4_5 : Sum (page 26227) 128 17 (-8054) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26227x3_5 : Sum (page 26227) 96 49 17567 := join (a:=96) (n:=32) (m:=17) (z:=25621) (w:=(-8054)) p26227x3_4 p26227x4_5
private theorem p26227x2_5 : Sum (page 26227) 64 81 (-18625) := join (a:=64) (n:=32) (m:=49) (z:=(-36192)) (w:=17567) p26227x2_3 p26227x3_5
private theorem p26227x0_5 : Sum (page 26227) 0 145 (-11805) := join (a:=0) (n:=64) (m:=81) (z:=6820) (w:=(-18625)) p26227x0_2 p26227x2_5
private theorem r26227 : Mixed 26227 26228 := rect_one (certify (K:=256) (blocks:=145) (s:=(-226)) (t:=(-11805)) (by decide +kernel) s26227x0_2 p26227x0_5 (by decide +kernel))
private theorem g26227 : Mixed 26228 26237 := from_sparse (skip_interval (n:=9) (w:=0x4048084a08088080604) (by decide +kernel))
private theorem s26237x0_1 : Sum (candidate 26237) 1 192 (-1060) := checked (by decide +kernel)
private theorem s26237x1_2 : Sum (candidate 26237) 193 64 839 := checked (by decide +kernel)
private theorem s26237x0_2 : Sum (candidate 26237) 1 256 (-221) := join (a:=1) (n:=192) (m:=64) (z:=(-1060)) (w:=839) s26237x0_1 s26237x1_2
private theorem p26237x0_1 : Sum (page 26237) 0 32 35096 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26237x1_2 : Sum (page 26237) 32 32 (-28291) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26237x0_2 : Sum (page 26237) 0 64 6805 := join (a:=0) (n:=32) (m:=32) (z:=35096) (w:=(-28291)) p26237x0_1 p26237x1_2
private theorem p26237x2_3 : Sum (page 26237) 64 32 (-36157) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26237x3_4 : Sum (page 26237) 96 32 25558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26237x4_5 : Sum (page 26237) 128 17 (-8016) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26237x3_5 : Sum (page 26237) 96 49 17542 := join (a:=96) (n:=32) (m:=17) (z:=25558) (w:=(-8016)) p26237x3_4 p26237x4_5
private theorem p26237x2_5 : Sum (page 26237) 64 81 (-18615) := join (a:=64) (n:=32) (m:=49) (z:=(-36157)) (w:=17542) p26237x2_3 p26237x3_5
private theorem p26237x0_5 : Sum (page 26237) 0 145 (-11810) := join (a:=0) (n:=64) (m:=81) (z:=6805) (w:=(-18615)) p26237x0_2 p26237x2_5
private theorem r26237 : Mixed 26237 26238 := rect_one (certify (K:=256) (blocks:=145) (s:=(-221)) (t:=(-11810)) (by decide +kernel) s26237x0_2 p26237x0_5 (by decide +kernel))
private theorem g26237 : Mixed 26238 26249 := from_sparse (skip_interval (n:=11) (w:=0x200602028100e0201a002602) (by decide +kernel))
private theorem s26249x0_1 : Sum (candidate 26249) 1 192 (-1150) := checked (by decide +kernel)
private theorem s26249x1_2 : Sum (candidate 26249) 193 64 768 := checked (by decide +kernel)
private theorem s26249x0_2 : Sum (candidate 26249) 1 256 (-382) := join (a:=1) (n:=192) (m:=64) (z:=(-1150)) (w:=768) s26249x0_1 s26249x1_2
private theorem p26249x0_1 : Sum (page 26249) 0 32 35089 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26249x1_2 : Sum (page 26249) 32 32 (-28360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26249x0_2 : Sum (page 26249) 0 64 6729 := join (a:=0) (n:=32) (m:=32) (z:=35089) (w:=(-28360)) p26249x0_1 p26249x1_2
private theorem p26249x2_3 : Sum (page 26249) 64 32 (-36006) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26249x3_4 : Sum (page 26249) 96 32 25613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26249x4_5 : Sum (page 26249) 128 17 (-7985) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26249x3_5 : Sum (page 26249) 96 49 17628 := join (a:=96) (n:=32) (m:=17) (z:=25613) (w:=(-7985)) p26249x3_4 p26249x4_5
private theorem p26249x2_5 : Sum (page 26249) 64 81 (-18378) := join (a:=64) (n:=32) (m:=49) (z:=(-36006)) (w:=17628) p26249x2_3 p26249x3_5
private theorem p26249x0_5 : Sum (page 26249) 0 145 (-11649) := join (a:=0) (n:=64) (m:=81) (z:=6729) (w:=(-18378)) p26249x0_2 p26249x2_5
private theorem r26249 : Mixed 26249 26250 := rect_one (certify (K:=256) (blocks:=145) (s:=(-382)) (t:=(-11649)) (by decide +kernel) s26249x0_2 p26249x0_5 (by decide +kernel))
private theorem g26249 : Mixed 26250 26251 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s26251x0_1 : Sum (candidate 26251) 1 192 (-1155) := checked (by decide +kernel)
private theorem s26251x1_2 : Sum (candidate 26251) 193 64 769 := checked (by decide +kernel)
private theorem s26251x0_2 : Sum (candidate 26251) 1 256 (-386) := join (a:=1) (n:=192) (m:=64) (z:=(-1155)) (w:=769) s26251x0_1 s26251x1_2
private theorem p26251x0_1 : Sum (page 26251) 0 32 35088 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26251x1_2 : Sum (page 26251) 32 32 (-28377) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26251x0_2 : Sum (page 26251) 0 64 6711 := join (a:=0) (n:=32) (m:=32) (z:=35088) (w:=(-28377)) p26251x0_1 p26251x1_2
private theorem p26251x2_3 : Sum (page 26251) 64 32 (-35986) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26251x3_4 : Sum (page 26251) 96 32 25607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26251x4_5 : Sum (page 26251) 128 17 (-7977) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26251x3_5 : Sum (page 26251) 96 49 17630 := join (a:=96) (n:=32) (m:=17) (z:=25607) (w:=(-7977)) p26251x3_4 p26251x4_5
private theorem p26251x2_5 : Sum (page 26251) 64 81 (-18356) := join (a:=64) (n:=32) (m:=49) (z:=(-35986)) (w:=17630) p26251x2_3 p26251x3_5
private theorem p26251x0_5 : Sum (page 26251) 0 145 (-11645) := join (a:=0) (n:=64) (m:=81) (z:=6711) (w:=(-18356)) p26251x0_2 p26251x2_5
private theorem r26251 : Mixed 26251 26252 := rect_one (certify (K:=256) (blocks:=145) (s:=(-386)) (t:=(-11645)) (by decide +kernel) s26251x0_2 p26251x0_5 (by decide +kernel))
private theorem g26251 : Mixed 26252 26261 := from_sparse (skip_interval (n:=9) (w:=0x4018080e10028081204) (by decide +kernel))
private theorem s26261x0_1 : Sum (candidate 26261) 1 192 (-1126) := checked (by decide +kernel)
private theorem s26261x1_2 : Sum (candidate 26261) 193 64 771 := checked (by decide +kernel)
private theorem s26261x0_2 : Sum (candidate 26261) 1 256 (-355) := join (a:=1) (n:=192) (m:=64) (z:=(-1126)) (w:=771) s26261x0_1 s26261x1_2
private theorem p26261x0_1 : Sum (page 26261) 0 32 35087 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26261x1_2 : Sum (page 26261) 32 32 (-28231) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26261x0_2 : Sum (page 26261) 0 64 6856 := join (a:=0) (n:=32) (m:=32) (z:=35087) (w:=(-28231)) p26261x0_1 p26261x1_2
private theorem p26261x2_3 : Sum (page 26261) 64 32 (-36124) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26261x3_4 : Sum (page 26261) 96 32 25557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26261x4_5 : Sum (page 26261) 128 17 (-7965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26261x3_5 : Sum (page 26261) 96 49 17592 := join (a:=96) (n:=32) (m:=17) (z:=25557) (w:=(-7965)) p26261x3_4 p26261x4_5
private theorem p26261x2_5 : Sum (page 26261) 64 81 (-18532) := join (a:=64) (n:=32) (m:=49) (z:=(-36124)) (w:=17592) p26261x2_3 p26261x3_5
private theorem p26261x0_5 : Sum (page 26261) 0 145 (-11676) := join (a:=0) (n:=64) (m:=81) (z:=6856) (w:=(-18532)) p26261x0_2 p26261x2_5
private theorem r26261 : Mixed 26261 26262 := rect_one (certify (K:=256) (blocks:=145) (s:=(-355)) (t:=(-11676)) (by decide +kernel) s26261x0_2 p26261x0_5 (by decide +kernel))
private theorem g26261 : Mixed 26262 26263 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s26263x0_1 : Sum (candidate 26263) 1 192 (-1147) := checked (by decide +kernel)
private theorem s26263x1_2 : Sum (candidate 26263) 193 64 796 := checked (by decide +kernel)
private theorem s26263x0_2 : Sum (candidate 26263) 1 256 (-351) := join (a:=1) (n:=192) (m:=64) (z:=(-1147)) (w:=796) s26263x0_1 s26263x1_2
private theorem p26263x0_1 : Sum (page 26263) 0 32 35062 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26263x1_2 : Sum (page 26263) 32 32 (-28244) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26263x0_2 : Sum (page 26263) 0 64 6818 := join (a:=0) (n:=32) (m:=32) (z:=35062) (w:=(-28244)) p26263x0_1 p26263x1_2
private theorem p26263x2_3 : Sum (page 26263) 64 32 (-36117) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26263x3_4 : Sum (page 26263) 96 32 25593 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26263x4_5 : Sum (page 26263) 128 17 (-7974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26263x3_5 : Sum (page 26263) 96 49 17619 := join (a:=96) (n:=32) (m:=17) (z:=25593) (w:=(-7974)) p26263x3_4 p26263x4_5
private theorem p26263x2_5 : Sum (page 26263) 64 81 (-18498) := join (a:=64) (n:=32) (m:=49) (z:=(-36117)) (w:=17619) p26263x2_3 p26263x3_5
private theorem p26263x0_5 : Sum (page 26263) 0 145 (-11680) := join (a:=0) (n:=64) (m:=81) (z:=6818) (w:=(-18498)) p26263x0_2 p26263x2_5
private theorem r26263 : Mixed 26263 26264 := rect_one (certify (K:=256) (blocks:=145) (s:=(-351)) (t:=(-11680)) (by decide +kernel) s26263x0_2 p26263x0_5 (by decide +kernel))
private theorem g26263 : Mixed 26264 26267 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s26267x0_1 : Sum (candidate 26267) 1 192 (-1192) := checked (by decide +kernel)
private theorem s26267x1_2 : Sum (candidate 26267) 193 64 802 := checked (by decide +kernel)
private theorem s26267x0_2 : Sum (candidate 26267) 1 256 (-390) := join (a:=1) (n:=192) (m:=64) (z:=(-1192)) (w:=802) s26267x0_1 s26267x1_2
private theorem p26267x0_1 : Sum (page 26267) 0 32 35063 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26267x1_2 : Sum (page 26267) 32 32 (-28225) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26267x0_2 : Sum (page 26267) 0 64 6838 := join (a:=0) (n:=32) (m:=32) (z:=35063) (w:=(-28225)) p26267x0_1 p26267x1_2
private theorem p26267x2_3 : Sum (page 26267) 64 32 (-36071) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26267x3_4 : Sum (page 26267) 96 32 25590 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26267x4_5 : Sum (page 26267) 128 17 (-7998) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26267x3_5 : Sum (page 26267) 96 49 17592 := join (a:=96) (n:=32) (m:=17) (z:=25590) (w:=(-7998)) p26267x3_4 p26267x4_5
private theorem p26267x2_5 : Sum (page 26267) 64 81 (-18479) := join (a:=64) (n:=32) (m:=49) (z:=(-36071)) (w:=17592) p26267x2_3 p26267x3_5
private theorem p26267x0_5 : Sum (page 26267) 0 145 (-11641) := join (a:=0) (n:=64) (m:=81) (z:=6838) (w:=(-18479)) p26267x0_2 p26267x2_5
private theorem r26267 : Mixed 26267 26268 := rect_one (certify (K:=256) (blocks:=145) (s:=(-390)) (t:=(-11641)) (by decide +kernel) s26267x0_2 p26267x0_5 (by decide +kernel))
private theorem g26267 : Mixed 26268 26293 := from_sparse (skip_interval (n:=25) (w:=0x41e8081210308080a040180852080580806040c8081a200d808da04) (by decide +kernel))
private theorem s26293x0_1 : Sum (candidate 26293) 1 192 (-1185) := checked (by decide +kernel)
private theorem s26293x1_2 : Sum (candidate 26293) 193 64 854 := checked (by decide +kernel)
private theorem s26293x0_2 : Sum (candidate 26293) 1 256 (-331) := join (a:=1) (n:=192) (m:=64) (z:=(-1185)) (w:=854) s26293x0_1 s26293x1_2
private theorem p26293x0_1 : Sum (page 26293) 0 32 35017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26293x1_2 : Sum (page 26293) 32 32 (-28256) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26293x0_2 : Sum (page 26293) 0 64 6761 := join (a:=0) (n:=32) (m:=32) (z:=35017) (w:=(-28256)) p26293x0_1 p26293x1_2
private theorem p26293x2_3 : Sum (page 26293) 64 32 (-36035) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26293x3_4 : Sum (page 26293) 96 32 25612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26293x4_5 : Sum (page 26293) 128 17 (-8038) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26293x3_5 : Sum (page 26293) 96 49 17574 := join (a:=96) (n:=32) (m:=17) (z:=25612) (w:=(-8038)) p26293x3_4 p26293x4_5
private theorem p26293x2_5 : Sum (page 26293) 64 81 (-18461) := join (a:=64) (n:=32) (m:=49) (z:=(-36035)) (w:=17574) p26293x2_3 p26293x3_5
private theorem p26293x0_5 : Sum (page 26293) 0 145 (-11700) := join (a:=0) (n:=64) (m:=81) (z:=6761) (w:=(-18461)) p26293x0_2 p26293x2_5
private theorem r26293 : Mixed 26293 26294 := rect_one (certify (K:=256) (blocks:=145) (s:=(-331)) (t:=(-11700)) (by decide +kernel) s26293x0_2 p26293x0_5 (by decide +kernel))
private theorem g26293 : Mixed 26294 26297 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s26297x0_1 : Sum (candidate 26297) 1 192 (-1225) := checked (by decide +kernel)
private theorem s26297x1_2 : Sum (candidate 26297) 193 64 888 := checked (by decide +kernel)
private theorem s26297x0_2 : Sum (candidate 26297) 1 256 (-337) := join (a:=1) (n:=192) (m:=64) (z:=(-1225)) (w:=888) s26297x0_1 s26297x1_2
private theorem p26297x0_1 : Sum (page 26297) 0 32 35003 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26297x1_2 : Sum (page 26297) 32 32 (-28215) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26297x0_2 : Sum (page 26297) 0 64 6788 := join (a:=0) (n:=32) (m:=32) (z:=35003) (w:=(-28215)) p26297x0_1 p26297x1_2
private theorem p26297x2_3 : Sum (page 26297) 64 32 (-36017) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26297x3_4 : Sum (page 26297) 96 32 25565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26297x4_5 : Sum (page 26297) 128 17 (-8030) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26297x3_5 : Sum (page 26297) 96 49 17535 := join (a:=96) (n:=32) (m:=17) (z:=25565) (w:=(-8030)) p26297x3_4 p26297x4_5
private theorem p26297x2_5 : Sum (page 26297) 64 81 (-18482) := join (a:=64) (n:=32) (m:=49) (z:=(-36017)) (w:=17535) p26297x2_3 p26297x3_5
private theorem p26297x0_5 : Sum (page 26297) 0 145 (-11694) := join (a:=0) (n:=64) (m:=81) (z:=6788) (w:=(-18482)) p26297x0_2 p26297x2_5
private theorem r26297 : Mixed 26297 26298 := rect_one (certify (K:=256) (blocks:=145) (s:=(-337)) (t:=(-11694)) (by decide +kernel) s26297x0_2 p26297x0_5 (by decide +kernel))
private theorem g26297 : Mixed 26298 26309 := from_sparse (skip_interval (n:=11) (w:=0x101202029003a02018100e02) (by decide +kernel))
private theorem s26309x0_1 : Sum (candidate 26309) 1 192 (-1183) := checked (by decide +kernel)
private theorem s26309x1_2 : Sum (candidate 26309) 193 63 870 := checked (by decide +kernel)
private theorem s26309x0_2 : Sum (candidate 26309) 1 255 (-313) := join (a:=1) (n:=192) (m:=63) (z:=(-1183)) (w:=870) s26309x0_1 s26309x1_2
private theorem p26309x0_1 : Sum (page 26309) 0 32 34970 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26309x1_2 : Sum (page 26309) 32 32 (-28130) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26309x0_2 : Sum (page 26309) 0 64 6840 := join (a:=0) (n:=32) (m:=32) (z:=34970) (w:=(-28130)) p26309x0_1 p26309x1_2
private theorem p26309x2_3 : Sum (page 26309) 64 32 (-36005) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26309x3_4 : Sum (page 26309) 96 32 25512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26309x4_5 : Sum (page 26309) 128 17 (-8018) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26309x3_5 : Sum (page 26309) 96 49 17494 := join (a:=96) (n:=32) (m:=17) (z:=25512) (w:=(-8018)) p26309x3_4 p26309x4_5
private theorem p26309x2_5 : Sum (page 26309) 64 81 (-18511) := join (a:=64) (n:=32) (m:=49) (z:=(-36005)) (w:=17494) p26309x2_3 p26309x3_5
private theorem p26309x0_5 : Sum (page 26309) 0 145 (-11671) := join (a:=0) (n:=64) (m:=81) (z:=6840) (w:=(-18511)) p26309x0_2 p26309x2_5
private theorem r26309 : Mixed 26309 26310 := rect_one (certify (K:=255) (blocks:=145) (s:=(-313)) (t:=(-11671)) (by decide +kernel) s26309x0_2 p26309x0_5 (by decide +kernel))
private theorem g26309 : Mixed 26310 26317 := from_sparse (skip_interval (n:=7) (w:=0x100a0201820a602) (by decide +kernel))
private theorem s26317x0_1 : Sum (candidate 26317) 1 192 (-1146) := checked (by decide +kernel)
private theorem s26317x1_2 : Sum (candidate 26317) 193 63 855 := checked (by decide +kernel)
private theorem s26317x0_2 : Sum (candidate 26317) 1 255 (-291) := join (a:=1) (n:=192) (m:=63) (z:=(-1146)) (w:=855) s26317x0_1 s26317x1_2
private theorem p26317x0_1 : Sum (page 26317) 0 32 35011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26317x1_2 : Sum (page 26317) 32 32 (-28232) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26317x0_2 : Sum (page 26317) 0 64 6779 := join (a:=0) (n:=32) (m:=32) (z:=35011) (w:=(-28232)) p26317x0_1 p26317x1_2
private theorem p26317x2_3 : Sum (page 26317) 64 32 (-35993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26317x3_4 : Sum (page 26317) 96 32 25535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26317x4_5 : Sum (page 26317) 128 17 (-8014) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26317x3_5 : Sum (page 26317) 96 49 17521 := join (a:=96) (n:=32) (m:=17) (z:=25535) (w:=(-8014)) p26317x3_4 p26317x4_5
private theorem p26317x2_5 : Sum (page 26317) 64 81 (-18472) := join (a:=64) (n:=32) (m:=49) (z:=(-35993)) (w:=17521) p26317x2_3 p26317x3_5
private theorem p26317x0_5 : Sum (page 26317) 0 145 (-11693) := join (a:=0) (n:=64) (m:=81) (z:=6779) (w:=(-18472)) p26317x0_2 p26317x2_5
private theorem r26317 : Mixed 26317 26318 := rect_one (certify (K:=255) (blocks:=145) (s:=(-291)) (t:=(-11693)) (by decide +kernel) s26317x0_2 p26317x0_5 (by decide +kernel))
private theorem g26317 : Mixed 26318 26321 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s26321x0_1 : Sum (candidate 26321) 1 192 (-1067) := checked (by decide +kernel)
private theorem s26321x1_2 : Sum (candidate 26321) 193 63 826 := checked (by decide +kernel)
private theorem s26321x0_2 : Sum (candidate 26321) 1 255 (-241) := join (a:=1) (n:=192) (m:=63) (z:=(-1067)) (w:=826) s26321x0_1 s26321x1_2
private theorem p26321x0_1 : Sum (page 26321) 0 32 34967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26321x1_2 : Sum (page 26321) 32 32 (-28230) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26321x0_2 : Sum (page 26321) 0 64 6737 := join (a:=0) (n:=32) (m:=32) (z:=34967) (w:=(-28230)) p26321x0_1 p26321x1_2
private theorem p26321x2_3 : Sum (page 26321) 64 32 (-35963) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26321x3_4 : Sum (page 26321) 96 32 25515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26321x4_5 : Sum (page 26321) 128 17 (-8032) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26321x3_5 : Sum (page 26321) 96 49 17483 := join (a:=96) (n:=32) (m:=17) (z:=25515) (w:=(-8032)) p26321x3_4 p26321x4_5
private theorem p26321x2_5 : Sum (page 26321) 64 81 (-18480) := join (a:=64) (n:=32) (m:=49) (z:=(-35963)) (w:=17483) p26321x2_3 p26321x3_5
private theorem p26321x0_5 : Sum (page 26321) 0 145 (-11743) := join (a:=0) (n:=64) (m:=81) (z:=6737) (w:=(-18480)) p26321x0_2 p26321x2_5
private theorem r26321 : Mixed 26321 26322 := rect_one (certify (K:=255) (blocks:=145) (s:=(-241)) (t:=(-11743)) (by decide +kernel) s26321x0_2 p26321x0_5 (by decide +kernel))
private theorem g26321 : Mixed 26322 26339 := from_sparse (skip_interval (n:=17) (w:=0x2018800a02088100602388200e02288101602) (by decide +kernel))
private theorem s26339x0_1 : Sum (candidate 26339) 1 192 (-1218) := checked (by decide +kernel)
private theorem s26339x1_2 : Sum (candidate 26339) 193 63 798 := checked (by decide +kernel)
private theorem s26339x0_2 : Sum (candidate 26339) 1 255 (-420) := join (a:=1) (n:=192) (m:=63) (z:=(-1218)) (w:=798) s26339x0_1 s26339x1_2
private theorem p26339x0_1 : Sum (page 26339) 0 32 35005 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26339x1_2 : Sum (page 26339) 32 32 (-28139) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26339x0_2 : Sum (page 26339) 0 64 6866 := join (a:=0) (n:=32) (m:=32) (z:=35005) (w:=(-28139)) p26339x0_1 p26339x1_2
private theorem p26339x2_3 : Sum (page 26339) 64 32 (-36002) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26339x3_4 : Sum (page 26339) 96 32 25523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26339x4_5 : Sum (page 26339) 128 17 (-7951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26339x3_5 : Sum (page 26339) 96 49 17572 := join (a:=96) (n:=32) (m:=17) (z:=25523) (w:=(-7951)) p26339x3_4 p26339x4_5
private theorem p26339x2_5 : Sum (page 26339) 64 81 (-18430) := join (a:=64) (n:=32) (m:=49) (z:=(-36002)) (w:=17572) p26339x2_3 p26339x3_5
private theorem p26339x0_5 : Sum (page 26339) 0 145 (-11564) := join (a:=0) (n:=64) (m:=81) (z:=6866) (w:=(-18430)) p26339x0_2 p26339x2_5
private theorem r26339 : Mixed 26339 26340 := rect_one (certify (K:=255) (blocks:=145) (s:=(-420)) (t:=(-11564)) (by decide +kernel) s26339x0_2 p26339x0_5 (by decide +kernel))
private theorem g26339 : Mixed 26340 26347 := from_sparse (skip_interval (n:=7) (w:=0x80a08048080e04) (by decide +kernel))
private theorem s26347x0_1 : Sum (candidate 26347) 1 192 (-1145) := checked (by decide +kernel)
private theorem s26347x1_2 : Sum (candidate 26347) 193 63 803 := checked (by decide +kernel)
private theorem s26347x0_2 : Sum (candidate 26347) 1 255 (-342) := join (a:=1) (n:=192) (m:=63) (z:=(-1145)) (w:=803) s26347x0_1 s26347x1_2
private theorem p26347x0_1 : Sum (page 26347) 0 32 34927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26347x1_2 : Sum (page 26347) 32 32 (-28204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26347x0_2 : Sum (page 26347) 0 64 6723 := join (a:=0) (n:=32) (m:=32) (z:=34927) (w:=(-28204)) p26347x0_1 p26347x1_2
private theorem p26347x2_3 : Sum (page 26347) 64 32 (-35937) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26347x3_4 : Sum (page 26347) 96 32 25529 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26347x4_5 : Sum (page 26347) 128 17 (-7957) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26347x3_5 : Sum (page 26347) 96 49 17572 := join (a:=96) (n:=32) (m:=17) (z:=25529) (w:=(-7957)) p26347x3_4 p26347x4_5
private theorem p26347x2_5 : Sum (page 26347) 64 81 (-18365) := join (a:=64) (n:=32) (m:=49) (z:=(-35937)) (w:=17572) p26347x2_3 p26347x3_5
private theorem p26347x0_5 : Sum (page 26347) 0 145 (-11642) := join (a:=0) (n:=64) (m:=81) (z:=6723) (w:=(-18365)) p26347x0_2 p26347x2_5
private theorem r26347 : Mixed 26347 26348 := rect_one (certify (K:=255) (blocks:=145) (s:=(-342)) (t:=(-11642)) (by decide +kernel) s26347x0_2 p26347x0_5 (by decide +kernel))
private theorem g26347 : Mixed 26348 26357 := from_sparse (skip_interval (n:=9) (w:=0x4018089210068080604) (by decide +kernel))
private theorem s26357x0_1 : Sum (candidate 26357) 1 192 (-1219) := checked (by decide +kernel)
private theorem s26357x1_2 : Sum (candidate 26357) 193 63 832 := checked (by decide +kernel)
private theorem s26357x0_2 : Sum (candidate 26357) 1 255 (-387) := join (a:=1) (n:=192) (m:=63) (z:=(-1219)) (w:=832) s26357x0_1 s26357x1_2
private theorem p26357x0_1 : Sum (page 26357) 0 32 34932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26357x1_2 : Sum (page 26357) 32 32 (-28134) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26357x0_2 : Sum (page 26357) 0 64 6798 := join (a:=0) (n:=32) (m:=32) (z:=34932) (w:=(-28134)) p26357x0_1 p26357x1_2
private theorem p26357x2_3 : Sum (page 26357) 64 32 (-35958) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26357x3_4 : Sum (page 26357) 96 32 25511 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26357x4_5 : Sum (page 26357) 128 17 (-7948) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26357x3_5 : Sum (page 26357) 96 49 17563 := join (a:=96) (n:=32) (m:=17) (z:=25511) (w:=(-7948)) p26357x3_4 p26357x4_5
private theorem p26357x2_5 : Sum (page 26357) 64 81 (-18395) := join (a:=64) (n:=32) (m:=49) (z:=(-35958)) (w:=17563) p26357x2_3 p26357x3_5
private theorem p26357x0_5 : Sum (page 26357) 0 145 (-11597) := join (a:=0) (n:=64) (m:=81) (z:=6798) (w:=(-18395)) p26357x0_2 p26357x2_5
private theorem r26357 : Mixed 26357 26358 := rect_one (certify (K:=255) (blocks:=145) (s:=(-387)) (t:=(-11597)) (by decide +kernel) s26357x0_2 p26357x0_5 (by decide +kernel))
private theorem g26357 : Mixed 26358 26371 := from_sparse (skip_interval (n:=13) (w:=0x20399c0602028105202048205602) (by decide +kernel))
private theorem s26371x0_1 : Sum (candidate 26371) 1 192 (-1058) := checked (by decide +kernel)
private theorem s26371x1_2 : Sum (candidate 26371) 193 63 786 := checked (by decide +kernel)
private theorem s26371x0_2 : Sum (candidate 26371) 1 255 (-272) := join (a:=1) (n:=192) (m:=63) (z:=(-1058)) (w:=786) s26371x0_1 s26371x1_2
private theorem p26371x0_1 : Sum (page 26371) 0 32 34911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26371x1_2 : Sum (page 26371) 32 32 (-28187) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26371x0_2 : Sum (page 26371) 0 64 6724 := join (a:=0) (n:=32) (m:=32) (z:=34911) (w:=(-28187)) p26371x0_1 p26371x1_2
private theorem p26371x2_3 : Sum (page 26371) 64 32 (-35930) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26371x3_4 : Sum (page 26371) 96 32 25495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26371x4_5 : Sum (page 26371) 128 17 (-8001) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26371x3_5 : Sum (page 26371) 96 49 17494 := join (a:=96) (n:=32) (m:=17) (z:=25495) (w:=(-8001)) p26371x3_4 p26371x4_5
private theorem p26371x2_5 : Sum (page 26371) 64 81 (-18436) := join (a:=64) (n:=32) (m:=49) (z:=(-35930)) (w:=17494) p26371x2_3 p26371x3_5
private theorem p26371x0_5 : Sum (page 26371) 0 145 (-11712) := join (a:=0) (n:=64) (m:=81) (z:=6724) (w:=(-18436)) p26371x0_2 p26371x2_5
private theorem r26371 : Mixed 26371 26372 := rect_one (certify (K:=255) (blocks:=145) (s:=(-272)) (t:=(-11712)) (by decide +kernel) s26371x0_2 p26371x0_5 (by decide +kernel))
private theorem g26371 : Mixed 26372 26387 := from_sparse (skip_interval (n:=15) (w:=0x80610038082e040d8081a083e8080604) (by decide +kernel))
private theorem s26387x0_1 : Sum (candidate 26387) 1 192 (-1158) := checked (by decide +kernel)
private theorem s26387x1_2 : Sum (candidate 26387) 193 63 785 := checked (by decide +kernel)
private theorem s26387x0_2 : Sum (candidate 26387) 1 255 (-373) := join (a:=1) (n:=192) (m:=63) (z:=(-1158)) (w:=785) s26387x0_1 s26387x1_2
private theorem p26387x0_1 : Sum (page 26387) 0 32 34876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26387x1_2 : Sum (page 26387) 32 32 (-28103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26387x0_2 : Sum (page 26387) 0 64 6773 := join (a:=0) (n:=32) (m:=32) (z:=34876) (w:=(-28103)) p26387x0_1 p26387x1_2
private theorem p26387x2_3 : Sum (page 26387) 64 32 (-35886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26387x3_4 : Sum (page 26387) 96 32 25500 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26387x4_5 : Sum (page 26387) 128 17 (-7998) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26387x3_5 : Sum (page 26387) 96 49 17502 := join (a:=96) (n:=32) (m:=17) (z:=25500) (w:=(-7998)) p26387x3_4 p26387x4_5
private theorem p26387x2_5 : Sum (page 26387) 64 81 (-18384) := join (a:=64) (n:=32) (m:=49) (z:=(-35886)) (w:=17502) p26387x2_3 p26387x3_5
private theorem p26387x0_5 : Sum (page 26387) 0 145 (-11611) := join (a:=0) (n:=64) (m:=81) (z:=6773) (w:=(-18384)) p26387x0_2 p26387x2_5
private theorem r26387 : Mixed 26387 26388 := rect_one (certify (K:=255) (blocks:=145) (s:=(-373)) (t:=(-11611)) (by decide +kernel) s26387x0_2 p26387x0_5 (by decide +kernel))
private theorem g26387 : Mixed 26388 26393 := from_sparse (skip_interval (n:=5) (w:=0x8018081604) (by decide +kernel))
private theorem s26393x0_1 : Sum (candidate 26393) 1 192 (-1180) := checked (by decide +kernel)
private theorem s26393x1_2 : Sum (candidate 26393) 193 63 811 := checked (by decide +kernel)
private theorem s26393x0_2 : Sum (candidate 26393) 1 255 (-369) := join (a:=1) (n:=192) (m:=63) (z:=(-1180)) (w:=811) s26393x0_1 s26393x1_2
private theorem p26393x0_1 : Sum (page 26393) 0 32 34930 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26393x1_2 : Sum (page 26393) 32 32 (-28169) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26393x0_2 : Sum (page 26393) 0 64 6761 := join (a:=0) (n:=32) (m:=32) (z:=34930) (w:=(-28169)) p26393x0_1 p26393x1_2
private theorem p26393x2_3 : Sum (page 26393) 64 32 (-35871) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26393x3_4 : Sum (page 26393) 96 32 25493 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26393x4_5 : Sum (page 26393) 128 17 (-7998) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26393x3_5 : Sum (page 26393) 96 49 17495 := join (a:=96) (n:=32) (m:=17) (z:=25493) (w:=(-7998)) p26393x3_4 p26393x4_5
private theorem p26393x2_5 : Sum (page 26393) 64 81 (-18376) := join (a:=64) (n:=32) (m:=49) (z:=(-35871)) (w:=17495) p26393x2_3 p26393x3_5
private theorem p26393x0_5 : Sum (page 26393) 0 145 (-11615) := join (a:=0) (n:=64) (m:=81) (z:=6761) (w:=(-18376)) p26393x0_2 p26393x2_5
private theorem r26393 : Mixed 26393 26394 := rect_one (certify (K:=255) (blocks:=145) (s:=(-369)) (t:=(-11615)) (by decide +kernel) s26393x0_2 p26393x0_5 (by decide +kernel))
private theorem g26393 : Mixed 26394 26399 := from_sparse (skip_interval (n:=5) (w:=0x2048100a02) (by decide +kernel))
private theorem s26399x0_1 : Sum (candidate 26399) 1 192 (-1211) := checked (by decide +kernel)
private theorem s26399x1_2 : Sum (candidate 26399) 193 63 819 := checked (by decide +kernel)
private theorem s26399x0_2 : Sum (candidate 26399) 1 255 (-392) := join (a:=1) (n:=192) (m:=63) (z:=(-1211)) (w:=819) s26399x0_1 s26399x1_2
private theorem p26399x0_1 : Sum (page 26399) 0 32 34897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26399x1_2 : Sum (page 26399) 32 32 (-28115) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26399x0_2 : Sum (page 26399) 0 64 6782 := join (a:=0) (n:=32) (m:=32) (z:=34897) (w:=(-28115)) p26399x0_1 p26399x1_2
private theorem p26399x2_3 : Sum (page 26399) 64 32 (-35850) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26399x3_4 : Sum (page 26399) 96 32 25492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26399x4_5 : Sum (page 26399) 128 17 (-8016) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26399x3_5 : Sum (page 26399) 96 49 17476 := join (a:=96) (n:=32) (m:=17) (z:=25492) (w:=(-8016)) p26399x3_4 p26399x4_5
private theorem p26399x2_5 : Sum (page 26399) 64 81 (-18374) := join (a:=64) (n:=32) (m:=49) (z:=(-35850)) (w:=17476) p26399x2_3 p26399x3_5
private theorem p26399x0_5 : Sum (page 26399) 0 145 (-11592) := join (a:=0) (n:=64) (m:=81) (z:=6782) (w:=(-18374)) p26399x0_2 p26399x2_5
private theorem r26399 : Mixed 26399 26400 := rect_one (certify (K:=255) (blocks:=145) (s:=(-392)) (t:=(-11592)) (by decide +kernel) s26399x0_2 p26399x0_5 (by decide +kernel))
private theorem g26399 : Mixed 26400 26407 := from_sparse (skip_interval (n:=7) (w:=0x80a04018082220) (by decide +kernel))
private theorem s26407x0_1 : Sum (candidate 26407) 1 192 (-1173) := checked (by decide +kernel)
private theorem s26407x1_2 : Sum (candidate 26407) 193 63 847 := checked (by decide +kernel)
private theorem s26407x0_2 : Sum (candidate 26407) 1 255 (-326) := join (a:=1) (n:=192) (m:=63) (z:=(-1173)) (w:=847) s26407x0_1 s26407x1_2
private theorem p26407x0_1 : Sum (page 26407) 0 32 34856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26407x1_2 : Sum (page 26407) 32 32 (-28138) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26407x0_2 : Sum (page 26407) 0 64 6718 := join (a:=0) (n:=32) (m:=32) (z:=34856) (w:=(-28138)) p26407x0_1 p26407x1_2
private theorem p26407x2_3 : Sum (page 26407) 64 32 (-35887) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26407x3_4 : Sum (page 26407) 96 32 25484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26407x4_5 : Sum (page 26407) 128 17 (-7973) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26407x3_5 : Sum (page 26407) 96 49 17511 := join (a:=96) (n:=32) (m:=17) (z:=25484) (w:=(-7973)) p26407x3_4 p26407x4_5
private theorem p26407x2_5 : Sum (page 26407) 64 81 (-18376) := join (a:=64) (n:=32) (m:=49) (z:=(-35887)) (w:=17511) p26407x2_3 p26407x3_5
private theorem p26407x0_5 : Sum (page 26407) 0 145 (-11658) := join (a:=0) (n:=64) (m:=81) (z:=6718) (w:=(-18376)) p26407x0_2 p26407x2_5
private theorem r26407 : Mixed 26407 26408 := rect_one (certify (K:=255) (blocks:=145) (s:=(-326)) (t:=(-11658)) (by decide +kernel) s26407x0_2 p26407x0_5 (by decide +kernel))
private theorem g26407 : Mixed 26408 26417 := from_sparse (skip_interval (n:=9) (w:=0x10048087a04058080608) (by decide +kernel))
private theorem s26417x0_1 : Sum (candidate 26417) 1 192 (-1221) := checked (by decide +kernel)
private theorem s26417x1_2 : Sum (candidate 26417) 193 62 959 := checked (by decide +kernel)
private theorem s26417x0_2 : Sum (candidate 26417) 1 254 (-262) := join (a:=1) (n:=192) (m:=62) (z:=(-1221)) (w:=959) s26417x0_1 s26417x1_2
private theorem p26417x0_1 : Sum (page 26417) 0 32 34880 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26417x1_2 : Sum (page 26417) 32 32 (-28079) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26417x0_2 : Sum (page 26417) 0 64 6801 := join (a:=0) (n:=32) (m:=32) (z:=34880) (w:=(-28079)) p26417x0_1 p26417x1_2
private theorem p26417x2_3 : Sum (page 26417) 64 32 (-35901) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26417x3_4 : Sum (page 26417) 96 32 25429 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26417x4_5 : Sum (page 26417) 128 17 (-8004) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26417x3_5 : Sum (page 26417) 96 49 17425 := join (a:=96) (n:=32) (m:=17) (z:=25429) (w:=(-8004)) p26417x3_4 p26417x4_5
private theorem p26417x2_5 : Sum (page 26417) 64 81 (-18476) := join (a:=64) (n:=32) (m:=49) (z:=(-35901)) (w:=17425) p26417x2_3 p26417x3_5
private theorem p26417x0_5 : Sum (page 26417) 0 145 (-11675) := join (a:=0) (n:=64) (m:=81) (z:=6801) (w:=(-18476)) p26417x0_2 p26417x2_5
private theorem r26417 : Mixed 26417 26418 := rect_one (certify (K:=254) (blocks:=145) (s:=(-262)) (t:=(-11675)) (by decide +kernel) s26417x0_2 p26417x0_5 (by decide +kernel))
private theorem g26417 : Mixed 26418 26423 := from_sparse (skip_interval (n:=5) (w:=0x2018103a02) (by decide +kernel))
private theorem s26423x0_1 : Sum (candidate 26423) 1 192 (-1222) := checked (by decide +kernel)
private theorem s26423x1_2 : Sum (candidate 26423) 193 62 937 := checked (by decide +kernel)
private theorem s26423x0_2 : Sum (candidate 26423) 1 254 (-285) := join (a:=1) (n:=192) (m:=62) (z:=(-1222)) (w:=937) s26423x0_1 s26423x1_2
private theorem p26423x0_1 : Sum (page 26423) 0 32 34874 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26423x1_2 : Sum (page 26423) 32 32 (-28098) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26423x0_2 : Sum (page 26423) 0 64 6776 := join (a:=0) (n:=32) (m:=32) (z:=34874) (w:=(-28098)) p26423x0_1 p26423x1_2
private theorem p26423x2_3 : Sum (page 26423) 64 32 (-35857) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26423x3_4 : Sum (page 26423) 96 32 25411 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26423x4_5 : Sum (page 26423) 128 17 (-7982) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26423x3_5 : Sum (page 26423) 96 49 17429 := join (a:=96) (n:=32) (m:=17) (z:=25411) (w:=(-7982)) p26423x3_4 p26423x4_5
private theorem p26423x2_5 : Sum (page 26423) 64 81 (-18428) := join (a:=64) (n:=32) (m:=49) (z:=(-35857)) (w:=17429) p26423x2_3 p26423x3_5
private theorem p26423x0_5 : Sum (page 26423) 0 145 (-11652) := join (a:=0) (n:=64) (m:=81) (z:=6776) (w:=(-18428)) p26423x0_2 p26423x2_5
private theorem r26423 : Mixed 26423 26424 := rect_one (certify (K:=254) (blocks:=145) (s:=(-285)) (t:=(-11652)) (by decide +kernel) s26423x0_2 p26423x0_5 (by decide +kernel))
private theorem g26423 : Mixed 26424 26431 := from_sparse (skip_interval (n:=7) (w:=0x81a04018083208) (by decide +kernel))
private theorem s26431x0_1 : Sum (candidate 26431) 1 192 (-1187) := checked (by decide +kernel)
private theorem s26431x1_2 : Sum (candidate 26431) 193 62 861 := checked (by decide +kernel)
private theorem s26431x0_2 : Sum (candidate 26431) 1 254 (-326) := join (a:=1) (n:=192) (m:=62) (z:=(-1187)) (w:=861) s26431x0_1 s26431x1_2
private theorem p26431x0_1 : Sum (page 26431) 0 32 34840 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26431x1_2 : Sum (page 26431) 32 32 (-28094) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26431x0_2 : Sum (page 26431) 0 64 6746 := join (a:=0) (n:=32) (m:=32) (z:=34840) (w:=(-28094)) p26431x0_1 p26431x1_2
private theorem p26431x2_3 : Sum (page 26431) 64 32 (-35848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26431x3_4 : Sum (page 26431) 96 32 25419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26431x4_5 : Sum (page 26431) 128 17 (-7928) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26431x3_5 : Sum (page 26431) 96 49 17491 := join (a:=96) (n:=32) (m:=17) (z:=25419) (w:=(-7928)) p26431x3_4 p26431x4_5
private theorem p26431x2_5 : Sum (page 26431) 64 81 (-18357) := join (a:=64) (n:=32) (m:=49) (z:=(-35848)) (w:=17491) p26431x2_3 p26431x3_5
private theorem p26431x0_5 : Sum (page 26431) 0 145 (-11611) := join (a:=0) (n:=64) (m:=81) (z:=6746) (w:=(-18357)) p26431x0_2 p26431x2_5
private theorem r26431 : Mixed 26431 26432 := rect_one (certify (K:=254) (blocks:=145) (s:=(-326)) (t:=(-11611)) (by decide +kernel) s26431x0_2 p26431x0_5 (by decide +kernel))
private theorem g26431 : Mixed 26432 26437 := from_sparse (skip_interval (n:=5) (w:=0x4028083640) (by decide +kernel))
private theorem s26437x0_1 : Sum (candidate 26437) 1 192 (-1162) := checked (by decide +kernel)
private theorem s26437x1_2 : Sum (candidate 26437) 193 62 805 := checked (by decide +kernel)
private theorem s26437x0_2 : Sum (candidate 26437) 1 254 (-357) := join (a:=1) (n:=192) (m:=62) (z:=(-1162)) (w:=805) s26437x0_1 s26437x1_2
private theorem p26437x0_1 : Sum (page 26437) 0 32 34850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26437x1_2 : Sum (page 26437) 32 32 (-28100) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26437x0_2 : Sum (page 26437) 0 64 6750 := join (a:=0) (n:=32) (m:=32) (z:=34850) (w:=(-28100)) p26437x0_1 p26437x1_2
private theorem p26437x2_3 : Sum (page 26437) 64 32 (-35797) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26437x3_4 : Sum (page 26437) 96 32 25379 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26437x4_5 : Sum (page 26437) 128 17 (-7912) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26437x3_5 : Sum (page 26437) 96 49 17467 := join (a:=96) (n:=32) (m:=17) (z:=25379) (w:=(-7912)) p26437x3_4 p26437x4_5
private theorem p26437x2_5 : Sum (page 26437) 64 81 (-18330) := join (a:=64) (n:=32) (m:=49) (z:=(-35797)) (w:=17467) p26437x2_3 p26437x3_5
private theorem p26437x0_5 : Sum (page 26437) 0 145 (-11580) := join (a:=0) (n:=64) (m:=81) (z:=6750) (w:=(-18330)) p26437x0_2 p26437x2_5
private theorem r26437 : Mixed 26437 26438 := rect_one (certify (K:=254) (blocks:=145) (s:=(-357)) (t:=(-11580)) (by decide +kernel) s26437x0_2 p26437x0_5 (by decide +kernel))
private theorem g26437 : Mixed 26438 26449 := from_sparse (skip_interval (n:=11) (w:=0x406a02018103e02448200602) (by decide +kernel))
private theorem s26449x0_1 : Sum (candidate 26449) 1 192 (-1061) := checked (by decide +kernel)
private theorem s26449x1_2 : Sum (candidate 26449) 193 62 770 := checked (by decide +kernel)
private theorem s26449x0_2 : Sum (candidate 26449) 1 254 (-291) := join (a:=1) (n:=192) (m:=62) (z:=(-1061)) (w:=770) s26449x0_1 s26449x1_2
private theorem p26449x0_1 : Sum (page 26449) 0 32 34770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26449x1_2 : Sum (page 26449) 32 32 (-27991) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26449x0_2 : Sum (page 26449) 0 64 6779 := join (a:=0) (n:=32) (m:=32) (z:=34770) (w:=(-27991)) p26449x0_1 p26449x1_2
private theorem p26449x2_3 : Sum (page 26449) 64 32 (-35827) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26449x3_4 : Sum (page 26449) 96 32 25339 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26449x4_5 : Sum (page 26449) 128 17 (-7937) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26449x3_5 : Sum (page 26449) 96 49 17402 := join (a:=96) (n:=32) (m:=17) (z:=25339) (w:=(-7937)) p26449x3_4 p26449x4_5
private theorem p26449x2_5 : Sum (page 26449) 64 81 (-18425) := join (a:=64) (n:=32) (m:=49) (z:=(-35827)) (w:=17402) p26449x2_3 p26449x3_5
private theorem p26449x0_5 : Sum (page 26449) 0 145 (-11646) := join (a:=0) (n:=64) (m:=81) (z:=6779) (w:=(-18425)) p26449x0_2 p26449x2_5
private theorem r26449 : Mixed 26449 26450 := rect_one (certify (K:=254) (blocks:=145) (s:=(-291)) (t:=(-11646)) (by decide +kernel) s26449x0_2 p26449x0_5 (by decide +kernel))
private theorem g26449 : Mixed 26450 26459 := from_sparse (skip_interval (n:=9) (w:=0x2018200a02038101202) (by decide +kernel))
private theorem h0_1 : Mixed 25997 25998 := r25997
private theorem h1_2 : Mixed 25998 25999 := g25997
private theorem h2_3 : Mixed 25999 26000 := r25999
private theorem h1_3 : Mixed 25998 26000 := mixed_join (b:=25999) h1_2 h2_3
private theorem h0_3 : Mixed 25997 26000 := mixed_join (b:=25998) h0_1 h1_3
private theorem h3_4 : Mixed 26000 26003 := g25999
private theorem h4_5 : Mixed 26003 26004 := r26003
private theorem h5_6 : Mixed 26004 26017 := g26003
private theorem h4_6 : Mixed 26003 26017 := mixed_join (b:=26004) h4_5 h5_6
private theorem h3_6 : Mixed 26000 26017 := mixed_join (b:=26003) h3_4 h4_6
private theorem h0_6 : Mixed 25997 26017 := mixed_join (b:=26000) h0_3 h3_6
private theorem h6_7 : Mixed 26017 26018 := r26017
private theorem h7_8 : Mixed 26018 26021 := g26017
private theorem h8_9 : Mixed 26021 26022 := r26021
private theorem h7_9 : Mixed 26018 26022 := mixed_join (b:=26021) h7_8 h8_9
private theorem h6_9 : Mixed 26017 26022 := mixed_join (b:=26018) h6_7 h7_9
private theorem h9_10 : Mixed 26022 26029 := g26021
private theorem h10_11 : Mixed 26029 26030 := r26029
private theorem h11_12 : Mixed 26030 26041 := g26029
private theorem h10_12 : Mixed 26029 26041 := mixed_join (b:=26030) h10_11 h11_12
private theorem h9_12 : Mixed 26022 26041 := mixed_join (b:=26029) h9_10 h10_12
private theorem h6_12 : Mixed 26017 26041 := mixed_join (b:=26022) h6_9 h9_12
private theorem h0_12 : Mixed 25997 26041 := mixed_join (b:=26017) h0_6 h6_12
private theorem h12_13 : Mixed 26041 26042 := r26041
private theorem h13_14 : Mixed 26042 26053 := g26041
private theorem h14_15 : Mixed 26053 26054 := r26053
private theorem h13_15 : Mixed 26042 26054 := mixed_join (b:=26053) h13_14 h14_15
private theorem h12_15 : Mixed 26041 26054 := mixed_join (b:=26042) h12_13 h13_15
private theorem h15_16 : Mixed 26054 26083 := g26053
private theorem h16_17 : Mixed 26083 26084 := r26083
private theorem h17_18 : Mixed 26084 26099 := g26083
private theorem h16_18 : Mixed 26083 26099 := mixed_join (b:=26084) h16_17 h17_18
private theorem h15_18 : Mixed 26054 26099 := mixed_join (b:=26083) h15_16 h16_18
private theorem h12_18 : Mixed 26041 26099 := mixed_join (b:=26054) h12_15 h15_18
private theorem h18_19 : Mixed 26099 26100 := r26099
private theorem h19_20 : Mixed 26100 26107 := g26099
private theorem h20_21 : Mixed 26107 26108 := r26107
private theorem h19_21 : Mixed 26100 26108 := mixed_join (b:=26107) h19_20 h20_21
private theorem h18_21 : Mixed 26099 26108 := mixed_join (b:=26100) h18_19 h19_21
private theorem h21_22 : Mixed 26108 26111 := g26107
private theorem h22_23 : Mixed 26111 26112 := r26111
private theorem h23_24 : Mixed 26112 26113 := g26111
private theorem h22_24 : Mixed 26111 26113 := mixed_join (b:=26112) h22_23 h23_24
private theorem h21_24 : Mixed 26108 26113 := mixed_join (b:=26111) h21_22 h22_24
private theorem h18_24 : Mixed 26099 26113 := mixed_join (b:=26108) h18_21 h21_24
private theorem h12_24 : Mixed 26041 26113 := mixed_join (b:=26099) h12_18 h18_24
private theorem h0_24 : Mixed 25997 26113 := mixed_join (b:=26041) h0_12 h12_24
private theorem h24_25 : Mixed 26113 26114 := r26113
private theorem h25_26 : Mixed 26114 26119 := g26113
private theorem h26_27 : Mixed 26119 26120 := r26119
private theorem h25_27 : Mixed 26114 26120 := mixed_join (b:=26119) h25_26 h26_27
private theorem h24_27 : Mixed 26113 26120 := mixed_join (b:=26114) h24_25 h25_27
private theorem h27_28 : Mixed 26120 26141 := g26119
private theorem h28_29 : Mixed 26141 26142 := r26141
private theorem h29_30 : Mixed 26142 26153 := g26141
private theorem h28_30 : Mixed 26141 26153 := mixed_join (b:=26142) h28_29 h29_30
private theorem h27_30 : Mixed 26120 26153 := mixed_join (b:=26141) h27_28 h28_30
private theorem h24_30 : Mixed 26113 26153 := mixed_join (b:=26120) h24_27 h27_30
private theorem h30_31 : Mixed 26153 26154 := r26153
private theorem h31_32 : Mixed 26154 26161 := g26153
private theorem h32_33 : Mixed 26161 26162 := r26161
private theorem h31_33 : Mixed 26154 26162 := mixed_join (b:=26161) h31_32 h32_33
private theorem h30_33 : Mixed 26153 26162 := mixed_join (b:=26154) h30_31 h31_33
private theorem h33_34 : Mixed 26162 26171 := g26161
private theorem h34_35 : Mixed 26171 26172 := r26171
private theorem h35_36 : Mixed 26172 26177 := g26171
private theorem h34_36 : Mixed 26171 26177 := mixed_join (b:=26172) h34_35 h35_36
private theorem h33_36 : Mixed 26162 26177 := mixed_join (b:=26171) h33_34 h34_36
private theorem h30_36 : Mixed 26153 26177 := mixed_join (b:=26162) h30_33 h33_36
private theorem h24_36 : Mixed 26113 26177 := mixed_join (b:=26153) h24_30 h30_36
private theorem h36_37 : Mixed 26177 26178 := r26177
private theorem h37_38 : Mixed 26178 26183 := g26177
private theorem h38_39 : Mixed 26183 26184 := r26183
private theorem h37_39 : Mixed 26178 26184 := mixed_join (b:=26183) h37_38 h38_39
private theorem h36_39 : Mixed 26177 26184 := mixed_join (b:=26178) h36_37 h37_39
private theorem h39_40 : Mixed 26184 26189 := g26183
private theorem h40_41 : Mixed 26189 26190 := r26189
private theorem h41_42 : Mixed 26190 26203 := g26189
private theorem h40_42 : Mixed 26189 26203 := mixed_join (b:=26190) h40_41 h41_42
private theorem h39_42 : Mixed 26184 26203 := mixed_join (b:=26189) h39_40 h40_42
private theorem h36_42 : Mixed 26177 26203 := mixed_join (b:=26184) h36_39 h39_42
private theorem h42_43 : Mixed 26203 26204 := r26203
private theorem h43_44 : Mixed 26204 26209 := g26203
private theorem h44_45 : Mixed 26209 26210 := r26209
private theorem h43_45 : Mixed 26204 26210 := mixed_join (b:=26209) h43_44 h44_45
private theorem h42_45 : Mixed 26203 26210 := mixed_join (b:=26204) h42_43 h43_45
private theorem h45_46 : Mixed 26210 26227 := g26209
private theorem h46_47 : Mixed 26227 26228 := r26227
private theorem h47_48 : Mixed 26228 26237 := g26227
private theorem h46_48 : Mixed 26227 26237 := mixed_join (b:=26228) h46_47 h47_48
private theorem h45_48 : Mixed 26210 26237 := mixed_join (b:=26227) h45_46 h46_48
private theorem h42_48 : Mixed 26203 26237 := mixed_join (b:=26210) h42_45 h45_48
private theorem h36_48 : Mixed 26177 26237 := mixed_join (b:=26203) h36_42 h42_48
private theorem h24_48 : Mixed 26113 26237 := mixed_join (b:=26177) h24_36 h36_48
private theorem h0_48 : Mixed 25997 26237 := mixed_join (b:=26113) h0_24 h24_48
private theorem h48_49 : Mixed 26237 26238 := r26237
private theorem h49_50 : Mixed 26238 26249 := g26237
private theorem h50_51 : Mixed 26249 26250 := r26249
private theorem h49_51 : Mixed 26238 26250 := mixed_join (b:=26249) h49_50 h50_51
private theorem h48_51 : Mixed 26237 26250 := mixed_join (b:=26238) h48_49 h49_51
private theorem h51_52 : Mixed 26250 26251 := g26249
private theorem h52_53 : Mixed 26251 26252 := r26251
private theorem h53_54 : Mixed 26252 26261 := g26251
private theorem h52_54 : Mixed 26251 26261 := mixed_join (b:=26252) h52_53 h53_54
private theorem h51_54 : Mixed 26250 26261 := mixed_join (b:=26251) h51_52 h52_54
private theorem h48_54 : Mixed 26237 26261 := mixed_join (b:=26250) h48_51 h51_54
private theorem h54_55 : Mixed 26261 26262 := r26261
private theorem h55_56 : Mixed 26262 26263 := g26261
private theorem h56_57 : Mixed 26263 26264 := r26263
private theorem h55_57 : Mixed 26262 26264 := mixed_join (b:=26263) h55_56 h56_57
private theorem h54_57 : Mixed 26261 26264 := mixed_join (b:=26262) h54_55 h55_57
private theorem h57_58 : Mixed 26264 26267 := g26263
private theorem h58_59 : Mixed 26267 26268 := r26267
private theorem h59_60 : Mixed 26268 26293 := g26267
private theorem h58_60 : Mixed 26267 26293 := mixed_join (b:=26268) h58_59 h59_60
private theorem h57_60 : Mixed 26264 26293 := mixed_join (b:=26267) h57_58 h58_60
private theorem h54_60 : Mixed 26261 26293 := mixed_join (b:=26264) h54_57 h57_60
private theorem h48_60 : Mixed 26237 26293 := mixed_join (b:=26261) h48_54 h54_60
private theorem h60_61 : Mixed 26293 26294 := r26293
private theorem h61_62 : Mixed 26294 26297 := g26293
private theorem h62_63 : Mixed 26297 26298 := r26297
private theorem h61_63 : Mixed 26294 26298 := mixed_join (b:=26297) h61_62 h62_63
private theorem h60_63 : Mixed 26293 26298 := mixed_join (b:=26294) h60_61 h61_63
private theorem h63_64 : Mixed 26298 26309 := g26297
private theorem h64_65 : Mixed 26309 26310 := r26309
private theorem h65_66 : Mixed 26310 26317 := g26309
private theorem h64_66 : Mixed 26309 26317 := mixed_join (b:=26310) h64_65 h65_66
private theorem h63_66 : Mixed 26298 26317 := mixed_join (b:=26309) h63_64 h64_66
private theorem h60_66 : Mixed 26293 26317 := mixed_join (b:=26298) h60_63 h63_66
private theorem h66_67 : Mixed 26317 26318 := r26317
private theorem h67_68 : Mixed 26318 26321 := g26317
private theorem h68_69 : Mixed 26321 26322 := r26321
private theorem h67_69 : Mixed 26318 26322 := mixed_join (b:=26321) h67_68 h68_69
private theorem h66_69 : Mixed 26317 26322 := mixed_join (b:=26318) h66_67 h67_69
private theorem h69_70 : Mixed 26322 26339 := g26321
private theorem h70_71 : Mixed 26339 26340 := r26339
private theorem h71_72 : Mixed 26340 26347 := g26339
private theorem h70_72 : Mixed 26339 26347 := mixed_join (b:=26340) h70_71 h71_72
private theorem h69_72 : Mixed 26322 26347 := mixed_join (b:=26339) h69_70 h70_72
private theorem h66_72 : Mixed 26317 26347 := mixed_join (b:=26322) h66_69 h69_72
private theorem h60_72 : Mixed 26293 26347 := mixed_join (b:=26317) h60_66 h66_72
private theorem h48_72 : Mixed 26237 26347 := mixed_join (b:=26293) h48_60 h60_72
private theorem h72_73 : Mixed 26347 26348 := r26347
private theorem h73_74 : Mixed 26348 26357 := g26347
private theorem h74_75 : Mixed 26357 26358 := r26357
private theorem h73_75 : Mixed 26348 26358 := mixed_join (b:=26357) h73_74 h74_75
private theorem h72_75 : Mixed 26347 26358 := mixed_join (b:=26348) h72_73 h73_75
private theorem h75_76 : Mixed 26358 26371 := g26357
private theorem h76_77 : Mixed 26371 26372 := r26371
private theorem h77_78 : Mixed 26372 26387 := g26371
private theorem h76_78 : Mixed 26371 26387 := mixed_join (b:=26372) h76_77 h77_78
private theorem h75_78 : Mixed 26358 26387 := mixed_join (b:=26371) h75_76 h76_78
private theorem h72_78 : Mixed 26347 26387 := mixed_join (b:=26358) h72_75 h75_78
private theorem h78_79 : Mixed 26387 26388 := r26387
private theorem h79_80 : Mixed 26388 26393 := g26387
private theorem h80_81 : Mixed 26393 26394 := r26393
private theorem h79_81 : Mixed 26388 26394 := mixed_join (b:=26393) h79_80 h80_81
private theorem h78_81 : Mixed 26387 26394 := mixed_join (b:=26388) h78_79 h79_81
private theorem h81_82 : Mixed 26394 26399 := g26393
private theorem h82_83 : Mixed 26399 26400 := r26399
private theorem h83_84 : Mixed 26400 26407 := g26399
private theorem h82_84 : Mixed 26399 26407 := mixed_join (b:=26400) h82_83 h83_84
private theorem h81_84 : Mixed 26394 26407 := mixed_join (b:=26399) h81_82 h82_84
private theorem h78_84 : Mixed 26387 26407 := mixed_join (b:=26394) h78_81 h81_84
private theorem h72_84 : Mixed 26347 26407 := mixed_join (b:=26387) h72_78 h78_84
private theorem h84_85 : Mixed 26407 26408 := r26407
private theorem h85_86 : Mixed 26408 26417 := g26407
private theorem h86_87 : Mixed 26417 26418 := r26417
private theorem h85_87 : Mixed 26408 26418 := mixed_join (b:=26417) h85_86 h86_87
private theorem h84_87 : Mixed 26407 26418 := mixed_join (b:=26408) h84_85 h85_87
private theorem h87_88 : Mixed 26418 26423 := g26417
private theorem h88_89 : Mixed 26423 26424 := r26423
private theorem h89_90 : Mixed 26424 26431 := g26423
private theorem h88_90 : Mixed 26423 26431 := mixed_join (b:=26424) h88_89 h89_90
private theorem h87_90 : Mixed 26418 26431 := mixed_join (b:=26423) h87_88 h88_90
private theorem h84_90 : Mixed 26407 26431 := mixed_join (b:=26418) h84_87 h87_90
private theorem h90_91 : Mixed 26431 26432 := r26431
private theorem h91_92 : Mixed 26432 26437 := g26431
private theorem h92_93 : Mixed 26437 26438 := r26437
private theorem h91_93 : Mixed 26432 26438 := mixed_join (b:=26437) h91_92 h92_93
private theorem h90_93 : Mixed 26431 26438 := mixed_join (b:=26432) h90_91 h91_93
private theorem h93_94 : Mixed 26438 26449 := g26437
private theorem h94_95 : Mixed 26449 26450 := r26449
private theorem h95_96 : Mixed 26450 26459 := g26449
private theorem h94_96 : Mixed 26449 26459 := mixed_join (b:=26450) h94_95 h95_96
private theorem h93_96 : Mixed 26438 26459 := mixed_join (b:=26449) h93_94 h94_96
private theorem h90_96 : Mixed 26431 26459 := mixed_join (b:=26438) h90_93 h93_96
private theorem h84_96 : Mixed 26407 26459 := mixed_join (b:=26431) h84_90 h90_96
private theorem h72_96 : Mixed 26347 26459 := mixed_join (b:=26407) h72_84 h84_96
private theorem h48_96 : Mixed 26237 26459 := mixed_join (b:=26347) h48_72 h72_96
private theorem h0_96 : Mixed 25997 26459 := mixed_join (b:=26237) h0_48 h48_96
public theorem rows : Mixed 25997 26459 := h0_96
end ButheNumeric.Rect.RectGroup061
