module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup095
private theorem s42839x0_1 : Sum (candidate 42839) 1 192 (-777) := checked (by decide +kernel)
private theorem s42839x1_2 : Sum (candidate 42839) 193 7 712 := checked (by decide +kernel)
private theorem s42839x0_2 : Sum (candidate 42839) 1 199 (-65) := join (a:=1) (n:=192) (m:=7) (z:=(-777)) (w:=712) s42839x0_1 s42839x1_2
private theorem p42839x0_1 : Sum (page 42839) 0 32 21523 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42839x1_2 : Sum (page 42839) 32 32 (-17348) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42839x0_2 : Sum (page 42839) 0 64 4175 := join (a:=0) (n:=32) (m:=32) (z:=21523) (w:=(-17348)) p42839x0_1 p42839x1_2
private theorem p42839x2_3 : Sum (page 42839) 64 32 (-22162) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42839x3_4 : Sum (page 42839) 96 18 37953 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42839x2_4 : Sum (page 42839) 64 50 15791 := join (a:=64) (n:=32) (m:=18) (z:=(-22162)) (w:=37953) p42839x2_3 p42839x3_4
private theorem p42839x0_4 : Sum (page 42839) 0 114 19966 := join (a:=0) (n:=64) (m:=50) (z:=4175) (w:=15791) p42839x0_2 p42839x2_4
private theorem r42839 : Mixed 42839 42840 := rect_one (certify (K:=199) (blocks:=114) (s:=(-65)) (t:=19966) (by decide +kernel) s42839x0_2 p42839x0_4 (by decide +kernel))
private theorem g42839 : Mixed 42840 42841 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s42841x0_1 : Sum (candidate 42841) 1 192 (-756) := checked (by decide +kernel)
private theorem s42841x1_2 : Sum (candidate 42841) 193 7 706 := checked (by decide +kernel)
private theorem s42841x0_2 : Sum (candidate 42841) 1 199 (-50) := join (a:=1) (n:=192) (m:=7) (z:=(-756)) (w:=706) s42841x0_1 s42841x1_2
private theorem p42841x0_1 : Sum (page 42841) 0 32 21509 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42841x1_2 : Sum (page 42841) 32 32 (-17344) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42841x0_2 : Sum (page 42841) 0 64 4165 := join (a:=0) (n:=32) (m:=32) (z:=21509) (w:=(-17344)) p42841x0_1 p42841x1_2
private theorem p42841x2_3 : Sum (page 42841) 64 32 (-22163) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42841x3_4 : Sum (page 42841) 96 18 37949 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42841x2_4 : Sum (page 42841) 64 50 15786 := join (a:=64) (n:=32) (m:=18) (z:=(-22163)) (w:=37949) p42841x2_3 p42841x3_4
private theorem p42841x0_4 : Sum (page 42841) 0 114 19951 := join (a:=0) (n:=64) (m:=50) (z:=4165) (w:=15786) p42841x0_2 p42841x2_4
private theorem r42841 : Mixed 42841 42842 := rect_one (certify (K:=199) (blocks:=114) (s:=(-50)) (t:=19951) (by decide +kernel) s42841x0_2 p42841x0_4 (by decide +kernel))
private theorem g42841 : Mixed 42842 42853 := from_sparse (skip_interval (n:=11) (w:=0x109202288800e02028100602) (by decide +kernel))
private theorem s42853x0_1 : Sum (candidate 42853) 1 192 (-698) := checked (by decide +kernel)
private theorem s42853x1_2 : Sum (candidate 42853) 193 7 711 := checked (by decide +kernel)
private theorem s42853x0_2 : Sum (candidate 42853) 1 199 13 := join (a:=1) (n:=192) (m:=7) (z:=(-698)) (w:=711) s42853x0_1 s42853x1_2
private theorem p42853x0_1 : Sum (page 42853) 0 32 21413 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42853x1_2 : Sum (page 42853) 32 32 (-17275) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42853x0_2 : Sum (page 42853) 0 64 4138 := join (a:=0) (n:=32) (m:=32) (z:=21413) (w:=(-17275)) p42853x0_1 p42853x1_2
private theorem p42853x2_3 : Sum (page 42853) 64 32 (-22190) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42853x3_4 : Sum (page 42853) 96 18 37940 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42853x2_4 : Sum (page 42853) 64 50 15750 := join (a:=64) (n:=32) (m:=18) (z:=(-22190)) (w:=37940) p42853x2_3 p42853x3_4
private theorem p42853x0_4 : Sum (page 42853) 0 114 19888 := join (a:=0) (n:=64) (m:=50) (z:=4138) (w:=15750) p42853x0_2 p42853x2_4
private theorem r42853 : Mixed 42853 42854 := rect_one (certify (K:=199) (blocks:=114) (s:=13) (t:=19888) (by decide +kernel) s42853x0_2 p42853x0_4 (by decide +kernel))
private theorem g42853 : Mixed 42854 42859 := from_sparse (skip_interval (n:=5) (w:=0x2088200602) (by decide +kernel))
private theorem s42859x0_1 : Sum (candidate 42859) 1 192 (-735) := checked (by decide +kernel)
private theorem s42859x1_2 : Sum (candidate 42859) 193 7 722 := checked (by decide +kernel)
private theorem s42859x0_2 : Sum (candidate 42859) 1 199 (-13) := join (a:=1) (n:=192) (m:=7) (z:=(-735)) (w:=722) s42859x0_1 s42859x1_2
private theorem p42859x0_1 : Sum (page 42859) 0 32 21465 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42859x1_2 : Sum (page 42859) 32 32 (-17304) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42859x0_2 : Sum (page 42859) 0 64 4161 := join (a:=0) (n:=32) (m:=32) (z:=21465) (w:=(-17304)) p42859x0_1 p42859x1_2
private theorem p42859x2_3 : Sum (page 42859) 64 32 (-22179) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42859x3_4 : Sum (page 42859) 96 18 37932 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42859x2_4 : Sum (page 42859) 64 50 15753 := join (a:=64) (n:=32) (m:=18) (z:=(-22179)) (w:=37932) p42859x2_3 p42859x3_4
private theorem p42859x0_4 : Sum (page 42859) 0 114 19914 := join (a:=0) (n:=64) (m:=50) (z:=4161) (w:=15753) p42859x0_2 p42859x2_4
private theorem r42859 : Mixed 42859 42860 := rect_one (certify (K:=199) (blocks:=114) (s:=(-13)) (t:=19914) (by decide +kernel) s42859x0_2 p42859x0_4 (by decide +kernel))
private theorem g42859 : Mixed 42860 42863 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s42863x0_1 : Sum (candidate 42863) 1 192 (-772) := checked (by decide +kernel)
private theorem s42863x1_2 : Sum (candidate 42863) 193 7 725 := checked (by decide +kernel)
private theorem s42863x0_2 : Sum (candidate 42863) 1 199 (-47) := join (a:=1) (n:=192) (m:=7) (z:=(-772)) (w:=725) s42863x0_1 s42863x1_2
private theorem p42863x0_1 : Sum (page 42863) 0 32 21479 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42863x1_2 : Sum (page 42863) 32 32 (-17327) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42863x0_2 : Sum (page 42863) 0 64 4152 := join (a:=0) (n:=32) (m:=32) (z:=21479) (w:=(-17327)) p42863x0_1 p42863x1_2
private theorem p42863x2_3 : Sum (page 42863) 64 32 (-22145) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42863x3_4 : Sum (page 42863) 96 18 37941 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42863x2_4 : Sum (page 42863) 64 50 15796 := join (a:=64) (n:=32) (m:=18) (z:=(-22145)) (w:=37941) p42863x2_3 p42863x3_4
private theorem p42863x0_4 : Sum (page 42863) 0 114 19948 := join (a:=0) (n:=64) (m:=50) (z:=4152) (w:=15796) p42863x0_2 p42863x2_4
private theorem r42863 : Mixed 42863 42864 := rect_one (certify (K:=199) (blocks:=114) (s:=(-47)) (t:=19948) (by decide +kernel) s42863x0_2 p42863x0_4 (by decide +kernel))
private theorem g42863 : Mixed 42864 42899 := from_sparse (skip_interval (n:=35) (w:=0x80610028087604018080e08068081204098091280018086a043e8080608158094604048080a10) (by decide +kernel))
private theorem s42899x0_1 : Sum (candidate 42899) 1 192 (-876) := checked (by decide +kernel)
private theorem s42899x1_2 : Sum (candidate 42899) 193 7 698 := checked (by decide +kernel)
private theorem s42899x0_2 : Sum (candidate 42899) 1 199 (-178) := join (a:=1) (n:=192) (m:=7) (z:=(-876)) (w:=698) s42899x0_1 s42899x1_2
private theorem p42899x0_1 : Sum (page 42899) 0 32 21480 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42899x1_2 : Sum (page 42899) 32 32 (-17285) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42899x0_2 : Sum (page 42899) 0 64 4195 := join (a:=0) (n:=32) (m:=32) (z:=21480) (w:=(-17285)) p42899x0_1 p42899x1_2
private theorem p42899x2_3 : Sum (page 42899) 64 32 (-22016) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42899x3_4 : Sum (page 42899) 96 18 37900 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42899x2_4 : Sum (page 42899) 64 50 15884 := join (a:=64) (n:=32) (m:=18) (z:=(-22016)) (w:=37900) p42899x2_3 p42899x3_4
private theorem p42899x0_4 : Sum (page 42899) 0 114 20079 := join (a:=0) (n:=64) (m:=50) (z:=4195) (w:=15884) p42899x0_2 p42899x2_4
private theorem r42899 : Mixed 42899 42900 := rect_one (certify (K:=199) (blocks:=114) (s:=(-178)) (t:=20079) (by decide +kernel) s42899x0_2 p42899x0_4 (by decide +kernel))
private theorem g42899 : Mixed 42900 42901 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s42901x0_1 : Sum (candidate 42901) 1 192 (-896) := checked (by decide +kernel)
private theorem s42901x1_2 : Sum (candidate 42901) 193 7 699 := checked (by decide +kernel)
private theorem s42901x0_2 : Sum (candidate 42901) 1 199 (-197) := join (a:=1) (n:=192) (m:=7) (z:=(-896)) (w:=699) s42901x0_1 s42901x1_2
private theorem p42901x0_1 : Sum (page 42901) 0 32 21504 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42901x1_2 : Sum (page 42901) 32 32 (-17291) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42901x0_2 : Sum (page 42901) 0 64 4213 := join (a:=0) (n:=32) (m:=32) (z:=21504) (w:=(-17291)) p42901x0_1 p42901x1_2
private theorem p42901x2_3 : Sum (page 42901) 64 32 (-22008) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42901x3_4 : Sum (page 42901) 96 18 37893 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42901x2_4 : Sum (page 42901) 64 50 15885 := join (a:=64) (n:=32) (m:=18) (z:=(-22008)) (w:=37893) p42901x2_3 p42901x3_4
private theorem p42901x0_4 : Sum (page 42901) 0 114 20098 := join (a:=0) (n:=64) (m:=50) (z:=4213) (w:=15885) p42901x0_2 p42901x2_4
private theorem r42901 : Mixed 42901 42902 := rect_one (certify (K:=199) (blocks:=114) (s:=(-197)) (t:=20098) (by decide +kernel) s42901x0_2 p42901x0_4 (by decide +kernel))
private theorem g42901 : Mixed 42902 42923 := from_sparse (skip_interval (n:=21) (w:=0x2048214e0203810060206880160201810d602028203602) (by decide +kernel))
private theorem s42923x0_1 : Sum (candidate 42923) 1 192 (-868) := checked (by decide +kernel)
private theorem s42923x1_2 : Sum (candidate 42923) 193 7 712 := checked (by decide +kernel)
private theorem s42923x0_2 : Sum (candidate 42923) 1 199 (-156) := join (a:=1) (n:=192) (m:=7) (z:=(-868)) (w:=712) s42923x0_1 s42923x1_2
private theorem p42923x0_1 : Sum (page 42923) 0 32 21460 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42923x1_2 : Sum (page 42923) 32 32 (-17299) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42923x0_2 : Sum (page 42923) 0 64 4161 := join (a:=0) (n:=32) (m:=32) (z:=21460) (w:=(-17299)) p42923x0_1 p42923x1_2
private theorem p42923x2_3 : Sum (page 42923) 64 32 (-22010) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42923x3_4 : Sum (page 42923) 96 18 37906 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42923x2_4 : Sum (page 42923) 64 50 15896 := join (a:=64) (n:=32) (m:=18) (z:=(-22010)) (w:=37906) p42923x2_3 p42923x3_4
private theorem p42923x0_4 : Sum (page 42923) 0 114 20057 := join (a:=0) (n:=64) (m:=50) (z:=4161) (w:=15896) p42923x0_2 p42923x2_4
private theorem r42923 : Mixed 42923 42924 := rect_one (certify (K:=199) (blocks:=114) (s:=(-156)) (t:=20057) (by decide +kernel) s42923x0_2 p42923x0_4 (by decide +kernel))
private theorem g42923 : Mixed 42924 42929 := from_sparse (skip_interval (n:=5) (w:=0x10018083204) (by decide +kernel))
private theorem s42929x0_1 : Sum (candidate 42929) 1 192 (-875) := checked (by decide +kernel)
private theorem s42929x1_2 : Sum (candidate 42929) 193 7 708 := checked (by decide +kernel)
private theorem s42929x0_2 : Sum (candidate 42929) 1 199 (-167) := join (a:=1) (n:=192) (m:=7) (z:=(-875)) (w:=708) s42929x0_1 s42929x1_2
private theorem p42929x0_1 : Sum (page 42929) 0 32 21412 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42929x1_2 : Sum (page 42929) 32 32 (-17244) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42929x0_2 : Sum (page 42929) 0 64 4168 := join (a:=0) (n:=32) (m:=32) (z:=21412) (w:=(-17244)) p42929x0_1 p42929x1_2
private theorem p42929x2_3 : Sum (page 42929) 64 32 (-22023) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42929x3_4 : Sum (page 42929) 96 18 37923 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42929x2_4 : Sum (page 42929) 64 50 15900 := join (a:=64) (n:=32) (m:=18) (z:=(-22023)) (w:=37923) p42929x2_3 p42929x3_4
private theorem p42929x0_4 : Sum (page 42929) 0 114 20068 := join (a:=0) (n:=64) (m:=50) (z:=4168) (w:=15900) p42929x0_2 p42929x2_4
private theorem r42929 : Mixed 42929 42930 := rect_one (certify (K:=199) (blocks:=114) (s:=(-167)) (t:=20068) (by decide +kernel) s42929x0_2 p42929x0_4 (by decide +kernel))
private theorem g42929 : Mixed 42930 42937 := from_sparse (skip_interval (n:=7) (w:=0x200a02018100e02) (by decide +kernel))
private theorem s42937x0_1 : Sum (candidate 42937) 1 192 (-878) := checked (by decide +kernel)
private theorem s42937x1_2 : Sum (candidate 42937) 193 7 717 := checked (by decide +kernel)
private theorem s42937x0_2 : Sum (candidate 42937) 1 199 (-161) := join (a:=1) (n:=192) (m:=7) (z:=(-878)) (w:=717) s42937x0_1 s42937x1_2
private theorem p42937x0_1 : Sum (page 42937) 0 32 21401 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42937x1_2 : Sum (page 42937) 32 32 (-17242) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42937x0_2 : Sum (page 42937) 0 64 4159 := join (a:=0) (n:=32) (m:=32) (z:=21401) (w:=(-17242)) p42937x0_1 p42937x1_2
private theorem p42937x2_3 : Sum (page 42937) 64 32 (-22028) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42937x3_4 : Sum (page 42937) 96 18 37931 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42937x2_4 : Sum (page 42937) 64 50 15903 := join (a:=64) (n:=32) (m:=18) (z:=(-22028)) (w:=37931) p42937x2_3 p42937x3_4
private theorem p42937x0_4 : Sum (page 42937) 0 114 20062 := join (a:=0) (n:=64) (m:=50) (z:=4159) (w:=15903) p42937x0_2 p42937x2_4
private theorem r42937 : Mixed 42937 42938 := rect_one (certify (K:=199) (blocks:=114) (s:=(-161)) (t:=20062) (by decide +kernel) s42937x0_2 p42937x0_4 (by decide +kernel))
private theorem g42937 : Mixed 42938 42943 := from_sparse (skip_interval (n:=5) (w:=0x20b8101202) (by decide +kernel))
private theorem s42943x0_1 : Sum (candidate 42943) 1 192 (-852) := checked (by decide +kernel)
private theorem s42943x1_2 : Sum (candidate 42943) 193 7 724 := checked (by decide +kernel)
private theorem s42943x0_2 : Sum (candidate 42943) 1 199 (-128) := join (a:=1) (n:=192) (m:=7) (z:=(-852)) (w:=724) s42943x0_1 s42943x1_2
private theorem p42943x0_1 : Sum (page 42943) 0 32 21454 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42943x1_2 : Sum (page 42943) 32 32 (-17268) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42943x0_2 : Sum (page 42943) 0 64 4186 := join (a:=0) (n:=32) (m:=32) (z:=21454) (w:=(-17268)) p42943x0_1 p42943x1_2
private theorem p42943x2_3 : Sum (page 42943) 64 32 (-22092) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42943x3_4 : Sum (page 42943) 96 18 37935 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42943x2_4 : Sum (page 42943) 64 50 15843 := join (a:=64) (n:=32) (m:=18) (z:=(-22092)) (w:=37935) p42943x2_3 p42943x3_4
private theorem p42943x0_4 : Sum (page 42943) 0 114 20029 := join (a:=0) (n:=64) (m:=50) (z:=4186) (w:=15843) p42943x0_2 p42943x2_4
private theorem r42943 : Mixed 42943 42944 := rect_one (certify (K:=199) (blocks:=114) (s:=(-128)) (t:=20029) (by decide +kernel) s42943x0_2 p42943x0_4 (by decide +kernel))
private theorem g42943 : Mixed 42944 42953 := from_sparse (skip_interval (n:=9) (w:=0x8018083a04218080640) (by decide +kernel))
private theorem s42953x0_1 : Sum (candidate 42953) 1 192 (-809) := checked (by decide +kernel)
private theorem s42953x1_2 : Sum (candidate 42953) 193 7 721 := checked (by decide +kernel)
private theorem s42953x0_2 : Sum (candidate 42953) 1 199 (-88) := join (a:=1) (n:=192) (m:=7) (z:=(-809)) (w:=721) s42953x0_1 s42953x1_2
private theorem p42953x0_1 : Sum (page 42953) 0 32 21489 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42953x1_2 : Sum (page 42953) 32 32 (-17300) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42953x0_2 : Sum (page 42953) 0 64 4189 := join (a:=0) (n:=32) (m:=32) (z:=21489) (w:=(-17300)) p42953x0_1 p42953x1_2
private theorem p42953x2_3 : Sum (page 42953) 64 32 (-22089) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42953x3_4 : Sum (page 42953) 96 18 37889 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42953x2_4 : Sum (page 42953) 64 50 15800 := join (a:=64) (n:=32) (m:=18) (z:=(-22089)) (w:=37889) p42953x2_3 p42953x3_4
private theorem p42953x0_4 : Sum (page 42953) 0 114 19989 := join (a:=0) (n:=64) (m:=50) (z:=4189) (w:=15800) p42953x0_2 p42953x2_4
private theorem r42953 : Mixed 42953 42954 := rect_one (certify (K:=199) (blocks:=114) (s:=(-88)) (t:=19989) (by decide +kernel) s42953x0_2 p42953x0_4 (by decide +kernel))
private theorem g42953 : Mixed 42954 42961 := from_sparse (skip_interval (n:=7) (w:=0x400e020d8100a02) (by decide +kernel))
private theorem s42961x0_1 : Sum (candidate 42961) 1 192 (-782) := checked (by decide +kernel)
private theorem s42961x1_2 : Sum (candidate 42961) 193 7 721 := checked (by decide +kernel)
private theorem s42961x0_2 : Sum (candidate 42961) 1 199 (-61) := join (a:=1) (n:=192) (m:=7) (z:=(-782)) (w:=721) s42961x0_1 s42961x1_2
private theorem p42961x0_1 : Sum (page 42961) 0 32 21436 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42961x1_2 : Sum (page 42961) 32 32 (-17333) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42961x0_2 : Sum (page 42961) 0 64 4103 := join (a:=0) (n:=32) (m:=32) (z:=21436) (w:=(-17333)) p42961x0_1 p42961x1_2
private theorem p42961x2_3 : Sum (page 42961) 64 32 (-22036) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42961x3_4 : Sum (page 42961) 96 18 37895 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42961x2_4 : Sum (page 42961) 64 50 15859 := join (a:=64) (n:=32) (m:=18) (z:=(-22036)) (w:=37895) p42961x2_3 p42961x3_4
private theorem p42961x0_4 : Sum (page 42961) 0 114 19962 := join (a:=0) (n:=64) (m:=50) (z:=4103) (w:=15859) p42961x0_2 p42961x2_4
private theorem r42961 : Mixed 42961 42962 := rect_one (certify (K:=199) (blocks:=114) (s:=(-61)) (t:=19962) (by decide +kernel) s42961x0_2 p42961x0_4 (by decide +kernel))
private theorem g42961 : Mixed 42962 42967 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s42967x0_1 : Sum (candidate 42967) 1 192 (-771) := checked (by decide +kernel)
private theorem s42967x1_2 : Sum (candidate 42967) 193 7 737 := checked (by decide +kernel)
private theorem s42967x0_2 : Sum (candidate 42967) 1 199 (-34) := join (a:=1) (n:=192) (m:=7) (z:=(-771)) (w:=737) s42967x0_1 s42967x1_2
private theorem p42967x0_1 : Sum (page 42967) 0 32 21401 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42967x1_2 : Sum (page 42967) 32 32 (-17307) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42967x0_2 : Sum (page 42967) 0 64 4094 := join (a:=0) (n:=32) (m:=32) (z:=21401) (w:=(-17307)) p42967x0_1 p42967x1_2
private theorem p42967x2_3 : Sum (page 42967) 64 32 (-22058) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42967x3_4 : Sum (page 42967) 96 18 37899 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42967x2_4 : Sum (page 42967) 64 50 15841 := join (a:=64) (n:=32) (m:=18) (z:=(-22058)) (w:=37899) p42967x2_3 p42967x3_4
private theorem p42967x0_4 : Sum (page 42967) 0 114 19935 := join (a:=0) (n:=64) (m:=50) (z:=4094) (w:=15841) p42967x0_2 p42967x2_4
private theorem r42967 : Mixed 42967 42968 := rect_one (certify (K:=199) (blocks:=114) (s:=(-34)) (t:=19935) (by decide +kernel) s42967x0_2 p42967x0_4 (by decide +kernel))
private theorem g42967 : Mixed 42968 42979 := from_sparse (skip_interval (n:=11) (w:=0x81620048086204308080608) (by decide +kernel))
private theorem s42979x0_1 : Sum (candidate 42979) 1 192 (-788) := checked (by decide +kernel)
private theorem s42979x1_2 : Sum (candidate 42979) 193 7 730 := checked (by decide +kernel)
private theorem s42979x0_2 : Sum (candidate 42979) 1 199 (-58) := join (a:=1) (n:=192) (m:=7) (z:=(-788)) (w:=730) s42979x0_1 s42979x1_2
private theorem p42979x0_1 : Sum (page 42979) 0 32 21352 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42979x1_2 : Sum (page 42979) 32 32 (-17224) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42979x0_2 : Sum (page 42979) 0 64 4128 := join (a:=0) (n:=32) (m:=32) (z:=21352) (w:=(-17224)) p42979x0_1 p42979x1_2
private theorem p42979x2_3 : Sum (page 42979) 64 32 (-22043) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42979x3_4 : Sum (page 42979) 96 18 37874 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42979x2_4 : Sum (page 42979) 64 50 15831 := join (a:=64) (n:=32) (m:=18) (z:=(-22043)) (w:=37874) p42979x2_3 p42979x3_4
private theorem p42979x0_4 : Sum (page 42979) 0 114 19959 := join (a:=0) (n:=64) (m:=50) (z:=4128) (w:=15831) p42979x0_2 p42979x2_4
private theorem r42979 : Mixed 42979 42980 := rect_one (certify (K:=199) (blocks:=114) (s:=(-58)) (t:=19959) (by decide +kernel) s42979x0_2 p42979x0_4 (by decide +kernel))
private theorem g42979 : Mixed 42980 42989 := from_sparse (skip_interval (n:=9) (w:=0x4018080a081a8080604) (by decide +kernel))
private theorem s42989x0_1 : Sum (candidate 42989) 1 192 (-812) := checked (by decide +kernel)
private theorem s42989x1_2 : Sum (candidate 42989) 193 7 728 := checked (by decide +kernel)
private theorem s42989x0_2 : Sum (candidate 42989) 1 199 (-84) := join (a:=1) (n:=192) (m:=7) (z:=(-812)) (w:=728) s42989x0_1 s42989x1_2
private theorem p42989x0_1 : Sum (page 42989) 0 32 21466 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42989x1_2 : Sum (page 42989) 32 32 (-17320) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42989x0_2 : Sum (page 42989) 0 64 4146 := join (a:=0) (n:=32) (m:=32) (z:=21466) (w:=(-17320)) p42989x0_1 p42989x1_2
private theorem p42989x2_3 : Sum (page 42989) 64 32 (-22050) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42989x3_4 : Sum (page 42989) 96 18 37889 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42989x2_4 : Sum (page 42989) 64 50 15839 := join (a:=64) (n:=32) (m:=18) (z:=(-22050)) (w:=37889) p42989x2_3 p42989x3_4
private theorem p42989x0_4 : Sum (page 42989) 0 114 19985 := join (a:=0) (n:=64) (m:=50) (z:=4146) (w:=15839) p42989x0_2 p42989x2_4
private theorem r42989 : Mixed 42989 42990 := rect_one (certify (K:=199) (blocks:=114) (s:=(-84)) (t:=19985) (by decide +kernel) s42989x0_2 p42989x0_4 (by decide +kernel))
private theorem g42989 : Mixed 42990 43003 := from_sparse (skip_interval (n:=13) (w:=0x2038200602098100a02048401a02) (by decide +kernel))
private theorem s43003x0_1 : Sum (candidate 43003) 1 192 (-812) := checked (by decide +kernel)
private theorem s43003x1_2 : Sum (candidate 43003) 193 7 713 := checked (by decide +kernel)
private theorem s43003x0_2 : Sum (candidate 43003) 1 199 (-99) := join (a:=1) (n:=192) (m:=7) (z:=(-812)) (w:=713) s43003x0_1 s43003x1_2
private theorem p43003x0_1 : Sum (page 43003) 0 32 21426 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43003x1_2 : Sum (page 43003) 32 32 (-17283) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43003x0_2 : Sum (page 43003) 0 64 4143 := join (a:=0) (n:=32) (m:=32) (z:=21426) (w:=(-17283)) p43003x0_1 p43003x1_2
private theorem p43003x2_3 : Sum (page 43003) 64 32 (-22016) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43003x3_4 : Sum (page 43003) 96 18 37873 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43003x2_4 : Sum (page 43003) 64 50 15857 := join (a:=64) (n:=32) (m:=18) (z:=(-22016)) (w:=37873) p43003x2_3 p43003x3_4
private theorem p43003x0_4 : Sum (page 43003) 0 114 20000 := join (a:=0) (n:=64) (m:=50) (z:=4143) (w:=15857) p43003x0_2 p43003x2_4
private theorem r43003 : Mixed 43003 43004 := rect_one (certify (K:=199) (blocks:=114) (s:=(-99)) (t:=20000) (by decide +kernel) s43003x0_2 p43003x0_4 (by decide +kernel))
private theorem g43003 : Mixed 43004 43013 := from_sparse (skip_interval (n:=9) (w:=0x41d80852150e8080604) (by decide +kernel))
private theorem s43013x0_1 : Sum (candidate 43013) 1 192 (-786) := checked (by decide +kernel)
private theorem s43013x1_2 : Sum (candidate 43013) 193 8 802 := checked (by decide +kernel)
private theorem s43013x0_2 : Sum (candidate 43013) 1 200 16 := join (a:=1) (n:=192) (m:=8) (z:=(-786)) (w:=802) s43013x0_1 s43013x1_2
private theorem p43013x0_1 : Sum (page 43013) 0 32 21413 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43013x1_2 : Sum (page 43013) 32 32 (-17265) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43013x0_2 : Sum (page 43013) 0 64 4148 := join (a:=0) (n:=32) (m:=32) (z:=21413) (w:=(-17265)) p43013x0_1 p43013x1_2
private theorem p43013x2_3 : Sum (page 43013) 64 32 (-22024) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43013x3_4 : Sum (page 43013) 96 17 38861 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43013x2_4 : Sum (page 43013) 64 49 16837 := join (a:=64) (n:=32) (m:=17) (z:=(-22024)) (w:=38861) p43013x2_3 p43013x3_4
private theorem p43013x0_4 : Sum (page 43013) 0 113 20985 := join (a:=0) (n:=64) (m:=49) (z:=4148) (w:=16837) p43013x0_2 p43013x2_4
private theorem r43013 : Mixed 43013 43014 := rect_one (certify (K:=200) (blocks:=113) (s:=16) (t:=20985) (by decide +kernel) s43013x0_2 p43013x0_4 (by decide +kernel))
private theorem g43013 : Mixed 43014 43019 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s43019x0_1 : Sum (candidate 43019) 1 192 (-776) := checked (by decide +kernel)
private theorem s43019x1_2 : Sum (candidate 43019) 193 8 805 := checked (by decide +kernel)
private theorem s43019x0_2 : Sum (candidate 43019) 1 200 29 := join (a:=1) (n:=192) (m:=8) (z:=(-776)) (w:=805) s43019x0_1 s43019x1_2
private theorem p43019x0_1 : Sum (page 43019) 0 32 21391 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43019x1_2 : Sum (page 43019) 32 32 (-17243) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43019x0_2 : Sum (page 43019) 0 64 4148 := join (a:=0) (n:=32) (m:=32) (z:=21391) (w:=(-17243)) p43019x0_1 p43019x1_2
private theorem p43019x2_3 : Sum (page 43019) 64 32 (-22027) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43019x3_4 : Sum (page 43019) 96 17 38851 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43019x2_4 : Sum (page 43019) 64 49 16824 := join (a:=64) (n:=32) (m:=17) (z:=(-22027)) (w:=38851) p43019x2_3 p43019x3_4
private theorem p43019x0_4 : Sum (page 43019) 0 113 20972 := join (a:=0) (n:=64) (m:=49) (z:=4148) (w:=16824) p43019x0_2 p43019x2_4
private theorem r43019 : Mixed 43019 43020 := rect_one (certify (K:=200) (blocks:=113) (s:=29) (t:=20972) (by decide +kernel) s43019x0_2 p43019x0_4 (by decide +kernel))
private theorem g43019 : Mixed 43020 43037 := from_sparse (skip_interval (n:=17) (w:=0x4018082e08128081204088083210018081604) (by decide +kernel))
private theorem s43037x0_1 : Sum (candidate 43037) 1 192 (-847) := checked (by decide +kernel)
private theorem s43037x1_2 : Sum (candidate 43037) 193 8 814 := checked (by decide +kernel)
private theorem s43037x0_2 : Sum (candidate 43037) 1 200 (-33) := join (a:=1) (n:=192) (m:=8) (z:=(-847)) (w:=814) s43037x0_1 s43037x1_2
private theorem p43037x0_1 : Sum (page 43037) 0 32 21442 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43037x1_2 : Sum (page 43037) 32 32 (-17222) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43037x0_2 : Sum (page 43037) 0 64 4220 := join (a:=0) (n:=32) (m:=32) (z:=21442) (w:=(-17222)) p43037x0_1 p43037x1_2
private theorem p43037x2_3 : Sum (page 43037) 64 32 (-21999) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43037x3_4 : Sum (page 43037) 96 17 38813 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43037x2_4 : Sum (page 43037) 64 49 16814 := join (a:=64) (n:=32) (m:=17) (z:=(-21999)) (w:=38813) p43037x2_3 p43037x3_4
private theorem p43037x0_4 : Sum (page 43037) 0 113 21034 := join (a:=0) (n:=64) (m:=49) (z:=4220) (w:=16814) p43037x0_2 p43037x2_4
private theorem r43037 : Mixed 43037 43038 := rect_one (certify (K:=200) (blocks:=113) (s:=(-33)) (t:=21034) (by decide +kernel) s43037x0_2 p43037x0_4 (by decide +kernel))
private theorem g43037 : Mixed 43038 43049 := from_sparse (skip_interval (n:=11) (w:=0x201202028100e02018818202) (by decide +kernel))
private theorem s43049x0_1 : Sum (candidate 43049) 1 192 (-826) := checked (by decide +kernel)
private theorem s43049x1_2 : Sum (candidate 43049) 193 8 823 := checked (by decide +kernel)
private theorem s43049x0_2 : Sum (candidate 43049) 1 200 (-3) := join (a:=1) (n:=192) (m:=8) (z:=(-826)) (w:=823) s43049x0_1 s43049x1_2
private theorem p43049x0_1 : Sum (page 43049) 0 32 21391 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43049x1_2 : Sum (page 43049) 32 32 (-17222) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43049x0_2 : Sum (page 43049) 0 64 4169 := join (a:=0) (n:=32) (m:=32) (z:=21391) (w:=(-17222)) p43049x0_1 p43049x1_2
private theorem p43049x2_3 : Sum (page 43049) 64 32 (-21941) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43049x3_4 : Sum (page 43049) 96 17 38776 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43049x2_4 : Sum (page 43049) 64 49 16835 := join (a:=64) (n:=32) (m:=17) (z:=(-21941)) (w:=38776) p43049x2_3 p43049x3_4
private theorem p43049x0_4 : Sum (page 43049) 0 113 21004 := join (a:=0) (n:=64) (m:=49) (z:=4169) (w:=16835) p43049x0_2 p43049x2_4
private theorem r43049 : Mixed 43049 43050 := rect_one (certify (K:=200) (blocks:=113) (s:=(-3)) (t:=21004) (by decide +kernel) s43049x0_2 p43049x0_4 (by decide +kernel))
private theorem g43049 : Mixed 43050 43051 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s43051x0_1 : Sum (candidate 43051) 1 192 (-813) := checked (by decide +kernel)
private theorem s43051x1_2 : Sum (candidate 43051) 193 8 816 := checked (by decide +kernel)
private theorem s43051x0_2 : Sum (candidate 43051) 1 200 3 := join (a:=1) (n:=192) (m:=8) (z:=(-813)) (w:=816) s43051x0_1 s43051x1_2
private theorem p43051x0_1 : Sum (page 43051) 0 32 21382 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43051x1_2 : Sum (page 43051) 32 32 (-17257) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43051x0_2 : Sum (page 43051) 0 64 4125 := join (a:=0) (n:=32) (m:=32) (z:=21382) (w:=(-17257)) p43051x0_1 p43051x1_2
private theorem p43051x2_3 : Sum (page 43051) 64 32 (-21919) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43051x3_4 : Sum (page 43051) 96 17 38792 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43051x2_4 : Sum (page 43051) 64 49 16873 := join (a:=64) (n:=32) (m:=17) (z:=(-21919)) (w:=38792) p43051x2_3 p43051x3_4
private theorem p43051x0_4 : Sum (page 43051) 0 113 20998 := join (a:=0) (n:=64) (m:=49) (z:=4125) (w:=16873) p43051x0_2 p43051x2_4
private theorem r43051 : Mixed 43051 43052 := rect_one (certify (K:=200) (blocks:=113) (s:=3) (t:=20998) (by decide +kernel) s43051x0_2 p43051x0_4 (by decide +kernel))
private theorem g43051 : Mixed 43052 43063 := from_sparse (skip_interval (n:=11) (w:=0x92a04018080e10028080604) (by decide +kernel))
private theorem s43063x0_1 : Sum (candidate 43063) 1 192 (-750) := checked (by decide +kernel)
private theorem s43063x1_2 : Sum (candidate 43063) 193 8 776 := checked (by decide +kernel)
private theorem s43063x0_2 : Sum (candidate 43063) 1 200 26 := join (a:=1) (n:=192) (m:=8) (z:=(-750)) (w:=776) s43063x0_1 s43063x1_2
private theorem p43063x0_1 : Sum (page 43063) 0 32 21370 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43063x1_2 : Sum (page 43063) 32 32 (-17221) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43063x0_2 : Sum (page 43063) 0 64 4149 := join (a:=0) (n:=32) (m:=32) (z:=21370) (w:=(-17221)) p43063x0_1 p43063x1_2
private theorem p43063x2_3 : Sum (page 43063) 64 32 (-21958) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43063x3_4 : Sum (page 43063) 96 17 38784 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43063x2_4 : Sum (page 43063) 64 49 16826 := join (a:=64) (n:=32) (m:=17) (z:=(-21958)) (w:=38784) p43063x2_3 p43063x3_4
private theorem p43063x0_4 : Sum (page 43063) 0 113 20975 := join (a:=0) (n:=64) (m:=49) (z:=4149) (w:=16826) p43063x0_2 p43063x2_4
private theorem r43063 : Mixed 43063 43064 := rect_one (certify (K:=200) (blocks:=113) (s:=26) (t:=20975) (by decide +kernel) s43063x0_2 p43063x0_4 (by decide +kernel))
private theorem g43063 : Mixed 43064 43067 := from_sparse (skip_interval (n:=3) (w:=0x83608) (by decide +kernel))
private theorem s43067x0_1 : Sum (candidate 43067) 1 192 (-756) := checked (by decide +kernel)
private theorem s43067x1_2 : Sum (candidate 43067) 193 8 783 := checked (by decide +kernel)
private theorem s43067x0_2 : Sum (candidate 43067) 1 200 27 := join (a:=1) (n:=192) (m:=8) (z:=(-756)) (w:=783) s43067x0_1 s43067x1_2
private theorem p43067x0_1 : Sum (page 43067) 0 32 21333 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43067x1_2 : Sum (page 43067) 32 32 (-17206) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43067x0_2 : Sum (page 43067) 0 64 4127 := join (a:=0) (n:=32) (m:=32) (z:=21333) (w:=(-17206)) p43067x0_1 p43067x1_2
private theorem p43067x2_3 : Sum (page 43067) 64 32 (-21943) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43067x3_4 : Sum (page 43067) 96 17 38790 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43067x2_4 : Sum (page 43067) 64 49 16847 := join (a:=64) (n:=32) (m:=17) (z:=(-21943)) (w:=38790) p43067x2_3 p43067x3_4
private theorem p43067x0_4 : Sum (page 43067) 0 113 20974 := join (a:=0) (n:=64) (m:=49) (z:=4127) (w:=16847) p43067x0_2 p43067x2_4
private theorem r43067 : Mixed 43067 43068 := rect_one (certify (K:=200) (blocks:=113) (s:=27) (t:=20974) (by decide +kernel) s43067x0_2 p43067x0_4 (by decide +kernel))
private theorem g43067 : Mixed 43068 43093 := from_sparse (skip_interval (n:=25) (w:=0x4148080610058080a040480886080b80806040c8082640018081a04) (by decide +kernel))
private theorem s43093x0_1 : Sum (candidate 43093) 1 192 (-683) := checked (by decide +kernel)
private theorem s43093x1_2 : Sum (candidate 43093) 193 8 786 := checked (by decide +kernel)
private theorem s43093x0_2 : Sum (candidate 43093) 1 200 103 := join (a:=1) (n:=192) (m:=8) (z:=(-683)) (w:=786) s43093x0_1 s43093x1_2
private theorem p43093x0_1 : Sum (page 43093) 0 32 21381 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43093x1_2 : Sum (page 43093) 32 32 (-17265) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43093x0_2 : Sum (page 43093) 0 64 4116 := join (a:=0) (n:=32) (m:=32) (z:=21381) (w:=(-17265)) p43093x0_1 p43093x1_2
private theorem p43093x2_3 : Sum (page 43093) 64 32 (-21964) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43093x3_4 : Sum (page 43093) 96 17 38746 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43093x2_4 : Sum (page 43093) 64 49 16782 := join (a:=64) (n:=32) (m:=17) (z:=(-21964)) (w:=38746) p43093x2_3 p43093x3_4
private theorem p43093x0_4 : Sum (page 43093) 0 113 20898 := join (a:=0) (n:=64) (m:=49) (z:=4116) (w:=16782) p43093x0_2 p43093x2_4
private theorem r43093 : Mixed 43093 43094 := rect_one (certify (K:=200) (blocks:=113) (s:=103) (t:=20898) (by decide +kernel) s43093x0_2 p43093x0_4 (by decide +kernel))
private theorem g43093 : Mixed 43094 43103 := from_sparse (skip_interval (n:=9) (w:=0x2048100e02238200602) (by decide +kernel))
private theorem s43103x0_1 : Sum (candidate 43103) 1 192 (-594) := checked (by decide +kernel)
private theorem s43103x1_2 : Sum (candidate 43103) 193 8 778 := checked (by decide +kernel)
private theorem s43103x0_2 : Sum (candidate 43103) 1 200 184 := join (a:=1) (n:=192) (m:=8) (z:=(-594)) (w:=778) s43103x0_1 s43103x1_2
private theorem p43103x0_1 : Sum (page 43103) 0 32 21333 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43103x1_2 : Sum (page 43103) 32 32 (-17222) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43103x0_2 : Sum (page 43103) 0 64 4111 := join (a:=0) (n:=32) (m:=32) (z:=21333) (w:=(-17222)) p43103x0_1 p43103x1_2
private theorem p43103x2_3 : Sum (page 43103) 64 32 (-22016) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43103x3_4 : Sum (page 43103) 96 17 38722 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43103x2_4 : Sum (page 43103) 64 49 16706 := join (a:=64) (n:=32) (m:=17) (z:=(-22016)) (w:=38722) p43103x2_3 p43103x3_4
private theorem p43103x0_4 : Sum (page 43103) 0 113 20817 := join (a:=0) (n:=64) (m:=49) (z:=4111) (w:=16706) p43103x0_2 p43103x2_4
private theorem r43103 : Mixed 43103 43104 := rect_one (certify (K:=200) (blocks:=113) (s:=184) (t:=20817) (by decide +kernel) s43103x0_2 p43103x0_4 (by decide +kernel))
private theorem g43103 : Mixed 43104 43117 := from_sparse (skip_interval (n:=13) (w:=0x4028080608098081604018080a20) (by decide +kernel))
private theorem s43117x0_1 : Sum (candidate 43117) 1 192 (-604) := checked (by decide +kernel)
private theorem s43117x1_2 : Sum (candidate 43117) 193 8 758 := checked (by decide +kernel)
private theorem s43117x0_2 : Sum (candidate 43117) 1 200 154 := join (a:=1) (n:=192) (m:=8) (z:=(-604)) (w:=758) s43117x0_1 s43117x1_2
private theorem p43117x0_1 : Sum (page 43117) 0 32 21361 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43117x1_2 : Sum (page 43117) 32 32 (-17201) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43117x0_2 : Sum (page 43117) 0 64 4160 := join (a:=0) (n:=32) (m:=32) (z:=21361) (w:=(-17201)) p43117x0_1 p43117x1_2
private theorem p43117x2_3 : Sum (page 43117) 64 32 (-22042) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43117x3_4 : Sum (page 43117) 96 17 38729 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43117x2_4 : Sum (page 43117) 64 49 16687 := join (a:=64) (n:=32) (m:=17) (z:=(-22042)) (w:=38729) p43117x2_3 p43117x3_4
private theorem p43117x0_4 : Sum (page 43117) 0 113 20847 := join (a:=0) (n:=64) (m:=49) (z:=4160) (w:=16687) p43117x0_2 p43117x2_4
private theorem r43117 : Mixed 43117 43118 := rect_one (certify (K:=200) (blocks:=113) (s:=154) (t:=20847) (by decide +kernel) s43117x0_2 p43117x0_4 (by decide +kernel))
private theorem g43117 : Mixed 43118 43133 := from_sparse (skip_interval (n:=15) (w:=0x100602088200e02018103a02068403602) (by decide +kernel))
private theorem s43133x0_1 : Sum (candidate 43133) 1 192 (-739) := checked (by decide +kernel)
private theorem s43133x1_2 : Sum (candidate 43133) 193 8 768 := checked (by decide +kernel)
private theorem s43133x0_2 : Sum (candidate 43133) 1 200 29 := join (a:=1) (n:=192) (m:=8) (z:=(-739)) (w:=768) s43133x0_1 s43133x1_2
private theorem p43133x0_1 : Sum (page 43133) 0 32 21384 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43133x1_2 : Sum (page 43133) 32 32 (-17225) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43133x0_2 : Sum (page 43133) 0 64 4159 := join (a:=0) (n:=32) (m:=32) (z:=21384) (w:=(-17225)) p43133x0_1 p43133x1_2
private theorem p43133x2_3 : Sum (page 43133) 64 32 (-21975) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43133x3_4 : Sum (page 43133) 96 17 38788 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43133x2_4 : Sum (page 43133) 64 49 16813 := join (a:=64) (n:=32) (m:=17) (z:=(-21975)) (w:=38788) p43133x2_3 p43133x3_4
private theorem p43133x0_4 : Sum (page 43133) 0 113 20972 := join (a:=0) (n:=64) (m:=49) (z:=4159) (w:=16813) p43133x0_2 p43133x2_4
private theorem r43133 : Mixed 43133 43134 := rect_one (certify (K:=200) (blocks:=113) (s:=29) (t:=20972) (by decide +kernel) s43133x0_2 p43133x0_4 (by decide +kernel))
private theorem g43133 : Mixed 43134 43151 := from_sparse (skip_interval (n:=17) (w:=0x2018101a0202820060203811660204a000a02) (by decide +kernel))
private theorem s43151x0_1 : Sum (candidate 43151) 1 192 (-810) := checked (by decide +kernel)
private theorem s43151x1_2 : Sum (candidate 43151) 193 8 765 := checked (by decide +kernel)
private theorem s43151x0_2 : Sum (candidate 43151) 1 200 (-45) := join (a:=1) (n:=192) (m:=8) (z:=(-810)) (w:=765) s43151x0_1 s43151x1_2
private theorem p43151x0_1 : Sum (page 43151) 0 32 21271 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43151x1_2 : Sum (page 43151) 32 32 (-17110) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43151x0_2 : Sum (page 43151) 0 64 4161 := join (a:=0) (n:=32) (m:=32) (z:=21271) (w:=(-17110)) p43151x0_1 p43151x1_2
private theorem p43151x2_3 : Sum (page 43151) 64 32 (-21866) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43151x3_4 : Sum (page 43151) 96 17 38751 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43151x2_4 : Sum (page 43151) 64 49 16885 := join (a:=64) (n:=32) (m:=17) (z:=(-21866)) (w:=38751) p43151x2_3 p43151x3_4
private theorem p43151x0_4 : Sum (page 43151) 0 113 21046 := join (a:=0) (n:=64) (m:=49) (z:=4161) (w:=16885) p43151x0_2 p43151x2_4
private theorem r43151 : Mixed 43151 43152 := rect_one (certify (K:=200) (blocks:=113) (s:=(-45)) (t:=21046) (by decide +kernel) s43151x0_2 p43151x0_4 (by decide +kernel))
private theorem g43151 : Mixed 43152 43159 := from_sparse (skip_interval (n:=7) (w:=0x8ce04048081610) (by decide +kernel))
private theorem s43159x0_1 : Sum (candidate 43159) 1 192 (-825) := checked (by decide +kernel)
private theorem s43159x1_2 : Sum (candidate 43159) 193 8 778 := checked (by decide +kernel)
private theorem s43159x0_2 : Sum (candidate 43159) 1 200 (-47) := join (a:=1) (n:=192) (m:=8) (z:=(-825)) (w:=778) s43159x0_1 s43159x1_2
private theorem p43159x0_1 : Sum (page 43159) 0 32 21350 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43159x1_2 : Sum (page 43159) 32 32 (-17161) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43159x0_2 : Sum (page 43159) 0 64 4189 := join (a:=0) (n:=32) (m:=32) (z:=21350) (w:=(-17161)) p43159x0_1 p43159x1_2
private theorem p43159x2_3 : Sum (page 43159) 64 32 (-21892) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43159x3_4 : Sum (page 43159) 96 17 38751 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43159x2_4 : Sum (page 43159) 64 49 16859 := join (a:=64) (n:=32) (m:=17) (z:=(-21892)) (w:=38751) p43159x2_3 p43159x3_4
private theorem p43159x0_4 : Sum (page 43159) 0 113 21048 := join (a:=0) (n:=64) (m:=49) (z:=4189) (w:=16859) p43159x0_2 p43159x2_4
private theorem r43159 : Mixed 43159 43160 := rect_one (certify (K:=200) (blocks:=113) (s:=(-47)) (t:=21048) (by decide +kernel) s43159x0_2 p43159x0_4 (by decide +kernel))
private theorem g43159 : Mixed 43160 43177 := from_sparse (skip_interval (n:=17) (w:=0x80c808a2040b8086220018080a04088080608) (by decide +kernel))
private theorem s43177x0_1 : Sum (candidate 43177) 1 192 (-774) := checked (by decide +kernel)
private theorem s43177x1_2 : Sum (candidate 43177) 193 8 765 := checked (by decide +kernel)
private theorem s43177x0_2 : Sum (candidate 43177) 1 200 (-9) := join (a:=1) (n:=192) (m:=8) (z:=(-774)) (w:=765) s43177x0_1 s43177x1_2
private theorem p43177x0_1 : Sum (page 43177) 0 32 21346 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43177x1_2 : Sum (page 43177) 32 32 (-17197) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43177x0_2 : Sum (page 43177) 0 64 4149 := join (a:=0) (n:=32) (m:=32) (z:=21346) (w:=(-17197)) p43177x0_1 p43177x1_2
private theorem p43177x2_3 : Sum (page 43177) 64 32 (-21871) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43177x3_4 : Sum (page 43177) 96 17 38732 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43177x2_4 : Sum (page 43177) 64 49 16861 := join (a:=64) (n:=32) (m:=17) (z:=(-21871)) (w:=38732) p43177x2_3 p43177x3_4
private theorem p43177x0_4 : Sum (page 43177) 0 113 21010 := join (a:=0) (n:=64) (m:=49) (z:=4149) (w:=16861) p43177x0_2 p43177x2_4
private theorem r43177 : Mixed 43177 43178 := rect_one (certify (K:=200) (blocks:=113) (s:=(-9)) (t:=21010) (by decide +kernel) s43177x0_2 p43177x0_4 (by decide +kernel))
private theorem g43177 : Mixed 43178 43189 := from_sparse (skip_interval (n:=11) (w:=0x102602018400e020e8100602) (by decide +kernel))
private theorem s43189x0_1 : Sum (candidate 43189) 1 192 (-733) := checked (by decide +kernel)
private theorem s43189x1_2 : Sum (candidate 43189) 193 8 783 := checked (by decide +kernel)
private theorem s43189x0_2 : Sum (candidate 43189) 1 200 50 := join (a:=1) (n:=192) (m:=8) (z:=(-733)) (w:=783) s43189x0_1 s43189x1_2
private theorem p43189x0_1 : Sum (page 43189) 0 32 21277 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43189x1_2 : Sum (page 43189) 32 32 (-17179) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43189x0_2 : Sum (page 43189) 0 64 4098 := join (a:=0) (n:=32) (m:=32) (z:=21277) (w:=(-17179)) p43189x0_1 p43189x1_2
private theorem p43189x2_3 : Sum (page 43189) 64 32 (-21902) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43189x3_4 : Sum (page 43189) 96 17 38755 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43189x2_4 : Sum (page 43189) 64 49 16853 := join (a:=64) (n:=32) (m:=17) (z:=(-21902)) (w:=38755) p43189x2_3 p43189x3_4
private theorem p43189x0_4 : Sum (page 43189) 0 113 20951 := join (a:=0) (n:=64) (m:=49) (z:=4098) (w:=16853) p43189x0_2 p43189x2_4
private theorem r43189 : Mixed 43189 43190 := rect_one (certify (K:=200) (blocks:=113) (s:=50) (t:=20951) (by decide +kernel) s43189x0_2 p43189x0_4 (by decide +kernel))
private theorem g43189 : Mixed 43190 43201 := from_sparse (skip_interval (n:=11) (w:=0x1001a02018100a02178201202) (by decide +kernel))
private theorem s43201x0_1 : Sum (candidate 43201) 1 192 (-694) := checked (by decide +kernel)
private theorem s43201x1_2 : Sum (candidate 43201) 193 8 780 := checked (by decide +kernel)
private theorem s43201x0_2 : Sum (candidate 43201) 1 200 86 := join (a:=1) (n:=192) (m:=8) (z:=(-694)) (w:=780) s43201x0_1 s43201x1_2
private theorem p43201x0_1 : Sum (page 43201) 0 32 21350 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43201x1_2 : Sum (page 43201) 32 32 (-17256) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43201x0_2 : Sum (page 43201) 0 64 4094 := join (a:=0) (n:=32) (m:=32) (z:=21350) (w:=(-17256)) p43201x0_1 p43201x1_2
private theorem p43201x2_3 : Sum (page 43201) 64 32 (-21914) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43201x3_4 : Sum (page 43201) 96 17 38735 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43201x2_4 : Sum (page 43201) 64 49 16821 := join (a:=64) (n:=32) (m:=17) (z:=(-21914)) (w:=38735) p43201x2_3 p43201x3_4
private theorem p43201x0_4 : Sum (page 43201) 0 113 20915 := join (a:=0) (n:=64) (m:=49) (z:=4094) (w:=16821) p43201x0_2 p43201x2_4
private theorem r43201 : Mixed 43201 43202 := rect_one (certify (K:=200) (blocks:=113) (s:=86) (t:=20915) (by decide +kernel) s43201x0_2 p43201x0_4 (by decide +kernel))
private theorem g43201 : Mixed 43202 43207 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s43207x0_1 : Sum (candidate 43207) 1 192 (-681) := checked (by decide +kernel)
private theorem s43207x1_2 : Sum (candidate 43207) 193 8 779 := checked (by decide +kernel)
private theorem s43207x0_2 : Sum (candidate 43207) 1 200 98 := join (a:=1) (n:=192) (m:=8) (z:=(-681)) (w:=779) s43207x0_1 s43207x1_2
private theorem p43207x0_1 : Sum (page 43207) 0 32 21335 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43207x1_2 : Sum (page 43207) 32 32 (-17229) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43207x0_2 : Sum (page 43207) 0 64 4106 := join (a:=0) (n:=32) (m:=32) (z:=21335) (w:=(-17229)) p43207x0_1 p43207x1_2
private theorem p43207x2_3 : Sum (page 43207) 64 32 (-21928) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43207x3_4 : Sum (page 43207) 96 17 38725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43207x2_4 : Sum (page 43207) 64 49 16797 := join (a:=64) (n:=32) (m:=17) (z:=(-21928)) (w:=38725) p43207x2_3 p43207x3_4
private theorem p43207x0_4 : Sum (page 43207) 0 113 20903 := join (a:=0) (n:=64) (m:=49) (z:=4106) (w:=16797) p43207x0_2 p43207x2_4
private theorem r43207 : Mixed 43207 43208 := rect_one (certify (K:=200) (blocks:=113) (s:=98) (t:=20903) (by decide +kernel) s43207x0_2 p43207x0_4 (by decide +kernel))
private theorem g43207 : Mixed 43208 43223 := from_sparse (skip_interval (n:=15) (w:=0x80604058082e10018089e04038081208) (by decide +kernel))
private theorem s43223x0_1 : Sum (candidate 43223) 1 192 (-719) := checked (by decide +kernel)
private theorem s43223x1_2 : Sum (candidate 43223) 193 7 682 := checked (by decide +kernel)
private theorem s43223x0_2 : Sum (candidate 43223) 1 199 (-37) := join (a:=1) (n:=192) (m:=7) (z:=(-719)) (w:=682) s43223x0_1 s43223x1_2
private theorem p43223x0_1 : Sum (page 43223) 0 32 21273 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43223x1_2 : Sum (page 43223) 32 32 (-17109) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43223x0_2 : Sum (page 43223) 0 64 4164 := join (a:=0) (n:=32) (m:=32) (z:=21273) (w:=(-17109)) p43223x0_1 p43223x1_2
private theorem p43223x2_3 : Sum (page 43223) 64 32 (-21895) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43223x3_4 : Sum (page 43223) 96 17 38664 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43223x2_4 : Sum (page 43223) 64 49 16769 := join (a:=64) (n:=32) (m:=17) (z:=(-21895)) (w:=38664) p43223x2_3 p43223x3_4
private theorem p43223x0_4 : Sum (page 43223) 0 113 20933 := join (a:=0) (n:=64) (m:=49) (z:=4164) (w:=16769) p43223x0_2 p43223x2_4
private theorem r43223 : Mixed 43223 43224 := rect_one (certify (K:=199) (blocks:=113) (s:=(-37)) (t:=20933) (by decide +kernel) s43223x0_2 p43223x0_4 (by decide +kernel))
private theorem g43223 : Mixed 43224 43237 := from_sparse (skip_interval (n:=13) (w:=0x40280806200880916040d8083208) (by decide +kernel))
private theorem s43237x0_1 : Sum (candidate 43237) 1 192 (-624) := checked (by decide +kernel)
private theorem s43237x1_2 : Sum (candidate 43237) 193 7 689 := checked (by decide +kernel)
private theorem s43237x0_2 : Sum (candidate 43237) 1 199 65 := join (a:=1) (n:=192) (m:=7) (z:=(-624)) (w:=689) s43237x0_1 s43237x1_2
private theorem p43237x0_1 : Sum (page 43237) 0 32 21301 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43237x1_2 : Sum (page 43237) 32 32 (-17210) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43237x0_2 : Sum (page 43237) 0 64 4091 := join (a:=0) (n:=32) (m:=32) (z:=21301) (w:=(-17210)) p43237x0_1 p43237x1_2
private theorem p43237x2_3 : Sum (page 43237) 64 32 (-21922) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43237x3_4 : Sum (page 43237) 96 17 38662 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43237x2_4 : Sum (page 43237) 64 49 16740 := join (a:=64) (n:=32) (m:=17) (z:=(-21922)) (w:=38662) p43237x2_3 p43237x3_4
private theorem p43237x0_4 : Sum (page 43237) 0 113 20831 := join (a:=0) (n:=64) (m:=49) (z:=4091) (w:=16740) p43237x0_2 p43237x2_4
private theorem r43237 : Mixed 43237 43238 := rect_one (certify (K:=199) (blocks:=113) (s:=65) (t:=20831) (by decide +kernel) s43237x0_2 p43237x0_4 (by decide +kernel))
private theorem g43237 : Mixed 43238 43261 := from_sparse (skip_interval (n:=23) (w:=0x116a02018200a020381006021e840760204810a602058200602) (by decide +kernel))
private theorem s43261x0_1 : Sum (candidate 43261) 1 192 (-562) := checked (by decide +kernel)
private theorem s43261x1_2 : Sum (candidate 43261) 193 7 698 := checked (by decide +kernel)
private theorem s43261x0_2 : Sum (candidate 43261) 1 199 136 := join (a:=1) (n:=192) (m:=7) (z:=(-562)) (w:=698) s43261x0_1 s43261x1_2
private theorem p43261x0_1 : Sum (page 43261) 0 32 21290 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43261x1_2 : Sum (page 43261) 32 32 (-17174) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43261x0_2 : Sum (page 43261) 0 64 4116 := join (a:=0) (n:=32) (m:=32) (z:=21290) (w:=(-17174)) p43261x0_1 p43261x1_2
private theorem p43261x2_3 : Sum (page 43261) 64 32 (-21969) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43261x3_4 : Sum (page 43261) 96 17 38613 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43261x2_4 : Sum (page 43261) 64 49 16644 := join (a:=64) (n:=32) (m:=17) (z:=(-21969)) (w:=38613) p43261x2_3 p43261x3_4
private theorem p43261x0_4 : Sum (page 43261) 0 113 20760 := join (a:=0) (n:=64) (m:=49) (z:=4116) (w:=16644) p43261x0_2 p43261x2_4
private theorem r43261 : Mixed 43261 43262 := rect_one (certify (K:=199) (blocks:=113) (s:=136) (t:=20760) (by decide +kernel) s43261x0_2 p43261x0_4 (by decide +kernel))
private theorem g43261 : Mixed 43262 43271 := from_sparse (skip_interval (n:=9) (w:=0x201810620202aa41202) (by decide +kernel))
private theorem s43271x0_1 : Sum (candidate 43271) 1 192 (-572) := checked (by decide +kernel)
private theorem s43271x1_2 : Sum (candidate 43271) 193 7 696 := checked (by decide +kernel)
private theorem s43271x0_2 : Sum (candidate 43271) 1 199 124 := join (a:=1) (n:=192) (m:=7) (z:=(-572)) (w:=696) s43271x0_1 s43271x1_2
private theorem p43271x0_1 : Sum (page 43271) 0 32 21232 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43271x1_2 : Sum (page 43271) 32 32 (-17100) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43271x0_2 : Sum (page 43271) 0 64 4132 := join (a:=0) (n:=32) (m:=32) (z:=21232) (w:=(-17100)) p43271x0_1 p43271x1_2
private theorem p43271x2_3 : Sum (page 43271) 64 32 (-21948) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43271x3_4 : Sum (page 43271) 96 17 38588 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43271x2_4 : Sum (page 43271) 64 49 16640 := join (a:=64) (n:=32) (m:=17) (z:=(-21948)) (w:=38588) p43271x2_3 p43271x3_4
private theorem p43271x0_4 : Sum (page 43271) 0 113 20772 := join (a:=0) (n:=64) (m:=49) (z:=4132) (w:=16640) p43271x0_2 p43271x2_4
private theorem r43271 : Mixed 43271 43272 := rect_one (certify (K:=199) (blocks:=113) (s:=124) (t:=20772) (by decide +kernel) s43271x0_2 p43271x0_4 (by decide +kernel))
private theorem g43271 : Mixed 43272 43283 := from_sparse (skip_interval (n:=11) (w:=0x83610388081a0401808da08) (by decide +kernel))
private theorem s43283x0_1 : Sum (candidate 43283) 1 192 (-660) := checked (by decide +kernel)
private theorem s43283x1_2 : Sum (candidate 43283) 193 7 670 := checked (by decide +kernel)
private theorem s43283x0_2 : Sum (candidate 43283) 1 199 10 := join (a:=1) (n:=192) (m:=7) (z:=(-660)) (w:=670) s43283x0_1 s43283x1_2
private theorem p43283x0_1 : Sum (page 43283) 0 32 21282 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43283x1_2 : Sum (page 43283) 32 32 (-17125) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43283x0_2 : Sum (page 43283) 0 64 4157 := join (a:=0) (n:=32) (m:=32) (z:=21282) (w:=(-17125)) p43283x0_1 p43283x1_2
private theorem p43283x2_3 : Sum (page 43283) 64 32 (-21843) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43283x3_4 : Sum (page 43283) 96 17 38572 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43283x2_4 : Sum (page 43283) 64 49 16729 := join (a:=64) (n:=32) (m:=17) (z:=(-21843)) (w:=38572) p43283x2_3 p43283x3_4
private theorem p43283x0_4 : Sum (page 43283) 0 113 20886 := join (a:=0) (n:=64) (m:=49) (z:=4157) (w:=16729) p43283x0_2 p43283x2_4
private theorem r43283 : Mixed 43283 43284 := rect_one (certify (K:=199) (blocks:=113) (s:=10) (t:=20886) (by decide +kernel) s43283x0_2 p43283x0_4 (by decide +kernel))
private theorem g43283 : Mixed 43284 43291 := from_sparse (skip_interval (n:=7) (w:=0x89208018080a04) (by decide +kernel))
private theorem s43291x0_1 : Sum (candidate 43291) 1 192 (-660) := checked (by decide +kernel)
private theorem s43291x1_2 : Sum (candidate 43291) 193 7 677 := checked (by decide +kernel)
private theorem s43291x0_2 : Sum (candidate 43291) 1 199 17 := join (a:=1) (n:=192) (m:=7) (z:=(-660)) (w:=677) s43291x0_1 s43291x1_2
private theorem p43291x0_1 : Sum (page 43291) 0 32 21210 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43291x1_2 : Sum (page 43291) 32 32 (-17072) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43291x0_2 : Sum (page 43291) 0 64 4138 := join (a:=0) (n:=32) (m:=32) (z:=21210) (w:=(-17072)) p43291x0_1 p43291x1_2
private theorem p43291x2_3 : Sum (page 43291) 64 32 (-21814) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43291x3_4 : Sum (page 43291) 96 17 38555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43291x2_4 : Sum (page 43291) 64 49 16741 := join (a:=64) (n:=32) (m:=17) (z:=(-21814)) (w:=38555) p43291x2_3 p43291x3_4
private theorem p43291x0_4 : Sum (page 43291) 0 113 20879 := join (a:=0) (n:=64) (m:=49) (z:=4138) (w:=16741) p43291x0_2 p43291x2_4
private theorem r43291 : Mixed 43291 43292 := rect_one (certify (K:=199) (blocks:=113) (s:=17) (t:=20879) (by decide +kernel) s43291x0_2 p43291x0_4 (by decide +kernel))
private theorem g43291 : Mixed 43292 43313 := from_sparse (skip_interval (n:=21) (w:=0x10018080e04058080608068082604048083a20028080604) (by decide +kernel))
private theorem s43313x0_1 : Sum (candidate 43313) 1 192 (-665) := checked (by decide +kernel)
private theorem s43313x1_2 : Sum (candidate 43313) 193 7 671 := checked (by decide +kernel)
private theorem s43313x0_2 : Sum (candidate 43313) 1 199 6 := join (a:=1) (n:=192) (m:=7) (z:=(-665)) (w:=671) s43313x0_1 s43313x1_2
private theorem p43313x0_1 : Sum (page 43313) 0 32 21273 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43313x1_2 : Sum (page 43313) 32 32 (-17153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43313x0_2 : Sum (page 43313) 0 64 4120 := join (a:=0) (n:=32) (m:=32) (z:=21273) (w:=(-17153)) p43313x0_1 p43313x1_2
private theorem p43313x2_3 : Sum (page 43313) 64 32 (-21785) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43313x3_4 : Sum (page 43313) 96 17 38555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43313x2_4 : Sum (page 43313) 64 49 16770 := join (a:=64) (n:=32) (m:=17) (z:=(-21785)) (w:=38555) p43313x2_3 p43313x3_4
private theorem p43313x0_4 : Sum (page 43313) 0 113 20890 := join (a:=0) (n:=64) (m:=49) (z:=4120) (w:=16770) p43313x0_2 p43313x2_4
private theorem r43313 : Mixed 43313 43314 := rect_one (certify (K:=199) (blocks:=113) (s:=6) (t:=20890) (by decide +kernel) s43313x0_2 p43313x0_4 (by decide +kernel))
private theorem g43313 : Mixed 43314 43319 := from_sparse (skip_interval (n:=5) (w:=0x2048100a02) (by decide +kernel))
private theorem s43319x0_1 : Sum (candidate 43319) 1 192 (-658) := checked (by decide +kernel)
private theorem s43319x1_2 : Sum (candidate 43319) 193 7 669 := checked (by decide +kernel)
private theorem s43319x0_2 : Sum (candidate 43319) 1 199 11 := join (a:=1) (n:=192) (m:=7) (z:=(-658)) (w:=669) s43319x0_1 s43319x1_2
private theorem p43319x0_1 : Sum (page 43319) 0 32 21221 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43319x1_2 : Sum (page 43319) 32 32 (-17114) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43319x0_2 : Sum (page 43319) 0 64 4107 := join (a:=0) (n:=32) (m:=32) (z:=21221) (w:=(-17114)) p43319x0_1 p43319x1_2
private theorem p43319x2_3 : Sum (page 43319) 64 32 (-21776) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43319x3_4 : Sum (page 43319) 96 17 38554 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43319x2_4 : Sum (page 43319) 64 49 16778 := join (a:=64) (n:=32) (m:=17) (z:=(-21776)) (w:=38554) p43319x2_3 p43319x3_4
private theorem p43319x0_4 : Sum (page 43319) 0 113 20885 := join (a:=0) (n:=64) (m:=49) (z:=4107) (w:=16778) p43319x0_2 p43319x2_4
private theorem r43319 : Mixed 43319 43320 := rect_one (certify (K:=199) (blocks:=113) (s:=11) (t:=20885) (by decide +kernel) s43319x0_2 p43319x0_4 (by decide +kernel))
private theorem g43319 : Mixed 43320 43321 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s43321x0_1 : Sum (candidate 43321) 1 192 (-675) := checked (by decide +kernel)
private theorem s43321x1_2 : Sum (candidate 43321) 193 7 669 := checked (by decide +kernel)
private theorem s43321x0_2 : Sum (candidate 43321) 1 199 (-6) := join (a:=1) (n:=192) (m:=7) (z:=(-675)) (w:=669) s43321x0_1 s43321x1_2
private theorem p43321x0_1 : Sum (page 43321) 0 32 21245 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43321x1_2 : Sum (page 43321) 32 32 (-17127) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43321x0_2 : Sum (page 43321) 0 64 4118 := join (a:=0) (n:=32) (m:=32) (z:=21245) (w:=(-17127)) p43321x0_1 p43321x1_2
private theorem p43321x2_3 : Sum (page 43321) 64 32 (-21782) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43321x3_4 : Sum (page 43321) 96 17 38566 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43321x2_4 : Sum (page 43321) 64 49 16784 := join (a:=64) (n:=32) (m:=17) (z:=(-21782)) (w:=38566) p43321x2_3 p43321x3_4
private theorem p43321x0_4 : Sum (page 43321) 0 113 20902 := join (a:=0) (n:=64) (m:=49) (z:=4118) (w:=16784) p43321x0_2 p43321x2_4
private theorem r43321 : Mixed 43321 43322 := rect_one (certify (K:=199) (blocks:=113) (s:=(-6)) (t:=20902) (by decide +kernel) s43321x0_2 p43321x0_4 (by decide +kernel))
private theorem g43321 : Mixed 43322 43331 := from_sparse (skip_interval (n:=9) (w:=0x2019004a020c8100602) (by decide +kernel))
private theorem s43331x0_1 : Sum (candidate 43331) 1 192 (-700) := checked (by decide +kernel)
private theorem s43331x1_2 : Sum (candidate 43331) 193 7 663 := checked (by decide +kernel)
private theorem s43331x0_2 : Sum (candidate 43331) 1 199 (-37) := join (a:=1) (n:=192) (m:=7) (z:=(-700)) (w:=663) s43331x0_1 s43331x1_2
private theorem p43331x0_1 : Sum (page 43331) 0 32 21258 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43331x1_2 : Sum (page 43331) 32 32 (-17133) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43331x0_2 : Sum (page 43331) 0 64 4125 := join (a:=0) (n:=32) (m:=32) (z:=21258) (w:=(-17133)) p43331x0_1 p43331x1_2
private theorem p43331x2_3 : Sum (page 43331) 64 32 (-21766) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43331x3_4 : Sum (page 43331) 96 17 38574 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43331x2_4 : Sum (page 43331) 64 49 16808 := join (a:=64) (n:=32) (m:=17) (z:=(-21766)) (w:=38574) p43331x2_3 p43331x3_4
private theorem p43331x0_4 : Sum (page 43331) 0 113 20933 := join (a:=0) (n:=64) (m:=49) (z:=4125) (w:=16808) p43331x0_2 p43331x2_4
private theorem r43331 : Mixed 43331 43332 := rect_one (certify (K:=199) (blocks:=113) (s:=(-37)) (t:=20933) (by decide +kernel) s43331x0_2 p43331x0_4 (by decide +kernel))
private theorem g43331 : Mixed 43332 43391 := from_sparse (skip_interval (n:=59) (w:=0x83604158080a08018081a040380806103e8081604048083e08088080604338090620018097e04028081208038088604018080a102c8080604098080e08288082204) (by decide +kernel))
private theorem s43391x0_1 : Sum (candidate 43391) 1 192 (-575) := checked (by decide +kernel)
private theorem s43391x1_2 : Sum (candidate 43391) 193 7 669 := checked (by decide +kernel)
private theorem s43391x0_2 : Sum (candidate 43391) 1 199 94 := join (a:=1) (n:=192) (m:=7) (z:=(-575)) (w:=669) s43391x0_1 s43391x1_2
private theorem p43391x0_1 : Sum (page 43391) 0 32 21184 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43391x1_2 : Sum (page 43391) 32 32 (-17080) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43391x0_2 : Sum (page 43391) 0 64 4104 := join (a:=0) (n:=32) (m:=32) (z:=21184) (w:=(-17080)) p43391x0_1 p43391x1_2
private theorem p43391x2_3 : Sum (page 43391) 64 32 (-21861) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43391x3_4 : Sum (page 43391) 96 17 38559 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43391x2_4 : Sum (page 43391) 64 49 16698 := join (a:=64) (n:=32) (m:=17) (z:=(-21861)) (w:=38559) p43391x2_3 p43391x3_4
private theorem p43391x0_4 : Sum (page 43391) 0 113 20802 := join (a:=0) (n:=64) (m:=49) (z:=4104) (w:=16698) p43391x0_2 p43391x2_4
private theorem r43391 : Mixed 43391 43392 := rect_one (certify (K:=199) (blocks:=113) (s:=94) (t:=20802) (by decide +kernel) s43391x0_2 p43391x0_4 (by decide +kernel))
private theorem g43391 : Mixed 43392 43397 := from_sparse (skip_interval (n:=5) (w:=0x4018080e80) (by decide +kernel))
private theorem s43397x0_1 : Sum (candidate 43397) 1 192 (-622) := checked (by decide +kernel)
private theorem s43397x1_2 : Sum (candidate 43397) 193 7 659 := checked (by decide +kernel)
private theorem s43397x0_2 : Sum (candidate 43397) 1 199 37 := join (a:=1) (n:=192) (m:=7) (z:=(-622)) (w:=659) s43397x0_1 s43397x1_2
private theorem p43397x0_1 : Sum (page 43397) 0 32 21205 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43397x1_2 : Sum (page 43397) 32 32 (-17066) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43397x0_2 : Sum (page 43397) 0 64 4139 := join (a:=0) (n:=32) (m:=32) (z:=21205) (w:=(-17066)) p43397x0_1 p43397x1_2
private theorem p43397x2_3 : Sum (page 43397) 64 32 (-21844) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43397x3_4 : Sum (page 43397) 96 17 38564 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43397x2_4 : Sum (page 43397) 64 49 16720 := join (a:=64) (n:=32) (m:=17) (z:=(-21844)) (w:=38564) p43397x2_3 p43397x3_4
private theorem p43397x0_4 : Sum (page 43397) 0 113 20859 := join (a:=0) (n:=64) (m:=49) (z:=4139) (w:=16720) p43397x0_2 p43397x2_4
private theorem r43397 : Mixed 43397 43398 := rect_one (certify (K:=199) (blocks:=113) (s:=37) (t:=20859) (by decide +kernel) s43397x0_2 p43397x0_4 (by decide +kernel))
private theorem g43397 : Mixed 43398 43399 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s43399x0_1 : Sum (candidate 43399) 1 192 (-597) := checked (by decide +kernel)
private theorem s43399x1_2 : Sum (candidate 43399) 193 7 669 := checked (by decide +kernel)
private theorem s43399x0_2 : Sum (candidate 43399) 1 199 72 := join (a:=1) (n:=192) (m:=7) (z:=(-597)) (w:=669) s43399x0_1 s43399x1_2
private theorem p43399x0_1 : Sum (page 43399) 0 32 21203 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43399x1_2 : Sum (page 43399) 32 32 (-17099) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43399x0_2 : Sum (page 43399) 0 64 4104 := join (a:=0) (n:=32) (m:=32) (z:=21203) (w:=(-17099)) p43399x0_1 p43399x1_2
private theorem p43399x2_3 : Sum (page 43399) 64 32 (-21853) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43399x3_4 : Sum (page 43399) 96 17 38573 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43399x2_4 : Sum (page 43399) 64 49 16720 := join (a:=64) (n:=32) (m:=17) (z:=(-21853)) (w:=38573) p43399x2_3 p43399x3_4
private theorem p43399x0_4 : Sum (page 43399) 0 113 20824 := join (a:=0) (n:=64) (m:=49) (z:=4104) (w:=16720) p43399x0_2 p43399x2_4
private theorem r43399 : Mixed 43399 43400 := rect_one (certify (K:=199) (blocks:=113) (s:=72) (t:=20824) (by decide +kernel) s43399x0_2 p43399x0_4 (by decide +kernel))
private theorem g43399 : Mixed 43400 43403 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s43403x0_1 : Sum (candidate 43403) 1 192 (-577) := checked (by decide +kernel)
private theorem s43403x1_2 : Sum (candidate 43403) 193 7 665 := checked (by decide +kernel)
private theorem s43403x0_2 : Sum (candidate 43403) 1 199 88 := join (a:=1) (n:=192) (m:=7) (z:=(-577)) (w:=665) s43403x0_1 s43403x1_2
private theorem p43403x0_1 : Sum (page 43403) 0 32 21215 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43403x1_2 : Sum (page 43403) 32 32 (-17131) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43403x0_2 : Sum (page 43403) 0 64 4084 := join (a:=0) (n:=32) (m:=32) (z:=21215) (w:=(-17131)) p43403x0_1 p43403x1_2
private theorem p43403x2_3 : Sum (page 43403) 64 32 (-21845) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43403x3_4 : Sum (page 43403) 96 17 38569 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43403x2_4 : Sum (page 43403) 64 49 16724 := join (a:=64) (n:=32) (m:=17) (z:=(-21845)) (w:=38569) p43403x2_3 p43403x3_4
private theorem p43403x0_4 : Sum (page 43403) 0 113 20808 := join (a:=0) (n:=64) (m:=49) (z:=4084) (w:=16724) p43403x0_2 p43403x2_4
private theorem r43403 : Mixed 43403 43404 := rect_one (certify (K:=199) (blocks:=113) (s:=88) (t:=20808) (by decide +kernel) s43403x0_2 p43403x0_4 (by decide +kernel))
private theorem g43403 : Mixed 43404 43411 := from_sparse (skip_interval (n:=7) (w:=0x8a610048080a04) (by decide +kernel))
private theorem h0_1 : Mixed 42839 42840 := r42839
private theorem h1_2 : Mixed 42840 42841 := g42839
private theorem h2_3 : Mixed 42841 42842 := r42841
private theorem h1_3 : Mixed 42840 42842 := mixed_join (b:=42841) h1_2 h2_3
private theorem h0_3 : Mixed 42839 42842 := mixed_join (b:=42840) h0_1 h1_3
private theorem h3_4 : Mixed 42842 42853 := g42841
private theorem h4_5 : Mixed 42853 42854 := r42853
private theorem h5_6 : Mixed 42854 42859 := g42853
private theorem h4_6 : Mixed 42853 42859 := mixed_join (b:=42854) h4_5 h5_6
private theorem h3_6 : Mixed 42842 42859 := mixed_join (b:=42853) h3_4 h4_6
private theorem h0_6 : Mixed 42839 42859 := mixed_join (b:=42842) h0_3 h3_6
private theorem h6_7 : Mixed 42859 42860 := r42859
private theorem h7_8 : Mixed 42860 42863 := g42859
private theorem h8_9 : Mixed 42863 42864 := r42863
private theorem h7_9 : Mixed 42860 42864 := mixed_join (b:=42863) h7_8 h8_9
private theorem h6_9 : Mixed 42859 42864 := mixed_join (b:=42860) h6_7 h7_9
private theorem h9_10 : Mixed 42864 42899 := g42863
private theorem h10_11 : Mixed 42899 42900 := r42899
private theorem h11_12 : Mixed 42900 42901 := g42899
private theorem h10_12 : Mixed 42899 42901 := mixed_join (b:=42900) h10_11 h11_12
private theorem h9_12 : Mixed 42864 42901 := mixed_join (b:=42899) h9_10 h10_12
private theorem h6_12 : Mixed 42859 42901 := mixed_join (b:=42864) h6_9 h9_12
private theorem h0_12 : Mixed 42839 42901 := mixed_join (b:=42859) h0_6 h6_12
private theorem h12_13 : Mixed 42901 42902 := r42901
private theorem h13_14 : Mixed 42902 42923 := g42901
private theorem h14_15 : Mixed 42923 42924 := r42923
private theorem h13_15 : Mixed 42902 42924 := mixed_join (b:=42923) h13_14 h14_15
private theorem h12_15 : Mixed 42901 42924 := mixed_join (b:=42902) h12_13 h13_15
private theorem h15_16 : Mixed 42924 42929 := g42923
private theorem h16_17 : Mixed 42929 42930 := r42929
private theorem h17_18 : Mixed 42930 42937 := g42929
private theorem h16_18 : Mixed 42929 42937 := mixed_join (b:=42930) h16_17 h17_18
private theorem h15_18 : Mixed 42924 42937 := mixed_join (b:=42929) h15_16 h16_18
private theorem h12_18 : Mixed 42901 42937 := mixed_join (b:=42924) h12_15 h15_18
private theorem h18_19 : Mixed 42937 42938 := r42937
private theorem h19_20 : Mixed 42938 42943 := g42937
private theorem h20_21 : Mixed 42943 42944 := r42943
private theorem h19_21 : Mixed 42938 42944 := mixed_join (b:=42943) h19_20 h20_21
private theorem h18_21 : Mixed 42937 42944 := mixed_join (b:=42938) h18_19 h19_21
private theorem h21_22 : Mixed 42944 42953 := g42943
private theorem h22_23 : Mixed 42953 42954 := r42953
private theorem h23_24 : Mixed 42954 42961 := g42953
private theorem h22_24 : Mixed 42953 42961 := mixed_join (b:=42954) h22_23 h23_24
private theorem h21_24 : Mixed 42944 42961 := mixed_join (b:=42953) h21_22 h22_24
private theorem h18_24 : Mixed 42937 42961 := mixed_join (b:=42944) h18_21 h21_24
private theorem h12_24 : Mixed 42901 42961 := mixed_join (b:=42937) h12_18 h18_24
private theorem h0_24 : Mixed 42839 42961 := mixed_join (b:=42901) h0_12 h12_24
private theorem h24_25 : Mixed 42961 42962 := r42961
private theorem h25_26 : Mixed 42962 42967 := g42961
private theorem h26_27 : Mixed 42967 42968 := r42967
private theorem h25_27 : Mixed 42962 42968 := mixed_join (b:=42967) h25_26 h26_27
private theorem h24_27 : Mixed 42961 42968 := mixed_join (b:=42962) h24_25 h25_27
private theorem h27_28 : Mixed 42968 42979 := g42967
private theorem h28_29 : Mixed 42979 42980 := r42979
private theorem h29_30 : Mixed 42980 42989 := g42979
private theorem h28_30 : Mixed 42979 42989 := mixed_join (b:=42980) h28_29 h29_30
private theorem h27_30 : Mixed 42968 42989 := mixed_join (b:=42979) h27_28 h28_30
private theorem h24_30 : Mixed 42961 42989 := mixed_join (b:=42968) h24_27 h27_30
private theorem h30_31 : Mixed 42989 42990 := r42989
private theorem h31_32 : Mixed 42990 43003 := g42989
private theorem h32_33 : Mixed 43003 43004 := r43003
private theorem h31_33 : Mixed 42990 43004 := mixed_join (b:=43003) h31_32 h32_33
private theorem h30_33 : Mixed 42989 43004 := mixed_join (b:=42990) h30_31 h31_33
private theorem h33_34 : Mixed 43004 43013 := g43003
private theorem h34_35 : Mixed 43013 43014 := r43013
private theorem h35_36 : Mixed 43014 43019 := g43013
private theorem h34_36 : Mixed 43013 43019 := mixed_join (b:=43014) h34_35 h35_36
private theorem h33_36 : Mixed 43004 43019 := mixed_join (b:=43013) h33_34 h34_36
private theorem h30_36 : Mixed 42989 43019 := mixed_join (b:=43004) h30_33 h33_36
private theorem h24_36 : Mixed 42961 43019 := mixed_join (b:=42989) h24_30 h30_36
private theorem h36_37 : Mixed 43019 43020 := r43019
private theorem h37_38 : Mixed 43020 43037 := g43019
private theorem h38_39 : Mixed 43037 43038 := r43037
private theorem h37_39 : Mixed 43020 43038 := mixed_join (b:=43037) h37_38 h38_39
private theorem h36_39 : Mixed 43019 43038 := mixed_join (b:=43020) h36_37 h37_39
private theorem h39_40 : Mixed 43038 43049 := g43037
private theorem h40_41 : Mixed 43049 43050 := r43049
private theorem h41_42 : Mixed 43050 43051 := g43049
private theorem h40_42 : Mixed 43049 43051 := mixed_join (b:=43050) h40_41 h41_42
private theorem h39_42 : Mixed 43038 43051 := mixed_join (b:=43049) h39_40 h40_42
private theorem h36_42 : Mixed 43019 43051 := mixed_join (b:=43038) h36_39 h39_42
private theorem h42_43 : Mixed 43051 43052 := r43051
private theorem h43_44 : Mixed 43052 43063 := g43051
private theorem h44_45 : Mixed 43063 43064 := r43063
private theorem h43_45 : Mixed 43052 43064 := mixed_join (b:=43063) h43_44 h44_45
private theorem h42_45 : Mixed 43051 43064 := mixed_join (b:=43052) h42_43 h43_45
private theorem h45_46 : Mixed 43064 43067 := g43063
private theorem h46_47 : Mixed 43067 43068 := r43067
private theorem h47_48 : Mixed 43068 43093 := g43067
private theorem h46_48 : Mixed 43067 43093 := mixed_join (b:=43068) h46_47 h47_48
private theorem h45_48 : Mixed 43064 43093 := mixed_join (b:=43067) h45_46 h46_48
private theorem h42_48 : Mixed 43051 43093 := mixed_join (b:=43064) h42_45 h45_48
private theorem h36_48 : Mixed 43019 43093 := mixed_join (b:=43051) h36_42 h42_48
private theorem h24_48 : Mixed 42961 43093 := mixed_join (b:=43019) h24_36 h36_48
private theorem h0_48 : Mixed 42839 43093 := mixed_join (b:=42961) h0_24 h24_48
private theorem h48_49 : Mixed 43093 43094 := r43093
private theorem h49_50 : Mixed 43094 43103 := g43093
private theorem h50_51 : Mixed 43103 43104 := r43103
private theorem h49_51 : Mixed 43094 43104 := mixed_join (b:=43103) h49_50 h50_51
private theorem h48_51 : Mixed 43093 43104 := mixed_join (b:=43094) h48_49 h49_51
private theorem h51_52 : Mixed 43104 43117 := g43103
private theorem h52_53 : Mixed 43117 43118 := r43117
private theorem h53_54 : Mixed 43118 43133 := g43117
private theorem h52_54 : Mixed 43117 43133 := mixed_join (b:=43118) h52_53 h53_54
private theorem h51_54 : Mixed 43104 43133 := mixed_join (b:=43117) h51_52 h52_54
private theorem h48_54 : Mixed 43093 43133 := mixed_join (b:=43104) h48_51 h51_54
private theorem h54_55 : Mixed 43133 43134 := r43133
private theorem h55_56 : Mixed 43134 43151 := g43133
private theorem h56_57 : Mixed 43151 43152 := r43151
private theorem h55_57 : Mixed 43134 43152 := mixed_join (b:=43151) h55_56 h56_57
private theorem h54_57 : Mixed 43133 43152 := mixed_join (b:=43134) h54_55 h55_57
private theorem h57_58 : Mixed 43152 43159 := g43151
private theorem h58_59 : Mixed 43159 43160 := r43159
private theorem h59_60 : Mixed 43160 43177 := g43159
private theorem h58_60 : Mixed 43159 43177 := mixed_join (b:=43160) h58_59 h59_60
private theorem h57_60 : Mixed 43152 43177 := mixed_join (b:=43159) h57_58 h58_60
private theorem h54_60 : Mixed 43133 43177 := mixed_join (b:=43152) h54_57 h57_60
private theorem h48_60 : Mixed 43093 43177 := mixed_join (b:=43133) h48_54 h54_60
private theorem h60_61 : Mixed 43177 43178 := r43177
private theorem h61_62 : Mixed 43178 43189 := g43177
private theorem h62_63 : Mixed 43189 43190 := r43189
private theorem h61_63 : Mixed 43178 43190 := mixed_join (b:=43189) h61_62 h62_63
private theorem h60_63 : Mixed 43177 43190 := mixed_join (b:=43178) h60_61 h61_63
private theorem h63_64 : Mixed 43190 43201 := g43189
private theorem h64_65 : Mixed 43201 43202 := r43201
private theorem h65_66 : Mixed 43202 43207 := g43201
private theorem h64_66 : Mixed 43201 43207 := mixed_join (b:=43202) h64_65 h65_66
private theorem h63_66 : Mixed 43190 43207 := mixed_join (b:=43201) h63_64 h64_66
private theorem h60_66 : Mixed 43177 43207 := mixed_join (b:=43190) h60_63 h63_66
private theorem h66_67 : Mixed 43207 43208 := r43207
private theorem h67_68 : Mixed 43208 43223 := g43207
private theorem h68_69 : Mixed 43223 43224 := r43223
private theorem h67_69 : Mixed 43208 43224 := mixed_join (b:=43223) h67_68 h68_69
private theorem h66_69 : Mixed 43207 43224 := mixed_join (b:=43208) h66_67 h67_69
private theorem h69_70 : Mixed 43224 43237 := g43223
private theorem h70_71 : Mixed 43237 43238 := r43237
private theorem h71_72 : Mixed 43238 43261 := g43237
private theorem h70_72 : Mixed 43237 43261 := mixed_join (b:=43238) h70_71 h71_72
private theorem h69_72 : Mixed 43224 43261 := mixed_join (b:=43237) h69_70 h70_72
private theorem h66_72 : Mixed 43207 43261 := mixed_join (b:=43224) h66_69 h69_72
private theorem h60_72 : Mixed 43177 43261 := mixed_join (b:=43207) h60_66 h66_72
private theorem h48_72 : Mixed 43093 43261 := mixed_join (b:=43177) h48_60 h60_72
private theorem h72_73 : Mixed 43261 43262 := r43261
private theorem h73_74 : Mixed 43262 43271 := g43261
private theorem h74_75 : Mixed 43271 43272 := r43271
private theorem h73_75 : Mixed 43262 43272 := mixed_join (b:=43271) h73_74 h74_75
private theorem h72_75 : Mixed 43261 43272 := mixed_join (b:=43262) h72_73 h73_75
private theorem h75_76 : Mixed 43272 43283 := g43271
private theorem h76_77 : Mixed 43283 43284 := r43283
private theorem h77_78 : Mixed 43284 43291 := g43283
private theorem h76_78 : Mixed 43283 43291 := mixed_join (b:=43284) h76_77 h77_78
private theorem h75_78 : Mixed 43272 43291 := mixed_join (b:=43283) h75_76 h76_78
private theorem h72_78 : Mixed 43261 43291 := mixed_join (b:=43272) h72_75 h75_78
private theorem h78_79 : Mixed 43291 43292 := r43291
private theorem h79_80 : Mixed 43292 43313 := g43291
private theorem h80_81 : Mixed 43313 43314 := r43313
private theorem h79_81 : Mixed 43292 43314 := mixed_join (b:=43313) h79_80 h80_81
private theorem h78_81 : Mixed 43291 43314 := mixed_join (b:=43292) h78_79 h79_81
private theorem h81_82 : Mixed 43314 43319 := g43313
private theorem h82_83 : Mixed 43319 43320 := r43319
private theorem h83_84 : Mixed 43320 43321 := g43319
private theorem h82_84 : Mixed 43319 43321 := mixed_join (b:=43320) h82_83 h83_84
private theorem h81_84 : Mixed 43314 43321 := mixed_join (b:=43319) h81_82 h82_84
private theorem h78_84 : Mixed 43291 43321 := mixed_join (b:=43314) h78_81 h81_84
private theorem h72_84 : Mixed 43261 43321 := mixed_join (b:=43291) h72_78 h78_84
private theorem h84_85 : Mixed 43321 43322 := r43321
private theorem h85_86 : Mixed 43322 43331 := g43321
private theorem h86_87 : Mixed 43331 43332 := r43331
private theorem h85_87 : Mixed 43322 43332 := mixed_join (b:=43331) h85_86 h86_87
private theorem h84_87 : Mixed 43321 43332 := mixed_join (b:=43322) h84_85 h85_87
private theorem h87_88 : Mixed 43332 43391 := g43331
private theorem h88_89 : Mixed 43391 43392 := r43391
private theorem h89_90 : Mixed 43392 43397 := g43391
private theorem h88_90 : Mixed 43391 43397 := mixed_join (b:=43392) h88_89 h89_90
private theorem h87_90 : Mixed 43332 43397 := mixed_join (b:=43391) h87_88 h88_90
private theorem h84_90 : Mixed 43321 43397 := mixed_join (b:=43332) h84_87 h87_90
private theorem h90_91 : Mixed 43397 43398 := r43397
private theorem h91_92 : Mixed 43398 43399 := g43397
private theorem h92_93 : Mixed 43399 43400 := r43399
private theorem h91_93 : Mixed 43398 43400 := mixed_join (b:=43399) h91_92 h92_93
private theorem h90_93 : Mixed 43397 43400 := mixed_join (b:=43398) h90_91 h91_93
private theorem h93_94 : Mixed 43400 43403 := g43399
private theorem h94_95 : Mixed 43403 43404 := r43403
private theorem h95_96 : Mixed 43404 43411 := g43403
private theorem h94_96 : Mixed 43403 43411 := mixed_join (b:=43404) h94_95 h95_96
private theorem h93_96 : Mixed 43400 43411 := mixed_join (b:=43403) h93_94 h94_96
private theorem h90_96 : Mixed 43397 43411 := mixed_join (b:=43400) h90_93 h93_96
private theorem h84_96 : Mixed 43321 43411 := mixed_join (b:=43397) h84_90 h90_96
private theorem h72_96 : Mixed 43261 43411 := mixed_join (b:=43321) h72_84 h84_96
private theorem h48_96 : Mixed 43093 43411 := mixed_join (b:=43261) h48_72 h72_96
private theorem h0_96 : Mixed 42839 43411 := mixed_join (b:=43093) h0_48 h48_96
public theorem rows : Mixed 42839 43411 := h0_96
end ButheNumeric.Rect.RectGroup095
