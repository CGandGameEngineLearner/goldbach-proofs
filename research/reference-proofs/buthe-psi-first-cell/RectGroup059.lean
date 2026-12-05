module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup059
private theorem s25013x0_1 : Sum (candidate 25013) 1 192 (-1283) := checked (by decide +kernel)
private theorem s25013x1_2 : Sum (candidate 25013) 193 70 1329 := checked (by decide +kernel)
private theorem s25013x0_2 : Sum (candidate 25013) 1 262 46 := join (a:=1) (n:=192) (m:=70) (z:=(-1283)) (w:=1329) s25013x0_1 s25013x1_2
private theorem p25013x0_1 : Sum (page 25013) 0 32 36804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25013x1_2 : Sum (page 25013) 32 32 (-29591) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25013x0_2 : Sum (page 25013) 0 64 7213 := join (a:=0) (n:=32) (m:=32) (z:=36804) (w:=(-29591)) p25013x0_1 p25013x1_2
private theorem p25013x2_3 : Sum (page 25013) 64 32 (-37942) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25013x3_4 : Sum (page 25013) 96 32 26846 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25013x4_5 : Sum (page 25013) 128 21 (-15550) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25013x3_5 : Sum (page 25013) 96 53 11296 := join (a:=96) (n:=32) (m:=21) (z:=26846) (w:=(-15550)) p25013x3_4 p25013x4_5
private theorem p25013x2_5 : Sum (page 25013) 64 85 (-26646) := join (a:=64) (n:=32) (m:=53) (z:=(-37942)) (w:=11296) p25013x2_3 p25013x3_5
private theorem p25013x0_5 : Sum (page 25013) 0 149 (-19433) := join (a:=0) (n:=64) (m:=85) (z:=7213) (w:=(-26646)) p25013x0_2 p25013x2_5
private theorem r25013 : Mixed 25013 25014 := rect_one (certify (K:=262) (blocks:=149) (s:=46) (t:=(-19433)) (by decide +kernel) s25013x0_2 p25013x0_5 (by decide +kernel))
private theorem g25013 : Mixed 25014 25031 := from_sparse (skip_interval (n:=17) (w:=0x2338103a020c900060241810fe02018200a02) (by decide +kernel))
private theorem s25031x0_1 : Sum (candidate 25031) 1 192 (-1336) := checked (by decide +kernel)
private theorem s25031x1_2 : Sum (candidate 25031) 193 69 1379 := checked (by decide +kernel)
private theorem s25031x0_2 : Sum (candidate 25031) 1 261 43 := join (a:=1) (n:=192) (m:=69) (z:=(-1336)) (w:=1379) s25031x0_1 s25031x1_2
private theorem p25031x0_1 : Sum (page 25031) 0 32 36830 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25031x1_2 : Sum (page 25031) 32 32 (-29713) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25031x0_2 : Sum (page 25031) 0 64 7117 := join (a:=0) (n:=32) (m:=32) (z:=36830) (w:=(-29713)) p25031x0_1 p25031x1_2
private theorem p25031x2_3 : Sum (page 25031) 64 32 (-37824) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25031x3_4 : Sum (page 25031) 96 32 26843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25031x4_5 : Sum (page 25031) 128 21 (-15492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25031x3_5 : Sum (page 25031) 96 53 11351 := join (a:=96) (n:=32) (m:=21) (z:=26843) (w:=(-15492)) p25031x3_4 p25031x4_5
private theorem p25031x2_5 : Sum (page 25031) 64 85 (-26473) := join (a:=64) (n:=32) (m:=53) (z:=(-37824)) (w:=11351) p25031x2_3 p25031x3_5
private theorem p25031x0_5 : Sum (page 25031) 0 149 (-19356) := join (a:=0) (n:=64) (m:=85) (z:=7117) (w:=(-26473)) p25031x0_2 p25031x2_5
private theorem r25031 : Mixed 25031 25032 := rect_one (certify (K:=261) (blocks:=149) (s:=43) (t:=(-19356)) (by decide +kernel) s25031x0_2 p25031x0_5 (by decide +kernel))
private theorem g25031 : Mixed 25032 25033 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s25033x0_1 : Sum (candidate 25033) 1 192 (-1320) := checked (by decide +kernel)
private theorem s25033x1_2 : Sum (candidate 25033) 193 69 1390 := checked (by decide +kernel)
private theorem s25033x0_2 : Sum (candidate 25033) 1 261 70 := join (a:=1) (n:=192) (m:=69) (z:=(-1320)) (w:=1390) s25033x0_1 s25033x1_2
private theorem p25033x0_1 : Sum (page 25033) 0 32 36747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25033x1_2 : Sum (page 25033) 32 32 (-29604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25033x0_2 : Sum (page 25033) 0 64 7143 := join (a:=0) (n:=32) (m:=32) (z:=36747) (w:=(-29604)) p25033x0_1 p25033x1_2
private theorem p25033x2_3 : Sum (page 25033) 64 32 (-37851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25033x3_4 : Sum (page 25033) 96 32 26818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25033x4_5 : Sum (page 25033) 128 21 (-15493) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25033x3_5 : Sum (page 25033) 96 53 11325 := join (a:=96) (n:=32) (m:=21) (z:=26818) (w:=(-15493)) p25033x3_4 p25033x4_5
private theorem p25033x2_5 : Sum (page 25033) 64 85 (-26526) := join (a:=64) (n:=32) (m:=53) (z:=(-37851)) (w:=11325) p25033x2_3 p25033x3_5
private theorem p25033x0_5 : Sum (page 25033) 0 149 (-19383) := join (a:=0) (n:=64) (m:=85) (z:=7143) (w:=(-26526)) p25033x0_2 p25033x2_5
private theorem r25033 : Mixed 25033 25034 := rect_one (certify (K:=261) (blocks:=149) (s:=70) (t:=(-19383)) (by decide +kernel) s25033x0_2 p25033x0_5 (by decide +kernel))
private theorem g25033 : Mixed 25034 25037 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s25037x0_1 : Sum (candidate 25037) 1 192 (-1373) := checked (by decide +kernel)
private theorem s25037x1_2 : Sum (candidate 25037) 193 69 1363 := checked (by decide +kernel)
private theorem s25037x0_2 : Sum (candidate 25037) 1 261 (-10) := join (a:=1) (n:=192) (m:=69) (z:=(-1373)) (w:=1363) s25037x0_1 s25037x1_2
private theorem p25037x0_1 : Sum (page 25037) 0 32 36777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25037x1_2 : Sum (page 25037) 32 32 (-29614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25037x0_2 : Sum (page 25037) 0 64 7163 := join (a:=0) (n:=32) (m:=32) (z:=36777) (w:=(-29614)) p25037x0_1 p25037x1_2
private theorem p25037x2_3 : Sum (page 25037) 64 32 (-37801) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25037x3_4 : Sum (page 25037) 96 32 26829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25037x4_5 : Sum (page 25037) 128 21 (-15494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25037x3_5 : Sum (page 25037) 96 53 11335 := join (a:=96) (n:=32) (m:=21) (z:=26829) (w:=(-15494)) p25037x3_4 p25037x4_5
private theorem p25037x2_5 : Sum (page 25037) 64 85 (-26466) := join (a:=64) (n:=32) (m:=53) (z:=(-37801)) (w:=11335) p25037x2_3 p25037x3_5
private theorem p25037x0_5 : Sum (page 25037) 0 149 (-19303) := join (a:=0) (n:=64) (m:=85) (z:=7163) (w:=(-26466)) p25037x0_2 p25037x2_5
private theorem r25037 : Mixed 25037 25038 := rect_one (certify (K:=261) (blocks:=149) (s:=(-10)) (t:=(-19303)) (by decide +kernel) s25037x0_2 p25037x0_5 (by decide +kernel))
private theorem g25037 : Mixed 25038 25057 := from_sparse (skip_interval (n:=19) (w:=0x800a02018101a02128201202028109e02018409202) (by decide +kernel))
private theorem s25057x0_1 : Sum (candidate 25057) 1 192 (-1424) := checked (by decide +kernel)
private theorem s25057x1_2 : Sum (candidate 25057) 193 69 1398 := checked (by decide +kernel)
private theorem s25057x0_2 : Sum (candidate 25057) 1 261 (-26) := join (a:=1) (n:=192) (m:=69) (z:=(-1424)) (w:=1398) s25057x0_1 s25057x1_2
private theorem p25057x0_1 : Sum (page 25057) 0 32 36711 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25057x1_2 : Sum (page 25057) 32 32 (-29619) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25057x0_2 : Sum (page 25057) 0 64 7092 := join (a:=0) (n:=32) (m:=32) (z:=36711) (w:=(-29619)) p25057x0_1 p25057x1_2
private theorem p25057x2_3 : Sum (page 25057) 64 32 (-37788) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25057x3_4 : Sum (page 25057) 96 32 26849 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25057x4_5 : Sum (page 25057) 128 21 (-15440) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25057x3_5 : Sum (page 25057) 96 53 11409 := join (a:=96) (n:=32) (m:=21) (z:=26849) (w:=(-15440)) p25057x3_4 p25057x4_5
private theorem p25057x2_5 : Sum (page 25057) 64 85 (-26379) := join (a:=64) (n:=32) (m:=53) (z:=(-37788)) (w:=11409) p25057x2_3 p25057x3_5
private theorem p25057x0_5 : Sum (page 25057) 0 149 (-19287) := join (a:=0) (n:=64) (m:=85) (z:=7092) (w:=(-26379)) p25057x0_2 p25057x2_5
private theorem r25057 : Mixed 25057 25058 := rect_one (certify (K:=261) (blocks:=149) (s:=(-26)) (t:=(-19287)) (by decide +kernel) s25057x0_2 p25057x0_5 (by decide +kernel))
private theorem g25057 : Mixed 25058 25073 := from_sparse (skip_interval (n:=15) (w:=0x400602058100e02048208e02098100602) (by decide +kernel))
private theorem s25073x0_1 : Sum (candidate 25073) 1 192 (-1288) := checked (by decide +kernel)
private theorem s25073x1_2 : Sum (candidate 25073) 193 69 1356 := checked (by decide +kernel)
private theorem s25073x0_2 : Sum (candidate 25073) 1 261 68 := join (a:=1) (n:=192) (m:=69) (z:=(-1288)) (w:=1356) s25073x0_1 s25073x1_2
private theorem p25073x0_1 : Sum (page 25073) 0 32 36727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25073x1_2 : Sum (page 25073) 32 32 (-29591) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25073x0_2 : Sum (page 25073) 0 64 7136 := join (a:=0) (n:=32) (m:=32) (z:=36727) (w:=(-29591)) p25073x0_1 p25073x1_2
private theorem p25073x2_3 : Sum (page 25073) 64 32 (-37853) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25073x3_4 : Sum (page 25073) 96 32 26851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25073x4_5 : Sum (page 25073) 128 21 (-15515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25073x3_5 : Sum (page 25073) 96 53 11336 := join (a:=96) (n:=32) (m:=21) (z:=26851) (w:=(-15515)) p25073x3_4 p25073x4_5
private theorem p25073x2_5 : Sum (page 25073) 64 85 (-26517) := join (a:=64) (n:=32) (m:=53) (z:=(-37853)) (w:=11336) p25073x2_3 p25073x3_5
private theorem p25073x0_5 : Sum (page 25073) 0 149 (-19381) := join (a:=0) (n:=64) (m:=85) (z:=7136) (w:=(-26517)) p25073x0_2 p25073x2_5
private theorem r25073 : Mixed 25073 25074 := rect_one (certify (K:=261) (blocks:=149) (s:=68) (t:=(-19381)) (by decide +kernel) s25073x0_2 p25073x0_5 (by decide +kernel))
private theorem g25073 : Mixed 25074 25087 := from_sparse (skip_interval (n:=13) (w:=0x2028103602038203e02018103202) (by decide +kernel))
private theorem s25087x0_1 : Sum (candidate 25087) 1 192 (-1331) := checked (by decide +kernel)
private theorem s25087x1_2 : Sum (candidate 25087) 193 71 1213 := checked (by decide +kernel)
private theorem s25087x0_2 : Sum (candidate 25087) 1 263 (-118) := join (a:=1) (n:=192) (m:=71) (z:=(-1331)) (w:=1213) s25087x0_1 s25087x1_2
private theorem p25087x0_1 : Sum (page 25087) 0 32 36692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25087x1_2 : Sum (page 25087) 32 32 (-29553) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25087x0_2 : Sum (page 25087) 0 64 7139 := join (a:=0) (n:=32) (m:=32) (z:=36692) (w:=(-29553)) p25087x0_1 p25087x1_2
private theorem p25087x2_3 : Sum (page 25087) 64 32 (-37727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25087x3_4 : Sum (page 25087) 96 32 26775 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25087x4_5 : Sum (page 25087) 128 20 (-5799) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25087x3_5 : Sum (page 25087) 96 52 20976 := join (a:=96) (n:=32) (m:=20) (z:=26775) (w:=(-5799)) p25087x3_4 p25087x4_5
private theorem p25087x2_5 : Sum (page 25087) 64 84 (-16751) := join (a:=64) (n:=32) (m:=52) (z:=(-37727)) (w:=20976) p25087x2_3 p25087x3_5
private theorem p25087x0_5 : Sum (page 25087) 0 148 (-9612) := join (a:=0) (n:=64) (m:=84) (z:=7139) (w:=(-16751)) p25087x0_2 p25087x2_5
private theorem r25087 : Mixed 25087 25088 := rect_one (certify (K:=263) (blocks:=148) (s:=(-118)) (t:=(-9612)) (by decide +kernel) s25087x0_2 p25087x0_5 (by decide +kernel))
private theorem g25087 : Mixed 25088 25097 := from_sparse (skip_interval (n:=9) (w:=0x8018082e04058080631) (by decide +kernel))
private theorem s25097x0_1 : Sum (candidate 25097) 1 192 (-1225) := checked (by decide +kernel)
private theorem s25097x1_2 : Sum (candidate 25097) 193 70 1308 := checked (by decide +kernel)
private theorem s25097x0_2 : Sum (candidate 25097) 1 262 83 := join (a:=1) (n:=192) (m:=70) (z:=(-1225)) (w:=1308) s25097x0_1 s25097x1_2
private theorem p25097x0_1 : Sum (page 25097) 0 32 36693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25097x1_2 : Sum (page 25097) 32 32 (-29603) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25097x0_2 : Sum (page 25097) 0 64 7090 := join (a:=0) (n:=32) (m:=32) (z:=36693) (w:=(-29603)) p25097x0_1 p25097x1_2
private theorem p25097x2_3 : Sum (page 25097) 64 32 (-37774) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25097x3_4 : Sum (page 25097) 96 32 26717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25097x4_5 : Sum (page 25097) 128 20 (-5809) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25097x3_5 : Sum (page 25097) 96 52 20908 := join (a:=96) (n:=32) (m:=20) (z:=26717) (w:=(-5809)) p25097x3_4 p25097x4_5
private theorem p25097x2_5 : Sum (page 25097) 64 84 (-16866) := join (a:=64) (n:=32) (m:=52) (z:=(-37774)) (w:=20908) p25097x2_3 p25097x3_5
private theorem p25097x0_5 : Sum (page 25097) 0 148 (-9776) := join (a:=0) (n:=64) (m:=84) (z:=7090) (w:=(-16866)) p25097x0_2 p25097x2_5
private theorem r25097 : Mixed 25097 25098 := rect_one (certify (K:=262) (blocks:=148) (s:=83) (t:=(-9776)) (by decide +kernel) s25097x0_2 p25097x0_5 (by decide +kernel))
private theorem g25097 : Mixed 25098 25111 := from_sparse (skip_interval (n:=13) (w:=0x2038100602028401a02048102602) (by decide +kernel))
private theorem s25111x0_1 : Sum (candidate 25111) 1 192 (-1271) := checked (by decide +kernel)
private theorem s25111x1_2 : Sum (candidate 25111) 193 70 1256 := checked (by decide +kernel)
private theorem s25111x0_2 : Sum (candidate 25111) 1 262 (-15) := join (a:=1) (n:=192) (m:=70) (z:=(-1271)) (w:=1256) s25111x0_1 s25111x1_2
private theorem p25111x0_1 : Sum (page 25111) 0 32 36623 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25111x1_2 : Sum (page 25111) 32 32 (-29490) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25111x0_2 : Sum (page 25111) 0 64 7133 := join (a:=0) (n:=32) (m:=32) (z:=36623) (w:=(-29490)) p25111x0_1 p25111x1_2
private theorem p25111x2_3 : Sum (page 25111) 64 32 (-37746) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25111x3_4 : Sum (page 25111) 96 32 26694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25111x4_5 : Sum (page 25111) 128 20 (-5759) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25111x3_5 : Sum (page 25111) 96 52 20935 := join (a:=96) (n:=32) (m:=20) (z:=26694) (w:=(-5759)) p25111x3_4 p25111x4_5
private theorem p25111x2_5 : Sum (page 25111) 64 84 (-16811) := join (a:=64) (n:=32) (m:=52) (z:=(-37746)) (w:=20935) p25111x2_3 p25111x3_5
private theorem p25111x0_5 : Sum (page 25111) 0 148 (-9678) := join (a:=0) (n:=64) (m:=84) (z:=7133) (w:=(-16811)) p25111x0_2 p25111x2_5
private theorem r25111 : Mixed 25111 25112 := rect_one (certify (K:=262) (blocks:=148) (s:=(-15)) (t:=(-9678)) (by decide +kernel) s25111x0_2 p25111x0_5 (by decide +kernel))
private theorem g25111 : Mixed 25112 25117 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s25117x0_1 : Sum (candidate 25117) 1 192 (-1314) := checked (by decide +kernel)
private theorem s25117x1_2 : Sum (candidate 25117) 193 70 1186 := checked (by decide +kernel)
private theorem s25117x0_2 : Sum (candidate 25117) 1 262 (-128) := join (a:=1) (n:=192) (m:=70) (z:=(-1314)) (w:=1186) s25117x0_1 s25117x1_2
private theorem p25117x0_1 : Sum (page 25117) 0 32 36651 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25117x1_2 : Sum (page 25117) 32 32 (-29477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25117x0_2 : Sum (page 25117) 0 64 7174 := join (a:=0) (n:=32) (m:=32) (z:=36651) (w:=(-29477)) p25117x0_1 p25117x1_2
private theorem p25117x2_3 : Sum (page 25117) 64 32 (-37726) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25117x3_4 : Sum (page 25117) 96 32 26723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25117x4_5 : Sum (page 25117) 128 20 (-5736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25117x3_5 : Sum (page 25117) 96 52 20987 := join (a:=96) (n:=32) (m:=20) (z:=26723) (w:=(-5736)) p25117x3_4 p25117x4_5
private theorem p25117x2_5 : Sum (page 25117) 64 84 (-16739) := join (a:=64) (n:=32) (m:=52) (z:=(-37726)) (w:=20987) p25117x2_3 p25117x3_5
private theorem p25117x0_5 : Sum (page 25117) 0 148 (-9565) := join (a:=0) (n:=64) (m:=84) (z:=7174) (w:=(-16739)) p25117x0_2 p25117x2_5
private theorem r25117 : Mixed 25117 25118 := rect_one (certify (K:=262) (blocks:=148) (s:=(-128)) (t:=(-9565)) (by decide +kernel) s25117x0_2 p25117x0_5 (by decide +kernel))
private theorem g25117 : Mixed 25118 25121 := from_sparse (skip_interval (n:=3) (w:=0x801202) (by decide +kernel))
private theorem s25121x0_1 : Sum (candidate 25121) 1 192 (-1341) := checked (by decide +kernel)
private theorem s25121x1_2 : Sum (candidate 25121) 193 70 1206 := checked (by decide +kernel)
private theorem s25121x0_2 : Sum (candidate 25121) 1 262 (-135) := join (a:=1) (n:=192) (m:=70) (z:=(-1341)) (w:=1206) s25121x0_1 s25121x1_2
private theorem p25121x0_1 : Sum (page 25121) 0 32 36718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25121x1_2 : Sum (page 25121) 32 32 (-29540) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25121x0_2 : Sum (page 25121) 0 64 7178 := join (a:=0) (n:=32) (m:=32) (z:=36718) (w:=(-29540)) p25121x0_1 p25121x1_2
private theorem p25121x2_3 : Sum (page 25121) 64 32 (-37712) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25121x3_4 : Sum (page 25121) 96 32 26735 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25121x4_5 : Sum (page 25121) 128 20 (-5759) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25121x3_5 : Sum (page 25121) 96 52 20976 := join (a:=96) (n:=32) (m:=20) (z:=26735) (w:=(-5759)) p25121x3_4 p25121x4_5
private theorem p25121x2_5 : Sum (page 25121) 64 84 (-16736) := join (a:=64) (n:=32) (m:=52) (z:=(-37712)) (w:=20976) p25121x2_3 p25121x3_5
private theorem p25121x0_5 : Sum (page 25121) 0 148 (-9558) := join (a:=0) (n:=64) (m:=84) (z:=7178) (w:=(-16736)) p25121x0_2 p25121x2_5
private theorem r25121 : Mixed 25121 25122 := rect_one (certify (K:=262) (blocks:=148) (s:=(-135)) (t:=(-9558)) (by decide +kernel) s25121x0_2 p25121x0_5 (by decide +kernel))
private theorem g25121 : Mixed 25122 25127 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s25127x0_1 : Sum (candidate 25127) 1 192 (-1244) := checked (by decide +kernel)
private theorem s25127x1_2 : Sum (candidate 25127) 193 70 1170 := checked (by decide +kernel)
private theorem s25127x0_2 : Sum (candidate 25127) 1 262 (-74) := join (a:=1) (n:=192) (m:=70) (z:=(-1244)) (w:=1170) s25127x0_1 s25127x1_2
private theorem p25127x0_1 : Sum (page 25127) 0 32 36616 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25127x1_2 : Sum (page 25127) 32 32 (-29600) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25127x0_2 : Sum (page 25127) 0 64 7016 := join (a:=0) (n:=32) (m:=32) (z:=36616) (w:=(-29600)) p25127x0_1 p25127x1_2
private theorem p25127x2_3 : Sum (page 25127) 64 32 (-37639) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25127x3_4 : Sum (page 25127) 96 32 26743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25127x4_5 : Sum (page 25127) 128 20 (-5739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25127x3_5 : Sum (page 25127) 96 52 21004 := join (a:=96) (n:=32) (m:=20) (z:=26743) (w:=(-5739)) p25127x3_4 p25127x4_5
private theorem p25127x2_5 : Sum (page 25127) 64 84 (-16635) := join (a:=64) (n:=32) (m:=52) (z:=(-37639)) (w:=21004) p25127x2_3 p25127x3_5
private theorem p25127x0_5 : Sum (page 25127) 0 148 (-9619) := join (a:=0) (n:=64) (m:=84) (z:=7016) (w:=(-16635)) p25127x0_2 p25127x2_5
private theorem r25127 : Mixed 25127 25128 := rect_one (certify (K:=262) (blocks:=148) (s:=(-74)) (t:=(-9619)) (by decide +kernel) s25127x0_2 p25127x0_5 (by decide +kernel))
private theorem g25127 : Mixed 25128 25147 := from_sparse (skip_interval (n:=19) (w:=0x80a08018083e040b8083610028085204018081a08) (by decide +kernel))
private theorem s25147x0_1 : Sum (candidate 25147) 1 192 (-1353) := checked (by decide +kernel)
private theorem s25147x1_2 : Sum (candidate 25147) 193 70 1245 := checked (by decide +kernel)
private theorem s25147x0_2 : Sum (candidate 25147) 1 262 (-108) := join (a:=1) (n:=192) (m:=70) (z:=(-1353)) (w:=1245) s25147x0_1 s25147x1_2
private theorem p25147x0_1 : Sum (page 25147) 0 32 36639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25147x1_2 : Sum (page 25147) 32 32 (-29548) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25147x0_2 : Sum (page 25147) 0 64 7091 := join (a:=0) (n:=32) (m:=32) (z:=36639) (w:=(-29548)) p25147x0_1 p25147x1_2
private theorem p25147x2_3 : Sum (page 25147) 64 32 (-37707) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25147x3_4 : Sum (page 25147) 96 32 26767 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25147x4_5 : Sum (page 25147) 128 20 (-5736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25147x3_5 : Sum (page 25147) 96 52 21031 := join (a:=96) (n:=32) (m:=20) (z:=26767) (w:=(-5736)) p25147x3_4 p25147x4_5
private theorem p25147x2_5 : Sum (page 25147) 64 84 (-16676) := join (a:=64) (n:=32) (m:=52) (z:=(-37707)) (w:=21031) p25147x2_3 p25147x3_5
private theorem p25147x0_5 : Sum (page 25147) 0 148 (-9585) := join (a:=0) (n:=64) (m:=84) (z:=7091) (w:=(-16676)) p25147x0_2 p25147x2_5
private theorem r25147 : Mixed 25147 25148 := rect_one (certify (K:=262) (blocks:=148) (s:=(-108)) (t:=(-9585)) (by decide +kernel) s25147x0_2 p25147x0_5 (by decide +kernel))
private theorem g25147 : Mixed 25148 25153 := from_sparse (skip_interval (n:=5) (w:=0x40038080604) (by decide +kernel))
private theorem s25153x0_1 : Sum (candidate 25153) 1 192 (-1283) := checked (by decide +kernel)
private theorem s25153x1_2 : Sum (candidate 25153) 193 70 1229 := checked (by decide +kernel)
private theorem s25153x0_2 : Sum (candidate 25153) 1 262 (-54) := join (a:=1) (n:=192) (m:=70) (z:=(-1283)) (w:=1229) s25153x0_1 s25153x1_2
private theorem p25153x0_1 : Sum (page 25153) 0 32 36598 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25153x1_2 : Sum (page 25153) 32 32 (-29494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25153x0_2 : Sum (page 25153) 0 64 7104 := join (a:=0) (n:=32) (m:=32) (z:=36598) (w:=(-29494)) p25153x0_1 p25153x1_2
private theorem p25153x2_3 : Sum (page 25153) 64 32 (-37719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25153x3_4 : Sum (page 25153) 96 32 26737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25153x4_5 : Sum (page 25153) 128 20 (-5761) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25153x3_5 : Sum (page 25153) 96 52 20976 := join (a:=96) (n:=32) (m:=20) (z:=26737) (w:=(-5761)) p25153x3_4 p25153x4_5
private theorem p25153x2_5 : Sum (page 25153) 64 84 (-16743) := join (a:=64) (n:=32) (m:=52) (z:=(-37719)) (w:=20976) p25153x2_3 p25153x3_5
private theorem p25153x0_5 : Sum (page 25153) 0 148 (-9639) := join (a:=0) (n:=64) (m:=84) (z:=7104) (w:=(-16743)) p25153x0_2 p25153x2_5
private theorem r25153 : Mixed 25153 25154 := rect_one (certify (K:=262) (blocks:=148) (s:=(-54)) (t:=(-9639)) (by decide +kernel) s25153x0_2 p25153x0_5 (by decide +kernel))
private theorem g25153 : Mixed 25154 25163 := from_sparse (skip_interval (n:=9) (w:=0x2018211602058101202) (by decide +kernel))
private theorem s25163x0_1 : Sum (candidate 25163) 1 192 (-1272) := checked (by decide +kernel)
private theorem s25163x1_2 : Sum (candidate 25163) 193 70 1273 := checked (by decide +kernel)
private theorem s25163x0_2 : Sum (candidate 25163) 1 262 1 := join (a:=1) (n:=192) (m:=70) (z:=(-1272)) (w:=1273) s25163x0_1 s25163x1_2
private theorem p25163x0_1 : Sum (page 25163) 0 32 36595 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25163x1_2 : Sum (page 25163) 32 32 (-29438) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25163x0_2 : Sum (page 25163) 0 64 7157 := join (a:=0) (n:=32) (m:=32) (z:=36595) (w:=(-29438)) p25163x0_1 p25163x1_2
private theorem p25163x2_3 : Sum (page 25163) 64 32 (-37733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25163x3_4 : Sum (page 25163) 96 32 26654 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25163x4_5 : Sum (page 25163) 128 20 (-5772) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25163x3_5 : Sum (page 25163) 96 52 20882 := join (a:=96) (n:=32) (m:=20) (z:=26654) (w:=(-5772)) p25163x3_4 p25163x4_5
private theorem p25163x2_5 : Sum (page 25163) 64 84 (-16851) := join (a:=64) (n:=32) (m:=52) (z:=(-37733)) (w:=20882) p25163x2_3 p25163x3_5
private theorem p25163x0_5 : Sum (page 25163) 0 148 (-9694) := join (a:=0) (n:=64) (m:=84) (z:=7157) (w:=(-16851)) p25163x0_2 p25163x2_5
private theorem r25163 : Mixed 25163 25164 := rect_one (certify (K:=262) (blocks:=148) (s:=1) (t:=(-9694)) (by decide +kernel) s25163x0_2 p25163x0_5 (by decide +kernel))
private theorem g25163 : Mixed 25164 25169 := from_sparse (skip_interval (n:=5) (w:=0x10018080a04) (by decide +kernel))
private theorem s25169x0_1 : Sum (candidate 25169) 1 192 (-1292) := checked (by decide +kernel)
private theorem s25169x1_2 : Sum (candidate 25169) 193 70 1315 := checked (by decide +kernel)
private theorem s25169x0_2 : Sum (candidate 25169) 1 262 23 := join (a:=1) (n:=192) (m:=70) (z:=(-1292)) (w:=1315) s25169x0_1 s25169x1_2
private theorem p25169x0_1 : Sum (page 25169) 0 32 36571 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25169x1_2 : Sum (page 25169) 32 32 (-29524) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25169x0_2 : Sum (page 25169) 0 64 7047 := join (a:=0) (n:=32) (m:=32) (z:=36571) (w:=(-29524)) p25169x0_1 p25169x1_2
private theorem p25169x2_3 : Sum (page 25169) 64 32 (-37662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25169x3_4 : Sum (page 25169) 96 32 26665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25169x4_5 : Sum (page 25169) 128 20 (-5766) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25169x3_5 : Sum (page 25169) 96 52 20899 := join (a:=96) (n:=32) (m:=20) (z:=26665) (w:=(-5766)) p25169x3_4 p25169x4_5
private theorem p25169x2_5 : Sum (page 25169) 64 84 (-16763) := join (a:=64) (n:=32) (m:=52) (z:=(-37662)) (w:=20899) p25169x2_3 p25169x3_5
private theorem p25169x0_5 : Sum (page 25169) 0 148 (-9716) := join (a:=0) (n:=64) (m:=84) (z:=7047) (w:=(-16763)) p25169x0_2 p25169x2_5
private theorem r25169 : Mixed 25169 25170 := rect_one (certify (K:=262) (blocks:=148) (s:=23) (t:=(-9716)) (by decide +kernel) s25169x0_2 p25169x0_5 (by decide +kernel))
private theorem g25169 : Mixed 25170 25171 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s25171x0_1 : Sum (candidate 25171) 1 192 (-1296) := checked (by decide +kernel)
private theorem s25171x1_2 : Sum (candidate 25171) 193 70 1348 := checked (by decide +kernel)
private theorem s25171x0_2 : Sum (candidate 25171) 1 262 52 := join (a:=1) (n:=192) (m:=70) (z:=(-1296)) (w:=1348) s25171x0_1 s25171x1_2
private theorem p25171x0_1 : Sum (page 25171) 0 32 36586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25171x1_2 : Sum (page 25171) 32 32 (-29561) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25171x0_2 : Sum (page 25171) 0 64 7025 := join (a:=0) (n:=32) (m:=32) (z:=36586) (w:=(-29561)) p25171x0_1 p25171x1_2
private theorem p25171x2_3 : Sum (page 25171) 64 32 (-37638) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25171x3_4 : Sum (page 25171) 96 32 26650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25171x4_5 : Sum (page 25171) 128 20 (-5782) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25171x3_5 : Sum (page 25171) 96 52 20868 := join (a:=96) (n:=32) (m:=20) (z:=26650) (w:=(-5782)) p25171x3_4 p25171x4_5
private theorem p25171x2_5 : Sum (page 25171) 64 84 (-16770) := join (a:=64) (n:=32) (m:=52) (z:=(-37638)) (w:=20868) p25171x2_3 p25171x3_5
private theorem p25171x0_5 : Sum (page 25171) 0 148 (-9745) := join (a:=0) (n:=64) (m:=84) (z:=7025) (w:=(-16770)) p25171x0_2 p25171x2_5
private theorem r25171 : Mixed 25171 25172 := rect_one (certify (K:=262) (blocks:=148) (s:=52) (t:=(-9745)) (by decide +kernel) s25171x0_2 p25171x0_5 (by decide +kernel))
private theorem g25171 : Mixed 25172 25183 := from_sparse (skip_interval (n:=11) (w:=0x92a040180822080c8081204) (by decide +kernel))
private theorem s25183x0_1 : Sum (candidate 25183) 1 192 (-1384) := checked (by decide +kernel)
private theorem s25183x1_2 : Sum (candidate 25183) 193 70 1273 := checked (by decide +kernel)
private theorem s25183x0_2 : Sum (candidate 25183) 1 262 (-111) := join (a:=1) (n:=192) (m:=70) (z:=(-1384)) (w:=1273) s25183x0_1 s25183x1_2
private theorem p25183x0_1 : Sum (page 25183) 0 32 36525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25183x1_2 : Sum (page 25183) 32 32 (-29401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25183x0_2 : Sum (page 25183) 0 64 7124 := join (a:=0) (n:=32) (m:=32) (z:=36525) (w:=(-29401)) p25183x0_1 p25183x1_2
private theorem p25183x2_3 : Sum (page 25183) 64 32 (-37604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25183x3_4 : Sum (page 25183) 96 32 26647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25183x4_5 : Sum (page 25183) 128 20 (-5749) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25183x3_5 : Sum (page 25183) 96 52 20898 := join (a:=96) (n:=32) (m:=20) (z:=26647) (w:=(-5749)) p25183x3_4 p25183x4_5
private theorem p25183x2_5 : Sum (page 25183) 64 84 (-16706) := join (a:=64) (n:=32) (m:=52) (z:=(-37604)) (w:=20898) p25183x2_3 p25183x3_5
private theorem p25183x0_5 : Sum (page 25183) 0 148 (-9582) := join (a:=0) (n:=64) (m:=84) (z:=7124) (w:=(-16706)) p25183x0_2 p25183x2_5
private theorem r25183 : Mixed 25183 25184 := rect_one (certify (K:=262) (blocks:=148) (s:=(-111)) (t:=(-9582)) (by decide +kernel) s25183x0_2 p25183x0_5 (by decide +kernel))
private theorem g25183 : Mixed 25184 25189 := from_sparse (skip_interval (n:=5) (w:=0x42c8080620) (by decide +kernel))
private theorem s25189x0_1 : Sum (candidate 25189) 1 192 (-1397) := checked (by decide +kernel)
private theorem s25189x1_2 : Sum (candidate 25189) 193 69 1256 := checked (by decide +kernel)
private theorem s25189x0_2 : Sum (candidate 25189) 1 261 (-141) := join (a:=1) (n:=192) (m:=69) (z:=(-1397)) (w:=1256) s25189x0_1 s25189x1_2
private theorem p25189x0_1 : Sum (page 25189) 0 32 36569 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25189x1_2 : Sum (page 25189) 32 32 (-29422) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25189x0_2 : Sum (page 25189) 0 64 7147 := join (a:=0) (n:=32) (m:=32) (z:=36569) (w:=(-29422)) p25189x0_1 p25189x1_2
private theorem p25189x2_3 : Sum (page 25189) 64 32 (-37558) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25189x3_4 : Sum (page 25189) 96 32 26665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25189x4_5 : Sum (page 25189) 128 20 (-5769) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25189x3_5 : Sum (page 25189) 96 52 20896 := join (a:=96) (n:=32) (m:=20) (z:=26665) (w:=(-5769)) p25189x3_4 p25189x4_5
private theorem p25189x2_5 : Sum (page 25189) 64 84 (-16662) := join (a:=64) (n:=32) (m:=52) (z:=(-37558)) (w:=20896) p25189x2_3 p25189x3_5
private theorem p25189x0_5 : Sum (page 25189) 0 148 (-9515) := join (a:=0) (n:=64) (m:=84) (z:=7147) (w:=(-16662)) p25189x0_2 p25189x2_5
private theorem r25189 : Mixed 25189 25190 := rect_one (certify (K:=261) (blocks:=148) (s:=(-141)) (t:=(-9515)) (by decide +kernel) s25189x0_2 p25189x0_5 (by decide +kernel))
private theorem g25189 : Mixed 25190 25219 := from_sparse (skip_interval (n:=29) (w:=0x24ba000602098102202048200e0202810060205840e202018100a0203820a202) (by decide +kernel))
private theorem s25219x0_1 : Sum (candidate 25219) 1 192 (-1346) := checked (by decide +kernel)
private theorem s25219x1_2 : Sum (candidate 25219) 193 69 1206 := checked (by decide +kernel)
private theorem s25219x0_2 : Sum (candidate 25219) 1 261 (-140) := join (a:=1) (n:=192) (m:=69) (z:=(-1346)) (w:=1206) s25219x0_1 s25219x1_2
private theorem p25219x0_1 : Sum (page 25219) 0 32 36570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25219x1_2 : Sum (page 25219) 32 32 (-29439) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25219x0_2 : Sum (page 25219) 0 64 7131 := join (a:=0) (n:=32) (m:=32) (z:=36570) (w:=(-29439)) p25219x0_1 p25219x1_2
private theorem p25219x2_3 : Sum (page 25219) 64 32 (-37583) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25219x3_4 : Sum (page 25219) 96 32 26681 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25219x4_5 : Sum (page 25219) 128 20 (-5745) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25219x3_5 : Sum (page 25219) 96 52 20936 := join (a:=96) (n:=32) (m:=20) (z:=26681) (w:=(-5745)) p25219x3_4 p25219x4_5
private theorem p25219x2_5 : Sum (page 25219) 64 84 (-16647) := join (a:=64) (n:=32) (m:=52) (z:=(-37583)) (w:=20936) p25219x2_3 p25219x3_5
private theorem p25219x0_5 : Sum (page 25219) 0 148 (-9516) := join (a:=0) (n:=64) (m:=84) (z:=7131) (w:=(-16647)) p25219x0_2 p25219x2_5
private theorem r25219 : Mixed 25219 25220 := rect_one (certify (K:=261) (blocks:=148) (s:=(-140)) (t:=(-9516)) (by decide +kernel) s25219x0_2 p25219x0_5 (by decide +kernel))
private theorem g25219 : Mixed 25220 25229 := from_sparse (skip_interval (n:=9) (w:=0x4048083208058080604) (by decide +kernel))
private theorem s25229x0_1 : Sum (candidate 25229) 1 192 (-1352) := checked (by decide +kernel)
private theorem s25229x1_2 : Sum (candidate 25229) 193 69 1236 := checked (by decide +kernel)
private theorem s25229x0_2 : Sum (candidate 25229) 1 261 (-116) := join (a:=1) (n:=192) (m:=69) (z:=(-1352)) (w:=1236) s25229x0_1 s25229x1_2
private theorem p25229x0_1 : Sum (page 25229) 0 32 36457 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25229x1_2 : Sum (page 25229) 32 32 (-29389) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25229x0_2 : Sum (page 25229) 0 64 7068 := join (a:=0) (n:=32) (m:=32) (z:=36457) (w:=(-29389)) p25229x0_1 p25229x1_2
private theorem p25229x2_3 : Sum (page 25229) 64 32 (-37509) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25229x3_4 : Sum (page 25229) 96 32 26628 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25229x4_5 : Sum (page 25229) 128 20 (-5727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25229x3_5 : Sum (page 25229) 96 52 20901 := join (a:=96) (n:=32) (m:=20) (z:=26628) (w:=(-5727)) p25229x3_4 p25229x4_5
private theorem p25229x2_5 : Sum (page 25229) 64 84 (-16608) := join (a:=64) (n:=32) (m:=52) (z:=(-37509)) (w:=20901) p25229x2_3 p25229x3_5
private theorem p25229x0_5 : Sum (page 25229) 0 148 (-9540) := join (a:=0) (n:=64) (m:=84) (z:=7068) (w:=(-16608)) p25229x0_2 p25229x2_5
private theorem r25229 : Mixed 25229 25230 := rect_one (certify (K:=261) (blocks:=148) (s:=(-116)) (t:=(-9540)) (by decide +kernel) s25229x0_2 p25229x0_5 (by decide +kernel))
private theorem g25229 : Mixed 25230 25237 := from_sparse (skip_interval (n:=7) (w:=0x100a02018402e02) (by decide +kernel))
private theorem s25237x0_1 : Sum (candidate 25237) 1 192 (-1338) := checked (by decide +kernel)
private theorem s25237x1_2 : Sum (candidate 25237) 193 69 1197 := checked (by decide +kernel)
private theorem s25237x0_2 : Sum (candidate 25237) 1 261 (-141) := join (a:=1) (n:=192) (m:=69) (z:=(-1338)) (w:=1197) s25237x0_1 s25237x1_2
private theorem p25237x0_1 : Sum (page 25237) 0 32 36503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25237x1_2 : Sum (page 25237) 32 32 (-29363) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25237x0_2 : Sum (page 25237) 0 64 7140 := join (a:=0) (n:=32) (m:=32) (z:=36503) (w:=(-29363)) p25237x0_1 p25237x1_2
private theorem p25237x2_3 : Sum (page 25237) 64 32 (-37483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25237x3_4 : Sum (page 25237) 96 32 26547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25237x4_5 : Sum (page 25237) 128 20 (-5719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25237x3_5 : Sum (page 25237) 96 52 20828 := join (a:=96) (n:=32) (m:=20) (z:=26547) (w:=(-5719)) p25237x3_4 p25237x4_5
private theorem p25237x2_5 : Sum (page 25237) 64 84 (-16655) := join (a:=64) (n:=32) (m:=52) (z:=(-37483)) (w:=20828) p25237x2_3 p25237x3_5
private theorem p25237x0_5 : Sum (page 25237) 0 148 (-9515) := join (a:=0) (n:=64) (m:=84) (z:=7140) (w:=(-16655)) p25237x0_2 p25237x2_5
private theorem r25237 : Mixed 25237 25238 := rect_one (certify (K:=261) (blocks:=148) (s:=(-141)) (t:=(-9515)) (by decide +kernel) s25237x0_2 p25237x0_5 (by decide +kernel))
private theorem g25237 : Mixed 25238 25243 := from_sparse (skip_interval (n:=5) (w:=0x2158200602) (by decide +kernel))
private theorem s25243x0_1 : Sum (candidate 25243) 1 192 (-1241) := checked (by decide +kernel)
private theorem s25243x1_2 : Sum (candidate 25243) 193 69 1176 := checked (by decide +kernel)
private theorem s25243x0_2 : Sum (candidate 25243) 1 261 (-65) := join (a:=1) (n:=192) (m:=69) (z:=(-1241)) (w:=1176) s25243x0_1 s25243x1_2
private theorem p25243x0_1 : Sum (page 25243) 0 32 36475 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25243x1_2 : Sum (page 25243) 32 32 (-29422) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25243x0_2 : Sum (page 25243) 0 64 7053 := join (a:=0) (n:=32) (m:=32) (z:=36475) (w:=(-29422)) p25243x0_1 p25243x1_2
private theorem p25243x2_3 : Sum (page 25243) 64 32 (-37475) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25243x3_4 : Sum (page 25243) 96 32 26567 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25243x4_5 : Sum (page 25243) 128 20 (-5736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25243x3_5 : Sum (page 25243) 96 52 20831 := join (a:=96) (n:=32) (m:=20) (z:=26567) (w:=(-5736)) p25243x3_4 p25243x4_5
private theorem p25243x2_5 : Sum (page 25243) 64 84 (-16644) := join (a:=64) (n:=32) (m:=52) (z:=(-37475)) (w:=20831) p25243x2_3 p25243x3_5
private theorem p25243x0_5 : Sum (page 25243) 0 148 (-9591) := join (a:=0) (n:=64) (m:=84) (z:=7053) (w:=(-16644)) p25243x0_2 p25243x2_5
private theorem r25243 : Mixed 25243 25244 := rect_one (certify (K:=261) (blocks:=148) (s:=(-65)) (t:=(-9591)) (by decide +kernel) s25243x0_2 p25243x0_5 (by decide +kernel))
private theorem g25243 : Mixed 25244 25247 := from_sparse (skip_interval (n:=3) (w:=0x83604) (by decide +kernel))
private theorem s25247x0_1 : Sum (candidate 25247) 1 192 (-1166) := checked (by decide +kernel)
private theorem s25247x1_2 : Sum (candidate 25247) 193 69 1115 := checked (by decide +kernel)
private theorem s25247x0_2 : Sum (candidate 25247) 1 261 (-51) := join (a:=1) (n:=192) (m:=69) (z:=(-1166)) (w:=1115) s25247x0_1 s25247x1_2
private theorem p25247x0_1 : Sum (page 25247) 0 32 36450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25247x1_2 : Sum (page 25247) 32 32 (-29402) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25247x0_2 : Sum (page 25247) 0 64 7048 := join (a:=0) (n:=32) (m:=32) (z:=36450) (w:=(-29402)) p25247x0_1 p25247x1_2
private theorem p25247x2_3 : Sum (page 25247) 64 32 (-37478) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25247x3_4 : Sum (page 25247) 96 32 26585 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25247x4_5 : Sum (page 25247) 128 20 (-5760) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25247x3_5 : Sum (page 25247) 96 52 20825 := join (a:=96) (n:=32) (m:=20) (z:=26585) (w:=(-5760)) p25247x3_4 p25247x4_5
private theorem p25247x2_5 : Sum (page 25247) 64 84 (-16653) := join (a:=64) (n:=32) (m:=52) (z:=(-37478)) (w:=20825) p25247x2_3 p25247x3_5
private theorem p25247x0_5 : Sum (page 25247) 0 148 (-9605) := join (a:=0) (n:=64) (m:=84) (z:=7048) (w:=(-16653)) p25247x0_2 p25247x2_5
private theorem r25247 : Mixed 25247 25248 := rect_one (certify (K:=261) (blocks:=148) (s:=(-51)) (t:=(-9605)) (by decide +kernel) s25247x0_2 p25247x0_5 (by decide +kernel))
private theorem g25247 : Mixed 25248 25253 := from_sparse (skip_interval (n:=5) (w:=0x4018080e20) (by decide +kernel))
private theorem s25253x0_1 : Sum (candidate 25253) 1 192 (-1164) := checked (by decide +kernel)
private theorem s25253x1_2 : Sum (candidate 25253) 193 69 1059 := checked (by decide +kernel)
private theorem s25253x0_2 : Sum (candidate 25253) 1 261 (-105) := join (a:=1) (n:=192) (m:=69) (z:=(-1164)) (w:=1059) s25253x0_1 s25253x1_2
private theorem p25253x0_1 : Sum (page 25253) 0 32 36482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25253x1_2 : Sum (page 25253) 32 32 (-29396) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25253x0_2 : Sum (page 25253) 0 64 7086 := join (a:=0) (n:=32) (m:=32) (z:=36482) (w:=(-29396)) p25253x0_1 p25253x1_2
private theorem p25253x2_3 : Sum (page 25253) 64 32 (-37497) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25253x3_4 : Sum (page 25253) 96 32 26606 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25253x4_5 : Sum (page 25253) 128 20 (-5746) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25253x3_5 : Sum (page 25253) 96 52 20860 := join (a:=96) (n:=32) (m:=20) (z:=26606) (w:=(-5746)) p25253x3_4 p25253x4_5
private theorem p25253x2_5 : Sum (page 25253) 64 84 (-16637) := join (a:=64) (n:=32) (m:=52) (z:=(-37497)) (w:=20860) p25253x2_3 p25253x3_5
private theorem p25253x0_5 : Sum (page 25253) 0 148 (-9551) := join (a:=0) (n:=64) (m:=84) (z:=7086) (w:=(-16637)) p25253x0_2 p25253x2_5
private theorem r25253 : Mixed 25253 25254 := rect_one (certify (K:=261) (blocks:=148) (s:=(-105)) (t:=(-9551)) (by decide +kernel) s25253x0_2 p25253x0_5 (by decide +kernel))
private theorem g25253 : Mixed 25254 25261 := from_sparse (skip_interval (n:=7) (w:=0x101a02018200a02) (by decide +kernel))
private theorem s25261x0_1 : Sum (candidate 25261) 1 192 (-1226) := checked (by decide +kernel)
private theorem s25261x1_2 : Sum (candidate 25261) 193 69 1121 := checked (by decide +kernel)
private theorem s25261x0_2 : Sum (candidate 25261) 1 261 (-105) := join (a:=1) (n:=192) (m:=69) (z:=(-1226)) (w:=1121) s25261x0_1 s25261x1_2
private theorem p25261x0_1 : Sum (page 25261) 0 32 36410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25261x1_2 : Sum (page 25261) 32 32 (-29337) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25261x0_2 : Sum (page 25261) 0 64 7073 := join (a:=0) (n:=32) (m:=32) (z:=36410) (w:=(-29337)) p25261x0_1 p25261x1_2
private theorem p25261x2_3 : Sum (page 25261) 64 32 (-37499) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25261x3_4 : Sum (page 25261) 96 32 26614 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25261x4_5 : Sum (page 25261) 128 20 (-5739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25261x3_5 : Sum (page 25261) 96 52 20875 := join (a:=96) (n:=32) (m:=20) (z:=26614) (w:=(-5739)) p25261x3_4 p25261x4_5
private theorem p25261x2_5 : Sum (page 25261) 64 84 (-16624) := join (a:=64) (n:=32) (m:=52) (z:=(-37499)) (w:=20875) p25261x2_3 p25261x3_5
private theorem p25261x0_5 : Sum (page 25261) 0 148 (-9551) := join (a:=0) (n:=64) (m:=84) (z:=7073) (w:=(-16624)) p25261x0_2 p25261x2_5
private theorem r25261 : Mixed 25261 25262 := rect_one (certify (K:=261) (blocks:=148) (s:=(-105)) (t:=(-9551)) (by decide +kernel) s25261x0_2 p25261x0_5 (by decide +kernel))
private theorem g25261 : Mixed 25262 25301 := from_sparse (skip_interval (n:=39) (w:=0x103602148400a02018100e020982006020281106020490022020381006023f8204a02018101602028401202) (by decide +kernel))
private theorem s25301x0_1 : Sum (candidate 25301) 1 192 (-1443) := checked (by decide +kernel)
private theorem s25301x1_2 : Sum (candidate 25301) 193 68 1305 := checked (by decide +kernel)
private theorem s25301x0_2 : Sum (candidate 25301) 1 260 (-138) := join (a:=1) (n:=192) (m:=68) (z:=(-1443)) (w:=1305) s25301x0_1 s25301x1_2
private theorem p25301x0_1 : Sum (page 25301) 0 32 36406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25301x1_2 : Sum (page 25301) 32 32 (-29318) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25301x0_2 : Sum (page 25301) 0 64 7088 := join (a:=0) (n:=32) (m:=32) (z:=36406) (w:=(-29318)) p25301x0_1 p25301x1_2
private theorem p25301x2_3 : Sum (page 25301) 64 32 (-37400) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25301x3_4 : Sum (page 25301) 96 32 26537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25301x4_5 : Sum (page 25301) 128 20 (-5706) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25301x3_5 : Sum (page 25301) 96 52 20831 := join (a:=96) (n:=32) (m:=20) (z:=26537) (w:=(-5706)) p25301x3_4 p25301x4_5
private theorem p25301x2_5 : Sum (page 25301) 64 84 (-16569) := join (a:=64) (n:=32) (m:=52) (z:=(-37400)) (w:=20831) p25301x2_3 p25301x3_5
private theorem p25301x0_5 : Sum (page 25301) 0 148 (-9481) := join (a:=0) (n:=64) (m:=84) (z:=7088) (w:=(-16569)) p25301x0_2 p25301x2_5
private theorem r25301 : Mixed 25301 25302 := rect_one (certify (K:=260) (blocks:=148) (s:=(-138)) (t:=(-9481)) (by decide +kernel) s25301x0_2 p25301x0_5 (by decide +kernel))
private theorem g25301 : Mixed 25302 25303 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s25303x0_1 : Sum (candidate 25303) 1 192 (-1488) := checked (by decide +kernel)
private theorem s25303x1_2 : Sum (candidate 25303) 193 68 1321 := checked (by decide +kernel)
private theorem s25303x0_2 : Sum (candidate 25303) 1 260 (-167) := join (a:=1) (n:=192) (m:=68) (z:=(-1488)) (w:=1321) s25303x0_1 s25303x1_2
private theorem p25303x0_1 : Sum (page 25303) 0 32 36451 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25303x1_2 : Sum (page 25303) 32 32 (-29319) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25303x0_2 : Sum (page 25303) 0 64 7132 := join (a:=0) (n:=32) (m:=32) (z:=36451) (w:=(-29319)) p25303x0_1 p25303x1_2
private theorem p25303x2_3 : Sum (page 25303) 64 32 (-37392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25303x3_4 : Sum (page 25303) 96 32 26527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25303x4_5 : Sum (page 25303) 128 20 (-5719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25303x3_5 : Sum (page 25303) 96 52 20808 := join (a:=96) (n:=32) (m:=20) (z:=26527) (w:=(-5719)) p25303x3_4 p25303x4_5
private theorem p25303x2_5 : Sum (page 25303) 64 84 (-16584) := join (a:=64) (n:=32) (m:=52) (z:=(-37392)) (w:=20808) p25303x2_3 p25303x3_5
private theorem p25303x0_5 : Sum (page 25303) 0 148 (-9452) := join (a:=0) (n:=64) (m:=84) (z:=7132) (w:=(-16584)) p25303x0_2 p25303x2_5
private theorem r25303 : Mixed 25303 25304 := rect_one (certify (K:=260) (blocks:=148) (s:=(-167)) (t:=(-9452)) (by decide +kernel) s25303x0_2 p25303x0_5 (by decide +kernel))
private theorem g25303 : Mixed 25304 25307 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s25307x0_1 : Sum (candidate 25307) 1 192 (-1442) := checked (by decide +kernel)
private theorem s25307x1_2 : Sum (candidate 25307) 193 68 1349 := checked (by decide +kernel)
private theorem s25307x0_2 : Sum (candidate 25307) 1 260 (-93) := join (a:=1) (n:=192) (m:=68) (z:=(-1442)) (w:=1349) s25307x0_1 s25307x1_2
private theorem p25307x0_1 : Sum (page 25307) 0 32 36421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25307x1_2 : Sum (page 25307) 32 32 (-29342) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25307x0_2 : Sum (page 25307) 0 64 7079 := join (a:=0) (n:=32) (m:=32) (z:=36421) (w:=(-29342)) p25307x0_1 p25307x1_2
private theorem p25307x2_3 : Sum (page 25307) 64 32 (-37364) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25307x3_4 : Sum (page 25307) 96 32 26489 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25307x4_5 : Sum (page 25307) 128 20 (-5730) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25307x3_5 : Sum (page 25307) 96 52 20759 := join (a:=96) (n:=32) (m:=20) (z:=26489) (w:=(-5730)) p25307x3_4 p25307x4_5
private theorem p25307x2_5 : Sum (page 25307) 64 84 (-16605) := join (a:=64) (n:=32) (m:=52) (z:=(-37364)) (w:=20759) p25307x2_3 p25307x3_5
private theorem p25307x0_5 : Sum (page 25307) 0 148 (-9526) := join (a:=0) (n:=64) (m:=84) (z:=7079) (w:=(-16605)) p25307x0_2 p25307x2_5
private theorem r25307 : Mixed 25307 25308 := rect_one (certify (K:=260) (blocks:=148) (s:=(-93)) (t:=(-9526)) (by decide +kernel) s25307x0_2 p25307x0_5 (by decide +kernel))
private theorem g25307 : Mixed 25308 25309 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s25309x0_1 : Sum (candidate 25309) 1 192 (-1353) := checked (by decide +kernel)
private theorem s25309x1_2 : Sum (candidate 25309) 193 68 1326 := checked (by decide +kernel)
private theorem s25309x0_2 : Sum (candidate 25309) 1 260 (-27) := join (a:=1) (n:=192) (m:=68) (z:=(-1353)) (w:=1326) s25309x0_1 s25309x1_2
private theorem p25309x0_1 : Sum (page 25309) 0 32 36370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25309x1_2 : Sum (page 25309) 32 32 (-29348) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25309x0_2 : Sum (page 25309) 0 64 7022 := join (a:=0) (n:=32) (m:=32) (z:=36370) (w:=(-29348)) p25309x0_1 p25309x1_2
private theorem p25309x2_3 : Sum (page 25309) 64 32 (-37385) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25309x3_4 : Sum (page 25309) 96 32 26482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25309x4_5 : Sum (page 25309) 128 20 (-5711) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25309x3_5 : Sum (page 25309) 96 52 20771 := join (a:=96) (n:=32) (m:=20) (z:=26482) (w:=(-5711)) p25309x3_4 p25309x4_5
private theorem p25309x2_5 : Sum (page 25309) 64 84 (-16614) := join (a:=64) (n:=32) (m:=52) (z:=(-37385)) (w:=20771) p25309x2_3 p25309x3_5
private theorem p25309x0_5 : Sum (page 25309) 0 148 (-9592) := join (a:=0) (n:=64) (m:=84) (z:=7022) (w:=(-16614)) p25309x0_2 p25309x2_5
private theorem r25309 : Mixed 25309 25310 := rect_one (certify (K:=260) (blocks:=148) (s:=(-27)) (t:=(-9592)) (by decide +kernel) s25309x0_2 p25309x0_5 (by decide +kernel))
private theorem g25309 : Mixed 25310 25321 := from_sparse (skip_interval (n:=11) (w:=0x200e02048100a02088800602) (by decide +kernel))
private theorem s25321x0_1 : Sum (candidate 25321) 1 192 (-1355) := checked (by decide +kernel)
private theorem s25321x1_2 : Sum (candidate 25321) 193 68 1241 := checked (by decide +kernel)
private theorem s25321x0_2 : Sum (candidate 25321) 1 260 (-114) := join (a:=1) (n:=192) (m:=68) (z:=(-1355)) (w:=1241) s25321x0_1 s25321x1_2
private theorem p25321x0_1 : Sum (page 25321) 0 32 36390 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25321x1_2 : Sum (page 25321) 32 32 (-29300) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25321x0_2 : Sum (page 25321) 0 64 7090 := join (a:=0) (n:=32) (m:=32) (z:=36390) (w:=(-29300)) p25321x0_1 p25321x1_2
private theorem p25321x2_3 : Sum (page 25321) 64 32 (-37432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25321x3_4 : Sum (page 25321) 96 32 26533 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25321x4_5 : Sum (page 25321) 128 20 (-5696) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25321x3_5 : Sum (page 25321) 96 52 20837 := join (a:=96) (n:=32) (m:=20) (z:=26533) (w:=(-5696)) p25321x3_4 p25321x4_5
private theorem p25321x2_5 : Sum (page 25321) 64 84 (-16595) := join (a:=64) (n:=32) (m:=52) (z:=(-37432)) (w:=20837) p25321x2_3 p25321x3_5
private theorem p25321x0_5 : Sum (page 25321) 0 148 (-9505) := join (a:=0) (n:=64) (m:=84) (z:=7090) (w:=(-16595)) p25321x0_2 p25321x2_5
private theorem r25321 : Mixed 25321 25322 := rect_one (certify (K:=260) (blocks:=148) (s:=(-114)) (t:=(-9505)) (by decide +kernel) s25321x0_2 p25321x0_5 (by decide +kernel))
private theorem g25321 : Mixed 25322 25339 := from_sparse (skip_interval (n:=17) (w:=0x20682012021881092020184026020c8100602) (by decide +kernel))
private theorem s25339x0_1 : Sum (candidate 25339) 1 192 (-1274) := checked (by decide +kernel)
private theorem s25339x1_2 : Sum (candidate 25339) 193 68 1209 := checked (by decide +kernel)
private theorem s25339x0_2 : Sum (candidate 25339) 1 260 (-65) := join (a:=1) (n:=192) (m:=68) (z:=(-1274)) (w:=1209) s25339x0_1 s25339x1_2
private theorem p25339x0_1 : Sum (page 25339) 0 32 36310 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25339x1_2 : Sum (page 25339) 32 32 (-29276) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25339x0_2 : Sum (page 25339) 0 64 7034 := join (a:=0) (n:=32) (m:=32) (z:=36310) (w:=(-29276)) p25339x0_1 p25339x1_2
private theorem p25339x2_3 : Sum (page 25339) 64 32 (-37458) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25339x3_4 : Sum (page 25339) 96 32 26597 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25339x4_5 : Sum (page 25339) 128 20 (-5727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25339x3_5 : Sum (page 25339) 96 52 20870 := join (a:=96) (n:=32) (m:=20) (z:=26597) (w:=(-5727)) p25339x3_4 p25339x4_5
private theorem p25339x2_5 : Sum (page 25339) 64 84 (-16588) := join (a:=64) (n:=32) (m:=52) (z:=(-37458)) (w:=20870) p25339x2_3 p25339x3_5
private theorem p25339x0_5 : Sum (page 25339) 0 148 (-9554) := join (a:=0) (n:=64) (m:=84) (z:=7034) (w:=(-16588)) p25339x0_2 p25339x2_5
private theorem r25339 : Mixed 25339 25340 := rect_one (certify (K:=260) (blocks:=148) (s:=(-65)) (t:=(-9554)) (by decide +kernel) s25339x0_2 p25339x0_5 (by decide +kernel))
private theorem g25339 : Mixed 25340 25343 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s25343x0_1 : Sum (candidate 25343) 1 192 (-1325) := checked (by decide +kernel)
private theorem s25343x1_2 : Sum (candidate 25343) 193 68 1183 := checked (by decide +kernel)
private theorem s25343x0_2 : Sum (candidate 25343) 1 260 (-142) := join (a:=1) (n:=192) (m:=68) (z:=(-1325)) (w:=1183) s25343x0_1 s25343x1_2
private theorem p25343x0_1 : Sum (page 25343) 0 32 36365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25343x1_2 : Sum (page 25343) 32 32 (-29274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25343x0_2 : Sum (page 25343) 0 64 7091 := join (a:=0) (n:=32) (m:=32) (z:=36365) (w:=(-29274)) p25343x0_1 p25343x1_2
private theorem p25343x2_3 : Sum (page 25343) 64 32 (-37457) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25343x3_4 : Sum (page 25343) 96 32 26613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25343x4_5 : Sum (page 25343) 128 20 (-5724) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25343x3_5 : Sum (page 25343) 96 52 20889 := join (a:=96) (n:=32) (m:=20) (z:=26613) (w:=(-5724)) p25343x3_4 p25343x4_5
private theorem p25343x2_5 : Sum (page 25343) 64 84 (-16568) := join (a:=64) (n:=32) (m:=52) (z:=(-37457)) (w:=20889) p25343x2_3 p25343x3_5
private theorem p25343x0_5 : Sum (page 25343) 0 148 (-9477) := join (a:=0) (n:=64) (m:=84) (z:=7091) (w:=(-16568)) p25343x0_2 p25343x2_5
private theorem r25343 : Mixed 25343 25344 := rect_one (certify (K:=260) (blocks:=148) (s:=(-142)) (t:=(-9477)) (by decide +kernel) s25343x0_2 p25343x0_5 (by decide +kernel))
private theorem g25343 : Mixed 25344 25349 := from_sparse (skip_interval (n:=5) (w:=0x4018080a63) (by decide +kernel))
private theorem s25349x0_1 : Sum (candidate 25349) 1 192 (-1333) := checked (by decide +kernel)
private theorem s25349x1_2 : Sum (candidate 25349) 193 68 1104 := checked (by decide +kernel)
private theorem s25349x0_2 : Sum (candidate 25349) 1 260 (-229) := join (a:=1) (n:=192) (m:=68) (z:=(-1333)) (w:=1104) s25349x0_1 s25349x1_2
private theorem p25349x0_1 : Sum (page 25349) 0 32 36324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25349x1_2 : Sum (page 25349) 32 32 (-29271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25349x0_2 : Sum (page 25349) 0 64 7053 := join (a:=0) (n:=32) (m:=32) (z:=36324) (w:=(-29271)) p25349x0_1 p25349x1_2
private theorem p25349x2_3 : Sum (page 25349) 64 32 (-37334) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25349x3_4 : Sum (page 25349) 96 32 26584 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25349x4_5 : Sum (page 25349) 128 20 (-5693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25349x3_5 : Sum (page 25349) 96 52 20891 := join (a:=96) (n:=32) (m:=20) (z:=26584) (w:=(-5693)) p25349x3_4 p25349x4_5
private theorem p25349x2_5 : Sum (page 25349) 64 84 (-16443) := join (a:=64) (n:=32) (m:=52) (z:=(-37334)) (w:=20891) p25349x2_3 p25349x3_5
private theorem p25349x0_5 : Sum (page 25349) 0 148 (-9390) := join (a:=0) (n:=64) (m:=84) (z:=7053) (w:=(-16443)) p25349x0_2 p25349x2_5
private theorem r25349 : Mixed 25349 25350 := rect_one (certify (K:=260) (blocks:=148) (s:=(-229)) (t:=(-9390)) (by decide +kernel) s25349x0_2 p25349x0_5 (by decide +kernel))
private theorem g25349 : Mixed 25350 25357 := from_sparse (skip_interval (n:=7) (w:=0x100a0228820ca02) (by decide +kernel))
private theorem s25357x0_1 : Sum (candidate 25357) 1 192 (-1265) := checked (by decide +kernel)
private theorem s25357x1_2 : Sum (candidate 25357) 193 68 1129 := checked (by decide +kernel)
private theorem s25357x0_2 : Sum (candidate 25357) 1 260 (-136) := join (a:=1) (n:=192) (m:=68) (z:=(-1265)) (w:=1129) s25357x0_1 s25357x1_2
private theorem p25357x0_1 : Sum (page 25357) 0 32 36326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25357x1_2 : Sum (page 25357) 32 32 (-29340) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25357x0_2 : Sum (page 25357) 0 64 6986 := join (a:=0) (n:=32) (m:=32) (z:=36326) (w:=(-29340)) p25357x0_1 p25357x1_2
private theorem p25357x2_3 : Sum (page 25357) 64 32 (-37274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25357x3_4 : Sum (page 25357) 96 32 26540 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25357x4_5 : Sum (page 25357) 128 20 (-5735) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25357x3_5 : Sum (page 25357) 96 52 20805 := join (a:=96) (n:=32) (m:=20) (z:=26540) (w:=(-5735)) p25357x3_4 p25357x4_5
private theorem p25357x2_5 : Sum (page 25357) 64 84 (-16469) := join (a:=64) (n:=32) (m:=52) (z:=(-37274)) (w:=20805) p25357x2_3 p25357x3_5
private theorem p25357x0_5 : Sum (page 25357) 0 148 (-9483) := join (a:=0) (n:=64) (m:=84) (z:=6986) (w:=(-16469)) p25357x0_2 p25357x2_5
private theorem r25357 : Mixed 25357 25358 := rect_one (certify (K:=260) (blocks:=148) (s:=(-136)) (t:=(-9483)) (by decide +kernel) s25357x0_2 p25357x0_5 (by decide +kernel))
private theorem g25357 : Mixed 25358 25367 := from_sparse (skip_interval (n:=9) (w:=0x2018101a02038400602) (by decide +kernel))
private theorem s25367x0_1 : Sum (candidate 25367) 1 192 (-1270) := checked (by decide +kernel)
private theorem s25367x1_2 : Sum (candidate 25367) 193 68 1080 := checked (by decide +kernel)
private theorem s25367x0_2 : Sum (candidate 25367) 1 260 (-190) := join (a:=1) (n:=192) (m:=68) (z:=(-1270)) (w:=1080) s25367x0_1 s25367x1_2
private theorem p25367x0_1 : Sum (page 25367) 0 32 36312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25367x1_2 : Sum (page 25367) 32 32 (-29135) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25367x0_2 : Sum (page 25367) 0 64 7177 := join (a:=0) (n:=32) (m:=32) (z:=36312) (w:=(-29135)) p25367x0_1 p25367x1_2
private theorem p25367x2_3 : Sum (page 25367) 64 32 (-37292) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25367x3_4 : Sum (page 25367) 96 32 26420 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25367x4_5 : Sum (page 25367) 128 20 (-5734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25367x3_5 : Sum (page 25367) 96 52 20686 := join (a:=96) (n:=32) (m:=20) (z:=26420) (w:=(-5734)) p25367x3_4 p25367x4_5
private theorem p25367x2_5 : Sum (page 25367) 64 84 (-16606) := join (a:=64) (n:=32) (m:=52) (z:=(-37292)) (w:=20686) p25367x2_3 p25367x3_5
private theorem p25367x0_5 : Sum (page 25367) 0 148 (-9429) := join (a:=0) (n:=64) (m:=84) (z:=7177) (w:=(-16606)) p25367x0_2 p25367x2_5
private theorem r25367 : Mixed 25367 25368 := rect_one (certify (K:=260) (blocks:=148) (s:=(-190)) (t:=(-9429)) (by decide +kernel) s25367x0_2 p25367x0_5 (by decide +kernel))
private theorem g25367 : Mixed 25368 25373 := from_sparse (skip_interval (n:=5) (w:=0x4048082e08) (by decide +kernel))
private theorem s25373x0_1 : Sum (candidate 25373) 1 192 (-1163) := checked (by decide +kernel)
private theorem s25373x1_2 : Sum (candidate 25373) 193 68 1083 := checked (by decide +kernel)
private theorem s25373x0_2 : Sum (candidate 25373) 1 260 (-80) := join (a:=1) (n:=192) (m:=68) (z:=(-1163)) (w:=1083) s25373x0_1 s25373x1_2
private theorem p25373x0_1 : Sum (page 25373) 0 32 36274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25373x1_2 : Sum (page 25373) 32 32 (-29205) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25373x0_2 : Sum (page 25373) 0 64 7069 := join (a:=0) (n:=32) (m:=32) (z:=36274) (w:=(-29205)) p25373x0_1 p25373x1_2
private theorem p25373x2_3 : Sum (page 25373) 64 32 (-37327) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25373x3_4 : Sum (page 25373) 96 32 26409 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25373x4_5 : Sum (page 25373) 128 20 (-5690) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25373x3_5 : Sum (page 25373) 96 52 20719 := join (a:=96) (n:=32) (m:=20) (z:=26409) (w:=(-5690)) p25373x3_4 p25373x4_5
private theorem p25373x2_5 : Sum (page 25373) 64 84 (-16608) := join (a:=64) (n:=32) (m:=52) (z:=(-37327)) (w:=20719) p25373x2_3 p25373x3_5
private theorem p25373x0_5 : Sum (page 25373) 0 148 (-9539) := join (a:=0) (n:=64) (m:=84) (z:=7069) (w:=(-16608)) p25373x0_2 p25373x2_5
private theorem r25373 : Mixed 25373 25374 := rect_one (certify (K:=260) (blocks:=148) (s:=(-80)) (t:=(-9539)) (by decide +kernel) s25373x0_2 p25373x0_5 (by decide +kernel))
private theorem g25373 : Mixed 25374 25391 := from_sparse (skip_interval (n:=17) (w:=0x2048106a0202820060208810520201880fa02) (by decide +kernel))
private theorem s25391x0_1 : Sum (candidate 25391) 1 192 (-1082) := checked (by decide +kernel)
private theorem s25391x1_2 : Sum (candidate 25391) 193 67 1183 := checked (by decide +kernel)
private theorem s25391x0_2 : Sum (candidate 25391) 1 259 101 := join (a:=1) (n:=192) (m:=67) (z:=(-1082)) (w:=1183) s25391x0_1 s25391x1_2
private theorem p25391x0_1 : Sum (page 25391) 0 32 36263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25391x1_2 : Sum (page 25391) 32 32 (-29270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25391x0_2 : Sum (page 25391) 0 64 6993 := join (a:=0) (n:=32) (m:=32) (z:=36263) (w:=(-29270)) p25391x0_1 p25391x1_2
private theorem p25391x2_3 : Sum (page 25391) 64 32 (-37413) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25391x3_4 : Sum (page 25391) 96 32 26436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25391x4_5 : Sum (page 25391) 128 20 (-5699) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25391x3_5 : Sum (page 25391) 96 52 20737 := join (a:=96) (n:=32) (m:=20) (z:=26436) (w:=(-5699)) p25391x3_4 p25391x4_5
private theorem p25391x2_5 : Sum (page 25391) 64 84 (-16676) := join (a:=64) (n:=32) (m:=52) (z:=(-37413)) (w:=20737) p25391x2_3 p25391x3_5
private theorem p25391x0_5 : Sum (page 25391) 0 148 (-9683) := join (a:=0) (n:=64) (m:=84) (z:=6993) (w:=(-16676)) p25391x0_2 p25391x2_5
private theorem r25391 : Mixed 25391 25392 := rect_one (certify (K:=259) (blocks:=148) (s:=101) (t:=(-9683)) (by decide +kernel) s25391x0_2 p25391x0_5 (by decide +kernel))
private theorem g25391 : Mixed 25392 25409 := from_sparse (skip_interval (n:=17) (w:=0x400d8080a0403808060805808da04018088610) (by decide +kernel))
private theorem s25409x0_1 : Sum (candidate 25409) 1 192 (-1465) := checked (by decide +kernel)
private theorem s25409x1_2 : Sum (candidate 25409) 193 67 1192 := checked (by decide +kernel)
private theorem s25409x0_2 : Sum (candidate 25409) 1 259 (-273) := join (a:=1) (n:=192) (m:=67) (z:=(-1465)) (w:=1192) s25409x0_1 s25409x1_2
private theorem p25409x0_1 : Sum (page 25409) 0 32 36250 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25409x1_2 : Sum (page 25409) 32 32 (-29139) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25409x0_2 : Sum (page 25409) 0 64 7111 := join (a:=0) (n:=32) (m:=32) (z:=36250) (w:=(-29139)) p25409x0_1 p25409x1_2
private theorem p25409x2_3 : Sum (page 25409) 64 32 (-37277) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25409x3_4 : Sum (page 25409) 96 32 26552 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25409x4_5 : Sum (page 25409) 128 20 (-5695) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25409x3_5 : Sum (page 25409) 96 52 20857 := join (a:=96) (n:=32) (m:=20) (z:=26552) (w:=(-5695)) p25409x3_4 p25409x4_5
private theorem p25409x2_5 : Sum (page 25409) 64 84 (-16420) := join (a:=64) (n:=32) (m:=52) (z:=(-37277)) (w:=20857) p25409x2_3 p25409x3_5
private theorem p25409x0_5 : Sum (page 25409) 0 148 (-9309) := join (a:=0) (n:=64) (m:=84) (z:=7111) (w:=(-16420)) p25409x0_2 p25409x2_5
private theorem r25409 : Mixed 25409 25410 := rect_one (certify (K:=259) (blocks:=148) (s:=(-273)) (t:=(-9309)) (by decide +kernel) s25409x0_2 p25409x0_5 (by decide +kernel))
private theorem g25409 : Mixed 25410 25411 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s25411x0_1 : Sum (candidate 25411) 1 192 (-1516) := checked (by decide +kernel)
private theorem s25411x1_2 : Sum (candidate 25411) 193 67 1213 := checked (by decide +kernel)
private theorem s25411x0_2 : Sum (candidate 25411) 1 259 (-303) := join (a:=1) (n:=192) (m:=67) (z:=(-1516)) (w:=1213) s25411x0_1 s25411x1_2
private theorem p25411x0_1 : Sum (page 25411) 0 32 36275 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25411x1_2 : Sum (page 25411) 32 32 (-29202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25411x0_2 : Sum (page 25411) 0 64 7073 := join (a:=0) (n:=32) (m:=32) (z:=36275) (w:=(-29202)) p25411x0_1 p25411x1_2
private theorem p25411x2_3 : Sum (page 25411) 64 32 (-37221) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25411x3_4 : Sum (page 25411) 96 32 26566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25411x4_5 : Sum (page 25411) 128 20 (-5697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25411x3_5 : Sum (page 25411) 96 52 20869 := join (a:=96) (n:=32) (m:=20) (z:=26566) (w:=(-5697)) p25411x3_4 p25411x4_5
private theorem p25411x2_5 : Sum (page 25411) 64 84 (-16352) := join (a:=64) (n:=32) (m:=52) (z:=(-37221)) (w:=20869) p25411x2_3 p25411x3_5
private theorem p25411x0_5 : Sum (page 25411) 0 148 (-9279) := join (a:=0) (n:=64) (m:=84) (z:=7073) (w:=(-16352)) p25411x0_2 p25411x2_5
private theorem r25411 : Mixed 25411 25412 := rect_one (certify (K:=259) (blocks:=148) (s:=(-303)) (t:=(-9279)) (by decide +kernel) s25411x0_2 p25411x0_5 (by decide +kernel))
private theorem g25411 : Mixed 25412 25423 := from_sparse (skip_interval (n:=11) (w:=0x81604018080e08028080604) (by decide +kernel))
private theorem s25423x0_1 : Sum (candidate 25423) 1 192 (-1434) := checked (by decide +kernel)
private theorem s25423x1_2 : Sum (candidate 25423) 193 69 1199 := checked (by decide +kernel)
private theorem s25423x0_2 : Sum (candidate 25423) 1 261 (-235) := join (a:=1) (n:=192) (m:=69) (z:=(-1434)) (w:=1199) s25423x0_1 s25423x1_2
private theorem p25423x0_1 : Sum (page 25423) 0 32 36221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25423x1_2 : Sum (page 25423) 32 32 (-29219) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25423x0_2 : Sum (page 25423) 0 64 7002 := join (a:=0) (n:=32) (m:=32) (z:=36221) (w:=(-29219)) p25423x0_1 p25423x1_2
private theorem p25423x2_3 : Sum (page 25423) 64 32 (-37191) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25423x3_4 : Sum (page 25423) 96 32 26459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25423x4_5 : Sum (page 25423) 128 19 (-9606) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25423x3_5 : Sum (page 25423) 96 51 16853 := join (a:=96) (n:=32) (m:=19) (z:=26459) (w:=(-9606)) p25423x3_4 p25423x4_5
private theorem p25423x2_5 : Sum (page 25423) 64 83 (-20338) := join (a:=64) (n:=32) (m:=51) (z:=(-37191)) (w:=16853) p25423x2_3 p25423x3_5
private theorem p25423x0_5 : Sum (page 25423) 0 147 (-13336) := join (a:=0) (n:=64) (m:=83) (z:=7002) (w:=(-20338)) p25423x0_2 p25423x2_5
private theorem r25423 : Mixed 25423 25424 := rect_one (certify (K:=261) (blocks:=147) (s:=(-235)) (t:=(-13336)) (by decide +kernel) s25423x0_2 p25423x0_5 (by decide +kernel))
private theorem g25423 : Mixed 25424 25439 := from_sparse (skip_interval (n:=15) (w:=0x80604028083a08018087604178081210) (by decide +kernel))
private theorem s25439x0_1 : Sum (candidate 25439) 1 192 (-1313) := checked (by decide +kernel)
private theorem s25439x1_2 : Sum (candidate 25439) 193 69 1147 := checked (by decide +kernel)
private theorem s25439x0_2 : Sum (candidate 25439) 1 261 (-166) := join (a:=1) (n:=192) (m:=69) (z:=(-1313)) (w:=1147) s25439x0_1 s25439x1_2
private theorem p25439x0_1 : Sum (page 25439) 0 32 36152 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25439x1_2 : Sum (page 25439) 32 32 (-29135) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25439x0_2 : Sum (page 25439) 0 64 7017 := join (a:=0) (n:=32) (m:=32) (z:=36152) (w:=(-29135)) p25439x0_1 p25439x1_2
private theorem p25439x2_3 : Sum (page 25439) 64 32 (-37242) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25439x3_4 : Sum (page 25439) 96 32 26402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25439x4_5 : Sum (page 25439) 128 19 (-9582) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25439x3_5 : Sum (page 25439) 96 51 16820 := join (a:=96) (n:=32) (m:=19) (z:=26402) (w:=(-9582)) p25439x3_4 p25439x4_5
private theorem p25439x2_5 : Sum (page 25439) 64 83 (-20422) := join (a:=64) (n:=32) (m:=51) (z:=(-37242)) (w:=16820) p25439x2_3 p25439x3_5
private theorem p25439x0_5 : Sum (page 25439) 0 147 (-13405) := join (a:=0) (n:=64) (m:=83) (z:=7017) (w:=(-20422)) p25439x0_2 p25439x2_5
private theorem r25439 : Mixed 25439 25440 := rect_one (certify (K:=261) (blocks:=147) (s:=(-166)) (t:=(-13405)) (by decide +kernel) s25439x0_2 p25439x0_5 (by decide +kernel))
private theorem g25439 : Mixed 25440 25447 := from_sparse (skip_interval (n:=7) (w:=0x80a04048081a20) (by decide +kernel))
private theorem s25447x0_1 : Sum (candidate 25447) 1 192 (-1148) := checked (by decide +kernel)
private theorem s25447x1_2 : Sum (candidate 25447) 193 69 1042 := checked (by decide +kernel)
private theorem s25447x0_2 : Sum (candidate 25447) 1 261 (-106) := join (a:=1) (n:=192) (m:=69) (z:=(-1148)) (w:=1042) s25447x0_1 s25447x1_2
private theorem p25447x0_1 : Sum (page 25447) 0 32 36258 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25447x1_2 : Sum (page 25447) 32 32 (-29146) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25447x0_2 : Sum (page 25447) 0 64 7112 := join (a:=0) (n:=32) (m:=32) (z:=36258) (w:=(-29146)) p25447x0_1 p25447x1_2
private theorem p25447x2_3 : Sum (page 25447) 64 32 (-37278) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25447x3_4 : Sum (page 25447) 96 32 26286 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25447x4_5 : Sum (page 25447) 128 19 (-9585) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25447x3_5 : Sum (page 25447) 96 51 16701 := join (a:=96) (n:=32) (m:=19) (z:=26286) (w:=(-9585)) p25447x3_4 p25447x4_5
private theorem p25447x2_5 : Sum (page 25447) 64 83 (-20577) := join (a:=64) (n:=32) (m:=51) (z:=(-37278)) (w:=16701) p25447x2_3 p25447x3_5
private theorem p25447x0_5 : Sum (page 25447) 0 147 (-13465) := join (a:=0) (n:=64) (m:=83) (z:=7112) (w:=(-20577)) p25447x0_2 p25447x2_5
private theorem r25447 : Mixed 25447 25448 := rect_one (certify (K:=261) (blocks:=147) (s:=(-106)) (t:=(-13465)) (by decide +kernel) s25447x0_2 p25447x0_5 (by decide +kernel))
private theorem g25447 : Mixed 25448 25453 := from_sparse (skip_interval (n:=5) (w:=0x40f8080608) (by decide +kernel))
private theorem s25453x0_1 : Sum (candidate 25453) 1 192 (-1132) := checked (by decide +kernel)
private theorem s25453x1_2 : Sum (candidate 25453) 193 69 1064 := checked (by decide +kernel)
private theorem s25453x0_2 : Sum (candidate 25453) 1 261 (-68) := join (a:=1) (n:=192) (m:=69) (z:=(-1132)) (w:=1064) s25453x0_1 s25453x1_2
private theorem p25453x0_1 : Sum (page 25453) 0 32 36168 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25453x1_2 : Sum (page 25453) 32 32 (-29130) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25453x0_2 : Sum (page 25453) 0 64 7038 := join (a:=0) (n:=32) (m:=32) (z:=36168) (w:=(-29130)) p25453x0_1 p25453x1_2
private theorem p25453x2_3 : Sum (page 25453) 64 32 (-37269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25453x3_4 : Sum (page 25453) 96 32 26336 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25453x4_5 : Sum (page 25453) 128 19 (-9608) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25453x3_5 : Sum (page 25453) 96 51 16728 := join (a:=96) (n:=32) (m:=19) (z:=26336) (w:=(-9608)) p25453x3_4 p25453x4_5
private theorem p25453x2_5 : Sum (page 25453) 64 83 (-20541) := join (a:=64) (n:=32) (m:=51) (z:=(-37269)) (w:=16728) p25453x2_3 p25453x3_5
private theorem p25453x0_5 : Sum (page 25453) 0 147 (-13503) := join (a:=0) (n:=64) (m:=83) (z:=7038) (w:=(-20541)) p25453x0_2 p25453x2_5
private theorem r25453 : Mixed 25453 25454 := rect_one (certify (K:=261) (blocks:=147) (s:=(-68)) (t:=(-13503)) (by decide +kernel) s25453x0_2 p25453x0_5 (by decide +kernel))
private theorem g25453 : Mixed 25454 25457 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s25457x0_1 : Sum (candidate 25457) 1 192 (-1136) := checked (by decide +kernel)
private theorem s25457x1_2 : Sum (candidate 25457) 193 68 1139 := checked (by decide +kernel)
private theorem s25457x0_2 : Sum (candidate 25457) 1 260 3 := join (a:=1) (n:=192) (m:=68) (z:=(-1136)) (w:=1139) s25457x0_1 s25457x1_2
private theorem p25457x0_1 : Sum (page 25457) 0 32 36150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25457x1_2 : Sum (page 25457) 32 32 (-29156) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25457x0_2 : Sum (page 25457) 0 64 6994 := join (a:=0) (n:=32) (m:=32) (z:=36150) (w:=(-29156)) p25457x0_1 p25457x1_2
private theorem p25457x2_3 : Sum (page 25457) 64 32 (-37247) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25457x3_4 : Sum (page 25457) 96 32 26361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25457x4_5 : Sum (page 25457) 128 19 (-9630) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25457x3_5 : Sum (page 25457) 96 51 16731 := join (a:=96) (n:=32) (m:=19) (z:=26361) (w:=(-9630)) p25457x3_4 p25457x4_5
private theorem p25457x2_5 : Sum (page 25457) 64 83 (-20516) := join (a:=64) (n:=32) (m:=51) (z:=(-37247)) (w:=16731) p25457x2_3 p25457x3_5
private theorem p25457x0_5 : Sum (page 25457) 0 147 (-13522) := join (a:=0) (n:=64) (m:=83) (z:=6994) (w:=(-20516)) p25457x0_2 p25457x2_5
private theorem r25457 : Mixed 25457 25458 := rect_one (certify (K:=260) (blocks:=147) (s:=3) (t:=(-13522)) (by decide +kernel) s25457x0_2 p25457x0_5 (by decide +kernel))
private theorem g25457 : Mixed 25458 25463 := from_sparse (skip_interval (n:=5) (w:=0x20d8100e02) (by decide +kernel))
private theorem s25463x0_1 : Sum (candidate 25463) 1 192 (-1123) := checked (by decide +kernel)
private theorem s25463x1_2 : Sum (candidate 25463) 193 68 1068 := checked (by decide +kernel)
private theorem s25463x0_2 : Sum (candidate 25463) 1 260 (-55) := join (a:=1) (n:=192) (m:=68) (z:=(-1123)) (w:=1068) s25463x0_1 s25463x1_2
private theorem p25463x0_1 : Sum (page 25463) 0 32 36218 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25463x1_2 : Sum (page 25463) 32 32 (-29278) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25463x0_2 : Sum (page 25463) 0 64 6940 := join (a:=0) (n:=32) (m:=32) (z:=36218) (w:=(-29278)) p25463x0_1 p25463x1_2
private theorem p25463x2_3 : Sum (page 25463) 64 32 (-37224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25463x3_4 : Sum (page 25463) 96 32 26408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25463x4_5 : Sum (page 25463) 128 19 (-9588) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25463x3_5 : Sum (page 25463) 96 51 16820 := join (a:=96) (n:=32) (m:=19) (z:=26408) (w:=(-9588)) p25463x3_4 p25463x4_5
private theorem p25463x2_5 : Sum (page 25463) 64 83 (-20404) := join (a:=64) (n:=32) (m:=51) (z:=(-37224)) (w:=16820) p25463x2_3 p25463x3_5
private theorem p25463x0_5 : Sum (page 25463) 0 147 (-13464) := join (a:=0) (n:=64) (m:=83) (z:=6940) (w:=(-20404)) p25463x0_2 p25463x2_5
private theorem r25463 : Mixed 25463 25464 := rect_one (certify (K:=260) (blocks:=147) (s:=(-55)) (t:=(-13464)) (by decide +kernel) s25463x0_2 p25463x0_5 (by decide +kernel))
private theorem g25463 : Mixed 25464 25469 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s25469x0_1 : Sum (candidate 25469) 1 192 (-1117) := checked (by decide +kernel)
private theorem s25469x1_2 : Sum (candidate 25469) 193 68 996 := checked (by decide +kernel)
private theorem s25469x0_2 : Sum (candidate 25469) 1 260 (-121) := join (a:=1) (n:=192) (m:=68) (z:=(-1117)) (w:=996) s25469x0_1 s25469x1_2
private theorem p25469x0_1 : Sum (page 25469) 0 32 36158 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25469x1_2 : Sum (page 25469) 32 32 (-29111) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25469x0_2 : Sum (page 25469) 0 64 7047 := join (a:=0) (n:=32) (m:=32) (z:=36158) (w:=(-29111)) p25469x0_1 p25469x1_2
private theorem p25469x2_3 : Sum (page 25469) 64 32 (-37244) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25469x3_4 : Sum (page 25469) 96 32 26386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25469x4_5 : Sum (page 25469) 128 19 (-9587) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25469x3_5 : Sum (page 25469) 96 51 16799 := join (a:=96) (n:=32) (m:=19) (z:=26386) (w:=(-9587)) p25469x3_4 p25469x4_5
private theorem p25469x2_5 : Sum (page 25469) 64 83 (-20445) := join (a:=64) (n:=32) (m:=51) (z:=(-37244)) (w:=16799) p25469x2_3 p25469x3_5
private theorem p25469x0_5 : Sum (page 25469) 0 147 (-13398) := join (a:=0) (n:=64) (m:=83) (z:=7047) (w:=(-20445)) p25469x0_2 p25469x2_5
private theorem r25469 : Mixed 25469 25470 := rect_one (certify (K:=260) (blocks:=147) (s:=(-121)) (t:=(-13398)) (by decide +kernel) s25469x0_2 p25469x0_5 (by decide +kernel))
private theorem g25469 : Mixed 25470 25471 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s25471x0_1 : Sum (candidate 25471) 1 192 (-1165) := checked (by decide +kernel)
private theorem s25471x1_2 : Sum (candidate 25471) 193 68 990 := checked (by decide +kernel)
private theorem s25471x0_2 : Sum (candidate 25471) 1 260 (-175) := join (a:=1) (n:=192) (m:=68) (z:=(-1165)) (w:=990) s25471x0_1 s25471x1_2
private theorem p25471x0_1 : Sum (page 25471) 0 32 36178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25471x1_2 : Sum (page 25471) 32 32 (-29133) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25471x0_2 : Sum (page 25471) 0 64 7045 := join (a:=0) (n:=32) (m:=32) (z:=36178) (w:=(-29133)) p25471x0_1 p25471x1_2
private theorem p25471x2_3 : Sum (page 25471) 64 32 (-37190) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25471x3_4 : Sum (page 25471) 96 32 26388 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25471x4_5 : Sum (page 25471) 128 19 (-9587) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25471x3_5 : Sum (page 25471) 96 51 16801 := join (a:=96) (n:=32) (m:=19) (z:=26388) (w:=(-9587)) p25471x3_4 p25471x4_5
private theorem p25471x2_5 : Sum (page 25471) 64 83 (-20389) := join (a:=64) (n:=32) (m:=51) (z:=(-37190)) (w:=16801) p25471x2_3 p25471x3_5
private theorem p25471x0_5 : Sum (page 25471) 0 147 (-13344) := join (a:=0) (n:=64) (m:=83) (z:=7045) (w:=(-20389)) p25471x0_2 p25471x2_5
private theorem r25471 : Mixed 25471 25472 := rect_one (certify (K:=260) (blocks:=147) (s:=(-175)) (t:=(-13344)) (by decide +kernel) s25471x0_2 p25471x0_5 (by decide +kernel))
private theorem g25471 : Mixed 25472 25523 := from_sparse (skip_interval (n:=51) (w:=0x806104b8082204118083e083080806040b8080a20018080e04158081208028081a04018088e1003808060408808a6080480892040c8080680) (by decide +kernel))
private theorem h0_1 : Mixed 25013 25014 := r25013
private theorem h1_2 : Mixed 25014 25031 := g25013
private theorem h2_3 : Mixed 25031 25032 := r25031
private theorem h1_3 : Mixed 25014 25032 := mixed_join (b:=25031) h1_2 h2_3
private theorem h0_3 : Mixed 25013 25032 := mixed_join (b:=25014) h0_1 h1_3
private theorem h3_4 : Mixed 25032 25033 := g25031
private theorem h4_5 : Mixed 25033 25034 := r25033
private theorem h5_6 : Mixed 25034 25037 := g25033
private theorem h4_6 : Mixed 25033 25037 := mixed_join (b:=25034) h4_5 h5_6
private theorem h3_6 : Mixed 25032 25037 := mixed_join (b:=25033) h3_4 h4_6
private theorem h0_6 : Mixed 25013 25037 := mixed_join (b:=25032) h0_3 h3_6
private theorem h6_7 : Mixed 25037 25038 := r25037
private theorem h7_8 : Mixed 25038 25057 := g25037
private theorem h8_9 : Mixed 25057 25058 := r25057
private theorem h7_9 : Mixed 25038 25058 := mixed_join (b:=25057) h7_8 h8_9
private theorem h6_9 : Mixed 25037 25058 := mixed_join (b:=25038) h6_7 h7_9
private theorem h9_10 : Mixed 25058 25073 := g25057
private theorem h10_11 : Mixed 25073 25074 := r25073
private theorem h11_12 : Mixed 25074 25087 := g25073
private theorem h10_12 : Mixed 25073 25087 := mixed_join (b:=25074) h10_11 h11_12
private theorem h9_12 : Mixed 25058 25087 := mixed_join (b:=25073) h9_10 h10_12
private theorem h6_12 : Mixed 25037 25087 := mixed_join (b:=25058) h6_9 h9_12
private theorem h0_12 : Mixed 25013 25087 := mixed_join (b:=25037) h0_6 h6_12
private theorem h12_13 : Mixed 25087 25088 := r25087
private theorem h13_14 : Mixed 25088 25097 := g25087
private theorem h14_15 : Mixed 25097 25098 := r25097
private theorem h13_15 : Mixed 25088 25098 := mixed_join (b:=25097) h13_14 h14_15
private theorem h12_15 : Mixed 25087 25098 := mixed_join (b:=25088) h12_13 h13_15
private theorem h15_16 : Mixed 25098 25111 := g25097
private theorem h16_17 : Mixed 25111 25112 := r25111
private theorem h17_18 : Mixed 25112 25117 := g25111
private theorem h16_18 : Mixed 25111 25117 := mixed_join (b:=25112) h16_17 h17_18
private theorem h15_18 : Mixed 25098 25117 := mixed_join (b:=25111) h15_16 h16_18
private theorem h12_18 : Mixed 25087 25117 := mixed_join (b:=25098) h12_15 h15_18
private theorem h18_19 : Mixed 25117 25118 := r25117
private theorem h19_20 : Mixed 25118 25121 := g25117
private theorem h20_21 : Mixed 25121 25122 := r25121
private theorem h19_21 : Mixed 25118 25122 := mixed_join (b:=25121) h19_20 h20_21
private theorem h18_21 : Mixed 25117 25122 := mixed_join (b:=25118) h18_19 h19_21
private theorem h21_22 : Mixed 25122 25127 := g25121
private theorem h22_23 : Mixed 25127 25128 := r25127
private theorem h23_24 : Mixed 25128 25147 := g25127
private theorem h22_24 : Mixed 25127 25147 := mixed_join (b:=25128) h22_23 h23_24
private theorem h21_24 : Mixed 25122 25147 := mixed_join (b:=25127) h21_22 h22_24
private theorem h18_24 : Mixed 25117 25147 := mixed_join (b:=25122) h18_21 h21_24
private theorem h12_24 : Mixed 25087 25147 := mixed_join (b:=25117) h12_18 h18_24
private theorem h0_24 : Mixed 25013 25147 := mixed_join (b:=25087) h0_12 h12_24
private theorem h24_25 : Mixed 25147 25148 := r25147
private theorem h25_26 : Mixed 25148 25153 := g25147
private theorem h26_27 : Mixed 25153 25154 := r25153
private theorem h25_27 : Mixed 25148 25154 := mixed_join (b:=25153) h25_26 h26_27
private theorem h24_27 : Mixed 25147 25154 := mixed_join (b:=25148) h24_25 h25_27
private theorem h27_28 : Mixed 25154 25163 := g25153
private theorem h28_29 : Mixed 25163 25164 := r25163
private theorem h29_30 : Mixed 25164 25169 := g25163
private theorem h28_30 : Mixed 25163 25169 := mixed_join (b:=25164) h28_29 h29_30
private theorem h27_30 : Mixed 25154 25169 := mixed_join (b:=25163) h27_28 h28_30
private theorem h24_30 : Mixed 25147 25169 := mixed_join (b:=25154) h24_27 h27_30
private theorem h30_31 : Mixed 25169 25170 := r25169
private theorem h31_32 : Mixed 25170 25171 := g25169
private theorem h32_33 : Mixed 25171 25172 := r25171
private theorem h31_33 : Mixed 25170 25172 := mixed_join (b:=25171) h31_32 h32_33
private theorem h30_33 : Mixed 25169 25172 := mixed_join (b:=25170) h30_31 h31_33
private theorem h33_34 : Mixed 25172 25183 := g25171
private theorem h34_35 : Mixed 25183 25184 := r25183
private theorem h35_36 : Mixed 25184 25189 := g25183
private theorem h34_36 : Mixed 25183 25189 := mixed_join (b:=25184) h34_35 h35_36
private theorem h33_36 : Mixed 25172 25189 := mixed_join (b:=25183) h33_34 h34_36
private theorem h30_36 : Mixed 25169 25189 := mixed_join (b:=25172) h30_33 h33_36
private theorem h24_36 : Mixed 25147 25189 := mixed_join (b:=25169) h24_30 h30_36
private theorem h36_37 : Mixed 25189 25190 := r25189
private theorem h37_38 : Mixed 25190 25219 := g25189
private theorem h38_39 : Mixed 25219 25220 := r25219
private theorem h37_39 : Mixed 25190 25220 := mixed_join (b:=25219) h37_38 h38_39
private theorem h36_39 : Mixed 25189 25220 := mixed_join (b:=25190) h36_37 h37_39
private theorem h39_40 : Mixed 25220 25229 := g25219
private theorem h40_41 : Mixed 25229 25230 := r25229
private theorem h41_42 : Mixed 25230 25237 := g25229
private theorem h40_42 : Mixed 25229 25237 := mixed_join (b:=25230) h40_41 h41_42
private theorem h39_42 : Mixed 25220 25237 := mixed_join (b:=25229) h39_40 h40_42
private theorem h36_42 : Mixed 25189 25237 := mixed_join (b:=25220) h36_39 h39_42
private theorem h42_43 : Mixed 25237 25238 := r25237
private theorem h43_44 : Mixed 25238 25243 := g25237
private theorem h44_45 : Mixed 25243 25244 := r25243
private theorem h43_45 : Mixed 25238 25244 := mixed_join (b:=25243) h43_44 h44_45
private theorem h42_45 : Mixed 25237 25244 := mixed_join (b:=25238) h42_43 h43_45
private theorem h45_46 : Mixed 25244 25247 := g25243
private theorem h46_47 : Mixed 25247 25248 := r25247
private theorem h47_48 : Mixed 25248 25253 := g25247
private theorem h46_48 : Mixed 25247 25253 := mixed_join (b:=25248) h46_47 h47_48
private theorem h45_48 : Mixed 25244 25253 := mixed_join (b:=25247) h45_46 h46_48
private theorem h42_48 : Mixed 25237 25253 := mixed_join (b:=25244) h42_45 h45_48
private theorem h36_48 : Mixed 25189 25253 := mixed_join (b:=25237) h36_42 h42_48
private theorem h24_48 : Mixed 25147 25253 := mixed_join (b:=25189) h24_36 h36_48
private theorem h0_48 : Mixed 25013 25253 := mixed_join (b:=25147) h0_24 h24_48
private theorem h48_49 : Mixed 25253 25254 := r25253
private theorem h49_50 : Mixed 25254 25261 := g25253
private theorem h50_51 : Mixed 25261 25262 := r25261
private theorem h49_51 : Mixed 25254 25262 := mixed_join (b:=25261) h49_50 h50_51
private theorem h48_51 : Mixed 25253 25262 := mixed_join (b:=25254) h48_49 h49_51
private theorem h51_52 : Mixed 25262 25301 := g25261
private theorem h52_53 : Mixed 25301 25302 := r25301
private theorem h53_54 : Mixed 25302 25303 := g25301
private theorem h52_54 : Mixed 25301 25303 := mixed_join (b:=25302) h52_53 h53_54
private theorem h51_54 : Mixed 25262 25303 := mixed_join (b:=25301) h51_52 h52_54
private theorem h48_54 : Mixed 25253 25303 := mixed_join (b:=25262) h48_51 h51_54
private theorem h54_55 : Mixed 25303 25304 := r25303
private theorem h55_56 : Mixed 25304 25307 := g25303
private theorem h56_57 : Mixed 25307 25308 := r25307
private theorem h55_57 : Mixed 25304 25308 := mixed_join (b:=25307) h55_56 h56_57
private theorem h54_57 : Mixed 25303 25308 := mixed_join (b:=25304) h54_55 h55_57
private theorem h57_58 : Mixed 25308 25309 := g25307
private theorem h58_59 : Mixed 25309 25310 := r25309
private theorem h59_60 : Mixed 25310 25321 := g25309
private theorem h58_60 : Mixed 25309 25321 := mixed_join (b:=25310) h58_59 h59_60
private theorem h57_60 : Mixed 25308 25321 := mixed_join (b:=25309) h57_58 h58_60
private theorem h54_60 : Mixed 25303 25321 := mixed_join (b:=25308) h54_57 h57_60
private theorem h48_60 : Mixed 25253 25321 := mixed_join (b:=25303) h48_54 h54_60
private theorem h60_61 : Mixed 25321 25322 := r25321
private theorem h61_62 : Mixed 25322 25339 := g25321
private theorem h62_63 : Mixed 25339 25340 := r25339
private theorem h61_63 : Mixed 25322 25340 := mixed_join (b:=25339) h61_62 h62_63
private theorem h60_63 : Mixed 25321 25340 := mixed_join (b:=25322) h60_61 h61_63
private theorem h63_64 : Mixed 25340 25343 := g25339
private theorem h64_65 : Mixed 25343 25344 := r25343
private theorem h65_66 : Mixed 25344 25349 := g25343
private theorem h64_66 : Mixed 25343 25349 := mixed_join (b:=25344) h64_65 h65_66
private theorem h63_66 : Mixed 25340 25349 := mixed_join (b:=25343) h63_64 h64_66
private theorem h60_66 : Mixed 25321 25349 := mixed_join (b:=25340) h60_63 h63_66
private theorem h66_67 : Mixed 25349 25350 := r25349
private theorem h67_68 : Mixed 25350 25357 := g25349
private theorem h68_69 : Mixed 25357 25358 := r25357
private theorem h67_69 : Mixed 25350 25358 := mixed_join (b:=25357) h67_68 h68_69
private theorem h66_69 : Mixed 25349 25358 := mixed_join (b:=25350) h66_67 h67_69
private theorem h69_70 : Mixed 25358 25367 := g25357
private theorem h70_71 : Mixed 25367 25368 := r25367
private theorem h71_72 : Mixed 25368 25373 := g25367
private theorem h70_72 : Mixed 25367 25373 := mixed_join (b:=25368) h70_71 h71_72
private theorem h69_72 : Mixed 25358 25373 := mixed_join (b:=25367) h69_70 h70_72
private theorem h66_72 : Mixed 25349 25373 := mixed_join (b:=25358) h66_69 h69_72
private theorem h60_72 : Mixed 25321 25373 := mixed_join (b:=25349) h60_66 h66_72
private theorem h48_72 : Mixed 25253 25373 := mixed_join (b:=25321) h48_60 h60_72
private theorem h72_73 : Mixed 25373 25374 := r25373
private theorem h73_74 : Mixed 25374 25391 := g25373
private theorem h74_75 : Mixed 25391 25392 := r25391
private theorem h73_75 : Mixed 25374 25392 := mixed_join (b:=25391) h73_74 h74_75
private theorem h72_75 : Mixed 25373 25392 := mixed_join (b:=25374) h72_73 h73_75
private theorem h75_76 : Mixed 25392 25409 := g25391
private theorem h76_77 : Mixed 25409 25410 := r25409
private theorem h77_78 : Mixed 25410 25411 := g25409
private theorem h76_78 : Mixed 25409 25411 := mixed_join (b:=25410) h76_77 h77_78
private theorem h75_78 : Mixed 25392 25411 := mixed_join (b:=25409) h75_76 h76_78
private theorem h72_78 : Mixed 25373 25411 := mixed_join (b:=25392) h72_75 h75_78
private theorem h78_79 : Mixed 25411 25412 := r25411
private theorem h79_80 : Mixed 25412 25423 := g25411
private theorem h80_81 : Mixed 25423 25424 := r25423
private theorem h79_81 : Mixed 25412 25424 := mixed_join (b:=25423) h79_80 h80_81
private theorem h78_81 : Mixed 25411 25424 := mixed_join (b:=25412) h78_79 h79_81
private theorem h81_82 : Mixed 25424 25439 := g25423
private theorem h82_83 : Mixed 25439 25440 := r25439
private theorem h83_84 : Mixed 25440 25447 := g25439
private theorem h82_84 : Mixed 25439 25447 := mixed_join (b:=25440) h82_83 h83_84
private theorem h81_84 : Mixed 25424 25447 := mixed_join (b:=25439) h81_82 h82_84
private theorem h78_84 : Mixed 25411 25447 := mixed_join (b:=25424) h78_81 h81_84
private theorem h72_84 : Mixed 25373 25447 := mixed_join (b:=25411) h72_78 h78_84
private theorem h84_85 : Mixed 25447 25448 := r25447
private theorem h85_86 : Mixed 25448 25453 := g25447
private theorem h86_87 : Mixed 25453 25454 := r25453
private theorem h85_87 : Mixed 25448 25454 := mixed_join (b:=25453) h85_86 h86_87
private theorem h84_87 : Mixed 25447 25454 := mixed_join (b:=25448) h84_85 h85_87
private theorem h87_88 : Mixed 25454 25457 := g25453
private theorem h88_89 : Mixed 25457 25458 := r25457
private theorem h89_90 : Mixed 25458 25463 := g25457
private theorem h88_90 : Mixed 25457 25463 := mixed_join (b:=25458) h88_89 h89_90
private theorem h87_90 : Mixed 25454 25463 := mixed_join (b:=25457) h87_88 h88_90
private theorem h84_90 : Mixed 25447 25463 := mixed_join (b:=25454) h84_87 h87_90
private theorem h90_91 : Mixed 25463 25464 := r25463
private theorem h91_92 : Mixed 25464 25469 := g25463
private theorem h92_93 : Mixed 25469 25470 := r25469
private theorem h91_93 : Mixed 25464 25470 := mixed_join (b:=25469) h91_92 h92_93
private theorem h90_93 : Mixed 25463 25470 := mixed_join (b:=25464) h90_91 h91_93
private theorem h93_94 : Mixed 25470 25471 := g25469
private theorem h94_95 : Mixed 25471 25472 := r25471
private theorem h95_96 : Mixed 25472 25523 := g25471
private theorem h94_96 : Mixed 25471 25523 := mixed_join (b:=25472) h94_95 h95_96
private theorem h93_96 : Mixed 25470 25523 := mixed_join (b:=25471) h93_94 h94_96
private theorem h90_96 : Mixed 25463 25523 := mixed_join (b:=25470) h90_93 h93_96
private theorem h84_96 : Mixed 25447 25523 := mixed_join (b:=25463) h84_90 h90_96
private theorem h72_96 : Mixed 25373 25523 := mixed_join (b:=25447) h72_84 h84_96
private theorem h48_96 : Mixed 25253 25523 := mixed_join (b:=25373) h48_72 h72_96
private theorem h0_96 : Mixed 25013 25523 := mixed_join (b:=25253) h0_48 h48_96
public theorem rows : Mixed 25013 25523 := h0_96
end ButheNumeric.Rect.RectGroup059
