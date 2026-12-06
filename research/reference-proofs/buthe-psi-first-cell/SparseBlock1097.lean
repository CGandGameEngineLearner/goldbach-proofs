module
public import FastNumeric
namespace ButheNumeric.SparseBlock1097
private theorem t421248_421249 : SumOk 7829811 127717 2798 2113 192 111 := Fast.checkedFast (by decide +kernel)
private theorem t421249_421250 : SumOk 7829811 127717 2798 2305 192 1192 := Fast.checkedFast (by decide +kernel)
private theorem t421248_421250 : SumOk 7829811 127717 2798 2113 384 1303 := join (v:=7829811) (i:=127717) (s:=2798) (a:=2113) (n:=192) (m:=192) (z:=111) (w:=1192) t421248_421249 t421249_421250
private theorem t421250_421251 : SumOk 7829811 127717 2798 2497 192 530 := Fast.checkedFast (by decide +kernel)
private theorem t421251_421252 : SumOk 7829811 127717 2798 2689 110 (-3846) := Fast.checkedFast (by decide +kernel)
private theorem t421250_421252 : SumOk 7829811 127717 2798 2497 302 (-3316) := join (v:=7829811) (i:=127717) (s:=2798) (a:=2497) (n:=192) (m:=110) (z:=530) (w:=(-3846)) t421250_421251 t421251_421252
private theorem t421248_421252 : SumOk 7829811 127717 2798 2113 686 (-2013) := join (v:=7829811) (i:=127717) (s:=2798) (a:=2113) (n:=384) (m:=302) (z:=1303) (w:=(-3316)) t421248_421250 t421250_421252
public theorem p0 : SumOk 7829811 127717 2798 2113 686 (-2013) := t421248_421252
private theorem t421252_421253 : SumOk 7829198 127727 2798 1 192 (-107702) := Fast.checkedFast (by decide +kernel)
private theorem t421253_421254 : SumOk 7829198 127727 2798 193 192 113755 := Fast.checkedFast (by decide +kernel)
private theorem t421254_421255 : SumOk 7829198 127727 2798 385 192 74347 := Fast.checkedFast (by decide +kernel)
private theorem t421253_421255 : SumOk 7829198 127727 2798 193 384 188102 := join (v:=7829198) (i:=127727) (s:=2798) (a:=193) (n:=192) (m:=192) (z:=113755) (w:=74347) t421253_421254 t421254_421255
private theorem t421252_421255 : SumOk 7829198 127727 2798 1 576 80400 := join (v:=7829198) (i:=127727) (s:=2798) (a:=1) (n:=192) (m:=384) (z:=(-107702)) (w:=188102) t421252_421253 t421253_421255
private theorem t421255_421256 : SumOk 7829198 127727 2798 577 192 (-78850) := Fast.checkedFast (by decide +kernel)
private theorem t421256_421257 : SumOk 7829198 127727 2798 769 192 36626 := Fast.checkedFast (by decide +kernel)
private theorem t421255_421257 : SumOk 7829198 127727 2798 577 384 (-42224) := join (v:=7829198) (i:=127727) (s:=2798) (a:=577) (n:=192) (m:=192) (z:=(-78850)) (w:=36626) t421255_421256 t421256_421257
private theorem t421257_421258 : SumOk 7829198 127727 2798 961 192 (-52320) := Fast.checkedFast (by decide +kernel)
private theorem t421258_421259 : SumOk 7829198 127727 2798 1153 192 23019 := Fast.checkedFast (by decide +kernel)
private theorem t421257_421259 : SumOk 7829198 127727 2798 961 384 (-29301) := join (v:=7829198) (i:=127727) (s:=2798) (a:=961) (n:=192) (m:=192) (z:=(-52320)) (w:=23019) t421257_421258 t421258_421259
private theorem t421255_421259 : SumOk 7829198 127727 2798 577 768 (-71525) := join (v:=7829198) (i:=127727) (s:=2798) (a:=577) (n:=384) (m:=384) (z:=(-42224)) (w:=(-29301)) t421255_421257 t421257_421259
private theorem t421252_421259 : SumOk 7829198 127727 2798 1 1344 8875 := join (v:=7829198) (i:=127727) (s:=2798) (a:=1) (n:=576) (m:=768) (z:=80400) (w:=(-71525)) t421252_421255 t421255_421259
private theorem t421259_421260 : SumOk 7829198 127727 2798 1345 192 (-873) := Fast.checkedFast (by decide +kernel)
private theorem t421260_421261 : SumOk 7829198 127727 2798 1537 192 (-13798) := Fast.checkedFast (by decide +kernel)
private theorem t421259_421261 : SumOk 7829198 127727 2798 1345 384 (-14671) := join (v:=7829198) (i:=127727) (s:=2798) (a:=1345) (n:=192) (m:=192) (z:=(-873)) (w:=(-13798)) t421259_421260 t421260_421261
private theorem t421261_421262 : SumOk 7829198 127727 2798 1729 192 2430 := Fast.checkedFast (by decide +kernel)
private theorem t421262_421263 : SumOk 7829198 127727 2798 1921 192 5382 := Fast.checkedFast (by decide +kernel)
private theorem t421261_421263 : SumOk 7829198 127727 2798 1729 384 7812 := join (v:=7829198) (i:=127727) (s:=2798) (a:=1729) (n:=192) (m:=192) (z:=2430) (w:=5382) t421261_421262 t421262_421263
private theorem t421259_421263 : SumOk 7829198 127727 2798 1345 768 (-6859) := join (v:=7829198) (i:=127727) (s:=2798) (a:=1345) (n:=384) (m:=384) (z:=(-14671)) (w:=7812) t421259_421261 t421261_421263
private theorem t421263_421264 : SumOk 7829198 127727 2798 2113 192 122 := Fast.checkedFast (by decide +kernel)
private theorem t421264_421265 : SumOk 7829198 127727 2798 2305 192 1178 := Fast.checkedFast (by decide +kernel)
private theorem t421263_421265 : SumOk 7829198 127727 2798 2113 384 1300 := join (v:=7829198) (i:=127727) (s:=2798) (a:=2113) (n:=192) (m:=192) (z:=122) (w:=1178) t421263_421264 t421264_421265
private theorem t421265_421266 : SumOk 7829198 127727 2798 2497 192 525 := Fast.checkedFast (by decide +kernel)
private theorem t421266_421267 : SumOk 7829198 127727 2798 2689 110 (-3840) := Fast.checkedFast (by decide +kernel)
private theorem t421265_421267 : SumOk 7829198 127727 2798 2497 302 (-3315) := join (v:=7829198) (i:=127727) (s:=2798) (a:=2497) (n:=192) (m:=110) (z:=525) (w:=(-3840)) t421265_421266 t421266_421267
private theorem t421263_421267 : SumOk 7829198 127727 2798 2113 686 (-2015) := join (v:=7829198) (i:=127727) (s:=2798) (a:=2113) (n:=384) (m:=302) (z:=1300) (w:=(-3315)) t421263_421265 t421265_421267
private theorem t421259_421267 : SumOk 7829198 127727 2798 1345 1454 (-8874) := join (v:=7829198) (i:=127727) (s:=2798) (a:=1345) (n:=768) (m:=686) (z:=(-6859)) (w:=(-2015)) t421259_421263 t421263_421267
private theorem t421252_421267 : SumOk 7829198 127727 2798 1 2798 1 := join (v:=7829198) (i:=127727) (s:=2798) (a:=1) (n:=1344) (m:=1454) (z:=8875) (w:=(-8874)) t421252_421259 t421259_421267
public theorem p1 : SumOk 7829198 127727 2798 1 2798 1 := t421252_421267
private theorem t421267_421268 : SumOk 7828830 127733 2798 1 192 (-107690) := Fast.checkedFast (by decide +kernel)
private theorem t421268_421269 : SumOk 7828830 127733 2798 193 192 113768 := Fast.checkedFast (by decide +kernel)
private theorem t421269_421270 : SumOk 7828830 127733 2798 385 192 74335 := Fast.checkedFast (by decide +kernel)
private theorem t421268_421270 : SumOk 7828830 127733 2798 193 384 188103 := join (v:=7828830) (i:=127733) (s:=2798) (a:=193) (n:=192) (m:=192) (z:=113768) (w:=74335) t421268_421269 t421269_421270
private theorem t421267_421270 : SumOk 7828830 127733 2798 1 576 80413 := join (v:=7828830) (i:=127733) (s:=2798) (a:=1) (n:=192) (m:=384) (z:=(-107690)) (w:=188103) t421267_421268 t421268_421270
private theorem t421270_421271 : SumOk 7828830 127733 2798 577 192 (-78856) := Fast.checkedFast (by decide +kernel)
private theorem t421271_421272 : SumOk 7828830 127733 2798 769 192 36634 := Fast.checkedFast (by decide +kernel)
private theorem t421270_421272 : SumOk 7828830 127733 2798 577 384 (-42222) := join (v:=7828830) (i:=127733) (s:=2798) (a:=577) (n:=192) (m:=192) (z:=(-78856)) (w:=36634) t421270_421271 t421271_421272
private theorem t421272_421273 : SumOk 7828830 127733 2798 961 192 (-52301) := Fast.checkedFast (by decide +kernel)
private theorem t421273_421274 : SumOk 7828830 127733 2798 1153 192 23011 := Fast.checkedFast (by decide +kernel)
private theorem t421272_421274 : SumOk 7828830 127733 2798 961 384 (-29290) := join (v:=7828830) (i:=127733) (s:=2798) (a:=961) (n:=192) (m:=192) (z:=(-52301)) (w:=23011) t421272_421273 t421273_421274
private theorem t421270_421274 : SumOk 7828830 127733 2798 577 768 (-71512) := join (v:=7828830) (i:=127733) (s:=2798) (a:=577) (n:=384) (m:=384) (z:=(-42222)) (w:=(-29290)) t421270_421272 t421272_421274
private theorem t421267_421274 : SumOk 7828830 127733 2798 1 1344 8901 := join (v:=7828830) (i:=127733) (s:=2798) (a:=1) (n:=576) (m:=768) (z:=80413) (w:=(-71512)) t421267_421270 t421270_421274
private theorem t421274_421275 : SumOk 7828830 127733 2798 1345 192 (-877) := Fast.checkedFast (by decide +kernel)
private theorem t421275_421276 : SumOk 7828830 127733 2798 1537 192 (-13802) := Fast.checkedFast (by decide +kernel)
private theorem t421274_421276 : SumOk 7828830 127733 2798 1345 384 (-14679) := join (v:=7828830) (i:=127733) (s:=2798) (a:=1345) (n:=192) (m:=192) (z:=(-877)) (w:=(-13802)) t421274_421275 t421275_421276
private theorem t421276_421277 : SumOk 7828830 127733 2798 1729 192 2426 := Fast.checkedFast (by decide +kernel)
private theorem t421277_421278 : SumOk 7828830 127733 2798 1921 192 5383 := Fast.checkedFast (by decide +kernel)
private theorem t421276_421278 : SumOk 7828830 127733 2798 1729 384 7809 := join (v:=7828830) (i:=127733) (s:=2798) (a:=1729) (n:=192) (m:=192) (z:=2426) (w:=5383) t421276_421277 t421277_421278
private theorem t421274_421278 : SumOk 7828830 127733 2798 1345 768 (-6870) := join (v:=7828830) (i:=127733) (s:=2798) (a:=1345) (n:=384) (m:=384) (z:=(-14679)) (w:=7809) t421274_421276 t421276_421278
private theorem t421278_421279 : SumOk 7828830 127733 2798 2113 192 130 := Fast.checkedFast (by decide +kernel)
private theorem t421279_421280 : SumOk 7828830 127733 2798 2305 192 1169 := Fast.checkedFast (by decide +kernel)
private theorem t421278_421280 : SumOk 7828830 127733 2798 2113 384 1299 := join (v:=7828830) (i:=127733) (s:=2798) (a:=2113) (n:=192) (m:=192) (z:=130) (w:=1169) t421278_421279 t421279_421280
private theorem t421280_421281 : SumOk 7828830 127733 2798 2497 192 507 := Fast.checkedFast (by decide +kernel)
private theorem t421281_421282 : SumOk 7828830 127733 2798 2689 110 (-3836) := Fast.checkedFast (by decide +kernel)
private theorem t421280_421282 : SumOk 7828830 127733 2798 2497 302 (-3329) := join (v:=7828830) (i:=127733) (s:=2798) (a:=2497) (n:=192) (m:=110) (z:=507) (w:=(-3836)) t421280_421281 t421281_421282
private theorem t421278_421282 : SumOk 7828830 127733 2798 2113 686 (-2030) := join (v:=7828830) (i:=127733) (s:=2798) (a:=2113) (n:=384) (m:=302) (z:=1299) (w:=(-3329)) t421278_421280 t421280_421282
private theorem t421274_421282 : SumOk 7828830 127733 2798 1345 1454 (-8900) := join (v:=7828830) (i:=127733) (s:=2798) (a:=1345) (n:=768) (m:=686) (z:=(-6870)) (w:=(-2030)) t421274_421278 t421278_421282
private theorem t421267_421282 : SumOk 7828830 127733 2798 1 2798 1 := join (v:=7828830) (i:=127733) (s:=2798) (a:=1) (n:=1344) (m:=1454) (z:=8901) (w:=(-8900)) t421267_421274 t421274_421282
public theorem p2 : SumOk 7828830 127733 2798 1 2798 1 := t421267_421282
private theorem t421282_421283 : SumOk 7828462 127739 2797 1 192 (-107668) := Fast.checkedFast (by decide +kernel)
private theorem t421283_421284 : SumOk 7828462 127739 2797 193 192 113745 := Fast.checkedFast (by decide +kernel)
private theorem t421284_421285 : SumOk 7828462 127739 2797 385 192 74342 := Fast.checkedFast (by decide +kernel)
private theorem t421283_421285 : SumOk 7828462 127739 2797 193 384 188087 := join (v:=7828462) (i:=127739) (s:=2797) (a:=193) (n:=192) (m:=192) (z:=113745) (w:=74342) t421283_421284 t421284_421285
private theorem t421282_421285 : SumOk 7828462 127739 2797 1 576 80419 := join (v:=7828462) (i:=127739) (s:=2797) (a:=1) (n:=192) (m:=384) (z:=(-107668)) (w:=188087) t421282_421283 t421283_421285
private theorem t421285_421286 : SumOk 7828462 127739 2797 577 192 (-78872) := Fast.checkedFast (by decide +kernel)
private theorem t421286_421287 : SumOk 7828462 127739 2797 769 192 36634 := Fast.checkedFast (by decide +kernel)
private theorem t421285_421287 : SumOk 7828462 127739 2797 577 384 (-42238) := join (v:=7828462) (i:=127739) (s:=2797) (a:=577) (n:=192) (m:=192) (z:=(-78872)) (w:=36634) t421285_421286 t421286_421287
private theorem t421287_421288 : SumOk 7828462 127739 2797 961 192 (-52320) := Fast.checkedFast (by decide +kernel)
private theorem t421288_421289 : SumOk 7828462 127739 2797 1153 192 23014 := Fast.checkedFast (by decide +kernel)
private theorem t421287_421289 : SumOk 7828462 127739 2797 961 384 (-29306) := join (v:=7828462) (i:=127739) (s:=2797) (a:=961) (n:=192) (m:=192) (z:=(-52320)) (w:=23014) t421287_421288 t421288_421289
private theorem t421285_421289 : SumOk 7828462 127739 2797 577 768 (-71544) := join (v:=7828462) (i:=127739) (s:=2797) (a:=577) (n:=384) (m:=384) (z:=(-42238)) (w:=(-29306)) t421285_421287 t421287_421289
private theorem t421282_421289 : SumOk 7828462 127739 2797 1 1344 8875 := join (v:=7828462) (i:=127739) (s:=2797) (a:=1) (n:=576) (m:=768) (z:=80419) (w:=(-71544)) t421282_421285 t421285_421289
private theorem t421289_421290 : SumOk 7828462 127739 2797 1345 192 (-870) := Fast.checkedFast (by decide +kernel)
private theorem t421290_421291 : SumOk 7828462 127739 2797 1537 192 (-13799) := Fast.checkedFast (by decide +kernel)
private theorem t421289_421291 : SumOk 7828462 127739 2797 1345 384 (-14669) := join (v:=7828462) (i:=127739) (s:=2797) (a:=1345) (n:=192) (m:=192) (z:=(-870)) (w:=(-13799)) t421289_421290 t421290_421291
private theorem t421291_421292 : SumOk 7828462 127739 2797 1729 192 2427 := Fast.checkedFast (by decide +kernel)
private theorem t421292_421293 : SumOk 7828462 127739 2797 1921 192 5397 := Fast.checkedFast (by decide +kernel)
private theorem t421291_421293 : SumOk 7828462 127739 2797 1729 384 7824 := join (v:=7828462) (i:=127739) (s:=2797) (a:=1729) (n:=192) (m:=192) (z:=2427) (w:=5397) t421291_421292 t421292_421293
private theorem t421289_421293 : SumOk 7828462 127739 2797 1345 768 (-6845) := join (v:=7828462) (i:=127739) (s:=2797) (a:=1345) (n:=384) (m:=384) (z:=(-14669)) (w:=7824) t421289_421291 t421291_421293
private theorem t421293_421294 : SumOk 7828462 127739 2797 2113 192 125 := Fast.checkedFast (by decide +kernel)
private theorem t421294_421295 : SumOk 7828462 127739 2797 2305 192 1168 := Fast.checkedFast (by decide +kernel)
private theorem t421293_421295 : SumOk 7828462 127739 2797 2113 384 1293 := join (v:=7828462) (i:=127739) (s:=2797) (a:=2113) (n:=192) (m:=192) (z:=125) (w:=1168) t421293_421294 t421294_421295
private theorem t421295_421296 : SumOk 7828462 127739 2797 2497 192 513 := Fast.checkedFast (by decide +kernel)
private theorem t421296_421297 : SumOk 7828462 127739 2797 2689 109 (-3835) := Fast.checkedFast (by decide +kernel)
private theorem t421295_421297 : SumOk 7828462 127739 2797 2497 301 (-3322) := join (v:=7828462) (i:=127739) (s:=2797) (a:=2497) (n:=192) (m:=109) (z:=513) (w:=(-3835)) t421295_421296 t421296_421297
private theorem t421293_421297 : SumOk 7828462 127739 2797 2113 685 (-2029) := join (v:=7828462) (i:=127739) (s:=2797) (a:=2113) (n:=384) (m:=301) (z:=1293) (w:=(-3322)) t421293_421295 t421295_421297
private theorem t421289_421297 : SumOk 7828462 127739 2797 1345 1453 (-8874) := join (v:=7828462) (i:=127739) (s:=2797) (a:=1345) (n:=768) (m:=685) (z:=(-6845)) (w:=(-2029)) t421289_421293 t421293_421297
private theorem t421282_421297 : SumOk 7828462 127739 2797 1 2797 1 := join (v:=7828462) (i:=127739) (s:=2797) (a:=1) (n:=1344) (m:=1453) (z:=8875) (w:=(-8874)) t421282_421289 t421289_421297
public theorem p3 : SumOk 7828462 127739 2797 1 2797 1 := t421282_421297
private theorem t421297_421298 : SumOk 7827972 127747 2797 1 192 (-107656) := Fast.checkedFast (by decide +kernel)
private theorem t421298_421299 : SumOk 7827972 127747 2797 193 192 113716 := Fast.checkedFast (by decide +kernel)
private theorem t421299_421300 : SumOk 7827972 127747 2797 385 192 74333 := Fast.checkedFast (by decide +kernel)
private theorem t421298_421300 : SumOk 7827972 127747 2797 193 384 188049 := join (v:=7827972) (i:=127747) (s:=2797) (a:=193) (n:=192) (m:=192) (z:=113716) (w:=74333) t421298_421299 t421299_421300
private theorem t421297_421300 : SumOk 7827972 127747 2797 1 576 80393 := join (v:=7827972) (i:=127747) (s:=2797) (a:=1) (n:=192) (m:=384) (z:=(-107656)) (w:=188049) t421297_421298 t421298_421300
private theorem t421300_421301 : SumOk 7827972 127747 2797 577 192 (-78851) := Fast.checkedFast (by decide +kernel)
private theorem t421301_421302 : SumOk 7827972 127747 2797 769 192 36627 := Fast.checkedFast (by decide +kernel)
private theorem t421300_421302 : SumOk 7827972 127747 2797 577 384 (-42224) := join (v:=7827972) (i:=127747) (s:=2797) (a:=577) (n:=192) (m:=192) (z:=(-78851)) (w:=36627) t421300_421301 t421301_421302
private theorem t421302_421303 : SumOk 7827972 127747 2797 961 192 (-52325) := Fast.checkedFast (by decide +kernel)
private theorem t421303_421304 : SumOk 7827972 127747 2797 1153 192 23010 := Fast.checkedFast (by decide +kernel)
private theorem t421302_421304 : SumOk 7827972 127747 2797 961 384 (-29315) := join (v:=7827972) (i:=127747) (s:=2797) (a:=961) (n:=192) (m:=192) (z:=(-52325)) (w:=23010) t421302_421303 t421303_421304
private theorem t421300_421304 : SumOk 7827972 127747 2797 577 768 (-71539) := join (v:=7827972) (i:=127747) (s:=2797) (a:=577) (n:=384) (m:=384) (z:=(-42224)) (w:=(-29315)) t421300_421302 t421302_421304
private theorem t421297_421304 : SumOk 7827972 127747 2797 1 1344 8854 := join (v:=7827972) (i:=127747) (s:=2797) (a:=1) (n:=576) (m:=768) (z:=80393) (w:=(-71539)) t421297_421300 t421300_421304
private theorem t421304_421305 : SumOk 7827972 127747 2797 1345 192 (-867) := Fast.checkedFast (by decide +kernel)
private theorem t421305_421306 : SumOk 7827972 127747 2797 1537 192 (-13802) := Fast.checkedFast (by decide +kernel)
private theorem t421304_421306 : SumOk 7827972 127747 2797 1345 384 (-14669) := join (v:=7827972) (i:=127747) (s:=2797) (a:=1345) (n:=192) (m:=192) (z:=(-867)) (w:=(-13802)) t421304_421305 t421305_421306
private theorem t421306_421307 : SumOk 7827972 127747 2797 1729 192 2439 := Fast.checkedFast (by decide +kernel)
private theorem t421307_421308 : SumOk 7827972 127747 2797 1921 192 5392 := Fast.checkedFast (by decide +kernel)
private theorem t421306_421308 : SumOk 7827972 127747 2797 1729 384 7831 := join (v:=7827972) (i:=127747) (s:=2797) (a:=1729) (n:=192) (m:=192) (z:=2439) (w:=5392) t421306_421307 t421307_421308
private theorem t421304_421308 : SumOk 7827972 127747 2797 1345 768 (-6838) := join (v:=7827972) (i:=127747) (s:=2797) (a:=1345) (n:=384) (m:=384) (z:=(-14669)) (w:=7831) t421304_421306 t421306_421308
private theorem t421308_421309 : SumOk 7827972 127747 2797 2113 192 141 := Fast.checkedFast (by decide +kernel)
private theorem t421309_421310 : SumOk 7827972 127747 2797 2305 192 1169 := Fast.checkedFast (by decide +kernel)
private theorem t421308_421310 : SumOk 7827972 127747 2797 2113 384 1310 := join (v:=7827972) (i:=127747) (s:=2797) (a:=2113) (n:=192) (m:=192) (z:=141) (w:=1169) t421308_421309 t421309_421310
private theorem t421310_421311 : SumOk 7827972 127747 2797 2497 192 507 := Fast.checkedFast (by decide +kernel)
private theorem t421311_421312 : SumOk 7827972 127747 2797 2689 109 (-3832) := Fast.checkedFast (by decide +kernel)
private theorem t421310_421312 : SumOk 7827972 127747 2797 2497 301 (-3325) := join (v:=7827972) (i:=127747) (s:=2797) (a:=2497) (n:=192) (m:=109) (z:=507) (w:=(-3832)) t421310_421311 t421311_421312
private theorem t421308_421312 : SumOk 7827972 127747 2797 2113 685 (-2015) := join (v:=7827972) (i:=127747) (s:=2797) (a:=2113) (n:=384) (m:=301) (z:=1310) (w:=(-3325)) t421308_421310 t421310_421312
private theorem t421304_421312 : SumOk 7827972 127747 2797 1345 1453 (-8853) := join (v:=7827972) (i:=127747) (s:=2797) (a:=1345) (n:=768) (m:=685) (z:=(-6838)) (w:=(-2015)) t421304_421308 t421308_421312
private theorem t421297_421312 : SumOk 7827972 127747 2797 1 2797 1 := join (v:=7827972) (i:=127747) (s:=2797) (a:=1) (n:=1344) (m:=1453) (z:=8854) (w:=(-8853)) t421297_421304 t421304_421312
public theorem p4 : SumOk 7827972 127747 2797 1 2797 1 := t421297_421312
private theorem t421312_421313 : SumOk 7826992 127763 2797 1 192 (-107645) := Fast.checkedFast (by decide +kernel)
private theorem t421313_421314 : SumOk 7826992 127763 2797 193 192 113681 := Fast.checkedFast (by decide +kernel)
private theorem t421314_421315 : SumOk 7826992 127763 2797 385 192 74353 := Fast.checkedFast (by decide +kernel)
private theorem t421313_421315 : SumOk 7826992 127763 2797 193 384 188034 := join (v:=7826992) (i:=127763) (s:=2797) (a:=193) (n:=192) (m:=192) (z:=113681) (w:=74353) t421313_421314 t421314_421315
private theorem t421312_421315 : SumOk 7826992 127763 2797 1 576 80389 := join (v:=7826992) (i:=127763) (s:=2797) (a:=1) (n:=192) (m:=384) (z:=(-107645)) (w:=188034) t421312_421313 t421313_421315
private theorem t421315_421316 : SumOk 7826992 127763 2797 577 192 (-78842) := Fast.checkedFast (by decide +kernel)
private theorem t421316_421317 : SumOk 7826992 127763 2797 769 192 36611 := Fast.checkedFast (by decide +kernel)
private theorem t421315_421317 : SumOk 7826992 127763 2797 577 384 (-42231) := join (v:=7826992) (i:=127763) (s:=2797) (a:=577) (n:=192) (m:=192) (z:=(-78842)) (w:=36611) t421315_421316 t421316_421317
private theorem t421317_421318 : SumOk 7826992 127763 2797 961 192 (-52327) := Fast.checkedFast (by decide +kernel)
private theorem t421318_421319 : SumOk 7826992 127763 2797 1153 192 22995 := Fast.checkedFast (by decide +kernel)
private theorem t421317_421319 : SumOk 7826992 127763 2797 961 384 (-29332) := join (v:=7826992) (i:=127763) (s:=2797) (a:=961) (n:=192) (m:=192) (z:=(-52327)) (w:=22995) t421317_421318 t421318_421319
private theorem t421315_421319 : SumOk 7826992 127763 2797 577 768 (-71563) := join (v:=7826992) (i:=127763) (s:=2797) (a:=577) (n:=384) (m:=384) (z:=(-42231)) (w:=(-29332)) t421315_421317 t421317_421319
private theorem t421312_421319 : SumOk 7826992 127763 2797 1 1344 8826 := join (v:=7826992) (i:=127763) (s:=2797) (a:=1) (n:=576) (m:=768) (z:=80389) (w:=(-71563)) t421312_421315 t421315_421319
private theorem t421319_421320 : SumOk 7826992 127763 2797 1345 192 (-862) := Fast.checkedFast (by decide +kernel)
private theorem t421320_421321 : SumOk 7826992 127763 2797 1537 192 (-13783) := Fast.checkedFast (by decide +kernel)
private theorem t421319_421321 : SumOk 7826992 127763 2797 1345 384 (-14645) := join (v:=7826992) (i:=127763) (s:=2797) (a:=1345) (n:=192) (m:=192) (z:=(-862)) (w:=(-13783)) t421319_421320 t421320_421321
private theorem t421321_421322 : SumOk 7826992 127763 2797 1729 192 2449 := Fast.checkedFast (by decide +kernel)
private theorem t421322_421323 : SumOk 7826992 127763 2797 1921 192 5377 := Fast.checkedFast (by decide +kernel)
private theorem t421321_421323 : SumOk 7826992 127763 2797 1729 384 7826 := join (v:=7826992) (i:=127763) (s:=2797) (a:=1729) (n:=192) (m:=192) (z:=2449) (w:=5377) t421321_421322 t421322_421323
private theorem t421319_421323 : SumOk 7826992 127763 2797 1345 768 (-6819) := join (v:=7826992) (i:=127763) (s:=2797) (a:=1345) (n:=384) (m:=384) (z:=(-14645)) (w:=7826) t421319_421321 t421321_421323
private theorem t421323_421324 : SumOk 7826992 127763 2797 2113 192 131 := Fast.checkedFast (by decide +kernel)
private theorem t421324_421325 : SumOk 7826992 127763 2797 2305 192 1180 := Fast.checkedFast (by decide +kernel)
private theorem t421323_421325 : SumOk 7826992 127763 2797 2113 384 1311 := join (v:=7826992) (i:=127763) (s:=2797) (a:=2113) (n:=192) (m:=192) (z:=131) (w:=1180) t421323_421324 t421324_421325
private theorem t421325_421326 : SumOk 7826992 127763 2797 2497 192 510 := Fast.checkedFast (by decide +kernel)
private theorem t421326_421327 : SumOk 7826992 127763 2797 2689 109 (-3827) := Fast.checkedFast (by decide +kernel)
private theorem t421325_421327 : SumOk 7826992 127763 2797 2497 301 (-3317) := join (v:=7826992) (i:=127763) (s:=2797) (a:=2497) (n:=192) (m:=109) (z:=510) (w:=(-3827)) t421325_421326 t421326_421327
private theorem t421323_421327 : SumOk 7826992 127763 2797 2113 685 (-2006) := join (v:=7826992) (i:=127763) (s:=2797) (a:=2113) (n:=384) (m:=301) (z:=1311) (w:=(-3317)) t421323_421325 t421325_421327
private theorem t421319_421327 : SumOk 7826992 127763 2797 1345 1453 (-8825) := join (v:=7826992) (i:=127763) (s:=2797) (a:=1345) (n:=768) (m:=685) (z:=(-6819)) (w:=(-2006)) t421319_421323 t421323_421327
private theorem t421312_421327 : SumOk 7826992 127763 2797 1 2797 1 := join (v:=7826992) (i:=127763) (s:=2797) (a:=1) (n:=1344) (m:=1453) (z:=8826) (w:=(-8825)) t421312_421319 t421319_421327
public theorem p5 : SumOk 7826992 127763 2797 1 2797 1 := t421312_421327
private theorem t421327_421328 : SumOk 7825889 127781 2797 1 192 (-107662) := Fast.checkedFast (by decide +kernel)
private theorem t421328_421329 : SumOk 7825889 127781 2797 193 192 113668 := Fast.checkedFast (by decide +kernel)
private theorem t421329_421330 : SumOk 7825889 127781 2797 385 192 74375 := Fast.checkedFast (by decide +kernel)
private theorem t421328_421330 : SumOk 7825889 127781 2797 193 384 188043 := join (v:=7825889) (i:=127781) (s:=2797) (a:=193) (n:=192) (m:=192) (z:=113668) (w:=74375) t421328_421329 t421329_421330
private theorem t421327_421330 : SumOk 7825889 127781 2797 1 576 80381 := join (v:=7825889) (i:=127781) (s:=2797) (a:=1) (n:=192) (m:=384) (z:=(-107662)) (w:=188043) t421327_421328 t421328_421330
private theorem t421330_421331 : SumOk 7825889 127781 2797 577 192 (-78838) := Fast.checkedFast (by decide +kernel)
private theorem t421331_421332 : SumOk 7825889 127781 2797 769 192 36620 := Fast.checkedFast (by decide +kernel)
private theorem t421330_421332 : SumOk 7825889 127781 2797 577 384 (-42218) := join (v:=7825889) (i:=127781) (s:=2797) (a:=577) (n:=192) (m:=192) (z:=(-78838)) (w:=36620) t421330_421331 t421331_421332
private theorem t421332_421333 : SumOk 7825889 127781 2797 961 192 (-52297) := Fast.checkedFast (by decide +kernel)
private theorem t421333_421334 : SumOk 7825889 127781 2797 1153 192 23014 := Fast.checkedFast (by decide +kernel)
private theorem t421332_421334 : SumOk 7825889 127781 2797 961 384 (-29283) := join (v:=7825889) (i:=127781) (s:=2797) (a:=961) (n:=192) (m:=192) (z:=(-52297)) (w:=23014) t421332_421333 t421333_421334
private theorem t421330_421334 : SumOk 7825889 127781 2797 577 768 (-71501) := join (v:=7825889) (i:=127781) (s:=2797) (a:=577) (n:=384) (m:=384) (z:=(-42218)) (w:=(-29283)) t421330_421332 t421332_421334
private theorem t421327_421334 : SumOk 7825889 127781 2797 1 1344 8880 := join (v:=7825889) (i:=127781) (s:=2797) (a:=1) (n:=576) (m:=768) (z:=80381) (w:=(-71501)) t421327_421330 t421330_421334
private theorem t421334_421335 : SumOk 7825889 127781 2797 1345 192 (-882) := Fast.checkedFast (by decide +kernel)
private theorem t421335_421336 : SumOk 7825889 127781 2797 1537 192 (-13791) := Fast.checkedFast (by decide +kernel)
private theorem t421334_421336 : SumOk 7825889 127781 2797 1345 384 (-14673) := join (v:=7825889) (i:=127781) (s:=2797) (a:=1345) (n:=192) (m:=192) (z:=(-882)) (w:=(-13791)) t421334_421335 t421335_421336
private theorem t421336_421337 : SumOk 7825889 127781 2797 1729 192 2440 := Fast.checkedFast (by decide +kernel)
private theorem t421337_421338 : SumOk 7825889 127781 2797 1921 192 5371 := Fast.checkedFast (by decide +kernel)
private theorem t421336_421338 : SumOk 7825889 127781 2797 1729 384 7811 := join (v:=7825889) (i:=127781) (s:=2797) (a:=1729) (n:=192) (m:=192) (z:=2440) (w:=5371) t421336_421337 t421337_421338
private theorem t421334_421338 : SumOk 7825889 127781 2797 1345 768 (-6862) := join (v:=7825889) (i:=127781) (s:=2797) (a:=1345) (n:=384) (m:=384) (z:=(-14673)) (w:=7811) t421334_421336 t421336_421338
private theorem t421338_421339 : SumOk 7825889 127781 2797 2113 192 139 := Fast.checkedFast (by decide +kernel)
private theorem t421339_421340 : SumOk 7825889 127781 2797 2305 192 1170 := Fast.checkedFast (by decide +kernel)
private theorem t421338_421340 : SumOk 7825889 127781 2797 2113 384 1309 := join (v:=7825889) (i:=127781) (s:=2797) (a:=2113) (n:=192) (m:=192) (z:=139) (w:=1170) t421338_421339 t421339_421340
private theorem t421340_421341 : SumOk 7825889 127781 2797 2497 192 487 := Fast.checkedFast (by decide +kernel)
private theorem t421341_421342 : SumOk 7825889 127781 2797 2689 109 (-3813) := Fast.checkedFast (by decide +kernel)
private theorem t421340_421342 : SumOk 7825889 127781 2797 2497 301 (-3326) := join (v:=7825889) (i:=127781) (s:=2797) (a:=2497) (n:=192) (m:=109) (z:=487) (w:=(-3813)) t421340_421341 t421341_421342
private theorem t421338_421342 : SumOk 7825889 127781 2797 2113 685 (-2017) := join (v:=7825889) (i:=127781) (s:=2797) (a:=2113) (n:=384) (m:=301) (z:=1309) (w:=(-3326)) t421338_421340 t421340_421342
private theorem t421334_421342 : SumOk 7825889 127781 2797 1345 1453 (-8879) := join (v:=7825889) (i:=127781) (s:=2797) (a:=1345) (n:=768) (m:=685) (z:=(-6862)) (w:=(-2017)) t421334_421338 t421338_421342
private theorem t421327_421342 : SumOk 7825889 127781 2797 1 2797 1 := join (v:=7825889) (i:=127781) (s:=2797) (a:=1) (n:=1344) (m:=1453) (z:=8880) (w:=(-8879)) t421327_421334 t421334_421342
public theorem p6 : SumOk 7825889 127781 2797 1 2797 1 := t421327_421342
private theorem t421342_421343 : SumOk 7824297 127807 2797 1 192 (-107665) := Fast.checkedFast (by decide +kernel)
private theorem t421343_421344 : SumOk 7824297 127807 2797 193 192 113683 := Fast.checkedFast (by decide +kernel)
private theorem t421344_421345 : SumOk 7824297 127807 2797 385 192 74353 := Fast.checkedFast (by decide +kernel)
private theorem t421343_421345 : SumOk 7824297 127807 2797 193 384 188036 := join (v:=7824297) (i:=127807) (s:=2797) (a:=193) (n:=192) (m:=192) (z:=113683) (w:=74353) t421343_421344 t421344_421345
private theorem t421342_421345 : SumOk 7824297 127807 2797 1 576 80371 := join (v:=7824297) (i:=127807) (s:=2797) (a:=1) (n:=192) (m:=384) (z:=(-107665)) (w:=188036) t421342_421343 t421343_421345
private theorem t421345_421346 : SumOk 7824297 127807 2797 577 192 (-78838) := Fast.checkedFast (by decide +kernel)
private theorem t421346_421347 : SumOk 7824297 127807 2797 769 192 36616 := Fast.checkedFast (by decide +kernel)
private theorem t421345_421347 : SumOk 7824297 127807 2797 577 384 (-42222) := join (v:=7824297) (i:=127807) (s:=2797) (a:=577) (n:=192) (m:=192) (z:=(-78838)) (w:=36616) t421345_421346 t421346_421347
private theorem t421347_421348 : SumOk 7824297 127807 2797 961 192 (-52297) := Fast.checkedFast (by decide +kernel)
private theorem t421348_421349 : SumOk 7824297 127807 2797 1153 192 23013 := Fast.checkedFast (by decide +kernel)
private theorem t421347_421349 : SumOk 7824297 127807 2797 961 384 (-29284) := join (v:=7824297) (i:=127807) (s:=2797) (a:=961) (n:=192) (m:=192) (z:=(-52297)) (w:=23013) t421347_421348 t421348_421349
private theorem t421345_421349 : SumOk 7824297 127807 2797 577 768 (-71506) := join (v:=7824297) (i:=127807) (s:=2797) (a:=577) (n:=384) (m:=384) (z:=(-42222)) (w:=(-29284)) t421345_421347 t421347_421349
private theorem t421342_421349 : SumOk 7824297 127807 2797 1 1344 8865 := join (v:=7824297) (i:=127807) (s:=2797) (a:=1) (n:=576) (m:=768) (z:=80371) (w:=(-71506)) t421342_421345 t421345_421349
private theorem t421349_421350 : SumOk 7824297 127807 2797 1345 192 (-884) := Fast.checkedFast (by decide +kernel)
private theorem t421350_421351 : SumOk 7824297 127807 2797 1537 192 (-13795) := Fast.checkedFast (by decide +kernel)
private theorem t421349_421351 : SumOk 7824297 127807 2797 1345 384 (-14679) := join (v:=7824297) (i:=127807) (s:=2797) (a:=1345) (n:=192) (m:=192) (z:=(-884)) (w:=(-13795)) t421349_421350 t421350_421351
private theorem t421351_421352 : SumOk 7824297 127807 2797 1729 192 2419 := Fast.checkedFast (by decide +kernel)
private theorem t421352_421353 : SumOk 7824297 127807 2797 1921 192 5388 := Fast.checkedFast (by decide +kernel)
private theorem t421351_421353 : SumOk 7824297 127807 2797 1729 384 7807 := join (v:=7824297) (i:=127807) (s:=2797) (a:=1729) (n:=192) (m:=192) (z:=2419) (w:=5388) t421351_421352 t421352_421353
private theorem t421349_421353 : SumOk 7824297 127807 2797 1345 768 (-6872) := join (v:=7824297) (i:=127807) (s:=2797) (a:=1345) (n:=384) (m:=384) (z:=(-14679)) (w:=7807) t421349_421351 t421351_421353
private theorem t421353_421354 : SumOk 7824297 127807 2797 2113 192 172 := Fast.checkedFast (by decide +kernel)
private theorem t421354_421355 : SumOk 7824297 127807 2797 2305 192 1160 := Fast.checkedFast (by decide +kernel)
private theorem t421353_421355 : SumOk 7824297 127807 2797 2113 384 1332 := join (v:=7824297) (i:=127807) (s:=2797) (a:=2113) (n:=192) (m:=192) (z:=172) (w:=1160) t421353_421354 t421354_421355
private theorem t421355_421356 : SumOk 7824297 127807 2797 2497 192 483 := Fast.checkedFast (by decide +kernel)
private theorem t421356_421357 : SumOk 7824297 127807 2797 2689 109 (-3807) := Fast.checkedFast (by decide +kernel)
private theorem t421355_421357 : SumOk 7824297 127807 2797 2497 301 (-3324) := join (v:=7824297) (i:=127807) (s:=2797) (a:=2497) (n:=192) (m:=109) (z:=483) (w:=(-3807)) t421355_421356 t421356_421357
private theorem t421353_421357 : SumOk 7824297 127807 2797 2113 685 (-1992) := join (v:=7824297) (i:=127807) (s:=2797) (a:=2113) (n:=384) (m:=301) (z:=1332) (w:=(-3324)) t421353_421355 t421355_421357
private theorem t421349_421357 : SumOk 7824297 127807 2797 1345 1453 (-8864) := join (v:=7824297) (i:=127807) (s:=2797) (a:=1345) (n:=768) (m:=685) (z:=(-6872)) (w:=(-1992)) t421349_421353 t421353_421357
private theorem t421342_421357 : SumOk 7824297 127807 2797 1 2797 1 := join (v:=7824297) (i:=127807) (s:=2797) (a:=1) (n:=1344) (m:=1453) (z:=8865) (w:=(-8864)) t421342_421349 t421349_421357
public theorem p7 : SumOk 7824297 127807 2797 1 2797 1 := t421342_421357
private theorem t421357_421358 : SumOk 7823685 127817 2797 1 192 (-107660) := Fast.checkedFast (by decide +kernel)
private theorem t421358_421359 : SumOk 7823685 127817 2797 193 192 113706 := Fast.checkedFast (by decide +kernel)
private theorem t421359_421360 : SumOk 7823685 127817 2797 385 192 74333 := Fast.checkedFast (by decide +kernel)
private theorem t421358_421360 : SumOk 7823685 127817 2797 193 384 188039 := join (v:=7823685) (i:=127817) (s:=2797) (a:=193) (n:=192) (m:=192) (z:=113706) (w:=74333) t421358_421359 t421359_421360
private theorem t421357_421360 : SumOk 7823685 127817 2797 1 576 80379 := join (v:=7823685) (i:=127817) (s:=2797) (a:=1) (n:=192) (m:=384) (z:=(-107660)) (w:=188039) t421357_421358 t421358_421360
private theorem t421360_421361 : SumOk 7823685 127817 2797 577 192 (-78835) := Fast.checkedFast (by decide +kernel)
private theorem t421361_421362 : SumOk 7823685 127817 2797 769 192 36600 := Fast.checkedFast (by decide +kernel)
private theorem t421360_421362 : SumOk 7823685 127817 2797 577 384 (-42235) := join (v:=7823685) (i:=127817) (s:=2797) (a:=577) (n:=192) (m:=192) (z:=(-78835)) (w:=36600) t421360_421361 t421361_421362
private theorem t421362_421363 : SumOk 7823685 127817 2797 961 192 (-52275) := Fast.checkedFast (by decide +kernel)
private theorem t421363_421364 : SumOk 7823685 127817 2797 1153 192 23006 := Fast.checkedFast (by decide +kernel)
private theorem t421362_421364 : SumOk 7823685 127817 2797 961 384 (-29269) := join (v:=7823685) (i:=127817) (s:=2797) (a:=961) (n:=192) (m:=192) (z:=(-52275)) (w:=23006) t421362_421363 t421363_421364
private theorem t421360_421364 : SumOk 7823685 127817 2797 577 768 (-71504) := join (v:=7823685) (i:=127817) (s:=2797) (a:=577) (n:=384) (m:=384) (z:=(-42235)) (w:=(-29269)) t421360_421362 t421362_421364
private theorem t421357_421364 : SumOk 7823685 127817 2797 1 1344 8875 := join (v:=7823685) (i:=127817) (s:=2797) (a:=1) (n:=576) (m:=768) (z:=80379) (w:=(-71504)) t421357_421360 t421360_421364
private theorem t421364_421365 : SumOk 7823685 127817 2797 1345 192 (-880) := Fast.checkedFast (by decide +kernel)
private theorem t421365_421366 : SumOk 7823685 127817 2797 1537 192 (-13788) := Fast.checkedFast (by decide +kernel)
private theorem t421364_421366 : SumOk 7823685 127817 2797 1345 384 (-14668) := join (v:=7823685) (i:=127817) (s:=2797) (a:=1345) (n:=192) (m:=192) (z:=(-880)) (w:=(-13788)) t421364_421365 t421365_421366
private theorem t421366_421367 : SumOk 7823685 127817 2797 1729 192 2424 := Fast.checkedFast (by decide +kernel)
private theorem t421367_421368 : SumOk 7823685 127817 2797 1921 192 5376 := Fast.checkedFast (by decide +kernel)
private theorem t421366_421368 : SumOk 7823685 127817 2797 1729 384 7800 := join (v:=7823685) (i:=127817) (s:=2797) (a:=1729) (n:=192) (m:=192) (z:=2424) (w:=5376) t421366_421367 t421367_421368
private theorem t421364_421368 : SumOk 7823685 127817 2797 1345 768 (-6868) := join (v:=7823685) (i:=127817) (s:=2797) (a:=1345) (n:=384) (m:=384) (z:=(-14668)) (w:=7800) t421364_421366 t421366_421368
private theorem t421368_421369 : SumOk 7823685 127817 2797 2113 192 159 := Fast.checkedFast (by decide +kernel)
private theorem t421369_421370 : SumOk 7823685 127817 2797 2305 192 1166 := Fast.checkedFast (by decide +kernel)
private theorem t421368_421370 : SumOk 7823685 127817 2797 2113 384 1325 := join (v:=7823685) (i:=127817) (s:=2797) (a:=2113) (n:=192) (m:=192) (z:=159) (w:=1166) t421368_421369 t421369_421370
private theorem t421370_421371 : SumOk 7823685 127817 2797 2497 192 474 := Fast.checkedFast (by decide +kernel)
private theorem t421371_421372 : SumOk 7823685 127817 2797 2689 109 (-3805) := Fast.checkedFast (by decide +kernel)
private theorem t421370_421372 : SumOk 7823685 127817 2797 2497 301 (-3331) := join (v:=7823685) (i:=127817) (s:=2797) (a:=2497) (n:=192) (m:=109) (z:=474) (w:=(-3805)) t421370_421371 t421371_421372
private theorem t421368_421372 : SumOk 7823685 127817 2797 2113 685 (-2006) := join (v:=7823685) (i:=127817) (s:=2797) (a:=2113) (n:=384) (m:=301) (z:=1325) (w:=(-3331)) t421368_421370 t421370_421372
private theorem t421364_421372 : SumOk 7823685 127817 2797 1345 1453 (-8874) := join (v:=7823685) (i:=127817) (s:=2797) (a:=1345) (n:=768) (m:=685) (z:=(-6868)) (w:=(-2006)) t421364_421368 t421368_421372
private theorem t421357_421372 : SumOk 7823685 127817 2797 1 2797 1 := join (v:=7823685) (i:=127817) (s:=2797) (a:=1) (n:=1344) (m:=1453) (z:=8875) (w:=(-8874)) t421357_421364 t421364_421372
public theorem p8 : SumOk 7823685 127817 2797 1 2797 1 := t421357_421372
private theorem t421372_421373 : SumOk 7823563 127819 2797 1 192 (-107662) := Fast.checkedFast (by decide +kernel)
private theorem t421373_421374 : SumOk 7823563 127819 2797 193 192 113696 := Fast.checkedFast (by decide +kernel)
private theorem t421374_421375 : SumOk 7823563 127819 2797 385 192 74335 := Fast.checkedFast (by decide +kernel)
private theorem t421373_421375 : SumOk 7823563 127819 2797 193 384 188031 := join (v:=7823563) (i:=127819) (s:=2797) (a:=193) (n:=192) (m:=192) (z:=113696) (w:=74335) t421373_421374 t421374_421375
private theorem t421372_421375 : SumOk 7823563 127819 2797 1 576 80369 := join (v:=7823563) (i:=127819) (s:=2797) (a:=1) (n:=192) (m:=384) (z:=(-107662)) (w:=188031) t421372_421373 t421373_421375
private theorem t421375_421376 : SumOk 7823563 127819 2797 577 192 (-78830) := Fast.checkedFast (by decide +kernel)
private theorem t421376_421377 : SumOk 7823563 127819 2797 769 192 36607 := Fast.checkedFast (by decide +kernel)
private theorem t421375_421377 : SumOk 7823563 127819 2797 577 384 (-42223) := join (v:=7823563) (i:=127819) (s:=2797) (a:=577) (n:=192) (m:=192) (z:=(-78830)) (w:=36607) t421375_421376 t421376_421377
private theorem t421377_421378 : SumOk 7823563 127819 2797 961 192 (-52280) := Fast.checkedFast (by decide +kernel)
private theorem t421378_421379 : SumOk 7823563 127819 2797 1153 192 23005 := Fast.checkedFast (by decide +kernel)
private theorem t421377_421379 : SumOk 7823563 127819 2797 961 384 (-29275) := join (v:=7823563) (i:=127819) (s:=2797) (a:=961) (n:=192) (m:=192) (z:=(-52280)) (w:=23005) t421377_421378 t421378_421379
private theorem t421375_421379 : SumOk 7823563 127819 2797 577 768 (-71498) := join (v:=7823563) (i:=127819) (s:=2797) (a:=577) (n:=384) (m:=384) (z:=(-42223)) (w:=(-29275)) t421375_421377 t421377_421379
private theorem t421372_421379 : SumOk 7823563 127819 2797 1 1344 8871 := join (v:=7823563) (i:=127819) (s:=2797) (a:=1) (n:=576) (m:=768) (z:=80369) (w:=(-71498)) t421372_421375 t421375_421379
private theorem t421379_421380 : SumOk 7823563 127819 2797 1345 192 (-882) := Fast.checkedFast (by decide +kernel)
private theorem t421380_421381 : SumOk 7823563 127819 2797 1537 192 (-13790) := Fast.checkedFast (by decide +kernel)
private theorem t421379_421381 : SumOk 7823563 127819 2797 1345 384 (-14672) := join (v:=7823563) (i:=127819) (s:=2797) (a:=1345) (n:=192) (m:=192) (z:=(-882)) (w:=(-13790)) t421379_421380 t421380_421381
private theorem t421381_421382 : SumOk 7823563 127819 2797 1729 192 2423 := Fast.checkedFast (by decide +kernel)
private theorem t421382_421383 : SumOk 7823563 127819 2797 1921 192 5371 := Fast.checkedFast (by decide +kernel)
private theorem t421381_421383 : SumOk 7823563 127819 2797 1729 384 7794 := join (v:=7823563) (i:=127819) (s:=2797) (a:=1729) (n:=192) (m:=192) (z:=2423) (w:=5371) t421381_421382 t421382_421383
private theorem t421379_421383 : SumOk 7823563 127819 2797 1345 768 (-6878) := join (v:=7823563) (i:=127819) (s:=2797) (a:=1345) (n:=384) (m:=384) (z:=(-14672)) (w:=7794) t421379_421381 t421381_421383
private theorem t421383_421384 : SumOk 7823563 127819 2797 2113 192 163 := Fast.checkedFast (by decide +kernel)
private theorem t421384_421385 : SumOk 7823563 127819 2797 2305 192 1169 := Fast.checkedFast (by decide +kernel)
private theorem t421383_421385 : SumOk 7823563 127819 2797 2113 384 1332 := join (v:=7823563) (i:=127819) (s:=2797) (a:=2113) (n:=192) (m:=192) (z:=163) (w:=1169) t421383_421384 t421384_421385
private theorem t421385_421386 : SumOk 7823563 127819 2797 2497 192 480 := Fast.checkedFast (by decide +kernel)
private theorem t421386_421387 : SumOk 7823563 127819 2797 2689 109 (-3804) := Fast.checkedFast (by decide +kernel)
private theorem t421385_421387 : SumOk 7823563 127819 2797 2497 301 (-3324) := join (v:=7823563) (i:=127819) (s:=2797) (a:=2497) (n:=192) (m:=109) (z:=480) (w:=(-3804)) t421385_421386 t421386_421387
private theorem t421383_421387 : SumOk 7823563 127819 2797 2113 685 (-1992) := join (v:=7823563) (i:=127819) (s:=2797) (a:=2113) (n:=384) (m:=301) (z:=1332) (w:=(-3324)) t421383_421385 t421385_421387
private theorem t421379_421387 : SumOk 7823563 127819 2797 1345 1453 (-8870) := join (v:=7823563) (i:=127819) (s:=2797) (a:=1345) (n:=768) (m:=685) (z:=(-6878)) (w:=(-1992)) t421379_421383 t421383_421387
private theorem t421372_421387 : SumOk 7823563 127819 2797 1 2797 1 := join (v:=7823563) (i:=127819) (s:=2797) (a:=1) (n:=1344) (m:=1453) (z:=8871) (w:=(-8870)) t421372_421379 t421379_421387
public theorem p9 : SumOk 7823563 127819 2797 1 2797 1 := t421372_421387
private theorem t421387_421388 : SumOk 7822461 127837 2796 1 192 (-107625) := Fast.checkedFast (by decide +kernel)
private theorem t421388_421389 : SumOk 7822461 127837 2796 193 192 113676 := Fast.checkedFast (by decide +kernel)
private theorem t421389_421390 : SumOk 7822461 127837 2796 385 192 74312 := Fast.checkedFast (by decide +kernel)
private theorem t421388_421390 : SumOk 7822461 127837 2796 193 384 187988 := join (v:=7822461) (i:=127837) (s:=2796) (a:=193) (n:=192) (m:=192) (z:=113676) (w:=74312) t421388_421389 t421389_421390
private theorem t421387_421390 : SumOk 7822461 127837 2796 1 576 80363 := join (v:=7822461) (i:=127837) (s:=2796) (a:=1) (n:=192) (m:=384) (z:=(-107625)) (w:=187988) t421387_421388 t421388_421390
private theorem t421390_421391 : SumOk 7822461 127837 2796 577 192 (-78838) := Fast.checkedFast (by decide +kernel)
private theorem t421391_421392 : SumOk 7822461 127837 2796 769 192 36604 := Fast.checkedFast (by decide +kernel)
private theorem t421390_421392 : SumOk 7822461 127837 2796 577 384 (-42234) := join (v:=7822461) (i:=127837) (s:=2796) (a:=577) (n:=192) (m:=192) (z:=(-78838)) (w:=36604) t421390_421391 t421391_421392
private theorem t421392_421393 : SumOk 7822461 127837 2796 961 192 (-52287) := Fast.checkedFast (by decide +kernel)
private theorem t421393_421394 : SumOk 7822461 127837 2796 1153 192 23013 := Fast.checkedFast (by decide +kernel)
private theorem t421392_421394 : SumOk 7822461 127837 2796 961 384 (-29274) := join (v:=7822461) (i:=127837) (s:=2796) (a:=961) (n:=192) (m:=192) (z:=(-52287)) (w:=23013) t421392_421393 t421393_421394
private theorem t421390_421394 : SumOk 7822461 127837 2796 577 768 (-71508) := join (v:=7822461) (i:=127837) (s:=2796) (a:=577) (n:=384) (m:=384) (z:=(-42234)) (w:=(-29274)) t421390_421392 t421392_421394
private theorem t421387_421394 : SumOk 7822461 127837 2796 1 1344 8855 := join (v:=7822461) (i:=127837) (s:=2796) (a:=1) (n:=576) (m:=768) (z:=80363) (w:=(-71508)) t421387_421390 t421390_421394
private theorem t421394_421395 : SumOk 7822461 127837 2796 1345 192 (-869) := Fast.checkedFast (by decide +kernel)
private theorem t421395_421396 : SumOk 7822461 127837 2796 1537 192 (-13787) := Fast.checkedFast (by decide +kernel)
private theorem t421394_421396 : SumOk 7822461 127837 2796 1345 384 (-14656) := join (v:=7822461) (i:=127837) (s:=2796) (a:=1345) (n:=192) (m:=192) (z:=(-869)) (w:=(-13787)) t421394_421395 t421395_421396
private theorem t421396_421397 : SumOk 7822461 127837 2796 1729 192 2444 := Fast.checkedFast (by decide +kernel)
private theorem t421397_421398 : SumOk 7822461 127837 2796 1921 192 5367 := Fast.checkedFast (by decide +kernel)
private theorem t421396_421398 : SumOk 7822461 127837 2796 1729 384 7811 := join (v:=7822461) (i:=127837) (s:=2796) (a:=1729) (n:=192) (m:=192) (z:=2444) (w:=5367) t421396_421397 t421397_421398
private theorem t421394_421398 : SumOk 7822461 127837 2796 1345 768 (-6845) := join (v:=7822461) (i:=127837) (s:=2796) (a:=1345) (n:=384) (m:=384) (z:=(-14656)) (w:=7811) t421394_421396 t421396_421398
private theorem t421398_421399 : SumOk 7822461 127837 2796 2113 192 166 := Fast.checkedFast (by decide +kernel)
private theorem t421399_421400 : SumOk 7822461 127837 2796 2305 192 1164 := Fast.checkedFast (by decide +kernel)
private theorem t421398_421400 : SumOk 7822461 127837 2796 2113 384 1330 := join (v:=7822461) (i:=127837) (s:=2796) (a:=2113) (n:=192) (m:=192) (z:=166) (w:=1164) t421398_421399 t421399_421400
private theorem t421400_421401 : SumOk 7822461 127837 2796 2497 192 458 := Fast.checkedFast (by decide +kernel)
private theorem t421401_421402 : SumOk 7822461 127837 2796 2689 108 (-3797) := Fast.checkedFast (by decide +kernel)
private theorem t421400_421402 : SumOk 7822461 127837 2796 2497 300 (-3339) := join (v:=7822461) (i:=127837) (s:=2796) (a:=2497) (n:=192) (m:=108) (z:=458) (w:=(-3797)) t421400_421401 t421401_421402
private theorem t421398_421402 : SumOk 7822461 127837 2796 2113 684 (-2009) := join (v:=7822461) (i:=127837) (s:=2796) (a:=2113) (n:=384) (m:=300) (z:=1330) (w:=(-3339)) t421398_421400 t421400_421402
private theorem t421394_421402 : SumOk 7822461 127837 2796 1345 1452 (-8854) := join (v:=7822461) (i:=127837) (s:=2796) (a:=1345) (n:=768) (m:=684) (z:=(-6845)) (w:=(-2009)) t421394_421398 t421398_421402
private theorem t421387_421402 : SumOk 7822461 127837 2796 1 2796 1 := join (v:=7822461) (i:=127837) (s:=2796) (a:=1) (n:=1344) (m:=1452) (z:=8855) (w:=(-8854)) t421387_421394 t421394_421402
public theorem p10 : SumOk 7822461 127837 2796 1 2796 1 := t421387_421402
private theorem t421402_421403 : SumOk 7822094 127843 2796 1 192 (-107653) := Fast.checkedFast (by decide +kernel)
private theorem t421403_421404 : SumOk 7822094 127843 2796 193 192 113688 := Fast.checkedFast (by decide +kernel)
private theorem t421404_421405 : SumOk 7822094 127843 2796 385 192 74311 := Fast.checkedFast (by decide +kernel)
private theorem t421403_421405 : SumOk 7822094 127843 2796 193 384 187999 := join (v:=7822094) (i:=127843) (s:=2796) (a:=193) (n:=192) (m:=192) (z:=113688) (w:=74311) t421403_421404 t421404_421405
private theorem t421402_421405 : SumOk 7822094 127843 2796 1 576 80346 := join (v:=7822094) (i:=127843) (s:=2796) (a:=1) (n:=192) (m:=384) (z:=(-107653)) (w:=187999) t421402_421403 t421403_421405
private theorem t421405_421406 : SumOk 7822094 127843 2796 577 192 (-78821) := Fast.checkedFast (by decide +kernel)
private theorem t421406_421407 : SumOk 7822094 127843 2796 769 192 36602 := Fast.checkedFast (by decide +kernel)
private theorem t421405_421407 : SumOk 7822094 127843 2796 577 384 (-42219) := join (v:=7822094) (i:=127843) (s:=2796) (a:=577) (n:=192) (m:=192) (z:=(-78821)) (w:=36602) t421405_421406 t421406_421407
private theorem t421407_421408 : SumOk 7822094 127843 2796 961 192 (-52288) := Fast.checkedFast (by decide +kernel)
private theorem t421408_421409 : SumOk 7822094 127843 2796 1153 192 23005 := Fast.checkedFast (by decide +kernel)
private theorem t421407_421409 : SumOk 7822094 127843 2796 961 384 (-29283) := join (v:=7822094) (i:=127843) (s:=2796) (a:=961) (n:=192) (m:=192) (z:=(-52288)) (w:=23005) t421407_421408 t421408_421409
private theorem t421405_421409 : SumOk 7822094 127843 2796 577 768 (-71502) := join (v:=7822094) (i:=127843) (s:=2796) (a:=577) (n:=384) (m:=384) (z:=(-42219)) (w:=(-29283)) t421405_421407 t421407_421409
private theorem t421402_421409 : SumOk 7822094 127843 2796 1 1344 8844 := join (v:=7822094) (i:=127843) (s:=2796) (a:=1) (n:=576) (m:=768) (z:=80346) (w:=(-71502)) t421402_421405 t421405_421409
private theorem t421409_421410 : SumOk 7822094 127843 2796 1345 192 (-872) := Fast.checkedFast (by decide +kernel)
private theorem t421410_421411 : SumOk 7822094 127843 2796 1537 192 (-13771) := Fast.checkedFast (by decide +kernel)
private theorem t421409_421411 : SumOk 7822094 127843 2796 1345 384 (-14643) := join (v:=7822094) (i:=127843) (s:=2796) (a:=1345) (n:=192) (m:=192) (z:=(-872)) (w:=(-13771)) t421409_421410 t421410_421411
private theorem t421411_421412 : SumOk 7822094 127843 2796 1729 192 2436 := Fast.checkedFast (by decide +kernel)
private theorem t421412_421413 : SumOk 7822094 127843 2796 1921 192 5364 := Fast.checkedFast (by decide +kernel)
private theorem t421411_421413 : SumOk 7822094 127843 2796 1729 384 7800 := join (v:=7822094) (i:=127843) (s:=2796) (a:=1729) (n:=192) (m:=192) (z:=2436) (w:=5364) t421411_421412 t421412_421413
private theorem t421409_421413 : SumOk 7822094 127843 2796 1345 768 (-6843) := join (v:=7822094) (i:=127843) (s:=2796) (a:=1345) (n:=384) (m:=384) (z:=(-14643)) (w:=7800) t421409_421411 t421411_421413
private theorem t421413_421414 : SumOk 7822094 127843 2796 2113 192 170 := Fast.checkedFast (by decide +kernel)
private theorem t421414_421415 : SumOk 7822094 127843 2796 2305 192 1150 := Fast.checkedFast (by decide +kernel)
private theorem t421413_421415 : SumOk 7822094 127843 2796 2113 384 1320 := join (v:=7822094) (i:=127843) (s:=2796) (a:=2113) (n:=192) (m:=192) (z:=170) (w:=1150) t421413_421414 t421414_421415
private theorem t421415_421416 : SumOk 7822094 127843 2796 2497 192 470 := Fast.checkedFast (by decide +kernel)
private theorem t421416_421417 : SumOk 7822094 127843 2796 2689 108 (-3790) := Fast.checkedFast (by decide +kernel)
private theorem t421415_421417 : SumOk 7822094 127843 2796 2497 300 (-3320) := join (v:=7822094) (i:=127843) (s:=2796) (a:=2497) (n:=192) (m:=108) (z:=470) (w:=(-3790)) t421415_421416 t421416_421417
private theorem t421413_421417 : SumOk 7822094 127843 2796 2113 684 (-2000) := join (v:=7822094) (i:=127843) (s:=2796) (a:=2113) (n:=384) (m:=300) (z:=1320) (w:=(-3320)) t421413_421415 t421415_421417
private theorem t421409_421417 : SumOk 7822094 127843 2796 1345 1452 (-8843) := join (v:=7822094) (i:=127843) (s:=2796) (a:=1345) (n:=768) (m:=684) (z:=(-6843)) (w:=(-2000)) t421409_421413 t421413_421417
private theorem t421402_421417 : SumOk 7822094 127843 2796 1 2796 1 := join (v:=7822094) (i:=127843) (s:=2796) (a:=1) (n:=1344) (m:=1452) (z:=8844) (w:=(-8843)) t421402_421409 t421409_421417
public theorem p11 : SumOk 7822094 127843 2796 1 2796 1 := t421402_421417
private theorem t421417_421418 : SumOk 7821727 127849 2796 1 192 (-107656) := Fast.checkedFast (by decide +kernel)
private theorem t421418_421419 : SumOk 7821727 127849 2796 193 192 113671 := Fast.checkedFast (by decide +kernel)
private theorem t421419_421420 : SumOk 7821727 127849 2796 385 192 74306 := Fast.checkedFast (by decide +kernel)
private theorem t421418_421420 : SumOk 7821727 127849 2796 193 384 187977 := join (v:=7821727) (i:=127849) (s:=2796) (a:=193) (n:=192) (m:=192) (z:=113671) (w:=74306) t421418_421419 t421419_421420
private theorem t421417_421420 : SumOk 7821727 127849 2796 1 576 80321 := join (v:=7821727) (i:=127849) (s:=2796) (a:=1) (n:=192) (m:=384) (z:=(-107656)) (w:=187977) t421417_421418 t421418_421420
private theorem t421420_421421 : SumOk 7821727 127849 2796 577 192 (-78807) := Fast.checkedFast (by decide +kernel)
private theorem t421421_421422 : SumOk 7821727 127849 2796 769 192 36609 := Fast.checkedFast (by decide +kernel)
private theorem t421420_421422 : SumOk 7821727 127849 2796 577 384 (-42198) := join (v:=7821727) (i:=127849) (s:=2796) (a:=577) (n:=192) (m:=192) (z:=(-78807)) (w:=36609) t421420_421421 t421421_421422
private theorem t421422_421423 : SumOk 7821727 127849 2796 961 192 (-52280) := Fast.checkedFast (by decide +kernel)
private theorem t421423_421424 : SumOk 7821727 127849 2796 1153 192 23001 := Fast.checkedFast (by decide +kernel)
private theorem t421422_421424 : SumOk 7821727 127849 2796 961 384 (-29279) := join (v:=7821727) (i:=127849) (s:=2796) (a:=961) (n:=192) (m:=192) (z:=(-52280)) (w:=23001) t421422_421423 t421423_421424
private theorem t421420_421424 : SumOk 7821727 127849 2796 577 768 (-71477) := join (v:=7821727) (i:=127849) (s:=2796) (a:=577) (n:=384) (m:=384) (z:=(-42198)) (w:=(-29279)) t421420_421422 t421422_421424
private theorem t421417_421424 : SumOk 7821727 127849 2796 1 1344 8844 := join (v:=7821727) (i:=127849) (s:=2796) (a:=1) (n:=576) (m:=768) (z:=80321) (w:=(-71477)) t421417_421420 t421420_421424
private theorem t421424_421425 : SumOk 7821727 127849 2796 1345 192 (-867) := Fast.checkedFast (by decide +kernel)
private theorem t421425_421426 : SumOk 7821727 127849 2796 1537 192 (-13778) := Fast.checkedFast (by decide +kernel)
private theorem t421424_421426 : SumOk 7821727 127849 2796 1345 384 (-14645) := join (v:=7821727) (i:=127849) (s:=2796) (a:=1345) (n:=192) (m:=192) (z:=(-867)) (w:=(-13778)) t421424_421425 t421425_421426
private theorem t421426_421427 : SumOk 7821727 127849 2796 1729 192 2428 := Fast.checkedFast (by decide +kernel)
private theorem t421427_421428 : SumOk 7821727 127849 2796 1921 192 5378 := Fast.checkedFast (by decide +kernel)
private theorem t421426_421428 : SumOk 7821727 127849 2796 1729 384 7806 := join (v:=7821727) (i:=127849) (s:=2796) (a:=1729) (n:=192) (m:=192) (z:=2428) (w:=5378) t421426_421427 t421427_421428
private theorem t421424_421428 : SumOk 7821727 127849 2796 1345 768 (-6839) := join (v:=7821727) (i:=127849) (s:=2796) (a:=1345) (n:=384) (m:=384) (z:=(-14645)) (w:=7806) t421424_421426 t421426_421428
private theorem t421428_421429 : SumOk 7821727 127849 2796 2113 192 178 := Fast.checkedFast (by decide +kernel)
private theorem t421429_421430 : SumOk 7821727 127849 2796 2305 192 1148 := Fast.checkedFast (by decide +kernel)
private theorem t421428_421430 : SumOk 7821727 127849 2796 2113 384 1326 := join (v:=7821727) (i:=127849) (s:=2796) (a:=2113) (n:=192) (m:=192) (z:=178) (w:=1148) t421428_421429 t421429_421430
private theorem t421430_421431 : SumOk 7821727 127849 2796 2497 192 460 := Fast.checkedFast (by decide +kernel)
private theorem t421431_421432 : SumOk 7821727 127849 2796 2689 108 (-3790) := Fast.checkedFast (by decide +kernel)
private theorem t421430_421432 : SumOk 7821727 127849 2796 2497 300 (-3330) := join (v:=7821727) (i:=127849) (s:=2796) (a:=2497) (n:=192) (m:=108) (z:=460) (w:=(-3790)) t421430_421431 t421431_421432
private theorem t421428_421432 : SumOk 7821727 127849 2796 2113 684 (-2004) := join (v:=7821727) (i:=127849) (s:=2796) (a:=2113) (n:=384) (m:=300) (z:=1326) (w:=(-3330)) t421428_421430 t421430_421432
private theorem t421424_421432 : SumOk 7821727 127849 2796 1345 1452 (-8843) := join (v:=7821727) (i:=127849) (s:=2796) (a:=1345) (n:=768) (m:=684) (z:=(-6839)) (w:=(-2004)) t421424_421428 t421428_421432
private theorem t421417_421432 : SumOk 7821727 127849 2796 1 2796 1 := join (v:=7821727) (i:=127849) (s:=2796) (a:=1) (n:=1344) (m:=1452) (z:=8844) (w:=(-8843)) t421417_421424 t421424_421432
public theorem p12 : SumOk 7821727 127849 2796 1 2796 1 := t421417_421432
private theorem t421432_421433 : SumOk 7821115 127859 2796 1 192 (-107643) := Fast.checkedFast (by decide +kernel)
private theorem t421433_421434 : SumOk 7821115 127859 2796 193 192 113667 := Fast.checkedFast (by decide +kernel)
private theorem t421434_421435 : SumOk 7821115 127859 2796 385 192 74297 := Fast.checkedFast (by decide +kernel)
private theorem t421433_421435 : SumOk 7821115 127859 2796 193 384 187964 := join (v:=7821115) (i:=127859) (s:=2796) (a:=193) (n:=192) (m:=192) (z:=113667) (w:=74297) t421433_421434 t421434_421435
private theorem t421432_421435 : SumOk 7821115 127859 2796 1 576 80321 := join (v:=7821115) (i:=127859) (s:=2796) (a:=1) (n:=192) (m:=384) (z:=(-107643)) (w:=187964) t421432_421433 t421433_421435
private theorem t421435_421436 : SumOk 7821115 127859 2796 577 192 (-78785) := Fast.checkedFast (by decide +kernel)
private theorem t421436_421437 : SumOk 7821115 127859 2796 769 192 36612 := Fast.checkedFast (by decide +kernel)
private theorem t421435_421437 : SumOk 7821115 127859 2796 577 384 (-42173) := join (v:=7821115) (i:=127859) (s:=2796) (a:=577) (n:=192) (m:=192) (z:=(-78785)) (w:=36612) t421435_421436 t421436_421437
private theorem t421437_421438 : SumOk 7821115 127859 2796 961 192 (-52291) := Fast.checkedFast (by decide +kernel)
private theorem t421438_421439 : SumOk 7821115 127859 2796 1153 192 23007 := Fast.checkedFast (by decide +kernel)
private theorem t421437_421439 : SumOk 7821115 127859 2796 961 384 (-29284) := join (v:=7821115) (i:=127859) (s:=2796) (a:=961) (n:=192) (m:=192) (z:=(-52291)) (w:=23007) t421437_421438 t421438_421439
private theorem t421435_421439 : SumOk 7821115 127859 2796 577 768 (-71457) := join (v:=7821115) (i:=127859) (s:=2796) (a:=577) (n:=384) (m:=384) (z:=(-42173)) (w:=(-29284)) t421435_421437 t421437_421439
private theorem t421432_421439 : SumOk 7821115 127859 2796 1 1344 8864 := join (v:=7821115) (i:=127859) (s:=2796) (a:=1) (n:=576) (m:=768) (z:=80321) (w:=(-71457)) t421432_421435 t421435_421439
private theorem t421439_421440 : SumOk 7821115 127859 2796 1345 192 (-878) := Fast.checkedFast (by decide +kernel)
private theorem t421440_421441 : SumOk 7821115 127859 2796 1537 192 (-13786) := Fast.checkedFast (by decide +kernel)
private theorem t421439_421441 : SumOk 7821115 127859 2796 1345 384 (-14664) := join (v:=7821115) (i:=127859) (s:=2796) (a:=1345) (n:=192) (m:=192) (z:=(-878)) (w:=(-13786)) t421439_421440 t421440_421441
private theorem t421441_421442 : SumOk 7821115 127859 2796 1729 192 2418 := Fast.checkedFast (by decide +kernel)
private theorem t421442_421443 : SumOk 7821115 127859 2796 1921 192 5382 := Fast.checkedFast (by decide +kernel)
private theorem t421441_421443 : SumOk 7821115 127859 2796 1729 384 7800 := join (v:=7821115) (i:=127859) (s:=2796) (a:=1729) (n:=192) (m:=192) (z:=2418) (w:=5382) t421441_421442 t421442_421443
private theorem t421439_421443 : SumOk 7821115 127859 2796 1345 768 (-6864) := join (v:=7821115) (i:=127859) (s:=2796) (a:=1345) (n:=384) (m:=384) (z:=(-14664)) (w:=7800) t421439_421441 t421441_421443
private theorem t421443_421444 : SumOk 7821115 127859 2796 2113 192 183 := Fast.checkedFast (by decide +kernel)
private theorem t421444_421445 : SumOk 7821115 127859 2796 2305 192 1149 := Fast.checkedFast (by decide +kernel)
private theorem t421443_421445 : SumOk 7821115 127859 2796 2113 384 1332 := join (v:=7821115) (i:=127859) (s:=2796) (a:=2113) (n:=192) (m:=192) (z:=183) (w:=1149) t421443_421444 t421444_421445
private theorem t421445_421446 : SumOk 7821115 127859 2796 2497 192 455 := Fast.checkedFast (by decide +kernel)
private theorem t421446_421447 : SumOk 7821115 127859 2796 2689 108 (-3786) := Fast.checkedFast (by decide +kernel)
private theorem t421445_421447 : SumOk 7821115 127859 2796 2497 300 (-3331) := join (v:=7821115) (i:=127859) (s:=2796) (a:=2497) (n:=192) (m:=108) (z:=455) (w:=(-3786)) t421445_421446 t421446_421447
private theorem t421443_421447 : SumOk 7821115 127859 2796 2113 684 (-1999) := join (v:=7821115) (i:=127859) (s:=2796) (a:=2113) (n:=384) (m:=300) (z:=1332) (w:=(-3331)) t421443_421445 t421445_421447
private theorem t421439_421447 : SumOk 7821115 127859 2796 1345 1452 (-8863) := join (v:=7821115) (i:=127859) (s:=2796) (a:=1345) (n:=768) (m:=684) (z:=(-6864)) (w:=(-1999)) t421439_421443 t421443_421447
private theorem t421432_421447 : SumOk 7821115 127859 2796 1 2796 1 := join (v:=7821115) (i:=127859) (s:=2796) (a:=1) (n:=1344) (m:=1452) (z:=8864) (w:=(-8863)) t421432_421439 t421439_421447
public theorem p13 : SumOk 7821115 127859 2796 1 2796 1 := t421432_421447
private theorem t421447_421448 : SumOk 7820626 127867 2796 1 192 (-107629) := Fast.checkedFast (by decide +kernel)
private theorem t421448_421449 : SumOk 7820626 127867 2796 193 192 113701 := Fast.checkedFast (by decide +kernel)
private theorem t421449_421450 : SumOk 7820626 127867 2796 385 192 74274 := Fast.checkedFast (by decide +kernel)
private theorem t421448_421450 : SumOk 7820626 127867 2796 193 384 187975 := join (v:=7820626) (i:=127867) (s:=2796) (a:=193) (n:=192) (m:=192) (z:=113701) (w:=74274) t421448_421449 t421449_421450
private theorem t421447_421450 : SumOk 7820626 127867 2796 1 576 80346 := join (v:=7820626) (i:=127867) (s:=2796) (a:=1) (n:=192) (m:=384) (z:=(-107629)) (w:=187975) t421447_421448 t421448_421450
private theorem t421450_421451 : SumOk 7820626 127867 2796 577 192 (-78799) := Fast.checkedFast (by decide +kernel)
private theorem t421451_421452 : SumOk 7820626 127867 2796 769 192 36609 := Fast.checkedFast (by decide +kernel)
private theorem t421450_421452 : SumOk 7820626 127867 2796 577 384 (-42190) := join (v:=7820626) (i:=127867) (s:=2796) (a:=577) (n:=192) (m:=192) (z:=(-78799)) (w:=36609) t421450_421451 t421451_421452
private theorem t421452_421453 : SumOk 7820626 127867 2796 961 192 (-52291) := Fast.checkedFast (by decide +kernel)
private theorem t421453_421454 : SumOk 7820626 127867 2796 1153 192 22996 := Fast.checkedFast (by decide +kernel)
private theorem t421452_421454 : SumOk 7820626 127867 2796 961 384 (-29295) := join (v:=7820626) (i:=127867) (s:=2796) (a:=961) (n:=192) (m:=192) (z:=(-52291)) (w:=22996) t421452_421453 t421453_421454
private theorem t421450_421454 : SumOk 7820626 127867 2796 577 768 (-71485) := join (v:=7820626) (i:=127867) (s:=2796) (a:=577) (n:=384) (m:=384) (z:=(-42190)) (w:=(-29295)) t421450_421452 t421452_421454
private theorem t421447_421454 : SumOk 7820626 127867 2796 1 1344 8861 := join (v:=7820626) (i:=127867) (s:=2796) (a:=1) (n:=576) (m:=768) (z:=80346) (w:=(-71485)) t421447_421450 t421450_421454
private theorem t421454_421455 : SumOk 7820626 127867 2796 1345 192 (-889) := Fast.checkedFast (by decide +kernel)
private theorem t421455_421456 : SumOk 7820626 127867 2796 1537 192 (-13783) := Fast.checkedFast (by decide +kernel)
private theorem t421454_421456 : SumOk 7820626 127867 2796 1345 384 (-14672) := join (v:=7820626) (i:=127867) (s:=2796) (a:=1345) (n:=192) (m:=192) (z:=(-889)) (w:=(-13783)) t421454_421455 t421455_421456
private theorem t421456_421457 : SumOk 7820626 127867 2796 1729 192 2416 := Fast.checkedFast (by decide +kernel)
private theorem t421457_421458 : SumOk 7820626 127867 2796 1921 192 5385 := Fast.checkedFast (by decide +kernel)
private theorem t421456_421458 : SumOk 7820626 127867 2796 1729 384 7801 := join (v:=7820626) (i:=127867) (s:=2796) (a:=1729) (n:=192) (m:=192) (z:=2416) (w:=5385) t421456_421457 t421457_421458
private theorem t421454_421458 : SumOk 7820626 127867 2796 1345 768 (-6871) := join (v:=7820626) (i:=127867) (s:=2796) (a:=1345) (n:=384) (m:=384) (z:=(-14672)) (w:=7801) t421454_421456 t421456_421458
private theorem t421458_421459 : SumOk 7820626 127867 2796 2113 192 184 := Fast.checkedFast (by decide +kernel)
private theorem t421459_421460 : SumOk 7820626 127867 2796 2305 192 1157 := Fast.checkedFast (by decide +kernel)
private theorem t421458_421460 : SumOk 7820626 127867 2796 2113 384 1341 := join (v:=7820626) (i:=127867) (s:=2796) (a:=2113) (n:=192) (m:=192) (z:=184) (w:=1157) t421458_421459 t421459_421460
private theorem t421460_421461 : SumOk 7820626 127867 2796 2497 192 455 := Fast.checkedFast (by decide +kernel)
private theorem t421461_421462 : SumOk 7820626 127867 2796 2689 108 (-3785) := Fast.checkedFast (by decide +kernel)
private theorem t421460_421462 : SumOk 7820626 127867 2796 2497 300 (-3330) := join (v:=7820626) (i:=127867) (s:=2796) (a:=2497) (n:=192) (m:=108) (z:=455) (w:=(-3785)) t421460_421461 t421461_421462
private theorem t421458_421462 : SumOk 7820626 127867 2796 2113 684 (-1989) := join (v:=7820626) (i:=127867) (s:=2796) (a:=2113) (n:=384) (m:=300) (z:=1341) (w:=(-3330)) t421458_421460 t421460_421462
private theorem t421454_421462 : SumOk 7820626 127867 2796 1345 1452 (-8860) := join (v:=7820626) (i:=127867) (s:=2796) (a:=1345) (n:=768) (m:=684) (z:=(-6871)) (w:=(-1989)) t421454_421458 t421458_421462
private theorem t421447_421462 : SumOk 7820626 127867 2796 1 2796 1 := join (v:=7820626) (i:=127867) (s:=2796) (a:=1) (n:=1344) (m:=1452) (z:=8861) (w:=(-8860)) t421447_421454 t421454_421462
public theorem p14 : SumOk 7820626 127867 2796 1 2796 1 := t421447_421462
private theorem t421462_421463 : SumOk 7820259 127873 2796 1 192 (-107636) := Fast.checkedFast (by decide +kernel)
private theorem t421463_421464 : SumOk 7820259 127873 2796 193 192 113708 := Fast.checkedFast (by decide +kernel)
private theorem t421464_421465 : SumOk 7820259 127873 2796 385 192 74264 := Fast.checkedFast (by decide +kernel)
private theorem t421463_421465 : SumOk 7820259 127873 2796 193 384 187972 := join (v:=7820259) (i:=127873) (s:=2796) (a:=193) (n:=192) (m:=192) (z:=113708) (w:=74264) t421463_421464 t421464_421465
private theorem t421462_421465 : SumOk 7820259 127873 2796 1 576 80336 := join (v:=7820259) (i:=127873) (s:=2796) (a:=1) (n:=192) (m:=384) (z:=(-107636)) (w:=187972) t421462_421463 t421463_421465
private theorem t421465_421466 : SumOk 7820259 127873 2796 577 192 (-78790) := Fast.checkedFast (by decide +kernel)
private theorem t421466_421467 : SumOk 7820259 127873 2796 769 192 36604 := Fast.checkedFast (by decide +kernel)
private theorem t421465_421467 : SumOk 7820259 127873 2796 577 384 (-42186) := join (v:=7820259) (i:=127873) (s:=2796) (a:=577) (n:=192) (m:=192) (z:=(-78790)) (w:=36604) t421465_421466 t421466_421467
private theorem t421467_421468 : SumOk 7820259 127873 2796 961 192 (-52288) := Fast.checkedFast (by decide +kernel)
private theorem t421468_421469 : SumOk 7820259 127873 2796 1153 192 22995 := Fast.checkedFast (by decide +kernel)
private theorem t421467_421469 : SumOk 7820259 127873 2796 961 384 (-29293) := join (v:=7820259) (i:=127873) (s:=2796) (a:=961) (n:=192) (m:=192) (z:=(-52288)) (w:=22995) t421467_421468 t421468_421469
private theorem t421465_421469 : SumOk 7820259 127873 2796 577 768 (-71479) := join (v:=7820259) (i:=127873) (s:=2796) (a:=577) (n:=384) (m:=384) (z:=(-42186)) (w:=(-29293)) t421465_421467 t421467_421469
private theorem t421462_421469 : SumOk 7820259 127873 2796 1 1344 8857 := join (v:=7820259) (i:=127873) (s:=2796) (a:=1) (n:=576) (m:=768) (z:=80336) (w:=(-71479)) t421462_421465 t421465_421469
private theorem t421469_421470 : SumOk 7820259 127873 2796 1345 192 (-889) := Fast.checkedFast (by decide +kernel)
private theorem t421470_421471 : SumOk 7820259 127873 2796 1537 192 (-13782) := Fast.checkedFast (by decide +kernel)
private theorem t421469_421471 : SumOk 7820259 127873 2796 1345 384 (-14671) := join (v:=7820259) (i:=127873) (s:=2796) (a:=1345) (n:=192) (m:=192) (z:=(-889)) (w:=(-13782)) t421469_421470 t421470_421471
private theorem t421471_421472 : SumOk 7820259 127873 2796 1729 192 2411 := Fast.checkedFast (by decide +kernel)
private theorem t421472_421473 : SumOk 7820259 127873 2796 1921 192 5382 := Fast.checkedFast (by decide +kernel)
private theorem t421471_421473 : SumOk 7820259 127873 2796 1729 384 7793 := join (v:=7820259) (i:=127873) (s:=2796) (a:=1729) (n:=192) (m:=192) (z:=2411) (w:=5382) t421471_421472 t421472_421473
private theorem t421469_421473 : SumOk 7820259 127873 2796 1345 768 (-6878) := join (v:=7820259) (i:=127873) (s:=2796) (a:=1345) (n:=384) (m:=384) (z:=(-14671)) (w:=7793) t421469_421471 t421471_421473
private theorem t421473_421474 : SumOk 7820259 127873 2796 2113 192 190 := Fast.checkedFast (by decide +kernel)
private theorem t421474_421475 : SumOk 7820259 127873 2796 2305 192 1167 := Fast.checkedFast (by decide +kernel)
private theorem t421473_421475 : SumOk 7820259 127873 2796 2113 384 1357 := join (v:=7820259) (i:=127873) (s:=2796) (a:=2113) (n:=192) (m:=192) (z:=190) (w:=1167) t421473_421474 t421474_421475
private theorem t421475_421476 : SumOk 7820259 127873 2796 2497 192 445 := Fast.checkedFast (by decide +kernel)
private theorem t421476_421477 : SumOk 7820259 127873 2796 2689 108 (-3780) := Fast.checkedFast (by decide +kernel)
private theorem t421475_421477 : SumOk 7820259 127873 2796 2497 300 (-3335) := join (v:=7820259) (i:=127873) (s:=2796) (a:=2497) (n:=192) (m:=108) (z:=445) (w:=(-3780)) t421475_421476 t421476_421477
private theorem t421473_421477 : SumOk 7820259 127873 2796 2113 684 (-1978) := join (v:=7820259) (i:=127873) (s:=2796) (a:=2113) (n:=384) (m:=300) (z:=1357) (w:=(-3335)) t421473_421475 t421475_421477
private theorem t421469_421477 : SumOk 7820259 127873 2796 1345 1452 (-8856) := join (v:=7820259) (i:=127873) (s:=2796) (a:=1345) (n:=768) (m:=684) (z:=(-6878)) (w:=(-1978)) t421469_421473 t421473_421477
private theorem t421462_421477 : SumOk 7820259 127873 2796 1 2796 1 := join (v:=7820259) (i:=127873) (s:=2796) (a:=1) (n:=1344) (m:=1452) (z:=8857) (w:=(-8856)) t421462_421469 t421469_421477
public theorem p15 : SumOk 7820259 127873 2796 1 2796 1 := t421462_421477
private theorem t421477_421478 : SumOk 7820014 127877 2796 1 192 (-107644) := Fast.checkedFast (by decide +kernel)
private theorem t421478_421479 : SumOk 7820014 127877 2796 193 192 113701 := Fast.checkedFast (by decide +kernel)
private theorem t421479_421480 : SumOk 7820014 127877 2796 385 192 74266 := Fast.checkedFast (by decide +kernel)
private theorem t421478_421480 : SumOk 7820014 127877 2796 193 384 187967 := join (v:=7820014) (i:=127877) (s:=2796) (a:=193) (n:=192) (m:=192) (z:=113701) (w:=74266) t421478_421479 t421479_421480
private theorem t421477_421480 : SumOk 7820014 127877 2796 1 576 80323 := join (v:=7820014) (i:=127877) (s:=2796) (a:=1) (n:=192) (m:=384) (z:=(-107644)) (w:=187967) t421477_421478 t421478_421480
private theorem t421480_421481 : SumOk 7820014 127877 2796 577 192 (-78764) := Fast.checkedFast (by decide +kernel)
private theorem t421481_421482 : SumOk 7820014 127877 2796 769 192 36597 := Fast.checkedFast (by decide +kernel)
private theorem t421480_421482 : SumOk 7820014 127877 2796 577 384 (-42167) := join (v:=7820014) (i:=127877) (s:=2796) (a:=577) (n:=192) (m:=192) (z:=(-78764)) (w:=36597) t421480_421481 t421481_421482
private theorem t421482_421483 : SumOk 7820014 127877 2796 961 192 (-52288) := Fast.checkedFast (by decide +kernel)
private theorem t421483_421484 : SumOk 7820014 127877 2796 1153 192 22994 := Fast.checkedFast (by decide +kernel)
private theorem t421482_421484 : SumOk 7820014 127877 2796 961 384 (-29294) := join (v:=7820014) (i:=127877) (s:=2796) (a:=961) (n:=192) (m:=192) (z:=(-52288)) (w:=22994) t421482_421483 t421483_421484
private theorem t421480_421484 : SumOk 7820014 127877 2796 577 768 (-71461) := join (v:=7820014) (i:=127877) (s:=2796) (a:=577) (n:=384) (m:=384) (z:=(-42167)) (w:=(-29294)) t421480_421482 t421482_421484
private theorem t421477_421484 : SumOk 7820014 127877 2796 1 1344 8862 := join (v:=7820014) (i:=127877) (s:=2796) (a:=1) (n:=576) (m:=768) (z:=80323) (w:=(-71461)) t421477_421480 t421480_421484
private theorem t421484_421485 : SumOk 7820014 127877 2796 1345 192 (-887) := Fast.checkedFast (by decide +kernel)
private theorem t421485_421486 : SumOk 7820014 127877 2796 1537 192 (-13782) := Fast.checkedFast (by decide +kernel)
private theorem t421484_421486 : SumOk 7820014 127877 2796 1345 384 (-14669) := join (v:=7820014) (i:=127877) (s:=2796) (a:=1345) (n:=192) (m:=192) (z:=(-887)) (w:=(-13782)) t421484_421485 t421485_421486
private theorem t421486_421487 : SumOk 7820014 127877 2796 1729 192 2409 := Fast.checkedFast (by decide +kernel)
private theorem t421487_421488 : SumOk 7820014 127877 2796 1921 192 5380 := Fast.checkedFast (by decide +kernel)
private theorem t421486_421488 : SumOk 7820014 127877 2796 1729 384 7789 := join (v:=7820014) (i:=127877) (s:=2796) (a:=1729) (n:=192) (m:=192) (z:=2409) (w:=5380) t421486_421487 t421487_421488
private theorem t421484_421488 : SumOk 7820014 127877 2796 1345 768 (-6880) := join (v:=7820014) (i:=127877) (s:=2796) (a:=1345) (n:=384) (m:=384) (z:=(-14669)) (w:=7789) t421484_421486 t421486_421488
private theorem t421488_421489 : SumOk 7820014 127877 2796 2113 192 193 := Fast.checkedFast (by decide +kernel)
private theorem t421489_421490 : SumOk 7820014 127877 2796 2305 192 1165 := Fast.checkedFast (by decide +kernel)
private theorem t421488_421490 : SumOk 7820014 127877 2796 2113 384 1358 := join (v:=7820014) (i:=127877) (s:=2796) (a:=2113) (n:=192) (m:=192) (z:=193) (w:=1165) t421488_421489 t421489_421490
private theorem t421490_421491 : SumOk 7820014 127877 2796 2497 192 442 := Fast.checkedFast (by decide +kernel)
private theorem t421491_421492 : SumOk 7820014 127877 2796 2689 108 (-3781) := Fast.checkedFast (by decide +kernel)
private theorem t421490_421492 : SumOk 7820014 127877 2796 2497 300 (-3339) := join (v:=7820014) (i:=127877) (s:=2796) (a:=2497) (n:=192) (m:=108) (z:=442) (w:=(-3781)) t421490_421491 t421491_421492
private theorem t421488_421492 : SumOk 7820014 127877 2796 2113 684 (-1981) := join (v:=7820014) (i:=127877) (s:=2796) (a:=2113) (n:=384) (m:=300) (z:=1358) (w:=(-3339)) t421488_421490 t421490_421492
private theorem t421484_421492 : SumOk 7820014 127877 2796 1345 1452 (-8861) := join (v:=7820014) (i:=127877) (s:=2796) (a:=1345) (n:=768) (m:=684) (z:=(-6880)) (w:=(-1981)) t421484_421488 t421488_421492
private theorem t421477_421492 : SumOk 7820014 127877 2796 1 2796 1 := join (v:=7820014) (i:=127877) (s:=2796) (a:=1) (n:=1344) (m:=1452) (z:=8862) (w:=(-8861)) t421477_421484 t421484_421492
public theorem p16 : SumOk 7820014 127877 2796 1 2796 1 := t421477_421492
private theorem t421492_421493 : SumOk 7817813 127913 2796 1 192 (-107598) := Fast.checkedFast (by decide +kernel)
private theorem t421493_421494 : SumOk 7817813 127913 2796 193 192 113669 := Fast.checkedFast (by decide +kernel)
private theorem t421494_421495 : SumOk 7817813 127913 2796 385 192 74214 := Fast.checkedFast (by decide +kernel)
private theorem t421493_421495 : SumOk 7817813 127913 2796 193 384 187883 := join (v:=7817813) (i:=127913) (s:=2796) (a:=193) (n:=192) (m:=192) (z:=113669) (w:=74214) t421493_421494 t421494_421495
private theorem t421492_421495 : SumOk 7817813 127913 2796 1 576 80285 := join (v:=7817813) (i:=127913) (s:=2796) (a:=1) (n:=192) (m:=384) (z:=(-107598)) (w:=187883) t421492_421493 t421493_421495
private theorem t421495_421496 : SumOk 7817813 127913 2796 577 192 (-78773) := Fast.checkedFast (by decide +kernel)
private theorem t421496_421497 : SumOk 7817813 127913 2796 769 192 36591 := Fast.checkedFast (by decide +kernel)
private theorem t421495_421497 : SumOk 7817813 127913 2796 577 384 (-42182) := join (v:=7817813) (i:=127913) (s:=2796) (a:=577) (n:=192) (m:=192) (z:=(-78773)) (w:=36591) t421495_421496 t421496_421497
private theorem t421497_421498 : SumOk 7817813 127913 2796 961 192 (-52274) := Fast.checkedFast (by decide +kernel)
private theorem t421498_421499 : SumOk 7817813 127913 2796 1153 192 23002 := Fast.checkedFast (by decide +kernel)
private theorem t421497_421499 : SumOk 7817813 127913 2796 961 384 (-29272) := join (v:=7817813) (i:=127913) (s:=2796) (a:=961) (n:=192) (m:=192) (z:=(-52274)) (w:=23002) t421497_421498 t421498_421499
private theorem t421495_421499 : SumOk 7817813 127913 2796 577 768 (-71454) := join (v:=7817813) (i:=127913) (s:=2796) (a:=577) (n:=384) (m:=384) (z:=(-42182)) (w:=(-29272)) t421495_421497 t421497_421499
private theorem t421492_421499 : SumOk 7817813 127913 2796 1 1344 8831 := join (v:=7817813) (i:=127913) (s:=2796) (a:=1) (n:=576) (m:=768) (z:=80285) (w:=(-71454)) t421492_421495 t421495_421499
private theorem t421499_421500 : SumOk 7817813 127913 2796 1345 192 (-875) := Fast.checkedFast (by decide +kernel)
private theorem t421500_421501 : SumOk 7817813 127913 2796 1537 192 (-13778) := Fast.checkedFast (by decide +kernel)
private theorem t421499_421501 : SumOk 7817813 127913 2796 1345 384 (-14653) := join (v:=7817813) (i:=127913) (s:=2796) (a:=1345) (n:=192) (m:=192) (z:=(-875)) (w:=(-13778)) t421499_421500 t421500_421501
private theorem t421501_421502 : SumOk 7817813 127913 2796 1729 192 2422 := Fast.checkedFast (by decide +kernel)
private theorem t421502_421503 : SumOk 7817813 127913 2796 1921 192 5374 := Fast.checkedFast (by decide +kernel)
private theorem t421501_421503 : SumOk 7817813 127913 2796 1729 384 7796 := join (v:=7817813) (i:=127913) (s:=2796) (a:=1729) (n:=192) (m:=192) (z:=2422) (w:=5374) t421501_421502 t421502_421503
private theorem t421499_421503 : SumOk 7817813 127913 2796 1345 768 (-6857) := join (v:=7817813) (i:=127913) (s:=2796) (a:=1345) (n:=384) (m:=384) (z:=(-14653)) (w:=7796) t421499_421501 t421501_421503
private theorem t421503_421504 : SumOk 7817813 127913 2796 2113 192 215 := Fast.checkedFast (by decide +kernel)
private theorem t421504_421505 : SumOk 7817813 127913 2796 2305 192 1151 := Fast.checkedFast (by decide +kernel)
private theorem t421503_421505 : SumOk 7817813 127913 2796 2113 384 1366 := join (v:=7817813) (i:=127913) (s:=2796) (a:=2113) (n:=192) (m:=192) (z:=215) (w:=1151) t421503_421504 t421504_421505
private theorem t421505_421506 : SumOk 7817813 127913 2796 2497 192 429 := Fast.checkedFast (by decide +kernel)
private theorem t421506_421507 : SumOk 7817813 127913 2796 2689 108 (-3768) := Fast.checkedFast (by decide +kernel)
private theorem t421505_421507 : SumOk 7817813 127913 2796 2497 300 (-3339) := join (v:=7817813) (i:=127913) (s:=2796) (a:=2497) (n:=192) (m:=108) (z:=429) (w:=(-3768)) t421505_421506 t421506_421507
private theorem t421503_421507 : SumOk 7817813 127913 2796 2113 684 (-1973) := join (v:=7817813) (i:=127913) (s:=2796) (a:=2113) (n:=384) (m:=300) (z:=1366) (w:=(-3339)) t421503_421505 t421505_421507
private theorem t421499_421507 : SumOk 7817813 127913 2796 1345 1452 (-8830) := join (v:=7817813) (i:=127913) (s:=2796) (a:=1345) (n:=768) (m:=684) (z:=(-6857)) (w:=(-1973)) t421499_421503 t421503_421507
private theorem t421492_421507 : SumOk 7817813 127913 2796 1 2796 1 := join (v:=7817813) (i:=127913) (s:=2796) (a:=1) (n:=1344) (m:=1452) (z:=8831) (w:=(-8830)) t421492_421499 t421499_421507
public theorem p17 : SumOk 7817813 127913 2796 1 2796 1 := t421492_421507
private theorem t421507_421508 : SumOk 7817324 127921 2795 1 192 (-107613) := Fast.checkedFast (by decide +kernel)
private theorem t421508_421509 : SumOk 7817324 127921 2795 193 192 113673 := Fast.checkedFast (by decide +kernel)
private theorem t421509_421510 : SumOk 7817324 127921 2795 385 192 74211 := Fast.checkedFast (by decide +kernel)
private theorem t421508_421510 : SumOk 7817324 127921 2795 193 384 187884 := join (v:=7817324) (i:=127921) (s:=2795) (a:=193) (n:=192) (m:=192) (z:=113673) (w:=74211) t421508_421509 t421509_421510
private theorem t421507_421510 : SumOk 7817324 127921 2795 1 576 80271 := join (v:=7817324) (i:=127921) (s:=2795) (a:=1) (n:=192) (m:=384) (z:=(-107613)) (w:=187884) t421507_421508 t421508_421510
private theorem t421510_421511 : SumOk 7817324 127921 2795 577 192 (-78767) := Fast.checkedFast (by decide +kernel)
private theorem t421511_421512 : SumOk 7817324 127921 2795 769 192 36593 := Fast.checkedFast (by decide +kernel)
private theorem t421510_421512 : SumOk 7817324 127921 2795 577 384 (-42174) := join (v:=7817324) (i:=127921) (s:=2795) (a:=577) (n:=192) (m:=192) (z:=(-78767)) (w:=36593) t421510_421511 t421511_421512
private theorem t421512_421513 : SumOk 7817324 127921 2795 961 192 (-52270) := Fast.checkedFast (by decide +kernel)
private theorem t421513_421514 : SumOk 7817324 127921 2795 1153 192 23006 := Fast.checkedFast (by decide +kernel)
private theorem t421512_421514 : SumOk 7817324 127921 2795 961 384 (-29264) := join (v:=7817324) (i:=127921) (s:=2795) (a:=961) (n:=192) (m:=192) (z:=(-52270)) (w:=23006) t421512_421513 t421513_421514
private theorem t421510_421514 : SumOk 7817324 127921 2795 577 768 (-71438) := join (v:=7817324) (i:=127921) (s:=2795) (a:=577) (n:=384) (m:=384) (z:=(-42174)) (w:=(-29264)) t421510_421512 t421512_421514
private theorem t421507_421514 : SumOk 7817324 127921 2795 1 1344 8833 := join (v:=7817324) (i:=127921) (s:=2795) (a:=1) (n:=576) (m:=768) (z:=80271) (w:=(-71438)) t421507_421510 t421510_421514
private theorem t421514_421515 : SumOk 7817324 127921 2795 1345 192 (-883) := Fast.checkedFast (by decide +kernel)
private theorem t421515_421516 : SumOk 7817324 127921 2795 1537 192 (-13771) := Fast.checkedFast (by decide +kernel)
private theorem t421514_421516 : SumOk 7817324 127921 2795 1345 384 (-14654) := join (v:=7817324) (i:=127921) (s:=2795) (a:=1345) (n:=192) (m:=192) (z:=(-883)) (w:=(-13771)) t421514_421515 t421515_421516
private theorem t421516_421517 : SumOk 7817324 127921 2795 1729 192 2418 := Fast.checkedFast (by decide +kernel)
private theorem t421517_421518 : SumOk 7817324 127921 2795 1921 192 5383 := Fast.checkedFast (by decide +kernel)
private theorem t421516_421518 : SumOk 7817324 127921 2795 1729 384 7801 := join (v:=7817324) (i:=127921) (s:=2795) (a:=1729) (n:=192) (m:=192) (z:=2418) (w:=5383) t421516_421517 t421517_421518
private theorem t421514_421518 : SumOk 7817324 127921 2795 1345 768 (-6853) := join (v:=7817324) (i:=127921) (s:=2795) (a:=1345) (n:=384) (m:=384) (z:=(-14654)) (w:=7801) t421514_421516 t421516_421518
private theorem t421518_421519 : SumOk 7817324 127921 2795 2113 192 213 := Fast.checkedFast (by decide +kernel)
private theorem t421519_421520 : SumOk 7817324 127921 2795 2305 192 1145 := Fast.checkedFast (by decide +kernel)
private theorem t421518_421520 : SumOk 7817324 127921 2795 2113 384 1358 := join (v:=7817324) (i:=127921) (s:=2795) (a:=2113) (n:=192) (m:=192) (z:=213) (w:=1145) t421518_421519 t421519_421520
private theorem t421520_421521 : SumOk 7817324 127921 2795 2497 192 427 := Fast.checkedFast (by decide +kernel)
private theorem t421521_421522 : SumOk 7817324 127921 2795 2689 107 (-3764) := Fast.checkedFast (by decide +kernel)
private theorem t421520_421522 : SumOk 7817324 127921 2795 2497 299 (-3337) := join (v:=7817324) (i:=127921) (s:=2795) (a:=2497) (n:=192) (m:=107) (z:=427) (w:=(-3764)) t421520_421521 t421521_421522
private theorem t421518_421522 : SumOk 7817324 127921 2795 2113 683 (-1979) := join (v:=7817324) (i:=127921) (s:=2795) (a:=2113) (n:=384) (m:=299) (z:=1358) (w:=(-3337)) t421518_421520 t421520_421522
private theorem t421514_421522 : SumOk 7817324 127921 2795 1345 1451 (-8832) := join (v:=7817324) (i:=127921) (s:=2795) (a:=1345) (n:=768) (m:=683) (z:=(-6853)) (w:=(-1979)) t421514_421518 t421518_421522
private theorem t421507_421522 : SumOk 7817324 127921 2795 1 2795 1 := join (v:=7817324) (i:=127921) (s:=2795) (a:=1) (n:=1344) (m:=1451) (z:=8833) (w:=(-8832)) t421507_421514 t421514_421522
public theorem p18 : SumOk 7817324 127921 2795 1 2795 1 := t421507_421522
private theorem t421522_421523 : SumOk 7816713 127931 2795 1 192 (-107614) := Fast.checkedFast (by decide +kernel)
private theorem t421523_421524 : SumOk 7816713 127931 2795 193 192 113672 := Fast.checkedFast (by decide +kernel)
private theorem t421524_421525 : SumOk 7816713 127931 2795 385 192 74196 := Fast.checkedFast (by decide +kernel)
private theorem t421523_421525 : SumOk 7816713 127931 2795 193 384 187868 := join (v:=7816713) (i:=127931) (s:=2795) (a:=193) (n:=192) (m:=192) (z:=113672) (w:=74196) t421523_421524 t421524_421525
private theorem t421522_421525 : SumOk 7816713 127931 2795 1 576 80254 := join (v:=7816713) (i:=127931) (s:=2795) (a:=1) (n:=192) (m:=384) (z:=(-107614)) (w:=187868) t421522_421523 t421523_421525
private theorem t421525_421526 : SumOk 7816713 127931 2795 577 192 (-78751) := Fast.checkedFast (by decide +kernel)
private theorem t421526_421527 : SumOk 7816713 127931 2795 769 192 36605 := Fast.checkedFast (by decide +kernel)
private theorem t421525_421527 : SumOk 7816713 127931 2795 577 384 (-42146) := join (v:=7816713) (i:=127931) (s:=2795) (a:=577) (n:=192) (m:=192) (z:=(-78751)) (w:=36605) t421525_421526 t421526_421527
private theorem t421527_421528 : SumOk 7816713 127931 2795 961 192 (-52268) := Fast.checkedFast (by decide +kernel)
private theorem t421528_421529 : SumOk 7816713 127931 2795 1153 192 23001 := Fast.checkedFast (by decide +kernel)
private theorem t421527_421529 : SumOk 7816713 127931 2795 961 384 (-29267) := join (v:=7816713) (i:=127931) (s:=2795) (a:=961) (n:=192) (m:=192) (z:=(-52268)) (w:=23001) t421527_421528 t421528_421529
private theorem t421525_421529 : SumOk 7816713 127931 2795 577 768 (-71413) := join (v:=7816713) (i:=127931) (s:=2795) (a:=577) (n:=384) (m:=384) (z:=(-42146)) (w:=(-29267)) t421525_421527 t421527_421529
private theorem t421522_421529 : SumOk 7816713 127931 2795 1 1344 8841 := join (v:=7816713) (i:=127931) (s:=2795) (a:=1) (n:=576) (m:=768) (z:=80254) (w:=(-71413)) t421522_421525 t421525_421529
private theorem t421529_421530 : SumOk 7816713 127931 2795 1345 192 (-877) := Fast.checkedFast (by decide +kernel)
private theorem t421530_421531 : SumOk 7816713 127931 2795 1537 192 (-13768) := Fast.checkedFast (by decide +kernel)
private theorem t421529_421531 : SumOk 7816713 127931 2795 1345 384 (-14645) := join (v:=7816713) (i:=127931) (s:=2795) (a:=1345) (n:=192) (m:=192) (z:=(-877)) (w:=(-13768)) t421529_421530 t421530_421531
private theorem t421531_421532 : SumOk 7816713 127931 2795 1729 192 2407 := Fast.checkedFast (by decide +kernel)
private theorem t421532_421533 : SumOk 7816713 127931 2795 1921 192 5383 := Fast.checkedFast (by decide +kernel)
private theorem t421531_421533 : SumOk 7816713 127931 2795 1729 384 7790 := join (v:=7816713) (i:=127931) (s:=2795) (a:=1729) (n:=192) (m:=192) (z:=2407) (w:=5383) t421531_421532 t421532_421533
private theorem t421529_421533 : SumOk 7816713 127931 2795 1345 768 (-6855) := join (v:=7816713) (i:=127931) (s:=2795) (a:=1345) (n:=384) (m:=384) (z:=(-14645)) (w:=7790) t421529_421531 t421531_421533
private theorem t421533_421534 : SumOk 7816713 127931 2795 2113 192 205 := Fast.checkedFast (by decide +kernel)
private theorem t421534_421535 : SumOk 7816713 127931 2795 2305 192 1146 := Fast.checkedFast (by decide +kernel)
private theorem t421533_421535 : SumOk 7816713 127931 2795 2113 384 1351 := join (v:=7816713) (i:=127931) (s:=2795) (a:=2113) (n:=192) (m:=192) (z:=205) (w:=1146) t421533_421534 t421534_421535
private theorem t421535_421536 : SumOk 7816713 127931 2795 2497 192 417 := Fast.checkedFast (by decide +kernel)
private theorem t421536_421537 : SumOk 7816713 127931 2795 2689 107 (-3753) := Fast.checkedFast (by decide +kernel)
private theorem t421535_421537 : SumOk 7816713 127931 2795 2497 299 (-3336) := join (v:=7816713) (i:=127931) (s:=2795) (a:=2497) (n:=192) (m:=107) (z:=417) (w:=(-3753)) t421535_421536 t421536_421537
private theorem t421533_421537 : SumOk 7816713 127931 2795 2113 683 (-1985) := join (v:=7816713) (i:=127931) (s:=2795) (a:=2113) (n:=384) (m:=299) (z:=1351) (w:=(-3336)) t421533_421535 t421535_421537
private theorem t421529_421537 : SumOk 7816713 127931 2795 1345 1451 (-8840) := join (v:=7816713) (i:=127931) (s:=2795) (a:=1345) (n:=768) (m:=683) (z:=(-6855)) (w:=(-1985)) t421529_421533 t421533_421537
private theorem t421522_421537 : SumOk 7816713 127931 2795 1 2795 1 := join (v:=7816713) (i:=127931) (s:=2795) (a:=1) (n:=1344) (m:=1451) (z:=8841) (w:=(-8840)) t421522_421529 t421529_421537
public theorem p19 : SumOk 7816713 127931 2795 1 2795 1 := t421522_421537
private theorem t421537_421538 : SumOk 7815491 127951 2795 1 192 (-107615) := Fast.checkedFast (by decide +kernel)
private theorem t421538_421539 : SumOk 7815491 127951 2795 193 192 113677 := Fast.checkedFast (by decide +kernel)
private theorem t421539_421540 : SumOk 7815491 127951 2795 385 192 74199 := Fast.checkedFast (by decide +kernel)
private theorem t421538_421540 : SumOk 7815491 127951 2795 193 384 187876 := join (v:=7815491) (i:=127951) (s:=2795) (a:=193) (n:=192) (m:=192) (z:=113677) (w:=74199) t421538_421539 t421539_421540
private theorem t421537_421540 : SumOk 7815491 127951 2795 1 576 80261 := join (v:=7815491) (i:=127951) (s:=2795) (a:=1) (n:=192) (m:=384) (z:=(-107615)) (w:=187876) t421537_421538 t421538_421540
private theorem t421540_421541 : SumOk 7815491 127951 2795 577 192 (-78726) := Fast.checkedFast (by decide +kernel)
private theorem t421541_421542 : SumOk 7815491 127951 2795 769 192 36603 := Fast.checkedFast (by decide +kernel)
private theorem t421540_421542 : SumOk 7815491 127951 2795 577 384 (-42123) := join (v:=7815491) (i:=127951) (s:=2795) (a:=577) (n:=192) (m:=192) (z:=(-78726)) (w:=36603) t421540_421541 t421541_421542
private theorem t421542_421543 : SumOk 7815491 127951 2795 961 192 (-52258) := Fast.checkedFast (by decide +kernel)
private theorem t421543_421544 : SumOk 7815491 127951 2795 1153 192 22996 := Fast.checkedFast (by decide +kernel)
private theorem t421542_421544 : SumOk 7815491 127951 2795 961 384 (-29262) := join (v:=7815491) (i:=127951) (s:=2795) (a:=961) (n:=192) (m:=192) (z:=(-52258)) (w:=22996) t421542_421543 t421543_421544
private theorem t421540_421544 : SumOk 7815491 127951 2795 577 768 (-71385) := join (v:=7815491) (i:=127951) (s:=2795) (a:=577) (n:=384) (m:=384) (z:=(-42123)) (w:=(-29262)) t421540_421542 t421542_421544
private theorem t421537_421544 : SumOk 7815491 127951 2795 1 1344 8876 := join (v:=7815491) (i:=127951) (s:=2795) (a:=1) (n:=576) (m:=768) (z:=80261) (w:=(-71385)) t421537_421540 t421540_421544
private theorem t421544_421545 : SumOk 7815491 127951 2795 1345 192 (-891) := Fast.checkedFast (by decide +kernel)
private theorem t421545_421546 : SumOk 7815491 127951 2795 1537 192 (-13776) := Fast.checkedFast (by decide +kernel)
private theorem t421544_421546 : SumOk 7815491 127951 2795 1345 384 (-14667) := join (v:=7815491) (i:=127951) (s:=2795) (a:=1345) (n:=192) (m:=192) (z:=(-891)) (w:=(-13776)) t421544_421545 t421545_421546
private theorem t421546_421547 : SumOk 7815491 127951 2795 1729 192 2409 := Fast.checkedFast (by decide +kernel)
private theorem t421547_421548 : SumOk 7815491 127951 2795 1921 192 5368 := Fast.checkedFast (by decide +kernel)
private theorem t421546_421548 : SumOk 7815491 127951 2795 1729 384 7777 := join (v:=7815491) (i:=127951) (s:=2795) (a:=1729) (n:=192) (m:=192) (z:=2409) (w:=5368) t421546_421547 t421547_421548
private theorem t421544_421548 : SumOk 7815491 127951 2795 1345 768 (-6890) := join (v:=7815491) (i:=127951) (s:=2795) (a:=1345) (n:=384) (m:=384) (z:=(-14667)) (w:=7777) t421544_421546 t421546_421548
private theorem t421548_421549 : SumOk 7815491 127951 2795 2113 192 216 := Fast.checkedFast (by decide +kernel)
private theorem t421549_421550 : SumOk 7815491 127951 2795 2305 192 1140 := Fast.checkedFast (by decide +kernel)
private theorem t421548_421550 : SumOk 7815491 127951 2795 2113 384 1356 := join (v:=7815491) (i:=127951) (s:=2795) (a:=2113) (n:=192) (m:=192) (z:=216) (w:=1140) t421548_421549 t421549_421550
private theorem t421550_421551 : SumOk 7815491 127951 2795 2497 192 406 := Fast.checkedFast (by decide +kernel)
private theorem t421551_421552 : SumOk 7815491 127951 2795 2689 107 (-3747) := Fast.checkedFast (by decide +kernel)
private theorem t421550_421552 : SumOk 7815491 127951 2795 2497 299 (-3341) := join (v:=7815491) (i:=127951) (s:=2795) (a:=2497) (n:=192) (m:=107) (z:=406) (w:=(-3747)) t421550_421551 t421551_421552
private theorem t421548_421552 : SumOk 7815491 127951 2795 2113 683 (-1985) := join (v:=7815491) (i:=127951) (s:=2795) (a:=2113) (n:=384) (m:=299) (z:=1356) (w:=(-3341)) t421548_421550 t421550_421552
private theorem t421544_421552 : SumOk 7815491 127951 2795 1345 1451 (-8875) := join (v:=7815491) (i:=127951) (s:=2795) (a:=1345) (n:=768) (m:=683) (z:=(-6890)) (w:=(-1985)) t421544_421548 t421548_421552
private theorem t421537_421552 : SumOk 7815491 127951 2795 1 2795 1 := join (v:=7815491) (i:=127951) (s:=2795) (a:=1) (n:=1344) (m:=1451) (z:=8876) (w:=(-8875)) t421537_421544 t421544_421552
public theorem p20 : SumOk 7815491 127951 2795 1 2795 1 := t421537_421552
private theorem t421552_421553 : SumOk 7814148 127973 2795 1 192 (-107573) := Fast.checkedFast (by decide +kernel)
private theorem t421553_421554 : SumOk 7814148 127973 2795 193 192 113618 := Fast.checkedFast (by decide +kernel)
private theorem t421554_421555 : SumOk 7814148 127973 2795 385 192 74199 := Fast.checkedFast (by decide +kernel)
private theorem t421553_421555 : SumOk 7814148 127973 2795 193 384 187817 := join (v:=7814148) (i:=127973) (s:=2795) (a:=193) (n:=192) (m:=192) (z:=113618) (w:=74199) t421553_421554 t421554_421555
private theorem t421552_421555 : SumOk 7814148 127973 2795 1 576 80244 := join (v:=7814148) (i:=127973) (s:=2795) (a:=1) (n:=192) (m:=384) (z:=(-107573)) (w:=187817) t421552_421553 t421553_421555
private theorem t421555_421556 : SumOk 7814148 127973 2795 577 192 (-78719) := Fast.checkedFast (by decide +kernel)
private theorem t421556_421557 : SumOk 7814148 127973 2795 769 192 36590 := Fast.checkedFast (by decide +kernel)
private theorem t421555_421557 : SumOk 7814148 127973 2795 577 384 (-42129) := join (v:=7814148) (i:=127973) (s:=2795) (a:=577) (n:=192) (m:=192) (z:=(-78719)) (w:=36590) t421555_421556 t421556_421557
private theorem t421557_421558 : SumOk 7814148 127973 2795 961 192 (-52253) := Fast.checkedFast (by decide +kernel)
private theorem t421558_421559 : SumOk 7814148 127973 2795 1153 192 22997 := Fast.checkedFast (by decide +kernel)
private theorem t421557_421559 : SumOk 7814148 127973 2795 961 384 (-29256) := join (v:=7814148) (i:=127973) (s:=2795) (a:=961) (n:=192) (m:=192) (z:=(-52253)) (w:=22997) t421557_421558 t421558_421559
private theorem t421555_421559 : SumOk 7814148 127973 2795 577 768 (-71385) := join (v:=7814148) (i:=127973) (s:=2795) (a:=577) (n:=384) (m:=384) (z:=(-42129)) (w:=(-29256)) t421555_421557 t421557_421559
private theorem t421552_421559 : SumOk 7814148 127973 2795 1 1344 8859 := join (v:=7814148) (i:=127973) (s:=2795) (a:=1) (n:=576) (m:=768) (z:=80244) (w:=(-71385)) t421552_421555 t421555_421559
private theorem t421559_421560 : SumOk 7814148 127973 2795 1345 192 (-895) := Fast.checkedFast (by decide +kernel)
private theorem t421560_421561 : SumOk 7814148 127973 2795 1537 192 (-13780) := Fast.checkedFast (by decide +kernel)
private theorem t421559_421561 : SumOk 7814148 127973 2795 1345 384 (-14675) := join (v:=7814148) (i:=127973) (s:=2795) (a:=1345) (n:=192) (m:=192) (z:=(-895)) (w:=(-13780)) t421559_421560 t421560_421561
private theorem t421561_421562 : SumOk 7814148 127973 2795 1729 192 2419 := Fast.checkedFast (by decide +kernel)
private theorem t421562_421563 : SumOk 7814148 127973 2795 1921 192 5370 := Fast.checkedFast (by decide +kernel)
private theorem t421561_421563 : SumOk 7814148 127973 2795 1729 384 7789 := join (v:=7814148) (i:=127973) (s:=2795) (a:=1729) (n:=192) (m:=192) (z:=2419) (w:=5370) t421561_421562 t421562_421563
private theorem t421559_421563 : SumOk 7814148 127973 2795 1345 768 (-6886) := join (v:=7814148) (i:=127973) (s:=2795) (a:=1345) (n:=384) (m:=384) (z:=(-14675)) (w:=7789) t421559_421561 t421561_421563
private theorem t421563_421564 : SumOk 7814148 127973 2795 2113 192 226 := Fast.checkedFast (by decide +kernel)
private theorem t421564_421565 : SumOk 7814148 127973 2795 2305 192 1132 := Fast.checkedFast (by decide +kernel)
private theorem t421563_421565 : SumOk 7814148 127973 2795 2113 384 1358 := join (v:=7814148) (i:=127973) (s:=2795) (a:=2113) (n:=192) (m:=192) (z:=226) (w:=1132) t421563_421564 t421564_421565
private theorem t421565_421566 : SumOk 7814148 127973 2795 2497 192 410 := Fast.checkedFast (by decide +kernel)
private theorem t421566_421567 : SumOk 7814148 127973 2795 2689 107 (-3740) := Fast.checkedFast (by decide +kernel)
private theorem t421565_421567 : SumOk 7814148 127973 2795 2497 299 (-3330) := join (v:=7814148) (i:=127973) (s:=2795) (a:=2497) (n:=192) (m:=107) (z:=410) (w:=(-3740)) t421565_421566 t421566_421567
private theorem t421563_421567 : SumOk 7814148 127973 2795 2113 683 (-1972) := join (v:=7814148) (i:=127973) (s:=2795) (a:=2113) (n:=384) (m:=299) (z:=1358) (w:=(-3330)) t421563_421565 t421565_421567
private theorem t421559_421567 : SumOk 7814148 127973 2795 1345 1451 (-8858) := join (v:=7814148) (i:=127973) (s:=2795) (a:=1345) (n:=768) (m:=683) (z:=(-6886)) (w:=(-1972)) t421559_421563 t421563_421567
private theorem t421552_421567 : SumOk 7814148 127973 2795 1 2795 1 := join (v:=7814148) (i:=127973) (s:=2795) (a:=1) (n:=1344) (m:=1451) (z:=8859) (w:=(-8858)) t421552_421559 t421559_421567
public theorem p21 : SumOk 7814148 127973 2795 1 2795 1 := t421552_421567
private theorem t421567_421568 : SumOk 7813781 127979 2795 1 192 (-107572) := Fast.checkedFast (by decide +kernel)
private theorem t421568_421569 : SumOk 7813781 127979 2795 193 192 113617 := Fast.checkedFast (by decide +kernel)
private theorem t421569_421570 : SumOk 7813781 127979 2795 385 192 74186 := Fast.checkedFast (by decide +kernel)
private theorem t421568_421570 : SumOk 7813781 127979 2795 193 384 187803 := join (v:=7813781) (i:=127979) (s:=2795) (a:=193) (n:=192) (m:=192) (z:=113617) (w:=74186) t421568_421569 t421569_421570
private theorem t421567_421570 : SumOk 7813781 127979 2795 1 576 80231 := join (v:=7813781) (i:=127979) (s:=2795) (a:=1) (n:=192) (m:=384) (z:=(-107572)) (w:=187803) t421567_421568 t421568_421570
private theorem t421570_421571 : SumOk 7813781 127979 2795 577 192 (-78723) := Fast.checkedFast (by decide +kernel)
private theorem t421571_421572 : SumOk 7813781 127979 2795 769 192 36585 := Fast.checkedFast (by decide +kernel)
private theorem t421570_421572 : SumOk 7813781 127979 2795 577 384 (-42138) := join (v:=7813781) (i:=127979) (s:=2795) (a:=577) (n:=192) (m:=192) (z:=(-78723)) (w:=36585) t421570_421571 t421571_421572
private theorem t421572_421573 : SumOk 7813781 127979 2795 961 192 (-52242) := Fast.checkedFast (by decide +kernel)
private theorem t421573_421574 : SumOk 7813781 127979 2795 1153 192 22998 := Fast.checkedFast (by decide +kernel)
private theorem t421572_421574 : SumOk 7813781 127979 2795 961 384 (-29244) := join (v:=7813781) (i:=127979) (s:=2795) (a:=961) (n:=192) (m:=192) (z:=(-52242)) (w:=22998) t421572_421573 t421573_421574
private theorem t421570_421574 : SumOk 7813781 127979 2795 577 768 (-71382) := join (v:=7813781) (i:=127979) (s:=2795) (a:=577) (n:=384) (m:=384) (z:=(-42138)) (w:=(-29244)) t421570_421572 t421572_421574
private theorem t421567_421574 : SumOk 7813781 127979 2795 1 1344 8849 := join (v:=7813781) (i:=127979) (s:=2795) (a:=1) (n:=576) (m:=768) (z:=80231) (w:=(-71382)) t421567_421570 t421570_421574
private theorem t421574_421575 : SumOk 7813781 127979 2795 1345 192 (-898) := Fast.checkedFast (by decide +kernel)
private theorem t421575_421576 : SumOk 7813781 127979 2795 1537 192 (-13772) := Fast.checkedFast (by decide +kernel)
private theorem t421574_421576 : SumOk 7813781 127979 2795 1345 384 (-14670) := join (v:=7813781) (i:=127979) (s:=2795) (a:=1345) (n:=192) (m:=192) (z:=(-898)) (w:=(-13772)) t421574_421575 t421575_421576
private theorem t421576_421577 : SumOk 7813781 127979 2795 1729 192 2418 := Fast.checkedFast (by decide +kernel)
private theorem t421577_421578 : SumOk 7813781 127979 2795 1921 192 5373 := Fast.checkedFast (by decide +kernel)
private theorem t421576_421578 : SumOk 7813781 127979 2795 1729 384 7791 := join (v:=7813781) (i:=127979) (s:=2795) (a:=1729) (n:=192) (m:=192) (z:=2418) (w:=5373) t421576_421577 t421577_421578
private theorem t421574_421578 : SumOk 7813781 127979 2795 1345 768 (-6879) := join (v:=7813781) (i:=127979) (s:=2795) (a:=1345) (n:=384) (m:=384) (z:=(-14670)) (w:=7791) t421574_421576 t421576_421578
private theorem t421578_421579 : SumOk 7813781 127979 2795 2113 192 235 := Fast.checkedFast (by decide +kernel)
private theorem t421579_421580 : SumOk 7813781 127979 2795 2305 192 1138 := Fast.checkedFast (by decide +kernel)
private theorem t421578_421580 : SumOk 7813781 127979 2795 2113 384 1373 := join (v:=7813781) (i:=127979) (s:=2795) (a:=2113) (n:=192) (m:=192) (z:=235) (w:=1138) t421578_421579 t421579_421580
private theorem t421580_421581 : SumOk 7813781 127979 2795 2497 192 396 := Fast.checkedFast (by decide +kernel)
private theorem t421581_421582 : SumOk 7813781 127979 2795 2689 107 (-3738) := Fast.checkedFast (by decide +kernel)
private theorem t421580_421582 : SumOk 7813781 127979 2795 2497 299 (-3342) := join (v:=7813781) (i:=127979) (s:=2795) (a:=2497) (n:=192) (m:=107) (z:=396) (w:=(-3738)) t421580_421581 t421581_421582
private theorem t421578_421582 : SumOk 7813781 127979 2795 2113 683 (-1969) := join (v:=7813781) (i:=127979) (s:=2795) (a:=2113) (n:=384) (m:=299) (z:=1373) (w:=(-3342)) t421578_421580 t421580_421582
private theorem t421574_421582 : SumOk 7813781 127979 2795 1345 1451 (-8848) := join (v:=7813781) (i:=127979) (s:=2795) (a:=1345) (n:=768) (m:=683) (z:=(-6879)) (w:=(-1969)) t421574_421578 t421578_421582
private theorem t421567_421582 : SumOk 7813781 127979 2795 1 2795 1 := join (v:=7813781) (i:=127979) (s:=2795) (a:=1) (n:=1344) (m:=1451) (z:=8849) (w:=(-8848)) t421567_421574 t421574_421582
public theorem p22 : SumOk 7813781 127979 2795 1 2795 1 := t421567_421582
private theorem t421582_421583 : SumOk 7812683 127997 2795 1 192 (-107497) := Fast.checkedFast (by decide +kernel)
private theorem t421583_421584 : SumOk 7812683 127997 2795 193 192 113591 := Fast.checkedFast (by decide +kernel)
private theorem t421584_421585 : SumOk 7812683 127997 2795 385 192 74166 := Fast.checkedFast (by decide +kernel)
private theorem t421583_421585 : SumOk 7812683 127997 2795 193 384 187757 := join (v:=7812683) (i:=127997) (s:=2795) (a:=193) (n:=192) (m:=192) (z:=113591) (w:=74166) t421583_421584 t421584_421585
private theorem t421582_421585 : SumOk 7812683 127997 2795 1 576 80260 := join (v:=7812683) (i:=127997) (s:=2795) (a:=1) (n:=192) (m:=384) (z:=(-107497)) (w:=187757) t421582_421583 t421583_421585
private theorem t421585_421586 : SumOk 7812683 127997 2795 577 192 (-78731) := Fast.checkedFast (by decide +kernel)
private theorem t421586_421587 : SumOk 7812683 127997 2795 769 192 36587 := Fast.checkedFast (by decide +kernel)
private theorem t421585_421587 : SumOk 7812683 127997 2795 577 384 (-42144) := join (v:=7812683) (i:=127997) (s:=2795) (a:=577) (n:=192) (m:=192) (z:=(-78731)) (w:=36587) t421585_421586 t421586_421587
private theorem t421587_421588 : SumOk 7812683 127997 2795 961 192 (-52252) := Fast.checkedFast (by decide +kernel)
private theorem t421588_421589 : SumOk 7812683 127997 2795 1153 192 23005 := Fast.checkedFast (by decide +kernel)
private theorem t421587_421589 : SumOk 7812683 127997 2795 961 384 (-29247) := join (v:=7812683) (i:=127997) (s:=2795) (a:=961) (n:=192) (m:=192) (z:=(-52252)) (w:=23005) t421587_421588 t421588_421589
private theorem t421585_421589 : SumOk 7812683 127997 2795 577 768 (-71391) := join (v:=7812683) (i:=127997) (s:=2795) (a:=577) (n:=384) (m:=384) (z:=(-42144)) (w:=(-29247)) t421585_421587 t421587_421589
private theorem t421582_421589 : SumOk 7812683 127997 2795 1 1344 8869 := join (v:=7812683) (i:=127997) (s:=2795) (a:=1) (n:=576) (m:=768) (z:=80260) (w:=(-71391)) t421582_421585 t421585_421589
private theorem t421589_421590 : SumOk 7812683 127997 2795 1345 192 (-892) := Fast.checkedFast (by decide +kernel)
private theorem t421590_421591 : SumOk 7812683 127997 2795 1537 192 (-13764) := Fast.checkedFast (by decide +kernel)
private theorem t421589_421591 : SumOk 7812683 127997 2795 1345 384 (-14656) := join (v:=7812683) (i:=127997) (s:=2795) (a:=1345) (n:=192) (m:=192) (z:=(-892)) (w:=(-13764)) t421589_421590 t421590_421591
private theorem t421591_421592 : SumOk 7812683 127997 2795 1729 192 2393 := Fast.checkedFast (by decide +kernel)
private theorem t421592_421593 : SumOk 7812683 127997 2795 1921 192 5377 := Fast.checkedFast (by decide +kernel)
private theorem t421591_421593 : SumOk 7812683 127997 2795 1729 384 7770 := join (v:=7812683) (i:=127997) (s:=2795) (a:=1729) (n:=192) (m:=192) (z:=2393) (w:=5377) t421591_421592 t421592_421593
private theorem t421589_421593 : SumOk 7812683 127997 2795 1345 768 (-6886) := join (v:=7812683) (i:=127997) (s:=2795) (a:=1345) (n:=384) (m:=384) (z:=(-14656)) (w:=7770) t421589_421591 t421591_421593
private theorem t421593_421594 : SumOk 7812683 127997 2795 2113 192 238 := Fast.checkedFast (by decide +kernel)
private theorem t421594_421595 : SumOk 7812683 127997 2795 2305 192 1125 := Fast.checkedFast (by decide +kernel)
private theorem t421593_421595 : SumOk 7812683 127997 2795 2113 384 1363 := join (v:=7812683) (i:=127997) (s:=2795) (a:=2113) (n:=192) (m:=192) (z:=238) (w:=1125) t421593_421594 t421594_421595
private theorem t421595_421596 : SumOk 7812683 127997 2795 2497 192 383 := Fast.checkedFast (by decide +kernel)
private theorem t421596_421597 : SumOk 7812683 127997 2795 2689 107 (-3728) := Fast.checkedFast (by decide +kernel)
private theorem t421595_421597 : SumOk 7812683 127997 2795 2497 299 (-3345) := join (v:=7812683) (i:=127997) (s:=2795) (a:=2497) (n:=192) (m:=107) (z:=383) (w:=(-3728)) t421595_421596 t421596_421597
private theorem t421593_421597 : SumOk 7812683 127997 2795 2113 683 (-1982) := join (v:=7812683) (i:=127997) (s:=2795) (a:=2113) (n:=384) (m:=299) (z:=1363) (w:=(-3345)) t421593_421595 t421595_421597
private theorem t421589_421597 : SumOk 7812683 127997 2795 1345 1451 (-8868) := join (v:=7812683) (i:=127997) (s:=2795) (a:=1345) (n:=768) (m:=683) (z:=(-6886)) (w:=(-1982)) t421589_421593 t421593_421597
private theorem t421582_421597 : SumOk 7812683 127997 2795 1 2795 1 := join (v:=7812683) (i:=127997) (s:=2795) (a:=1) (n:=1344) (m:=1451) (z:=8869) (w:=(-8868)) t421582_421589 t421589_421597
public theorem p23 : SumOk 7812683 127997 2795 1 2795 1 := t421582_421597
private theorem t421597_421598 : SumOk 7811218 128021 2794 1 192 (-107501) := Fast.checkedFast (by decide +kernel)
private theorem t421598_421599 : SumOk 7811218 128021 2794 193 192 113582 := Fast.checkedFast (by decide +kernel)
private theorem t421599_421600 : SumOk 7811218 128021 2794 385 192 74165 := Fast.checkedFast (by decide +kernel)
private theorem t421598_421600 : SumOk 7811218 128021 2794 193 384 187747 := join (v:=7811218) (i:=128021) (s:=2794) (a:=193) (n:=192) (m:=192) (z:=113582) (w:=74165) t421598_421599 t421599_421600
private theorem t421597_421600 : SumOk 7811218 128021 2794 1 576 80246 := join (v:=7811218) (i:=128021) (s:=2794) (a:=1) (n:=192) (m:=384) (z:=(-107501)) (w:=187747) t421597_421598 t421598_421600
private theorem t421600_421601 : SumOk 7811218 128021 2794 577 192 (-78732) := Fast.checkedFast (by decide +kernel)
private theorem t421601_421602 : SumOk 7811218 128021 2794 769 192 36581 := Fast.checkedFast (by decide +kernel)
private theorem t421600_421602 : SumOk 7811218 128021 2794 577 384 (-42151) := join (v:=7811218) (i:=128021) (s:=2794) (a:=577) (n:=192) (m:=192) (z:=(-78732)) (w:=36581) t421600_421601 t421601_421602
private theorem t421602_421603 : SumOk 7811218 128021 2794 961 192 (-52253) := Fast.checkedFast (by decide +kernel)
private theorem t421603_421604 : SumOk 7811218 128021 2794 1153 192 23004 := Fast.checkedFast (by decide +kernel)
private theorem t421602_421604 : SumOk 7811218 128021 2794 961 384 (-29249) := join (v:=7811218) (i:=128021) (s:=2794) (a:=961) (n:=192) (m:=192) (z:=(-52253)) (w:=23004) t421602_421603 t421603_421604
private theorem t421600_421604 : SumOk 7811218 128021 2794 577 768 (-71400) := join (v:=7811218) (i:=128021) (s:=2794) (a:=577) (n:=384) (m:=384) (z:=(-42151)) (w:=(-29249)) t421600_421602 t421602_421604
private theorem t421597_421604 : SumOk 7811218 128021 2794 1 1344 8846 := join (v:=7811218) (i:=128021) (s:=2794) (a:=1) (n:=576) (m:=768) (z:=80246) (w:=(-71400)) t421597_421600 t421600_421604
private theorem t421604_421605 : SumOk 7811218 128021 2794 1345 192 (-889) := Fast.checkedFast (by decide +kernel)
private theorem t421605_421606 : SumOk 7811218 128021 2794 1537 192 (-13759) := Fast.checkedFast (by decide +kernel)
private theorem t421604_421606 : SumOk 7811218 128021 2794 1345 384 (-14648) := join (v:=7811218) (i:=128021) (s:=2794) (a:=1345) (n:=192) (m:=192) (z:=(-889)) (w:=(-13759)) t421604_421605 t421605_421606
private theorem t421606_421607 : SumOk 7811218 128021 2794 1729 192 2398 := Fast.checkedFast (by decide +kernel)
private theorem t421607_421608 : SumOk 7811218 128021 2794 1921 192 5370 := Fast.checkedFast (by decide +kernel)
private theorem t421606_421608 : SumOk 7811218 128021 2794 1729 384 7768 := join (v:=7811218) (i:=128021) (s:=2794) (a:=1729) (n:=192) (m:=192) (z:=2398) (w:=5370) t421606_421607 t421607_421608
private theorem t421604_421608 : SumOk 7811218 128021 2794 1345 768 (-6880) := join (v:=7811218) (i:=128021) (s:=2794) (a:=1345) (n:=384) (m:=384) (z:=(-14648)) (w:=7768) t421604_421606 t421606_421608
private theorem t421608_421609 : SumOk 7811218 128021 2794 2113 192 250 := Fast.checkedFast (by decide +kernel)
private theorem t421609_421610 : SumOk 7811218 128021 2794 2305 192 1121 := Fast.checkedFast (by decide +kernel)
private theorem t421608_421610 : SumOk 7811218 128021 2794 2113 384 1371 := join (v:=7811218) (i:=128021) (s:=2794) (a:=2113) (n:=192) (m:=192) (z:=250) (w:=1121) t421608_421609 t421609_421610
private theorem t421610_421611 : SumOk 7811218 128021 2794 2497 192 384 := Fast.checkedFast (by decide +kernel)
private theorem t421611_421612 : SumOk 7811218 128021 2794 2689 106 (-3720) := Fast.checkedFast (by decide +kernel)
private theorem t421610_421612 : SumOk 7811218 128021 2794 2497 298 (-3336) := join (v:=7811218) (i:=128021) (s:=2794) (a:=2497) (n:=192) (m:=106) (z:=384) (w:=(-3720)) t421610_421611 t421611_421612
private theorem t421608_421612 : SumOk 7811218 128021 2794 2113 682 (-1965) := join (v:=7811218) (i:=128021) (s:=2794) (a:=2113) (n:=384) (m:=298) (z:=1371) (w:=(-3336)) t421608_421610 t421610_421612
private theorem t421604_421612 : SumOk 7811218 128021 2794 1345 1450 (-8845) := join (v:=7811218) (i:=128021) (s:=2794) (a:=1345) (n:=768) (m:=682) (z:=(-6880)) (w:=(-1965)) t421604_421608 t421608_421612
private theorem t421597_421612 : SumOk 7811218 128021 2794 1 2794 1 := join (v:=7811218) (i:=128021) (s:=2794) (a:=1) (n:=1344) (m:=1450) (z:=8846) (w:=(-8845)) t421597_421604 t421604_421612
public theorem p24 : SumOk 7811218 128021 2794 1 2794 1 := t421597_421612
private theorem t421612_421613 : SumOk 7810486 128033 2794 1 192 (-107504) := Fast.checkedFast (by decide +kernel)
private theorem t421613_421614 : SumOk 7810486 128033 2794 193 192 113588 := Fast.checkedFast (by decide +kernel)
private theorem t421614_421615 : SumOk 7810486 128033 2794 385 192 74146 := Fast.checkedFast (by decide +kernel)
private theorem t421613_421615 : SumOk 7810486 128033 2794 193 384 187734 := join (v:=7810486) (i:=128033) (s:=2794) (a:=193) (n:=192) (m:=192) (z:=113588) (w:=74146) t421613_421614 t421614_421615
private theorem t421612_421615 : SumOk 7810486 128033 2794 1 576 80230 := join (v:=7810486) (i:=128033) (s:=2794) (a:=1) (n:=192) (m:=384) (z:=(-107504)) (w:=187734) t421612_421613 t421613_421615
private theorem t421615_421616 : SumOk 7810486 128033 2794 577 192 (-78707) := Fast.checkedFast (by decide +kernel)
private theorem t421616_421617 : SumOk 7810486 128033 2794 769 192 36578 := Fast.checkedFast (by decide +kernel)
private theorem t421615_421617 : SumOk 7810486 128033 2794 577 384 (-42129) := join (v:=7810486) (i:=128033) (s:=2794) (a:=577) (n:=192) (m:=192) (z:=(-78707)) (w:=36578) t421615_421616 t421616_421617
private theorem t421617_421618 : SumOk 7810486 128033 2794 961 192 (-52237) := Fast.checkedFast (by decide +kernel)
private theorem t421618_421619 : SumOk 7810486 128033 2794 1153 192 22994 := Fast.checkedFast (by decide +kernel)
private theorem t421617_421619 : SumOk 7810486 128033 2794 961 384 (-29243) := join (v:=7810486) (i:=128033) (s:=2794) (a:=961) (n:=192) (m:=192) (z:=(-52237)) (w:=22994) t421617_421618 t421618_421619
private theorem t421615_421619 : SumOk 7810486 128033 2794 577 768 (-71372) := join (v:=7810486) (i:=128033) (s:=2794) (a:=577) (n:=384) (m:=384) (z:=(-42129)) (w:=(-29243)) t421615_421617 t421617_421619
private theorem t421612_421619 : SumOk 7810486 128033 2794 1 1344 8858 := join (v:=7810486) (i:=128033) (s:=2794) (a:=1) (n:=576) (m:=768) (z:=80230) (w:=(-71372)) t421612_421615 t421615_421619
private theorem t421619_421620 : SumOk 7810486 128033 2794 1345 192 (-905) := Fast.checkedFast (by decide +kernel)
private theorem t421620_421621 : SumOk 7810486 128033 2794 1537 192 (-13762) := Fast.checkedFast (by decide +kernel)
private theorem t421619_421621 : SumOk 7810486 128033 2794 1345 384 (-14667) := join (v:=7810486) (i:=128033) (s:=2794) (a:=1345) (n:=192) (m:=192) (z:=(-905)) (w:=(-13762)) t421619_421620 t421620_421621
private theorem t421621_421622 : SumOk 7810486 128033 2794 1729 192 2403 := Fast.checkedFast (by decide +kernel)
private theorem t421622_421623 : SumOk 7810486 128033 2794 1921 192 5362 := Fast.checkedFast (by decide +kernel)
private theorem t421621_421623 : SumOk 7810486 128033 2794 1729 384 7765 := join (v:=7810486) (i:=128033) (s:=2794) (a:=1729) (n:=192) (m:=192) (z:=2403) (w:=5362) t421621_421622 t421622_421623
private theorem t421619_421623 : SumOk 7810486 128033 2794 1345 768 (-6902) := join (v:=7810486) (i:=128033) (s:=2794) (a:=1345) (n:=384) (m:=384) (z:=(-14667)) (w:=7765) t421619_421621 t421621_421623
private theorem t421623_421624 : SumOk 7810486 128033 2794 2113 192 256 := Fast.checkedFast (by decide +kernel)
private theorem t421624_421625 : SumOk 7810486 128033 2794 2305 192 1132 := Fast.checkedFast (by decide +kernel)
private theorem t421623_421625 : SumOk 7810486 128033 2794 2113 384 1388 := join (v:=7810486) (i:=128033) (s:=2794) (a:=2113) (n:=192) (m:=192) (z:=256) (w:=1132) t421623_421624 t421624_421625
private theorem t421625_421626 : SumOk 7810486 128033 2794 2497 192 371 := Fast.checkedFast (by decide +kernel)
private theorem t421626_421627 : SumOk 7810486 128033 2794 2689 106 (-3714) := Fast.checkedFast (by decide +kernel)
private theorem t421625_421627 : SumOk 7810486 128033 2794 2497 298 (-3343) := join (v:=7810486) (i:=128033) (s:=2794) (a:=2497) (n:=192) (m:=106) (z:=371) (w:=(-3714)) t421625_421626 t421626_421627
private theorem t421623_421627 : SumOk 7810486 128033 2794 2113 682 (-1955) := join (v:=7810486) (i:=128033) (s:=2794) (a:=2113) (n:=384) (m:=298) (z:=1388) (w:=(-3343)) t421623_421625 t421625_421627
private theorem t421619_421627 : SumOk 7810486 128033 2794 1345 1450 (-8857) := join (v:=7810486) (i:=128033) (s:=2794) (a:=1345) (n:=768) (m:=682) (z:=(-6902)) (w:=(-1955)) t421619_421623 t421623_421627
private theorem t421612_421627 : SumOk 7810486 128033 2794 1 2794 1 := join (v:=7810486) (i:=128033) (s:=2794) (a:=1) (n:=1344) (m:=1450) (z:=8858) (w:=(-8857)) t421612_421619 t421619_421627
public theorem p25 : SumOk 7810486 128033 2794 1 2794 1 := t421612_421627
private theorem t421627_421628 : SumOk 7809632 128047 2794 1 192 (-107464) := Fast.checkedFast (by decide +kernel)
private theorem t421628_421629 : SumOk 7809632 128047 2794 193 192 113546 := Fast.checkedFast (by decide +kernel)
private theorem t421627_421629 : SumOk 7809632 128047 2794 1 384 6082 := join (v:=7809632) (i:=128047) (s:=2794) (a:=1) (n:=192) (m:=192) (z:=(-107464)) (w:=113546) t421627_421628 t421628_421629
private theorem t421629_421630 : SumOk 7809632 128047 2794 385 192 74142 := Fast.checkedFast (by decide +kernel)
private theorem t421630_421631 : SumOk 7809632 128047 2794 577 192 (-78701) := Fast.checkedFast (by decide +kernel)
private theorem t421631_421632 : SumOk 7809632 128047 2794 769 192 36587 := Fast.checkedFast (by decide +kernel)
private theorem t421630_421632 : SumOk 7809632 128047 2794 577 384 (-42114) := join (v:=7809632) (i:=128047) (s:=2794) (a:=577) (n:=192) (m:=192) (z:=(-78701)) (w:=36587) t421630_421631 t421631_421632
private theorem t421629_421632 : SumOk 7809632 128047 2794 385 576 32028 := join (v:=7809632) (i:=128047) (s:=2794) (a:=385) (n:=192) (m:=384) (z:=74142) (w:=(-42114)) t421629_421630 t421630_421632
private theorem t421627_421632 : SumOk 7809632 128047 2794 1 960 38110 := join (v:=7809632) (i:=128047) (s:=2794) (a:=1) (n:=384) (m:=576) (z:=6082) (w:=32028) t421627_421629 t421629_421632
public theorem p26 : SumOk 7809632 128047 2794 1 960 38110 := t421627_421632
end ButheNumeric.SparseBlock1097
