module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup008
private theorem s2371x0_1 : Sum (candidate 2371) 1 192 2483 := checked (by decide +kernel)
private theorem s2371x1_2 : Sum (candidate 2371) 193 192 (-6064) := checked (by decide +kernel)
private theorem s2371x0_2 : Sum (candidate 2371) 1 384 (-3581) := join (a:=1) (n:=192) (m:=192) (z:=2483) (w:=(-6064)) s2371x0_1 s2371x1_2
private theorem s2371x2_3 : Sum (candidate 2371) 385 192 (-1233) := checked (by decide +kernel)
private theorem s2371x3_4 : Sum (candidate 2371) 577 192 2527 := checked (by decide +kernel)
private theorem s2371x4_5 : Sum (candidate 2371) 769 86 (-5797) := checked (by decide +kernel)
private theorem s2371x3_5 : Sum (candidate 2371) 577 278 (-3270) := join (a:=577) (n:=192) (m:=86) (z:=2527) (w:=(-5797)) s2371x3_4 s2371x4_5
private theorem s2371x2_5 : Sum (candidate 2371) 385 470 (-4503) := join (a:=385) (n:=192) (m:=278) (z:=(-1233)) (w:=(-3270)) s2371x2_3 s2371x3_5
private theorem s2371x0_5 : Sum (candidate 2371) 1 854 (-8084) := join (a:=1) (n:=384) (m:=470) (z:=(-3581)) (w:=(-4503)) s2371x0_2 s2371x2_5
private theorem p2371x0_1 : Sum (page 2371) 0 32 388517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2371x1_2 : Sum (page 2371) 32 32 (-313078) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2371x0_2 : Sum (page 2371) 0 64 75439 := join (a:=0) (n:=32) (m:=32) (z:=388517) (w:=(-313078)) p2371x0_1 p2371x1_2
private theorem p2371x2_3 : Sum (page 2371) 64 32 (-400045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2371x3_4 : Sum (page 2371) 96 32 283710 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2371x2_4 : Sum (page 2371) 64 64 (-116335) := join (a:=64) (n:=32) (m:=32) (z:=(-400045)) (w:=283710) p2371x2_3 p2371x3_4
private theorem p2371x0_4 : Sum (page 2371) 0 128 (-40896) := join (a:=0) (n:=64) (m:=64) (z:=75439) (w:=(-116335)) p2371x0_2 p2371x2_4
private theorem p2371x4_5 : Sum (page 2371) 128 32 42144 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2371x5_6 : Sum (page 2371) 160 32 13575 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2371x4_6 : Sum (page 2371) 128 64 55719 := join (a:=128) (n:=32) (m:=32) (z:=42144) (w:=13575) p2371x4_5 p2371x5_6
private theorem p2371x6_7 : Sum (page 2371) 192 32 (-184799) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2371x7_8 : Sum (page 2371) 224 32 204014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2371x6_8 : Sum (page 2371) 192 64 19215 := join (a:=192) (n:=32) (m:=32) (z:=(-184799)) (w:=204014) p2371x6_7 p2371x7_8
private theorem p2371x4_8 : Sum (page 2371) 128 128 74934 := join (a:=128) (n:=64) (m:=64) (z:=55719) (w:=19215) p2371x4_6 p2371x6_8
private theorem p2371x0_8 : Sum (page 2371) 0 256 34038 := join (a:=0) (n:=128) (m:=128) (z:=(-40896)) (w:=74934) p2371x0_4 p2371x4_8
private theorem p2371x8_9 : Sum (page 2371) 256 32 165506 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2371x9_10 : Sum (page 2371) 288 32 (-293881) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2371x8_10 : Sum (page 2371) 256 64 (-128375) := join (a:=256) (n:=32) (m:=32) (z:=165506) (w:=(-293881)) p2371x8_9 p2371x9_10
private theorem p2371x10_11 : Sum (page 2371) 320 32 (-94803) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2371x11_12 : Sum (page 2371) 352 32 176601 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2371x10_12 : Sum (page 2371) 320 64 81798 := join (a:=320) (n:=32) (m:=32) (z:=(-94803)) (w:=176601) p2371x10_11 p2371x11_12
private theorem p2371x8_12 : Sum (page 2371) 256 128 (-46577) := join (a:=256) (n:=64) (m:=64) (z:=(-128375)) (w:=81798) p2371x8_10 p2371x10_12
private theorem p2371x12_13 : Sum (page 2371) 384 32 134908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2371x13_14 : Sum (page 2371) 416 32 (-4140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2371x12_14 : Sum (page 2371) 384 64 130768 := join (a:=384) (n:=32) (m:=32) (z:=134908) (w:=(-4140)) p2371x12_13 p2371x13_14
private theorem p2371x14_15 : Sum (page 2371) 448 32 (-93841) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2371x15_16 : Sum (page 2371) 480 2 2485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2371x14_16 : Sum (page 2371) 448 34 (-91356) := join (a:=448) (n:=32) (m:=2) (z:=(-93841)) (w:=2485) p2371x14_15 p2371x15_16
private theorem p2371x12_16 : Sum (page 2371) 384 98 39412 := join (a:=384) (n:=64) (m:=34) (z:=130768) (w:=(-91356)) p2371x12_14 p2371x14_16
private theorem p2371x8_16 : Sum (page 2371) 256 226 (-7165) := join (a:=256) (n:=128) (m:=98) (z:=(-46577)) (w:=39412) p2371x8_12 p2371x12_16
private theorem p2371x0_16 : Sum (page 2371) 0 482 26873 := join (a:=0) (n:=256) (m:=226) (z:=34038) (w:=(-7165)) p2371x0_8 p2371x8_16
private theorem r2371 : Mixed 2371 2372 := rect_one (certify (K:=854) (blocks:=482) (s:=(-8084)) (t:=26873) (by decide +kernel) s2371x0_5 p2371x0_16 (by decide +kernel))
private theorem g2371 : Mixed 2372 2377 := from_sparse (skip_interval (n:=5) (w:=0x8098080604) (by decide +kernel))
private theorem s2377x0_1 : Sum (candidate 2377) 1 192 2089 := checked (by decide +kernel)
private theorem s2377x1_2 : Sum (candidate 2377) 193 192 (-6016) := checked (by decide +kernel)
private theorem s2377x0_2 : Sum (candidate 2377) 1 384 (-3927) := join (a:=1) (n:=192) (m:=192) (z:=2089) (w:=(-6016)) s2377x0_1 s2377x1_2
private theorem s2377x2_3 : Sum (candidate 2377) 385 192 (-1138) := checked (by decide +kernel)
private theorem s2377x3_4 : Sum (candidate 2377) 577 192 2385 := checked (by decide +kernel)
private theorem s2377x4_5 : Sum (candidate 2377) 769 86 (-5830) := checked (by decide +kernel)
private theorem s2377x3_5 : Sum (candidate 2377) 577 278 (-3445) := join (a:=577) (n:=192) (m:=86) (z:=2385) (w:=(-5830)) s2377x3_4 s2377x4_5
private theorem s2377x2_5 : Sum (candidate 2377) 385 470 (-4583) := join (a:=385) (n:=192) (m:=278) (z:=(-1138)) (w:=(-3445)) s2377x2_3 s2377x3_5
private theorem s2377x0_5 : Sum (candidate 2377) 1 854 (-8510) := join (a:=1) (n:=384) (m:=470) (z:=(-3927)) (w:=(-4583)) s2377x0_2 s2377x2_5
private theorem p2377x0_1 : Sum (page 2377) 0 32 387565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2377x1_2 : Sum (page 2377) 32 32 (-312264) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2377x0_2 : Sum (page 2377) 0 64 75301 := join (a:=0) (n:=32) (m:=32) (z:=387565) (w:=(-312264)) p2377x0_1 p2377x1_2
private theorem p2377x2_3 : Sum (page 2377) 64 32 (-399091) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2377x3_4 : Sum (page 2377) 96 32 283044 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2377x2_4 : Sum (page 2377) 64 64 (-116047) := join (a:=64) (n:=32) (m:=32) (z:=(-399091)) (w:=283044) p2377x2_3 p2377x3_4
private theorem p2377x0_4 : Sum (page 2377) 0 128 (-40746) := join (a:=0) (n:=64) (m:=64) (z:=75301) (w:=(-116047)) p2377x0_2 p2377x2_4
private theorem p2377x4_5 : Sum (page 2377) 128 32 42006 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2377x5_6 : Sum (page 2377) 160 32 13731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2377x4_6 : Sum (page 2377) 128 64 55737 := join (a:=128) (n:=32) (m:=32) (z:=42006) (w:=13731) p2377x4_5 p2377x5_6
private theorem p2377x6_7 : Sum (page 2377) 192 32 (-184380) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2377x7_8 : Sum (page 2377) 224 32 203464 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2377x6_8 : Sum (page 2377) 192 64 19084 := join (a:=192) (n:=32) (m:=32) (z:=(-184380)) (w:=203464) p2377x6_7 p2377x7_8
private theorem p2377x4_8 : Sum (page 2377) 128 128 74821 := join (a:=128) (n:=64) (m:=64) (z:=55737) (w:=19084) p2377x4_6 p2377x6_8
private theorem p2377x0_8 : Sum (page 2377) 0 256 34075 := join (a:=0) (n:=128) (m:=128) (z:=(-40746)) (w:=74821) p2377x0_4 p2377x4_8
private theorem p2377x8_9 : Sum (page 2377) 256 32 165217 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2377x9_10 : Sum (page 2377) 288 32 (-293061) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2377x8_10 : Sum (page 2377) 256 64 (-127844) := join (a:=256) (n:=32) (m:=32) (z:=165217) (w:=(-293061)) p2377x8_9 p2377x9_10
private theorem p2377x10_11 : Sum (page 2377) 320 32 (-94608) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2377x11_12 : Sum (page 2377) 352 32 176149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2377x10_12 : Sum (page 2377) 320 64 81541 := join (a:=320) (n:=32) (m:=32) (z:=(-94608)) (w:=176149) p2377x10_11 p2377x11_12
private theorem p2377x8_12 : Sum (page 2377) 256 128 (-46303) := join (a:=256) (n:=64) (m:=64) (z:=(-127844)) (w:=81541) p2377x8_10 p2377x10_12
private theorem p2377x12_13 : Sum (page 2377) 384 32 134765 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2377x13_14 : Sum (page 2377) 416 32 (-4202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2377x12_14 : Sum (page 2377) 384 64 130563 := join (a:=384) (n:=32) (m:=32) (z:=134765) (w:=(-4202)) p2377x12_13 p2377x13_14
private theorem p2377x14_15 : Sum (page 2377) 448 32 (-93570) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2377x15_16 : Sum (page 2377) 480 1 (-10276) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2377x14_16 : Sum (page 2377) 448 33 (-103846) := join (a:=448) (n:=32) (m:=1) (z:=(-93570)) (w:=(-10276)) p2377x14_15 p2377x15_16
private theorem p2377x12_16 : Sum (page 2377) 384 97 26717 := join (a:=384) (n:=64) (m:=33) (z:=130563) (w:=(-103846)) p2377x12_14 p2377x14_16
private theorem p2377x8_16 : Sum (page 2377) 256 225 (-19586) := join (a:=256) (n:=128) (m:=97) (z:=(-46303)) (w:=26717) p2377x8_12 p2377x12_16
private theorem p2377x0_16 : Sum (page 2377) 0 481 14489 := join (a:=0) (n:=256) (m:=225) (z:=34075) (w:=(-19586)) p2377x0_8 p2377x8_16
private theorem r2377 : Mixed 2377 2378 := rect_one (certify (K:=854) (blocks:=481) (s:=(-8510)) (t:=14489) (by decide +kernel) s2377x0_5 p2377x0_16 (by decide +kernel))
private theorem g2377 : Mixed 2378 2381 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s2381x0_1 : Sum (candidate 2381) 1 192 1816 := checked (by decide +kernel)
private theorem s2381x1_2 : Sum (candidate 2381) 193 192 (-5469) := checked (by decide +kernel)
private theorem s2381x0_2 : Sum (candidate 2381) 1 384 (-3653) := join (a:=1) (n:=192) (m:=192) (z:=1816) (w:=(-5469)) s2381x0_1 s2381x1_2
private theorem s2381x2_3 : Sum (candidate 2381) 385 192 (-1231) := checked (by decide +kernel)
private theorem s2381x3_4 : Sum (candidate 2381) 577 192 2457 := checked (by decide +kernel)
private theorem s2381x4_5 : Sum (candidate 2381) 769 84 (-5715) := checked (by decide +kernel)
private theorem s2381x3_5 : Sum (candidate 2381) 577 276 (-3258) := join (a:=577) (n:=192) (m:=84) (z:=2457) (w:=(-5715)) s2381x3_4 s2381x4_5
private theorem s2381x2_5 : Sum (candidate 2381) 385 468 (-4489) := join (a:=385) (n:=192) (m:=276) (z:=(-1231)) (w:=(-3258)) s2381x2_3 s2381x3_5
private theorem s2381x0_5 : Sum (candidate 2381) 1 852 (-8142) := join (a:=1) (n:=384) (m:=468) (z:=(-3653)) (w:=(-4489)) s2381x0_2 s2381x2_5
private theorem p2381x0_1 : Sum (page 2381) 0 32 386851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2381x1_2 : Sum (page 2381) 32 32 (-311730) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2381x0_2 : Sum (page 2381) 0 64 75121 := join (a:=0) (n:=32) (m:=32) (z:=386851) (w:=(-311730)) p2381x0_1 p2381x1_2
private theorem p2381x2_3 : Sum (page 2381) 64 32 (-398421) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2381x3_4 : Sum (page 2381) 96 32 282516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2381x2_4 : Sum (page 2381) 64 64 (-115905) := join (a:=64) (n:=32) (m:=32) (z:=(-398421)) (w:=282516) p2381x2_3 p2381x3_4
private theorem p2381x0_4 : Sum (page 2381) 0 128 (-40784) := join (a:=0) (n:=64) (m:=64) (z:=75121) (w:=(-115905)) p2381x0_2 p2381x2_4
private theorem p2381x4_5 : Sum (page 2381) 128 32 41964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2381x5_6 : Sum (page 2381) 160 32 13591 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2381x4_6 : Sum (page 2381) 128 64 55555 := join (a:=128) (n:=32) (m:=32) (z:=41964) (w:=13591) p2381x4_5 p2381x5_6
private theorem p2381x6_7 : Sum (page 2381) 192 32 (-184032) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2381x7_8 : Sum (page 2381) 224 32 203149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2381x6_8 : Sum (page 2381) 192 64 19117 := join (a:=192) (n:=32) (m:=32) (z:=(-184032)) (w:=203149) p2381x6_7 p2381x7_8
private theorem p2381x4_8 : Sum (page 2381) 128 128 74672 := join (a:=128) (n:=64) (m:=64) (z:=55555) (w:=19117) p2381x4_6 p2381x6_8
private theorem p2381x0_8 : Sum (page 2381) 0 256 33888 := join (a:=0) (n:=128) (m:=128) (z:=(-40784)) (w:=74672) p2381x0_4 p2381x4_8
private theorem p2381x8_9 : Sum (page 2381) 256 32 164791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2381x9_10 : Sum (page 2381) 288 32 (-292601) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2381x8_10 : Sum (page 2381) 256 64 (-127810) := join (a:=256) (n:=32) (m:=32) (z:=164791) (w:=(-292601)) p2381x8_9 p2381x9_10
private theorem p2381x10_11 : Sum (page 2381) 320 32 (-94395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2381x11_12 : Sum (page 2381) 352 32 175832 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2381x10_12 : Sum (page 2381) 320 64 81437 := join (a:=320) (n:=32) (m:=32) (z:=(-94395)) (w:=175832) p2381x10_11 p2381x11_12
private theorem p2381x8_12 : Sum (page 2381) 256 128 (-46373) := join (a:=256) (n:=64) (m:=64) (z:=(-127810)) (w:=81437) p2381x8_10 p2381x10_12
private theorem p2381x12_13 : Sum (page 2381) 384 32 134510 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2381x13_14 : Sum (page 2381) 416 32 (-4129) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2381x12_14 : Sum (page 2381) 384 64 130381 := join (a:=384) (n:=32) (m:=32) (z:=134510) (w:=(-4129)) p2381x12_13 p2381x13_14
private theorem p2381x14_15 : Sum (page 2381) 448 32 (-93524) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2381x15_16 : Sum (page 2381) 480 1 (-10265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2381x14_16 : Sum (page 2381) 448 33 (-103789) := join (a:=448) (n:=32) (m:=1) (z:=(-93524)) (w:=(-10265)) p2381x14_15 p2381x15_16
private theorem p2381x12_16 : Sum (page 2381) 384 97 26592 := join (a:=384) (n:=64) (m:=33) (z:=130381) (w:=(-103789)) p2381x12_14 p2381x14_16
private theorem p2381x8_16 : Sum (page 2381) 256 225 (-19781) := join (a:=256) (n:=128) (m:=97) (z:=(-46373)) (w:=26592) p2381x8_12 p2381x12_16
private theorem p2381x0_16 : Sum (page 2381) 0 481 14107 := join (a:=0) (n:=256) (m:=225) (z:=33888) (w:=(-19781)) p2381x0_8 p2381x8_16
private theorem r2381 : Mixed 2381 2382 := rect_one (certify (K:=852) (blocks:=481) (s:=(-8142)) (t:=14107) (by decide +kernel) s2381x0_5 p2381x0_16 (by decide +kernel))
private theorem g2381 : Mixed 2382 2383 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s2383x0_1 : Sum (candidate 2383) 1 192 1882 := checked (by decide +kernel)
private theorem s2383x1_2 : Sum (candidate 2383) 193 192 (-5299) := checked (by decide +kernel)
private theorem s2383x0_2 : Sum (candidate 2383) 1 384 (-3417) := join (a:=1) (n:=192) (m:=192) (z:=1882) (w:=(-5299)) s2383x0_1 s2383x1_2
private theorem s2383x2_3 : Sum (candidate 2383) 385 192 (-1364) := checked (by decide +kernel)
private theorem s2383x3_4 : Sum (candidate 2383) 577 192 2440 := checked (by decide +kernel)
private theorem s2383x4_5 : Sum (candidate 2383) 769 83 (-5713) := checked (by decide +kernel)
private theorem s2383x3_5 : Sum (candidate 2383) 577 275 (-3273) := join (a:=577) (n:=192) (m:=83) (z:=2440) (w:=(-5713)) s2383x3_4 s2383x4_5
private theorem s2383x2_5 : Sum (candidate 2383) 385 467 (-4637) := join (a:=385) (n:=192) (m:=275) (z:=(-1364)) (w:=(-3273)) s2383x2_3 s2383x3_5
private theorem s2383x0_5 : Sum (candidate 2383) 1 851 (-8054) := join (a:=1) (n:=384) (m:=467) (z:=(-3417)) (w:=(-4637)) s2383x0_2 s2383x2_5
private theorem p2383x0_1 : Sum (page 2383) 0 32 386613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2383x1_2 : Sum (page 2383) 32 32 (-311518) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2383x0_2 : Sum (page 2383) 0 64 75095 := join (a:=0) (n:=32) (m:=32) (z:=386613) (w:=(-311518)) p2383x0_1 p2383x1_2
private theorem p2383x2_3 : Sum (page 2383) 64 32 (-398044) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2383x3_4 : Sum (page 2383) 96 32 282290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2383x2_4 : Sum (page 2383) 64 64 (-115754) := join (a:=64) (n:=32) (m:=32) (z:=(-398044)) (w:=282290) p2383x2_3 p2383x3_4
private theorem p2383x0_4 : Sum (page 2383) 0 128 (-40659) := join (a:=0) (n:=64) (m:=64) (z:=75095) (w:=(-115754)) p2383x0_2 p2383x2_4
private theorem p2383x4_5 : Sum (page 2383) 128 32 42003 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2383x5_6 : Sum (page 2383) 160 32 13597 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2383x4_6 : Sum (page 2383) 128 64 55600 := join (a:=128) (n:=32) (m:=32) (z:=42003) (w:=13597) p2383x4_5 p2383x5_6
private theorem p2383x6_7 : Sum (page 2383) 192 32 (-183841) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2383x7_8 : Sum (page 2383) 224 32 202963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2383x6_8 : Sum (page 2383) 192 64 19122 := join (a:=192) (n:=32) (m:=32) (z:=(-183841)) (w:=202963) p2383x6_7 p2383x7_8
private theorem p2383x4_8 : Sum (page 2383) 128 128 74722 := join (a:=128) (n:=64) (m:=64) (z:=55600) (w:=19122) p2383x4_6 p2383x6_8
private theorem p2383x0_8 : Sum (page 2383) 0 256 34063 := join (a:=0) (n:=128) (m:=128) (z:=(-40659)) (w:=74722) p2383x0_4 p2383x4_8
private theorem p2383x8_9 : Sum (page 2383) 256 32 164776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2383x9_10 : Sum (page 2383) 288 32 (-292474) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2383x8_10 : Sum (page 2383) 256 64 (-127698) := join (a:=256) (n:=32) (m:=32) (z:=164776) (w:=(-292474)) p2383x8_9 p2383x9_10
private theorem p2383x10_11 : Sum (page 2383) 320 32 (-94322) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2383x11_12 : Sum (page 2383) 352 32 175692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2383x10_12 : Sum (page 2383) 320 64 81370 := join (a:=320) (n:=32) (m:=32) (z:=(-94322)) (w:=175692) p2383x10_11 p2383x11_12
private theorem p2383x8_12 : Sum (page 2383) 256 128 (-46328) := join (a:=256) (n:=64) (m:=64) (z:=(-127698)) (w:=81370) p2383x8_10 p2383x10_12
private theorem p2383x12_13 : Sum (page 2383) 384 32 134266 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2383x13_14 : Sum (page 2383) 416 32 (-4260) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2383x12_14 : Sum (page 2383) 384 64 130006 := join (a:=384) (n:=32) (m:=32) (z:=134266) (w:=(-4260)) p2383x12_13 p2383x13_14
private theorem p2383x14_15 : Sum (page 2383) 448 32 (-93474) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2383x15_16 : Sum (page 2383) 480 1 (-10255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2383x14_16 : Sum (page 2383) 448 33 (-103729) := join (a:=448) (n:=32) (m:=1) (z:=(-93474)) (w:=(-10255)) p2383x14_15 p2383x15_16
private theorem p2383x12_16 : Sum (page 2383) 384 97 26277 := join (a:=384) (n:=64) (m:=33) (z:=130006) (w:=(-103729)) p2383x12_14 p2383x14_16
private theorem p2383x8_16 : Sum (page 2383) 256 225 (-20051) := join (a:=256) (n:=128) (m:=97) (z:=(-46328)) (w:=26277) p2383x8_12 p2383x12_16
private theorem p2383x0_16 : Sum (page 2383) 0 481 14012 := join (a:=0) (n:=256) (m:=225) (z:=34063) (w:=(-20051)) p2383x0_8 p2383x8_16
private theorem r2383 : Mixed 2383 2384 := rect_one (certify (K:=851) (blocks:=481) (s:=(-8054)) (t:=14012) (by decide +kernel) s2383x0_5 p2383x0_16 (by decide +kernel))
private theorem g2383 : Mixed 2384 2389 := from_sparse (skip_interval (n:=5) (w:=0x4038081210) (by decide +kernel))
private theorem s2389x0_1 : Sum (candidate 2389) 1 192 1742 := checked (by decide +kernel)
private theorem s2389x1_2 : Sum (candidate 2389) 193 192 (-4977) := checked (by decide +kernel)
private theorem s2389x0_2 : Sum (candidate 2389) 1 384 (-3235) := join (a:=1) (n:=192) (m:=192) (z:=1742) (w:=(-4977)) s2389x0_1 s2389x1_2
private theorem s2389x2_3 : Sum (candidate 2389) 385 192 (-1613) := checked (by decide +kernel)
private theorem s2389x3_4 : Sum (candidate 2389) 577 192 2217 := checked (by decide +kernel)
private theorem s2389x4_5 : Sum (candidate 2389) 769 83 (-5690) := checked (by decide +kernel)
private theorem s2389x3_5 : Sum (candidate 2389) 577 275 (-3473) := join (a:=577) (n:=192) (m:=83) (z:=2217) (w:=(-5690)) s2389x3_4 s2389x4_5
private theorem s2389x2_5 : Sum (candidate 2389) 385 467 (-5086) := join (a:=385) (n:=192) (m:=275) (z:=(-1613)) (w:=(-3473)) s2389x2_3 s2389x3_5
private theorem s2389x0_5 : Sum (candidate 2389) 1 851 (-8321) := join (a:=1) (n:=384) (m:=467) (z:=(-3235)) (w:=(-5086)) s2389x0_2 s2389x2_5
private theorem p2389x0_1 : Sum (page 2389) 0 32 385586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2389x1_2 : Sum (page 2389) 32 32 (-310714) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2389x2_3 : Sum (page 2389) 64 32 (-397086) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2389x1_3 : Sum (page 2389) 32 64 (-707800) := join (a:=32) (n:=32) (m:=32) (z:=(-310714)) (w:=(-397086)) p2389x1_2 p2389x2_3
private theorem p2389x0_3 : Sum (page 2389) 0 96 (-322214) := join (a:=0) (n:=32) (m:=64) (z:=385586) (w:=(-707800)) p2389x0_1 p2389x1_3
private theorem p2389x3_4 : Sum (page 2389) 96 32 281557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2389x4_5 : Sum (page 2389) 128 32 41794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2389x3_5 : Sum (page 2389) 96 64 323351 := join (a:=96) (n:=32) (m:=32) (z:=281557) (w:=41794) p2389x3_4 p2389x4_5
private theorem p2389x5_6 : Sum (page 2389) 160 32 13588 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2389x6_7 : Sum (page 2389) 192 32 (-183347) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2389x5_7 : Sum (page 2389) 160 64 (-169759) := join (a:=160) (n:=32) (m:=32) (z:=13588) (w:=(-183347)) p2389x5_6 p2389x6_7
private theorem p2389x3_7 : Sum (page 2389) 96 128 153592 := join (a:=96) (n:=64) (m:=64) (z:=323351) (w:=(-169759)) p2389x3_5 p2389x5_7
private theorem p2389x0_7 : Sum (page 2389) 0 224 (-168622) := join (a:=0) (n:=96) (m:=128) (z:=(-322214)) (w:=153592) p2389x0_3 p2389x3_7
private theorem p2389x7_8 : Sum (page 2389) 224 32 202415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2389x8_9 : Sum (page 2389) 256 32 164292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2389x7_9 : Sum (page 2389) 224 64 366707 := join (a:=224) (n:=32) (m:=32) (z:=202415) (w:=164292) p2389x7_8 p2389x8_9
private theorem p2389x9_10 : Sum (page 2389) 288 32 (-291571) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2389x10_11 : Sum (page 2389) 320 32 (-94012) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2389x9_11 : Sum (page 2389) 288 64 (-385583) := join (a:=288) (n:=32) (m:=32) (z:=(-291571)) (w:=(-94012)) p2389x9_10 p2389x10_11
private theorem p2389x7_11 : Sum (page 2389) 224 128 (-18876) := join (a:=224) (n:=64) (m:=64) (z:=366707) (w:=(-385583)) p2389x7_9 p2389x9_11
private theorem p2389x11_12 : Sum (page 2389) 352 32 175320 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2389x12_13 : Sum (page 2389) 384 32 133965 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2389x11_13 : Sum (page 2389) 352 64 309285 := join (a:=352) (n:=32) (m:=32) (z:=175320) (w:=133965) p2389x11_12 p2389x12_13
private theorem p2389x13_14 : Sum (page 2389) 416 32 (-4080) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2389x14_15 : Sum (page 2389) 448 32 (-93216) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2389x13_15 : Sum (page 2389) 416 64 (-97296) := join (a:=416) (n:=32) (m:=32) (z:=(-4080)) (w:=(-93216)) p2389x13_14 p2389x14_15
private theorem p2389x11_15 : Sum (page 2389) 352 128 211989 := join (a:=352) (n:=64) (m:=64) (z:=309285) (w:=(-97296)) p2389x11_13 p2389x13_15
private theorem p2389x7_15 : Sum (page 2389) 224 256 193113 := join (a:=224) (n:=128) (m:=128) (z:=(-18876)) (w:=211989) p2389x7_11 p2389x11_15
private theorem p2389x0_15 : Sum (page 2389) 0 480 24491 := join (a:=0) (n:=224) (m:=256) (z:=(-168622)) (w:=193113) p2389x0_7 p2389x7_15
private theorem r2389 : Mixed 2389 2390 := rect_one (certify (K:=851) (blocks:=480) (s:=(-8321)) (t:=24491) (by decide +kernel) s2389x0_5 p2389x0_15 (by decide +kernel))
private theorem g2389 : Mixed 2390 2393 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s2393x0_1 : Sum (candidate 2393) 1 192 1426 := checked (by decide +kernel)
private theorem s2393x1_2 : Sum (candidate 2393) 193 192 (-4482) := checked (by decide +kernel)
private theorem s2393x0_2 : Sum (candidate 2393) 1 384 (-3056) := join (a:=1) (n:=192) (m:=192) (z:=1426) (w:=(-4482)) s2393x0_1 s2393x1_2
private theorem s2393x2_3 : Sum (candidate 2393) 385 192 (-1627) := checked (by decide +kernel)
private theorem s2393x3_4 : Sum (candidate 2393) 577 192 2161 := checked (by decide +kernel)
private theorem s2393x4_5 : Sum (candidate 2393) 769 82 (-5684) := checked (by decide +kernel)
private theorem s2393x3_5 : Sum (candidate 2393) 577 274 (-3523) := join (a:=577) (n:=192) (m:=82) (z:=2161) (w:=(-5684)) s2393x3_4 s2393x4_5
private theorem s2393x2_5 : Sum (candidate 2393) 385 466 (-5150) := join (a:=385) (n:=192) (m:=274) (z:=(-1627)) (w:=(-3523)) s2393x2_3 s2393x3_5
private theorem s2393x0_5 : Sum (candidate 2393) 1 850 (-8206) := join (a:=1) (n:=384) (m:=466) (z:=(-3056)) (w:=(-5150)) s2393x0_2 s2393x2_5
private theorem p2393x0_1 : Sum (page 2393) 0 32 384943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2393x1_2 : Sum (page 2393) 32 32 (-310227) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2393x2_3 : Sum (page 2393) 64 32 (-396371) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2393x1_3 : Sum (page 2393) 32 64 (-706598) := join (a:=32) (n:=32) (m:=32) (z:=(-310227)) (w:=(-396371)) p2393x1_2 p2393x2_3
private theorem p2393x0_3 : Sum (page 2393) 0 96 (-321655) := join (a:=0) (n:=32) (m:=64) (z:=384943) (w:=(-706598)) p2393x0_1 p2393x1_3
private theorem p2393x3_4 : Sum (page 2393) 96 32 281142 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2393x4_5 : Sum (page 2393) 128 32 41768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2393x3_5 : Sum (page 2393) 96 64 322910 := join (a:=96) (n:=32) (m:=32) (z:=281142) (w:=41768) p2393x3_4 p2393x4_5
private theorem p2393x5_6 : Sum (page 2393) 160 32 13555 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2393x6_7 : Sum (page 2393) 192 32 (-183179) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2393x5_7 : Sum (page 2393) 160 64 (-169624) := join (a:=160) (n:=32) (m:=32) (z:=13555) (w:=(-183179)) p2393x5_6 p2393x6_7
private theorem p2393x3_7 : Sum (page 2393) 96 128 153286 := join (a:=96) (n:=64) (m:=64) (z:=322910) (w:=(-169624)) p2393x3_5 p2393x5_7
private theorem p2393x0_7 : Sum (page 2393) 0 224 (-168369) := join (a:=0) (n:=96) (m:=128) (z:=(-321655)) (w:=153286) p2393x0_3 p2393x3_7
private theorem p2393x7_8 : Sum (page 2393) 224 32 202049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2393x8_9 : Sum (page 2393) 256 32 163987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2393x7_9 : Sum (page 2393) 224 64 366036 := join (a:=224) (n:=32) (m:=32) (z:=202049) (w:=163987) p2393x7_8 p2393x8_9
private theorem p2393x9_10 : Sum (page 2393) 288 32 (-291124) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2393x10_11 : Sum (page 2393) 320 32 (-93897) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2393x9_11 : Sum (page 2393) 288 64 (-385021) := join (a:=288) (n:=32) (m:=32) (z:=(-291124)) (w:=(-93897)) p2393x9_10 p2393x10_11
private theorem p2393x7_11 : Sum (page 2393) 224 128 (-18985) := join (a:=224) (n:=64) (m:=64) (z:=366036) (w:=(-385021)) p2393x7_9 p2393x9_11
private theorem p2393x11_12 : Sum (page 2393) 352 32 174969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2393x12_13 : Sum (page 2393) 384 32 133838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2393x11_13 : Sum (page 2393) 352 64 308807 := join (a:=352) (n:=32) (m:=32) (z:=174969) (w:=133838) p2393x11_12 p2393x12_13
private theorem p2393x13_14 : Sum (page 2393) 416 32 (-4151) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2393x14_15 : Sum (page 2393) 448 32 (-92945) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2393x13_15 : Sum (page 2393) 416 64 (-97096) := join (a:=416) (n:=32) (m:=32) (z:=(-4151)) (w:=(-92945)) p2393x13_14 p2393x14_15
private theorem p2393x11_15 : Sum (page 2393) 352 128 211711 := join (a:=352) (n:=64) (m:=64) (z:=308807) (w:=(-97096)) p2393x11_13 p2393x13_15
private theorem p2393x7_15 : Sum (page 2393) 224 256 192726 := join (a:=224) (n:=128) (m:=128) (z:=(-18985)) (w:=211711) p2393x7_11 p2393x11_15
private theorem p2393x0_15 : Sum (page 2393) 0 480 24357 := join (a:=0) (n:=224) (m:=256) (z:=(-168369)) (w:=192726) p2393x0_7 p2393x7_15
private theorem r2393 : Mixed 2393 2394 := rect_one (certify (K:=850) (blocks:=480) (s:=(-8206)) (t:=24357) (by decide +kernel) s2393x0_5 p2393x0_15 (by decide +kernel))
private theorem g2393 : Mixed 2394 2399 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s2399x0_1 : Sum (candidate 2399) 1 192 1780 := checked (by decide +kernel)
private theorem s2399x1_2 : Sum (candidate 2399) 193 192 (-4210) := checked (by decide +kernel)
private theorem s2399x0_2 : Sum (candidate 2399) 1 384 (-2430) := join (a:=1) (n:=192) (m:=192) (z:=1780) (w:=(-4210)) s2399x0_1 s2399x1_2
private theorem s2399x2_3 : Sum (candidate 2399) 385 192 (-1545) := checked (by decide +kernel)
private theorem s2399x3_4 : Sum (candidate 2399) 577 192 1752 := checked (by decide +kernel)
private theorem s2399x4_5 : Sum (candidate 2399) 769 81 (-5598) := checked (by decide +kernel)
private theorem s2399x3_5 : Sum (candidate 2399) 577 273 (-3846) := join (a:=577) (n:=192) (m:=81) (z:=1752) (w:=(-5598)) s2399x3_4 s2399x4_5
private theorem s2399x2_5 : Sum (candidate 2399) 385 465 (-5391) := join (a:=385) (n:=192) (m:=273) (z:=(-1545)) (w:=(-3846)) s2399x2_3 s2399x3_5
private theorem s2399x0_5 : Sum (candidate 2399) 1 849 (-7821) := join (a:=1) (n:=384) (m:=465) (z:=(-2430)) (w:=(-5391)) s2399x0_2 s2399x2_5
private theorem p2399x0_1 : Sum (page 2399) 0 32 384001 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2399x1_2 : Sum (page 2399) 32 32 (-309416) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2399x2_3 : Sum (page 2399) 64 32 (-395397) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2399x1_3 : Sum (page 2399) 32 64 (-704813) := join (a:=32) (n:=32) (m:=32) (z:=(-309416)) (w:=(-395397)) p2399x1_2 p2399x2_3
private theorem p2399x0_3 : Sum (page 2399) 0 96 (-320812) := join (a:=0) (n:=32) (m:=64) (z:=384001) (w:=(-704813)) p2399x0_1 p2399x1_3
private theorem p2399x3_4 : Sum (page 2399) 96 32 280395 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2399x4_5 : Sum (page 2399) 128 32 41653 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2399x3_5 : Sum (page 2399) 96 64 322048 := join (a:=96) (n:=32) (m:=32) (z:=280395) (w:=41653) p2399x3_4 p2399x4_5
private theorem p2399x5_6 : Sum (page 2399) 160 32 13475 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2399x6_7 : Sum (page 2399) 192 32 (-182647) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2399x5_7 : Sum (page 2399) 160 64 (-169172) := join (a:=160) (n:=32) (m:=32) (z:=13475) (w:=(-182647)) p2399x5_6 p2399x6_7
private theorem p2399x3_7 : Sum (page 2399) 96 128 152876 := join (a:=96) (n:=64) (m:=64) (z:=322048) (w:=(-169172)) p2399x3_5 p2399x5_7
private theorem p2399x0_7 : Sum (page 2399) 0 224 (-167936) := join (a:=0) (n:=96) (m:=128) (z:=(-320812)) (w:=152876) p2399x0_3 p2399x3_7
private theorem p2399x7_8 : Sum (page 2399) 224 32 201569 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2399x8_9 : Sum (page 2399) 256 32 163559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2399x7_9 : Sum (page 2399) 224 64 365128 := join (a:=224) (n:=32) (m:=32) (z:=201569) (w:=163559) p2399x7_8 p2399x8_9
private theorem p2399x9_10 : Sum (page 2399) 288 32 (-290436) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2399x10_11 : Sum (page 2399) 320 32 (-93699) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2399x9_11 : Sum (page 2399) 288 64 (-384135) := join (a:=288) (n:=32) (m:=32) (z:=(-290436)) (w:=(-93699)) p2399x9_10 p2399x10_11
private theorem p2399x7_11 : Sum (page 2399) 224 128 (-19007) := join (a:=224) (n:=64) (m:=64) (z:=365128) (w:=(-384135)) p2399x7_9 p2399x9_11
private theorem p2399x11_12 : Sum (page 2399) 352 32 174452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2399x12_13 : Sum (page 2399) 384 32 133399 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2399x11_13 : Sum (page 2399) 352 64 307851 := join (a:=352) (n:=32) (m:=32) (z:=174452) (w:=133399) p2399x11_12 p2399x12_13
private theorem p2399x13_14 : Sum (page 2399) 416 32 (-4169) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2399x14_15 : Sum (page 2399) 448 31 (-108068) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2399x13_15 : Sum (page 2399) 416 63 (-112237) := join (a:=416) (n:=32) (m:=31) (z:=(-4169)) (w:=(-108068)) p2399x13_14 p2399x14_15
private theorem p2399x11_15 : Sum (page 2399) 352 127 195614 := join (a:=352) (n:=64) (m:=63) (z:=307851) (w:=(-112237)) p2399x11_13 p2399x13_15
private theorem p2399x7_15 : Sum (page 2399) 224 255 176607 := join (a:=224) (n:=128) (m:=127) (z:=(-19007)) (w:=195614) p2399x7_11 p2399x11_15
private theorem p2399x0_15 : Sum (page 2399) 0 479 8671 := join (a:=0) (n:=224) (m:=255) (z:=(-167936)) (w:=176607) p2399x0_7 p2399x7_15
private theorem r2399 : Mixed 2399 2400 := rect_one (certify (K:=849) (blocks:=479) (s:=(-7821)) (t:=8671) (by decide +kernel) s2399x0_5 p2399x0_15 (by decide +kernel))
private theorem g2399 : Mixed 2400 2401 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s2401x0_1 : Sum (candidate 2401) 1 192 1656 := checked (by decide +kernel)
private theorem s2401x1_2 : Sum (candidate 2401) 193 192 (-4252) := checked (by decide +kernel)
private theorem s2401x0_2 : Sum (candidate 2401) 1 384 (-2596) := join (a:=1) (n:=192) (m:=192) (z:=1656) (w:=(-4252)) s2401x0_1 s2401x1_2
private theorem s2401x2_3 : Sum (candidate 2401) 385 192 (-1770) := checked (by decide +kernel)
private theorem s2401x3_4 : Sum (candidate 2401) 577 192 1987 := checked (by decide +kernel)
private theorem s2401x4_5 : Sum (candidate 2401) 769 81 (-5494) := checked (by decide +kernel)
private theorem s2401x3_5 : Sum (candidate 2401) 577 273 (-3507) := join (a:=577) (n:=192) (m:=81) (z:=1987) (w:=(-5494)) s2401x3_4 s2401x4_5
private theorem s2401x2_5 : Sum (candidate 2401) 385 465 (-5277) := join (a:=385) (n:=192) (m:=273) (z:=(-1770)) (w:=(-3507)) s2401x2_3 s2401x3_5
private theorem s2401x0_5 : Sum (candidate 2401) 1 849 (-7873) := join (a:=1) (n:=384) (m:=465) (z:=(-2596)) (w:=(-5277)) s2401x0_2 s2401x2_5
private theorem p2401x0_1 : Sum (page 2401) 0 32 383679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2401x1_2 : Sum (page 2401) 32 32 (-309210) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2401x2_3 : Sum (page 2401) 64 32 (-395090) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2401x1_3 : Sum (page 2401) 32 64 (-704300) := join (a:=32) (n:=32) (m:=32) (z:=(-309210)) (w:=(-395090)) p2401x1_2 p2401x2_3
private theorem p2401x0_3 : Sum (page 2401) 0 96 (-320621) := join (a:=0) (n:=32) (m:=64) (z:=383679) (w:=(-704300)) p2401x0_1 p2401x1_3
private theorem p2401x3_4 : Sum (page 2401) 96 32 280181 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2401x4_5 : Sum (page 2401) 128 32 41634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2401x3_5 : Sum (page 2401) 96 64 321815 := join (a:=96) (n:=32) (m:=32) (z:=280181) (w:=41634) p2401x3_4 p2401x4_5
private theorem p2401x5_6 : Sum (page 2401) 160 32 13488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2401x6_7 : Sum (page 2401) 192 32 (-182472) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2401x5_7 : Sum (page 2401) 160 64 (-168984) := join (a:=160) (n:=32) (m:=32) (z:=13488) (w:=(-182472)) p2401x5_6 p2401x6_7
private theorem p2401x3_7 : Sum (page 2401) 96 128 152831 := join (a:=96) (n:=64) (m:=64) (z:=321815) (w:=(-168984)) p2401x3_5 p2401x5_7
private theorem p2401x0_7 : Sum (page 2401) 0 224 (-167790) := join (a:=0) (n:=96) (m:=128) (z:=(-320621)) (w:=152831) p2401x0_3 p2401x3_7
private theorem p2401x7_8 : Sum (page 2401) 224 32 201404 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2401x8_9 : Sum (page 2401) 256 32 163447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2401x7_9 : Sum (page 2401) 224 64 364851 := join (a:=224) (n:=32) (m:=32) (z:=201404) (w:=163447) p2401x7_8 p2401x8_9
private theorem p2401x9_10 : Sum (page 2401) 288 32 (-290141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2401x10_11 : Sum (page 2401) 320 32 (-93649) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2401x9_11 : Sum (page 2401) 288 64 (-383790) := join (a:=288) (n:=32) (m:=32) (z:=(-290141)) (w:=(-93649)) p2401x9_10 p2401x10_11
private theorem p2401x7_11 : Sum (page 2401) 224 128 (-18939) := join (a:=224) (n:=64) (m:=64) (z:=364851) (w:=(-383790)) p2401x7_9 p2401x9_11
private theorem p2401x11_12 : Sum (page 2401) 352 32 174295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2401x12_13 : Sum (page 2401) 384 32 133262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2401x11_13 : Sum (page 2401) 352 64 307557 := join (a:=352) (n:=32) (m:=32) (z:=174295) (w:=133262) p2401x11_12 p2401x12_13
private theorem p2401x13_14 : Sum (page 2401) 416 32 (-4146) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2401x14_15 : Sum (page 2401) 448 31 (-107959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2401x13_15 : Sum (page 2401) 416 63 (-112105) := join (a:=416) (n:=32) (m:=31) (z:=(-4146)) (w:=(-107959)) p2401x13_14 p2401x14_15
private theorem p2401x11_15 : Sum (page 2401) 352 127 195452 := join (a:=352) (n:=64) (m:=63) (z:=307557) (w:=(-112105)) p2401x11_13 p2401x13_15
private theorem p2401x7_15 : Sum (page 2401) 224 255 176513 := join (a:=224) (n:=128) (m:=127) (z:=(-18939)) (w:=195452) p2401x7_11 p2401x11_15
private theorem p2401x0_15 : Sum (page 2401) 0 479 8723 := join (a:=0) (n:=224) (m:=255) (z:=(-167790)) (w:=176513) p2401x0_7 p2401x7_15
private theorem r2401 : Mixed 2401 2402 := rect_one (certify (K:=849) (blocks:=479) (s:=(-7873)) (t:=8723) (by decide +kernel) s2401x0_5 p2401x0_15 (by decide +kernel))
private theorem g2401 : Mixed 2402 2411 := from_sparse (skip_interval (n:=9) (w:=0x2018203a02028103602) (by decide +kernel))
private theorem s2411x0_1 : Sum (candidate 2411) 1 192 1331 := checked (by decide +kernel)
private theorem s2411x1_2 : Sum (candidate 2411) 193 192 (-3746) := checked (by decide +kernel)
private theorem s2411x0_2 : Sum (candidate 2411) 1 384 (-2415) := join (a:=1) (n:=192) (m:=192) (z:=1331) (w:=(-3746)) s2411x0_1 s2411x1_2
private theorem s2411x2_3 : Sum (candidate 2411) 385 192 (-1955) := checked (by decide +kernel)
private theorem s2411x3_4 : Sum (candidate 2411) 577 192 1629 := checked (by decide +kernel)
private theorem s2411x4_5 : Sum (candidate 2411) 769 79 (-5303) := checked (by decide +kernel)
private theorem s2411x3_5 : Sum (candidate 2411) 577 271 (-3674) := join (a:=577) (n:=192) (m:=79) (z:=1629) (w:=(-5303)) s2411x3_4 s2411x4_5
private theorem s2411x2_5 : Sum (candidate 2411) 385 463 (-5629) := join (a:=385) (n:=192) (m:=271) (z:=(-1955)) (w:=(-3674)) s2411x2_3 s2411x3_5
private theorem s2411x0_5 : Sum (candidate 2411) 1 847 (-8044) := join (a:=1) (n:=384) (m:=463) (z:=(-2415)) (w:=(-5629)) s2411x0_2 s2411x2_5
private theorem p2411x0_1 : Sum (page 2411) 0 32 382037 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2411x1_2 : Sum (page 2411) 32 32 (-307855) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2411x2_3 : Sum (page 2411) 64 32 (-393424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2411x1_3 : Sum (page 2411) 32 64 (-701279) := join (a:=32) (n:=32) (m:=32) (z:=(-307855)) (w:=(-393424)) p2411x1_2 p2411x2_3
private theorem p2411x0_3 : Sum (page 2411) 0 96 (-319242) := join (a:=0) (n:=32) (m:=64) (z:=382037) (w:=(-701279)) p2411x0_1 p2411x1_3
private theorem p2411x3_4 : Sum (page 2411) 96 32 279071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2411x4_5 : Sum (page 2411) 128 32 41478 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2411x3_5 : Sum (page 2411) 96 64 320549 := join (a:=96) (n:=32) (m:=32) (z:=279071) (w:=41478) p2411x3_4 p2411x4_5
private theorem p2411x5_6 : Sum (page 2411) 160 32 13392 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2411x6_7 : Sum (page 2411) 192 32 (-181752) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2411x5_7 : Sum (page 2411) 160 64 (-168360) := join (a:=160) (n:=32) (m:=32) (z:=13392) (w:=(-181752)) p2411x5_6 p2411x6_7
private theorem p2411x3_7 : Sum (page 2411) 96 128 152189 := join (a:=96) (n:=64) (m:=64) (z:=320549) (w:=(-168360)) p2411x3_5 p2411x5_7
private theorem p2411x0_7 : Sum (page 2411) 0 224 (-167053) := join (a:=0) (n:=96) (m:=128) (z:=(-319242)) (w:=152189) p2411x0_3 p2411x3_7
private theorem p2411x7_8 : Sum (page 2411) 224 32 200569 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2411x8_9 : Sum (page 2411) 256 32 162767 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2411x7_9 : Sum (page 2411) 224 64 363336 := join (a:=224) (n:=32) (m:=32) (z:=200569) (w:=162767) p2411x7_8 p2411x8_9
private theorem p2411x9_10 : Sum (page 2411) 288 32 (-288970) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2411x10_11 : Sum (page 2411) 320 32 (-93269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2411x9_11 : Sum (page 2411) 288 64 (-382239) := join (a:=288) (n:=32) (m:=32) (z:=(-288970)) (w:=(-93269)) p2411x9_10 p2411x10_11
private theorem p2411x7_11 : Sum (page 2411) 224 128 (-18903) := join (a:=224) (n:=64) (m:=64) (z:=363336) (w:=(-382239)) p2411x7_9 p2411x9_11
private theorem p2411x11_12 : Sum (page 2411) 352 32 173712 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2411x12_13 : Sum (page 2411) 384 32 132829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2411x11_13 : Sum (page 2411) 352 64 306541 := join (a:=352) (n:=32) (m:=32) (z:=173712) (w:=132829) p2411x11_12 p2411x12_13
private theorem p2411x13_14 : Sum (page 2411) 416 32 (-4128) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2411x14_15 : Sum (page 2411) 448 30 (-105024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2411x13_15 : Sum (page 2411) 416 62 (-109152) := join (a:=416) (n:=32) (m:=30) (z:=(-4128)) (w:=(-105024)) p2411x13_14 p2411x14_15
private theorem p2411x11_15 : Sum (page 2411) 352 126 197389 := join (a:=352) (n:=64) (m:=62) (z:=306541) (w:=(-109152)) p2411x11_13 p2411x13_15
private theorem p2411x7_15 : Sum (page 2411) 224 254 178486 := join (a:=224) (n:=128) (m:=126) (z:=(-18903)) (w:=197389) p2411x7_11 p2411x11_15
private theorem p2411x0_15 : Sum (page 2411) 0 478 11433 := join (a:=0) (n:=224) (m:=254) (z:=(-167053)) (w:=178486) p2411x0_7 p2411x7_15
private theorem r2411 : Mixed 2411 2412 := rect_one (certify (K:=847) (blocks:=478) (s:=(-8044)) (t:=11433) (by decide +kernel) s2411x0_5 p2411x0_15 (by decide +kernel))
private theorem g2411 : Mixed 2412 2417 := from_sparse (skip_interval (n:=5) (w:=0x10018082604) (by decide +kernel))
private theorem s2417x0_1 : Sum (candidate 2417) 1 192 918 := checked (by decide +kernel)
private theorem s2417x1_2 : Sum (candidate 2417) 193 192 (-3046) := checked (by decide +kernel)
private theorem s2417x0_2 : Sum (candidate 2417) 1 384 (-2128) := join (a:=1) (n:=192) (m:=192) (z:=918) (w:=(-3046)) s2417x0_1 s2417x1_2
private theorem s2417x2_3 : Sum (candidate 2417) 385 192 (-2062) := checked (by decide +kernel)
private theorem s2417x3_4 : Sum (candidate 2417) 577 192 1199 := checked (by decide +kernel)
private theorem s2417x4_5 : Sum (candidate 2417) 769 79 (-5117) := checked (by decide +kernel)
private theorem s2417x3_5 : Sum (candidate 2417) 577 271 (-3918) := join (a:=577) (n:=192) (m:=79) (z:=1199) (w:=(-5117)) s2417x3_4 s2417x4_5
private theorem s2417x2_5 : Sum (candidate 2417) 385 463 (-5980) := join (a:=385) (n:=192) (m:=271) (z:=(-2062)) (w:=(-3918)) s2417x2_3 s2417x3_5
private theorem s2417x0_5 : Sum (candidate 2417) 1 847 (-8108) := join (a:=1) (n:=384) (m:=463) (z:=(-2128)) (w:=(-5980)) s2417x0_2 s2417x2_5
private theorem p2417x0_1 : Sum (page 2417) 0 32 381147 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2417x1_2 : Sum (page 2417) 32 32 (-307189) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2417x2_3 : Sum (page 2417) 64 32 (-392422) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2417x1_3 : Sum (page 2417) 32 64 (-699611) := join (a:=32) (n:=32) (m:=32) (z:=(-307189)) (w:=(-392422)) p2417x1_2 p2417x2_3
private theorem p2417x0_3 : Sum (page 2417) 0 96 (-318464) := join (a:=0) (n:=32) (m:=64) (z:=381147) (w:=(-699611)) p2417x0_1 p2417x1_3
private theorem p2417x3_4 : Sum (page 2417) 96 32 278367 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2417x4_5 : Sum (page 2417) 128 32 41362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2417x3_5 : Sum (page 2417) 96 64 319729 := join (a:=96) (n:=32) (m:=32) (z:=278367) (w:=41362) p2417x3_4 p2417x4_5
private theorem p2417x5_6 : Sum (page 2417) 160 32 13421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2417x6_7 : Sum (page 2417) 192 32 (-181245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2417x5_7 : Sum (page 2417) 160 64 (-167824) := join (a:=160) (n:=32) (m:=32) (z:=13421) (w:=(-181245)) p2417x5_6 p2417x6_7
private theorem p2417x3_7 : Sum (page 2417) 96 128 151905 := join (a:=96) (n:=64) (m:=64) (z:=319729) (w:=(-167824)) p2417x3_5 p2417x5_7
private theorem p2417x0_7 : Sum (page 2417) 0 224 (-166559) := join (a:=0) (n:=96) (m:=128) (z:=(-318464)) (w:=151905) p2417x0_3 p2417x3_7
private theorem p2417x7_8 : Sum (page 2417) 224 32 200135 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2417x8_9 : Sum (page 2417) 256 32 162411 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2417x7_9 : Sum (page 2417) 224 64 362546 := join (a:=224) (n:=32) (m:=32) (z:=200135) (w:=162411) p2417x7_8 p2417x8_9
private theorem p2417x9_10 : Sum (page 2417) 288 32 (-288248) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2417x10_11 : Sum (page 2417) 320 32 (-92981) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2417x9_11 : Sum (page 2417) 288 64 (-381229) := join (a:=288) (n:=32) (m:=32) (z:=(-288248)) (w:=(-92981)) p2417x9_10 p2417x10_11
private theorem p2417x7_11 : Sum (page 2417) 224 128 (-18683) := join (a:=224) (n:=64) (m:=64) (z:=362546) (w:=(-381229)) p2417x7_9 p2417x9_11
private theorem p2417x11_12 : Sum (page 2417) 352 32 173266 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2417x12_13 : Sum (page 2417) 384 32 132369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2417x11_13 : Sum (page 2417) 352 64 305635 := join (a:=352) (n:=32) (m:=32) (z:=173266) (w:=132369) p2417x11_12 p2417x12_13
private theorem p2417x13_14 : Sum (page 2417) 416 32 (-4131) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2417x14_15 : Sum (page 2417) 448 29 (-96295) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2417x13_15 : Sum (page 2417) 416 61 (-100426) := join (a:=416) (n:=32) (m:=29) (z:=(-4131)) (w:=(-96295)) p2417x13_14 p2417x14_15
private theorem p2417x11_15 : Sum (page 2417) 352 125 205209 := join (a:=352) (n:=64) (m:=61) (z:=305635) (w:=(-100426)) p2417x11_13 p2417x13_15
private theorem p2417x7_15 : Sum (page 2417) 224 253 186526 := join (a:=224) (n:=128) (m:=125) (z:=(-18683)) (w:=205209) p2417x7_11 p2417x11_15
private theorem p2417x0_15 : Sum (page 2417) 0 477 19967 := join (a:=0) (n:=224) (m:=253) (z:=(-166559)) (w:=186526) p2417x0_7 p2417x7_15
private theorem r2417 : Mixed 2417 2418 := rect_one (certify (K:=847) (blocks:=477) (s:=(-8108)) (t:=19967) (by decide +kernel) s2417x0_5 p2417x0_15 (by decide +kernel))
private theorem g2417 : Mixed 2418 2423 := from_sparse (skip_interval (n:=5) (w:=0x2048105202) (by decide +kernel))
private theorem s2423x0_1 : Sum (candidate 2423) 1 192 1001 := checked (by decide +kernel)
private theorem s2423x1_2 : Sum (candidate 2423) 193 192 (-2546) := checked (by decide +kernel)
private theorem s2423x0_2 : Sum (candidate 2423) 1 384 (-1545) := join (a:=1) (n:=192) (m:=192) (z:=1001) (w:=(-2546)) s2423x0_1 s2423x1_2
private theorem s2423x2_3 : Sum (candidate 2423) 385 192 (-2446) := checked (by decide +kernel)
private theorem s2423x3_4 : Sum (candidate 2423) 577 192 734 := checked (by decide +kernel)
private theorem s2423x4_5 : Sum (candidate 2423) 769 76 (-4953) := checked (by decide +kernel)
private theorem s2423x3_5 : Sum (candidate 2423) 577 268 (-4219) := join (a:=577) (n:=192) (m:=76) (z:=734) (w:=(-4953)) s2423x3_4 s2423x4_5
private theorem s2423x2_5 : Sum (candidate 2423) 385 460 (-6665) := join (a:=385) (n:=192) (m:=268) (z:=(-2446)) (w:=(-4219)) s2423x2_3 s2423x3_5
private theorem s2423x0_5 : Sum (candidate 2423) 1 844 (-8210) := join (a:=1) (n:=384) (m:=460) (z:=(-1545)) (w:=(-6665)) s2423x0_2 s2423x2_5
private theorem p2423x0_1 : Sum (page 2423) 0 32 380165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2423x1_2 : Sum (page 2423) 32 32 (-306317) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2423x2_3 : Sum (page 2423) 64 32 (-391460) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2423x1_3 : Sum (page 2423) 32 64 (-697777) := join (a:=32) (n:=32) (m:=32) (z:=(-306317)) (w:=(-391460)) p2423x1_2 p2423x2_3
private theorem p2423x0_3 : Sum (page 2423) 0 96 (-317612) := join (a:=0) (n:=32) (m:=64) (z:=380165) (w:=(-697777)) p2423x0_1 p2423x1_3
private theorem p2423x3_4 : Sum (page 2423) 96 32 277649 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2423x4_5 : Sum (page 2423) 128 32 41261 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2423x3_5 : Sum (page 2423) 96 64 318910 := join (a:=96) (n:=32) (m:=32) (z:=277649) (w:=41261) p2423x3_4 p2423x4_5
private theorem p2423x5_6 : Sum (page 2423) 160 32 13424 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2423x6_7 : Sum (page 2423) 192 32 (-180855) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2423x5_7 : Sum (page 2423) 160 64 (-167431) := join (a:=160) (n:=32) (m:=32) (z:=13424) (w:=(-180855)) p2423x5_6 p2423x6_7
private theorem p2423x3_7 : Sum (page 2423) 96 128 151479 := join (a:=96) (n:=64) (m:=64) (z:=318910) (w:=(-167431)) p2423x3_5 p2423x5_7
private theorem p2423x0_7 : Sum (page 2423) 0 224 (-166133) := join (a:=0) (n:=96) (m:=128) (z:=(-317612)) (w:=151479) p2423x0_3 p2423x3_7
private theorem p2423x7_8 : Sum (page 2423) 224 32 199587 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2423x8_9 : Sum (page 2423) 256 32 162008 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2423x7_9 : Sum (page 2423) 224 64 361595 := join (a:=224) (n:=32) (m:=32) (z:=199587) (w:=162008) p2423x7_8 p2423x8_9
private theorem p2423x9_10 : Sum (page 2423) 288 32 (-287512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2423x10_11 : Sum (page 2423) 320 32 (-92690) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2423x9_11 : Sum (page 2423) 288 64 (-380202) := join (a:=288) (n:=32) (m:=32) (z:=(-287512)) (w:=(-92690)) p2423x9_10 p2423x10_11
private theorem p2423x7_11 : Sum (page 2423) 224 128 (-18607) := join (a:=224) (n:=64) (m:=64) (z:=361595) (w:=(-380202)) p2423x7_9 p2423x9_11
private theorem p2423x11_12 : Sum (page 2423) 352 32 172769 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2423x12_13 : Sum (page 2423) 384 32 132127 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2423x11_13 : Sum (page 2423) 352 64 304896 := join (a:=352) (n:=32) (m:=32) (z:=172769) (w:=132127) p2423x11_12 p2423x12_13
private theorem p2423x13_14 : Sum (page 2423) 416 32 (-4097) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2423x14_15 : Sum (page 2423) 448 29 (-96032) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2423x13_15 : Sum (page 2423) 416 61 (-100129) := join (a:=416) (n:=32) (m:=29) (z:=(-4097)) (w:=(-96032)) p2423x13_14 p2423x14_15
private theorem p2423x11_15 : Sum (page 2423) 352 125 204767 := join (a:=352) (n:=64) (m:=61) (z:=304896) (w:=(-100129)) p2423x11_13 p2423x13_15
private theorem p2423x7_15 : Sum (page 2423) 224 253 186160 := join (a:=224) (n:=128) (m:=125) (z:=(-18607)) (w:=204767) p2423x7_11 p2423x11_15
private theorem p2423x0_15 : Sum (page 2423) 0 477 20027 := join (a:=0) (n:=224) (m:=253) (z:=(-166133)) (w:=186160) p2423x0_7 p2423x7_15
private theorem r2423 : Mixed 2423 2424 := rect_one (certify (K:=844) (blocks:=477) (s:=(-8210)) (t:=20027) (by decide +kernel) s2423x0_5 p2423x0_15 (by decide +kernel))
private theorem g2423 : Mixed 2424 2437 := from_sparse (skip_interval (n:=13) (w:=0x4028080613058080e04018083208) (by decide +kernel))
private theorem s2437x0_1 : Sum (candidate 2437) 1 192 779 := checked (by decide +kernel)
private theorem s2437x1_2 : Sum (candidate 2437) 193 192 (-1378) := checked (by decide +kernel)
private theorem s2437x0_2 : Sum (candidate 2437) 1 384 (-599) := join (a:=1) (n:=192) (m:=192) (z:=779) (w:=(-1378)) s2437x0_1 s2437x1_2
private theorem s2437x2_3 : Sum (candidate 2437) 385 192 (-2842) := checked (by decide +kernel)
private theorem s2437x3_4 : Sum (candidate 2437) 577 192 75 := checked (by decide +kernel)
private theorem s2437x4_5 : Sum (candidate 2437) 769 75 (-4669) := checked (by decide +kernel)
private theorem s2437x3_5 : Sum (candidate 2437) 577 267 (-4594) := join (a:=577) (n:=192) (m:=75) (z:=75) (w:=(-4669)) s2437x3_4 s2437x4_5
private theorem s2437x2_5 : Sum (candidate 2437) 385 459 (-7436) := join (a:=385) (n:=192) (m:=267) (z:=(-2842)) (w:=(-4594)) s2437x2_3 s2437x3_5
private theorem s2437x0_5 : Sum (candidate 2437) 1 843 (-8035) := join (a:=1) (n:=384) (m:=459) (z:=(-599)) (w:=(-7436)) s2437x0_2 s2437x2_5
private theorem p2437x0_1 : Sum (page 2437) 0 32 378003 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2437x1_2 : Sum (page 2437) 32 32 (-304561) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2437x2_3 : Sum (page 2437) 64 32 (-389269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2437x1_3 : Sum (page 2437) 32 64 (-693830) := join (a:=32) (n:=32) (m:=32) (z:=(-304561)) (w:=(-389269)) p2437x1_2 p2437x2_3
private theorem p2437x0_3 : Sum (page 2437) 0 96 (-315827) := join (a:=0) (n:=32) (m:=64) (z:=378003) (w:=(-693830)) p2437x0_1 p2437x1_3
private theorem p2437x3_4 : Sum (page 2437) 96 32 276058 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2437x4_5 : Sum (page 2437) 128 32 41010 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2437x3_5 : Sum (page 2437) 96 64 317068 := join (a:=96) (n:=32) (m:=32) (z:=276058) (w:=41010) p2437x3_4 p2437x4_5
private theorem p2437x5_6 : Sum (page 2437) 160 32 13304 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2437x6_7 : Sum (page 2437) 192 32 (-179778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2437x5_7 : Sum (page 2437) 160 64 (-166474) := join (a:=160) (n:=32) (m:=32) (z:=13304) (w:=(-179778)) p2437x5_6 p2437x6_7
private theorem p2437x3_7 : Sum (page 2437) 96 128 150594 := join (a:=96) (n:=64) (m:=64) (z:=317068) (w:=(-166474)) p2437x3_5 p2437x5_7
private theorem p2437x0_7 : Sum (page 2437) 0 224 (-165233) := join (a:=0) (n:=96) (m:=128) (z:=(-315827)) (w:=150594) p2437x0_3 p2437x3_7
private theorem p2437x7_8 : Sum (page 2437) 224 32 198504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2437x8_9 : Sum (page 2437) 256 32 160995 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2437x7_9 : Sum (page 2437) 224 64 359499 := join (a:=224) (n:=32) (m:=32) (z:=198504) (w:=160995) p2437x7_8 p2437x8_9
private theorem p2437x9_10 : Sum (page 2437) 288 32 (-285829) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2437x10_11 : Sum (page 2437) 320 32 (-92168) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2437x9_11 : Sum (page 2437) 288 64 (-377997) := join (a:=288) (n:=32) (m:=32) (z:=(-285829)) (w:=(-92168)) p2437x9_10 p2437x10_11
private theorem p2437x7_11 : Sum (page 2437) 224 128 (-18498) := join (a:=224) (n:=64) (m:=64) (z:=359499) (w:=(-377997)) p2437x7_9 p2437x9_11
private theorem p2437x11_12 : Sum (page 2437) 352 32 171824 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2437x12_13 : Sum (page 2437) 384 32 131326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2437x11_13 : Sum (page 2437) 352 64 303150 := join (a:=352) (n:=32) (m:=32) (z:=171824) (w:=131326) p2437x11_12 p2437x12_13
private theorem p2437x13_14 : Sum (page 2437) 416 32 (-4096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2437x14_15 : Sum (page 2437) 448 27 (-61765) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2437x13_15 : Sum (page 2437) 416 59 (-65861) := join (a:=416) (n:=32) (m:=27) (z:=(-4096)) (w:=(-61765)) p2437x13_14 p2437x14_15
private theorem p2437x11_15 : Sum (page 2437) 352 123 237289 := join (a:=352) (n:=64) (m:=59) (z:=303150) (w:=(-65861)) p2437x11_13 p2437x13_15
private theorem p2437x7_15 : Sum (page 2437) 224 251 218791 := join (a:=224) (n:=128) (m:=123) (z:=(-18498)) (w:=237289) p2437x7_11 p2437x11_15
private theorem p2437x0_15 : Sum (page 2437) 0 475 53558 := join (a:=0) (n:=224) (m:=251) (z:=(-165233)) (w:=218791) p2437x0_7 p2437x7_15
private theorem r2437 : Mixed 2437 2438 := rect_one (certify (K:=843) (blocks:=475) (s:=(-8035)) (t:=53558) (by decide +kernel) s2437x0_5 p2437x0_15 (by decide +kernel))
private theorem g2437 : Mixed 2438 2441 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s2441x0_1 : Sum (candidate 2441) 1 192 308 := checked (by decide +kernel)
private theorem s2441x1_2 : Sum (candidate 2441) 193 192 (-692) := checked (by decide +kernel)
private theorem s2441x0_2 : Sum (candidate 2441) 1 384 (-384) := join (a:=1) (n:=192) (m:=192) (z:=308) (w:=(-692)) s2441x0_1 s2441x1_2
private theorem s2441x2_3 : Sum (candidate 2441) 385 192 (-3068) := checked (by decide +kernel)
private theorem s2441x3_4 : Sum (candidate 2441) 577 192 (-216) := checked (by decide +kernel)
private theorem s2441x4_5 : Sum (candidate 2441) 769 74 (-4398) := checked (by decide +kernel)
private theorem s2441x3_5 : Sum (candidate 2441) 577 266 (-4614) := join (a:=577) (n:=192) (m:=74) (z:=(-216)) (w:=(-4398)) s2441x3_4 s2441x4_5
private theorem s2441x2_5 : Sum (candidate 2441) 385 458 (-7682) := join (a:=385) (n:=192) (m:=266) (z:=(-3068)) (w:=(-4614)) s2441x2_3 s2441x3_5
private theorem s2441x0_5 : Sum (candidate 2441) 1 842 (-8066) := join (a:=1) (n:=384) (m:=458) (z:=(-384)) (w:=(-7682)) s2441x0_2 s2441x2_5
private theorem p2441x0_1 : Sum (page 2441) 0 32 377350 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2441x1_2 : Sum (page 2441) 32 32 (-304067) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2441x2_3 : Sum (page 2441) 64 32 (-388592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2441x1_3 : Sum (page 2441) 32 64 (-692659) := join (a:=32) (n:=32) (m:=32) (z:=(-304067)) (w:=(-388592)) p2441x1_2 p2441x2_3
private theorem p2441x0_3 : Sum (page 2441) 0 96 (-315309) := join (a:=0) (n:=32) (m:=64) (z:=377350) (w:=(-692659)) p2441x0_1 p2441x1_3
private theorem p2441x3_4 : Sum (page 2441) 96 32 275567 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2441x4_5 : Sum (page 2441) 128 32 40979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2441x3_5 : Sum (page 2441) 96 64 316546 := join (a:=96) (n:=32) (m:=32) (z:=275567) (w:=40979) p2441x3_4 p2441x4_5
private theorem p2441x5_6 : Sum (page 2441) 160 32 13290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2441x6_7 : Sum (page 2441) 192 32 (-179494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2441x5_7 : Sum (page 2441) 160 64 (-166204) := join (a:=160) (n:=32) (m:=32) (z:=13290) (w:=(-179494)) p2441x5_6 p2441x6_7
private theorem p2441x3_7 : Sum (page 2441) 96 128 150342 := join (a:=96) (n:=64) (m:=64) (z:=316546) (w:=(-166204)) p2441x3_5 p2441x5_7
private theorem p2441x0_7 : Sum (page 2441) 0 224 (-164967) := join (a:=0) (n:=96) (m:=128) (z:=(-315309)) (w:=150342) p2441x0_3 p2441x3_7
private theorem p2441x7_8 : Sum (page 2441) 224 32 198145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2441x8_9 : Sum (page 2441) 256 32 160755 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2441x7_9 : Sum (page 2441) 224 64 358900 := join (a:=224) (n:=32) (m:=32) (z:=198145) (w:=160755) p2441x7_8 p2441x8_9
private theorem p2441x9_10 : Sum (page 2441) 288 32 (-285381) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2441x10_11 : Sum (page 2441) 320 32 (-92049) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2441x9_11 : Sum (page 2441) 288 64 (-377430) := join (a:=288) (n:=32) (m:=32) (z:=(-285381)) (w:=(-92049)) p2441x9_10 p2441x10_11
private theorem p2441x7_11 : Sum (page 2441) 224 128 (-18530) := join (a:=224) (n:=64) (m:=64) (z:=358900) (w:=(-377430)) p2441x7_9 p2441x9_11
private theorem p2441x11_12 : Sum (page 2441) 352 32 171550 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2441x12_13 : Sum (page 2441) 384 32 131204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2441x11_13 : Sum (page 2441) 352 64 302754 := join (a:=352) (n:=32) (m:=32) (z:=171550) (w:=131204) p2441x11_12 p2441x12_13
private theorem p2441x13_14 : Sum (page 2441) 416 32 (-4104) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2441x14_15 : Sum (page 2441) 448 27 (-61618) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2441x13_15 : Sum (page 2441) 416 59 (-65722) := join (a:=416) (n:=32) (m:=27) (z:=(-4104)) (w:=(-61618)) p2441x13_14 p2441x14_15
private theorem p2441x11_15 : Sum (page 2441) 352 123 237032 := join (a:=352) (n:=64) (m:=59) (z:=302754) (w:=(-65722)) p2441x11_13 p2441x13_15
private theorem p2441x7_15 : Sum (page 2441) 224 251 218502 := join (a:=224) (n:=128) (m:=123) (z:=(-18530)) (w:=237032) p2441x7_11 p2441x11_15
private theorem p2441x0_15 : Sum (page 2441) 0 475 53535 := join (a:=0) (n:=224) (m:=251) (z:=(-164967)) (w:=218502) p2441x0_7 p2441x7_15
private theorem r2441 : Mixed 2441 2442 := rect_one (certify (K:=842) (blocks:=475) (s:=(-8066)) (t:=53535) (by decide +kernel) s2441x0_5 p2441x0_15 (by decide +kernel))
private theorem g2441 : Mixed 2442 2447 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s2447x0_1 : Sum (candidate 2447) 1 192 176 := checked (by decide +kernel)
private theorem s2447x1_2 : Sum (candidate 2447) 193 192 (-55) := checked (by decide +kernel)
private theorem s2447x0_2 : Sum (candidate 2447) 1 384 121 := join (a:=1) (n:=192) (m:=192) (z:=176) (w:=(-55)) s2447x0_1 s2447x1_2
private theorem s2447x2_3 : Sum (candidate 2447) 385 192 (-3007) := checked (by decide +kernel)
private theorem s2447x3_4 : Sum (candidate 2447) 577 192 (-645) := checked (by decide +kernel)
private theorem s2447x4_5 : Sum (candidate 2447) 769 73 (-4095) := checked (by decide +kernel)
private theorem s2447x3_5 : Sum (candidate 2447) 577 265 (-4740) := join (a:=577) (n:=192) (m:=73) (z:=(-645)) (w:=(-4095)) s2447x3_4 s2447x4_5
private theorem s2447x2_5 : Sum (candidate 2447) 385 457 (-7747) := join (a:=385) (n:=192) (m:=265) (z:=(-3007)) (w:=(-4740)) s2447x2_3 s2447x3_5
private theorem s2447x0_5 : Sum (candidate 2447) 1 841 (-7626) := join (a:=1) (n:=384) (m:=457) (z:=121) (w:=(-7747)) s2447x0_2 s2447x2_5
private theorem p2447x0_1 : Sum (page 2447) 0 32 376492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2447x1_2 : Sum (page 2447) 32 32 (-303356) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2447x2_3 : Sum (page 2447) 64 32 (-387609) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2447x1_3 : Sum (page 2447) 32 64 (-690965) := join (a:=32) (n:=32) (m:=32) (z:=(-303356)) (w:=(-387609)) p2447x1_2 p2447x2_3
private theorem p2447x0_3 : Sum (page 2447) 0 96 (-314473) := join (a:=0) (n:=32) (m:=64) (z:=376492) (w:=(-690965)) p2447x0_1 p2447x1_3
private theorem p2447x3_4 : Sum (page 2447) 96 32 274911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2447x4_5 : Sum (page 2447) 128 32 40909 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2447x3_5 : Sum (page 2447) 96 64 315820 := join (a:=96) (n:=32) (m:=32) (z:=274911) (w:=40909) p2447x3_4 p2447x4_5
private theorem p2447x5_6 : Sum (page 2447) 160 32 13198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2447x6_7 : Sum (page 2447) 192 32 (-179171) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2447x5_7 : Sum (page 2447) 160 64 (-165973) := join (a:=160) (n:=32) (m:=32) (z:=13198) (w:=(-179171)) p2447x5_6 p2447x6_7
private theorem p2447x3_7 : Sum (page 2447) 96 128 149847 := join (a:=96) (n:=64) (m:=64) (z:=315820) (w:=(-165973)) p2447x3_5 p2447x5_7
private theorem p2447x0_7 : Sum (page 2447) 0 224 (-164626) := join (a:=0) (n:=96) (m:=128) (z:=(-314473)) (w:=149847) p2447x0_3 p2447x3_7
private theorem p2447x7_8 : Sum (page 2447) 224 32 197646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2447x8_9 : Sum (page 2447) 256 32 160410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2447x7_9 : Sum (page 2447) 224 64 358056 := join (a:=224) (n:=32) (m:=32) (z:=197646) (w:=160410) p2447x7_8 p2447x8_9
private theorem p2447x9_10 : Sum (page 2447) 288 32 (-284755) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2447x10_11 : Sum (page 2447) 320 32 (-91866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2447x9_11 : Sum (page 2447) 288 64 (-376621) := join (a:=288) (n:=32) (m:=32) (z:=(-284755)) (w:=(-91866)) p2447x9_10 p2447x10_11
private theorem p2447x7_11 : Sum (page 2447) 224 128 (-18565) := join (a:=224) (n:=64) (m:=64) (z:=358056) (w:=(-376621)) p2447x7_9 p2447x9_11
private theorem p2447x11_12 : Sum (page 2447) 352 32 171110 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2447x12_13 : Sum (page 2447) 384 32 130767 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2447x11_13 : Sum (page 2447) 352 64 301877 := join (a:=352) (n:=32) (m:=32) (z:=171110) (w:=130767) p2447x11_12 p2447x12_13
private theorem p2447x13_14 : Sum (page 2447) 416 32 (-4103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2447x14_15 : Sum (page 2447) 448 26 (-45563) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2447x13_15 : Sum (page 2447) 416 58 (-49666) := join (a:=416) (n:=32) (m:=26) (z:=(-4103)) (w:=(-45563)) p2447x13_14 p2447x14_15
private theorem p2447x11_15 : Sum (page 2447) 352 122 252211 := join (a:=352) (n:=64) (m:=58) (z:=301877) (w:=(-49666)) p2447x11_13 p2447x13_15
private theorem p2447x7_15 : Sum (page 2447) 224 250 233646 := join (a:=224) (n:=128) (m:=122) (z:=(-18565)) (w:=252211) p2447x7_11 p2447x11_15
private theorem p2447x0_15 : Sum (page 2447) 0 474 69020 := join (a:=0) (n:=224) (m:=250) (z:=(-164626)) (w:=233646) p2447x0_7 p2447x7_15
private theorem r2447 : Mixed 2447 2448 := rect_one (certify (K:=841) (blocks:=474) (s:=(-7626)) (t:=69020) (by decide +kernel) s2447x0_5 p2447x0_15 (by decide +kernel))
private theorem g2447 : Mixed 2448 2459 := from_sparse (skip_interval (n:=11) (w:=0x83608028081604018083e10) (by decide +kernel))
private theorem s2459x0_1 : Sum (candidate 2459) 1 192 (-218) := checked (by decide +kernel)
private theorem s2459x1_2 : Sum (candidate 2459) 193 192 1075 := checked (by decide +kernel)
private theorem s2459x0_2 : Sum (candidate 2459) 1 384 857 := join (a:=1) (n:=192) (m:=192) (z:=(-218)) (w:=1075) s2459x0_1 s2459x1_2
private theorem s2459x2_3 : Sum (candidate 2459) 385 192 (-3345) := checked (by decide +kernel)
private theorem s2459x3_4 : Sum (candidate 2459) 577 192 (-1645) := checked (by decide +kernel)
private theorem s2459x4_5 : Sum (candidate 2459) 769 71 (-3594) := checked (by decide +kernel)
private theorem s2459x3_5 : Sum (candidate 2459) 577 263 (-5239) := join (a:=577) (n:=192) (m:=71) (z:=(-1645)) (w:=(-3594)) s2459x3_4 s2459x4_5
private theorem s2459x2_5 : Sum (candidate 2459) 385 455 (-8584) := join (a:=385) (n:=192) (m:=263) (z:=(-3345)) (w:=(-5239)) s2459x2_3 s2459x3_5
private theorem s2459x0_5 : Sum (candidate 2459) 1 839 (-7727) := join (a:=1) (n:=384) (m:=455) (z:=857) (w:=(-8584)) s2459x0_2 s2459x2_5
private theorem p2459x0_1 : Sum (page 2459) 0 32 374576 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2459x1_2 : Sum (page 2459) 32 32 (-301887) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2459x2_3 : Sum (page 2459) 64 32 (-385686) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2459x1_3 : Sum (page 2459) 32 64 (-687573) := join (a:=32) (n:=32) (m:=32) (z:=(-301887)) (w:=(-385686)) p2459x1_2 p2459x2_3
private theorem p2459x0_3 : Sum (page 2459) 0 96 (-312997) := join (a:=0) (n:=32) (m:=64) (z:=374576) (w:=(-687573)) p2459x0_1 p2459x1_3
private theorem p2459x3_4 : Sum (page 2459) 96 32 273569 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2459x4_5 : Sum (page 2459) 128 32 40626 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2459x3_5 : Sum (page 2459) 96 64 314195 := join (a:=96) (n:=32) (m:=32) (z:=273569) (w:=40626) p2459x3_4 p2459x4_5
private theorem p2459x5_6 : Sum (page 2459) 160 32 13240 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2459x6_7 : Sum (page 2459) 192 32 (-178261) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2459x5_7 : Sum (page 2459) 160 64 (-165021) := join (a:=160) (n:=32) (m:=32) (z:=13240) (w:=(-178261)) p2459x5_6 p2459x6_7
private theorem p2459x3_7 : Sum (page 2459) 96 128 149174 := join (a:=96) (n:=64) (m:=64) (z:=314195) (w:=(-165021)) p2459x3_5 p2459x5_7
private theorem p2459x0_7 : Sum (page 2459) 0 224 (-163823) := join (a:=0) (n:=96) (m:=128) (z:=(-312997)) (w:=149174) p2459x0_3 p2459x3_7
private theorem p2459x7_8 : Sum (page 2459) 224 32 196671 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2459x8_9 : Sum (page 2459) 256 32 159599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2459x7_9 : Sum (page 2459) 224 64 356270 := join (a:=224) (n:=32) (m:=32) (z:=196671) (w:=159599) p2459x7_8 p2459x8_9
private theorem p2459x9_10 : Sum (page 2459) 288 32 (-283297) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2459x10_11 : Sum (page 2459) 320 32 (-91338) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2459x9_11 : Sum (page 2459) 288 64 (-374635) := join (a:=288) (n:=32) (m:=32) (z:=(-283297)) (w:=(-91338)) p2459x9_10 p2459x10_11
private theorem p2459x7_11 : Sum (page 2459) 224 128 (-18365) := join (a:=224) (n:=64) (m:=64) (z:=356270) (w:=(-374635)) p2459x7_9 p2459x9_11
private theorem p2459x11_12 : Sum (page 2459) 352 32 170278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2459x12_13 : Sum (page 2459) 384 32 130154 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2459x11_13 : Sum (page 2459) 352 64 300432 := join (a:=352) (n:=32) (m:=32) (z:=170278) (w:=130154) p2459x11_12 p2459x12_13
private theorem p2459x13_14 : Sum (page 2459) 416 32 (-3981) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2459x14_15 : Sum (page 2459) 448 25 (-85560) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2459x13_15 : Sum (page 2459) 416 57 (-89541) := join (a:=416) (n:=32) (m:=25) (z:=(-3981)) (w:=(-85560)) p2459x13_14 p2459x14_15
private theorem p2459x11_15 : Sum (page 2459) 352 121 210891 := join (a:=352) (n:=64) (m:=57) (z:=300432) (w:=(-89541)) p2459x11_13 p2459x13_15
private theorem p2459x7_15 : Sum (page 2459) 224 249 192526 := join (a:=224) (n:=128) (m:=121) (z:=(-18365)) (w:=210891) p2459x7_11 p2459x11_15
private theorem p2459x0_15 : Sum (page 2459) 0 473 28703 := join (a:=0) (n:=224) (m:=249) (z:=(-163823)) (w:=192526) p2459x0_7 p2459x7_15
private theorem r2459 : Mixed 2459 2460 := rect_one (certify (K:=839) (blocks:=473) (s:=(-7727)) (t:=28703) (by decide +kernel) s2459x0_5 p2459x0_15 (by decide +kernel))
private theorem g2459 : Mixed 2460 2467 := from_sparse (skip_interval (n:=7) (w:=0x80a20018082e04) (by decide +kernel))
private theorem s2467x0_1 : Sum (candidate 2467) 1 192 (-751) := checked (by decide +kernel)
private theorem s2467x1_2 : Sum (candidate 2467) 193 192 1602 := checked (by decide +kernel)
private theorem s2467x0_2 : Sum (candidate 2467) 1 384 851 := join (a:=1) (n:=192) (m:=192) (z:=(-751)) (w:=1602) s2467x0_1 s2467x1_2
private theorem s2467x2_3 : Sum (candidate 2467) 385 192 (-3185) := checked (by decide +kernel)
private theorem s2467x3_4 : Sum (candidate 2467) 577 192 (-2276) := checked (by decide +kernel)
private theorem s2467x4_5 : Sum (candidate 2467) 769 70 (-3130) := checked (by decide +kernel)
private theorem s2467x3_5 : Sum (candidate 2467) 577 262 (-5406) := join (a:=577) (n:=192) (m:=70) (z:=(-2276)) (w:=(-3130)) s2467x3_4 s2467x4_5
private theorem s2467x2_5 : Sum (candidate 2467) 385 454 (-8591) := join (a:=385) (n:=192) (m:=262) (z:=(-3185)) (w:=(-5406)) s2467x2_3 s2467x3_5
private theorem s2467x0_5 : Sum (candidate 2467) 1 838 (-7740) := join (a:=1) (n:=384) (m:=454) (z:=851) (w:=(-8591)) s2467x0_2 s2467x2_5
private theorem p2467x0_1 : Sum (page 2467) 0 32 373434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2467x1_2 : Sum (page 2467) 32 32 (-300934) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2467x2_3 : Sum (page 2467) 64 32 (-384460) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2467x1_3 : Sum (page 2467) 32 64 (-685394) := join (a:=32) (n:=32) (m:=32) (z:=(-300934)) (w:=(-384460)) p2467x1_2 p2467x2_3
private theorem p2467x0_3 : Sum (page 2467) 0 96 (-311960) := join (a:=0) (n:=32) (m:=64) (z:=373434) (w:=(-685394)) p2467x0_1 p2467x1_3
private theorem p2467x3_4 : Sum (page 2467) 96 32 272700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2467x4_5 : Sum (page 2467) 128 32 40495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2467x3_5 : Sum (page 2467) 96 64 313195 := join (a:=96) (n:=32) (m:=32) (z:=272700) (w:=40495) p2467x3_4 p2467x4_5
private theorem p2467x5_6 : Sum (page 2467) 160 32 13151 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2467x6_7 : Sum (page 2467) 192 32 (-177554) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2467x5_7 : Sum (page 2467) 160 64 (-164403) := join (a:=160) (n:=32) (m:=32) (z:=13151) (w:=(-177554)) p2467x5_6 p2467x6_7
private theorem p2467x3_7 : Sum (page 2467) 96 128 148792 := join (a:=96) (n:=64) (m:=64) (z:=313195) (w:=(-164403)) p2467x3_5 p2467x5_7
private theorem p2467x0_7 : Sum (page 2467) 0 224 (-163168) := join (a:=0) (n:=96) (m:=128) (z:=(-311960)) (w:=148792) p2467x0_3 p2467x3_7
private theorem p2467x7_8 : Sum (page 2467) 224 32 196026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2467x8_9 : Sum (page 2467) 256 32 159120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2467x7_9 : Sum (page 2467) 224 64 355146 := join (a:=224) (n:=32) (m:=32) (z:=196026) (w:=159120) p2467x7_8 p2467x8_9
private theorem p2467x9_10 : Sum (page 2467) 288 32 (-282387) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2467x10_11 : Sum (page 2467) 320 32 (-91089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2467x9_11 : Sum (page 2467) 288 64 (-373476) := join (a:=288) (n:=32) (m:=32) (z:=(-282387)) (w:=(-91089)) p2467x9_10 p2467x10_11
private theorem p2467x7_11 : Sum (page 2467) 224 128 (-18330) := join (a:=224) (n:=64) (m:=64) (z:=355146) (w:=(-373476)) p2467x7_9 p2467x9_11
private theorem p2467x11_12 : Sum (page 2467) 352 32 169758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2467x12_13 : Sum (page 2467) 384 32 129660 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2467x11_13 : Sum (page 2467) 352 64 299418 := join (a:=352) (n:=32) (m:=32) (z:=169758) (w:=129660) p2467x11_12 p2467x12_13
private theorem p2467x13_14 : Sum (page 2467) 416 32 (-4010) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2467x14_15 : Sum (page 2467) 448 24 (-101141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2467x13_15 : Sum (page 2467) 416 56 (-105151) := join (a:=416) (n:=32) (m:=24) (z:=(-4010)) (w:=(-101141)) p2467x13_14 p2467x14_15
private theorem p2467x11_15 : Sum (page 2467) 352 120 194267 := join (a:=352) (n:=64) (m:=56) (z:=299418) (w:=(-105151)) p2467x11_13 p2467x13_15
private theorem p2467x7_15 : Sum (page 2467) 224 248 175937 := join (a:=224) (n:=128) (m:=120) (z:=(-18330)) (w:=194267) p2467x7_11 p2467x11_15
private theorem p2467x0_15 : Sum (page 2467) 0 472 12769 := join (a:=0) (n:=224) (m:=248) (z:=(-163168)) (w:=175937) p2467x0_7 p2467x7_15
private theorem r2467 : Mixed 2467 2468 := rect_one (certify (K:=838) (blocks:=472) (s:=(-7740)) (t:=12769) (by decide +kernel) s2467x0_5 p2467x0_15 (by decide +kernel))
private theorem g2467 : Mixed 2468 2473 := from_sparse (skip_interval (n:=5) (w:=0x8038080604) (by decide +kernel))
private theorem s2473x0_1 : Sum (candidate 2473) 1 192 (-1255) := checked (by decide +kernel)
private theorem s2473x1_2 : Sum (candidate 2473) 193 192 2295 := checked (by decide +kernel)
private theorem s2473x0_2 : Sum (candidate 2473) 1 384 1040 := join (a:=1) (n:=192) (m:=192) (z:=(-1255)) (w:=2295) s2473x0_1 s2473x1_2
private theorem s2473x2_3 : Sum (candidate 2473) 385 192 (-3134) := checked (by decide +kernel)
private theorem s2473x3_4 : Sum (candidate 2473) 577 192 (-2800) := checked (by decide +kernel)
private theorem s2473x4_5 : Sum (candidate 2473) 769 68 (-2751) := checked (by decide +kernel)
private theorem s2473x3_5 : Sum (candidate 2473) 577 260 (-5551) := join (a:=577) (n:=192) (m:=68) (z:=(-2800)) (w:=(-2751)) s2473x3_4 s2473x4_5
private theorem s2473x2_5 : Sum (candidate 2473) 385 452 (-8685) := join (a:=385) (n:=192) (m:=260) (z:=(-3134)) (w:=(-5551)) s2473x2_3 s2473x3_5
private theorem s2473x0_5 : Sum (candidate 2473) 1 836 (-7645) := join (a:=1) (n:=384) (m:=452) (z:=1040) (w:=(-8685)) s2473x0_2 s2473x2_5
private theorem p2473x0_1 : Sum (page 2473) 0 32 372449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2473x1_2 : Sum (page 2473) 32 32 (-300210) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2473x2_3 : Sum (page 2473) 64 32 (-383482) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2473x1_3 : Sum (page 2473) 32 64 (-683692) := join (a:=32) (n:=32) (m:=32) (z:=(-300210)) (w:=(-383482)) p2473x1_2 p2473x2_3
private theorem p2473x0_3 : Sum (page 2473) 0 96 (-311243) := join (a:=0) (n:=32) (m:=64) (z:=372449) (w:=(-683692)) p2473x0_1 p2473x1_3
private theorem p2473x3_4 : Sum (page 2473) 96 32 272034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2473x4_5 : Sum (page 2473) 128 32 40428 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2473x3_5 : Sum (page 2473) 96 64 312462 := join (a:=96) (n:=32) (m:=32) (z:=272034) (w:=40428) p2473x3_4 p2473x4_5
private theorem p2473x5_6 : Sum (page 2473) 160 32 13116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2473x6_7 : Sum (page 2473) 192 32 (-177186) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2473x5_7 : Sum (page 2473) 160 64 (-164070) := join (a:=160) (n:=32) (m:=32) (z:=13116) (w:=(-177186)) p2473x5_6 p2473x6_7
private theorem p2473x3_7 : Sum (page 2473) 96 128 148392 := join (a:=96) (n:=64) (m:=64) (z:=312462) (w:=(-164070)) p2473x3_5 p2473x5_7
private theorem p2473x0_7 : Sum (page 2473) 0 224 (-162851) := join (a:=0) (n:=96) (m:=128) (z:=(-311243)) (w:=148392) p2473x0_3 p2473x3_7
private theorem p2473x7_8 : Sum (page 2473) 224 32 195596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2473x8_9 : Sum (page 2473) 256 32 158710 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2473x7_9 : Sum (page 2473) 224 64 354306 := join (a:=224) (n:=32) (m:=32) (z:=195596) (w:=158710) p2473x7_8 p2473x8_9
private theorem p2473x9_10 : Sum (page 2473) 288 32 (-281724) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2473x10_11 : Sum (page 2473) 320 32 (-90930) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2473x9_11 : Sum (page 2473) 288 64 (-372654) := join (a:=288) (n:=32) (m:=32) (z:=(-281724)) (w:=(-90930)) p2473x9_10 p2473x10_11
private theorem p2473x7_11 : Sum (page 2473) 224 128 (-18348) := join (a:=224) (n:=64) (m:=64) (z:=354306) (w:=(-372654)) p2473x7_9 p2473x9_11
private theorem p2473x11_12 : Sum (page 2473) 352 32 169264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2473x12_13 : Sum (page 2473) 384 32 129514 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2473x11_13 : Sum (page 2473) 352 64 298778 := join (a:=352) (n:=32) (m:=32) (z:=169264) (w:=129514) p2473x11_12 p2473x12_13
private theorem p2473x13_14 : Sum (page 2473) 416 32 (-3984) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2473x14_15 : Sum (page 2473) 448 24 (-100933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2473x13_15 : Sum (page 2473) 416 56 (-104917) := join (a:=416) (n:=32) (m:=24) (z:=(-3984)) (w:=(-100933)) p2473x13_14 p2473x14_15
private theorem p2473x11_15 : Sum (page 2473) 352 120 193861 := join (a:=352) (n:=64) (m:=56) (z:=298778) (w:=(-104917)) p2473x11_13 p2473x13_15
private theorem p2473x7_15 : Sum (page 2473) 224 248 175513 := join (a:=224) (n:=128) (m:=120) (z:=(-18348)) (w:=193861) p2473x7_11 p2473x11_15
private theorem p2473x0_15 : Sum (page 2473) 0 472 12662 := join (a:=0) (n:=224) (m:=248) (z:=(-162851)) (w:=175513) p2473x0_7 p2473x7_15
private theorem r2473 : Mixed 2473 2474 := rect_one (certify (K:=836) (blocks:=472) (s:=(-7645)) (t:=12662) (by decide +kernel) s2473x0_5 p2473x0_15 (by decide +kernel))
private theorem g2473 : Mixed 2474 2477 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s2477x0_1 : Sum (candidate 2477) 1 192 (-997) := checked (by decide +kernel)
private theorem s2477x1_2 : Sum (candidate 2477) 193 192 2214 := checked (by decide +kernel)
private theorem s2477x0_2 : Sum (candidate 2477) 1 384 1217 := join (a:=1) (n:=192) (m:=192) (z:=(-997)) (w:=2214) s2477x0_1 s2477x1_2
private theorem s2477x2_3 : Sum (candidate 2477) 385 192 (-3159) := checked (by decide +kernel)
private theorem s2477x3_4 : Sum (candidate 2477) 577 192 (-3077) := checked (by decide +kernel)
private theorem s2477x4_5 : Sum (candidate 2477) 769 69 (-2602) := checked (by decide +kernel)
private theorem s2477x3_5 : Sum (candidate 2477) 577 261 (-5679) := join (a:=577) (n:=192) (m:=69) (z:=(-3077)) (w:=(-2602)) s2477x3_4 s2477x4_5
private theorem s2477x2_5 : Sum (candidate 2477) 385 453 (-8838) := join (a:=385) (n:=192) (m:=261) (z:=(-3159)) (w:=(-5679)) s2477x2_3 s2477x3_5
private theorem s2477x0_5 : Sum (candidate 2477) 1 837 (-7621) := join (a:=1) (n:=384) (m:=453) (z:=1217) (w:=(-8838)) s2477x0_2 s2477x2_5
private theorem p2477x0_1 : Sum (page 2477) 0 32 371904 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2477x1_2 : Sum (page 2477) 32 32 (-299694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2477x2_3 : Sum (page 2477) 64 32 (-382945) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2477x1_3 : Sum (page 2477) 32 64 (-682639) := join (a:=32) (n:=32) (m:=32) (z:=(-299694)) (w:=(-382945)) p2477x1_2 p2477x2_3
private theorem p2477x0_3 : Sum (page 2477) 0 96 (-310735) := join (a:=0) (n:=32) (m:=64) (z:=371904) (w:=(-682639)) p2477x0_1 p2477x1_3
private theorem p2477x3_4 : Sum (page 2477) 96 32 271631 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2477x4_5 : Sum (page 2477) 128 32 40359 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2477x3_5 : Sum (page 2477) 96 64 311990 := join (a:=96) (n:=32) (m:=32) (z:=271631) (w:=40359) p2477x3_4 p2477x4_5
private theorem p2477x5_6 : Sum (page 2477) 160 32 13137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2477x6_7 : Sum (page 2477) 192 32 (-176927) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2477x5_7 : Sum (page 2477) 160 64 (-163790) := join (a:=160) (n:=32) (m:=32) (z:=13137) (w:=(-176927)) p2477x5_6 p2477x6_7
private theorem p2477x3_7 : Sum (page 2477) 96 128 148200 := join (a:=96) (n:=64) (m:=64) (z:=311990) (w:=(-163790)) p2477x3_5 p2477x5_7
private theorem p2477x0_7 : Sum (page 2477) 0 224 (-162535) := join (a:=0) (n:=96) (m:=128) (z:=(-310735)) (w:=148200) p2477x0_3 p2477x3_7
private theorem p2477x7_8 : Sum (page 2477) 224 32 195309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2477x8_9 : Sum (page 2477) 256 32 158421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2477x7_9 : Sum (page 2477) 224 64 353730 := join (a:=224) (n:=32) (m:=32) (z:=195309) (w:=158421) p2477x7_8 p2477x8_9
private theorem p2477x9_10 : Sum (page 2477) 288 32 (-281256) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2477x10_11 : Sum (page 2477) 320 32 (-90739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2477x9_11 : Sum (page 2477) 288 64 (-371995) := join (a:=288) (n:=32) (m:=32) (z:=(-281256)) (w:=(-90739)) p2477x9_10 p2477x10_11
private theorem p2477x7_11 : Sum (page 2477) 224 128 (-18265) := join (a:=224) (n:=64) (m:=64) (z:=353730) (w:=(-371995)) p2477x7_9 p2477x9_11
private theorem p2477x11_12 : Sum (page 2477) 352 32 169019 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2477x12_13 : Sum (page 2477) 384 32 129241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2477x11_13 : Sum (page 2477) 352 64 298260 := join (a:=352) (n:=32) (m:=32) (z:=169019) (w:=129241) p2477x11_12 p2477x12_13
private theorem p2477x13_14 : Sum (page 2477) 416 32 (-4014) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2477x14_15 : Sum (page 2477) 448 23 (-90758) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2477x13_15 : Sum (page 2477) 416 55 (-94772) := join (a:=416) (n:=32) (m:=23) (z:=(-4014)) (w:=(-90758)) p2477x13_14 p2477x14_15
private theorem p2477x11_15 : Sum (page 2477) 352 119 203488 := join (a:=352) (n:=64) (m:=55) (z:=298260) (w:=(-94772)) p2477x11_13 p2477x13_15
private theorem p2477x7_15 : Sum (page 2477) 224 247 185223 := join (a:=224) (n:=128) (m:=119) (z:=(-18265)) (w:=203488) p2477x7_11 p2477x11_15
private theorem p2477x0_15 : Sum (page 2477) 0 471 22688 := join (a:=0) (n:=224) (m:=247) (z:=(-162535)) (w:=185223) p2477x0_7 p2477x7_15
private theorem r2477 : Mixed 2477 2478 := rect_one (certify (K:=837) (blocks:=471) (s:=(-7621)) (t:=22688) (by decide +kernel) s2477x0_5 p2477x0_15 (by decide +kernel))
private theorem g2477 : Mixed 2478 2503 := from_sparse (skip_interval (n:=25) (w:=0x21481006020589c0a02048105e02098200602028101a02018404a02) (by decide +kernel))
private theorem s2503x0_1 : Sum (candidate 2503) 1 192 (-1139) := checked (by decide +kernel)
private theorem s2503x1_2 : Sum (candidate 2503) 193 192 4113 := checked (by decide +kernel)
private theorem s2503x0_2 : Sum (candidate 2503) 1 384 2974 := join (a:=1) (n:=192) (m:=192) (z:=(-1139)) (w:=4113) s2503x0_1 s2503x1_2
private theorem s2503x2_3 : Sum (candidate 2503) 385 192 (-3061) := checked (by decide +kernel)
private theorem s2503x3_4 : Sum (candidate 2503) 577 192 (-5921) := checked (by decide +kernel)
private theorem s2503x4_5 : Sum (candidate 2503) 769 63 (-1483) := checked (by decide +kernel)
private theorem s2503x3_5 : Sum (candidate 2503) 577 255 (-7404) := join (a:=577) (n:=192) (m:=63) (z:=(-5921)) (w:=(-1483)) s2503x3_4 s2503x4_5
private theorem s2503x2_5 : Sum (candidate 2503) 385 447 (-10465) := join (a:=385) (n:=192) (m:=255) (z:=(-3061)) (w:=(-7404)) s2503x2_3 s2503x3_5
private theorem s2503x0_5 : Sum (candidate 2503) 1 831 (-7491) := join (a:=1) (n:=384) (m:=447) (z:=2974) (w:=(-10465)) s2503x0_2 s2503x2_5
private theorem p2503x0_1 : Sum (page 2503) 0 32 368051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2503x1_2 : Sum (page 2503) 32 32 (-296612) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2503x2_3 : Sum (page 2503) 64 32 (-378908) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2503x1_3 : Sum (page 2503) 32 64 (-675520) := join (a:=32) (n:=32) (m:=32) (z:=(-296612)) (w:=(-378908)) p2503x1_2 p2503x2_3
private theorem p2503x0_3 : Sum (page 2503) 0 96 (-307469) := join (a:=0) (n:=32) (m:=64) (z:=368051) (w:=(-675520)) p2503x0_1 p2503x1_3
private theorem p2503x3_4 : Sum (page 2503) 96 32 268804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2503x4_5 : Sum (page 2503) 128 32 39948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2503x3_5 : Sum (page 2503) 96 64 308752 := join (a:=96) (n:=32) (m:=32) (z:=268804) (w:=39948) p2503x3_4 p2503x4_5
private theorem p2503x5_6 : Sum (page 2503) 160 32 12952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2503x6_7 : Sum (page 2503) 192 32 (-175011) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2503x5_7 : Sum (page 2503) 160 64 (-162059) := join (a:=160) (n:=32) (m:=32) (z:=12952) (w:=(-175011)) p2503x5_6 p2503x6_7
private theorem p2503x3_7 : Sum (page 2503) 96 128 146693 := join (a:=96) (n:=64) (m:=64) (z:=308752) (w:=(-162059)) p2503x3_5 p2503x5_7
private theorem p2503x0_7 : Sum (page 2503) 0 224 (-160776) := join (a:=0) (n:=96) (m:=128) (z:=(-307469)) (w:=146693) p2503x0_3 p2503x3_7
private theorem p2503x7_8 : Sum (page 2503) 224 32 193254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2503x8_9 : Sum (page 2503) 256 32 156847 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2503x7_9 : Sum (page 2503) 224 64 350101 := join (a:=224) (n:=32) (m:=32) (z:=193254) (w:=156847) p2503x7_8 p2503x8_9
private theorem p2503x9_10 : Sum (page 2503) 288 32 (-278357) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2503x10_11 : Sum (page 2503) 320 32 (-89767) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2503x9_11 : Sum (page 2503) 288 64 (-368124) := join (a:=288) (n:=32) (m:=32) (z:=(-278357)) (w:=(-89767)) p2503x9_10 p2503x10_11
private theorem p2503x7_11 : Sum (page 2503) 224 128 (-18023) := join (a:=224) (n:=64) (m:=64) (z:=350101) (w:=(-368124)) p2503x7_9 p2503x9_11
private theorem p2503x11_12 : Sum (page 2503) 352 32 167247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2503x12_13 : Sum (page 2503) 384 32 127838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2503x11_13 : Sum (page 2503) 352 64 295085 := join (a:=352) (n:=32) (m:=32) (z:=167247) (w:=127838) p2503x11_12 p2503x12_13
private theorem p2503x13_14 : Sum (page 2503) 416 32 (-4036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2503x14_15 : Sum (page 2503) 448 21 (-69856) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2503x13_15 : Sum (page 2503) 416 53 (-73892) := join (a:=416) (n:=32) (m:=21) (z:=(-4036)) (w:=(-69856)) p2503x13_14 p2503x14_15
private theorem p2503x11_15 : Sum (page 2503) 352 117 221193 := join (a:=352) (n:=64) (m:=53) (z:=295085) (w:=(-73892)) p2503x11_13 p2503x13_15
private theorem p2503x7_15 : Sum (page 2503) 224 245 203170 := join (a:=224) (n:=128) (m:=117) (z:=(-18023)) (w:=221193) p2503x7_11 p2503x11_15
private theorem p2503x0_15 : Sum (page 2503) 0 469 42394 := join (a:=0) (n:=224) (m:=245) (z:=(-160776)) (w:=203170) p2503x0_7 p2503x7_15
private theorem r2503 : Mixed 2503 2504 := rect_one (certify (K:=831) (blocks:=469) (s:=(-7491)) (t:=42394) (by decide +kernel) s2503x0_5 p2503x0_15 (by decide +kernel))
private theorem g2503 : Mixed 2504 2521 := from_sparse (skip_interval (n:=17) (w:=0x8058080604028080e100f8081a040b8080608) (by decide +kernel))
private theorem s2521x0_1 : Sum (candidate 2521) 1 192 (-2292) := checked (by decide +kernel)
private theorem s2521x1_2 : Sum (candidate 2521) 193 192 5152 := checked (by decide +kernel)
private theorem s2521x0_2 : Sum (candidate 2521) 1 384 2860 := join (a:=1) (n:=192) (m:=192) (z:=(-2292)) (w:=5152) s2521x0_1 s2521x1_2
private theorem s2521x2_3 : Sum (candidate 2521) 385 192 (-2598) := checked (by decide +kernel)
private theorem s2521x3_4 : Sum (candidate 2521) 577 192 (-6980) := checked (by decide +kernel)
private theorem s2521x4_5 : Sum (candidate 2521) 769 61 (-775) := checked (by decide +kernel)
private theorem s2521x3_5 : Sum (candidate 2521) 577 253 (-7755) := join (a:=577) (n:=192) (m:=61) (z:=(-6980)) (w:=(-775)) s2521x3_4 s2521x4_5
private theorem s2521x2_5 : Sum (candidate 2521) 385 445 (-10353) := join (a:=385) (n:=192) (m:=253) (z:=(-2598)) (w:=(-7755)) s2521x2_3 s2521x3_5
private theorem s2521x0_5 : Sum (candidate 2521) 1 829 (-7493) := join (a:=1) (n:=384) (m:=445) (z:=2860) (w:=(-10353)) s2521x0_2 s2521x2_5
private theorem p2521x0_1 : Sum (page 2521) 0 32 365388 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2521x1_2 : Sum (page 2521) 32 32 (-294408) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2521x2_3 : Sum (page 2521) 64 32 (-376293) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2521x1_3 : Sum (page 2521) 32 64 (-670701) := join (a:=32) (n:=32) (m:=32) (z:=(-294408)) (w:=(-376293)) p2521x1_2 p2521x2_3
private theorem p2521x0_3 : Sum (page 2521) 0 96 (-305313) := join (a:=0) (n:=32) (m:=64) (z:=365388) (w:=(-670701)) p2521x0_1 p2521x1_3
private theorem p2521x3_4 : Sum (page 2521) 96 32 266908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2521x4_5 : Sum (page 2521) 128 32 39640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2521x3_5 : Sum (page 2521) 96 64 306548 := join (a:=96) (n:=32) (m:=32) (z:=266908) (w:=39640) p2521x3_4 p2521x4_5
private theorem p2521x5_6 : Sum (page 2521) 160 32 12904 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2521x6_7 : Sum (page 2521) 192 32 (-173783) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2521x5_7 : Sum (page 2521) 160 64 (-160879) := join (a:=160) (n:=32) (m:=32) (z:=12904) (w:=(-173783)) p2521x5_6 p2521x6_7
private theorem p2521x3_7 : Sum (page 2521) 96 128 145669 := join (a:=96) (n:=64) (m:=64) (z:=306548) (w:=(-160879)) p2521x3_5 p2521x5_7
private theorem p2521x0_7 : Sum (page 2521) 0 224 (-159644) := join (a:=0) (n:=96) (m:=128) (z:=(-305313)) (w:=145669) p2521x0_3 p2521x3_7
private theorem p2521x7_8 : Sum (page 2521) 224 32 191847 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2521x8_9 : Sum (page 2521) 256 32 155706 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2521x7_9 : Sum (page 2521) 224 64 347553 := join (a:=224) (n:=32) (m:=32) (z:=191847) (w:=155706) p2521x7_8 p2521x8_9
private theorem p2521x9_10 : Sum (page 2521) 288 32 (-276318) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2521x10_11 : Sum (page 2521) 320 32 (-89154) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2521x9_11 : Sum (page 2521) 288 64 (-365472) := join (a:=288) (n:=32) (m:=32) (z:=(-276318)) (w:=(-89154)) p2521x9_10 p2521x10_11
private theorem p2521x7_11 : Sum (page 2521) 224 128 (-17919) := join (a:=224) (n:=64) (m:=64) (z:=347553) (w:=(-365472)) p2521x7_9 p2521x9_11
private theorem p2521x11_12 : Sum (page 2521) 352 32 166067 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2521x12_13 : Sum (page 2521) 384 32 127018 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2521x11_13 : Sum (page 2521) 352 64 293085 := join (a:=352) (n:=32) (m:=32) (z:=166067) (w:=127018) p2521x11_12 p2521x12_13
private theorem p2521x13_14 : Sum (page 2521) 416 32 (-3928) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2521x14_15 : Sum (page 2521) 448 19 (-85862) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2521x13_15 : Sum (page 2521) 416 51 (-89790) := join (a:=416) (n:=32) (m:=19) (z:=(-3928)) (w:=(-85862)) p2521x13_14 p2521x14_15
private theorem p2521x11_15 : Sum (page 2521) 352 115 203295 := join (a:=352) (n:=64) (m:=51) (z:=293085) (w:=(-89790)) p2521x11_13 p2521x13_15
private theorem p2521x7_15 : Sum (page 2521) 224 243 185376 := join (a:=224) (n:=128) (m:=115) (z:=(-17919)) (w:=203295) p2521x7_11 p2521x11_15
private theorem p2521x0_15 : Sum (page 2521) 0 467 25732 := join (a:=0) (n:=224) (m:=243) (z:=(-159644)) (w:=185376) p2521x0_7 p2521x7_15
private theorem r2521 : Mixed 2521 2522 := rect_one (certify (K:=829) (blocks:=467) (s:=(-7493)) (t:=25732) (by decide +kernel) s2521x0_5 p2521x0_15 (by decide +kernel))
private theorem g2521 : Mixed 2522 2531 := from_sparse (skip_interval (n:=9) (w:=0x2048800e020c8100602) (by decide +kernel))
private theorem s2531x0_1 : Sum (candidate 2531) 1 192 (-2156) := checked (by decide +kernel)
private theorem s2531x1_2 : Sum (candidate 2531) 193 192 4843 := checked (by decide +kernel)
private theorem s2531x0_2 : Sum (candidate 2531) 1 384 2687 := join (a:=1) (n:=192) (m:=192) (z:=(-2156)) (w:=4843) s2531x0_1 s2531x1_2
private theorem s2531x2_3 : Sum (candidate 2531) 385 192 (-1910) := checked (by decide +kernel)
private theorem s2531x3_4 : Sum (candidate 2531) 577 192 (-7377) := checked (by decide +kernel)
private theorem s2531x4_5 : Sum (candidate 2531) 769 59 (-626) := checked (by decide +kernel)
private theorem s2531x3_5 : Sum (candidate 2531) 577 251 (-8003) := join (a:=577) (n:=192) (m:=59) (z:=(-7377)) (w:=(-626)) s2531x3_4 s2531x4_5
private theorem s2531x2_5 : Sum (candidate 2531) 385 443 (-9913) := join (a:=385) (n:=192) (m:=251) (z:=(-1910)) (w:=(-8003)) s2531x2_3 s2531x3_5
private theorem s2531x0_5 : Sum (candidate 2531) 1 827 (-7226) := join (a:=1) (n:=384) (m:=443) (z:=2687) (w:=(-9913)) s2531x0_2 s2531x2_5
private theorem p2531x0_1 : Sum (page 2531) 0 32 363939 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2531x1_2 : Sum (page 2531) 32 32 (-293264) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2531x2_3 : Sum (page 2531) 64 32 (-374782) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2531x1_3 : Sum (page 2531) 32 64 (-668046) := join (a:=32) (n:=32) (m:=32) (z:=(-293264)) (w:=(-374782)) p2531x1_2 p2531x2_3
private theorem p2531x0_3 : Sum (page 2531) 0 96 (-304107) := join (a:=0) (n:=32) (m:=64) (z:=363939) (w:=(-668046)) p2531x0_1 p2531x1_3
private theorem p2531x3_4 : Sum (page 2531) 96 32 265817 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2531x4_5 : Sum (page 2531) 128 32 39537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2531x3_5 : Sum (page 2531) 96 64 305354 := join (a:=96) (n:=32) (m:=32) (z:=265817) (w:=39537) p2531x3_4 p2531x4_5
private theorem p2531x5_6 : Sum (page 2531) 160 32 12825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2531x6_7 : Sum (page 2531) 192 32 (-173155) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2531x5_7 : Sum (page 2531) 160 64 (-160330) := join (a:=160) (n:=32) (m:=32) (z:=12825) (w:=(-173155)) p2531x5_6 p2531x6_7
private theorem p2531x3_7 : Sum (page 2531) 96 128 145024 := join (a:=96) (n:=64) (m:=64) (z:=305354) (w:=(-160330)) p2531x3_5 p2531x5_7
private theorem p2531x0_7 : Sum (page 2531) 0 224 (-159083) := join (a:=0) (n:=96) (m:=128) (z:=(-304107)) (w:=145024) p2531x0_3 p2531x3_7
private theorem p2531x7_8 : Sum (page 2531) 224 32 190982 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2531x8_9 : Sum (page 2531) 256 32 155076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2531x7_9 : Sum (page 2531) 224 64 346058 := join (a:=224) (n:=32) (m:=32) (z:=190982) (w:=155076) p2531x7_8 p2531x8_9
private theorem p2531x9_10 : Sum (page 2531) 288 32 (-275242) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2531x10_11 : Sum (page 2531) 320 32 (-88805) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2531x9_11 : Sum (page 2531) 288 64 (-364047) := join (a:=288) (n:=32) (m:=32) (z:=(-275242)) (w:=(-88805)) p2531x9_10 p2531x10_11
private theorem p2531x7_11 : Sum (page 2531) 224 128 (-17989) := join (a:=224) (n:=64) (m:=64) (z:=346058) (w:=(-364047)) p2531x7_9 p2531x9_11
private theorem p2531x11_12 : Sum (page 2531) 352 32 165430 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2531x12_13 : Sum (page 2531) 384 32 126522 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2531x11_13 : Sum (page 2531) 352 64 291952 := join (a:=352) (n:=32) (m:=32) (z:=165430) (w:=126522) p2531x11_12 p2531x12_13
private theorem p2531x13_14 : Sum (page 2531) 416 32 (-3928) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2531x14_15 : Sum (page 2531) 448 18 (-62375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2531x13_15 : Sum (page 2531) 416 50 (-66303) := join (a:=416) (n:=32) (m:=18) (z:=(-3928)) (w:=(-62375)) p2531x13_14 p2531x14_15
private theorem p2531x11_15 : Sum (page 2531) 352 114 225649 := join (a:=352) (n:=64) (m:=50) (z:=291952) (w:=(-66303)) p2531x11_13 p2531x13_15
private theorem p2531x7_15 : Sum (page 2531) 224 242 207660 := join (a:=224) (n:=128) (m:=114) (z:=(-17989)) (w:=225649) p2531x7_11 p2531x11_15
private theorem p2531x0_15 : Sum (page 2531) 0 466 48577 := join (a:=0) (n:=224) (m:=242) (z:=(-159083)) (w:=207660) p2531x0_7 p2531x7_15
private theorem r2531 : Mixed 2531 2532 := rect_one (certify (K:=827) (blocks:=466) (s:=(-7226)) (t:=48577) (by decide +kernel) s2531x0_5 p2531x0_15 (by decide +kernel))
private theorem g2531 : Mixed 2532 2539 := from_sparse (skip_interval (n:=7) (w:=0x85608018082204) (by decide +kernel))
private theorem s2539x0_1 : Sum (candidate 2539) 1 192 (-2303) := checked (by decide +kernel)
private theorem s2539x1_2 : Sum (candidate 2539) 193 192 5427 := checked (by decide +kernel)
private theorem s2539x0_2 : Sum (candidate 2539) 1 384 3124 := join (a:=1) (n:=192) (m:=192) (z:=(-2303)) (w:=5427) s2539x0_1 s2539x1_2
private theorem s2539x2_3 : Sum (candidate 2539) 385 192 (-2111) := checked (by decide +kernel)
private theorem s2539x3_4 : Sum (candidate 2539) 577 192 (-7899) := checked (by decide +kernel)
private theorem s2539x4_5 : Sum (candidate 2539) 769 57 (-477) := checked (by decide +kernel)
private theorem s2539x3_5 : Sum (candidate 2539) 577 249 (-8376) := join (a:=577) (n:=192) (m:=57) (z:=(-7899)) (w:=(-477)) s2539x3_4 s2539x4_5
private theorem s2539x2_5 : Sum (candidate 2539) 385 441 (-10487) := join (a:=385) (n:=192) (m:=249) (z:=(-2111)) (w:=(-8376)) s2539x2_3 s2539x3_5
private theorem s2539x0_5 : Sum (candidate 2539) 1 825 (-7363) := join (a:=1) (n:=384) (m:=441) (z:=3124) (w:=(-10487)) s2539x0_2 s2539x2_5
private theorem p2539x0_1 : Sum (page 2539) 0 32 362827 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2539x1_2 : Sum (page 2539) 32 32 (-292330) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2539x2_3 : Sum (page 2539) 64 32 (-373605) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2539x1_3 : Sum (page 2539) 32 64 (-665935) := join (a:=32) (n:=32) (m:=32) (z:=(-292330)) (w:=(-373605)) p2539x1_2 p2539x2_3
private theorem p2539x0_3 : Sum (page 2539) 0 96 (-303108) := join (a:=0) (n:=32) (m:=64) (z:=362827) (w:=(-665935)) p2539x0_1 p2539x1_3
private theorem p2539x3_4 : Sum (page 2539) 96 32 264911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2539x4_5 : Sum (page 2539) 128 32 39368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2539x3_5 : Sum (page 2539) 96 64 304279 := join (a:=96) (n:=32) (m:=32) (z:=264911) (w:=39368) p2539x3_4 p2539x4_5
private theorem p2539x5_6 : Sum (page 2539) 160 32 12796 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2539x6_7 : Sum (page 2539) 192 32 (-172540) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2539x5_7 : Sum (page 2539) 160 64 (-159744) := join (a:=160) (n:=32) (m:=32) (z:=12796) (w:=(-172540)) p2539x5_6 p2539x6_7
private theorem p2539x3_7 : Sum (page 2539) 96 128 144535 := join (a:=96) (n:=64) (m:=64) (z:=304279) (w:=(-159744)) p2539x3_5 p2539x5_7
private theorem p2539x0_7 : Sum (page 2539) 0 224 (-158573) := join (a:=0) (n:=96) (m:=128) (z:=(-303108)) (w:=144535) p2539x0_3 p2539x3_7
private theorem p2539x7_8 : Sum (page 2539) 224 32 190520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2539x8_9 : Sum (page 2539) 256 32 154533 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2539x7_9 : Sum (page 2539) 224 64 345053 := join (a:=224) (n:=32) (m:=32) (z:=190520) (w:=154533) p2539x7_8 p2539x8_9
private theorem p2539x9_10 : Sum (page 2539) 288 32 (-274367) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2539x10_11 : Sum (page 2539) 320 32 (-88470) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2539x9_11 : Sum (page 2539) 288 64 (-362837) := join (a:=288) (n:=32) (m:=32) (z:=(-274367)) (w:=(-88470)) p2539x9_10 p2539x10_11
private theorem p2539x7_11 : Sum (page 2539) 224 128 (-17784) := join (a:=224) (n:=64) (m:=64) (z:=345053) (w:=(-362837)) p2539x7_9 p2539x9_11
private theorem p2539x11_12 : Sum (page 2539) 352 32 164943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2539x12_13 : Sum (page 2539) 384 32 126180 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2539x11_13 : Sum (page 2539) 352 64 291123 := join (a:=352) (n:=32) (m:=32) (z:=164943) (w:=126180) p2539x11_12 p2539x12_13
private theorem p2539x13_14 : Sum (page 2539) 416 32 (-3904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2539x14_15 : Sum (page 2539) 448 18 (-62248) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2539x13_15 : Sum (page 2539) 416 50 (-66152) := join (a:=416) (n:=32) (m:=18) (z:=(-3904)) (w:=(-62248)) p2539x13_14 p2539x14_15
private theorem p2539x11_15 : Sum (page 2539) 352 114 224971 := join (a:=352) (n:=64) (m:=50) (z:=291123) (w:=(-66152)) p2539x11_13 p2539x13_15
private theorem p2539x7_15 : Sum (page 2539) 224 242 207187 := join (a:=224) (n:=128) (m:=114) (z:=(-17784)) (w:=224971) p2539x7_11 p2539x11_15
private theorem p2539x0_15 : Sum (page 2539) 0 466 48614 := join (a:=0) (n:=224) (m:=242) (z:=(-158573)) (w:=207187) p2539x0_7 p2539x7_15
private theorem r2539 : Mixed 2539 2540 := rect_one (certify (K:=825) (blocks:=466) (s:=(-7363)) (t:=48614) (by decide +kernel) s2539x0_5 p2539x0_15 (by decide +kernel))
private theorem g2539 : Mixed 2540 2543 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s2543x0_1 : Sum (candidate 2543) 1 192 (-1948) := checked (by decide +kernel)
private theorem s2543x1_2 : Sum (candidate 2543) 193 192 5267 := checked (by decide +kernel)
private theorem s2543x0_2 : Sum (candidate 2543) 1 384 3319 := join (a:=1) (n:=192) (m:=192) (z:=(-1948)) (w:=5267) s2543x0_1 s2543x1_2
private theorem s2543x2_3 : Sum (candidate 2543) 385 192 (-1710) := checked (by decide +kernel)
private theorem s2543x3_4 : Sum (candidate 2543) 577 192 (-7966) := checked (by decide +kernel)
private theorem s2543x4_5 : Sum (candidate 2543) 769 57 (-538) := checked (by decide +kernel)
private theorem s2543x3_5 : Sum (candidate 2543) 577 249 (-8504) := join (a:=577) (n:=192) (m:=57) (z:=(-7966)) (w:=(-538)) s2543x3_4 s2543x4_5
private theorem s2543x2_5 : Sum (candidate 2543) 385 441 (-10214) := join (a:=385) (n:=192) (m:=249) (z:=(-1710)) (w:=(-8504)) s2543x2_3 s2543x3_5
private theorem s2543x0_5 : Sum (candidate 2543) 1 825 (-6895) := join (a:=1) (n:=384) (m:=441) (z:=3319) (w:=(-10214)) s2543x0_2 s2543x2_5
private theorem p2543x0_1 : Sum (page 2543) 0 32 362207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2543x1_2 : Sum (page 2543) 32 32 (-291934) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2543x2_3 : Sum (page 2543) 64 32 (-373015) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2543x1_3 : Sum (page 2543) 32 64 (-664949) := join (a:=32) (n:=32) (m:=32) (z:=(-291934)) (w:=(-373015)) p2543x1_2 p2543x2_3
private theorem p2543x0_3 : Sum (page 2543) 0 96 (-302742) := join (a:=0) (n:=32) (m:=64) (z:=362207) (w:=(-664949)) p2543x0_1 p2543x1_3
private theorem p2543x3_4 : Sum (page 2543) 96 32 264502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2543x4_5 : Sum (page 2543) 128 32 39331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2543x3_5 : Sum (page 2543) 96 64 303833 := join (a:=96) (n:=32) (m:=32) (z:=264502) (w:=39331) p2543x3_4 p2543x4_5
private theorem p2543x5_6 : Sum (page 2543) 160 32 12777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2543x6_7 : Sum (page 2543) 192 32 (-172279) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2543x5_7 : Sum (page 2543) 160 64 (-159502) := join (a:=160) (n:=32) (m:=32) (z:=12777) (w:=(-172279)) p2543x5_6 p2543x6_7
private theorem p2543x3_7 : Sum (page 2543) 96 128 144331 := join (a:=96) (n:=64) (m:=64) (z:=303833) (w:=(-159502)) p2543x3_5 p2543x5_7
private theorem p2543x0_7 : Sum (page 2543) 0 224 (-158411) := join (a:=0) (n:=96) (m:=128) (z:=(-302742)) (w:=144331) p2543x0_3 p2543x3_7
private theorem p2543x7_8 : Sum (page 2543) 224 32 190173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2543x8_9 : Sum (page 2543) 256 32 154357 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2543x7_9 : Sum (page 2543) 224 64 344530 := join (a:=224) (n:=32) (m:=32) (z:=190173) (w:=154357) p2543x7_8 p2543x8_9
private theorem p2543x9_10 : Sum (page 2543) 288 32 (-273975) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2543x10_11 : Sum (page 2543) 320 32 (-88395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2543x9_11 : Sum (page 2543) 288 64 (-362370) := join (a:=288) (n:=32) (m:=32) (z:=(-273975)) (w:=(-88395)) p2543x9_10 p2543x10_11
private theorem p2543x7_11 : Sum (page 2543) 224 128 (-17840) := join (a:=224) (n:=64) (m:=64) (z:=344530) (w:=(-362370)) p2543x7_9 p2543x9_11
private theorem p2543x11_12 : Sum (page 2543) 352 32 164625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2543x12_13 : Sum (page 2543) 384 32 125774 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2543x11_13 : Sum (page 2543) 352 64 290399 := join (a:=352) (n:=32) (m:=32) (z:=164625) (w:=125774) p2543x11_12 p2543x12_13
private theorem p2543x13_14 : Sum (page 2543) 416 32 (-3911) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2543x14_15 : Sum (page 2543) 448 17 (-82716) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2543x13_15 : Sum (page 2543) 416 49 (-86627) := join (a:=416) (n:=32) (m:=17) (z:=(-3911)) (w:=(-82716)) p2543x13_14 p2543x14_15
private theorem p2543x11_15 : Sum (page 2543) 352 113 203772 := join (a:=352) (n:=64) (m:=49) (z:=290399) (w:=(-86627)) p2543x11_13 p2543x13_15
private theorem p2543x7_15 : Sum (page 2543) 224 241 185932 := join (a:=224) (n:=128) (m:=113) (z:=(-17840)) (w:=203772) p2543x7_11 p2543x11_15
private theorem p2543x0_15 : Sum (page 2543) 0 465 27521 := join (a:=0) (n:=224) (m:=241) (z:=(-158411)) (w:=185932) p2543x0_7 p2543x7_15
private theorem r2543 : Mixed 2543 2544 := rect_one (certify (K:=825) (blocks:=465) (s:=(-6895)) (t:=27521) (by decide +kernel) s2543x0_5 p2543x0_15 (by decide +kernel))
private theorem g2543 : Mixed 2544 2549 := from_sparse (skip_interval (n:=5) (w:=0x4048080a10) (by decide +kernel))
private theorem s2549x0_1 : Sum (candidate 2549) 1 192 (-2534) := checked (by decide +kernel)
private theorem s2549x1_2 : Sum (candidate 2549) 193 192 5670 := checked (by decide +kernel)
private theorem s2549x0_2 : Sum (candidate 2549) 1 384 3136 := join (a:=1) (n:=192) (m:=192) (z:=(-2534)) (w:=5670) s2549x0_1 s2549x1_2
private theorem s2549x2_3 : Sum (candidate 2549) 385 192 (-1646) := checked (by decide +kernel)
private theorem s2549x3_4 : Sum (candidate 2549) 577 192 (-7989) := checked (by decide +kernel)
private theorem s2549x4_5 : Sum (candidate 2549) 769 55 (-484) := checked (by decide +kernel)
private theorem s2549x3_5 : Sum (candidate 2549) 577 247 (-8473) := join (a:=577) (n:=192) (m:=55) (z:=(-7989)) (w:=(-484)) s2549x3_4 s2549x4_5
private theorem s2549x2_5 : Sum (candidate 2549) 385 439 (-10119) := join (a:=385) (n:=192) (m:=247) (z:=(-1646)) (w:=(-8473)) s2549x2_3 s2549x3_5
private theorem s2549x0_5 : Sum (candidate 2549) 1 823 (-6983) := join (a:=1) (n:=384) (m:=439) (z:=3136) (w:=(-10119)) s2549x0_2 s2549x2_5
private theorem p2549x0_1 : Sum (page 2549) 0 32 361364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2549x1_2 : Sum (page 2549) 32 32 (-291194) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2549x2_3 : Sum (page 2549) 64 32 (-372131) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2549x1_3 : Sum (page 2549) 32 64 (-663325) := join (a:=32) (n:=32) (m:=32) (z:=(-291194)) (w:=(-372131)) p2549x1_2 p2549x2_3
private theorem p2549x0_3 : Sum (page 2549) 0 96 (-301961) := join (a:=0) (n:=32) (m:=64) (z:=361364) (w:=(-663325)) p2549x0_1 p2549x1_3
private theorem p2549x3_4 : Sum (page 2549) 96 32 263877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2549x4_5 : Sum (page 2549) 128 32 39190 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2549x3_5 : Sum (page 2549) 96 64 303067 := join (a:=96) (n:=32) (m:=32) (z:=263877) (w:=39190) p2549x3_4 p2549x4_5
private theorem p2549x5_6 : Sum (page 2549) 160 32 12731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2549x6_7 : Sum (page 2549) 192 32 (-171880) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2549x5_7 : Sum (page 2549) 160 64 (-159149) := join (a:=160) (n:=32) (m:=32) (z:=12731) (w:=(-171880)) p2549x5_6 p2549x6_7
private theorem p2549x3_7 : Sum (page 2549) 96 128 143918 := join (a:=96) (n:=64) (m:=64) (z:=303067) (w:=(-159149)) p2549x3_5 p2549x5_7
private theorem p2549x0_7 : Sum (page 2549) 0 224 (-158043) := join (a:=0) (n:=96) (m:=128) (z:=(-301961)) (w:=143918) p2549x0_3 p2549x3_7
private theorem p2549x7_8 : Sum (page 2549) 224 32 189761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2549x8_9 : Sum (page 2549) 256 32 153918 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2549x7_9 : Sum (page 2549) 224 64 343679 := join (a:=224) (n:=32) (m:=32) (z:=189761) (w:=153918) p2549x7_8 p2549x8_9
private theorem p2549x9_10 : Sum (page 2549) 288 32 (-273330) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2549x10_11 : Sum (page 2549) 320 32 (-88173) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2549x9_11 : Sum (page 2549) 288 64 (-361503) := join (a:=288) (n:=32) (m:=32) (z:=(-273330)) (w:=(-88173)) p2549x9_10 p2549x10_11
private theorem p2549x7_11 : Sum (page 2549) 224 128 (-17824) := join (a:=224) (n:=64) (m:=64) (z:=343679) (w:=(-361503)) p2549x7_9 p2549x9_11
private theorem p2549x11_12 : Sum (page 2549) 352 32 164277 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2549x12_13 : Sum (page 2549) 384 32 125551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2549x11_13 : Sum (page 2549) 352 64 289828 := join (a:=352) (n:=32) (m:=32) (z:=164277) (w:=125551) p2549x11_12 p2549x12_13
private theorem p2549x13_14 : Sum (page 2549) 416 32 (-3889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2549x14_15 : Sum (page 2549) 448 17 (-82513) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2549x13_15 : Sum (page 2549) 416 49 (-86402) := join (a:=416) (n:=32) (m:=17) (z:=(-3889)) (w:=(-82513)) p2549x13_14 p2549x14_15
private theorem p2549x11_15 : Sum (page 2549) 352 113 203426 := join (a:=352) (n:=64) (m:=49) (z:=289828) (w:=(-86402)) p2549x11_13 p2549x13_15
private theorem p2549x7_15 : Sum (page 2549) 224 241 185602 := join (a:=224) (n:=128) (m:=113) (z:=(-17824)) (w:=203426) p2549x7_11 p2549x11_15
private theorem p2549x0_15 : Sum (page 2549) 0 465 27559 := join (a:=0) (n:=224) (m:=241) (z:=(-158043)) (w:=185602) p2549x0_7 p2549x7_15
private theorem r2549 : Mixed 2549 2550 := rect_one (certify (K:=823) (blocks:=465) (s:=(-6983)) (t:=27559) (by decide +kernel) s2549x0_5 p2549x0_15 (by decide +kernel))
private theorem g2549 : Mixed 2550 2551 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s2551x0_1 : Sum (candidate 2551) 1 192 (-2362) := checked (by decide +kernel)
private theorem s2551x1_2 : Sum (candidate 2551) 193 192 5633 := checked (by decide +kernel)
private theorem s2551x0_2 : Sum (candidate 2551) 1 384 3271 := join (a:=1) (n:=192) (m:=192) (z:=(-2362)) (w:=5633) s2551x0_1 s2551x1_2
private theorem s2551x2_3 : Sum (candidate 2551) 385 192 (-1548) := checked (by decide +kernel)
private theorem s2551x3_4 : Sum (candidate 2551) 577 192 (-8268) := checked (by decide +kernel)
private theorem s2551x4_5 : Sum (candidate 2551) 769 55 (-442) := checked (by decide +kernel)
private theorem s2551x3_5 : Sum (candidate 2551) 577 247 (-8710) := join (a:=577) (n:=192) (m:=55) (z:=(-8268)) (w:=(-442)) s2551x3_4 s2551x4_5
private theorem s2551x2_5 : Sum (candidate 2551) 385 439 (-10258) := join (a:=385) (n:=192) (m:=247) (z:=(-1548)) (w:=(-8710)) s2551x2_3 s2551x3_5
private theorem s2551x0_5 : Sum (candidate 2551) 1 823 (-6987) := join (a:=1) (n:=384) (m:=439) (z:=3271) (w:=(-10258)) s2551x0_2 s2551x2_5
private theorem p2551x0_1 : Sum (page 2551) 0 32 361088 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2551x1_2 : Sum (page 2551) 32 32 (-291037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2551x2_3 : Sum (page 2551) 64 32 (-371849) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2551x1_3 : Sum (page 2551) 32 64 (-662886) := join (a:=32) (n:=32) (m:=32) (z:=(-291037)) (w:=(-371849)) p2551x1_2 p2551x2_3
private theorem p2551x0_3 : Sum (page 2551) 0 96 (-301798) := join (a:=0) (n:=32) (m:=64) (z:=361088) (w:=(-662886)) p2551x0_1 p2551x1_3
private theorem p2551x3_4 : Sum (page 2551) 96 32 263693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2551x4_5 : Sum (page 2551) 128 32 39193 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2551x3_5 : Sum (page 2551) 96 64 302886 := join (a:=96) (n:=32) (m:=32) (z:=263693) (w:=39193) p2551x3_4 p2551x4_5
private theorem p2551x5_6 : Sum (page 2551) 160 32 12755 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2551x6_7 : Sum (page 2551) 192 32 (-171740) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2551x5_7 : Sum (page 2551) 160 64 (-158985) := join (a:=160) (n:=32) (m:=32) (z:=12755) (w:=(-171740)) p2551x5_6 p2551x6_7
private theorem p2551x3_7 : Sum (page 2551) 96 128 143901 := join (a:=96) (n:=64) (m:=64) (z:=302886) (w:=(-158985)) p2551x3_5 p2551x5_7
private theorem p2551x0_7 : Sum (page 2551) 0 224 (-157897) := join (a:=0) (n:=96) (m:=128) (z:=(-301798)) (w:=143901) p2551x0_3 p2551x3_7
private theorem p2551x7_8 : Sum (page 2551) 224 32 189596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2551x8_9 : Sum (page 2551) 256 32 153834 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2551x7_9 : Sum (page 2551) 224 64 343430 := join (a:=224) (n:=32) (m:=32) (z:=189596) (w:=153834) p2551x7_8 p2551x8_9
private theorem p2551x9_10 : Sum (page 2551) 288 32 (-273141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2551x10_11 : Sum (page 2551) 320 32 (-88057) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2551x9_11 : Sum (page 2551) 288 64 (-361198) := join (a:=288) (n:=32) (m:=32) (z:=(-273141)) (w:=(-88057)) p2551x9_10 p2551x10_11
private theorem p2551x7_11 : Sum (page 2551) 224 128 (-17768) := join (a:=224) (n:=64) (m:=64) (z:=343430) (w:=(-361198)) p2551x7_9 p2551x9_11
private theorem p2551x11_12 : Sum (page 2551) 352 32 164163 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2551x12_13 : Sum (page 2551) 384 32 125434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2551x11_13 : Sum (page 2551) 352 64 289597 := join (a:=352) (n:=32) (m:=32) (z:=164163) (w:=125434) p2551x11_12 p2551x12_13
private theorem p2551x13_14 : Sum (page 2551) 416 32 (-3889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2551x14_15 : Sum (page 2551) 448 17 (-82480) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2551x13_15 : Sum (page 2551) 416 49 (-86369) := join (a:=416) (n:=32) (m:=17) (z:=(-3889)) (w:=(-82480)) p2551x13_14 p2551x14_15
private theorem p2551x11_15 : Sum (page 2551) 352 113 203228 := join (a:=352) (n:=64) (m:=49) (z:=289597) (w:=(-86369)) p2551x11_13 p2551x13_15
private theorem p2551x7_15 : Sum (page 2551) 224 241 185460 := join (a:=224) (n:=128) (m:=113) (z:=(-17768)) (w:=203228) p2551x7_11 p2551x11_15
private theorem p2551x0_15 : Sum (page 2551) 0 465 27563 := join (a:=0) (n:=224) (m:=241) (z:=(-157897)) (w:=185460) p2551x0_7 p2551x7_15
private theorem r2551 : Mixed 2551 2552 := rect_one (certify (K:=823) (blocks:=465) (s:=(-6987)) (t:=27563) (by decide +kernel) s2551x0_5 p2551x0_15 (by decide +kernel))
private theorem g2551 : Mixed 2552 2557 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s2557x0_1 : Sum (candidate 2557) 1 192 (-3179) := checked (by decide +kernel)
private theorem s2557x1_2 : Sum (candidate 2557) 193 192 6369 := checked (by decide +kernel)
private theorem s2557x0_2 : Sum (candidate 2557) 1 384 3190 := join (a:=1) (n:=192) (m:=192) (z:=(-3179)) (w:=6369) s2557x0_1 s2557x1_2
private theorem s2557x2_3 : Sum (candidate 2557) 385 192 (-1491) := checked (by decide +kernel)
private theorem s2557x3_4 : Sum (candidate 2557) 577 192 (-8243) := checked (by decide +kernel)
private theorem s2557x4_5 : Sum (candidate 2557) 769 55 (-309) := checked (by decide +kernel)
private theorem s2557x3_5 : Sum (candidate 2557) 577 247 (-8552) := join (a:=577) (n:=192) (m:=55) (z:=(-8243)) (w:=(-309)) s2557x3_4 s2557x4_5
private theorem s2557x2_5 : Sum (candidate 2557) 385 439 (-10043) := join (a:=385) (n:=192) (m:=247) (z:=(-1491)) (w:=(-8552)) s2557x2_3 s2557x3_5
private theorem s2557x0_5 : Sum (candidate 2557) 1 823 (-6853) := join (a:=1) (n:=384) (m:=439) (z:=3190) (w:=(-10043)) s2557x0_2 s2557x2_5
private theorem p2557x0_1 : Sum (page 2557) 0 32 360251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2557x1_2 : Sum (page 2557) 32 32 (-290369) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2557x2_3 : Sum (page 2557) 64 32 (-370983) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2557x1_3 : Sum (page 2557) 32 64 (-661352) := join (a:=32) (n:=32) (m:=32) (z:=(-290369)) (w:=(-370983)) p2557x1_2 p2557x2_3
private theorem p2557x0_3 : Sum (page 2557) 0 96 (-301101) := join (a:=0) (n:=32) (m:=64) (z:=360251) (w:=(-661352)) p2557x0_1 p2557x1_3
private theorem p2557x3_4 : Sum (page 2557) 96 32 263114 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2557x4_5 : Sum (page 2557) 128 32 39131 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2557x3_5 : Sum (page 2557) 96 64 302245 := join (a:=96) (n:=32) (m:=32) (z:=263114) (w:=39131) p2557x3_4 p2557x4_5
private theorem p2557x5_6 : Sum (page 2557) 160 32 12693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2557x6_7 : Sum (page 2557) 192 32 (-171411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2557x5_7 : Sum (page 2557) 160 64 (-158718) := join (a:=160) (n:=32) (m:=32) (z:=12693) (w:=(-171411)) p2557x5_6 p2557x6_7
private theorem p2557x3_7 : Sum (page 2557) 96 128 143527 := join (a:=96) (n:=64) (m:=64) (z:=302245) (w:=(-158718)) p2557x3_5 p2557x5_7
private theorem p2557x0_7 : Sum (page 2557) 0 224 (-157574) := join (a:=0) (n:=96) (m:=128) (z:=(-301101)) (w:=143527) p2557x0_3 p2557x3_7
private theorem p2557x7_8 : Sum (page 2557) 224 32 189207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2557x8_9 : Sum (page 2557) 256 32 153487 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2557x7_9 : Sum (page 2557) 224 64 342694 := join (a:=224) (n:=32) (m:=32) (z:=189207) (w:=153487) p2557x7_8 p2557x8_9
private theorem p2557x9_10 : Sum (page 2557) 288 32 (-272540) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2557x10_11 : Sum (page 2557) 320 32 (-87931) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2557x9_11 : Sum (page 2557) 288 64 (-360471) := join (a:=288) (n:=32) (m:=32) (z:=(-272540)) (w:=(-87931)) p2557x9_10 p2557x10_11
private theorem p2557x7_11 : Sum (page 2557) 224 128 (-17777) := join (a:=224) (n:=64) (m:=64) (z:=342694) (w:=(-360471)) p2557x7_9 p2557x9_11
private theorem p2557x11_12 : Sum (page 2557) 352 32 163730 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2557x12_13 : Sum (page 2557) 384 32 125220 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2557x11_13 : Sum (page 2557) 352 64 288950 := join (a:=352) (n:=32) (m:=32) (z:=163730) (w:=125220) p2557x11_12 p2557x12_13
private theorem p2557x13_14 : Sum (page 2557) 416 32 (-3856) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2557x14_15 : Sum (page 2557) 448 16 (-40341) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2557x13_15 : Sum (page 2557) 416 48 (-44197) := join (a:=416) (n:=32) (m:=16) (z:=(-3856)) (w:=(-40341)) p2557x13_14 p2557x14_15
private theorem p2557x11_15 : Sum (page 2557) 352 112 244753 := join (a:=352) (n:=64) (m:=48) (z:=288950) (w:=(-44197)) p2557x11_13 p2557x13_15
private theorem p2557x7_15 : Sum (page 2557) 224 240 226976 := join (a:=224) (n:=128) (m:=112) (z:=(-17777)) (w:=244753) p2557x7_11 p2557x11_15
private theorem p2557x0_15 : Sum (page 2557) 0 464 69402 := join (a:=0) (n:=224) (m:=240) (z:=(-157574)) (w:=226976) p2557x0_7 p2557x7_15
private theorem r2557 : Mixed 2557 2558 := rect_one (certify (K:=823) (blocks:=464) (s:=(-6853)) (t:=69402) (by decide +kernel) s2557x0_5 p2557x0_15 (by decide +kernel))
private theorem g2557 : Mixed 2558 2579 := from_sparse (skip_interval (n:=21) (w:=0x20184032020f81006020382022020d8101602068140602) (by decide +kernel))
private theorem s2579x0_1 : Sum (candidate 2579) 1 192 (-3064) := checked (by decide +kernel)
private theorem s2579x1_2 : Sum (candidate 2579) 193 192 7021 := checked (by decide +kernel)
private theorem s2579x0_2 : Sum (candidate 2579) 1 384 3957 := join (a:=1) (n:=192) (m:=192) (z:=(-3064)) (w:=7021) s2579x0_1 s2579x1_2
private theorem s2579x2_3 : Sum (candidate 2579) 385 192 (-737) := checked (by decide +kernel)
private theorem s2579x3_4 : Sum (candidate 2579) 577 192 (-10244) := checked (by decide +kernel)
private theorem s2579x4_5 : Sum (candidate 2579) 769 51 498 := checked (by decide +kernel)
private theorem s2579x3_5 : Sum (candidate 2579) 577 243 (-9746) := join (a:=577) (n:=192) (m:=51) (z:=(-10244)) (w:=498) s2579x3_4 s2579x4_5
private theorem s2579x2_5 : Sum (candidate 2579) 385 435 (-10483) := join (a:=385) (n:=192) (m:=243) (z:=(-737)) (w:=(-9746)) s2579x2_3 s2579x3_5
private theorem s2579x0_5 : Sum (candidate 2579) 1 819 (-6526) := join (a:=1) (n:=384) (m:=435) (z:=3957) (w:=(-10483)) s2579x0_2 s2579x2_5
private theorem p2579x0_1 : Sum (page 2579) 0 32 357115 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2579x1_2 : Sum (page 2579) 32 32 (-287800) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2579x2_3 : Sum (page 2579) 64 32 (-367734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2579x1_3 : Sum (page 2579) 32 64 (-655534) := join (a:=32) (n:=32) (m:=32) (z:=(-287800)) (w:=(-367734)) p2579x1_2 p2579x2_3
private theorem p2579x0_3 : Sum (page 2579) 0 96 (-298419) := join (a:=0) (n:=32) (m:=64) (z:=357115) (w:=(-655534)) p2579x0_1 p2579x1_3
private theorem p2579x3_4 : Sum (page 2579) 96 32 260842 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2579x4_5 : Sum (page 2579) 128 32 38722 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2579x3_5 : Sum (page 2579) 96 64 299564 := join (a:=96) (n:=32) (m:=32) (z:=260842) (w:=38722) p2579x3_4 p2579x4_5
private theorem p2579x5_6 : Sum (page 2579) 160 32 12578 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2579x6_7 : Sum (page 2579) 192 32 (-169847) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2579x5_7 : Sum (page 2579) 160 64 (-157269) := join (a:=160) (n:=32) (m:=32) (z:=12578) (w:=(-169847)) p2579x5_6 p2579x6_7
private theorem p2579x3_7 : Sum (page 2579) 96 128 142295 := join (a:=96) (n:=64) (m:=64) (z:=299564) (w:=(-157269)) p2579x3_5 p2579x5_7
private theorem p2579x0_7 : Sum (page 2579) 0 224 (-156124) := join (a:=0) (n:=96) (m:=128) (z:=(-298419)) (w:=142295) p2579x0_3 p2579x3_7
private theorem p2579x7_8 : Sum (page 2579) 224 32 187484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2579x8_9 : Sum (page 2579) 256 32 152177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2579x7_9 : Sum (page 2579) 224 64 339661 := join (a:=224) (n:=32) (m:=32) (z:=187484) (w:=152177) p2579x7_8 p2579x8_9
private theorem p2579x9_10 : Sum (page 2579) 288 32 (-270120) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2579x10_11 : Sum (page 2579) 320 32 (-87216) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2579x9_11 : Sum (page 2579) 288 64 (-357336) := join (a:=288) (n:=32) (m:=32) (z:=(-270120)) (w:=(-87216)) p2579x9_10 p2579x10_11
private theorem p2579x7_11 : Sum (page 2579) 224 128 (-17675) := join (a:=224) (n:=64) (m:=64) (z:=339661) (w:=(-357336)) p2579x7_9 p2579x9_11
private theorem p2579x11_12 : Sum (page 2579) 352 32 162277 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2579x12_13 : Sum (page 2579) 384 32 124179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2579x11_13 : Sum (page 2579) 352 64 286456 := join (a:=352) (n:=32) (m:=32) (z:=162277) (w:=124179) p2579x11_12 p2579x12_13
private theorem p2579x13_14 : Sum (page 2579) 416 32 (-3876) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2579x14_15 : Sum (page 2579) 448 14 (-12983) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2579x13_15 : Sum (page 2579) 416 46 (-16859) := join (a:=416) (n:=32) (m:=14) (z:=(-3876)) (w:=(-12983)) p2579x13_14 p2579x14_15
private theorem p2579x11_15 : Sum (page 2579) 352 110 269597 := join (a:=352) (n:=64) (m:=46) (z:=286456) (w:=(-16859)) p2579x11_13 p2579x13_15
private theorem p2579x7_15 : Sum (page 2579) 224 238 251922 := join (a:=224) (n:=128) (m:=110) (z:=(-17675)) (w:=269597) p2579x7_11 p2579x11_15
private theorem p2579x0_15 : Sum (page 2579) 0 462 95798 := join (a:=0) (n:=224) (m:=238) (z:=(-156124)) (w:=251922) p2579x0_7 p2579x7_15
private theorem r2579 : Mixed 2579 2580 := rect_one (certify (K:=819) (blocks:=462) (s:=(-6526)) (t:=95798) (by decide +kernel) s2579x0_5 p2579x0_15 (by decide +kernel))
private theorem g2579 : Mixed 2580 2591 := from_sparse (skip_interval (n:=11) (w:=0x80604068080a08048083a04) (by decide +kernel))
private theorem s2591x0_1 : Sum (candidate 2591) 1 192 (-3484) := checked (by decide +kernel)
private theorem s2591x1_2 : Sum (candidate 2591) 193 192 7807 := checked (by decide +kernel)
private theorem s2591x0_2 : Sum (candidate 2591) 1 384 4323 := join (a:=1) (n:=192) (m:=192) (z:=(-3484)) (w:=7807) s2591x0_1 s2591x1_2
private theorem s2591x2_3 : Sum (candidate 2591) 385 192 (-760) := checked (by decide +kernel)
private theorem s2591x3_4 : Sum (candidate 2591) 577 192 (-10709) := checked (by decide +kernel)
private theorem s2591x4_5 : Sum (candidate 2591) 769 49 809 := checked (by decide +kernel)
private theorem s2591x3_5 : Sum (candidate 2591) 577 241 (-9900) := join (a:=577) (n:=192) (m:=49) (z:=(-10709)) (w:=809) s2591x3_4 s2591x4_5
private theorem s2591x2_5 : Sum (candidate 2591) 385 433 (-10660) := join (a:=385) (n:=192) (m:=241) (z:=(-760)) (w:=(-9900)) s2591x2_3 s2591x3_5
private theorem s2591x0_5 : Sum (candidate 2591) 1 817 (-6337) := join (a:=1) (n:=384) (m:=433) (z:=4323) (w:=(-10660)) s2591x0_2 s2591x2_5
private theorem p2591x0_1 : Sum (page 2591) 0 32 355544 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2591x1_2 : Sum (page 2591) 32 32 (-286551) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2591x2_3 : Sum (page 2591) 64 32 (-366026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2591x1_3 : Sum (page 2591) 32 64 (-652577) := join (a:=32) (n:=32) (m:=32) (z:=(-286551)) (w:=(-366026)) p2591x1_2 p2591x2_3
private theorem p2591x0_3 : Sum (page 2591) 0 96 (-297033) := join (a:=0) (n:=32) (m:=64) (z:=355544) (w:=(-652577)) p2591x0_1 p2591x1_3
private theorem p2591x3_4 : Sum (page 2591) 96 32 259655 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2591x4_5 : Sum (page 2591) 128 32 38620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2591x3_5 : Sum (page 2591) 96 64 298275 := join (a:=96) (n:=32) (m:=32) (z:=259655) (w:=38620) p2591x3_4 p2591x4_5
private theorem p2591x5_6 : Sum (page 2591) 160 32 12563 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2591x6_7 : Sum (page 2591) 192 32 (-169105) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2591x5_7 : Sum (page 2591) 160 64 (-156542) := join (a:=160) (n:=32) (m:=32) (z:=12563) (w:=(-169105)) p2591x5_6 p2591x6_7
private theorem p2591x3_7 : Sum (page 2591) 96 128 141733 := join (a:=96) (n:=64) (m:=64) (z:=298275) (w:=(-156542)) p2591x3_5 p2591x5_7
private theorem p2591x0_7 : Sum (page 2591) 0 224 (-155300) := join (a:=0) (n:=96) (m:=128) (z:=(-297033)) (w:=141733) p2591x0_3 p2591x3_7
private theorem p2591x7_8 : Sum (page 2591) 224 32 186617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2591x8_9 : Sum (page 2591) 256 32 151503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2591x7_9 : Sum (page 2591) 224 64 338120 := join (a:=224) (n:=32) (m:=32) (z:=186617) (w:=151503) p2591x7_8 p2591x8_9
private theorem p2591x9_10 : Sum (page 2591) 288 32 (-268855) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2591x10_11 : Sum (page 2591) 320 32 (-86829) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2591x9_11 : Sum (page 2591) 288 64 (-355684) := join (a:=288) (n:=32) (m:=32) (z:=(-268855)) (w:=(-86829)) p2591x9_10 p2591x10_11
private theorem p2591x7_11 : Sum (page 2591) 224 128 (-17564) := join (a:=224) (n:=64) (m:=64) (z:=338120) (w:=(-355684)) p2591x7_9 p2591x9_11
private theorem p2591x11_12 : Sum (page 2591) 352 32 161530 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2591x12_13 : Sum (page 2591) 384 32 123510 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2591x11_13 : Sum (page 2591) 352 64 285040 := join (a:=352) (n:=32) (m:=32) (z:=161530) (w:=123510) p2591x11_12 p2591x12_13
private theorem p2591x13_14 : Sum (page 2591) 416 32 (-3869) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2591x14_15 : Sum (page 2591) 448 13 (-15367) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2591x13_15 : Sum (page 2591) 416 45 (-19236) := join (a:=416) (n:=32) (m:=13) (z:=(-3869)) (w:=(-15367)) p2591x13_14 p2591x14_15
private theorem p2591x11_15 : Sum (page 2591) 352 109 265804 := join (a:=352) (n:=64) (m:=45) (z:=285040) (w:=(-19236)) p2591x11_13 p2591x13_15
private theorem p2591x7_15 : Sum (page 2591) 224 237 248240 := join (a:=224) (n:=128) (m:=109) (z:=(-17564)) (w:=265804) p2591x7_11 p2591x11_15
private theorem p2591x0_15 : Sum (page 2591) 0 461 92940 := join (a:=0) (n:=224) (m:=237) (z:=(-155300)) (w:=248240) p2591x0_7 p2591x7_15
private theorem r2591 : Mixed 2591 2592 := rect_one (certify (K:=817) (blocks:=461) (s:=(-6337)) (t:=92940) (by decide +kernel) s2591x0_5 p2591x0_15 (by decide +kernel))
private theorem g2591 : Mixed 2592 2593 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s2593x0_1 : Sum (candidate 2593) 1 192 (-3772) := checked (by decide +kernel)
private theorem s2593x1_2 : Sum (candidate 2593) 193 192 7927 := checked (by decide +kernel)
private theorem s2593x0_2 : Sum (candidate 2593) 1 384 4155 := join (a:=1) (n:=192) (m:=192) (z:=(-3772)) (w:=7927) s2593x0_1 s2593x1_2
private theorem s2593x2_3 : Sum (candidate 2593) 385 192 (-534) := checked (by decide +kernel)
private theorem s2593x3_4 : Sum (candidate 2593) 577 192 (-10898) := checked (by decide +kernel)
private theorem s2593x4_5 : Sum (candidate 2593) 769 48 775 := checked (by decide +kernel)
private theorem s2593x3_5 : Sum (candidate 2593) 577 240 (-10123) := join (a:=577) (n:=192) (m:=48) (z:=(-10898)) (w:=775) s2593x3_4 s2593x4_5
private theorem s2593x2_5 : Sum (candidate 2593) 385 432 (-10657) := join (a:=385) (n:=192) (m:=240) (z:=(-534)) (w:=(-10123)) s2593x2_3 s2593x3_5
private theorem s2593x0_5 : Sum (candidate 2593) 1 816 (-6502) := join (a:=1) (n:=384) (m:=432) (z:=4155) (w:=(-10657)) s2593x0_2 s2593x2_5
private theorem p2593x0_1 : Sum (page 2593) 0 32 355282 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2593x1_2 : Sum (page 2593) 32 32 (-286307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2593x2_3 : Sum (page 2593) 64 32 (-365767) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2593x1_3 : Sum (page 2593) 32 64 (-652074) := join (a:=32) (n:=32) (m:=32) (z:=(-286307)) (w:=(-365767)) p2593x1_2 p2593x2_3
private theorem p2593x0_3 : Sum (page 2593) 0 96 (-296792) := join (a:=0) (n:=32) (m:=64) (z:=355282) (w:=(-652074)) p2593x0_1 p2593x1_3
private theorem p2593x3_4 : Sum (page 2593) 96 32 259446 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2593x4_5 : Sum (page 2593) 128 32 38574 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2593x3_5 : Sum (page 2593) 96 64 298020 := join (a:=96) (n:=32) (m:=32) (z:=259446) (w:=38574) p2593x3_4 p2593x4_5
private theorem p2593x5_6 : Sum (page 2593) 160 32 12450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2593x6_7 : Sum (page 2593) 192 32 (-168972) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2593x5_7 : Sum (page 2593) 160 64 (-156522) := join (a:=160) (n:=32) (m:=32) (z:=12450) (w:=(-168972)) p2593x5_6 p2593x6_7
private theorem p2593x3_7 : Sum (page 2593) 96 128 141498 := join (a:=96) (n:=64) (m:=64) (z:=298020) (w:=(-156522)) p2593x3_5 p2593x5_7
private theorem p2593x0_7 : Sum (page 2593) 0 224 (-155294) := join (a:=0) (n:=96) (m:=128) (z:=(-296792)) (w:=141498) p2593x0_3 p2593x3_7
private theorem p2593x7_8 : Sum (page 2593) 224 32 186525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2593x8_9 : Sum (page 2593) 256 32 151369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2593x7_9 : Sum (page 2593) 224 64 337894 := join (a:=224) (n:=32) (m:=32) (z:=186525) (w:=151369) p2593x7_8 p2593x8_9
private theorem p2593x9_10 : Sum (page 2593) 288 32 (-268644) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2593x10_11 : Sum (page 2593) 320 32 (-86775) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2593x9_11 : Sum (page 2593) 288 64 (-355419) := join (a:=288) (n:=32) (m:=32) (z:=(-268644)) (w:=(-86775)) p2593x9_10 p2593x10_11
private theorem p2593x7_11 : Sum (page 2593) 224 128 (-17525) := join (a:=224) (n:=64) (m:=64) (z:=337894) (w:=(-355419)) p2593x7_9 p2593x9_11
private theorem p2593x11_12 : Sum (page 2593) 352 32 161590 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2593x12_13 : Sum (page 2593) 384 32 123437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2593x11_13 : Sum (page 2593) 352 64 285027 := join (a:=352) (n:=32) (m:=32) (z:=161590) (w:=123437) p2593x11_12 p2593x12_13
private theorem p2593x13_14 : Sum (page 2593) 416 32 (-3840) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2593x14_15 : Sum (page 2593) 448 13 (-15369) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2593x13_15 : Sum (page 2593) 416 45 (-19209) := join (a:=416) (n:=32) (m:=13) (z:=(-3840)) (w:=(-15369)) p2593x13_14 p2593x14_15
private theorem p2593x11_15 : Sum (page 2593) 352 109 265818 := join (a:=352) (n:=64) (m:=45) (z:=285027) (w:=(-19209)) p2593x11_13 p2593x13_15
private theorem p2593x7_15 : Sum (page 2593) 224 237 248293 := join (a:=224) (n:=128) (m:=109) (z:=(-17525)) (w:=265818) p2593x7_11 p2593x11_15
private theorem p2593x0_15 : Sum (page 2593) 0 461 92999 := join (a:=0) (n:=224) (m:=237) (z:=(-155294)) (w:=248293) p2593x0_7 p2593x7_15
private theorem r2593 : Mixed 2593 2594 := rect_one (certify (K:=816) (blocks:=461) (s:=(-6502)) (t:=92999) (by decide +kernel) s2593x0_5 p2593x0_15 (by decide +kernel))
private theorem g2593 : Mixed 2594 2609 := from_sparse (skip_interval (n:=15) (w:=0x400602028102602048202e02188100602) (by decide +kernel))
private theorem s2609x0_1 : Sum (candidate 2609) 1 192 (-3909) := checked (by decide +kernel)
private theorem s2609x1_2 : Sum (candidate 2609) 193 192 8266 := checked (by decide +kernel)
private theorem s2609x0_2 : Sum (candidate 2609) 1 384 4357 := join (a:=1) (n:=192) (m:=192) (z:=(-3909)) (w:=8266) s2609x0_1 s2609x1_2
private theorem s2609x2_3 : Sum (candidate 2609) 385 192 (-324) := checked (by decide +kernel)
private theorem s2609x3_4 : Sum (candidate 2609) 577 192 (-11555) := checked (by decide +kernel)
private theorem s2609x4_5 : Sum (candidate 2609) 769 47 1393 := checked (by decide +kernel)
private theorem s2609x3_5 : Sum (candidate 2609) 577 239 (-10162) := join (a:=577) (n:=192) (m:=47) (z:=(-11555)) (w:=1393) s2609x3_4 s2609x4_5
private theorem s2609x2_5 : Sum (candidate 2609) 385 431 (-10486) := join (a:=385) (n:=192) (m:=239) (z:=(-324)) (w:=(-10162)) s2609x2_3 s2609x3_5
private theorem s2609x0_5 : Sum (candidate 2609) 1 815 (-6129) := join (a:=1) (n:=384) (m:=431) (z:=4357) (w:=(-10486)) s2609x0_2 s2609x2_5
private theorem p2609x0_1 : Sum (page 2609) 0 32 353128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2609x1_2 : Sum (page 2609) 32 32 (-284473) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2609x2_3 : Sum (page 2609) 64 32 (-363565) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2609x1_3 : Sum (page 2609) 32 64 (-648038) := join (a:=32) (n:=32) (m:=32) (z:=(-284473)) (w:=(-363565)) p2609x1_2 p2609x2_3
private theorem p2609x0_3 : Sum (page 2609) 0 96 (-294910) := join (a:=0) (n:=32) (m:=64) (z:=353128) (w:=(-648038)) p2609x0_1 p2609x1_3
private theorem p2609x3_4 : Sum (page 2609) 96 32 257851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2609x4_5 : Sum (page 2609) 128 32 38375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2609x3_5 : Sum (page 2609) 96 64 296226 := join (a:=96) (n:=32) (m:=32) (z:=257851) (w:=38375) p2609x3_4 p2609x4_5
private theorem p2609x5_6 : Sum (page 2609) 160 32 12420 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2609x6_7 : Sum (page 2609) 192 32 (-167938) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2609x5_7 : Sum (page 2609) 160 64 (-155518) := join (a:=160) (n:=32) (m:=32) (z:=12420) (w:=(-167938)) p2609x5_6 p2609x6_7
private theorem p2609x3_7 : Sum (page 2609) 96 128 140708 := join (a:=96) (n:=64) (m:=64) (z:=296226) (w:=(-155518)) p2609x3_5 p2609x5_7
private theorem p2609x0_7 : Sum (page 2609) 0 224 (-154202) := join (a:=0) (n:=96) (m:=128) (z:=(-294910)) (w:=140708) p2609x0_3 p2609x3_7
private theorem p2609x7_8 : Sum (page 2609) 224 32 185432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2609x8_9 : Sum (page 2609) 256 32 150449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2609x7_9 : Sum (page 2609) 224 64 335881 := join (a:=224) (n:=32) (m:=32) (z:=185432) (w:=150449) p2609x7_8 p2609x8_9
private theorem p2609x9_10 : Sum (page 2609) 288 32 (-267017) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2609x10_11 : Sum (page 2609) 320 32 (-86186) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2609x9_11 : Sum (page 2609) 288 64 (-353203) := join (a:=288) (n:=32) (m:=32) (z:=(-267017)) (w:=(-86186)) p2609x9_10 p2609x10_11
private theorem p2609x7_11 : Sum (page 2609) 224 128 (-17322) := join (a:=224) (n:=64) (m:=64) (z:=335881) (w:=(-353203)) p2609x7_9 p2609x9_11
private theorem p2609x11_12 : Sum (page 2609) 352 32 160444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2609x12_13 : Sum (page 2609) 384 32 122638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2609x11_13 : Sum (page 2609) 352 64 283082 := join (a:=352) (n:=32) (m:=32) (z:=160444) (w:=122638) p2609x11_12 p2609x12_13
private theorem p2609x13_14 : Sum (page 2609) 416 32 (-3776) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2609x14_15 : Sum (page 2609) 448 11 7558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2609x13_15 : Sum (page 2609) 416 43 3782 := join (a:=416) (n:=32) (m:=11) (z:=(-3776)) (w:=7558) p2609x13_14 p2609x14_15
private theorem p2609x11_15 : Sum (page 2609) 352 107 286864 := join (a:=352) (n:=64) (m:=43) (z:=283082) (w:=3782) p2609x11_13 p2609x13_15
private theorem p2609x7_15 : Sum (page 2609) 224 235 269542 := join (a:=224) (n:=128) (m:=107) (z:=(-17322)) (w:=286864) p2609x7_11 p2609x11_15
private theorem p2609x0_15 : Sum (page 2609) 0 459 115340 := join (a:=0) (n:=224) (m:=235) (z:=(-154202)) (w:=269542) p2609x0_7 p2609x7_15
private theorem r2609 : Mixed 2609 2610 := rect_one (certify (K:=815) (blocks:=459) (s:=(-6129)) (t:=115340) (by decide +kernel) s2609x0_5 p2609x0_15 (by decide +kernel))
private theorem g2609 : Mixed 2610 2617 := from_sparse (skip_interval (n:=7) (w:=0x200a02018100e02) (by decide +kernel))
private theorem s2617x0_1 : Sum (candidate 2617) 1 192 (-4147) := checked (by decide +kernel)
private theorem s2617x1_2 : Sum (candidate 2617) 193 192 9375 := checked (by decide +kernel)
private theorem s2617x0_2 : Sum (candidate 2617) 1 384 5228 := join (a:=1) (n:=192) (m:=192) (z:=(-4147)) (w:=9375) s2617x0_1 s2617x1_2
private theorem s2617x2_3 : Sum (candidate 2617) 385 192 (-483) := checked (by decide +kernel)
private theorem s2617x3_4 : Sum (candidate 2617) 577 192 (-12047) := checked (by decide +kernel)
private theorem s2617x4_5 : Sum (candidate 2617) 769 44 1310 := checked (by decide +kernel)
private theorem s2617x3_5 : Sum (candidate 2617) 577 236 (-10737) := join (a:=577) (n:=192) (m:=44) (z:=(-12047)) (w:=1310) s2617x3_4 s2617x4_5
private theorem s2617x2_5 : Sum (candidate 2617) 385 428 (-11220) := join (a:=385) (n:=192) (m:=236) (z:=(-483)) (w:=(-10737)) s2617x2_3 s2617x3_5
private theorem s2617x0_5 : Sum (candidate 2617) 1 812 (-5992) := join (a:=1) (n:=384) (m:=428) (z:=5228) (w:=(-11220)) s2617x0_2 s2617x2_5
private theorem p2617x0_1 : Sum (page 2617) 0 32 352019 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2617x1_2 : Sum (page 2617) 32 32 (-283663) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2617x2_3 : Sum (page 2617) 64 32 (-362426) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2617x1_3 : Sum (page 2617) 32 64 (-646089) := join (a:=32) (n:=32) (m:=32) (z:=(-283663)) (w:=(-362426)) p2617x1_2 p2617x2_3
private theorem p2617x0_3 : Sum (page 2617) 0 96 (-294070) := join (a:=0) (n:=32) (m:=64) (z:=352019) (w:=(-646089)) p2617x0_1 p2617x1_3
private theorem p2617x3_4 : Sum (page 2617) 96 32 257087 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2617x4_5 : Sum (page 2617) 128 32 38145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2617x3_5 : Sum (page 2617) 96 64 295232 := join (a:=96) (n:=32) (m:=32) (z:=257087) (w:=38145) p2617x3_4 p2617x4_5
private theorem p2617x5_6 : Sum (page 2617) 160 32 12340 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2617x6_7 : Sum (page 2617) 192 32 (-167439) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2617x5_7 : Sum (page 2617) 160 64 (-155099) := join (a:=160) (n:=32) (m:=32) (z:=12340) (w:=(-167439)) p2617x5_6 p2617x6_7
private theorem p2617x3_7 : Sum (page 2617) 96 128 140133 := join (a:=96) (n:=64) (m:=64) (z:=295232) (w:=(-155099)) p2617x3_5 p2617x5_7
private theorem p2617x0_7 : Sum (page 2617) 0 224 (-153937) := join (a:=0) (n:=96) (m:=128) (z:=(-294070)) (w:=140133) p2617x0_3 p2617x3_7
private theorem p2617x7_8 : Sum (page 2617) 224 32 184756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2617x8_9 : Sum (page 2617) 256 32 149978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2617x7_9 : Sum (page 2617) 224 64 334734 := join (a:=224) (n:=32) (m:=32) (z:=184756) (w:=149978) p2617x7_8 p2617x8_9
private theorem p2617x9_10 : Sum (page 2617) 288 32 (-266163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2617x10_11 : Sum (page 2617) 320 32 (-85807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2617x9_11 : Sum (page 2617) 288 64 (-351970) := join (a:=288) (n:=32) (m:=32) (z:=(-266163)) (w:=(-85807)) p2617x9_10 p2617x10_11
private theorem p2617x7_11 : Sum (page 2617) 224 128 (-17236) := join (a:=224) (n:=64) (m:=64) (z:=334734) (w:=(-351970)) p2617x7_9 p2617x9_11
private theorem p2617x11_12 : Sum (page 2617) 352 32 159991 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2617x12_13 : Sum (page 2617) 384 32 122287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2617x11_13 : Sum (page 2617) 352 64 282278 := join (a:=352) (n:=32) (m:=32) (z:=159991) (w:=122287) p2617x11_12 p2617x12_13
private theorem p2617x13_14 : Sum (page 2617) 416 32 (-3830) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2617x14_15 : Sum (page 2617) 448 11 7526 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2617x13_15 : Sum (page 2617) 416 43 3696 := join (a:=416) (n:=32) (m:=11) (z:=(-3830)) (w:=7526) p2617x13_14 p2617x14_15
private theorem p2617x11_15 : Sum (page 2617) 352 107 285974 := join (a:=352) (n:=64) (m:=43) (z:=282278) (w:=3696) p2617x11_13 p2617x13_15
private theorem p2617x7_15 : Sum (page 2617) 224 235 268738 := join (a:=224) (n:=128) (m:=107) (z:=(-17236)) (w:=285974) p2617x7_11 p2617x11_15
private theorem p2617x0_15 : Sum (page 2617) 0 459 114801 := join (a:=0) (n:=224) (m:=235) (z:=(-153937)) (w:=268738) p2617x0_7 p2617x7_15
private theorem r2617 : Mixed 2617 2618 := rect_one (certify (K:=812) (blocks:=459) (s:=(-5992)) (t:=114801) (by decide +kernel) s2617x0_5 p2617x0_15 (by decide +kernel))
private theorem g2617 : Mixed 2618 2621 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s2621x0_1 : Sum (candidate 2621) 1 192 (-3869) := checked (by decide +kernel)
private theorem s2621x1_2 : Sum (candidate 2621) 193 192 8824 := checked (by decide +kernel)
private theorem s2621x0_2 : Sum (candidate 2621) 1 384 4955 := join (a:=1) (n:=192) (m:=192) (z:=(-3869)) (w:=8824) s2621x0_1 s2621x1_2
private theorem s2621x2_3 : Sum (candidate 2621) 385 192 (-371) := checked (by decide +kernel)
private theorem s2621x3_4 : Sum (candidate 2621) 577 192 (-12122) := checked (by decide +kernel)
private theorem s2621x4_5 : Sum (candidate 2621) 769 45 1628 := checked (by decide +kernel)
private theorem s2621x3_5 : Sum (candidate 2621) 577 237 (-10494) := join (a:=577) (n:=192) (m:=45) (z:=(-12122)) (w:=1628) s2621x3_4 s2621x4_5
private theorem s2621x2_5 : Sum (candidate 2621) 385 429 (-10865) := join (a:=385) (n:=192) (m:=237) (z:=(-371)) (w:=(-10494)) s2621x2_3 s2621x3_5
private theorem s2621x0_5 : Sum (candidate 2621) 1 813 (-5910) := join (a:=1) (n:=384) (m:=429) (z:=4955) (w:=(-10865)) s2621x0_2 s2621x2_5
private theorem p2621x0_1 : Sum (page 2621) 0 32 351522 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2621x1_2 : Sum (page 2621) 32 32 (-283304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2621x2_3 : Sum (page 2621) 64 32 (-361886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2621x1_3 : Sum (page 2621) 32 64 (-645190) := join (a:=32) (n:=32) (m:=32) (z:=(-283304)) (w:=(-361886)) p2621x1_2 p2621x2_3
private theorem p2621x0_3 : Sum (page 2621) 0 96 (-293668) := join (a:=0) (n:=32) (m:=64) (z:=351522) (w:=(-645190)) p2621x0_1 p2621x1_3
private theorem p2621x3_4 : Sum (page 2621) 96 32 256658 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2621x4_5 : Sum (page 2621) 128 32 38126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2621x3_5 : Sum (page 2621) 96 64 294784 := join (a:=96) (n:=32) (m:=32) (z:=256658) (w:=38126) p2621x3_4 p2621x4_5
private theorem p2621x5_6 : Sum (page 2621) 160 32 12344 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2621x6_7 : Sum (page 2621) 192 32 (-167139) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2621x5_7 : Sum (page 2621) 160 64 (-154795) := join (a:=160) (n:=32) (m:=32) (z:=12344) (w:=(-167139)) p2621x5_6 p2621x6_7
private theorem p2621x3_7 : Sum (page 2621) 96 128 139989 := join (a:=96) (n:=64) (m:=64) (z:=294784) (w:=(-154795)) p2621x3_5 p2621x5_7
private theorem p2621x0_7 : Sum (page 2621) 0 224 (-153679) := join (a:=0) (n:=96) (m:=128) (z:=(-293668)) (w:=139989) p2621x0_3 p2621x3_7
private theorem p2621x7_8 : Sum (page 2621) 224 32 184545 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2621x8_9 : Sum (page 2621) 256 32 149733 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2621x7_9 : Sum (page 2621) 224 64 334278 := join (a:=224) (n:=32) (m:=32) (z:=184545) (w:=149733) p2621x7_8 p2621x8_9
private theorem p2621x9_10 : Sum (page 2621) 288 32 (-265820) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2621x10_11 : Sum (page 2621) 320 32 (-85697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2621x9_11 : Sum (page 2621) 288 64 (-351517) := join (a:=288) (n:=32) (m:=32) (z:=(-265820)) (w:=(-85697)) p2621x9_10 p2621x10_11
private theorem p2621x7_11 : Sum (page 2621) 224 128 (-17239) := join (a:=224) (n:=64) (m:=64) (z:=334278) (w:=(-351517)) p2621x7_9 p2621x9_11
private theorem p2621x11_12 : Sum (page 2621) 352 32 159826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2621x12_13 : Sum (page 2621) 384 32 122140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2621x11_13 : Sum (page 2621) 352 64 281966 := join (a:=352) (n:=32) (m:=32) (z:=159826) (w:=122140) p2621x11_12 p2621x12_13
private theorem p2621x13_14 : Sum (page 2621) 416 32 (-3744) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2621x14_15 : Sum (page 2621) 448 10 4297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2621x13_15 : Sum (page 2621) 416 42 553 := join (a:=416) (n:=32) (m:=10) (z:=(-3744)) (w:=4297) p2621x13_14 p2621x14_15
private theorem p2621x11_15 : Sum (page 2621) 352 106 282519 := join (a:=352) (n:=64) (m:=42) (z:=281966) (w:=553) p2621x11_13 p2621x13_15
private theorem p2621x7_15 : Sum (page 2621) 224 234 265280 := join (a:=224) (n:=128) (m:=106) (z:=(-17239)) (w:=282519) p2621x7_11 p2621x11_15
private theorem p2621x0_15 : Sum (page 2621) 0 458 111601 := join (a:=0) (n:=224) (m:=234) (z:=(-153679)) (w:=265280) p2621x0_7 p2621x7_15
private theorem r2621 : Mixed 2621 2622 := rect_one (certify (K:=813) (blocks:=458) (s:=(-5910)) (t:=111601) (by decide +kernel) s2621x0_5 p2621x0_15 (by decide +kernel))
private theorem g2621 : Mixed 2622 2633 := from_sparse (skip_interval (n:=11) (w:=0x200602058104a02018a45602) (by decide +kernel))
private theorem s2633x0_1 : Sum (candidate 2633) 1 192 (-4146) := checked (by decide +kernel)
private theorem s2633x1_2 : Sum (candidate 2633) 193 192 9424 := checked (by decide +kernel)
private theorem s2633x0_2 : Sum (candidate 2633) 1 384 5278 := join (a:=1) (n:=192) (m:=192) (z:=(-4146)) (w:=9424) s2633x0_1 s2633x1_2
private theorem s2633x2_3 : Sum (candidate 2633) 385 192 (-205) := checked (by decide +kernel)
private theorem s2633x3_4 : Sum (candidate 2633) 577 192 (-12582) := checked (by decide +kernel)
private theorem s2633x4_5 : Sum (candidate 2633) 769 43 2016 := checked (by decide +kernel)
private theorem s2633x3_5 : Sum (candidate 2633) 577 235 (-10566) := join (a:=577) (n:=192) (m:=43) (z:=(-12582)) (w:=2016) s2633x3_4 s2633x4_5
private theorem s2633x2_5 : Sum (candidate 2633) 385 427 (-10771) := join (a:=385) (n:=192) (m:=235) (z:=(-205)) (w:=(-10566)) s2633x2_3 s2633x3_5
private theorem s2633x0_5 : Sum (candidate 2633) 1 811 (-5493) := join (a:=1) (n:=384) (m:=427) (z:=5278) (w:=(-10771)) s2633x0_2 s2633x2_5
private theorem p2633x0_1 : Sum (page 2633) 0 32 349866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2633x1_2 : Sum (page 2633) 32 32 (-281919) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2633x2_3 : Sum (page 2633) 64 32 (-360225) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2633x1_3 : Sum (page 2633) 32 64 (-642144) := join (a:=32) (n:=32) (m:=32) (z:=(-281919)) (w:=(-360225)) p2633x1_2 p2633x2_3
private theorem p2633x0_3 : Sum (page 2633) 0 96 (-292278) := join (a:=0) (n:=32) (m:=64) (z:=349866) (w:=(-642144)) p2633x0_1 p2633x1_3
private theorem p2633x3_4 : Sum (page 2633) 96 32 255510 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2633x4_5 : Sum (page 2633) 128 32 37927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2633x3_5 : Sum (page 2633) 96 64 293437 := join (a:=96) (n:=32) (m:=32) (z:=255510) (w:=37927) p2633x3_4 p2633x4_5
private theorem p2633x5_6 : Sum (page 2633) 160 32 12303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2633x6_7 : Sum (page 2633) 192 32 (-166363) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2633x5_7 : Sum (page 2633) 160 64 (-154060) := join (a:=160) (n:=32) (m:=32) (z:=12303) (w:=(-166363)) p2633x5_6 p2633x6_7
private theorem p2633x3_7 : Sum (page 2633) 96 128 139377 := join (a:=96) (n:=64) (m:=64) (z:=293437) (w:=(-154060)) p2633x3_5 p2633x5_7
private theorem p2633x0_7 : Sum (page 2633) 0 224 (-152901) := join (a:=0) (n:=96) (m:=128) (z:=(-292278)) (w:=139377) p2633x0_3 p2633x3_7
private theorem p2633x7_8 : Sum (page 2633) 224 32 183603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2633x8_9 : Sum (page 2633) 256 32 149040 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2633x7_9 : Sum (page 2633) 224 64 332643 := join (a:=224) (n:=32) (m:=32) (z:=183603) (w:=149040) p2633x7_8 p2633x8_9
private theorem p2633x9_10 : Sum (page 2633) 288 32 (-264602) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2633x10_11 : Sum (page 2633) 320 32 (-85271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2633x9_11 : Sum (page 2633) 288 64 (-349873) := join (a:=288) (n:=32) (m:=32) (z:=(-264602)) (w:=(-85271)) p2633x9_10 p2633x10_11
private theorem p2633x7_11 : Sum (page 2633) 224 128 (-17230) := join (a:=224) (n:=64) (m:=64) (z:=332643) (w:=(-349873)) p2633x7_9 p2633x9_11
private theorem p2633x11_12 : Sum (page 2633) 352 32 158953 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2633x12_13 : Sum (page 2633) 384 32 121571 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2633x11_13 : Sum (page 2633) 352 64 280524 := join (a:=352) (n:=32) (m:=32) (z:=158953) (w:=121571) p2633x11_12 p2633x12_13
private theorem p2633x13_14 : Sum (page 2633) 416 32 (-3724) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2633x14_15 : Sum (page 2633) 448 9 13987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2633x13_15 : Sum (page 2633) 416 41 10263 := join (a:=416) (n:=32) (m:=9) (z:=(-3724)) (w:=13987) p2633x13_14 p2633x14_15
private theorem p2633x11_15 : Sum (page 2633) 352 105 290787 := join (a:=352) (n:=64) (m:=41) (z:=280524) (w:=10263) p2633x11_13 p2633x13_15
private theorem p2633x7_15 : Sum (page 2633) 224 233 273557 := join (a:=224) (n:=128) (m:=105) (z:=(-17230)) (w:=290787) p2633x7_11 p2633x11_15
private theorem p2633x0_15 : Sum (page 2633) 0 457 120656 := join (a:=0) (n:=224) (m:=233) (z:=(-152901)) (w:=273557) p2633x0_7 p2633x7_15
private theorem r2633 : Mixed 2633 2634 := rect_one (certify (K:=811) (blocks:=457) (s:=(-5493)) (t:=120656) (by decide +kernel) s2633x0_5 p2633x0_15 (by decide +kernel))
private theorem g2633 : Mixed 2634 2647 := from_sparse (skip_interval (n:=13) (w:=0x2028100602098400e02048100a02) (by decide +kernel))
private theorem s2647x0_1 : Sum (candidate 2647) 1 192 (-4148) := checked (by decide +kernel)
private theorem s2647x1_2 : Sum (candidate 2647) 193 192 10042 := checked (by decide +kernel)
private theorem s2647x0_2 : Sum (candidate 2647) 1 384 5894 := join (a:=1) (n:=192) (m:=192) (z:=(-4148)) (w:=10042) s2647x0_1 s2647x1_2
private theorem s2647x2_3 : Sum (candidate 2647) 385 192 (-194) := checked (by decide +kernel)
private theorem s2647x3_4 : Sum (candidate 2647) 577 192 (-13054) := checked (by decide +kernel)
private theorem s2647x4_5 : Sum (candidate 2647) 769 41 2301 := checked (by decide +kernel)
private theorem s2647x3_5 : Sum (candidate 2647) 577 233 (-10753) := join (a:=577) (n:=192) (m:=41) (z:=(-13054)) (w:=2301) s2647x3_4 s2647x4_5
private theorem s2647x2_5 : Sum (candidate 2647) 385 425 (-10947) := join (a:=385) (n:=192) (m:=233) (z:=(-194)) (w:=(-10753)) s2647x2_3 s2647x3_5
private theorem s2647x0_5 : Sum (candidate 2647) 1 809 (-5053) := join (a:=1) (n:=384) (m:=425) (z:=5894) (w:=(-10947)) s2647x0_2 s2647x2_5
private theorem p2647x0_1 : Sum (page 2647) 0 32 348020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2647x1_2 : Sum (page 2647) 32 32 (-280479) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2647x2_3 : Sum (page 2647) 64 32 (-358269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2647x1_3 : Sum (page 2647) 32 64 (-638748) := join (a:=32) (n:=32) (m:=32) (z:=(-280479)) (w:=(-358269)) p2647x1_2 p2647x2_3
private theorem p2647x0_3 : Sum (page 2647) 0 96 (-290728) := join (a:=0) (n:=32) (m:=64) (z:=348020) (w:=(-638748)) p2647x0_1 p2647x1_3
private theorem p2647x3_4 : Sum (page 2647) 96 32 254133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2647x4_5 : Sum (page 2647) 128 32 37735 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2647x3_5 : Sum (page 2647) 96 64 291868 := join (a:=96) (n:=32) (m:=32) (z:=254133) (w:=37735) p2647x3_4 p2647x4_5
private theorem p2647x5_6 : Sum (page 2647) 160 32 12204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2647x6_7 : Sum (page 2647) 192 32 (-165443) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2647x5_7 : Sum (page 2647) 160 64 (-153239) := join (a:=160) (n:=32) (m:=32) (z:=12204) (w:=(-165443)) p2647x5_6 p2647x6_7
private theorem p2647x3_7 : Sum (page 2647) 96 128 138629 := join (a:=96) (n:=64) (m:=64) (z:=291868) (w:=(-153239)) p2647x3_5 p2647x5_7
private theorem p2647x0_7 : Sum (page 2647) 0 224 (-152099) := join (a:=0) (n:=96) (m:=128) (z:=(-290728)) (w:=138629) p2647x0_3 p2647x3_7
private theorem p2647x7_8 : Sum (page 2647) 224 32 182697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2647x8_9 : Sum (page 2647) 256 32 148329 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2647x7_9 : Sum (page 2647) 224 64 331026 := join (a:=224) (n:=32) (m:=32) (z:=182697) (w:=148329) p2647x7_8 p2647x8_9
private theorem p2647x9_10 : Sum (page 2647) 288 32 (-263239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2647x10_11 : Sum (page 2647) 320 32 (-84913) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2647x9_11 : Sum (page 2647) 288 64 (-348152) := join (a:=288) (n:=32) (m:=32) (z:=(-263239)) (w:=(-84913)) p2647x9_10 p2647x10_11
private theorem p2647x7_11 : Sum (page 2647) 224 128 (-17126) := join (a:=224) (n:=64) (m:=64) (z:=331026) (w:=(-348152)) p2647x7_9 p2647x9_11
private theorem p2647x11_12 : Sum (page 2647) 352 32 158159 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2647x12_13 : Sum (page 2647) 384 32 120908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2647x11_13 : Sum (page 2647) 352 64 279067 := join (a:=352) (n:=32) (m:=32) (z:=158159) (w:=120908) p2647x11_12 p2647x12_13
private theorem p2647x13_14 : Sum (page 2647) 416 32 (-3773) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2647x14_15 : Sum (page 2647) 448 8 39751 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2647x13_15 : Sum (page 2647) 416 40 35978 := join (a:=416) (n:=32) (m:=8) (z:=(-3773)) (w:=39751) p2647x13_14 p2647x14_15
private theorem p2647x11_15 : Sum (page 2647) 352 104 315045 := join (a:=352) (n:=64) (m:=40) (z:=279067) (w:=35978) p2647x11_13 p2647x13_15
private theorem p2647x7_15 : Sum (page 2647) 224 232 297919 := join (a:=224) (n:=128) (m:=104) (z:=(-17126)) (w:=315045) p2647x7_11 p2647x11_15
private theorem p2647x0_15 : Sum (page 2647) 0 456 145820 := join (a:=0) (n:=224) (m:=232) (z:=(-152099)) (w:=297919) p2647x0_7 p2647x7_15
private theorem r2647 : Mixed 2647 2648 := rect_one (certify (K:=809) (blocks:=456) (s:=(-5053)) (t:=145820) (by decide +kernel) s2647x0_5 p2647x0_15 (by decide +kernel))
private theorem g2647 : Mixed 2648 2657 := from_sparse (skip_interval (n:=9) (w:=0x20048080e04058080608) (by decide +kernel))
private theorem s2657x0_1 : Sum (candidate 2657) 1 192 (-4421) := checked (by decide +kernel)
private theorem s2657x1_2 : Sum (candidate 2657) 193 192 10450 := checked (by decide +kernel)
private theorem s2657x0_2 : Sum (candidate 2657) 1 384 6029 := join (a:=1) (n:=192) (m:=192) (z:=(-4421)) (w:=10450) s2657x0_1 s2657x1_2
private theorem s2657x2_3 : Sum (candidate 2657) 385 192 (-43) := checked (by decide +kernel)
private theorem s2657x3_4 : Sum (candidate 2657) 577 192 (-13285) := checked (by decide +kernel)
private theorem s2657x4_5 : Sum (candidate 2657) 769 39 2444 := checked (by decide +kernel)
private theorem s2657x3_5 : Sum (candidate 2657) 577 231 (-10841) := join (a:=577) (n:=192) (m:=39) (z:=(-13285)) (w:=2444) s2657x3_4 s2657x4_5
private theorem s2657x2_5 : Sum (candidate 2657) 385 423 (-10884) := join (a:=385) (n:=192) (m:=231) (z:=(-43)) (w:=(-10841)) s2657x2_3 s2657x3_5
private theorem s2657x0_5 : Sum (candidate 2657) 1 807 (-4855) := join (a:=1) (n:=384) (m:=423) (z:=6029) (w:=(-10884)) s2657x0_2 s2657x2_5
private theorem p2657x0_1 : Sum (page 2657) 0 32 346685 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2657x1_2 : Sum (page 2657) 32 32 (-279398) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2657x2_3 : Sum (page 2657) 64 32 (-356907) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2657x1_3 : Sum (page 2657) 32 64 (-636305) := join (a:=32) (n:=32) (m:=32) (z:=(-279398)) (w:=(-356907)) p2657x1_2 p2657x2_3
private theorem p2657x0_3 : Sum (page 2657) 0 96 (-289620) := join (a:=0) (n:=32) (m:=64) (z:=346685) (w:=(-636305)) p2657x0_1 p2657x1_3
private theorem p2657x3_4 : Sum (page 2657) 96 32 253203 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2657x4_5 : Sum (page 2657) 128 32 37632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2657x3_5 : Sum (page 2657) 96 64 290835 := join (a:=96) (n:=32) (m:=32) (z:=253203) (w:=37632) p2657x3_4 p2657x4_5
private theorem p2657x5_6 : Sum (page 2657) 160 32 12241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2657x6_7 : Sum (page 2657) 192 32 (-164865) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2657x5_7 : Sum (page 2657) 160 64 (-152624) := join (a:=160) (n:=32) (m:=32) (z:=12241) (w:=(-164865)) p2657x5_6 p2657x6_7
private theorem p2657x3_7 : Sum (page 2657) 96 128 138211 := join (a:=96) (n:=64) (m:=64) (z:=290835) (w:=(-152624)) p2657x3_5 p2657x5_7
private theorem p2657x0_7 : Sum (page 2657) 0 224 (-151409) := join (a:=0) (n:=96) (m:=128) (z:=(-289620)) (w:=138211) p2657x0_3 p2657x3_7
private theorem p2657x7_8 : Sum (page 2657) 224 32 182020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2657x8_9 : Sum (page 2657) 256 32 147707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2657x7_9 : Sum (page 2657) 224 64 329727 := join (a:=224) (n:=32) (m:=32) (z:=182020) (w:=147707) p2657x7_8 p2657x8_9
private theorem p2657x9_10 : Sum (page 2657) 288 32 (-262205) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2657x10_11 : Sum (page 2657) 320 32 (-84689) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2657x9_11 : Sum (page 2657) 288 64 (-346894) := join (a:=288) (n:=32) (m:=32) (z:=(-262205)) (w:=(-84689)) p2657x9_10 p2657x10_11
private theorem p2657x7_11 : Sum (page 2657) 224 128 (-17167) := join (a:=224) (n:=64) (m:=64) (z:=329727) (w:=(-346894)) p2657x7_9 p2657x9_11
private theorem p2657x11_12 : Sum (page 2657) 352 32 157540 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2657x12_13 : Sum (page 2657) 384 32 120446 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2657x11_13 : Sum (page 2657) 352 64 277986 := join (a:=352) (n:=32) (m:=32) (z:=157540) (w:=120446) p2657x11_12 p2657x12_13
private theorem p2657x13_14 : Sum (page 2657) 416 32 (-3724) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2657x14_15 : Sum (page 2657) 448 7 47658 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2657x13_15 : Sum (page 2657) 416 39 43934 := join (a:=416) (n:=32) (m:=7) (z:=(-3724)) (w:=47658) p2657x13_14 p2657x14_15
private theorem p2657x11_15 : Sum (page 2657) 352 103 321920 := join (a:=352) (n:=64) (m:=39) (z:=277986) (w:=43934) p2657x11_13 p2657x13_15
private theorem p2657x7_15 : Sum (page 2657) 224 231 304753 := join (a:=224) (n:=128) (m:=103) (z:=(-17167)) (w:=321920) p2657x7_11 p2657x11_15
private theorem p2657x0_15 : Sum (page 2657) 0 455 153344 := join (a:=0) (n:=224) (m:=231) (z:=(-151409)) (w:=304753) p2657x0_7 p2657x7_15
private theorem r2657 : Mixed 2657 2658 := rect_one (certify (K:=807) (blocks:=455) (s:=(-4855)) (t:=153344) (by decide +kernel) s2657x0_5 p2657x0_15 (by decide +kernel))
private theorem g2657 : Mixed 2658 2659 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s2659x0_1 : Sum (candidate 2659) 1 192 (-4559) := checked (by decide +kernel)
private theorem s2659x1_2 : Sum (candidate 2659) 193 192 10251 := checked (by decide +kernel)
private theorem s2659x0_2 : Sum (candidate 2659) 1 384 5692 := join (a:=1) (n:=192) (m:=192) (z:=(-4559)) (w:=10251) s2659x0_1 s2659x1_2
private theorem s2659x2_3 : Sum (candidate 2659) 385 192 178 := checked (by decide +kernel)
private theorem s2659x3_4 : Sum (candidate 2659) 577 192 (-13273) := checked (by decide +kernel)
private theorem s2659x4_5 : Sum (candidate 2659) 769 39 2590 := checked (by decide +kernel)
private theorem s2659x3_5 : Sum (candidate 2659) 577 231 (-10683) := join (a:=577) (n:=192) (m:=39) (z:=(-13273)) (w:=2590) s2659x3_4 s2659x4_5
private theorem s2659x2_5 : Sum (candidate 2659) 385 423 (-10505) := join (a:=385) (n:=192) (m:=231) (z:=178) (w:=(-10683)) s2659x2_3 s2659x3_5
private theorem s2659x0_5 : Sum (candidate 2659) 1 807 (-4813) := join (a:=1) (n:=384) (m:=423) (z:=5692) (w:=(-10505)) s2659x0_2 s2659x2_5
private theorem p2659x0_1 : Sum (page 2659) 0 32 346441 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2659x1_2 : Sum (page 2659) 32 32 (-279170) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2659x2_3 : Sum (page 2659) 64 32 (-356767) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2659x1_3 : Sum (page 2659) 32 64 (-635937) := join (a:=32) (n:=32) (m:=32) (z:=(-279170)) (w:=(-356767)) p2659x1_2 p2659x2_3
private theorem p2659x0_3 : Sum (page 2659) 0 96 (-289496) := join (a:=0) (n:=32) (m:=64) (z:=346441) (w:=(-635937)) p2659x0_1 p2659x1_3
private theorem p2659x3_4 : Sum (page 2659) 96 32 253046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2659x4_5 : Sum (page 2659) 128 32 37605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2659x3_5 : Sum (page 2659) 96 64 290651 := join (a:=96) (n:=32) (m:=32) (z:=253046) (w:=37605) p2659x3_4 p2659x4_5
private theorem p2659x5_6 : Sum (page 2659) 160 32 12195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2659x6_7 : Sum (page 2659) 192 32 (-164848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2659x5_7 : Sum (page 2659) 160 64 (-152653) := join (a:=160) (n:=32) (m:=32) (z:=12195) (w:=(-164848)) p2659x5_6 p2659x6_7
private theorem p2659x3_7 : Sum (page 2659) 96 128 137998 := join (a:=96) (n:=64) (m:=64) (z:=290651) (w:=(-152653)) p2659x3_5 p2659x5_7
private theorem p2659x0_7 : Sum (page 2659) 0 224 (-151498) := join (a:=0) (n:=96) (m:=128) (z:=(-289496)) (w:=137998) p2659x0_3 p2659x3_7
private theorem p2659x7_8 : Sum (page 2659) 224 32 181899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2659x8_9 : Sum (page 2659) 256 32 147602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2659x7_9 : Sum (page 2659) 224 64 329501 := join (a:=224) (n:=32) (m:=32) (z:=181899) (w:=147602) p2659x7_8 p2659x8_9
private theorem p2659x9_10 : Sum (page 2659) 288 32 (-262032) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2659x10_11 : Sum (page 2659) 320 32 (-84524) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2659x9_11 : Sum (page 2659) 288 64 (-346556) := join (a:=288) (n:=32) (m:=32) (z:=(-262032)) (w:=(-84524)) p2659x9_10 p2659x10_11
private theorem p2659x7_11 : Sum (page 2659) 224 128 (-17055) := join (a:=224) (n:=64) (m:=64) (z:=329501) (w:=(-346556)) p2659x7_9 p2659x9_11
private theorem p2659x11_12 : Sum (page 2659) 352 32 157470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2659x12_13 : Sum (page 2659) 384 32 120484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2659x11_13 : Sum (page 2659) 352 64 277954 := join (a:=352) (n:=32) (m:=32) (z:=157470) (w:=120484) p2659x11_12 p2659x12_13
private theorem p2659x13_14 : Sum (page 2659) 416 32 (-3731) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2659x14_15 : Sum (page 2659) 448 7 47632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2659x13_15 : Sum (page 2659) 416 39 43901 := join (a:=416) (n:=32) (m:=7) (z:=(-3731)) (w:=47632) p2659x13_14 p2659x14_15
private theorem p2659x11_15 : Sum (page 2659) 352 103 321855 := join (a:=352) (n:=64) (m:=39) (z:=277954) (w:=43901) p2659x11_13 p2659x13_15
private theorem p2659x7_15 : Sum (page 2659) 224 231 304800 := join (a:=224) (n:=128) (m:=103) (z:=(-17055)) (w:=321855) p2659x7_11 p2659x11_15
private theorem p2659x0_15 : Sum (page 2659) 0 455 153302 := join (a:=0) (n:=224) (m:=231) (z:=(-151498)) (w:=304800) p2659x0_7 p2659x7_15
private theorem r2659 : Mixed 2659 2660 := rect_one (certify (K:=807) (blocks:=455) (s:=(-4813)) (t:=153302) (by decide +kernel) s2659x0_5 p2659x0_15 (by decide +kernel))
private theorem g2659 : Mixed 2660 2663 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s2663x0_1 : Sum (candidate 2663) 1 192 (-4805) := checked (by decide +kernel)
private theorem s2663x1_2 : Sum (candidate 2663) 193 192 11039 := checked (by decide +kernel)
private theorem s2663x0_2 : Sum (candidate 2663) 1 384 6234 := join (a:=1) (n:=192) (m:=192) (z:=(-4805)) (w:=11039) s2663x0_1 s2663x1_2
private theorem s2663x2_3 : Sum (candidate 2663) 385 192 (-162) := checked (by decide +kernel)
private theorem s2663x3_4 : Sum (candidate 2663) 577 192 (-13355) := checked (by decide +kernel)
private theorem s2663x4_5 : Sum (candidate 2663) 769 37 2430 := checked (by decide +kernel)
private theorem s2663x3_5 : Sum (candidate 2663) 577 229 (-10925) := join (a:=577) (n:=192) (m:=37) (z:=(-13355)) (w:=2430) s2663x3_4 s2663x4_5
private theorem s2663x2_5 : Sum (candidate 2663) 385 421 (-11087) := join (a:=385) (n:=192) (m:=229) (z:=(-162)) (w:=(-10925)) s2663x2_3 s2663x3_5
private theorem s2663x0_5 : Sum (candidate 2663) 1 805 (-4853) := join (a:=1) (n:=384) (m:=421) (z:=6234) (w:=(-11087)) s2663x0_2 s2663x2_5
private theorem p2663x0_1 : Sum (page 2663) 0 32 345930 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2663x1_2 : Sum (page 2663) 32 32 (-278715) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2663x2_3 : Sum (page 2663) 64 32 (-356125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2663x1_3 : Sum (page 2663) 32 64 (-634840) := join (a:=32) (n:=32) (m:=32) (z:=(-278715)) (w:=(-356125)) p2663x1_2 p2663x2_3
private theorem p2663x0_3 : Sum (page 2663) 0 96 (-288910) := join (a:=0) (n:=32) (m:=64) (z:=345930) (w:=(-634840)) p2663x0_1 p2663x1_3
private theorem p2663x3_4 : Sum (page 2663) 96 32 252592 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2663x4_5 : Sum (page 2663) 128 32 37546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2663x3_5 : Sum (page 2663) 96 64 290138 := join (a:=96) (n:=32) (m:=32) (z:=252592) (w:=37546) p2663x3_4 p2663x4_5
private theorem p2663x5_6 : Sum (page 2663) 160 32 12177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2663x6_7 : Sum (page 2663) 192 32 (-164510) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2663x5_7 : Sum (page 2663) 160 64 (-152333) := join (a:=160) (n:=32) (m:=32) (z:=12177) (w:=(-164510)) p2663x5_6 p2663x6_7
private theorem p2663x3_7 : Sum (page 2663) 96 128 137805 := join (a:=96) (n:=64) (m:=64) (z:=290138) (w:=(-152333)) p2663x3_5 p2663x5_7
private theorem p2663x0_7 : Sum (page 2663) 0 224 (-151105) := join (a:=0) (n:=96) (m:=128) (z:=(-288910)) (w:=137805) p2663x0_3 p2663x3_7
private theorem p2663x7_8 : Sum (page 2663) 224 32 181634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2663x8_9 : Sum (page 2663) 256 32 147367 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2663x7_9 : Sum (page 2663) 224 64 329001 := join (a:=224) (n:=32) (m:=32) (z:=181634) (w:=147367) p2663x7_8 p2663x8_9
private theorem p2663x9_10 : Sum (page 2663) 288 32 (-261643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2663x10_11 : Sum (page 2663) 320 32 (-84374) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2663x9_11 : Sum (page 2663) 288 64 (-346017) := join (a:=288) (n:=32) (m:=32) (z:=(-261643)) (w:=(-84374)) p2663x9_10 p2663x10_11
private theorem p2663x7_11 : Sum (page 2663) 224 128 (-17016) := join (a:=224) (n:=64) (m:=64) (z:=329001) (w:=(-346017)) p2663x7_9 p2663x9_11
private theorem p2663x11_12 : Sum (page 2663) 352 32 157142 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2663x12_13 : Sum (page 2663) 384 32 120141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2663x11_13 : Sum (page 2663) 352 64 277283 := join (a:=352) (n:=32) (m:=32) (z:=157142) (w:=120141) p2663x11_12 p2663x12_13
private theorem p2663x13_14 : Sum (page 2663) 416 32 (-3727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2663x14_15 : Sum (page 2663) 448 7 47539 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2663x13_15 : Sum (page 2663) 416 39 43812 := join (a:=416) (n:=32) (m:=7) (z:=(-3727)) (w:=47539) p2663x13_14 p2663x14_15
private theorem p2663x11_15 : Sum (page 2663) 352 103 321095 := join (a:=352) (n:=64) (m:=39) (z:=277283) (w:=43812) p2663x11_13 p2663x13_15
private theorem p2663x7_15 : Sum (page 2663) 224 231 304079 := join (a:=224) (n:=128) (m:=103) (z:=(-17016)) (w:=321095) p2663x7_11 p2663x11_15
private theorem p2663x0_15 : Sum (page 2663) 0 455 152974 := join (a:=0) (n:=224) (m:=231) (z:=(-151105)) (w:=304079) p2663x0_7 p2663x7_15
private theorem r2663 : Mixed 2663 2664 := rect_one (certify (K:=805) (blocks:=455) (s:=(-4853)) (t:=152974) (by decide +kernel) s2663x0_5 p2663x0_15 (by decide +kernel))
private theorem g2663 : Mixed 2664 2671 := from_sparse (skip_interval (n:=7) (w:=0x82204018080a08) (by decide +kernel))
private theorem s2671x0_1 : Sum (candidate 2671) 1 192 (-4444) := checked (by decide +kernel)
private theorem s2671x1_2 : Sum (candidate 2671) 193 192 10193 := checked (by decide +kernel)
private theorem s2671x0_2 : Sum (candidate 2671) 1 384 5749 := join (a:=1) (n:=192) (m:=192) (z:=(-4444)) (w:=10193) s2671x0_1 s2671x1_2
private theorem s2671x2_3 : Sum (candidate 2671) 385 192 664 := checked (by decide +kernel)
private theorem s2671x3_4 : Sum (candidate 2671) 577 192 (-13570) := checked (by decide +kernel)
private theorem s2671x4_5 : Sum (candidate 2671) 769 37 2802 := checked (by decide +kernel)
private theorem s2671x3_5 : Sum (candidate 2671) 577 229 (-10768) := join (a:=577) (n:=192) (m:=37) (z:=(-13570)) (w:=2802) s2671x3_4 s2671x4_5
private theorem s2671x2_5 : Sum (candidate 2671) 385 421 (-10104) := join (a:=385) (n:=192) (m:=229) (z:=664) (w:=(-10768)) s2671x2_3 s2671x3_5
private theorem s2671x0_5 : Sum (candidate 2671) 1 805 (-4355) := join (a:=1) (n:=384) (m:=421) (z:=5749) (w:=(-10104)) s2671x0_2 s2671x2_5
private theorem p2671x0_1 : Sum (page 2671) 0 32 344899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2671x1_2 : Sum (page 2671) 32 32 (-277952) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2671x2_3 : Sum (page 2671) 64 32 (-355073) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2671x1_3 : Sum (page 2671) 32 64 (-633025) := join (a:=32) (n:=32) (m:=32) (z:=(-277952)) (w:=(-355073)) p2671x1_2 p2671x2_3
private theorem p2671x0_3 : Sum (page 2671) 0 96 (-288126) := join (a:=0) (n:=32) (m:=64) (z:=344899) (w:=(-633025)) p2671x0_1 p2671x1_3
private theorem p2671x3_4 : Sum (page 2671) 96 32 251931 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2671x4_5 : Sum (page 2671) 128 32 37358 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2671x3_5 : Sum (page 2671) 96 64 289289 := join (a:=96) (n:=32) (m:=32) (z:=251931) (w:=37358) p2671x3_4 p2671x4_5
private theorem p2671x5_6 : Sum (page 2671) 160 32 12115 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2671x6_7 : Sum (page 2671) 192 32 (-163953) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2671x5_7 : Sum (page 2671) 160 64 (-151838) := join (a:=160) (n:=32) (m:=32) (z:=12115) (w:=(-163953)) p2671x5_6 p2671x6_7
private theorem p2671x3_7 : Sum (page 2671) 96 128 137451 := join (a:=96) (n:=64) (m:=64) (z:=289289) (w:=(-151838)) p2671x3_5 p2671x5_7
private theorem p2671x0_7 : Sum (page 2671) 0 224 (-150675) := join (a:=0) (n:=96) (m:=128) (z:=(-288126)) (w:=137451) p2671x0_3 p2671x3_7
private theorem p2671x7_8 : Sum (page 2671) 224 32 181017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2671x8_9 : Sum (page 2671) 256 32 146914 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2671x7_9 : Sum (page 2671) 224 64 327931 := join (a:=224) (n:=32) (m:=32) (z:=181017) (w:=146914) p2671x7_8 p2671x8_9
private theorem p2671x9_10 : Sum (page 2671) 288 32 (-260778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2671x10_11 : Sum (page 2671) 320 32 (-84112) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2671x9_11 : Sum (page 2671) 288 64 (-344890) := join (a:=288) (n:=32) (m:=32) (z:=(-260778)) (w:=(-84112)) p2671x9_10 p2671x10_11
private theorem p2671x7_11 : Sum (page 2671) 224 128 (-16959) := join (a:=224) (n:=64) (m:=64) (z:=327931) (w:=(-344890)) p2671x7_9 p2671x9_11
private theorem p2671x11_12 : Sum (page 2671) 352 32 156646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2671x12_13 : Sum (page 2671) 384 32 119813 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2671x11_13 : Sum (page 2671) 352 64 276459 := join (a:=352) (n:=32) (m:=32) (z:=156646) (w:=119813) p2671x11_12 p2671x12_13
private theorem p2671x13_14 : Sum (page 2671) 416 32 (-3789) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2671x14_15 : Sum (page 2671) 448 6 55490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2671x13_15 : Sum (page 2671) 416 38 51701 := join (a:=416) (n:=32) (m:=6) (z:=(-3789)) (w:=55490) p2671x13_14 p2671x14_15
private theorem p2671x11_15 : Sum (page 2671) 352 102 328160 := join (a:=352) (n:=64) (m:=38) (z:=276459) (w:=51701) p2671x11_13 p2671x13_15
private theorem p2671x7_15 : Sum (page 2671) 224 230 311201 := join (a:=224) (n:=128) (m:=102) (z:=(-16959)) (w:=328160) p2671x7_11 p2671x11_15
private theorem p2671x0_15 : Sum (page 2671) 0 454 160526 := join (a:=0) (n:=224) (m:=230) (z:=(-150675)) (w:=311201) p2671x0_7 p2671x7_15
private theorem r2671 : Mixed 2671 2672 := rect_one (certify (K:=805) (blocks:=454) (s:=(-4355)) (t:=160526) (by decide +kernel) s2671x0_5 p2671x0_15 (by decide +kernel))
private theorem g2671 : Mixed 2672 2677 := from_sparse (skip_interval (n:=5) (w:=0x40c8081610) (by decide +kernel))
private theorem s2677x0_1 : Sum (candidate 2677) 1 192 (-5593) := checked (by decide +kernel)
private theorem s2677x1_2 : Sum (candidate 2677) 193 192 11450 := checked (by decide +kernel)
private theorem s2677x0_2 : Sum (candidate 2677) 1 384 5857 := join (a:=1) (n:=192) (m:=192) (z:=(-5593)) (w:=11450) s2677x0_1 s2677x1_2
private theorem s2677x2_3 : Sum (candidate 2677) 385 192 660 := checked (by decide +kernel)
private theorem s2677x3_4 : Sum (candidate 2677) 577 192 (-13775) := checked (by decide +kernel)
private theorem s2677x4_5 : Sum (candidate 2677) 769 37 3118 := checked (by decide +kernel)
private theorem s2677x3_5 : Sum (candidate 2677) 577 229 (-10657) := join (a:=577) (n:=192) (m:=37) (z:=(-13775)) (w:=3118) s2677x3_4 s2677x4_5
private theorem s2677x2_5 : Sum (candidate 2677) 385 421 (-9997) := join (a:=385) (n:=192) (m:=229) (z:=660) (w:=(-10657)) s2677x2_3 s2677x3_5
private theorem s2677x0_5 : Sum (candidate 2677) 1 805 (-4140) := join (a:=1) (n:=384) (m:=421) (z:=5857) (w:=(-9997)) s2677x0_2 s2677x2_5
private theorem p2677x0_1 : Sum (page 2677) 0 32 344108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2677x1_2 : Sum (page 2677) 32 32 (-277351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2677x2_3 : Sum (page 2677) 64 32 (-354287) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2677x1_3 : Sum (page 2677) 32 64 (-631638) := join (a:=32) (n:=32) (m:=32) (z:=(-277351)) (w:=(-354287)) p2677x1_2 p2677x2_3
private theorem p2677x0_3 : Sum (page 2677) 0 96 (-287530) := join (a:=0) (n:=32) (m:=64) (z:=344108) (w:=(-631638)) p2677x0_1 p2677x1_3
private theorem p2677x3_4 : Sum (page 2677) 96 32 251375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2677x4_5 : Sum (page 2677) 128 32 37357 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2677x3_5 : Sum (page 2677) 96 64 288732 := join (a:=96) (n:=32) (m:=32) (z:=251375) (w:=37357) p2677x3_4 p2677x4_5
private theorem p2677x5_6 : Sum (page 2677) 160 32 12155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2677x6_7 : Sum (page 2677) 192 32 (-163621) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2677x5_7 : Sum (page 2677) 160 64 (-151466) := join (a:=160) (n:=32) (m:=32) (z:=12155) (w:=(-163621)) p2677x5_6 p2677x6_7
private theorem p2677x3_7 : Sum (page 2677) 96 128 137266 := join (a:=96) (n:=64) (m:=64) (z:=288732) (w:=(-151466)) p2677x3_5 p2677x5_7
private theorem p2677x0_7 : Sum (page 2677) 0 224 (-150264) := join (a:=0) (n:=96) (m:=128) (z:=(-287530)) (w:=137266) p2677x0_3 p2677x3_7
private theorem p2677x7_8 : Sum (page 2677) 224 32 180648 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2677x8_9 : Sum (page 2677) 256 32 146626 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2677x7_9 : Sum (page 2677) 224 64 327274 := join (a:=224) (n:=32) (m:=32) (z:=180648) (w:=146626) p2677x7_8 p2677x8_9
private theorem p2677x9_10 : Sum (page 2677) 288 32 (-260194) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2677x10_11 : Sum (page 2677) 320 32 (-83998) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2677x9_11 : Sum (page 2677) 288 64 (-344192) := join (a:=288) (n:=32) (m:=32) (z:=(-260194)) (w:=(-83998)) p2677x9_10 p2677x10_11
private theorem p2677x7_11 : Sum (page 2677) 224 128 (-16918) := join (a:=224) (n:=64) (m:=64) (z:=327274) (w:=(-344192)) p2677x7_9 p2677x9_11
private theorem p2677x11_12 : Sum (page 2677) 352 32 156413 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2677x12_13 : Sum (page 2677) 384 32 119550 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2677x11_13 : Sum (page 2677) 352 64 275963 := join (a:=352) (n:=32) (m:=32) (z:=156413) (w:=119550) p2677x11_12 p2677x12_13
private theorem p2677x13_14 : Sum (page 2677) 416 32 (-3812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2677x14_15 : Sum (page 2677) 448 5 81907 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2677x13_15 : Sum (page 2677) 416 37 78095 := join (a:=416) (n:=32) (m:=5) (z:=(-3812)) (w:=81907) p2677x13_14 p2677x14_15
private theorem p2677x11_15 : Sum (page 2677) 352 101 354058 := join (a:=352) (n:=64) (m:=37) (z:=275963) (w:=78095) p2677x11_13 p2677x13_15
private theorem p2677x7_15 : Sum (page 2677) 224 229 337140 := join (a:=224) (n:=128) (m:=101) (z:=(-16918)) (w:=354058) p2677x7_11 p2677x11_15
private theorem p2677x0_15 : Sum (page 2677) 0 453 186876 := join (a:=0) (n:=224) (m:=229) (z:=(-150264)) (w:=337140) p2677x0_7 p2677x7_15
private theorem r2677 : Mixed 2677 2678 := rect_one (certify (K:=805) (blocks:=453) (s:=(-4140)) (t:=186876) (by decide +kernel) s2677x0_5 p2677x0_15 (by decide +kernel))
private theorem g2677 : Mixed 2678 2683 := from_sparse (skip_interval (n:=5) (w:=0x2038200602) (by decide +kernel))
private theorem s2683x0_1 : Sum (candidate 2683) 1 192 (-4613) := checked (by decide +kernel)
private theorem s2683x1_2 : Sum (candidate 2683) 193 192 10606 := checked (by decide +kernel)
private theorem s2683x0_2 : Sum (candidate 2683) 1 384 5993 := join (a:=1) (n:=192) (m:=192) (z:=(-4613)) (w:=10606) s2683x0_1 s2683x1_2
private theorem s2683x2_3 : Sum (candidate 2683) 385 192 495 := checked (by decide +kernel)
private theorem s2683x3_4 : Sum (candidate 2683) 577 192 (-13687) := checked (by decide +kernel)
private theorem s2683x4_5 : Sum (candidate 2683) 769 35 2975 := checked (by decide +kernel)
private theorem s2683x3_5 : Sum (candidate 2683) 577 227 (-10712) := join (a:=577) (n:=192) (m:=35) (z:=(-13687)) (w:=2975) s2683x3_4 s2683x4_5
private theorem s2683x2_5 : Sum (candidate 2683) 385 419 (-10217) := join (a:=385) (n:=192) (m:=227) (z:=495) (w:=(-10712)) s2683x2_3 s2683x3_5
private theorem s2683x0_5 : Sum (candidate 2683) 1 803 (-4224) := join (a:=1) (n:=384) (m:=419) (z:=5993) (w:=(-10217)) s2683x0_2 s2683x2_5
private theorem p2683x0_1 : Sum (page 2683) 0 32 343386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2683x1_2 : Sum (page 2683) 32 32 (-276702) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2683x2_3 : Sum (page 2683) 64 32 (-353532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2683x1_3 : Sum (page 2683) 32 64 (-630234) := join (a:=32) (n:=32) (m:=32) (z:=(-276702)) (w:=(-353532)) p2683x1_2 p2683x2_3
private theorem p2683x0_3 : Sum (page 2683) 0 96 (-286848) := join (a:=0) (n:=32) (m:=64) (z:=343386) (w:=(-630234)) p2683x0_1 p2683x1_3
private theorem p2683x3_4 : Sum (page 2683) 96 32 250770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2683x4_5 : Sum (page 2683) 128 32 37287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2683x3_5 : Sum (page 2683) 96 64 288057 := join (a:=96) (n:=32) (m:=32) (z:=250770) (w:=37287) p2683x3_4 p2683x4_5
private theorem p2683x5_6 : Sum (page 2683) 160 32 12140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2683x6_7 : Sum (page 2683) 192 32 (-163350) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2683x5_7 : Sum (page 2683) 160 64 (-151210) := join (a:=160) (n:=32) (m:=32) (z:=12140) (w:=(-163350)) p2683x5_6 p2683x6_7
private theorem p2683x3_7 : Sum (page 2683) 96 128 136847 := join (a:=96) (n:=64) (m:=64) (z:=288057) (w:=(-151210)) p2683x3_5 p2683x5_7
private theorem p2683x0_7 : Sum (page 2683) 0 224 (-150001) := join (a:=0) (n:=96) (m:=128) (z:=(-286848)) (w:=136847) p2683x0_3 p2683x3_7
private theorem p2683x7_8 : Sum (page 2683) 224 32 180279 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2683x8_9 : Sum (page 2683) 256 32 146361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2683x7_9 : Sum (page 2683) 224 64 326640 := join (a:=224) (n:=32) (m:=32) (z:=180279) (w:=146361) p2683x7_8 p2683x8_9
private theorem p2683x9_10 : Sum (page 2683) 288 32 (-259741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2683x10_11 : Sum (page 2683) 320 32 (-83736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2683x9_11 : Sum (page 2683) 288 64 (-343477) := join (a:=288) (n:=32) (m:=32) (z:=(-259741)) (w:=(-83736)) p2683x9_10 p2683x10_11
private theorem p2683x7_11 : Sum (page 2683) 224 128 (-16837) := join (a:=224) (n:=64) (m:=64) (z:=326640) (w:=(-343477)) p2683x7_9 p2683x9_11
private theorem p2683x11_12 : Sum (page 2683) 352 32 156059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2683x12_13 : Sum (page 2683) 384 32 119309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2683x11_13 : Sum (page 2683) 352 64 275368 := join (a:=352) (n:=32) (m:=32) (z:=156059) (w:=119309) p2683x11_12 p2683x12_13
private theorem p2683x13_14 : Sum (page 2683) 416 32 (-3722) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2683x14_15 : Sum (page 2683) 448 5 81698 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2683x13_15 : Sum (page 2683) 416 37 77976 := join (a:=416) (n:=32) (m:=5) (z:=(-3722)) (w:=81698) p2683x13_14 p2683x14_15
private theorem p2683x11_15 : Sum (page 2683) 352 101 353344 := join (a:=352) (n:=64) (m:=37) (z:=275368) (w:=77976) p2683x11_13 p2683x13_15
private theorem p2683x7_15 : Sum (page 2683) 224 229 336507 := join (a:=224) (n:=128) (m:=101) (z:=(-16837)) (w:=353344) p2683x7_11 p2683x11_15
private theorem p2683x0_15 : Sum (page 2683) 0 453 186506 := join (a:=0) (n:=224) (m:=229) (z:=(-150001)) (w:=336507) p2683x0_7 p2683x7_15
private theorem r2683 : Mixed 2683 2684 := rect_one (certify (K:=803) (blocks:=453) (s:=(-4224)) (t:=186506) (by decide +kernel) s2683x0_5 p2683x0_15 (by decide +kernel))
private theorem g2683 : Mixed 2684 2687 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s2687x0_1 : Sum (candidate 2687) 1 192 (-5573) := checked (by decide +kernel)
private theorem s2687x1_2 : Sum (candidate 2687) 193 192 11460 := checked (by decide +kernel)
private theorem s2687x0_2 : Sum (candidate 2687) 1 384 5887 := join (a:=1) (n:=192) (m:=192) (z:=(-5573)) (w:=11460) s2687x0_1 s2687x1_2
private theorem s2687x2_3 : Sum (candidate 2687) 385 192 761 := checked (by decide +kernel)
private theorem s2687x3_4 : Sum (candidate 2687) 577 192 (-13602) := checked (by decide +kernel)
private theorem s2687x4_5 : Sum (candidate 2687) 769 34 2967 := checked (by decide +kernel)
private theorem s2687x3_5 : Sum (candidate 2687) 577 226 (-10635) := join (a:=577) (n:=192) (m:=34) (z:=(-13602)) (w:=2967) s2687x3_4 s2687x4_5
private theorem s2687x2_5 : Sum (candidate 2687) 385 418 (-9874) := join (a:=385) (n:=192) (m:=226) (z:=761) (w:=(-10635)) s2687x2_3 s2687x3_5
private theorem s2687x0_5 : Sum (candidate 2687) 1 802 (-3987) := join (a:=1) (n:=384) (m:=418) (z:=5887) (w:=(-9874)) s2687x0_2 s2687x2_5
private theorem p2687x0_1 : Sum (page 2687) 0 32 342834 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2687x1_2 : Sum (page 2687) 32 32 (-276247) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2687x2_3 : Sum (page 2687) 64 32 (-352989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2687x1_3 : Sum (page 2687) 32 64 (-629236) := join (a:=32) (n:=32) (m:=32) (z:=(-276247)) (w:=(-352989)) p2687x1_2 p2687x2_3
private theorem p2687x0_3 : Sum (page 2687) 0 96 (-286402) := join (a:=0) (n:=32) (m:=64) (z:=342834) (w:=(-629236)) p2687x0_1 p2687x1_3
private theorem p2687x3_4 : Sum (page 2687) 96 32 250392 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2687x4_5 : Sum (page 2687) 128 32 37130 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2687x3_5 : Sum (page 2687) 96 64 287522 := join (a:=96) (n:=32) (m:=32) (z:=250392) (w:=37130) p2687x3_4 p2687x4_5
private theorem p2687x5_6 : Sum (page 2687) 160 32 12129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2687x6_7 : Sum (page 2687) 192 32 (-163073) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2687x5_7 : Sum (page 2687) 160 64 (-150944) := join (a:=160) (n:=32) (m:=32) (z:=12129) (w:=(-163073)) p2687x5_6 p2687x6_7
private theorem p2687x3_7 : Sum (page 2687) 96 128 136578 := join (a:=96) (n:=64) (m:=64) (z:=287522) (w:=(-150944)) p2687x3_5 p2687x5_7
private theorem p2687x0_7 : Sum (page 2687) 0 224 (-149824) := join (a:=0) (n:=96) (m:=128) (z:=(-286402)) (w:=136578) p2687x0_3 p2687x3_7
private theorem p2687x7_8 : Sum (page 2687) 224 32 179884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2687x8_9 : Sum (page 2687) 256 32 146121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2687x7_9 : Sum (page 2687) 224 64 326005 := join (a:=224) (n:=32) (m:=32) (z:=179884) (w:=146121) p2687x7_8 p2687x8_9
private theorem p2687x9_10 : Sum (page 2687) 288 32 (-259323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2687x10_11 : Sum (page 2687) 320 32 (-83635) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2687x9_11 : Sum (page 2687) 288 64 (-342958) := join (a:=288) (n:=32) (m:=32) (z:=(-259323)) (w:=(-83635)) p2687x9_10 p2687x10_11
private theorem p2687x7_11 : Sum (page 2687) 224 128 (-16953) := join (a:=224) (n:=64) (m:=64) (z:=326005) (w:=(-342958)) p2687x7_9 p2687x9_11
private theorem p2687x11_12 : Sum (page 2687) 352 32 155798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2687x12_13 : Sum (page 2687) 384 32 119113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2687x11_13 : Sum (page 2687) 352 64 274911 := join (a:=352) (n:=32) (m:=32) (z:=155798) (w:=119113) p2687x11_12 p2687x12_13
private theorem p2687x13_14 : Sum (page 2687) 416 32 (-3694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2687x14_15 : Sum (page 2687) 448 5 81602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2687x13_15 : Sum (page 2687) 416 37 77908 := join (a:=416) (n:=32) (m:=5) (z:=(-3694)) (w:=81602) p2687x13_14 p2687x14_15
private theorem p2687x11_15 : Sum (page 2687) 352 101 352819 := join (a:=352) (n:=64) (m:=37) (z:=274911) (w:=77908) p2687x11_13 p2687x13_15
private theorem p2687x7_15 : Sum (page 2687) 224 229 335866 := join (a:=224) (n:=128) (m:=101) (z:=(-16953)) (w:=352819) p2687x7_11 p2687x11_15
private theorem p2687x0_15 : Sum (page 2687) 0 453 186042 := join (a:=0) (n:=224) (m:=229) (z:=(-149824)) (w:=335866) p2687x0_7 p2687x7_15
private theorem r2687 : Mixed 2687 2688 := rect_one (certify (K:=802) (blocks:=453) (s:=(-3987)) (t:=186042) (by decide +kernel) s2687x0_5 p2687x0_15 (by decide +kernel))
private theorem g2687 : Mixed 2688 2689 := from_sparse (skip_interval (n:=1) (w:=0x15) (by decide +kernel))
private theorem s2689x0_1 : Sum (candidate 2689) 1 192 (-5552) := checked (by decide +kernel)
private theorem s2689x1_2 : Sum (candidate 2689) 193 192 11519 := checked (by decide +kernel)
private theorem s2689x0_2 : Sum (candidate 2689) 1 384 5967 := join (a:=1) (n:=192) (m:=192) (z:=(-5552)) (w:=11519) s2689x0_1 s2689x1_2
private theorem s2689x2_3 : Sum (candidate 2689) 385 192 836 := checked (by decide +kernel)
private theorem s2689x3_4 : Sum (candidate 2689) 577 192 (-13658) := checked (by decide +kernel)
private theorem s2689x4_5 : Sum (candidate 2689) 769 35 3322 := checked (by decide +kernel)
private theorem s2689x3_5 : Sum (candidate 2689) 577 227 (-10336) := join (a:=577) (n:=192) (m:=35) (z:=(-13658)) (w:=3322) s2689x3_4 s2689x4_5
private theorem s2689x2_5 : Sum (candidate 2689) 385 419 (-9500) := join (a:=385) (n:=192) (m:=227) (z:=836) (w:=(-10336)) s2689x2_3 s2689x3_5
private theorem s2689x0_5 : Sum (candidate 2689) 1 803 (-3533) := join (a:=1) (n:=384) (m:=419) (z:=5967) (w:=(-9500)) s2689x0_2 s2689x2_5
private theorem p2689x0_1 : Sum (page 2689) 0 32 342634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2689x1_2 : Sum (page 2689) 32 32 (-276080) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2689x2_3 : Sum (page 2689) 64 32 (-352730) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2689x1_3 : Sum (page 2689) 32 64 (-628810) := join (a:=32) (n:=32) (m:=32) (z:=(-276080)) (w:=(-352730)) p2689x1_2 p2689x2_3
private theorem p2689x0_3 : Sum (page 2689) 0 96 (-286176) := join (a:=0) (n:=32) (m:=64) (z:=342634) (w:=(-628810)) p2689x0_1 p2689x1_3
private theorem p2689x3_4 : Sum (page 2689) 96 32 250167 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2689x4_5 : Sum (page 2689) 128 32 37163 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2689x3_5 : Sum (page 2689) 96 64 287330 := join (a:=96) (n:=32) (m:=32) (z:=250167) (w:=37163) p2689x3_4 p2689x4_5
private theorem p2689x5_6 : Sum (page 2689) 160 32 11997 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2689x6_7 : Sum (page 2689) 192 32 (-162999) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2689x5_7 : Sum (page 2689) 160 64 (-151002) := join (a:=160) (n:=32) (m:=32) (z:=11997) (w:=(-162999)) p2689x5_6 p2689x6_7
private theorem p2689x3_7 : Sum (page 2689) 96 128 136328 := join (a:=96) (n:=64) (m:=64) (z:=287330) (w:=(-151002)) p2689x3_5 p2689x5_7
private theorem p2689x0_7 : Sum (page 2689) 0 224 (-149848) := join (a:=0) (n:=96) (m:=128) (z:=(-286176)) (w:=136328) p2689x0_3 p2689x3_7
private theorem p2689x7_8 : Sum (page 2689) 224 32 179794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2689x8_9 : Sum (page 2689) 256 32 145982 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2689x7_9 : Sum (page 2689) 224 64 325776 := join (a:=224) (n:=32) (m:=32) (z:=179794) (w:=145982) p2689x7_8 p2689x8_9
private theorem p2689x9_10 : Sum (page 2689) 288 32 (-259111) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2689x10_11 : Sum (page 2689) 320 32 (-83569) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2689x9_11 : Sum (page 2689) 288 64 (-342680) := join (a:=288) (n:=32) (m:=32) (z:=(-259111)) (w:=(-83569)) p2689x9_10 p2689x10_11
private theorem p2689x7_11 : Sum (page 2689) 224 128 (-16904) := join (a:=224) (n:=64) (m:=64) (z:=325776) (w:=(-342680)) p2689x7_9 p2689x9_11
private theorem p2689x11_12 : Sum (page 2689) 352 32 155701 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2689x12_13 : Sum (page 2689) 384 32 119056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2689x11_13 : Sum (page 2689) 352 64 274757 := join (a:=352) (n:=32) (m:=32) (z:=155701) (w:=119056) p2689x11_12 p2689x12_13
private theorem p2689x13_14 : Sum (page 2689) 416 32 (-3706) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2689x14_15 : Sum (page 2689) 448 4 76698 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2689x13_15 : Sum (page 2689) 416 36 72992 := join (a:=416) (n:=32) (m:=4) (z:=(-3706)) (w:=76698) p2689x13_14 p2689x14_15
private theorem p2689x11_15 : Sum (page 2689) 352 100 347749 := join (a:=352) (n:=64) (m:=36) (z:=274757) (w:=72992) p2689x11_13 p2689x13_15
private theorem p2689x7_15 : Sum (page 2689) 224 228 330845 := join (a:=224) (n:=128) (m:=100) (z:=(-16904)) (w:=347749) p2689x7_11 p2689x11_15
private theorem p2689x0_15 : Sum (page 2689) 0 452 180997 := join (a:=0) (n:=224) (m:=228) (z:=(-149848)) (w:=330845) p2689x0_7 p2689x7_15
private theorem r2689 : Mixed 2689 2690 := rect_one (certify (K:=803) (blocks:=452) (s:=(-3533)) (t:=180997) (by decide +kernel) s2689x0_5 p2689x0_15 (by decide +kernel))
private theorem g2689 : Mixed 2690 2693 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s2693x0_1 : Sum (candidate 2693) 1 192 (-5215) := checked (by decide +kernel)
private theorem s2693x1_2 : Sum (candidate 2693) 193 192 11177 := checked (by decide +kernel)
private theorem s2693x0_2 : Sum (candidate 2693) 1 384 5962 := join (a:=1) (n:=192) (m:=192) (z:=(-5215)) (w:=11177) s2693x0_1 s2693x1_2
private theorem s2693x2_3 : Sum (candidate 2693) 385 192 687 := checked (by decide +kernel)
private theorem s2693x3_4 : Sum (candidate 2693) 577 192 (-13651) := checked (by decide +kernel)
private theorem s2693x4_5 : Sum (candidate 2693) 769 34 3365 := checked (by decide +kernel)
private theorem s2693x3_5 : Sum (candidate 2693) 577 226 (-10286) := join (a:=577) (n:=192) (m:=34) (z:=(-13651)) (w:=3365) s2693x3_4 s2693x4_5
private theorem s2693x2_5 : Sum (candidate 2693) 385 418 (-9599) := join (a:=385) (n:=192) (m:=226) (z:=687) (w:=(-10286)) s2693x2_3 s2693x3_5
private theorem s2693x0_5 : Sum (candidate 2693) 1 802 (-3637) := join (a:=1) (n:=384) (m:=418) (z:=5962) (w:=(-9599)) s2693x0_2 s2693x2_5
private theorem p2693x0_1 : Sum (page 2693) 0 32 342085 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2693x1_2 : Sum (page 2693) 32 32 (-275674) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2693x2_3 : Sum (page 2693) 64 32 (-352239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2693x1_3 : Sum (page 2693) 32 64 (-627913) := join (a:=32) (n:=32) (m:=32) (z:=(-275674)) (w:=(-352239)) p2693x1_2 p2693x2_3
private theorem p2693x0_3 : Sum (page 2693) 0 96 (-285828) := join (a:=0) (n:=32) (m:=64) (z:=342085) (w:=(-627913)) p2693x0_1 p2693x1_3
private theorem p2693x3_4 : Sum (page 2693) 96 32 249782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2693x4_5 : Sum (page 2693) 128 32 37080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2693x3_5 : Sum (page 2693) 96 64 286862 := join (a:=96) (n:=32) (m:=32) (z:=249782) (w:=37080) p2693x3_4 p2693x4_5
private theorem p2693x5_6 : Sum (page 2693) 160 32 11999 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2693x6_7 : Sum (page 2693) 192 32 (-162697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2693x5_7 : Sum (page 2693) 160 64 (-150698) := join (a:=160) (n:=32) (m:=32) (z:=11999) (w:=(-162697)) p2693x5_6 p2693x6_7
private theorem p2693x3_7 : Sum (page 2693) 96 128 136164 := join (a:=96) (n:=64) (m:=64) (z:=286862) (w:=(-150698)) p2693x3_5 p2693x5_7
private theorem p2693x0_7 : Sum (page 2693) 0 224 (-149664) := join (a:=0) (n:=96) (m:=128) (z:=(-285828)) (w:=136164) p2693x0_3 p2693x3_7
private theorem p2693x7_8 : Sum (page 2693) 224 32 179653 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2693x8_9 : Sum (page 2693) 256 32 145736 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2693x7_9 : Sum (page 2693) 224 64 325389 := join (a:=224) (n:=32) (m:=32) (z:=179653) (w:=145736) p2693x7_8 p2693x8_9
private theorem p2693x9_10 : Sum (page 2693) 288 32 (-258656) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2693x10_11 : Sum (page 2693) 320 32 (-83372) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2693x9_11 : Sum (page 2693) 288 64 (-342028) := join (a:=288) (n:=32) (m:=32) (z:=(-258656)) (w:=(-83372)) p2693x9_10 p2693x10_11
private theorem p2693x7_11 : Sum (page 2693) 224 128 (-16639) := join (a:=224) (n:=64) (m:=64) (z:=325389) (w:=(-342028)) p2693x7_9 p2693x9_11
private theorem p2693x11_12 : Sum (page 2693) 352 32 155448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2693x12_13 : Sum (page 2693) 384 32 118861 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2693x11_13 : Sum (page 2693) 352 64 274309 := join (a:=352) (n:=32) (m:=32) (z:=155448) (w:=118861) p2693x11_12 p2693x12_13
private theorem p2693x13_14 : Sum (page 2693) 416 32 (-3716) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2693x14_15 : Sum (page 2693) 448 4 76590 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2693x13_15 : Sum (page 2693) 416 36 72874 := join (a:=416) (n:=32) (m:=4) (z:=(-3716)) (w:=76590) p2693x13_14 p2693x14_15
private theorem p2693x11_15 : Sum (page 2693) 352 100 347183 := join (a:=352) (n:=64) (m:=36) (z:=274309) (w:=72874) p2693x11_13 p2693x13_15
private theorem p2693x7_15 : Sum (page 2693) 224 228 330544 := join (a:=224) (n:=128) (m:=100) (z:=(-16639)) (w:=347183) p2693x7_11 p2693x11_15
private theorem p2693x0_15 : Sum (page 2693) 0 452 180880 := join (a:=0) (n:=224) (m:=228) (z:=(-149664)) (w:=330544) p2693x0_7 p2693x7_15
private theorem r2693 : Mixed 2693 2694 := rect_one (certify (K:=802) (blocks:=452) (s:=(-3637)) (t:=180880) (by decide +kernel) s2693x0_5 p2693x0_15 (by decide +kernel))
private theorem g2693 : Mixed 2694 2699 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s2699x0_1 : Sum (candidate 2699) 1 192 (-5410) := checked (by decide +kernel)
private theorem s2699x1_2 : Sum (candidate 2699) 193 192 11416 := checked (by decide +kernel)
private theorem s2699x0_2 : Sum (candidate 2699) 1 384 6006 := join (a:=1) (n:=192) (m:=192) (z:=(-5410)) (w:=11416) s2699x0_1 s2699x1_2
private theorem s2699x2_3 : Sum (candidate 2699) 385 192 937 := checked (by decide +kernel)
private theorem s2699x3_4 : Sum (candidate 2699) 577 192 (-13818) := checked (by decide +kernel)
private theorem s2699x4_5 : Sum (candidate 2699) 769 32 3304 := checked (by decide +kernel)
private theorem s2699x3_5 : Sum (candidate 2699) 577 224 (-10514) := join (a:=577) (n:=192) (m:=32) (z:=(-13818)) (w:=3304) s2699x3_4 s2699x4_5
private theorem s2699x2_5 : Sum (candidate 2699) 385 416 (-9577) := join (a:=385) (n:=192) (m:=224) (z:=937) (w:=(-10514)) s2699x2_3 s2699x3_5
private theorem s2699x0_5 : Sum (candidate 2699) 1 800 (-3571) := join (a:=1) (n:=384) (m:=416) (z:=6006) (w:=(-9577)) s2699x0_2 s2699x2_5
private theorem p2699x0_1 : Sum (page 2699) 0 32 341341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2699x1_2 : Sum (page 2699) 32 32 (-275043) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2699x2_3 : Sum (page 2699) 64 32 (-351421) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2699x1_3 : Sum (page 2699) 32 64 (-626464) := join (a:=32) (n:=32) (m:=32) (z:=(-275043)) (w:=(-351421)) p2699x1_2 p2699x2_3
private theorem p2699x0_3 : Sum (page 2699) 0 96 (-285123) := join (a:=0) (n:=32) (m:=64) (z:=341341) (w:=(-626464)) p2699x0_1 p2699x1_3
private theorem p2699x3_4 : Sum (page 2699) 96 32 249278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2699x4_5 : Sum (page 2699) 128 32 37029 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2699x3_5 : Sum (page 2699) 96 64 286307 := join (a:=96) (n:=32) (m:=32) (z:=249278) (w:=37029) p2699x3_4 p2699x4_5
private theorem p2699x5_6 : Sum (page 2699) 160 32 12007 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2699x6_7 : Sum (page 2699) 192 32 (-162399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2699x5_7 : Sum (page 2699) 160 64 (-150392) := join (a:=160) (n:=32) (m:=32) (z:=12007) (w:=(-162399)) p2699x5_6 p2699x6_7
private theorem p2699x3_7 : Sum (page 2699) 96 128 135915 := join (a:=96) (n:=64) (m:=64) (z:=286307) (w:=(-150392)) p2699x3_5 p2699x5_7
private theorem p2699x0_7 : Sum (page 2699) 0 224 (-149208) := join (a:=0) (n:=96) (m:=128) (z:=(-285123)) (w:=135915) p2699x0_3 p2699x3_7
private theorem p2699x7_8 : Sum (page 2699) 224 32 179165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2699x8_9 : Sum (page 2699) 256 32 145430 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2699x7_9 : Sum (page 2699) 224 64 324595 := join (a:=224) (n:=32) (m:=32) (z:=179165) (w:=145430) p2699x7_8 p2699x8_9
private theorem p2699x9_10 : Sum (page 2699) 288 32 (-258097) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2699x10_11 : Sum (page 2699) 320 32 (-83322) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2699x9_11 : Sum (page 2699) 288 64 (-341419) := join (a:=288) (n:=32) (m:=32) (z:=(-258097)) (w:=(-83322)) p2699x9_10 p2699x10_11
private theorem p2699x7_11 : Sum (page 2699) 224 128 (-16824) := join (a:=224) (n:=64) (m:=64) (z:=324595) (w:=(-341419)) p2699x7_9 p2699x9_11
private theorem p2699x11_12 : Sum (page 2699) 352 32 155095 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2699x12_13 : Sum (page 2699) 384 32 118581 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2699x11_13 : Sum (page 2699) 352 64 273676 := join (a:=352) (n:=32) (m:=32) (z:=155095) (w:=118581) p2699x11_12 p2699x12_13
private theorem p2699x13_14 : Sum (page 2699) 416 32 (-3684) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2699x14_15 : Sum (page 2699) 448 4 76412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2699x13_15 : Sum (page 2699) 416 36 72728 := join (a:=416) (n:=32) (m:=4) (z:=(-3684)) (w:=76412) p2699x13_14 p2699x14_15
private theorem p2699x11_15 : Sum (page 2699) 352 100 346404 := join (a:=352) (n:=64) (m:=36) (z:=273676) (w:=72728) p2699x11_13 p2699x13_15
private theorem p2699x7_15 : Sum (page 2699) 224 228 329580 := join (a:=224) (n:=128) (m:=100) (z:=(-16824)) (w:=346404) p2699x7_11 p2699x11_15
private theorem p2699x0_15 : Sum (page 2699) 0 452 180372 := join (a:=0) (n:=224) (m:=228) (z:=(-149208)) (w:=329580) p2699x0_7 p2699x7_15
private theorem r2699 : Mixed 2699 2700 := rect_one (certify (K:=800) (blocks:=452) (s:=(-3571)) (t:=180372) (by decide +kernel) s2699x0_5 p2699x0_15 (by decide +kernel))
private theorem g2699 : Mixed 2700 2707 := from_sparse (skip_interval (n:=7) (w:=0x80a10018084a04) (by decide +kernel))
private theorem s2707x0_1 : Sum (candidate 2707) 1 192 (-5014) := checked (by decide +kernel)
private theorem s2707x1_2 : Sum (candidate 2707) 193 192 11083 := checked (by decide +kernel)
private theorem s2707x0_2 : Sum (candidate 2707) 1 384 6069 := join (a:=1) (n:=192) (m:=192) (z:=(-5014)) (w:=11083) s2707x0_1 s2707x1_2
private theorem s2707x2_3 : Sum (candidate 2707) 385 192 790 := checked (by decide +kernel)
private theorem s2707x3_4 : Sum (candidate 2707) 577 192 (-13661) := checked (by decide +kernel)
private theorem s2707x4_5 : Sum (candidate 2707) 769 31 3578 := checked (by decide +kernel)
private theorem s2707x3_5 : Sum (candidate 2707) 577 223 (-10083) := join (a:=577) (n:=192) (m:=31) (z:=(-13661)) (w:=3578) s2707x3_4 s2707x4_5
private theorem s2707x2_5 : Sum (candidate 2707) 385 415 (-9293) := join (a:=385) (n:=192) (m:=223) (z:=790) (w:=(-10083)) s2707x2_3 s2707x3_5
private theorem s2707x0_5 : Sum (candidate 2707) 1 799 (-3224) := join (a:=1) (n:=384) (m:=415) (z:=6069) (w:=(-9293)) s2707x0_2 s2707x2_5
private theorem p2707x0_1 : Sum (page 2707) 0 32 340263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2707x1_2 : Sum (page 2707) 32 32 (-274171) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2707x2_3 : Sum (page 2707) 64 32 (-350413) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2707x1_3 : Sum (page 2707) 32 64 (-624584) := join (a:=32) (n:=32) (m:=32) (z:=(-274171)) (w:=(-350413)) p2707x1_2 p2707x2_3
private theorem p2707x0_3 : Sum (page 2707) 0 96 (-284321) := join (a:=0) (n:=32) (m:=64) (z:=340263) (w:=(-624584)) p2707x0_1 p2707x1_3
private theorem p2707x3_4 : Sum (page 2707) 96 32 248504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2707x4_5 : Sum (page 2707) 128 32 36953 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2707x3_5 : Sum (page 2707) 96 64 285457 := join (a:=96) (n:=32) (m:=32) (z:=248504) (w:=36953) p2707x3_4 p2707x4_5
private theorem p2707x5_6 : Sum (page 2707) 160 32 11897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2707x6_7 : Sum (page 2707) 192 32 (-161784) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2707x5_7 : Sum (page 2707) 160 64 (-149887) := join (a:=160) (n:=32) (m:=32) (z:=11897) (w:=(-161784)) p2707x5_6 p2707x6_7
private theorem p2707x3_7 : Sum (page 2707) 96 128 135570 := join (a:=96) (n:=64) (m:=64) (z:=285457) (w:=(-149887)) p2707x3_5 p2707x5_7
private theorem p2707x0_7 : Sum (page 2707) 0 224 (-148751) := join (a:=0) (n:=96) (m:=128) (z:=(-284321)) (w:=135570) p2707x0_3 p2707x3_7
private theorem p2707x7_8 : Sum (page 2707) 224 32 178608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2707x8_9 : Sum (page 2707) 256 32 144941 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2707x7_9 : Sum (page 2707) 224 64 323549 := join (a:=224) (n:=32) (m:=32) (z:=178608) (w:=144941) p2707x7_8 p2707x8_9
private theorem p2707x9_10 : Sum (page 2707) 288 32 (-257398) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2707x10_11 : Sum (page 2707) 320 32 (-83084) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2707x9_11 : Sum (page 2707) 288 64 (-340482) := join (a:=288) (n:=32) (m:=32) (z:=(-257398)) (w:=(-83084)) p2707x9_10 p2707x10_11
private theorem p2707x7_11 : Sum (page 2707) 224 128 (-16933) := join (a:=224) (n:=64) (m:=64) (z:=323549) (w:=(-340482)) p2707x7_9 p2707x9_11
private theorem p2707x11_12 : Sum (page 2707) 352 32 154718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2707x12_13 : Sum (page 2707) 384 32 118227 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2707x11_13 : Sum (page 2707) 352 64 272945 := join (a:=352) (n:=32) (m:=32) (z:=154718) (w:=118227) p2707x11_12 p2707x12_13
private theorem p2707x13_14 : Sum (page 2707) 416 32 (-3674) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2707x14_15 : Sum (page 2707) 448 3 66629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2707x13_15 : Sum (page 2707) 416 35 62955 := join (a:=416) (n:=32) (m:=3) (z:=(-3674)) (w:=66629) p2707x13_14 p2707x14_15
private theorem p2707x11_15 : Sum (page 2707) 352 99 335900 := join (a:=352) (n:=64) (m:=35) (z:=272945) (w:=62955) p2707x11_13 p2707x13_15
private theorem p2707x7_15 : Sum (page 2707) 224 227 318967 := join (a:=224) (n:=128) (m:=99) (z:=(-16933)) (w:=335900) p2707x7_11 p2707x11_15
private theorem p2707x0_15 : Sum (page 2707) 0 451 170216 := join (a:=0) (n:=224) (m:=227) (z:=(-148751)) (w:=318967) p2707x0_7 p2707x7_15
private theorem r2707 : Mixed 2707 2708 := rect_one (certify (K:=799) (blocks:=451) (s:=(-3224)) (t:=170216) (by decide +kernel) s2707x0_5 p2707x0_15 (by decide +kernel))
private theorem g2707 : Mixed 2708 2711 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s2711x0_1 : Sum (candidate 2711) 1 192 (-5551) := checked (by decide +kernel)
private theorem s2711x1_2 : Sum (candidate 2711) 193 192 11404 := checked (by decide +kernel)
private theorem s2711x0_2 : Sum (candidate 2711) 1 384 5853 := join (a:=1) (n:=192) (m:=192) (z:=(-5551)) (w:=11404) s2711x0_1 s2711x1_2
private theorem s2711x2_3 : Sum (candidate 2711) 385 192 1001 := checked (by decide +kernel)
private theorem s2711x3_4 : Sum (candidate 2711) 577 192 (-13629) := checked (by decide +kernel)
private theorem s2711x4_5 : Sum (candidate 2711) 769 30 3547 := checked (by decide +kernel)
private theorem s2711x3_5 : Sum (candidate 2711) 577 222 (-10082) := join (a:=577) (n:=192) (m:=30) (z:=(-13629)) (w:=3547) s2711x3_4 s2711x4_5
private theorem s2711x2_5 : Sum (candidate 2711) 385 414 (-9081) := join (a:=385) (n:=192) (m:=222) (z:=1001) (w:=(-10082)) s2711x2_3 s2711x3_5
private theorem s2711x0_5 : Sum (candidate 2711) 1 798 (-3228) := join (a:=1) (n:=384) (m:=414) (z:=5853) (w:=(-9081)) s2711x0_2 s2711x2_5
private theorem p2711x0_1 : Sum (page 2711) 0 32 339771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2711x1_2 : Sum (page 2711) 32 32 (-273768) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2711x2_3 : Sum (page 2711) 64 32 (-349876) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2711x1_3 : Sum (page 2711) 32 64 (-623644) := join (a:=32) (n:=32) (m:=32) (z:=(-273768)) (w:=(-349876)) p2711x1_2 p2711x2_3
private theorem p2711x0_3 : Sum (page 2711) 0 96 (-283873) := join (a:=0) (n:=32) (m:=64) (z:=339771) (w:=(-623644)) p2711x0_1 p2711x1_3
private theorem p2711x3_4 : Sum (page 2711) 96 32 248146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2711x4_5 : Sum (page 2711) 128 32 36895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2711x3_5 : Sum (page 2711) 96 64 285041 := join (a:=96) (n:=32) (m:=32) (z:=248146) (w:=36895) p2711x3_4 p2711x4_5
private theorem p2711x5_6 : Sum (page 2711) 160 32 11922 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2711x6_7 : Sum (page 2711) 192 32 (-161676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2711x5_7 : Sum (page 2711) 160 64 (-149754) := join (a:=160) (n:=32) (m:=32) (z:=11922) (w:=(-161676)) p2711x5_6 p2711x6_7
private theorem p2711x3_7 : Sum (page 2711) 96 128 135287 := join (a:=96) (n:=64) (m:=64) (z:=285041) (w:=(-149754)) p2711x3_5 p2711x5_7
private theorem p2711x0_7 : Sum (page 2711) 0 224 (-148586) := join (a:=0) (n:=96) (m:=128) (z:=(-283873)) (w:=135287) p2711x0_3 p2711x3_7
private theorem p2711x7_8 : Sum (page 2711) 224 32 178406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2711x8_9 : Sum (page 2711) 256 32 144728 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2711x7_9 : Sum (page 2711) 224 64 323134 := join (a:=224) (n:=32) (m:=32) (z:=178406) (w:=144728) p2711x7_8 p2711x8_9
private theorem p2711x9_10 : Sum (page 2711) 288 32 (-257058) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2711x10_11 : Sum (page 2711) 320 32 (-82813) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2711x9_11 : Sum (page 2711) 288 64 (-339871) := join (a:=288) (n:=32) (m:=32) (z:=(-257058)) (w:=(-82813)) p2711x9_10 p2711x10_11
private theorem p2711x7_11 : Sum (page 2711) 224 128 (-16737) := join (a:=224) (n:=64) (m:=64) (z:=323134) (w:=(-339871)) p2711x7_9 p2711x9_11
private theorem p2711x11_12 : Sum (page 2711) 352 32 154485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2711x12_13 : Sum (page 2711) 384 32 118040 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2711x11_13 : Sum (page 2711) 352 64 272525 := join (a:=352) (n:=32) (m:=32) (z:=154485) (w:=118040) p2711x11_12 p2711x12_13
private theorem p2711x13_14 : Sum (page 2711) 416 32 (-3696) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2711x14_15 : Sum (page 2711) 448 3 66505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2711x13_15 : Sum (page 2711) 416 35 62809 := join (a:=416) (n:=32) (m:=3) (z:=(-3696)) (w:=66505) p2711x13_14 p2711x14_15
private theorem p2711x11_15 : Sum (page 2711) 352 99 335334 := join (a:=352) (n:=64) (m:=35) (z:=272525) (w:=62809) p2711x11_13 p2711x13_15
private theorem p2711x7_15 : Sum (page 2711) 224 227 318597 := join (a:=224) (n:=128) (m:=99) (z:=(-16737)) (w:=335334) p2711x7_11 p2711x11_15
private theorem p2711x0_15 : Sum (page 2711) 0 451 170011 := join (a:=0) (n:=224) (m:=227) (z:=(-148586)) (w:=318597) p2711x0_7 p2711x7_15
private theorem r2711 : Mixed 2711 2712 := rect_one (certify (K:=798) (blocks:=451) (s:=(-3228)) (t:=170011) (by decide +kernel) s2711x0_5 p2711x0_15 (by decide +kernel))
private theorem g2711 : Mixed 2712 2713 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s2713x0_1 : Sum (candidate 2713) 1 192 (-5738) := checked (by decide +kernel)
private theorem s2713x1_2 : Sum (candidate 2713) 193 192 11976 := checked (by decide +kernel)
private theorem s2713x0_2 : Sum (candidate 2713) 1 384 6238 := join (a:=1) (n:=192) (m:=192) (z:=(-5738)) (w:=11976) s2713x0_1 s2713x1_2
private theorem s2713x2_3 : Sum (candidate 2713) 385 192 944 := checked (by decide +kernel)
private theorem s2713x3_4 : Sum (candidate 2713) 577 192 (-13921) := checked (by decide +kernel)
private theorem s2713x4_5 : Sum (candidate 2713) 769 31 3853 := checked (by decide +kernel)
private theorem s2713x3_5 : Sum (candidate 2713) 577 223 (-10068) := join (a:=577) (n:=192) (m:=31) (z:=(-13921)) (w:=3853) s2713x3_4 s2713x4_5
private theorem s2713x2_5 : Sum (candidate 2713) 385 415 (-9124) := join (a:=385) (n:=192) (m:=223) (z:=944) (w:=(-10068)) s2713x2_3 s2713x3_5
private theorem s2713x0_5 : Sum (candidate 2713) 1 799 (-2886) := join (a:=1) (n:=384) (m:=415) (z:=6238) (w:=(-9124)) s2713x0_2 s2713x2_5
private theorem p2713x0_1 : Sum (page 2713) 0 32 339549 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2713x1_2 : Sum (page 2713) 32 32 (-273537) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2713x2_3 : Sum (page 2713) 64 32 (-349635) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2713x1_3 : Sum (page 2713) 32 64 (-623172) := join (a:=32) (n:=32) (m:=32) (z:=(-273537)) (w:=(-349635)) p2713x1_2 p2713x2_3
private theorem p2713x0_3 : Sum (page 2713) 0 96 (-283623) := join (a:=0) (n:=32) (m:=64) (z:=339549) (w:=(-623172)) p2713x0_1 p2713x1_3
private theorem p2713x3_4 : Sum (page 2713) 96 32 247873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2713x4_5 : Sum (page 2713) 128 32 36841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2713x3_5 : Sum (page 2713) 96 64 284714 := join (a:=96) (n:=32) (m:=32) (z:=247873) (w:=36841) p2713x3_4 p2713x4_5
private theorem p2713x5_6 : Sum (page 2713) 160 32 11936 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2713x6_7 : Sum (page 2713) 192 32 (-161488) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2713x5_7 : Sum (page 2713) 160 64 (-149552) := join (a:=160) (n:=32) (m:=32) (z:=11936) (w:=(-161488)) p2713x5_6 p2713x6_7
private theorem p2713x3_7 : Sum (page 2713) 96 128 135162 := join (a:=96) (n:=64) (m:=64) (z:=284714) (w:=(-149552)) p2713x3_5 p2713x5_7
private theorem p2713x0_7 : Sum (page 2713) 0 224 (-148461) := join (a:=0) (n:=96) (m:=128) (z:=(-283623)) (w:=135162) p2713x0_3 p2713x3_7
private theorem p2713x7_8 : Sum (page 2713) 224 32 178287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2713x8_9 : Sum (page 2713) 256 32 144598 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2713x7_9 : Sum (page 2713) 224 64 322885 := join (a:=224) (n:=32) (m:=32) (z:=178287) (w:=144598) p2713x7_8 p2713x8_9
private theorem p2713x9_10 : Sum (page 2713) 288 32 (-256844) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2713x10_11 : Sum (page 2713) 320 32 (-82789) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2713x9_11 : Sum (page 2713) 288 64 (-339633) := join (a:=288) (n:=32) (m:=32) (z:=(-256844)) (w:=(-82789)) p2713x9_10 p2713x10_11
private theorem p2713x7_11 : Sum (page 2713) 224 128 (-16748) := join (a:=224) (n:=64) (m:=64) (z:=322885) (w:=(-339633)) p2713x7_9 p2713x9_11
private theorem p2713x11_12 : Sum (page 2713) 352 32 154312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2713x12_13 : Sum (page 2713) 384 32 117971 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2713x11_13 : Sum (page 2713) 352 64 272283 := join (a:=352) (n:=32) (m:=32) (z:=154312) (w:=117971) p2713x11_12 p2713x12_13
private theorem p2713x13_14 : Sum (page 2713) 416 32 (-3675) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2713x14_15 : Sum (page 2713) 448 2 67278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2713x13_15 : Sum (page 2713) 416 34 63603 := join (a:=416) (n:=32) (m:=2) (z:=(-3675)) (w:=67278) p2713x13_14 p2713x14_15
private theorem p2713x11_15 : Sum (page 2713) 352 98 335886 := join (a:=352) (n:=64) (m:=34) (z:=272283) (w:=63603) p2713x11_13 p2713x13_15
private theorem p2713x7_15 : Sum (page 2713) 224 226 319138 := join (a:=224) (n:=128) (m:=98) (z:=(-16748)) (w:=335886) p2713x7_11 p2713x11_15
private theorem p2713x0_15 : Sum (page 2713) 0 450 170677 := join (a:=0) (n:=224) (m:=226) (z:=(-148461)) (w:=319138) p2713x0_7 p2713x7_15
private theorem r2713 : Mixed 2713 2714 := rect_one (certify (K:=799) (blocks:=450) (s:=(-2886)) (t:=170677) (by decide +kernel) s2713x0_5 p2713x0_15 (by decide +kernel))
private theorem g2713 : Mixed 2714 2719 := from_sparse (skip_interval (n:=5) (w:=0x2058100602) (by decide +kernel))
private theorem s2719x0_1 : Sum (candidate 2719) 1 192 (-5851) := checked (by decide +kernel)
private theorem s2719x1_2 : Sum (candidate 2719) 193 192 11687 := checked (by decide +kernel)
private theorem s2719x0_2 : Sum (candidate 2719) 1 384 5836 := join (a:=1) (n:=192) (m:=192) (z:=(-5851)) (w:=11687) s2719x0_1 s2719x1_2
private theorem s2719x2_3 : Sum (candidate 2719) 385 192 814 := checked (by decide +kernel)
private theorem s2719x3_4 : Sum (candidate 2719) 577 192 (-13528) := checked (by decide +kernel)
private theorem s2719x4_5 : Sum (candidate 2719) 769 30 3938 := checked (by decide +kernel)
private theorem s2719x3_5 : Sum (candidate 2719) 577 222 (-9590) := join (a:=577) (n:=192) (m:=30) (z:=(-13528)) (w:=3938) s2719x3_4 s2719x4_5
private theorem s2719x2_5 : Sum (candidate 2719) 385 414 (-8776) := join (a:=385) (n:=192) (m:=222) (z:=814) (w:=(-9590)) s2719x2_3 s2719x3_5
private theorem s2719x0_5 : Sum (candidate 2719) 1 798 (-2940) := join (a:=1) (n:=384) (m:=414) (z:=5836) (w:=(-8776)) s2719x0_2 s2719x2_5
private theorem p2719x0_1 : Sum (page 2719) 0 32 338748 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2719x1_2 : Sum (page 2719) 32 32 (-273007) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2719x2_3 : Sum (page 2719) 64 32 (-348812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2719x1_3 : Sum (page 2719) 32 64 (-621819) := join (a:=32) (n:=32) (m:=32) (z:=(-273007)) (w:=(-348812)) p2719x1_2 p2719x2_3
private theorem p2719x0_3 : Sum (page 2719) 0 96 (-283071) := join (a:=0) (n:=32) (m:=64) (z:=338748) (w:=(-621819)) p2719x0_1 p2719x1_3
private theorem p2719x3_4 : Sum (page 2719) 96 32 247436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2719x4_5 : Sum (page 2719) 128 32 36786 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2719x3_5 : Sum (page 2719) 96 64 284222 := join (a:=96) (n:=32) (m:=32) (z:=247436) (w:=36786) p2719x3_4 p2719x4_5
private theorem p2719x5_6 : Sum (page 2719) 160 32 11894 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2719x6_7 : Sum (page 2719) 192 32 (-161158) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2719x5_7 : Sum (page 2719) 160 64 (-149264) := join (a:=160) (n:=32) (m:=32) (z:=11894) (w:=(-161158)) p2719x5_6 p2719x6_7
private theorem p2719x3_7 : Sum (page 2719) 96 128 134958 := join (a:=96) (n:=64) (m:=64) (z:=284222) (w:=(-149264)) p2719x3_5 p2719x5_7
private theorem p2719x0_7 : Sum (page 2719) 0 224 (-148113) := join (a:=0) (n:=96) (m:=128) (z:=(-283071)) (w:=134958) p2719x0_3 p2719x3_7
private theorem p2719x7_8 : Sum (page 2719) 224 32 177889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2719x8_9 : Sum (page 2719) 256 32 144334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2719x7_9 : Sum (page 2719) 224 64 322223 := join (a:=224) (n:=32) (m:=32) (z:=177889) (w:=144334) p2719x7_8 p2719x8_9
private theorem p2719x9_10 : Sum (page 2719) 288 32 (-256178) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2719x10_11 : Sum (page 2719) 320 32 (-82636) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2719x9_11 : Sum (page 2719) 288 64 (-338814) := join (a:=288) (n:=32) (m:=32) (z:=(-256178)) (w:=(-82636)) p2719x9_10 p2719x10_11
private theorem p2719x7_11 : Sum (page 2719) 224 128 (-16591) := join (a:=224) (n:=64) (m:=64) (z:=322223) (w:=(-338814)) p2719x7_9 p2719x9_11
private theorem p2719x11_12 : Sum (page 2719) 352 32 154002 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2719x12_13 : Sum (page 2719) 384 32 117744 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2719x11_13 : Sum (page 2719) 352 64 271746 := join (a:=352) (n:=32) (m:=32) (z:=154002) (w:=117744) p2719x11_12 p2719x12_13
private theorem p2719x13_14 : Sum (page 2719) 416 32 (-3648) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2719x14_15 : Sum (page 2719) 448 2 67127 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2719x13_15 : Sum (page 2719) 416 34 63479 := join (a:=416) (n:=32) (m:=2) (z:=(-3648)) (w:=67127) p2719x13_14 p2719x14_15
private theorem p2719x11_15 : Sum (page 2719) 352 98 335225 := join (a:=352) (n:=64) (m:=34) (z:=271746) (w:=63479) p2719x11_13 p2719x13_15
private theorem p2719x7_15 : Sum (page 2719) 224 226 318634 := join (a:=224) (n:=128) (m:=98) (z:=(-16591)) (w:=335225) p2719x7_11 p2719x11_15
private theorem p2719x0_15 : Sum (page 2719) 0 450 170521 := join (a:=0) (n:=224) (m:=226) (z:=(-148113)) (w:=318634) p2719x0_7 p2719x7_15
private theorem r2719 : Mixed 2719 2720 := rect_one (certify (K:=798) (blocks:=450) (s:=(-2940)) (t:=170521) (by decide +kernel) s2719x0_5 p2719x0_15 (by decide +kernel))
private theorem g2719 : Mixed 2720 2729 := from_sparse (skip_interval (n:=9) (w:=0x80d8083204038080620) (by decide +kernel))
private theorem h0_1 : Mixed 2371 2372 := r2371
private theorem h1_2 : Mixed 2372 2377 := g2371
private theorem h2_3 : Mixed 2377 2378 := r2377
private theorem h1_3 : Mixed 2372 2378 := mixed_join (b:=2377) h1_2 h2_3
private theorem h0_3 : Mixed 2371 2378 := mixed_join (b:=2372) h0_1 h1_3
private theorem h3_4 : Mixed 2378 2381 := g2377
private theorem h4_5 : Mixed 2381 2382 := r2381
private theorem h5_6 : Mixed 2382 2383 := g2381
private theorem h4_6 : Mixed 2381 2383 := mixed_join (b:=2382) h4_5 h5_6
private theorem h3_6 : Mixed 2378 2383 := mixed_join (b:=2381) h3_4 h4_6
private theorem h0_6 : Mixed 2371 2383 := mixed_join (b:=2378) h0_3 h3_6
private theorem h6_7 : Mixed 2383 2384 := r2383
private theorem h7_8 : Mixed 2384 2389 := g2383
private theorem h8_9 : Mixed 2389 2390 := r2389
private theorem h7_9 : Mixed 2384 2390 := mixed_join (b:=2389) h7_8 h8_9
private theorem h6_9 : Mixed 2383 2390 := mixed_join (b:=2384) h6_7 h7_9
private theorem h9_10 : Mixed 2390 2393 := g2389
private theorem h10_11 : Mixed 2393 2394 := r2393
private theorem h11_12 : Mixed 2394 2399 := g2393
private theorem h10_12 : Mixed 2393 2399 := mixed_join (b:=2394) h10_11 h11_12
private theorem h9_12 : Mixed 2390 2399 := mixed_join (b:=2393) h9_10 h10_12
private theorem h6_12 : Mixed 2383 2399 := mixed_join (b:=2390) h6_9 h9_12
private theorem h0_12 : Mixed 2371 2399 := mixed_join (b:=2383) h0_6 h6_12
private theorem h12_13 : Mixed 2399 2400 := r2399
private theorem h13_14 : Mixed 2400 2401 := g2399
private theorem h14_15 : Mixed 2401 2402 := r2401
private theorem h13_15 : Mixed 2400 2402 := mixed_join (b:=2401) h13_14 h14_15
private theorem h12_15 : Mixed 2399 2402 := mixed_join (b:=2400) h12_13 h13_15
private theorem h15_16 : Mixed 2402 2411 := g2401
private theorem h16_17 : Mixed 2411 2412 := r2411
private theorem h17_18 : Mixed 2412 2417 := g2411
private theorem h16_18 : Mixed 2411 2417 := mixed_join (b:=2412) h16_17 h17_18
private theorem h15_18 : Mixed 2402 2417 := mixed_join (b:=2411) h15_16 h16_18
private theorem h12_18 : Mixed 2399 2417 := mixed_join (b:=2402) h12_15 h15_18
private theorem h18_19 : Mixed 2417 2418 := r2417
private theorem h19_20 : Mixed 2418 2423 := g2417
private theorem h20_21 : Mixed 2423 2424 := r2423
private theorem h19_21 : Mixed 2418 2424 := mixed_join (b:=2423) h19_20 h20_21
private theorem h18_21 : Mixed 2417 2424 := mixed_join (b:=2418) h18_19 h19_21
private theorem h21_22 : Mixed 2424 2437 := g2423
private theorem h22_23 : Mixed 2437 2438 := r2437
private theorem h23_24 : Mixed 2438 2441 := g2437
private theorem h22_24 : Mixed 2437 2441 := mixed_join (b:=2438) h22_23 h23_24
private theorem h21_24 : Mixed 2424 2441 := mixed_join (b:=2437) h21_22 h22_24
private theorem h18_24 : Mixed 2417 2441 := mixed_join (b:=2424) h18_21 h21_24
private theorem h12_24 : Mixed 2399 2441 := mixed_join (b:=2417) h12_18 h18_24
private theorem h0_24 : Mixed 2371 2441 := mixed_join (b:=2399) h0_12 h12_24
private theorem h24_25 : Mixed 2441 2442 := r2441
private theorem h25_26 : Mixed 2442 2447 := g2441
private theorem h26_27 : Mixed 2447 2448 := r2447
private theorem h25_27 : Mixed 2442 2448 := mixed_join (b:=2447) h25_26 h26_27
private theorem h24_27 : Mixed 2441 2448 := mixed_join (b:=2442) h24_25 h25_27
private theorem h27_28 : Mixed 2448 2459 := g2447
private theorem h28_29 : Mixed 2459 2460 := r2459
private theorem h29_30 : Mixed 2460 2467 := g2459
private theorem h28_30 : Mixed 2459 2467 := mixed_join (b:=2460) h28_29 h29_30
private theorem h27_30 : Mixed 2448 2467 := mixed_join (b:=2459) h27_28 h28_30
private theorem h24_30 : Mixed 2441 2467 := mixed_join (b:=2448) h24_27 h27_30
private theorem h30_31 : Mixed 2467 2468 := r2467
private theorem h31_32 : Mixed 2468 2473 := g2467
private theorem h32_33 : Mixed 2473 2474 := r2473
private theorem h31_33 : Mixed 2468 2474 := mixed_join (b:=2473) h31_32 h32_33
private theorem h30_33 : Mixed 2467 2474 := mixed_join (b:=2468) h30_31 h31_33
private theorem h33_34 : Mixed 2474 2477 := g2473
private theorem h34_35 : Mixed 2477 2478 := r2477
private theorem h35_36 : Mixed 2478 2503 := g2477
private theorem h34_36 : Mixed 2477 2503 := mixed_join (b:=2478) h34_35 h35_36
private theorem h33_36 : Mixed 2474 2503 := mixed_join (b:=2477) h33_34 h34_36
private theorem h30_36 : Mixed 2467 2503 := mixed_join (b:=2474) h30_33 h33_36
private theorem h24_36 : Mixed 2441 2503 := mixed_join (b:=2467) h24_30 h30_36
private theorem h36_37 : Mixed 2503 2504 := r2503
private theorem h37_38 : Mixed 2504 2521 := g2503
private theorem h38_39 : Mixed 2521 2522 := r2521
private theorem h37_39 : Mixed 2504 2522 := mixed_join (b:=2521) h37_38 h38_39
private theorem h36_39 : Mixed 2503 2522 := mixed_join (b:=2504) h36_37 h37_39
private theorem h39_40 : Mixed 2522 2531 := g2521
private theorem h40_41 : Mixed 2531 2532 := r2531
private theorem h41_42 : Mixed 2532 2539 := g2531
private theorem h40_42 : Mixed 2531 2539 := mixed_join (b:=2532) h40_41 h41_42
private theorem h39_42 : Mixed 2522 2539 := mixed_join (b:=2531) h39_40 h40_42
private theorem h36_42 : Mixed 2503 2539 := mixed_join (b:=2522) h36_39 h39_42
private theorem h42_43 : Mixed 2539 2540 := r2539
private theorem h43_44 : Mixed 2540 2543 := g2539
private theorem h44_45 : Mixed 2543 2544 := r2543
private theorem h43_45 : Mixed 2540 2544 := mixed_join (b:=2543) h43_44 h44_45
private theorem h42_45 : Mixed 2539 2544 := mixed_join (b:=2540) h42_43 h43_45
private theorem h45_46 : Mixed 2544 2549 := g2543
private theorem h46_47 : Mixed 2549 2550 := r2549
private theorem h47_48 : Mixed 2550 2551 := g2549
private theorem h46_48 : Mixed 2549 2551 := mixed_join (b:=2550) h46_47 h47_48
private theorem h45_48 : Mixed 2544 2551 := mixed_join (b:=2549) h45_46 h46_48
private theorem h42_48 : Mixed 2539 2551 := mixed_join (b:=2544) h42_45 h45_48
private theorem h36_48 : Mixed 2503 2551 := mixed_join (b:=2539) h36_42 h42_48
private theorem h24_48 : Mixed 2441 2551 := mixed_join (b:=2503) h24_36 h36_48
private theorem h0_48 : Mixed 2371 2551 := mixed_join (b:=2441) h0_24 h24_48
private theorem h48_49 : Mixed 2551 2552 := r2551
private theorem h49_50 : Mixed 2552 2557 := g2551
private theorem h50_51 : Mixed 2557 2558 := r2557
private theorem h49_51 : Mixed 2552 2558 := mixed_join (b:=2557) h49_50 h50_51
private theorem h48_51 : Mixed 2551 2558 := mixed_join (b:=2552) h48_49 h49_51
private theorem h51_52 : Mixed 2558 2579 := g2557
private theorem h52_53 : Mixed 2579 2580 := r2579
private theorem h53_54 : Mixed 2580 2591 := g2579
private theorem h52_54 : Mixed 2579 2591 := mixed_join (b:=2580) h52_53 h53_54
private theorem h51_54 : Mixed 2558 2591 := mixed_join (b:=2579) h51_52 h52_54
private theorem h48_54 : Mixed 2551 2591 := mixed_join (b:=2558) h48_51 h51_54
private theorem h54_55 : Mixed 2591 2592 := r2591
private theorem h55_56 : Mixed 2592 2593 := g2591
private theorem h56_57 : Mixed 2593 2594 := r2593
private theorem h55_57 : Mixed 2592 2594 := mixed_join (b:=2593) h55_56 h56_57
private theorem h54_57 : Mixed 2591 2594 := mixed_join (b:=2592) h54_55 h55_57
private theorem h57_58 : Mixed 2594 2609 := g2593
private theorem h58_59 : Mixed 2609 2610 := r2609
private theorem h59_60 : Mixed 2610 2617 := g2609
private theorem h58_60 : Mixed 2609 2617 := mixed_join (b:=2610) h58_59 h59_60
private theorem h57_60 : Mixed 2594 2617 := mixed_join (b:=2609) h57_58 h58_60
private theorem h54_60 : Mixed 2591 2617 := mixed_join (b:=2594) h54_57 h57_60
private theorem h48_60 : Mixed 2551 2617 := mixed_join (b:=2591) h48_54 h54_60
private theorem h60_61 : Mixed 2617 2618 := r2617
private theorem h61_62 : Mixed 2618 2621 := g2617
private theorem h62_63 : Mixed 2621 2622 := r2621
private theorem h61_63 : Mixed 2618 2622 := mixed_join (b:=2621) h61_62 h62_63
private theorem h60_63 : Mixed 2617 2622 := mixed_join (b:=2618) h60_61 h61_63
private theorem h63_64 : Mixed 2622 2633 := g2621
private theorem h64_65 : Mixed 2633 2634 := r2633
private theorem h65_66 : Mixed 2634 2647 := g2633
private theorem h64_66 : Mixed 2633 2647 := mixed_join (b:=2634) h64_65 h65_66
private theorem h63_66 : Mixed 2622 2647 := mixed_join (b:=2633) h63_64 h64_66
private theorem h60_66 : Mixed 2617 2647 := mixed_join (b:=2622) h60_63 h63_66
private theorem h66_67 : Mixed 2647 2648 := r2647
private theorem h67_68 : Mixed 2648 2657 := g2647
private theorem h68_69 : Mixed 2657 2658 := r2657
private theorem h67_69 : Mixed 2648 2658 := mixed_join (b:=2657) h67_68 h68_69
private theorem h66_69 : Mixed 2647 2658 := mixed_join (b:=2648) h66_67 h67_69
private theorem h69_70 : Mixed 2658 2659 := g2657
private theorem h70_71 : Mixed 2659 2660 := r2659
private theorem h71_72 : Mixed 2660 2663 := g2659
private theorem h70_72 : Mixed 2659 2663 := mixed_join (b:=2660) h70_71 h71_72
private theorem h69_72 : Mixed 2658 2663 := mixed_join (b:=2659) h69_70 h70_72
private theorem h66_72 : Mixed 2647 2663 := mixed_join (b:=2658) h66_69 h69_72
private theorem h60_72 : Mixed 2617 2663 := mixed_join (b:=2647) h60_66 h66_72
private theorem h48_72 : Mixed 2551 2663 := mixed_join (b:=2617) h48_60 h60_72
private theorem h72_73 : Mixed 2663 2664 := r2663
private theorem h73_74 : Mixed 2664 2671 := g2663
private theorem h74_75 : Mixed 2671 2672 := r2671
private theorem h73_75 : Mixed 2664 2672 := mixed_join (b:=2671) h73_74 h74_75
private theorem h72_75 : Mixed 2663 2672 := mixed_join (b:=2664) h72_73 h73_75
private theorem h75_76 : Mixed 2672 2677 := g2671
private theorem h76_77 : Mixed 2677 2678 := r2677
private theorem h77_78 : Mixed 2678 2683 := g2677
private theorem h76_78 : Mixed 2677 2683 := mixed_join (b:=2678) h76_77 h77_78
private theorem h75_78 : Mixed 2672 2683 := mixed_join (b:=2677) h75_76 h76_78
private theorem h72_78 : Mixed 2663 2683 := mixed_join (b:=2672) h72_75 h75_78
private theorem h78_79 : Mixed 2683 2684 := r2683
private theorem h79_80 : Mixed 2684 2687 := g2683
private theorem h80_81 : Mixed 2687 2688 := r2687
private theorem h79_81 : Mixed 2684 2688 := mixed_join (b:=2687) h79_80 h80_81
private theorem h78_81 : Mixed 2683 2688 := mixed_join (b:=2684) h78_79 h79_81
private theorem h81_82 : Mixed 2688 2689 := g2687
private theorem h82_83 : Mixed 2689 2690 := r2689
private theorem h83_84 : Mixed 2690 2693 := g2689
private theorem h82_84 : Mixed 2689 2693 := mixed_join (b:=2690) h82_83 h83_84
private theorem h81_84 : Mixed 2688 2693 := mixed_join (b:=2689) h81_82 h82_84
private theorem h78_84 : Mixed 2683 2693 := mixed_join (b:=2688) h78_81 h81_84
private theorem h72_84 : Mixed 2663 2693 := mixed_join (b:=2683) h72_78 h78_84
private theorem h84_85 : Mixed 2693 2694 := r2693
private theorem h85_86 : Mixed 2694 2699 := g2693
private theorem h86_87 : Mixed 2699 2700 := r2699
private theorem h85_87 : Mixed 2694 2700 := mixed_join (b:=2699) h85_86 h86_87
private theorem h84_87 : Mixed 2693 2700 := mixed_join (b:=2694) h84_85 h85_87
private theorem h87_88 : Mixed 2700 2707 := g2699
private theorem h88_89 : Mixed 2707 2708 := r2707
private theorem h89_90 : Mixed 2708 2711 := g2707
private theorem h88_90 : Mixed 2707 2711 := mixed_join (b:=2708) h88_89 h89_90
private theorem h87_90 : Mixed 2700 2711 := mixed_join (b:=2707) h87_88 h88_90
private theorem h84_90 : Mixed 2693 2711 := mixed_join (b:=2700) h84_87 h87_90
private theorem h90_91 : Mixed 2711 2712 := r2711
private theorem h91_92 : Mixed 2712 2713 := g2711
private theorem h92_93 : Mixed 2713 2714 := r2713
private theorem h91_93 : Mixed 2712 2714 := mixed_join (b:=2713) h91_92 h92_93
private theorem h90_93 : Mixed 2711 2714 := mixed_join (b:=2712) h90_91 h91_93
private theorem h93_94 : Mixed 2714 2719 := g2713
private theorem h94_95 : Mixed 2719 2720 := r2719
private theorem h95_96 : Mixed 2720 2729 := g2719
private theorem h94_96 : Mixed 2719 2729 := mixed_join (b:=2720) h94_95 h95_96
private theorem h93_96 : Mixed 2714 2729 := mixed_join (b:=2719) h93_94 h94_96
private theorem h90_96 : Mixed 2711 2729 := mixed_join (b:=2714) h90_93 h93_96
private theorem h84_96 : Mixed 2693 2729 := mixed_join (b:=2711) h84_90 h90_96
private theorem h72_96 : Mixed 2663 2729 := mixed_join (b:=2693) h72_84 h84_96
private theorem h48_96 : Mixed 2551 2729 := mixed_join (b:=2663) h48_72 h72_96
private theorem h0_96 : Mixed 2371 2729 := mixed_join (b:=2551) h0_48 h48_96
public theorem rows : Mixed 2371 2729 := h0_96
end ButheNumeric.Rect.RectGroup008
