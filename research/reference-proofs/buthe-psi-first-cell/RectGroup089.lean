module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup089
private theorem s39863x0_1 : Sum (candidate 39863) 1 192 (-1320) := checked (by decide +kernel)
private theorem s39863x1_2 : Sum (candidate 39863) 193 15 501 := checked (by decide +kernel)
private theorem s39863x0_2 : Sum (candidate 39863) 1 207 (-819) := join (a:=1) (n:=192) (m:=15) (z:=(-1320)) (w:=501) s39863x0_1 s39863x1_2
private theorem p39863x0_1 : Sum (page 39863) 0 32 23085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39863x1_2 : Sum (page 39863) 32 32 (-18614) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39863x0_2 : Sum (page 39863) 0 64 4471 := join (a:=0) (n:=32) (m:=32) (z:=23085) (w:=(-18614)) p39863x0_1 p39863x1_2
private theorem p39863x2_3 : Sum (page 39863) 64 32 (-23779) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39863x3_4 : Sum (page 39863) 96 22 43312 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39863x2_4 : Sum (page 39863) 64 54 19533 := join (a:=64) (n:=32) (m:=22) (z:=(-23779)) (w:=43312) p39863x2_3 p39863x3_4
private theorem p39863x0_4 : Sum (page 39863) 0 118 24004 := join (a:=0) (n:=64) (m:=54) (z:=4471) (w:=19533) p39863x0_2 p39863x2_4
private theorem r39863 : Mixed 39863 39864 := rect_one (certify (K:=207) (blocks:=118) (s:=(-819)) (t:=24004) (by decide +kernel) s39863x0_2 p39863x0_4 (by decide +kernel))
private theorem g39863 : Mixed 39864 39869 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s39869x0_1 : Sum (candidate 39869) 1 192 (-1328) := checked (by decide +kernel)
private theorem s39869x1_2 : Sum (candidate 39869) 193 15 511 := checked (by decide +kernel)
private theorem s39869x0_2 : Sum (candidate 39869) 1 207 (-817) := join (a:=1) (n:=192) (m:=15) (z:=(-1328)) (w:=511) s39869x0_1 s39869x1_2
private theorem p39869x0_1 : Sum (page 39869) 0 32 23107 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39869x1_2 : Sum (page 39869) 32 32 (-18620) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39869x0_2 : Sum (page 39869) 0 64 4487 := join (a:=0) (n:=32) (m:=32) (z:=23107) (w:=(-18620)) p39869x0_1 p39869x1_2
private theorem p39869x2_3 : Sum (page 39869) 64 32 (-23796) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39869x3_4 : Sum (page 39869) 96 22 43311 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39869x2_4 : Sum (page 39869) 64 54 19515 := join (a:=64) (n:=32) (m:=22) (z:=(-23796)) (w:=43311) p39869x2_3 p39869x3_4
private theorem p39869x0_4 : Sum (page 39869) 0 118 24002 := join (a:=0) (n:=64) (m:=54) (z:=4487) (w:=19515) p39869x0_2 p39869x2_4
private theorem r39869 : Mixed 39869 39870 := rect_one (certify (K:=207) (blocks:=118) (s:=(-817)) (t:=24002) (by decide +kernel) s39869x0_2 p39869x0_4 (by decide +kernel))
private theorem g39869 : Mixed 39870 39877 := from_sparse (skip_interval (n:=7) (w:=0x10fa02019001a02) (by decide +kernel))
private theorem s39877x0_1 : Sum (candidate 39877) 1 192 (-1348) := checked (by decide +kernel)
private theorem s39877x1_2 : Sum (candidate 39877) 193 15 519 := checked (by decide +kernel)
private theorem s39877x0_2 : Sum (candidate 39877) 1 207 (-829) := join (a:=1) (n:=192) (m:=15) (z:=(-1348)) (w:=519) s39877x0_1 s39877x1_2
private theorem p39877x0_1 : Sum (page 39877) 0 32 23049 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39877x1_2 : Sum (page 39877) 32 32 (-18571) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39877x0_2 : Sum (page 39877) 0 64 4478 := join (a:=0) (n:=32) (m:=32) (z:=23049) (w:=(-18571)) p39877x0_1 p39877x1_2
private theorem p39877x2_3 : Sum (page 39877) 64 32 (-23738) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39877x3_4 : Sum (page 39877) 96 22 43274 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39877x2_4 : Sum (page 39877) 64 54 19536 := join (a:=64) (n:=32) (m:=22) (z:=(-23738)) (w:=43274) p39877x2_3 p39877x3_4
private theorem p39877x0_4 : Sum (page 39877) 0 118 24014 := join (a:=0) (n:=64) (m:=54) (z:=4478) (w:=19536) p39877x0_2 p39877x2_4
private theorem r39877 : Mixed 39877 39878 := rect_one (certify (K:=207) (blocks:=118) (s:=(-829)) (t:=24014) (by decide +kernel) s39877x0_2 p39877x0_4 (by decide +kernel))
private theorem g39877 : Mixed 39878 39883 := from_sparse (skip_interval (n:=5) (w:=0x2098203602) (by decide +kernel))
private theorem s39883x0_1 : Sum (candidate 39883) 1 192 (-1354) := checked (by decide +kernel)
private theorem s39883x1_2 : Sum (candidate 39883) 193 15 523 := checked (by decide +kernel)
private theorem s39883x0_2 : Sum (candidate 39883) 1 207 (-831) := join (a:=1) (n:=192) (m:=15) (z:=(-1354)) (w:=523) s39883x0_1 s39883x1_2
private theorem p39883x0_1 : Sum (page 39883) 0 32 23061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39883x1_2 : Sum (page 39883) 32 32 (-18558) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39883x0_2 : Sum (page 39883) 0 64 4503 := join (a:=0) (n:=32) (m:=32) (z:=23061) (w:=(-18558)) p39883x0_1 p39883x1_2
private theorem p39883x2_3 : Sum (page 39883) 64 32 (-23762) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39883x3_4 : Sum (page 39883) 96 22 43275 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39883x2_4 : Sum (page 39883) 64 54 19513 := join (a:=64) (n:=32) (m:=22) (z:=(-23762)) (w:=43275) p39883x2_3 p39883x3_4
private theorem p39883x0_4 : Sum (page 39883) 0 118 24016 := join (a:=0) (n:=64) (m:=54) (z:=4503) (w:=19513) p39883x0_2 p39883x2_4
private theorem r39883 : Mixed 39883 39884 := rect_one (certify (K:=207) (blocks:=118) (s:=(-831)) (t:=24016) (by decide +kernel) s39883x0_2 p39883x0_4 (by decide +kernel))
private theorem g39883 : Mixed 39884 39887 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s39887x0_1 : Sum (candidate 39887) 1 192 (-1383) := checked (by decide +kernel)
private theorem s39887x1_2 : Sum (candidate 39887) 193 15 533 := checked (by decide +kernel)
private theorem s39887x0_2 : Sum (candidate 39887) 1 207 (-850) := join (a:=1) (n:=192) (m:=15) (z:=(-1383)) (w:=533) s39887x0_1 s39887x1_2
private theorem p39887x0_1 : Sum (page 39887) 0 32 23073 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39887x1_2 : Sum (page 39887) 32 32 (-18555) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39887x0_2 : Sum (page 39887) 0 64 4518 := join (a:=0) (n:=32) (m:=32) (z:=23073) (w:=(-18555)) p39887x0_1 p39887x1_2
private theorem p39887x2_3 : Sum (page 39887) 64 32 (-23741) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39887x3_4 : Sum (page 39887) 96 22 43258 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39887x2_4 : Sum (page 39887) 64 54 19517 := join (a:=64) (n:=32) (m:=22) (z:=(-23741)) (w:=43258) p39887x2_3 p39887x3_4
private theorem p39887x0_4 : Sum (page 39887) 0 118 24035 := join (a:=0) (n:=64) (m:=54) (z:=4518) (w:=19517) p39887x0_2 p39887x2_4
private theorem r39887 : Mixed 39887 39888 := rect_one (certify (K:=207) (blocks:=118) (s:=(-850)) (t:=24035) (by decide +kernel) s39887x0_2 p39887x0_4 (by decide +kernel))
private theorem g39887 : Mixed 39888 39901 := from_sparse (skip_interval (n:=13) (w:=0x4088081208028080e0401808e210) (by decide +kernel))
private theorem s39901x0_1 : Sum (candidate 39901) 1 192 (-1396) := checked (by decide +kernel)
private theorem s39901x1_2 : Sum (candidate 39901) 193 15 548 := checked (by decide +kernel)
private theorem s39901x0_2 : Sum (candidate 39901) 1 207 (-848) := join (a:=1) (n:=192) (m:=15) (z:=(-1396)) (w:=548) s39901x0_1 s39901x1_2
private theorem p39901x0_1 : Sum (page 39901) 0 32 23114 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39901x1_2 : Sum (page 39901) 32 32 (-18616) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39901x0_2 : Sum (page 39901) 0 64 4498 := join (a:=0) (n:=32) (m:=32) (z:=23114) (w:=(-18616)) p39901x0_1 p39901x1_2
private theorem p39901x2_3 : Sum (page 39901) 64 32 (-23716) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39901x3_4 : Sum (page 39901) 96 22 43251 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39901x2_4 : Sum (page 39901) 64 54 19535 := join (a:=64) (n:=32) (m:=22) (z:=(-23716)) (w:=43251) p39901x2_3 p39901x3_4
private theorem p39901x0_4 : Sum (page 39901) 0 118 24033 := join (a:=0) (n:=64) (m:=54) (z:=4498) (w:=19535) p39901x0_2 p39901x2_4
private theorem r39901 : Mixed 39901 39902 := rect_one (certify (K:=207) (blocks:=118) (s:=(-848)) (t:=24033) (by decide +kernel) s39901x0_2 p39901x0_4 (by decide +kernel))
private theorem g39901 : Mixed 39902 39929 := from_sparse (skip_interval (n:=27) (w:=0x2006020c8101a0201840160259810120253820d602018100e02028800602) (by decide +kernel))
private theorem s39929x0_1 : Sum (candidate 39929) 1 192 (-1364) := checked (by decide +kernel)
private theorem s39929x1_2 : Sum (candidate 39929) 193 15 565 := checked (by decide +kernel)
private theorem s39929x0_2 : Sum (candidate 39929) 1 207 (-799) := join (a:=1) (n:=192) (m:=15) (z:=(-1364)) (w:=565) s39929x0_1 s39929x1_2
private theorem p39929x0_1 : Sum (page 39929) 0 32 23047 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39929x1_2 : Sum (page 39929) 32 32 (-18587) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39929x0_2 : Sum (page 39929) 0 64 4460 := join (a:=0) (n:=32) (m:=32) (z:=23047) (w:=(-18587)) p39929x0_1 p39929x1_2
private theorem p39929x2_3 : Sum (page 39929) 64 32 (-23695) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39929x3_4 : Sum (page 39929) 96 22 43219 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39929x2_4 : Sum (page 39929) 64 54 19524 := join (a:=64) (n:=32) (m:=22) (z:=(-23695)) (w:=43219) p39929x2_3 p39929x3_4
private theorem p39929x0_4 : Sum (page 39929) 0 118 23984 := join (a:=0) (n:=64) (m:=54) (z:=4460) (w:=19524) p39929x0_2 p39929x2_4
private theorem r39929 : Mixed 39929 39930 := rect_one (certify (K:=207) (blocks:=118) (s:=(-799)) (t:=23984) (by decide +kernel) s39929x0_2 p39929x0_4 (by decide +kernel))
private theorem g39929 : Mixed 39930 39937 := from_sparse (skip_interval (n:=7) (w:=0x9c0a02288109202) (by decide +kernel))
private theorem s39937x0_1 : Sum (candidate 39937) 1 192 (-1373) := checked (by decide +kernel)
private theorem s39937x1_2 : Sum (candidate 39937) 193 15 562 := checked (by decide +kernel)
private theorem s39937x0_2 : Sum (candidate 39937) 1 207 (-811) := join (a:=1) (n:=192) (m:=15) (z:=(-1373)) (w:=562) s39937x0_1 s39937x1_2
private theorem p39937x0_1 : Sum (page 39937) 0 32 23064 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39937x1_2 : Sum (page 39937) 32 32 (-18623) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39937x0_2 : Sum (page 39937) 0 64 4441 := join (a:=0) (n:=32) (m:=32) (z:=23064) (w:=(-18623)) p39937x0_1 p39937x1_2
private theorem p39937x2_3 : Sum (page 39937) 64 32 (-23689) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39937x3_4 : Sum (page 39937) 96 22 43244 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39937x2_4 : Sum (page 39937) 64 54 19555 := join (a:=64) (n:=32) (m:=22) (z:=(-23689)) (w:=43244) p39937x2_3 p39937x3_4
private theorem p39937x0_4 : Sum (page 39937) 0 118 23996 := join (a:=0) (n:=64) (m:=54) (z:=4441) (w:=19555) p39937x0_2 p39937x2_4
private theorem r39937 : Mixed 39937 39938 := rect_one (certify (K:=207) (blocks:=118) (s:=(-811)) (t:=23996) (by decide +kernel) s39937x0_2 p39937x0_4 (by decide +kernel))
private theorem g39937 : Mixed 39938 39953 := from_sparse (skip_interval (n:=15) (w:=0x401202038105602018207602058100602) (by decide +kernel))
private theorem s39953x0_1 : Sum (candidate 39953) 1 192 (-1484) := checked (by decide +kernel)
private theorem s39953x1_2 : Sum (candidate 39953) 193 15 588 := checked (by decide +kernel)
private theorem s39953x0_2 : Sum (candidate 39953) 1 207 (-896) := join (a:=1) (n:=192) (m:=15) (z:=(-1484)) (w:=588) s39953x0_1 s39953x1_2
private theorem p39953x0_1 : Sum (page 39953) 0 32 23077 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39953x1_2 : Sum (page 39953) 32 32 (-18580) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39953x0_2 : Sum (page 39953) 0 64 4497 := join (a:=0) (n:=32) (m:=32) (z:=23077) (w:=(-18580)) p39953x0_1 p39953x1_2
private theorem p39953x2_3 : Sum (page 39953) 64 32 (-23683) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39953x3_4 : Sum (page 39953) 96 22 43267 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39953x2_4 : Sum (page 39953) 64 54 19584 := join (a:=64) (n:=32) (m:=22) (z:=(-23683)) (w:=43267) p39953x2_3 p39953x3_4
private theorem p39953x0_4 : Sum (page 39953) 0 118 24081 := join (a:=0) (n:=64) (m:=54) (z:=4497) (w:=19584) p39953x0_2 p39953x2_4
private theorem r39953 : Mixed 39953 39954 := rect_one (certify (K:=207) (blocks:=118) (s:=(-896)) (t:=24081) (by decide +kernel) s39953x0_2 p39953x0_4 (by decide +kernel))
private theorem g39953 : Mixed 39954 39971 := from_sparse (skip_interval (n:=17) (w:=0x20488022020281006022c8203e02018100a02) (by decide +kernel))
private theorem s39971x0_1 : Sum (candidate 39971) 1 192 (-1475) := checked (by decide +kernel)
private theorem s39971x1_2 : Sum (candidate 39971) 193 15 605 := checked (by decide +kernel)
private theorem s39971x0_2 : Sum (candidate 39971) 1 207 (-870) := join (a:=1) (n:=192) (m:=15) (z:=(-1475)) (w:=605) s39971x0_1 s39971x1_2
private theorem p39971x0_1 : Sum (page 39971) 0 32 22997 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39971x1_2 : Sum (page 39971) 32 32 (-18485) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39971x0_2 : Sum (page 39971) 0 64 4512 := join (a:=0) (n:=32) (m:=32) (z:=22997) (w:=(-18485)) p39971x0_1 p39971x1_2
private theorem p39971x2_3 : Sum (page 39971) 64 32 (-23728) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39971x3_4 : Sum (page 39971) 96 22 43271 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39971x2_4 : Sum (page 39971) 64 54 19543 := join (a:=64) (n:=32) (m:=22) (z:=(-23728)) (w:=43271) p39971x2_3 p39971x3_4
private theorem p39971x0_4 : Sum (page 39971) 0 118 24055 := join (a:=0) (n:=64) (m:=54) (z:=4512) (w:=19543) p39971x0_2 p39971x2_4
private theorem r39971 : Mixed 39971 39972 := rect_one (certify (K:=207) (blocks:=118) (s:=(-870)) (t:=24055) (by decide +kernel) s39971x0_2 p39971x0_4 (by decide +kernel))
private theorem g39971 : Mixed 39972 39979 := from_sparse (skip_interval (n:=7) (w:=0x80e08018088e04) (by decide +kernel))
private theorem s39979x0_1 : Sum (candidate 39979) 1 192 (-1501) := checked (by decide +kernel)
private theorem s39979x1_2 : Sum (candidate 39979) 193 15 630 := checked (by decide +kernel)
private theorem s39979x0_2 : Sum (candidate 39979) 1 207 (-871) := join (a:=1) (n:=192) (m:=15) (z:=(-1501)) (w:=630) s39979x0_1 s39979x1_2
private theorem p39979x0_1 : Sum (page 39979) 0 32 23038 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39979x1_2 : Sum (page 39979) 32 32 (-18530) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39979x0_2 : Sum (page 39979) 0 64 4508 := join (a:=0) (n:=32) (m:=32) (z:=23038) (w:=(-18530)) p39979x0_1 p39979x1_2
private theorem p39979x2_3 : Sum (page 39979) 64 32 (-23723) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39979x3_4 : Sum (page 39979) 96 22 43271 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39979x2_4 : Sum (page 39979) 64 54 19548 := join (a:=64) (n:=32) (m:=22) (z:=(-23723)) (w:=43271) p39979x2_3 p39979x3_4
private theorem p39979x0_4 : Sum (page 39979) 0 118 24056 := join (a:=0) (n:=64) (m:=54) (z:=4508) (w:=19548) p39979x0_2 p39979x2_4
private theorem r39979 : Mixed 39979 39980 := rect_one (certify (K:=207) (blocks:=118) (s:=(-871)) (t:=24056) (by decide +kernel) s39979x0_2 p39979x0_4 (by decide +kernel))
private theorem g39979 : Mixed 39980 39983 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s39983x0_1 : Sum (candidate 39983) 1 192 (-1472) := checked (by decide +kernel)
private theorem s39983x1_2 : Sum (candidate 39983) 193 14 543 := checked (by decide +kernel)
private theorem s39983x0_2 : Sum (candidate 39983) 1 206 (-929) := join (a:=1) (n:=192) (m:=14) (z:=(-1472)) (w:=543) s39983x0_1 s39983x1_2
private theorem p39983x0_1 : Sum (page 39983) 0 32 22988 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39983x1_2 : Sum (page 39983) 32 32 (-18566) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39983x0_2 : Sum (page 39983) 0 64 4422 := join (a:=0) (n:=32) (m:=32) (z:=22988) (w:=(-18566)) p39983x0_1 p39983x1_2
private theorem p39983x2_3 : Sum (page 39983) 64 32 (-23673) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39983x3_4 : Sum (page 39983) 96 22 43253 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39983x2_4 : Sum (page 39983) 64 54 19580 := join (a:=64) (n:=32) (m:=22) (z:=(-23673)) (w:=43253) p39983x2_3 p39983x3_4
private theorem p39983x0_4 : Sum (page 39983) 0 118 24002 := join (a:=0) (n:=64) (m:=54) (z:=4422) (w:=19580) p39983x0_2 p39983x2_4
private theorem r39983 : Mixed 39983 39984 := rect_one (certify (K:=206) (blocks:=118) (s:=(-929)) (t:=24002) (by decide +kernel) s39983x0_2 p39983x0_4 (by decide +kernel))
private theorem g39983 : Mixed 39984 39989 := from_sparse (skip_interval (n:=5) (w:=0x40d8080a10) (by decide +kernel))
private theorem s39989x0_1 : Sum (candidate 39989) 1 192 (-1499) := checked (by decide +kernel)
private theorem s39989x1_2 : Sum (candidate 39989) 193 14 549 := checked (by decide +kernel)
private theorem s39989x0_2 : Sum (candidate 39989) 1 206 (-950) := join (a:=1) (n:=192) (m:=14) (z:=(-1499)) (w:=549) s39989x0_1 s39989x1_2
private theorem p39989x0_1 : Sum (page 39989) 0 32 23107 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39989x1_2 : Sum (page 39989) 32 32 (-18598) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39989x0_2 : Sum (page 39989) 0 64 4509 := join (a:=0) (n:=32) (m:=32) (z:=23107) (w:=(-18598)) p39989x0_1 p39989x1_2
private theorem p39989x2_3 : Sum (page 39989) 64 32 (-23716) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39989x3_4 : Sum (page 39989) 96 22 43230 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39989x2_4 : Sum (page 39989) 64 54 19514 := join (a:=64) (n:=32) (m:=22) (z:=(-23716)) (w:=43230) p39989x2_3 p39989x3_4
private theorem p39989x0_4 : Sum (page 39989) 0 118 24023 := join (a:=0) (n:=64) (m:=54) (z:=4509) (w:=19514) p39989x0_2 p39989x2_4
private theorem r39989 : Mixed 39989 39990 := rect_one (certify (K:=206) (blocks:=118) (s:=(-950)) (t:=24023) (by decide +kernel) s39989x0_2 p39989x0_4 (by decide +kernel))
private theorem g39989 : Mixed 39990 40009 := from_sparse (skip_interval (n:=19) (w:=0x20160204810da020690006020b8100a02018200e02) (by decide +kernel))
private theorem s40009x0_1 : Sum (candidate 40009) 1 192 (-1430) := checked (by decide +kernel)
private theorem s40009x1_2 : Sum (candidate 40009) 193 14 554 := checked (by decide +kernel)
private theorem s40009x0_2 : Sum (candidate 40009) 1 206 (-876) := join (a:=1) (n:=192) (m:=14) (z:=(-1430)) (w:=554) s40009x0_1 s40009x1_2
private theorem p40009x0_1 : Sum (page 40009) 0 32 23001 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40009x1_2 : Sum (page 40009) 32 32 (-18594) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40009x0_2 : Sum (page 40009) 0 64 4407 := join (a:=0) (n:=32) (m:=32) (z:=23001) (w:=(-18594)) p40009x0_1 p40009x1_2
private theorem p40009x2_3 : Sum (page 40009) 64 32 (-23673) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40009x3_4 : Sum (page 40009) 96 22 43215 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40009x2_4 : Sum (page 40009) 64 54 19542 := join (a:=64) (n:=32) (m:=22) (z:=(-23673)) (w:=43215) p40009x2_3 p40009x3_4
private theorem p40009x0_4 : Sum (page 40009) 0 118 23949 := join (a:=0) (n:=64) (m:=54) (z:=4407) (w:=19542) p40009x0_2 p40009x2_4
private theorem r40009 : Mixed 40009 40010 := rect_one (certify (K:=206) (blocks:=118) (s:=(-876)) (t:=23949) (by decide +kernel) s40009x0_2 p40009x0_4 (by decide +kernel))
private theorem g40009 : Mixed 40010 40013 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s40013x0_1 : Sum (candidate 40013) 1 192 (-1450) := checked (by decide +kernel)
private theorem s40013x1_2 : Sum (candidate 40013) 193 14 556 := checked (by decide +kernel)
private theorem s40013x0_2 : Sum (candidate 40013) 1 206 (-894) := join (a:=1) (n:=192) (m:=14) (z:=(-1450)) (w:=556) s40013x0_1 s40013x1_2
private theorem p40013x0_1 : Sum (page 40013) 0 32 22976 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40013x1_2 : Sum (page 40013) 32 32 (-18566) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40013x0_2 : Sum (page 40013) 0 64 4410 := join (a:=0) (n:=32) (m:=32) (z:=22976) (w:=(-18566)) p40013x0_1 p40013x1_2
private theorem p40013x2_3 : Sum (page 40013) 64 32 (-23641) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40013x3_4 : Sum (page 40013) 96 22 43198 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40013x2_4 : Sum (page 40013) 64 54 19557 := join (a:=64) (n:=32) (m:=22) (z:=(-23641)) (w:=43198) p40013x2_3 p40013x3_4
private theorem p40013x0_4 : Sum (page 40013) 0 118 23967 := join (a:=0) (n:=64) (m:=54) (z:=4410) (w:=19557) p40013x0_2 p40013x2_4
private theorem r40013 : Mixed 40013 40014 := rect_one (certify (K:=206) (blocks:=118) (s:=(-894)) (t:=23967) (by decide +kernel) s40013x0_2 p40013x0_4 (by decide +kernel))
private theorem g40013 : Mixed 40014 40031 := from_sparse (skip_interval (n:=17) (w:=0x2018101a020c82012020f8100e02018400a02) (by decide +kernel))
private theorem s40031x0_1 : Sum (candidate 40031) 1 192 (-1495) := checked (by decide +kernel)
private theorem s40031x1_2 : Sum (candidate 40031) 193 14 536 := checked (by decide +kernel)
private theorem s40031x0_2 : Sum (candidate 40031) 1 206 (-959) := join (a:=1) (n:=192) (m:=14) (z:=(-1495)) (w:=536) s40031x0_1 s40031x1_2
private theorem p40031x0_1 : Sum (page 40031) 0 32 23010 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40031x1_2 : Sum (page 40031) 32 32 (-18482) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40031x0_2 : Sum (page 40031) 0 64 4528 := join (a:=0) (n:=32) (m:=32) (z:=23010) (w:=(-18482)) p40031x0_1 p40031x1_2
private theorem p40031x2_3 : Sum (page 40031) 64 32 (-23633) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40031x3_4 : Sum (page 40031) 96 22 43137 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40031x2_4 : Sum (page 40031) 64 54 19504 := join (a:=64) (n:=32) (m:=22) (z:=(-23633)) (w:=43137) p40031x2_3 p40031x3_4
private theorem p40031x0_4 : Sum (page 40031) 0 118 24032 := join (a:=0) (n:=64) (m:=54) (z:=4528) (w:=19504) p40031x0_2 p40031x2_4
private theorem r40031 : Mixed 40031 40032 := rect_one (certify (K:=206) (blocks:=118) (s:=(-959)) (t:=24032) (by decide +kernel) s40031x0_2 p40031x0_4 (by decide +kernel))
private theorem g40031 : Mixed 40032 40037 := from_sparse (skip_interval (n:=5) (w:=0x4018086220) (by decide +kernel))
private theorem s40037x0_1 : Sum (candidate 40037) 1 192 (-1466) := checked (by decide +kernel)
private theorem s40037x1_2 : Sum (candidate 40037) 193 14 539 := checked (by decide +kernel)
private theorem s40037x0_2 : Sum (candidate 40037) 1 206 (-927) := join (a:=1) (n:=192) (m:=14) (z:=(-1466)) (w:=539) s40037x0_1 s40037x1_2
private theorem p40037x0_1 : Sum (page 40037) 0 32 23030 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40037x1_2 : Sum (page 40037) 32 32 (-18505) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40037x0_2 : Sum (page 40037) 0 64 4525 := join (a:=0) (n:=32) (m:=32) (z:=23030) (w:=(-18505)) p40037x0_1 p40037x1_2
private theorem p40037x2_3 : Sum (page 40037) 64 32 (-23625) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40037x3_4 : Sum (page 40037) 96 22 43100 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40037x2_4 : Sum (page 40037) 64 54 19475 := join (a:=64) (n:=32) (m:=22) (z:=(-23625)) (w:=43100) p40037x2_3 p40037x3_4
private theorem p40037x0_4 : Sum (page 40037) 0 118 24000 := join (a:=0) (n:=64) (m:=54) (z:=4525) (w:=19475) p40037x0_2 p40037x2_4
private theorem r40037 : Mixed 40037 40038 := rect_one (certify (K:=206) (blocks:=118) (s:=(-927)) (t:=24000) (by decide +kernel) s40037x0_2 p40037x0_4 (by decide +kernel))
private theorem g40037 : Mixed 40038 40039 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s40039x0_1 : Sum (candidate 40039) 1 192 (-1407) := checked (by decide +kernel)
private theorem s40039x1_2 : Sum (candidate 40039) 193 14 521 := checked (by decide +kernel)
private theorem s40039x0_2 : Sum (candidate 40039) 1 206 (-886) := join (a:=1) (n:=192) (m:=14) (z:=(-1407)) (w:=521) s40039x0_1 s40039x1_2
private theorem p40039x0_1 : Sum (page 40039) 0 32 23027 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40039x1_2 : Sum (page 40039) 32 32 (-18526) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40039x0_2 : Sum (page 40039) 0 64 4501 := join (a:=0) (n:=32) (m:=32) (z:=23027) (w:=(-18526)) p40039x0_1 p40039x1_2
private theorem p40039x2_3 : Sum (page 40039) 64 32 (-23636) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40039x3_4 : Sum (page 40039) 96 22 43094 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40039x2_4 : Sum (page 40039) 64 54 19458 := join (a:=64) (n:=32) (m:=22) (z:=(-23636)) (w:=43094) p40039x2_3 p40039x3_4
private theorem p40039x0_4 : Sum (page 40039) 0 118 23959 := join (a:=0) (n:=64) (m:=54) (z:=4501) (w:=19458) p40039x0_2 p40039x2_4
private theorem r40039 : Mixed 40039 40040 := rect_one (certify (K:=206) (blocks:=118) (s:=(-886)) (t:=23959) (by decide +kernel) s40039x0_2 p40039x0_4 (by decide +kernel))
private theorem g40039 : Mixed 40040 40063 := from_sparse (skip_interval (n:=23) (w:=0x80e040480852080280806043c8083a10018080a040b8083608) (by decide +kernel))
private theorem s40063x0_1 : Sum (candidate 40063) 1 192 (-1348) := checked (by decide +kernel)
private theorem s40063x1_2 : Sum (candidate 40063) 193 14 526 := checked (by decide +kernel)
private theorem s40063x0_2 : Sum (candidate 40063) 1 206 (-822) := join (a:=1) (n:=192) (m:=14) (z:=(-1348)) (w:=526) s40063x0_1 s40063x1_2
private theorem p40063x0_1 : Sum (page 40063) 0 32 23016 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40063x1_2 : Sum (page 40063) 32 32 (-18523) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40063x0_2 : Sum (page 40063) 0 64 4493 := join (a:=0) (n:=32) (m:=32) (z:=23016) (w:=(-18523)) p40063x0_1 p40063x1_2
private theorem p40063x2_3 : Sum (page 40063) 64 32 (-23640) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40063x3_4 : Sum (page 40063) 96 22 43042 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40063x2_4 : Sum (page 40063) 64 54 19402 := join (a:=64) (n:=32) (m:=22) (z:=(-23640)) (w:=43042) p40063x2_3 p40063x3_4
private theorem p40063x0_4 : Sum (page 40063) 0 118 23895 := join (a:=0) (n:=64) (m:=54) (z:=4493) (w:=19402) p40063x0_2 p40063x2_4
private theorem r40063 : Mixed 40063 40064 := rect_one (certify (K:=206) (blocks:=118) (s:=(-822)) (t:=23895) (by decide +kernel) s40063x0_2 p40063x0_4 (by decide +kernel))
private theorem g40063 : Mixed 40064 40087 := from_sparse (skip_interval (n:=23) (w:=0x80a04018092a100680812040c8081608018082204338080680) (by decide +kernel))
private theorem s40087x0_1 : Sum (candidate 40087) 1 192 (-1372) := checked (by decide +kernel)
private theorem s40087x1_2 : Sum (candidate 40087) 193 14 550 := checked (by decide +kernel)
private theorem s40087x0_2 : Sum (candidate 40087) 1 206 (-822) := join (a:=1) (n:=192) (m:=14) (z:=(-1372)) (w:=550) s40087x0_1 s40087x1_2
private theorem p40087x0_1 : Sum (page 40087) 0 32 22985 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40087x1_2 : Sum (page 40087) 32 32 (-18532) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40087x0_2 : Sum (page 40087) 0 64 4453 := join (a:=0) (n:=32) (m:=32) (z:=22985) (w:=(-18532)) p40087x0_1 p40087x1_2
private theorem p40087x2_3 : Sum (page 40087) 64 32 (-23616) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40087x3_4 : Sum (page 40087) 96 22 43058 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40087x2_4 : Sum (page 40087) 64 54 19442 := join (a:=64) (n:=32) (m:=22) (z:=(-23616)) (w:=43058) p40087x2_3 p40087x3_4
private theorem p40087x0_4 : Sum (page 40087) 0 118 23895 := join (a:=0) (n:=64) (m:=54) (z:=4453) (w:=19442) p40087x0_2 p40087x2_4
private theorem r40087 : Mixed 40087 40088 := rect_one (certify (K:=206) (blocks:=118) (s:=(-822)) (t:=23895) (by decide +kernel) s40087x0_2 p40087x0_4 (by decide +kernel))
private theorem g40087 : Mixed 40088 40093 := from_sparse (skip_interval (n:=5) (w:=0x4178080608) (by decide +kernel))
private theorem s40093x0_1 : Sum (candidate 40093) 1 192 (-1334) := checked (by decide +kernel)
private theorem s40093x1_2 : Sum (candidate 40093) 193 14 544 := checked (by decide +kernel)
private theorem s40093x0_2 : Sum (candidate 40093) 1 206 (-790) := join (a:=1) (n:=192) (m:=14) (z:=(-1334)) (w:=544) s40093x0_1 s40093x1_2
private theorem p40093x0_1 : Sum (page 40093) 0 32 22999 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40093x1_2 : Sum (page 40093) 32 32 (-18564) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40093x0_2 : Sum (page 40093) 0 64 4435 := join (a:=0) (n:=32) (m:=32) (z:=22999) (w:=(-18564)) p40093x0_1 p40093x1_2
private theorem p40093x2_3 : Sum (page 40093) 64 32 (-23607) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40093x3_4 : Sum (page 40093) 96 22 43035 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40093x2_4 : Sum (page 40093) 64 54 19428 := join (a:=64) (n:=32) (m:=22) (z:=(-23607)) (w:=43035) p40093x2_3 p40093x3_4
private theorem p40093x0_4 : Sum (page 40093) 0 118 23863 := join (a:=0) (n:=64) (m:=54) (z:=4435) (w:=19428) p40093x0_2 p40093x2_4
private theorem r40093 : Mixed 40093 40094 := rect_one (certify (K:=206) (blocks:=118) (s:=(-790)) (t:=23863) (by decide +kernel) s40093x0_2 p40093x0_4 (by decide +kernel))
private theorem g40093 : Mixed 40094 40099 := from_sparse (skip_interval (n:=5) (w:=0x2328806e02) (by decide +kernel))
private theorem s40099x0_1 : Sum (candidate 40099) 1 192 (-1335) := checked (by decide +kernel)
private theorem s40099x1_2 : Sum (candidate 40099) 193 14 565 := checked (by decide +kernel)
private theorem s40099x0_2 : Sum (candidate 40099) 1 206 (-770) := join (a:=1) (n:=192) (m:=14) (z:=(-1335)) (w:=565) s40099x0_1 s40099x1_2
private theorem p40099x0_1 : Sum (page 40099) 0 32 22947 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40099x1_2 : Sum (page 40099) 32 32 (-18548) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40099x0_2 : Sum (page 40099) 0 64 4399 := join (a:=0) (n:=32) (m:=32) (z:=22947) (w:=(-18548)) p40099x0_1 p40099x1_2
private theorem p40099x2_3 : Sum (page 40099) 64 32 (-23601) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40099x3_4 : Sum (page 40099) 96 22 43045 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40099x2_4 : Sum (page 40099) 64 54 19444 := join (a:=64) (n:=32) (m:=22) (z:=(-23601)) (w:=43045) p40099x2_3 p40099x3_4
private theorem p40099x0_4 : Sum (page 40099) 0 118 23843 := join (a:=0) (n:=64) (m:=54) (z:=4399) (w:=19444) p40099x0_2 p40099x2_4
private theorem r40099 : Mixed 40099 40100 := rect_one (certify (K:=206) (blocks:=118) (s:=(-770)) (t:=23843) (by decide +kernel) s40099x0_2 p40099x0_4 (by decide +kernel))
private theorem g40099 : Mixed 40100 40111 := from_sparse (skip_interval (n:=11) (w:=0x82604018080a08038080604) (by decide +kernel))
private theorem s40111x0_1 : Sum (candidate 40111) 1 192 (-1377) := checked (by decide +kernel)
private theorem s40111x1_2 : Sum (candidate 40111) 193 14 564 := checked (by decide +kernel)
private theorem s40111x0_2 : Sum (candidate 40111) 1 206 (-813) := join (a:=1) (n:=192) (m:=14) (z:=(-1377)) (w:=564) s40111x0_1 s40111x1_2
private theorem p40111x0_1 : Sum (page 40111) 0 32 22977 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40111x1_2 : Sum (page 40111) 32 32 (-18513) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40111x0_2 : Sum (page 40111) 0 64 4464 := join (a:=0) (n:=32) (m:=32) (z:=22977) (w:=(-18513)) p40111x0_1 p40111x1_2
private theorem p40111x2_3 : Sum (page 40111) 64 32 (-23613) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40111x3_4 : Sum (page 40111) 96 22 43035 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40111x2_4 : Sum (page 40111) 64 54 19422 := join (a:=64) (n:=32) (m:=22) (z:=(-23613)) (w:=43035) p40111x2_3 p40111x3_4
private theorem p40111x0_4 : Sum (page 40111) 0 118 23886 := join (a:=0) (n:=64) (m:=54) (z:=4464) (w:=19422) p40111x0_2 p40111x2_4
private theorem r40111 : Mixed 40111 40112 := rect_one (certify (K:=206) (blocks:=118) (s:=(-813)) (t:=23886) (by decide +kernel) s40111x0_2 p40111x0_4 (by decide +kernel))
private theorem g40111 : Mixed 40112 40123 := from_sparse (skip_interval (n:=11) (w:=0x86a08018080e04028081210) (by decide +kernel))
private theorem s40123x0_1 : Sum (candidate 40123) 1 192 (-1406) := checked (by decide +kernel)
private theorem s40123x1_2 : Sum (candidate 40123) 193 16 796 := checked (by decide +kernel)
private theorem s40123x0_2 : Sum (candidate 40123) 1 208 (-610) := join (a:=1) (n:=192) (m:=16) (z:=(-1406)) (w:=796) s40123x0_1 s40123x1_2
private theorem p40123x0_1 : Sum (page 40123) 0 32 22938 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40123x1_2 : Sum (page 40123) 32 32 (-18477) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40123x0_2 : Sum (page 40123) 0 64 4461 := join (a:=0) (n:=32) (m:=32) (z:=22938) (w:=(-18477)) p40123x0_1 p40123x1_2
private theorem p40123x2_3 : Sum (page 40123) 64 32 (-23604) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40123x3_4 : Sum (page 40123) 96 21 44090 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40123x2_4 : Sum (page 40123) 64 53 20486 := join (a:=64) (n:=32) (m:=21) (z:=(-23604)) (w:=44090) p40123x2_3 p40123x3_4
private theorem p40123x0_4 : Sum (page 40123) 0 117 24947 := join (a:=0) (n:=64) (m:=53) (z:=4461) (w:=20486) p40123x0_2 p40123x2_4
private theorem r40123 : Mixed 40123 40124 := rect_one (certify (K:=208) (blocks:=117) (s:=(-610)) (t:=24947) (by decide +kernel) s40123x0_2 p40123x0_4 (by decide +kernel))
private theorem g40123 : Mixed 40124 40127 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s40127x0_1 : Sum (candidate 40127) 1 192 (-1395) := checked (by decide +kernel)
private theorem s40127x1_2 : Sum (candidate 40127) 193 16 799 := checked (by decide +kernel)
private theorem s40127x0_2 : Sum (candidate 40127) 1 208 (-596) := join (a:=1) (n:=192) (m:=16) (z:=(-1395)) (w:=799) s40127x0_1 s40127x1_2
private theorem p40127x0_1 : Sum (page 40127) 0 32 22949 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40127x1_2 : Sum (page 40127) 32 32 (-18527) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40127x0_2 : Sum (page 40127) 0 64 4422 := join (a:=0) (n:=32) (m:=32) (z:=22949) (w:=(-18527)) p40127x0_1 p40127x1_2
private theorem p40127x2_3 : Sum (page 40127) 64 32 (-23602) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40127x3_4 : Sum (page 40127) 96 21 44113 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40127x2_4 : Sum (page 40127) 64 53 20511 := join (a:=64) (n:=32) (m:=21) (z:=(-23602)) (w:=44113) p40127x2_3 p40127x3_4
private theorem p40127x0_4 : Sum (page 40127) 0 117 24933 := join (a:=0) (n:=64) (m:=53) (z:=4422) (w:=20511) p40127x0_2 p40127x2_4
private theorem r40127 : Mixed 40127 40128 := rect_one (certify (K:=208) (blocks:=117) (s:=(-596)) (t:=24933) (by decide +kernel) s40127x0_2 p40127x0_4 (by decide +kernel))
private theorem g40127 : Mixed 40128 40129 := from_sparse (skip_interval (n:=1) (w:=0x40) (by decide +kernel))
private theorem s40129x0_1 : Sum (candidate 40129) 1 192 (-1413) := checked (by decide +kernel)
private theorem s40129x1_2 : Sum (candidate 40129) 193 15 680 := checked (by decide +kernel)
private theorem s40129x0_2 : Sum (candidate 40129) 1 207 (-733) := join (a:=1) (n:=192) (m:=15) (z:=(-1413)) (w:=680) s40129x0_1 s40129x1_2
private theorem p40129x0_1 : Sum (page 40129) 0 32 22971 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40129x1_2 : Sum (page 40129) 32 32 (-18522) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40129x0_2 : Sum (page 40129) 0 64 4449 := join (a:=0) (n:=32) (m:=32) (z:=22971) (w:=(-18522)) p40129x0_1 p40129x1_2
private theorem p40129x2_3 : Sum (page 40129) 64 32 (-23610) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40129x3_4 : Sum (page 40129) 96 21 44114 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40129x2_4 : Sum (page 40129) 64 53 20504 := join (a:=64) (n:=32) (m:=21) (z:=(-23610)) (w:=44114) p40129x2_3 p40129x3_4
private theorem p40129x0_4 : Sum (page 40129) 0 117 24953 := join (a:=0) (n:=64) (m:=53) (z:=4449) (w:=20504) p40129x0_2 p40129x2_4
private theorem r40129 : Mixed 40129 40130 := rect_one (certify (K:=207) (blocks:=117) (s:=(-733)) (t:=24953) (by decide +kernel) s40129x0_2 p40129x0_4 (by decide +kernel))
private theorem g40129 : Mixed 40130 40151 := from_sparse (skip_interval (n:=21) (w:=0x20d8102602028400602448101602018200a02218101202) (by decide +kernel))
private theorem s40151x0_1 : Sum (candidate 40151) 1 192 (-1474) := checked (by decide +kernel)
private theorem s40151x1_2 : Sum (candidate 40151) 193 15 717 := checked (by decide +kernel)
private theorem s40151x0_2 : Sum (candidate 40151) 1 207 (-757) := join (a:=1) (n:=192) (m:=15) (z:=(-1474)) (w:=717) s40151x0_1 s40151x1_2
private theorem p40151x0_1 : Sum (page 40151) 0 32 22916 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40151x1_2 : Sum (page 40151) 32 32 (-18478) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40151x0_2 : Sum (page 40151) 0 64 4438 := join (a:=0) (n:=32) (m:=32) (z:=22916) (w:=(-18478)) p40151x0_1 p40151x1_2
private theorem p40151x2_3 : Sum (page 40151) 64 32 (-23578) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40151x3_4 : Sum (page 40151) 96 21 44117 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40151x2_4 : Sum (page 40151) 64 53 20539 := join (a:=64) (n:=32) (m:=21) (z:=(-23578)) (w:=44117) p40151x2_3 p40151x3_4
private theorem p40151x0_4 : Sum (page 40151) 0 117 24977 := join (a:=0) (n:=64) (m:=53) (z:=4438) (w:=20539) p40151x0_2 p40151x2_4
private theorem r40151 : Mixed 40151 40152 := rect_one (certify (K:=207) (blocks:=117) (s:=(-757)) (t:=24977) (by decide +kernel) s40151x0_2 p40151x0_4 (by decide +kernel))
private theorem g40151 : Mixed 40152 40153 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s40153x0_1 : Sum (candidate 40153) 1 192 (-1469) := checked (by decide +kernel)
private theorem s40153x1_2 : Sum (candidate 40153) 193 15 713 := checked (by decide +kernel)
private theorem s40153x0_2 : Sum (candidate 40153) 1 207 (-756) := join (a:=1) (n:=192) (m:=15) (z:=(-1469)) (w:=713) s40153x0_1 s40153x1_2
private theorem p40153x0_1 : Sum (page 40153) 0 32 22932 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40153x1_2 : Sum (page 40153) 32 32 (-18484) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40153x0_2 : Sum (page 40153) 0 64 4448 := join (a:=0) (n:=32) (m:=32) (z:=22932) (w:=(-18484)) p40153x0_1 p40153x1_2
private theorem p40153x2_3 : Sum (page 40153) 64 32 (-23592) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40153x3_4 : Sum (page 40153) 96 21 44120 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40153x2_4 : Sum (page 40153) 64 53 20528 := join (a:=64) (n:=32) (m:=21) (z:=(-23592)) (w:=44120) p40153x2_3 p40153x3_4
private theorem p40153x0_4 : Sum (page 40153) 0 117 24976 := join (a:=0) (n:=64) (m:=53) (z:=4448) (w:=20528) p40153x0_2 p40153x2_4
private theorem r40153 : Mixed 40153 40154 := rect_one (certify (K:=207) (blocks:=117) (s:=(-756)) (t:=24976) (by decide +kernel) s40153x0_2 p40153x0_4 (by decide +kernel))
private theorem g40153 : Mixed 40154 40163 := from_sparse (skip_interval (n:=9) (w:=0x2018800e02068100602) (by decide +kernel))
private theorem s40163x0_1 : Sum (candidate 40163) 1 192 (-1453) := checked (by decide +kernel)
private theorem s40163x1_2 : Sum (candidate 40163) 193 15 716 := checked (by decide +kernel)
private theorem s40163x0_2 : Sum (candidate 40163) 1 207 (-737) := join (a:=1) (n:=192) (m:=15) (z:=(-1453)) (w:=716) s40163x0_1 s40163x1_2
private theorem p40163x0_1 : Sum (page 40163) 0 32 22913 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40163x1_2 : Sum (page 40163) 32 32 (-18413) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40163x0_2 : Sum (page 40163) 0 64 4500 := join (a:=0) (n:=32) (m:=32) (z:=22913) (w:=(-18413)) p40163x0_1 p40163x1_2
private theorem p40163x2_3 : Sum (page 40163) 64 32 (-23574) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40163x3_4 : Sum (page 40163) 96 21 44031 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40163x2_4 : Sum (page 40163) 64 53 20457 := join (a:=64) (n:=32) (m:=21) (z:=(-23574)) (w:=44031) p40163x2_3 p40163x3_4
private theorem p40163x0_4 : Sum (page 40163) 0 117 24957 := join (a:=0) (n:=64) (m:=53) (z:=4500) (w:=20457) p40163x0_2 p40163x2_4
private theorem r40163 : Mixed 40163 40164 := rect_one (certify (K:=207) (blocks:=117) (s:=(-737)) (t:=24957) (by decide +kernel) s40163x0_2 p40163x0_4 (by decide +kernel))
private theorem g40163 : Mixed 40164 40169 := from_sparse (skip_interval (n:=5) (w:=0x8048080a04) (by decide +kernel))
private theorem s40169x0_1 : Sum (candidate 40169) 1 192 (-1436) := checked (by decide +kernel)
private theorem s40169x1_2 : Sum (candidate 40169) 193 15 710 := checked (by decide +kernel)
private theorem s40169x0_2 : Sum (candidate 40169) 1 207 (-726) := join (a:=1) (n:=192) (m:=15) (z:=(-1436)) (w:=710) s40169x0_1 s40169x1_2
private theorem p40169x0_1 : Sum (page 40169) 0 32 22930 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40169x1_2 : Sum (page 40169) 32 32 (-18473) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40169x0_2 : Sum (page 40169) 0 64 4457 := join (a:=0) (n:=32) (m:=32) (z:=22930) (w:=(-18473)) p40169x0_1 p40169x1_2
private theorem p40169x2_3 : Sum (page 40169) 64 32 (-23548) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40169x3_4 : Sum (page 40169) 96 21 44037 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40169x2_4 : Sum (page 40169) 64 53 20489 := join (a:=64) (n:=32) (m:=21) (z:=(-23548)) (w:=44037) p40169x2_3 p40169x3_4
private theorem p40169x0_4 : Sum (page 40169) 0 117 24946 := join (a:=0) (n:=64) (m:=53) (z:=4457) (w:=20489) p40169x0_2 p40169x2_4
private theorem r40169 : Mixed 40169 40170 := rect_one (certify (K:=207) (blocks:=117) (s:=(-726)) (t:=24946) (by decide +kernel) s40169x0_2 p40169x0_4 (by decide +kernel))
private theorem g40169 : Mixed 40170 40177 := from_sparse (skip_interval (n:=7) (w:=0x403202018111602) (by decide +kernel))
private theorem s40177x0_1 : Sum (candidate 40177) 1 192 (-1437) := checked (by decide +kernel)
private theorem s40177x1_2 : Sum (candidate 40177) 193 15 721 := checked (by decide +kernel)
private theorem s40177x0_2 : Sum (candidate 40177) 1 207 (-716) := join (a:=1) (n:=192) (m:=15) (z:=(-1437)) (w:=721) s40177x0_1 s40177x1_2
private theorem p40177x0_1 : Sum (page 40177) 0 32 22890 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40177x1_2 : Sum (page 40177) 32 32 (-18448) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40177x0_2 : Sum (page 40177) 0 64 4442 := join (a:=0) (n:=32) (m:=32) (z:=22890) (w:=(-18448)) p40177x0_1 p40177x1_2
private theorem p40177x2_3 : Sum (page 40177) 64 32 (-23548) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40177x3_4 : Sum (page 40177) 96 21 44042 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40177x2_4 : Sum (page 40177) 64 53 20494 := join (a:=64) (n:=32) (m:=21) (z:=(-23548)) (w:=44042) p40177x2_3 p40177x3_4
private theorem p40177x0_4 : Sum (page 40177) 0 117 24936 := join (a:=0) (n:=64) (m:=53) (z:=4442) (w:=20494) p40177x0_2 p40177x2_4
private theorem r40177 : Mixed 40177 40178 := rect_one (certify (K:=207) (blocks:=117) (s:=(-716)) (t:=24936) (by decide +kernel) s40177x0_2 p40177x0_4 (by decide +kernel))
private theorem g40177 : Mixed 40178 40189 := from_sparse (skip_interval (n:=11) (w:=0x100e020482016020b8100602) (by decide +kernel))
private theorem s40189x0_1 : Sum (candidate 40189) 1 192 (-1422) := checked (by decide +kernel)
private theorem s40189x1_2 : Sum (candidate 40189) 193 15 755 := checked (by decide +kernel)
private theorem s40189x0_2 : Sum (candidate 40189) 1 207 (-667) := join (a:=1) (n:=192) (m:=15) (z:=(-1422)) (w:=755) s40189x0_1 s40189x1_2
private theorem p40189x0_1 : Sum (page 40189) 0 32 22896 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40189x1_2 : Sum (page 40189) 32 32 (-18511) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40189x0_2 : Sum (page 40189) 0 64 4385 := join (a:=0) (n:=32) (m:=32) (z:=22896) (w:=(-18511)) p40189x0_1 p40189x1_2
private theorem p40189x2_3 : Sum (page 40189) 64 32 (-23556) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40189x3_4 : Sum (page 40189) 96 21 44058 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40189x2_4 : Sum (page 40189) 64 53 20502 := join (a:=64) (n:=32) (m:=21) (z:=(-23556)) (w:=44058) p40189x2_3 p40189x3_4
private theorem p40189x0_4 : Sum (page 40189) 0 117 24887 := join (a:=0) (n:=64) (m:=53) (z:=4385) (w:=20502) p40189x0_2 p40189x2_4
private theorem r40189 : Mixed 40189 40190 := rect_one (certify (K:=207) (blocks:=117) (s:=(-667)) (t:=24887) (by decide +kernel) s40189x0_2 p40189x0_4 (by decide +kernel))
private theorem g40189 : Mixed 40190 40193 := from_sparse (skip_interval (n:=3) (w:=0x2740602) (by decide +kernel))
private theorem s40193x0_1 : Sum (candidate 40193) 1 192 (-1409) := checked (by decide +kernel)
private theorem s40193x1_2 : Sum (candidate 40193) 193 15 774 := checked (by decide +kernel)
private theorem s40193x0_2 : Sum (candidate 40193) 1 207 (-635) := join (a:=1) (n:=192) (m:=15) (z:=(-1409)) (w:=774) s40193x0_1 s40193x1_2
private theorem p40193x0_1 : Sum (page 40193) 0 32 22945 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40193x1_2 : Sum (page 40193) 32 32 (-18568) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40193x0_2 : Sum (page 40193) 0 64 4377 := join (a:=0) (n:=32) (m:=32) (z:=22945) (w:=(-18568)) p40193x0_1 p40193x1_2
private theorem p40193x2_3 : Sum (page 40193) 64 32 (-23556) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40193x3_4 : Sum (page 40193) 96 21 44034 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40193x2_4 : Sum (page 40193) 64 53 20478 := join (a:=64) (n:=32) (m:=21) (z:=(-23556)) (w:=44034) p40193x2_3 p40193x3_4
private theorem p40193x0_4 : Sum (page 40193) 0 117 24855 := join (a:=0) (n:=64) (m:=53) (z:=4377) (w:=20478) p40193x0_2 p40193x2_4
private theorem r40193 : Mixed 40193 40194 := rect_one (certify (K:=207) (blocks:=117) (s:=(-635)) (t:=24855) (by decide +kernel) s40193x0_2 p40193x0_4 (by decide +kernel))
private theorem g40193 : Mixed 40194 40213 := from_sparse (skip_interval (n:=19) (w:=0x109e02018403e02028103602038207a02018100a02) (by decide +kernel))
private theorem s40213x0_1 : Sum (candidate 40213) 1 192 (-1405) := checked (by decide +kernel)
private theorem s40213x1_2 : Sum (candidate 40213) 193 15 774 := checked (by decide +kernel)
private theorem s40213x0_2 : Sum (candidate 40213) 1 207 (-631) := join (a:=1) (n:=192) (m:=15) (z:=(-1405)) (w:=774) s40213x0_1 s40213x1_2
private theorem p40213x0_1 : Sum (page 40213) 0 32 22878 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40213x1_2 : Sum (page 40213) 32 32 (-18454) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40213x0_2 : Sum (page 40213) 0 64 4424 := join (a:=0) (n:=32) (m:=32) (z:=22878) (w:=(-18454)) p40213x0_1 p40213x1_2
private theorem p40213x2_3 : Sum (page 40213) 64 32 (-23569) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40213x3_4 : Sum (page 40213) 96 21 43996 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40213x2_4 : Sum (page 40213) 64 53 20427 := join (a:=64) (n:=32) (m:=21) (z:=(-23569)) (w:=43996) p40213x2_3 p40213x3_4
private theorem p40213x0_4 : Sum (page 40213) 0 117 24851 := join (a:=0) (n:=64) (m:=53) (z:=4424) (w:=20427) p40213x0_2 p40213x2_4
private theorem r40213 : Mixed 40213 40214 := rect_one (certify (K:=207) (blocks:=117) (s:=(-631)) (t:=24851) (by decide +kernel) s40213x0_2 p40213x0_4 (by decide +kernel))
private theorem g40213 : Mixed 40214 40231 := from_sparse (skip_interval (n:=17) (w:=0x21881006020c8802602048104a02418200602) (by decide +kernel))
private theorem s40231x0_1 : Sum (candidate 40231) 1 192 (-1368) := checked (by decide +kernel)
private theorem s40231x1_2 : Sum (candidate 40231) 193 15 739 := checked (by decide +kernel)
private theorem s40231x0_2 : Sum (candidate 40231) 1 207 (-629) := join (a:=1) (n:=192) (m:=15) (z:=(-1368)) (w:=739) s40231x0_1 s40231x1_2
private theorem p40231x0_1 : Sum (page 40231) 0 32 22904 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40231x1_2 : Sum (page 40231) 32 32 (-18463) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40231x0_2 : Sum (page 40231) 0 64 4441 := join (a:=0) (n:=32) (m:=32) (z:=22904) (w:=(-18463)) p40231x0_1 p40231x1_2
private theorem p40231x2_3 : Sum (page 40231) 64 32 (-23534) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40231x3_4 : Sum (page 40231) 96 21 43942 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40231x2_4 : Sum (page 40231) 64 53 20408 := join (a:=64) (n:=32) (m:=21) (z:=(-23534)) (w:=43942) p40231x2_3 p40231x3_4
private theorem p40231x0_4 : Sum (page 40231) 0 117 24849 := join (a:=0) (n:=64) (m:=53) (z:=4441) (w:=20408) p40231x0_2 p40231x2_4
private theorem r40231 : Mixed 40231 40232 := rect_one (certify (K:=207) (blocks:=117) (s:=(-629)) (t:=24849) (by decide +kernel) s40231x0_2 p40231x0_4 (by decide +kernel))
private theorem g40231 : Mixed 40232 40237 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s40237x0_1 : Sum (candidate 40237) 1 192 (-1319) := checked (by decide +kernel)
private theorem s40237x1_2 : Sum (candidate 40237) 193 15 732 := checked (by decide +kernel)
private theorem s40237x0_2 : Sum (candidate 40237) 1 207 (-587) := join (a:=1) (n:=192) (m:=15) (z:=(-1319)) (w:=732) s40237x0_1 s40237x1_2
private theorem p40237x0_1 : Sum (page 40237) 0 32 22865 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40237x1_2 : Sum (page 40237) 32 32 (-18446) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40237x0_2 : Sum (page 40237) 0 64 4419 := join (a:=0) (n:=32) (m:=32) (z:=22865) (w:=(-18446)) p40237x0_1 p40237x1_2
private theorem p40237x2_3 : Sum (page 40237) 64 32 (-23555) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40237x3_4 : Sum (page 40237) 96 21 43943 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40237x2_4 : Sum (page 40237) 64 53 20388 := join (a:=64) (n:=32) (m:=21) (z:=(-23555)) (w:=43943) p40237x2_3 p40237x3_4
private theorem p40237x0_4 : Sum (page 40237) 0 117 24807 := join (a:=0) (n:=64) (m:=53) (z:=4419) (w:=20388) p40237x0_2 p40237x2_4
private theorem r40237 : Mixed 40237 40238 := rect_one (certify (K:=207) (blocks:=117) (s:=(-587)) (t:=24807) (by decide +kernel) s40237x0_2 p40237x0_4 (by decide +kernel))
private theorem g40237 : Mixed 40238 40241 := from_sparse (skip_interval (n:=3) (w:=0x401202) (by decide +kernel))
private theorem s40241x0_1 : Sum (candidate 40241) 1 192 (-1324) := checked (by decide +kernel)
private theorem s40241x1_2 : Sum (candidate 40241) 193 15 713 := checked (by decide +kernel)
private theorem s40241x0_2 : Sum (candidate 40241) 1 207 (-611) := join (a:=1) (n:=192) (m:=15) (z:=(-1324)) (w:=713) s40241x0_1 s40241x1_2
private theorem p40241x0_1 : Sum (page 40241) 0 32 22887 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40241x1_2 : Sum (page 40241) 32 32 (-18445) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40241x0_2 : Sum (page 40241) 0 64 4442 := join (a:=0) (n:=32) (m:=32) (z:=22887) (w:=(-18445)) p40241x0_1 p40241x1_2
private theorem p40241x2_3 : Sum (page 40241) 64 32 (-23550) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40241x3_4 : Sum (page 40241) 96 21 43939 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40241x2_4 : Sum (page 40241) 64 53 20389 := join (a:=64) (n:=32) (m:=21) (z:=(-23550)) (w:=43939) p40241x2_3 p40241x3_4
private theorem p40241x0_4 : Sum (page 40241) 0 117 24831 := join (a:=0) (n:=64) (m:=53) (z:=4442) (w:=20389) p40241x0_2 p40241x2_4
private theorem r40241 : Mixed 40241 40242 := rect_one (certify (K:=207) (blocks:=117) (s:=(-611)) (t:=24831) (by decide +kernel) s40241x0_2 p40241x0_4 (by decide +kernel))
private theorem g40241 : Mixed 40242 40253 := from_sparse (skip_interval (n:=11) (w:=0x100602058214e02018100e02) (by decide +kernel))
private theorem s40253x0_1 : Sum (candidate 40253) 1 192 (-1352) := checked (by decide +kernel)
private theorem s40253x1_2 : Sum (candidate 40253) 193 15 726 := checked (by decide +kernel)
private theorem s40253x0_2 : Sum (candidate 40253) 1 207 (-626) := join (a:=1) (n:=192) (m:=15) (z:=(-1352)) (w:=726) s40253x0_1 s40253x1_2
private theorem p40253x0_1 : Sum (page 40253) 0 32 22899 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40253x1_2 : Sum (page 40253) 32 32 (-18476) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40253x0_2 : Sum (page 40253) 0 64 4423 := join (a:=0) (n:=32) (m:=32) (z:=22899) (w:=(-18476)) p40253x0_1 p40253x1_2
private theorem p40253x2_3 : Sum (page 40253) 64 32 (-23486) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40253x3_4 : Sum (page 40253) 96 21 43909 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40253x2_4 : Sum (page 40253) 64 53 20423 := join (a:=64) (n:=32) (m:=21) (z:=(-23486)) (w:=43909) p40253x2_3 p40253x3_4
private theorem p40253x0_4 : Sum (page 40253) 0 117 24846 := join (a:=0) (n:=64) (m:=53) (z:=4423) (w:=20423) p40253x0_2 p40253x2_4
private theorem r40253 : Mixed 40253 40254 := rect_one (certify (K:=207) (blocks:=117) (s:=(-626)) (t:=24846) (by decide +kernel) s40253x0_2 p40253x0_4 (by decide +kernel))
private theorem g40253 : Mixed 40254 40277 := from_sparse (skip_interval (n:=23) (w:=0x101202088400e0201810860202820060206810fe02289000a02) (by decide +kernel))
private theorem s40277x0_1 : Sum (candidate 40277) 1 192 (-1408) := checked (by decide +kernel)
private theorem s40277x1_2 : Sum (candidate 40277) 193 15 735 := checked (by decide +kernel)
private theorem s40277x0_2 : Sum (candidate 40277) 1 207 (-673) := join (a:=1) (n:=192) (m:=15) (z:=(-1408)) (w:=735) s40277x0_1 s40277x1_2
private theorem p40277x0_1 : Sum (page 40277) 0 32 22876 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40277x1_2 : Sum (page 40277) 32 32 (-18376) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40277x0_2 : Sum (page 40277) 0 64 4500 := join (a:=0) (n:=32) (m:=32) (z:=22876) (w:=(-18376)) p40277x0_1 p40277x1_2
private theorem p40277x2_3 : Sum (page 40277) 64 32 (-23516) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40277x3_4 : Sum (page 40277) 96 21 43909 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40277x2_4 : Sum (page 40277) 64 53 20393 := join (a:=64) (n:=32) (m:=21) (z:=(-23516)) (w:=43909) p40277x2_3 p40277x3_4
private theorem p40277x0_4 : Sum (page 40277) 0 117 24893 := join (a:=0) (n:=64) (m:=53) (z:=4500) (w:=20393) p40277x0_2 p40277x2_4
private theorem r40277 : Mixed 40277 40278 := rect_one (certify (K:=207) (blocks:=117) (s:=(-673)) (t:=24893) (by decide +kernel) s40277x0_2 p40277x0_4 (by decide +kernel))
private theorem g40277 : Mixed 40278 40283 := from_sparse (skip_interval (n:=5) (w:=0x2018205e02) (by decide +kernel))
private theorem s40283x0_1 : Sum (candidate 40283) 1 192 (-1408) := checked (by decide +kernel)
private theorem s40283x1_2 : Sum (candidate 40283) 193 15 723 := checked (by decide +kernel)
private theorem s40283x0_2 : Sum (candidate 40283) 1 207 (-685) := join (a:=1) (n:=192) (m:=15) (z:=(-1408)) (w:=723) s40283x0_1 s40283x1_2
private theorem p40283x0_1 : Sum (page 40283) 0 32 22866 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40283x1_2 : Sum (page 40283) 32 32 (-18406) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40283x0_2 : Sum (page 40283) 0 64 4460 := join (a:=0) (n:=32) (m:=32) (z:=22866) (w:=(-18406)) p40283x0_1 p40283x1_2
private theorem p40283x2_3 : Sum (page 40283) 64 32 (-23488) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40283x3_4 : Sum (page 40283) 96 21 43933 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40283x2_4 : Sum (page 40283) 64 53 20445 := join (a:=64) (n:=32) (m:=21) (z:=(-23488)) (w:=43933) p40283x2_3 p40283x3_4
private theorem p40283x0_4 : Sum (page 40283) 0 117 24905 := join (a:=0) (n:=64) (m:=53) (z:=4460) (w:=20445) p40283x0_2 p40283x2_4
private theorem r40283 : Mixed 40283 40284 := rect_one (certify (K:=207) (blocks:=117) (s:=(-685)) (t:=24905) (by decide +kernel) s40283x0_2 p40283x0_4 (by decide +kernel))
private theorem g40283 : Mixed 40284 40289 := from_sparse (skip_interval (n:=5) (w:=0x20018080a04) (by decide +kernel))
private theorem s40289x0_1 : Sum (candidate 40289) 1 192 (-1424) := checked (by decide +kernel)
private theorem s40289x1_2 : Sum (candidate 40289) 193 15 743 := checked (by decide +kernel)
private theorem s40289x0_2 : Sum (candidate 40289) 1 207 (-681) := join (a:=1) (n:=192) (m:=15) (z:=(-1424)) (w:=743) s40289x0_1 s40289x1_2
private theorem p40289x0_1 : Sum (page 40289) 0 32 22857 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40289x1_2 : Sum (page 40289) 32 32 (-18404) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40289x0_2 : Sum (page 40289) 0 64 4453 := join (a:=0) (n:=32) (m:=32) (z:=22857) (w:=(-18404)) p40289x0_1 p40289x1_2
private theorem p40289x2_3 : Sum (page 40289) 64 32 (-23463) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40289x3_4 : Sum (page 40289) 96 21 43911 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40289x2_4 : Sum (page 40289) 64 53 20448 := join (a:=64) (n:=32) (m:=21) (z:=(-23463)) (w:=43911) p40289x2_3 p40289x3_4
private theorem p40289x0_4 : Sum (page 40289) 0 117 24901 := join (a:=0) (n:=64) (m:=53) (z:=4453) (w:=20448) p40289x0_2 p40289x2_4
private theorem r40289 : Mixed 40289 40290 := rect_one (certify (K:=207) (blocks:=117) (s:=(-681)) (t:=24901) (by decide +kernel) s40289x0_2 p40289x0_4 (by decide +kernel))
private theorem g40289 : Mixed 40290 40343 := from_sparse (skip_interval (n:=53) (w:=0x2018101a020584006021a8103e020482062020c81006021ea002e02018100a020382036025681022020184052025f81006021d8200a02048105602) (by decide +kernel))
private theorem s40343x0_1 : Sum (candidate 40343) 1 192 (-1454) := checked (by decide +kernel)
private theorem s40343x1_2 : Sum (candidate 40343) 193 14 657 := checked (by decide +kernel)
private theorem s40343x0_2 : Sum (candidate 40343) 1 206 (-797) := join (a:=1) (n:=192) (m:=14) (z:=(-1454)) (w:=657) s40343x0_1 s40343x1_2
private theorem p40343x0_1 : Sum (page 40343) 0 32 22843 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40343x1_2 : Sum (page 40343) 32 32 (-18311) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40343x0_2 : Sum (page 40343) 0 64 4532 := join (a:=0) (n:=32) (m:=32) (z:=22843) (w:=(-18311)) p40343x0_1 p40343x1_2
private theorem p40343x2_3 : Sum (page 40343) 64 32 (-23482) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40343x3_4 : Sum (page 40343) 96 21 43850 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40343x2_4 : Sum (page 40343) 64 53 20368 := join (a:=64) (n:=32) (m:=21) (z:=(-23482)) (w:=43850) p40343x2_3 p40343x3_4
private theorem p40343x0_4 : Sum (page 40343) 0 117 24900 := join (a:=0) (n:=64) (m:=53) (z:=4532) (w:=20368) p40343x0_2 p40343x2_4
private theorem r40343 : Mixed 40343 40344 := rect_one (certify (K:=206) (blocks:=117) (s:=(-797)) (t:=24900) (by decide +kernel) s40343x0_2 p40343x0_4 (by decide +kernel))
private theorem g40343 : Mixed 40344 40351 := from_sparse (skip_interval (n:=7) (w:=0x93a04048080a08) (by decide +kernel))
private theorem s40351x0_1 : Sum (candidate 40351) 1 192 (-1420) := checked (by decide +kernel)
private theorem s40351x1_2 : Sum (candidate 40351) 193 14 664 := checked (by decide +kernel)
private theorem s40351x0_2 : Sum (candidate 40351) 1 206 (-756) := join (a:=1) (n:=192) (m:=14) (z:=(-1420)) (w:=664) s40351x0_1 s40351x1_2
private theorem p40351x0_1 : Sum (page 40351) 0 32 22791 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40351x1_2 : Sum (page 40351) 32 32 (-18252) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40351x0_2 : Sum (page 40351) 0 64 4539 := join (a:=0) (n:=32) (m:=32) (z:=22791) (w:=(-18252)) p40351x0_1 p40351x1_2
private theorem p40351x2_3 : Sum (page 40351) 64 32 (-23481) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40351x3_4 : Sum (page 40351) 96 21 43801 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40351x2_4 : Sum (page 40351) 64 53 20320 := join (a:=64) (n:=32) (m:=21) (z:=(-23481)) (w:=43801) p40351x2_3 p40351x3_4
private theorem p40351x0_4 : Sum (page 40351) 0 117 24859 := join (a:=0) (n:=64) (m:=53) (z:=4539) (w:=20320) p40351x0_2 p40351x2_4
private theorem r40351 : Mixed 40351 40352 := rect_one (certify (K:=206) (blocks:=117) (s:=(-756)) (t:=24859) (by decide +kernel) s40351x0_2 p40351x0_4 (by decide +kernel))
private theorem g40351 : Mixed 40352 40357 := from_sparse (skip_interval (n:=5) (w:=0x4028080620) (by decide +kernel))
private theorem s40357x0_1 : Sum (candidate 40357) 1 192 (-1384) := checked (by decide +kernel)
private theorem s40357x1_2 : Sum (candidate 40357) 193 14 676 := checked (by decide +kernel)
private theorem s40357x0_2 : Sum (candidate 40357) 1 206 (-708) := join (a:=1) (n:=192) (m:=14) (z:=(-1384)) (w:=676) s40357x0_1 s40357x1_2
private theorem p40357x0_1 : Sum (page 40357) 0 32 22826 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40357x1_2 : Sum (page 40357) 32 32 (-18317) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40357x0_2 : Sum (page 40357) 0 64 4509 := join (a:=0) (n:=32) (m:=32) (z:=22826) (w:=(-18317)) p40357x0_1 p40357x1_2
private theorem p40357x2_3 : Sum (page 40357) 64 32 (-23508) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40357x3_4 : Sum (page 40357) 96 21 43810 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40357x2_4 : Sum (page 40357) 64 53 20302 := join (a:=64) (n:=32) (m:=21) (z:=(-23508)) (w:=43810) p40357x2_3 p40357x3_4
private theorem p40357x0_4 : Sum (page 40357) 0 117 24811 := join (a:=0) (n:=64) (m:=53) (z:=4509) (w:=20302) p40357x0_2 p40357x2_4
private theorem r40357 : Mixed 40357 40358 := rect_one (certify (K:=206) (blocks:=117) (s:=(-708)) (t:=24811) (by decide +kernel) s40357x0_2 p40357x0_4 (by decide +kernel))
private theorem g40357 : Mixed 40358 40361 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s40361x0_1 : Sum (candidate 40361) 1 192 (-1349) := checked (by decide +kernel)
private theorem s40361x1_2 : Sum (candidate 40361) 193 14 668 := checked (by decide +kernel)
private theorem s40361x0_2 : Sum (candidate 40361) 1 206 (-681) := join (a:=1) (n:=192) (m:=14) (z:=(-1349)) (w:=668) s40361x0_1 s40361x1_2
private theorem p40361x0_1 : Sum (page 40361) 0 32 22836 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40361x1_2 : Sum (page 40361) 32 32 (-18377) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40361x0_2 : Sum (page 40361) 0 64 4459 := join (a:=0) (n:=32) (m:=32) (z:=22836) (w:=(-18377)) p40361x0_1 p40361x1_2
private theorem p40361x2_3 : Sum (page 40361) 64 32 (-23500) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40361x3_4 : Sum (page 40361) 96 21 43825 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40361x2_4 : Sum (page 40361) 64 53 20325 := join (a:=64) (n:=32) (m:=21) (z:=(-23500)) (w:=43825) p40361x2_3 p40361x3_4
private theorem p40361x0_4 : Sum (page 40361) 0 117 24784 := join (a:=0) (n:=64) (m:=53) (z:=4459) (w:=20325) p40361x0_2 p40361x2_4
private theorem r40361 : Mixed 40361 40362 := rect_one (certify (K:=206) (blocks:=117) (s:=(-681)) (t:=24784) (by decide +kernel) s40361x0_2 p40361x0_4 (by decide +kernel))
private theorem g40361 : Mixed 40362 40387 := from_sparse (skip_interval (n:=25) (w:=0x2029001202058112a0201820fa02178100602038404a020d8116a02) (by decide +kernel))
private theorem s40387x0_1 : Sum (candidate 40387) 1 192 (-1311) := checked (by decide +kernel)
private theorem s40387x1_2 : Sum (candidate 40387) 193 14 691 := checked (by decide +kernel)
private theorem s40387x0_2 : Sum (candidate 40387) 1 206 (-620) := join (a:=1) (n:=192) (m:=14) (z:=(-1311)) (w:=691) s40387x0_1 s40387x1_2
private theorem p40387x0_1 : Sum (page 40387) 0 32 22767 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40387x1_2 : Sum (page 40387) 32 32 (-18411) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40387x0_2 : Sum (page 40387) 0 64 4356 := join (a:=0) (n:=32) (m:=32) (z:=22767) (w:=(-18411)) p40387x0_1 p40387x1_2
private theorem p40387x2_3 : Sum (page 40387) 64 32 (-23439) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40387x3_4 : Sum (page 40387) 96 21 43806 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40387x2_4 : Sum (page 40387) 64 53 20367 := join (a:=64) (n:=32) (m:=21) (z:=(-23439)) (w:=43806) p40387x2_3 p40387x3_4
private theorem p40387x0_4 : Sum (page 40387) 0 117 24723 := join (a:=0) (n:=64) (m:=53) (z:=4356) (w:=20367) p40387x0_2 p40387x2_4
private theorem r40387 : Mixed 40387 40388 := rect_one (certify (K:=206) (blocks:=117) (s:=(-620)) (t:=24723) (by decide +kernel) s40387x0_2 p40387x0_4 (by decide +kernel))
private theorem g40387 : Mixed 40388 40423 := from_sparse (skip_interval (n:=35) (w:=0x8a604288081a20028080604038082208018080a04058081210238080e04018083e08548080604) (by decide +kernel))
private theorem s40423x0_1 : Sum (candidate 40423) 1 192 (-1367) := checked (by decide +kernel)
private theorem s40423x1_2 : Sum (candidate 40423) 193 14 705 := checked (by decide +kernel)
private theorem s40423x0_2 : Sum (candidate 40423) 1 206 (-662) := join (a:=1) (n:=192) (m:=14) (z:=(-1367)) (w:=705) s40423x0_1 s40423x1_2
private theorem p40423x0_1 : Sum (page 40423) 0 32 22782 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40423x1_2 : Sum (page 40423) 32 32 (-18373) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40423x0_2 : Sum (page 40423) 0 64 4409 := join (a:=0) (n:=32) (m:=32) (z:=22782) (w:=(-18373)) p40423x0_1 p40423x1_2
private theorem p40423x2_3 : Sum (page 40423) 64 32 (-23403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40423x3_4 : Sum (page 40423) 96 21 43759 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40423x2_4 : Sum (page 40423) 64 53 20356 := join (a:=64) (n:=32) (m:=21) (z:=(-23403)) (w:=43759) p40423x2_3 p40423x3_4
private theorem p40423x0_4 : Sum (page 40423) 0 117 24765 := join (a:=0) (n:=64) (m:=53) (z:=4409) (w:=20356) p40423x0_2 p40423x2_4
private theorem r40423 : Mixed 40423 40424 := rect_one (certify (K:=206) (blocks:=117) (s:=(-662)) (t:=24765) (by decide +kernel) s40423x0_2 p40423x0_4 (by decide +kernel))
private theorem g40423 : Mixed 40424 40427 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s40427x0_1 : Sum (candidate 40427) 1 192 (-1427) := checked (by decide +kernel)
private theorem s40427x1_2 : Sum (candidate 40427) 193 14 691 := checked (by decide +kernel)
private theorem s40427x0_2 : Sum (candidate 40427) 1 206 (-736) := join (a:=1) (n:=192) (m:=14) (z:=(-1427)) (w:=691) s40427x0_1 s40427x1_2
private theorem p40427x0_1 : Sum (page 40427) 0 32 22813 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40427x1_2 : Sum (page 40427) 32 32 (-18338) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40427x0_2 : Sum (page 40427) 0 64 4475 := join (a:=0) (n:=32) (m:=32) (z:=22813) (w:=(-18338)) p40427x0_1 p40427x1_2
private theorem p40427x2_3 : Sum (page 40427) 64 32 (-23391) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40427x3_4 : Sum (page 40427) 96 21 43755 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40427x2_4 : Sum (page 40427) 64 53 20364 := join (a:=64) (n:=32) (m:=21) (z:=(-23391)) (w:=43755) p40427x2_3 p40427x3_4
private theorem p40427x0_4 : Sum (page 40427) 0 117 24839 := join (a:=0) (n:=64) (m:=53) (z:=4475) (w:=20364) p40427x0_2 p40427x2_4
private theorem r40427 : Mixed 40427 40428 := rect_one (certify (K:=206) (blocks:=117) (s:=(-736)) (t:=24839) (by decide +kernel) s40427x0_2 p40427x0_4 (by decide +kernel))
private theorem g40427 : Mixed 40428 40429 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem h0_1 : Mixed 39863 39864 := r39863
private theorem h1_2 : Mixed 39864 39869 := g39863
private theorem h2_3 : Mixed 39869 39870 := r39869
private theorem h1_3 : Mixed 39864 39870 := mixed_join (b:=39869) h1_2 h2_3
private theorem h0_3 : Mixed 39863 39870 := mixed_join (b:=39864) h0_1 h1_3
private theorem h3_4 : Mixed 39870 39877 := g39869
private theorem h4_5 : Mixed 39877 39878 := r39877
private theorem h5_6 : Mixed 39878 39883 := g39877
private theorem h4_6 : Mixed 39877 39883 := mixed_join (b:=39878) h4_5 h5_6
private theorem h3_6 : Mixed 39870 39883 := mixed_join (b:=39877) h3_4 h4_6
private theorem h0_6 : Mixed 39863 39883 := mixed_join (b:=39870) h0_3 h3_6
private theorem h6_7 : Mixed 39883 39884 := r39883
private theorem h7_8 : Mixed 39884 39887 := g39883
private theorem h8_9 : Mixed 39887 39888 := r39887
private theorem h7_9 : Mixed 39884 39888 := mixed_join (b:=39887) h7_8 h8_9
private theorem h6_9 : Mixed 39883 39888 := mixed_join (b:=39884) h6_7 h7_9
private theorem h9_10 : Mixed 39888 39901 := g39887
private theorem h10_11 : Mixed 39901 39902 := r39901
private theorem h11_12 : Mixed 39902 39929 := g39901
private theorem h10_12 : Mixed 39901 39929 := mixed_join (b:=39902) h10_11 h11_12
private theorem h9_12 : Mixed 39888 39929 := mixed_join (b:=39901) h9_10 h10_12
private theorem h6_12 : Mixed 39883 39929 := mixed_join (b:=39888) h6_9 h9_12
private theorem h0_12 : Mixed 39863 39929 := mixed_join (b:=39883) h0_6 h6_12
private theorem h12_13 : Mixed 39929 39930 := r39929
private theorem h13_14 : Mixed 39930 39937 := g39929
private theorem h14_15 : Mixed 39937 39938 := r39937
private theorem h13_15 : Mixed 39930 39938 := mixed_join (b:=39937) h13_14 h14_15
private theorem h12_15 : Mixed 39929 39938 := mixed_join (b:=39930) h12_13 h13_15
private theorem h15_16 : Mixed 39938 39953 := g39937
private theorem h16_17 : Mixed 39953 39954 := r39953
private theorem h17_18 : Mixed 39954 39971 := g39953
private theorem h16_18 : Mixed 39953 39971 := mixed_join (b:=39954) h16_17 h17_18
private theorem h15_18 : Mixed 39938 39971 := mixed_join (b:=39953) h15_16 h16_18
private theorem h12_18 : Mixed 39929 39971 := mixed_join (b:=39938) h12_15 h15_18
private theorem h18_19 : Mixed 39971 39972 := r39971
private theorem h19_20 : Mixed 39972 39979 := g39971
private theorem h20_21 : Mixed 39979 39980 := r39979
private theorem h19_21 : Mixed 39972 39980 := mixed_join (b:=39979) h19_20 h20_21
private theorem h18_21 : Mixed 39971 39980 := mixed_join (b:=39972) h18_19 h19_21
private theorem h21_22 : Mixed 39980 39983 := g39979
private theorem h22_23 : Mixed 39983 39984 := r39983
private theorem h23_24 : Mixed 39984 39989 := g39983
private theorem h22_24 : Mixed 39983 39989 := mixed_join (b:=39984) h22_23 h23_24
private theorem h21_24 : Mixed 39980 39989 := mixed_join (b:=39983) h21_22 h22_24
private theorem h18_24 : Mixed 39971 39989 := mixed_join (b:=39980) h18_21 h21_24
private theorem h12_24 : Mixed 39929 39989 := mixed_join (b:=39971) h12_18 h18_24
private theorem h0_24 : Mixed 39863 39989 := mixed_join (b:=39929) h0_12 h12_24
private theorem h24_25 : Mixed 39989 39990 := r39989
private theorem h25_26 : Mixed 39990 40009 := g39989
private theorem h26_27 : Mixed 40009 40010 := r40009
private theorem h25_27 : Mixed 39990 40010 := mixed_join (b:=40009) h25_26 h26_27
private theorem h24_27 : Mixed 39989 40010 := mixed_join (b:=39990) h24_25 h25_27
private theorem h27_28 : Mixed 40010 40013 := g40009
private theorem h28_29 : Mixed 40013 40014 := r40013
private theorem h29_30 : Mixed 40014 40031 := g40013
private theorem h28_30 : Mixed 40013 40031 := mixed_join (b:=40014) h28_29 h29_30
private theorem h27_30 : Mixed 40010 40031 := mixed_join (b:=40013) h27_28 h28_30
private theorem h24_30 : Mixed 39989 40031 := mixed_join (b:=40010) h24_27 h27_30
private theorem h30_31 : Mixed 40031 40032 := r40031
private theorem h31_32 : Mixed 40032 40037 := g40031
private theorem h32_33 : Mixed 40037 40038 := r40037
private theorem h31_33 : Mixed 40032 40038 := mixed_join (b:=40037) h31_32 h32_33
private theorem h30_33 : Mixed 40031 40038 := mixed_join (b:=40032) h30_31 h31_33
private theorem h33_34 : Mixed 40038 40039 := g40037
private theorem h34_35 : Mixed 40039 40040 := r40039
private theorem h35_36 : Mixed 40040 40063 := g40039
private theorem h34_36 : Mixed 40039 40063 := mixed_join (b:=40040) h34_35 h35_36
private theorem h33_36 : Mixed 40038 40063 := mixed_join (b:=40039) h33_34 h34_36
private theorem h30_36 : Mixed 40031 40063 := mixed_join (b:=40038) h30_33 h33_36
private theorem h24_36 : Mixed 39989 40063 := mixed_join (b:=40031) h24_30 h30_36
private theorem h36_37 : Mixed 40063 40064 := r40063
private theorem h37_38 : Mixed 40064 40087 := g40063
private theorem h38_39 : Mixed 40087 40088 := r40087
private theorem h37_39 : Mixed 40064 40088 := mixed_join (b:=40087) h37_38 h38_39
private theorem h36_39 : Mixed 40063 40088 := mixed_join (b:=40064) h36_37 h37_39
private theorem h39_40 : Mixed 40088 40093 := g40087
private theorem h40_41 : Mixed 40093 40094 := r40093
private theorem h41_42 : Mixed 40094 40099 := g40093
private theorem h40_42 : Mixed 40093 40099 := mixed_join (b:=40094) h40_41 h41_42
private theorem h39_42 : Mixed 40088 40099 := mixed_join (b:=40093) h39_40 h40_42
private theorem h36_42 : Mixed 40063 40099 := mixed_join (b:=40088) h36_39 h39_42
private theorem h42_43 : Mixed 40099 40100 := r40099
private theorem h43_44 : Mixed 40100 40111 := g40099
private theorem h44_45 : Mixed 40111 40112 := r40111
private theorem h43_45 : Mixed 40100 40112 := mixed_join (b:=40111) h43_44 h44_45
private theorem h42_45 : Mixed 40099 40112 := mixed_join (b:=40100) h42_43 h43_45
private theorem h45_46 : Mixed 40112 40123 := g40111
private theorem h46_47 : Mixed 40123 40124 := r40123
private theorem h47_48 : Mixed 40124 40127 := g40123
private theorem h46_48 : Mixed 40123 40127 := mixed_join (b:=40124) h46_47 h47_48
private theorem h45_48 : Mixed 40112 40127 := mixed_join (b:=40123) h45_46 h46_48
private theorem h42_48 : Mixed 40099 40127 := mixed_join (b:=40112) h42_45 h45_48
private theorem h36_48 : Mixed 40063 40127 := mixed_join (b:=40099) h36_42 h42_48
private theorem h24_48 : Mixed 39989 40127 := mixed_join (b:=40063) h24_36 h36_48
private theorem h0_48 : Mixed 39863 40127 := mixed_join (b:=39989) h0_24 h24_48
private theorem h48_49 : Mixed 40127 40128 := r40127
private theorem h49_50 : Mixed 40128 40129 := g40127
private theorem h50_51 : Mixed 40129 40130 := r40129
private theorem h49_51 : Mixed 40128 40130 := mixed_join (b:=40129) h49_50 h50_51
private theorem h48_51 : Mixed 40127 40130 := mixed_join (b:=40128) h48_49 h49_51
private theorem h51_52 : Mixed 40130 40151 := g40129
private theorem h52_53 : Mixed 40151 40152 := r40151
private theorem h53_54 : Mixed 40152 40153 := g40151
private theorem h52_54 : Mixed 40151 40153 := mixed_join (b:=40152) h52_53 h53_54
private theorem h51_54 : Mixed 40130 40153 := mixed_join (b:=40151) h51_52 h52_54
private theorem h48_54 : Mixed 40127 40153 := mixed_join (b:=40130) h48_51 h51_54
private theorem h54_55 : Mixed 40153 40154 := r40153
private theorem h55_56 : Mixed 40154 40163 := g40153
private theorem h56_57 : Mixed 40163 40164 := r40163
private theorem h55_57 : Mixed 40154 40164 := mixed_join (b:=40163) h55_56 h56_57
private theorem h54_57 : Mixed 40153 40164 := mixed_join (b:=40154) h54_55 h55_57
private theorem h57_58 : Mixed 40164 40169 := g40163
private theorem h58_59 : Mixed 40169 40170 := r40169
private theorem h59_60 : Mixed 40170 40177 := g40169
private theorem h58_60 : Mixed 40169 40177 := mixed_join (b:=40170) h58_59 h59_60
private theorem h57_60 : Mixed 40164 40177 := mixed_join (b:=40169) h57_58 h58_60
private theorem h54_60 : Mixed 40153 40177 := mixed_join (b:=40164) h54_57 h57_60
private theorem h48_60 : Mixed 40127 40177 := mixed_join (b:=40153) h48_54 h54_60
private theorem h60_61 : Mixed 40177 40178 := r40177
private theorem h61_62 : Mixed 40178 40189 := g40177
private theorem h62_63 : Mixed 40189 40190 := r40189
private theorem h61_63 : Mixed 40178 40190 := mixed_join (b:=40189) h61_62 h62_63
private theorem h60_63 : Mixed 40177 40190 := mixed_join (b:=40178) h60_61 h61_63
private theorem h63_64 : Mixed 40190 40193 := g40189
private theorem h64_65 : Mixed 40193 40194 := r40193
private theorem h65_66 : Mixed 40194 40213 := g40193
private theorem h64_66 : Mixed 40193 40213 := mixed_join (b:=40194) h64_65 h65_66
private theorem h63_66 : Mixed 40190 40213 := mixed_join (b:=40193) h63_64 h64_66
private theorem h60_66 : Mixed 40177 40213 := mixed_join (b:=40190) h60_63 h63_66
private theorem h66_67 : Mixed 40213 40214 := r40213
private theorem h67_68 : Mixed 40214 40231 := g40213
private theorem h68_69 : Mixed 40231 40232 := r40231
private theorem h67_69 : Mixed 40214 40232 := mixed_join (b:=40231) h67_68 h68_69
private theorem h66_69 : Mixed 40213 40232 := mixed_join (b:=40214) h66_67 h67_69
private theorem h69_70 : Mixed 40232 40237 := g40231
private theorem h70_71 : Mixed 40237 40238 := r40237
private theorem h71_72 : Mixed 40238 40241 := g40237
private theorem h70_72 : Mixed 40237 40241 := mixed_join (b:=40238) h70_71 h71_72
private theorem h69_72 : Mixed 40232 40241 := mixed_join (b:=40237) h69_70 h70_72
private theorem h66_72 : Mixed 40213 40241 := mixed_join (b:=40232) h66_69 h69_72
private theorem h60_72 : Mixed 40177 40241 := mixed_join (b:=40213) h60_66 h66_72
private theorem h48_72 : Mixed 40127 40241 := mixed_join (b:=40177) h48_60 h60_72
private theorem h72_73 : Mixed 40241 40242 := r40241
private theorem h73_74 : Mixed 40242 40253 := g40241
private theorem h74_75 : Mixed 40253 40254 := r40253
private theorem h73_75 : Mixed 40242 40254 := mixed_join (b:=40253) h73_74 h74_75
private theorem h72_75 : Mixed 40241 40254 := mixed_join (b:=40242) h72_73 h73_75
private theorem h75_76 : Mixed 40254 40277 := g40253
private theorem h76_77 : Mixed 40277 40278 := r40277
private theorem h77_78 : Mixed 40278 40283 := g40277
private theorem h76_78 : Mixed 40277 40283 := mixed_join (b:=40278) h76_77 h77_78
private theorem h75_78 : Mixed 40254 40283 := mixed_join (b:=40277) h75_76 h76_78
private theorem h72_78 : Mixed 40241 40283 := mixed_join (b:=40254) h72_75 h75_78
private theorem h78_79 : Mixed 40283 40284 := r40283
private theorem h79_80 : Mixed 40284 40289 := g40283
private theorem h80_81 : Mixed 40289 40290 := r40289
private theorem h79_81 : Mixed 40284 40290 := mixed_join (b:=40289) h79_80 h80_81
private theorem h78_81 : Mixed 40283 40290 := mixed_join (b:=40284) h78_79 h79_81
private theorem h81_82 : Mixed 40290 40343 := g40289
private theorem h82_83 : Mixed 40343 40344 := r40343
private theorem h83_84 : Mixed 40344 40351 := g40343
private theorem h82_84 : Mixed 40343 40351 := mixed_join (b:=40344) h82_83 h83_84
private theorem h81_84 : Mixed 40290 40351 := mixed_join (b:=40343) h81_82 h82_84
private theorem h78_84 : Mixed 40283 40351 := mixed_join (b:=40290) h78_81 h81_84
private theorem h72_84 : Mixed 40241 40351 := mixed_join (b:=40283) h72_78 h78_84
private theorem h84_85 : Mixed 40351 40352 := r40351
private theorem h85_86 : Mixed 40352 40357 := g40351
private theorem h86_87 : Mixed 40357 40358 := r40357
private theorem h85_87 : Mixed 40352 40358 := mixed_join (b:=40357) h85_86 h86_87
private theorem h84_87 : Mixed 40351 40358 := mixed_join (b:=40352) h84_85 h85_87
private theorem h87_88 : Mixed 40358 40361 := g40357
private theorem h88_89 : Mixed 40361 40362 := r40361
private theorem h89_90 : Mixed 40362 40387 := g40361
private theorem h88_90 : Mixed 40361 40387 := mixed_join (b:=40362) h88_89 h89_90
private theorem h87_90 : Mixed 40358 40387 := mixed_join (b:=40361) h87_88 h88_90
private theorem h84_90 : Mixed 40351 40387 := mixed_join (b:=40358) h84_87 h87_90
private theorem h90_91 : Mixed 40387 40388 := r40387
private theorem h91_92 : Mixed 40388 40423 := g40387
private theorem h92_93 : Mixed 40423 40424 := r40423
private theorem h91_93 : Mixed 40388 40424 := mixed_join (b:=40423) h91_92 h92_93
private theorem h90_93 : Mixed 40387 40424 := mixed_join (b:=40388) h90_91 h91_93
private theorem h93_94 : Mixed 40424 40427 := g40423
private theorem h94_95 : Mixed 40427 40428 := r40427
private theorem h95_96 : Mixed 40428 40429 := g40427
private theorem h94_96 : Mixed 40427 40429 := mixed_join (b:=40428) h94_95 h95_96
private theorem h93_96 : Mixed 40424 40429 := mixed_join (b:=40427) h93_94 h94_96
private theorem h90_96 : Mixed 40387 40429 := mixed_join (b:=40424) h90_93 h93_96
private theorem h84_96 : Mixed 40351 40429 := mixed_join (b:=40387) h84_90 h90_96
private theorem h72_96 : Mixed 40241 40429 := mixed_join (b:=40351) h72_84 h84_96
private theorem h48_96 : Mixed 40127 40429 := mixed_join (b:=40241) h48_72 h72_96
private theorem h0_96 : Mixed 39863 40429 := mixed_join (b:=40127) h0_48 h48_96
public theorem rows : Mixed 39863 40429 := h0_96
end ButheNumeric.Rect.RectGroup089
