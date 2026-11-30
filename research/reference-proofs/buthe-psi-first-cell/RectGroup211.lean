module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup211
private theorem s104947x0_1 : Sum (candidate 104947) 1 127 (-333) := checked (by decide +kernel)
private theorem p104947x0_1 : Sum (page 104947) 0 32 8727 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104947x1_2 : Sum (page 104947) 32 32 (-7082) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104947x2_3 : Sum (page 104947) 64 9 4404 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104947x1_3 : Sum (page 104947) 32 41 (-2678) := join (a:=32) (n:=32) (m:=9) (z:=(-7082)) (w:=4404) p104947x1_2 p104947x2_3
private theorem p104947x0_3 : Sum (page 104947) 0 73 6049 := join (a:=0) (n:=32) (m:=41) (z:=8727) (w:=(-2678)) p104947x0_1 p104947x1_3
private theorem r104947 : Mixed 104947 104948 := rect_one (certify (K:=127) (blocks:=73) (s:=(-333)) (t:=6049) (by decide +kernel) s104947x0_1 p104947x0_3 (by decide +kernel))
private theorem g104947 : Mixed 104948 104953 := from_sparse (skip_interval (n:=5) (w:=0x8038083604) (by decide +kernel))
private theorem s104953x0_1 : Sum (candidate 104953) 1 127 (-357) := checked (by decide +kernel)
private theorem p104953x0_1 : Sum (page 104953) 0 32 8766 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104953x1_2 : Sum (page 104953) 32 32 (-7087) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104953x2_3 : Sum (page 104953) 64 9 4394 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104953x1_3 : Sum (page 104953) 32 41 (-2693) := join (a:=32) (n:=32) (m:=9) (z:=(-7087)) (w:=4394) p104953x1_2 p104953x2_3
private theorem p104953x0_3 : Sum (page 104953) 0 73 6073 := join (a:=0) (n:=32) (m:=41) (z:=8766) (w:=(-2693)) p104953x0_1 p104953x1_3
private theorem r104953 : Mixed 104953 104954 := rect_one (certify (K:=127) (blocks:=73) (s:=(-357)) (t:=6073) (by decide +kernel) s104953x0_1 p104953x0_3 (by decide +kernel))
private theorem g104953 : Mixed 104954 104959 := from_sparse (skip_interval (n:=5) (w:=0x2338100602) (by decide +kernel))
private theorem s104959x0_1 : Sum (candidate 104959) 1 127 (-357) := checked (by decide +kernel)
private theorem p104959x0_1 : Sum (page 104959) 0 32 8768 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104959x1_2 : Sum (page 104959) 32 32 (-7080) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104959x2_3 : Sum (page 104959) 64 9 4385 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104959x1_3 : Sum (page 104959) 32 41 (-2695) := join (a:=32) (n:=32) (m:=9) (z:=(-7080)) (w:=4385) p104959x1_2 p104959x2_3
private theorem p104959x0_3 : Sum (page 104959) 0 73 6073 := join (a:=0) (n:=32) (m:=41) (z:=8768) (w:=(-2695)) p104959x0_1 p104959x1_3
private theorem r104959 : Mixed 104959 104960 := rect_one (certify (K:=127) (blocks:=73) (s:=(-357)) (t:=6073) (by decide +kernel) s104959x0_1 p104959x0_3 (by decide +kernel))
private theorem g104959 : Mixed 104960 104971 := from_sparse (skip_interval (n:=11) (w:=0x84a08048080a041580806cd) (by decide +kernel))
private theorem s104971x0_1 : Sum (candidate 104971) 1 127 (-356) := checked (by decide +kernel)
private theorem p104971x0_1 : Sum (page 104971) 0 32 8760 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104971x1_2 : Sum (page 104971) 32 32 (-7091) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104971x2_3 : Sum (page 104971) 64 9 4403 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104971x1_3 : Sum (page 104971) 32 41 (-2688) := join (a:=32) (n:=32) (m:=9) (z:=(-7091)) (w:=4403) p104971x1_2 p104971x2_3
private theorem p104971x0_3 : Sum (page 104971) 0 73 6072 := join (a:=0) (n:=32) (m:=41) (z:=8760) (w:=(-2688)) p104971x0_1 p104971x1_3
private theorem r104971 : Mixed 104971 104972 := rect_one (certify (K:=127) (blocks:=73) (s:=(-356)) (t:=6072) (by decide +kernel) s104971x0_1 p104971x0_3 (by decide +kernel))
private theorem g104971 : Mixed 104972 104987 := from_sparse (skip_interval (n:=15) (w:=0x812088a8087a0401808e2100c8080604) (by decide +kernel))
private theorem s104987x0_1 : Sum (candidate 104987) 1 127 (-315) := checked (by decide +kernel)
private theorem p104987x0_1 : Sum (page 104987) 0 32 8773 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104987x1_2 : Sum (page 104987) 32 32 (-7136) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104987x2_3 : Sum (page 104987) 64 9 4394 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104987x1_3 : Sum (page 104987) 32 41 (-2742) := join (a:=32) (n:=32) (m:=9) (z:=(-7136)) (w:=4394) p104987x1_2 p104987x2_3
private theorem p104987x0_3 : Sum (page 104987) 0 73 6031 := join (a:=0) (n:=32) (m:=41) (z:=8773) (w:=(-2742)) p104987x0_1 p104987x1_3
private theorem r104987 : Mixed 104987 104988 := rect_one (certify (K:=127) (blocks:=73) (s:=(-315)) (t:=6031) (by decide +kernel) s104987x0_1 p104987x0_3 (by decide +kernel))
private theorem g104987 : Mixed 104988 104999 := from_sparse (skip_interval (n:=11) (w:=0x80604028080e20018088604) (by decide +kernel))
private theorem s104999x0_1 : Sum (candidate 104999) 1 127 (-301) := checked (by decide +kernel)
private theorem p104999x0_1 : Sum (page 104999) 0 32 8764 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104999x1_2 : Sum (page 104999) 32 32 (-7123) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104999x2_3 : Sum (page 104999) 64 9 4376 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104999x1_3 : Sum (page 104999) 32 41 (-2747) := join (a:=32) (n:=32) (m:=9) (z:=(-7123)) (w:=4376) p104999x1_2 p104999x2_3
private theorem p104999x0_3 : Sum (page 104999) 0 73 6017 := join (a:=0) (n:=32) (m:=41) (z:=8764) (w:=(-2747)) p104999x0_1 p104999x1_3
private theorem r104999 : Mixed 104999 105000 := rect_one (certify (K:=127) (blocks:=73) (s:=(-301)) (t:=6017) (by decide +kernel) s104999x0_1 p104999x0_3 (by decide +kernel))
private theorem g104999 : Mixed 105000 105019 := from_sparse (skip_interval (n:=19) (w:=0x81608018082604568080610188080a040d8081a08) (by decide +kernel))
private theorem s105019x0_1 : Sum (candidate 105019) 1 127 (-335) := checked (by decide +kernel)
private theorem p105019x0_1 : Sum (page 105019) 0 32 8770 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105019x1_2 : Sum (page 105019) 32 32 (-7087) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105019x2_3 : Sum (page 105019) 64 9 4368 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105019x1_3 : Sum (page 105019) 32 41 (-2719) := join (a:=32) (n:=32) (m:=9) (z:=(-7087)) (w:=4368) p105019x1_2 p105019x2_3
private theorem p105019x0_3 : Sum (page 105019) 0 73 6051 := join (a:=0) (n:=32) (m:=41) (z:=8770) (w:=(-2719)) p105019x0_1 p105019x1_3
private theorem r105019 : Mixed 105019 105020 := rect_one (certify (K:=127) (blocks:=73) (s:=(-335)) (t:=6051) (by decide +kernel) s105019x0_1 p105019x0_3 (by decide +kernel))
private theorem g105019 : Mixed 105020 105023 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s105023x0_1 : Sum (candidate 105023) 1 127 (-337) := checked (by decide +kernel)
private theorem p105023x0_1 : Sum (page 105023) 0 32 8764 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105023x1_2 : Sum (page 105023) 32 32 (-7066) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105023x2_3 : Sum (page 105023) 64 9 4355 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105023x1_3 : Sum (page 105023) 32 41 (-2711) := join (a:=32) (n:=32) (m:=9) (z:=(-7066)) (w:=4355) p105023x1_2 p105023x2_3
private theorem p105023x0_3 : Sum (page 105023) 0 73 6053 := join (a:=0) (n:=32) (m:=41) (z:=8764) (w:=(-2711)) p105023x0_1 p105023x1_3
private theorem r105023 : Mixed 105023 105024 := rect_one (certify (K:=127) (blocks:=73) (s:=(-337)) (t:=6053) (by decide +kernel) s105023x0_1 p105023x0_3 (by decide +kernel))
private theorem g105023 : Mixed 105024 105031 := from_sparse (skip_interval (n:=7) (w:=0x8fe04018083240) (by decide +kernel))
private theorem s105031x0_1 : Sum (candidate 105031) 1 127 (-308) := checked (by decide +kernel)
private theorem p105031x0_1 : Sum (page 105031) 0 32 8738 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105031x1_2 : Sum (page 105031) 32 32 (-7057) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105031x2_3 : Sum (page 105031) 64 9 4343 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105031x1_3 : Sum (page 105031) 32 41 (-2714) := join (a:=32) (n:=32) (m:=9) (z:=(-7057)) (w:=4343) p105031x1_2 p105031x2_3
private theorem p105031x0_3 : Sum (page 105031) 0 73 6024 := join (a:=0) (n:=32) (m:=41) (z:=8738) (w:=(-2714)) p105031x0_1 p105031x1_3
private theorem r105031 : Mixed 105031 105032 := rect_one (certify (K:=127) (blocks:=73) (s:=(-308)) (t:=6024) (by decide +kernel) s105031x0_1 p105031x0_3 (by decide +kernel))
private theorem g105031 : Mixed 105032 105037 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s105037x0_1 : Sum (candidate 105037) 1 127 (-311) := checked (by decide +kernel)
private theorem p105037x0_1 : Sum (page 105037) 0 32 8758 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105037x1_2 : Sum (page 105037) 32 32 (-7081) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105037x2_3 : Sum (page 105037) 64 9 4350 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105037x1_3 : Sum (page 105037) 32 41 (-2731) := join (a:=32) (n:=32) (m:=9) (z:=(-7081)) (w:=4350) p105037x1_2 p105037x2_3
private theorem p105037x0_3 : Sum (page 105037) 0 73 6027 := join (a:=0) (n:=32) (m:=41) (z:=8758) (w:=(-2731)) p105037x0_1 p105037x1_3
private theorem r105037 : Mixed 105037 105038 := rect_one (certify (K:=127) (blocks:=73) (s:=(-311)) (t:=6027) (by decide +kernel) s105037x0_1 p105037x0_3 (by decide +kernel))
private theorem g105037 : Mixed 105038 105071 := from_sparse (skip_interval (n:=33) (w:=0x2018103a02028200602058103e02288800a020681006020382092020181022020b8401202) (by decide +kernel))
private theorem s105071x0_1 : Sum (candidate 105071) 1 127 (-327) := checked (by decide +kernel)
private theorem p105071x0_1 : Sum (page 105071) 0 32 8756 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105071x1_2 : Sum (page 105071) 32 32 (-7071) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105071x2_3 : Sum (page 105071) 64 9 4358 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105071x1_3 : Sum (page 105071) 32 41 (-2713) := join (a:=32) (n:=32) (m:=9) (z:=(-7071)) (w:=4358) p105071x1_2 p105071x2_3
private theorem p105071x0_3 : Sum (page 105071) 0 73 6043 := join (a:=0) (n:=32) (m:=41) (z:=8756) (w:=(-2713)) p105071x0_1 p105071x1_3
private theorem r105071 : Mixed 105071 105072 := rect_one (certify (K:=127) (blocks:=73) (s:=(-327)) (t:=6043) (by decide +kernel) s105071x0_1 p105071x0_3 (by decide +kernel))
private theorem g105071 : Mixed 105072 105097 := from_sparse (skip_interval (n:=25) (w:=0x8028081204038082680018080a04058080608068080e04048096610) (by decide +kernel))
private theorem s105097x0_1 : Sum (candidate 105097) 1 127 (-315) := checked (by decide +kernel)
private theorem p105097x0_1 : Sum (page 105097) 0 32 8732 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105097x1_2 : Sum (page 105097) 32 32 (-7069) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105097x2_3 : Sum (page 105097) 64 9 4368 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105097x1_3 : Sum (page 105097) 32 41 (-2701) := join (a:=32) (n:=32) (m:=9) (z:=(-7069)) (w:=4368) p105097x1_2 p105097x2_3
private theorem p105097x0_3 : Sum (page 105097) 0 73 6031 := join (a:=0) (n:=32) (m:=41) (z:=8732) (w:=(-2701)) p105097x0_1 p105097x1_3
private theorem r105097 : Mixed 105097 105098 := rect_one (certify (K:=127) (blocks:=73) (s:=(-315)) (t:=6031) (by decide +kernel) s105097x0_1 p105097x0_3 (by decide +kernel))
private theorem g105097 : Mixed 105098 105107 := from_sparse (skip_interval (n:=9) (w:=0x2018407a02718100602) (by decide +kernel))
private theorem s105107x0_1 : Sum (candidate 105107) 1 127 (-347) := checked (by decide +kernel)
private theorem p105107x0_1 : Sum (page 105107) 0 32 8751 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105107x1_2 : Sum (page 105107) 32 32 (-7057) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105107x2_3 : Sum (page 105107) 64 9 4369 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105107x1_3 : Sum (page 105107) 32 41 (-2688) := join (a:=32) (n:=32) (m:=9) (z:=(-7057)) (w:=4369) p105107x1_2 p105107x2_3
private theorem p105107x0_3 : Sum (page 105107) 0 73 6063 := join (a:=0) (n:=32) (m:=41) (z:=8751) (w:=(-2688)) p105107x0_1 p105107x1_3
private theorem r105107 : Mixed 105107 105108 := rect_one (certify (K:=127) (blocks:=73) (s:=(-347)) (t:=6063) (by decide +kernel) s105107x0_1 p105107x0_3 (by decide +kernel))
private theorem g105107 : Mixed 105108 105137 := from_sparse (skip_interval (n:=29) (w:=0x10018080e0406808120805808fa04018083e200380806040280a02080d808b204) (by decide +kernel))
private theorem s105137x0_1 : Sum (candidate 105137) 1 127 (-364) := checked (by decide +kernel)
private theorem p105137x0_1 : Sum (page 105137) 0 32 8783 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105137x1_2 : Sum (page 105137) 32 32 (-7079) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105137x2_3 : Sum (page 105137) 64 9 4376 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105137x1_3 : Sum (page 105137) 32 41 (-2703) := join (a:=32) (n:=32) (m:=9) (z:=(-7079)) (w:=4376) p105137x1_2 p105137x2_3
private theorem p105137x0_3 : Sum (page 105137) 0 73 6080 := join (a:=0) (n:=32) (m:=41) (z:=8783) (w:=(-2703)) p105137x0_1 p105137x1_3
private theorem r105137 : Mixed 105137 105138 := rect_one (certify (K:=127) (blocks:=73) (s:=(-364)) (t:=6080) (by decide +kernel) s105137x0_1 p105137x0_3 (by decide +kernel))
private theorem g105137 : Mixed 105138 105143 := from_sparse (skip_interval (n:=5) (w:=0x2018105e02) (by decide +kernel))
private theorem s105143x0_1 : Sum (candidate 105143) 1 127 (-359) := checked (by decide +kernel)
private theorem p105143x0_1 : Sum (page 105143) 0 32 8793 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105143x1_2 : Sum (page 105143) 32 32 (-7095) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105143x2_3 : Sum (page 105143) 64 9 4377 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105143x1_3 : Sum (page 105143) 32 41 (-2718) := join (a:=32) (n:=32) (m:=9) (z:=(-7095)) (w:=4377) p105143x1_2 p105143x2_3
private theorem p105143x0_3 : Sum (page 105143) 0 73 6075 := join (a:=0) (n:=32) (m:=41) (z:=8793) (w:=(-2718)) p105143x0_1 p105143x1_3
private theorem r105143 : Mixed 105143 105144 := rect_one (certify (K:=127) (blocks:=73) (s:=(-359)) (t:=6075) (by decide +kernel) s105143x0_1 p105143x0_3 (by decide +kernel))
private theorem g105143 : Mixed 105144 105167 := from_sparse (skip_interval (n:=23) (w:=0x83604338080e08018081a04028080640238089e04048080a08) (by decide +kernel))
private theorem s105167x0_1 : Sum (candidate 105167) 1 127 (-305) := checked (by decide +kernel)
private theorem p105167x0_1 : Sum (page 105167) 0 32 8738 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105167x1_2 : Sum (page 105167) 32 32 (-7083) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105167x2_3 : Sum (page 105167) 64 9 4366 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105167x1_3 : Sum (page 105167) 32 41 (-2717) := join (a:=32) (n:=32) (m:=9) (z:=(-7083)) (w:=4366) p105167x1_2 p105167x2_3
private theorem p105167x0_3 : Sum (page 105167) 0 73 6021 := join (a:=0) (n:=32) (m:=41) (z:=8738) (w:=(-2717)) p105167x0_1 p105167x1_3
private theorem r105167 : Mixed 105167 105168 := rect_one (certify (K:=127) (blocks:=73) (s:=(-305)) (t:=6021) (by decide +kernel) s105167x0_1 p105167x0_3 (by decide +kernel))
private theorem g105167 : Mixed 105168 105173 := from_sparse (skip_interval (n:=5) (w:=0x401809f610) (by decide +kernel))
private theorem s105173x0_1 : Sum (candidate 105173) 1 127 (-309) := checked (by decide +kernel)
private theorem p105173x0_1 : Sum (page 105173) 0 32 8746 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105173x1_2 : Sum (page 105173) 32 32 (-7087) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105173x2_3 : Sum (page 105173) 64 9 4366 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105173x1_3 : Sum (page 105173) 32 41 (-2721) := join (a:=32) (n:=32) (m:=9) (z:=(-7087)) (w:=4366) p105173x1_2 p105173x2_3
private theorem p105173x0_3 : Sum (page 105173) 0 73 6025 := join (a:=0) (n:=32) (m:=41) (z:=8746) (w:=(-2721)) p105173x0_1 p105173x1_3
private theorem r105173 : Mixed 105173 105174 := rect_one (certify (K:=127) (blocks:=73) (s:=(-309)) (t:=6025) (by decide +kernel) s105173x0_1 p105173x0_3 (by decide +kernel))
private theorem g105173 : Mixed 105174 105199 := from_sparse (skip_interval (n:=25) (w:=0x21d8100602058204a02018124a02028801202358102202018203202) (by decide +kernel))
private theorem s105199x0_1 : Sum (candidate 105199) 1 127 (-356) := checked (by decide +kernel)
private theorem p105199x0_1 : Sum (page 105199) 0 32 8729 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105199x1_2 : Sum (page 105199) 32 32 (-7042) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105199x2_3 : Sum (page 105199) 64 9 4385 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105199x1_3 : Sum (page 105199) 32 41 (-2657) := join (a:=32) (n:=32) (m:=9) (z:=(-7042)) (w:=4385) p105199x1_2 p105199x2_3
private theorem p105199x0_3 : Sum (page 105199) 0 73 6072 := join (a:=0) (n:=32) (m:=41) (z:=8729) (w:=(-2657)) p105199x0_1 p105199x1_3
private theorem r105199 : Mixed 105199 105200 := rect_one (certify (K:=127) (blocks:=73) (s:=(-356)) (t:=6072) (by decide +kernel) s105199x0_1 p105199x0_3 (by decide +kernel))
private theorem g105199 : Mixed 105200 105211 := from_sparse (skip_interval (n:=11) (w:=0x81a08018080a04188081210) (by decide +kernel))
private theorem s105211x0_1 : Sum (candidate 105211) 1 127 (-341) := checked (by decide +kernel)
private theorem p105211x0_1 : Sum (page 105211) 0 32 8701 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105211x1_2 : Sum (page 105211) 32 32 (-7037) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105211x2_3 : Sum (page 105211) 64 9 4393 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105211x1_3 : Sum (page 105211) 32 41 (-2644) := join (a:=32) (n:=32) (m:=9) (z:=(-7037)) (w:=4393) p105211x1_2 p105211x2_3
private theorem p105211x0_3 : Sum (page 105211) 0 73 6057 := join (a:=0) (n:=32) (m:=41) (z:=8701) (w:=(-2644)) p105211x0_1 p105211x1_3
private theorem r105211 : Mixed 105211 105212 := rect_one (certify (K:=127) (blocks:=73) (s:=(-341)) (t:=6057) (by decide +kernel) s105211x0_1 p105211x0_3 (by decide +kernel))
private theorem g105211 : Mixed 105212 105227 := from_sparse (skip_interval (n:=15) (w:=0x80608458085604798080f00028080604) (by decide +kernel))
private theorem s105227x0_1 : Sum (candidate 105227) 1 127 (-363) := checked (by decide +kernel)
private theorem p105227x0_1 : Sum (page 105227) 0 32 8687 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105227x1_2 : Sum (page 105227) 32 32 (-6988) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105227x2_3 : Sum (page 105227) 64 9 4380 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105227x1_3 : Sum (page 105227) 32 41 (-2608) := join (a:=32) (n:=32) (m:=9) (z:=(-6988)) (w:=4380) p105227x1_2 p105227x2_3
private theorem p105227x0_3 : Sum (page 105227) 0 73 6079 := join (a:=0) (n:=32) (m:=41) (z:=8687) (w:=(-2608)) p105227x0_1 p105227x1_3
private theorem r105227 : Mixed 105227 105228 := rect_one (certify (K:=127) (blocks:=73) (s:=(-363)) (t:=6079) (by decide +kernel) s105227x0_1 p105227x0_3 (by decide +kernel))
private theorem g105227 : Mixed 105228 105229 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s105229x0_1 : Sum (candidate 105229) 1 127 (-362) := checked (by decide +kernel)
private theorem p105229x0_1 : Sum (page 105229) 0 32 8681 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105229x1_2 : Sum (page 105229) 32 32 (-6983) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105229x2_3 : Sum (page 105229) 64 9 4380 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105229x1_3 : Sum (page 105229) 32 41 (-2603) := join (a:=32) (n:=32) (m:=9) (z:=(-6983)) (w:=4380) p105229x1_2 p105229x2_3
private theorem p105229x0_3 : Sum (page 105229) 0 73 6078 := join (a:=0) (n:=32) (m:=41) (z:=8681) (w:=(-2603)) p105229x0_1 p105229x1_3
private theorem r105229 : Mixed 105229 105230 := rect_one (certify (K:=127) (blocks:=73) (s:=(-362)) (t:=6078) (by decide +kernel) s105229x0_1 p105229x0_3 (by decide +kernel))
private theorem g105229 : Mixed 105230 105239 := from_sparse (skip_interval (n:=9) (w:=0x2048100a02178400602) (by decide +kernel))
private theorem s105239x0_1 : Sum (candidate 105239) 1 127 (-332) := checked (by decide +kernel)
private theorem p105239x0_1 : Sum (page 105239) 0 32 8665 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105239x1_2 : Sum (page 105239) 32 32 (-6988) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105239x2_3 : Sum (page 105239) 64 9 4371 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105239x1_3 : Sum (page 105239) 32 41 (-2617) := join (a:=32) (n:=32) (m:=9) (z:=(-6988)) (w:=4371) p105239x1_2 p105239x2_3
private theorem p105239x0_3 : Sum (page 105239) 0 73 6048 := join (a:=0) (n:=32) (m:=41) (z:=8665) (w:=(-2617)) p105239x0_1 p105239x1_3
private theorem r105239 : Mixed 105239 105240 := rect_one (certify (K:=127) (blocks:=73) (s:=(-332)) (t:=6048) (by decide +kernel) s105239x0_1 p105239x0_3 (by decide +kernel))
private theorem g105239 : Mixed 105240 105251 := from_sparse (skip_interval (n:=11) (w:=0x80620088080a04018082608) (by decide +kernel))
private theorem s105251x0_1 : Sum (candidate 105251) 1 127 (-323) := checked (by decide +kernel)
private theorem p105251x0_1 : Sum (page 105251) 0 32 8689 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105251x1_2 : Sum (page 105251) 32 32 (-7029) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105251x2_3 : Sum (page 105251) 64 9 4379 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105251x1_3 : Sum (page 105251) 32 41 (-2650) := join (a:=32) (n:=32) (m:=9) (z:=(-7029)) (w:=4379) p105251x1_2 p105251x2_3
private theorem p105251x0_3 : Sum (page 105251) 0 73 6039 := join (a:=0) (n:=32) (m:=41) (z:=8689) (w:=(-2650)) p105251x0_1 p105251x1_3
private theorem r105251 : Mixed 105251 105252 := rect_one (certify (K:=127) (blocks:=73) (s:=(-323)) (t:=6039) (by decide +kernel) s105251x0_1 p105251x0_3 (by decide +kernel))
private theorem g105251 : Mixed 105252 105253 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s105253x0_1 : Sum (candidate 105253) 1 127 (-324) := checked (by decide +kernel)
private theorem p105253x0_1 : Sum (page 105253) 0 32 8702 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105253x1_2 : Sum (page 105253) 32 32 (-7034) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105253x2_3 : Sum (page 105253) 64 9 4372 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105253x1_3 : Sum (page 105253) 32 41 (-2662) := join (a:=32) (n:=32) (m:=9) (z:=(-7034)) (w:=4372) p105253x1_2 p105253x2_3
private theorem p105253x0_3 : Sum (page 105253) 0 73 6040 := join (a:=0) (n:=32) (m:=41) (z:=8702) (w:=(-2662)) p105253x0_1 p105253x1_3
private theorem r105253 : Mixed 105253 105254 := rect_one (certify (K:=127) (blocks:=73) (s:=(-324)) (t:=6040) (by decide +kernel) s105253x0_1 p105253x0_3 (by decide +kernel))
private theorem g105253 : Mixed 105254 105263 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02218201202) (by decide +kernel))
private theorem s105263x0_1 : Sum (candidate 105263) 1 127 (-351) := checked (by decide +kernel)
private theorem p105263x0_1 : Sum (page 105263) 0 32 8740 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105263x1_2 : Sum (page 105263) 32 32 (-7035) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105263x2_3 : Sum (page 105263) 64 9 4362 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105263x1_3 : Sum (page 105263) 32 41 (-2673) := join (a:=32) (n:=32) (m:=9) (z:=(-7035)) (w:=4362) p105263x1_2 p105263x2_3
private theorem p105263x0_3 : Sum (page 105263) 0 73 6067 := join (a:=0) (n:=32) (m:=41) (z:=8740) (w:=(-2673)) p105263x0_1 p105263x1_3
private theorem r105263 : Mixed 105263 105264 := rect_one (certify (K:=127) (blocks:=73) (s:=(-351)) (t:=6067) (by decide +kernel) s105263x0_1 p105263x0_3 (by decide +kernel))
private theorem g105263 : Mixed 105264 105269 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s105269x0_1 : Sum (candidate 105269) 1 127 (-347) := checked (by decide +kernel)
private theorem p105269x0_1 : Sum (page 105269) 0 32 8750 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105269x1_2 : Sum (page 105269) 32 32 (-7036) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105269x2_3 : Sum (page 105269) 64 9 4349 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105269x1_3 : Sum (page 105269) 32 41 (-2687) := join (a:=32) (n:=32) (m:=9) (z:=(-7036)) (w:=4349) p105269x1_2 p105269x2_3
private theorem p105269x0_3 : Sum (page 105269) 0 73 6063 := join (a:=0) (n:=32) (m:=41) (z:=8750) (w:=(-2687)) p105269x0_1 p105269x1_3
private theorem r105269 : Mixed 105269 105270 := rect_one (certify (K:=127) (blocks:=73) (s:=(-347)) (t:=6063) (by decide +kernel) s105269x0_1 p105269x0_3 (by decide +kernel))
private theorem g105269 : Mixed 105270 105277 := from_sparse (skip_interval (n:=7) (w:=0x1032020d8218e02) (by decide +kernel))
private theorem s105277x0_1 : Sum (candidate 105277) 1 127 (-364) := checked (by decide +kernel)
private theorem p105277x0_1 : Sum (page 105277) 0 32 8746 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105277x1_2 : Sum (page 105277) 32 32 (-7026) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105277x2_3 : Sum (page 105277) 64 9 4360 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105277x1_3 : Sum (page 105277) 32 41 (-2666) := join (a:=32) (n:=32) (m:=9) (z:=(-7026)) (w:=4360) p105277x1_2 p105277x2_3
private theorem p105277x0_3 : Sum (page 105277) 0 73 6080 := join (a:=0) (n:=32) (m:=41) (z:=8746) (w:=(-2666)) p105277x0_1 p105277x1_3
private theorem r105277 : Mixed 105277 105278 := rect_one (certify (K:=127) (blocks:=73) (s:=(-364)) (t:=6080) (by decide +kernel) s105277x0_1 p105277x0_3 (by decide +kernel))
private theorem g105277 : Mixed 105278 105319 := from_sparse (skip_interval (n:=41) (w:=0x2098100602068806a02048103e02028200602998103a02018400a02238101202698200e0201810fe02059000602) (by decide +kernel))
private theorem s105319x0_1 : Sum (candidate 105319) 1 127 (-439) := checked (by decide +kernel)
private theorem p105319x0_1 : Sum (page 105319) 0 32 8782 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105319x1_2 : Sum (page 105319) 32 32 (-6991) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105319x2_3 : Sum (page 105319) 64 9 4364 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105319x1_3 : Sum (page 105319) 32 41 (-2627) := join (a:=32) (n:=32) (m:=9) (z:=(-6991)) (w:=4364) p105319x1_2 p105319x2_3
private theorem p105319x0_3 : Sum (page 105319) 0 73 6155 := join (a:=0) (n:=32) (m:=41) (z:=8782) (w:=(-2627)) p105319x0_1 p105319x1_3
private theorem r105319 : Mixed 105319 105320 := rect_one (certify (K:=127) (blocks:=73) (s:=(-439)) (t:=6155) (by decide +kernel) s105319x0_1 p105319x0_3 (by decide +kernel))
private theorem g105319 : Mixed 105320 105323 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s105323x0_1 : Sum (candidate 105323) 1 127 (-422) := checked (by decide +kernel)
private theorem p105323x0_1 : Sum (page 105323) 0 32 8772 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105323x1_2 : Sum (page 105323) 32 32 (-6998) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105323x2_3 : Sum (page 105323) 64 9 4364 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105323x1_3 : Sum (page 105323) 32 41 (-2634) := join (a:=32) (n:=32) (m:=9) (z:=(-6998)) (w:=4364) p105323x1_2 p105323x2_3
private theorem p105323x0_3 : Sum (page 105323) 0 73 6138 := join (a:=0) (n:=32) (m:=41) (z:=8772) (w:=(-2634)) p105323x0_1 p105323x1_3
private theorem r105323 : Mixed 105323 105324 := rect_one (certify (K:=127) (blocks:=73) (s:=(-422)) (t:=6138) (by decide +kernel) s105323x0_1 p105323x0_3 (by decide +kernel))
private theorem g105323 : Mixed 105324 105331 := from_sparse (skip_interval (n:=7) (w:=0x80e100d8083204) (by decide +kernel))
private theorem s105331x0_1 : Sum (candidate 105331) 1 127 (-387) := checked (by decide +kernel)
private theorem p105331x0_1 : Sum (page 105331) 0 32 8781 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105331x1_2 : Sum (page 105331) 32 32 (-7032) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105331x2_3 : Sum (page 105331) 64 9 4354 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105331x1_3 : Sum (page 105331) 32 41 (-2678) := join (a:=32) (n:=32) (m:=9) (z:=(-7032)) (w:=4354) p105331x1_2 p105331x2_3
private theorem p105331x0_3 : Sum (page 105331) 0 73 6103 := join (a:=0) (n:=32) (m:=41) (z:=8781) (w:=(-2678)) p105331x0_1 p105331x1_3
private theorem r105331 : Mixed 105331 105332 := rect_one (certify (K:=127) (blocks:=73) (s:=(-387)) (t:=6103) (by decide +kernel) s105331x0_1 p105331x0_3 (by decide +kernel))
private theorem g105331 : Mixed 105332 105337 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s105337x0_1 : Sum (candidate 105337) 1 126 (-437) := checked (by decide +kernel)
private theorem p105337x0_1 : Sum (page 105337) 0 32 8764 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105337x1_2 : Sum (page 105337) 32 32 (-7014) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105337x2_3 : Sum (page 105337) 64 9 4358 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105337x1_3 : Sum (page 105337) 32 41 (-2656) := join (a:=32) (n:=32) (m:=9) (z:=(-7014)) (w:=4358) p105337x1_2 p105337x2_3
private theorem p105337x0_3 : Sum (page 105337) 0 73 6108 := join (a:=0) (n:=32) (m:=41) (z:=8764) (w:=(-2656)) p105337x0_1 p105337x1_3
private theorem r105337 : Mixed 105337 105338 := rect_one (certify (K:=126) (blocks:=73) (s:=(-437)) (t:=6108) (by decide +kernel) s105337x0_1 p105337x0_3 (by decide +kernel))
private theorem g105337 : Mixed 105338 105341 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s105341x0_1 : Sum (candidate 105341) 1 126 (-450) := checked (by decide +kernel)
private theorem p105341x0_1 : Sum (page 105341) 0 32 8771 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105341x1_2 : Sum (page 105341) 32 32 (-7012) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105341x2_3 : Sum (page 105341) 64 9 4362 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105341x1_3 : Sum (page 105341) 32 41 (-2650) := join (a:=32) (n:=32) (m:=9) (z:=(-7012)) (w:=4362) p105341x1_2 p105341x2_3
private theorem p105341x0_3 : Sum (page 105341) 0 73 6121 := join (a:=0) (n:=32) (m:=41) (z:=8771) (w:=(-2650)) p105341x0_1 p105341x1_3
private theorem r105341 : Mixed 105341 105342 := rect_one (certify (K:=126) (blocks:=73) (s:=(-450)) (t:=6121) (by decide +kernel) s105341x0_1 p105341x0_3 (by decide +kernel))
private theorem g105341 : Mixed 105342 105359 := from_sparse (skip_interval (n:=17) (w:=0x2018100a0244820060208810160204a000e02) (by decide +kernel))
private theorem s105359x0_1 : Sum (candidate 105359) 1 126 (-418) := checked (by decide +kernel)
private theorem p105359x0_1 : Sum (page 105359) 0 32 8747 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105359x1_2 : Sum (page 105359) 32 32 (-7033) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105359x2_3 : Sum (page 105359) 64 9 4375 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105359x1_3 : Sum (page 105359) 32 41 (-2658) := join (a:=32) (n:=32) (m:=9) (z:=(-7033)) (w:=4375) p105359x1_2 p105359x2_3
private theorem p105359x0_3 : Sum (page 105359) 0 73 6089 := join (a:=0) (n:=32) (m:=41) (z:=8747) (w:=(-2658)) p105359x0_1 p105359x1_3
private theorem r105359 : Mixed 105359 105360 := rect_one (certify (K:=126) (blocks:=73) (s:=(-418)) (t:=6089) (by decide +kernel) s105359x0_1 p105359x0_3 (by decide +kernel))
private theorem g105359 : Mixed 105360 105361 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s105361x0_1 : Sum (candidate 105361) 1 126 (-422) := checked (by decide +kernel)
private theorem p105361x0_1 : Sum (page 105361) 0 32 8738 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105361x1_2 : Sum (page 105361) 32 32 (-7015) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105361x2_3 : Sum (page 105361) 64 9 4370 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105361x1_3 : Sum (page 105361) 32 41 (-2645) := join (a:=32) (n:=32) (m:=9) (z:=(-7015)) (w:=4370) p105361x1_2 p105361x2_3
private theorem p105361x0_3 : Sum (page 105361) 0 73 6093 := join (a:=0) (n:=32) (m:=41) (z:=8738) (w:=(-2645)) p105361x0_1 p105361x1_3
private theorem r105361 : Mixed 105361 105362 := rect_one (certify (K:=126) (blocks:=73) (s:=(-422)) (t:=6093) (by decide +kernel) s105361x0_1 p105361x0_3 (by decide +kernel))
private theorem g105361 : Mixed 105362 105367 := from_sparse (skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel))
private theorem s105367x0_1 : Sum (candidate 105367) 1 126 (-425) := checked (by decide +kernel)
private theorem p105367x0_1 : Sum (page 105367) 0 32 8752 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105367x1_2 : Sum (page 105367) 32 32 (-7029) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105367x2_3 : Sum (page 105367) 64 9 4373 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105367x1_3 : Sum (page 105367) 32 41 (-2656) := join (a:=32) (n:=32) (m:=9) (z:=(-7029)) (w:=4373) p105367x1_2 p105367x2_3
private theorem p105367x0_3 : Sum (page 105367) 0 73 6096 := join (a:=0) (n:=32) (m:=41) (z:=8752) (w:=(-2656)) p105367x0_1 p105367x1_3
private theorem r105367 : Mixed 105367 105368 := rect_one (certify (K:=126) (blocks:=73) (s:=(-425)) (t:=6096) (by decide +kernel) s105367x0_1 p105367x0_3 (by decide +kernel))
private theorem g105367 : Mixed 105368 105373 := from_sparse (skip_interval (n:=5) (w:=0x4038080608) (by decide +kernel))
private theorem s105373x0_1 : Sum (candidate 105373) 1 126 (-436) := checked (by decide +kernel)
private theorem p105373x0_1 : Sum (page 105373) 0 32 8759 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105373x1_2 : Sum (page 105373) 32 32 (-7028) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105373x2_3 : Sum (page 105373) 64 9 4376 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105373x1_3 : Sum (page 105373) 32 41 (-2652) := join (a:=32) (n:=32) (m:=9) (z:=(-7028)) (w:=4376) p105373x1_2 p105373x2_3
private theorem p105373x0_3 : Sum (page 105373) 0 73 6107 := join (a:=0) (n:=32) (m:=41) (z:=8759) (w:=(-2652)) p105373x0_1 p105373x1_3
private theorem r105373 : Mixed 105373 105374 := rect_one (certify (K:=126) (blocks:=73) (s:=(-436)) (t:=6107) (by decide +kernel) s105373x0_1 p105373x0_3 (by decide +kernel))
private theorem g105373 : Mixed 105374 105379 := from_sparse (skip_interval (n:=5) (w:=0x2538800602) (by decide +kernel))
private theorem s105379x0_1 : Sum (candidate 105379) 1 126 (-422) := checked (by decide +kernel)
private theorem p105379x0_1 : Sum (page 105379) 0 32 8750 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105379x1_2 : Sum (page 105379) 32 32 (-7038) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105379x2_3 : Sum (page 105379) 64 9 4381 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105379x1_3 : Sum (page 105379) 32 41 (-2657) := join (a:=32) (n:=32) (m:=9) (z:=(-7038)) (w:=4381) p105379x1_2 p105379x2_3
private theorem p105379x0_3 : Sum (page 105379) 0 73 6093 := join (a:=0) (n:=32) (m:=41) (z:=8750) (w:=(-2657)) p105379x0_1 p105379x1_3
private theorem r105379 : Mixed 105379 105380 := rect_one (certify (K:=126) (blocks:=73) (s:=(-422)) (t:=6093) (by decide +kernel) s105379x0_1 p105379x0_3 (by decide +kernel))
private theorem g105379 : Mixed 105380 105389 := from_sparse (skip_interval (n:=9) (w:=0x4018080a0808808a204) (by decide +kernel))
private theorem s105389x0_1 : Sum (candidate 105389) 1 126 (-414) := checked (by decide +kernel)
private theorem p105389x0_1 : Sum (page 105389) 0 32 8762 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105389x1_2 : Sum (page 105389) 32 32 (-7058) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105389x2_3 : Sum (page 105389) 64 9 4381 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105389x1_3 : Sum (page 105389) 32 41 (-2677) := join (a:=32) (n:=32) (m:=9) (z:=(-7058)) (w:=4381) p105389x1_2 p105389x2_3
private theorem p105389x0_3 : Sum (page 105389) 0 73 6085 := join (a:=0) (n:=32) (m:=41) (z:=8762) (w:=(-2677)) p105389x0_1 p105389x1_3
private theorem r105389 : Mixed 105389 105390 := rect_one (certify (K:=126) (blocks:=73) (s:=(-414)) (t:=6085) (by decide +kernel) s105389x0_1 p105389x0_3 (by decide +kernel))
private theorem g105389 : Mixed 105390 105397 := from_sparse (skip_interval (n:=7) (w:=0x100a0201840f202) (by decide +kernel))
private theorem s105397x0_1 : Sum (candidate 105397) 1 126 (-399) := checked (by decide +kernel)
private theorem p105397x0_1 : Sum (page 105397) 0 32 8739 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105397x1_2 : Sum (page 105397) 32 32 (-7057) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105397x2_3 : Sum (page 105397) 64 9 4388 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105397x1_3 : Sum (page 105397) 32 41 (-2669) := join (a:=32) (n:=32) (m:=9) (z:=(-7057)) (w:=4388) p105397x1_2 p105397x2_3
private theorem p105397x0_3 : Sum (page 105397) 0 73 6070 := join (a:=0) (n:=32) (m:=41) (z:=8739) (w:=(-2669)) p105397x0_1 p105397x1_3
private theorem r105397 : Mixed 105397 105398 := rect_one (certify (K:=126) (blocks:=73) (s:=(-399)) (t:=6070) (by decide +kernel) s105397x0_1 p105397x0_3 (by decide +kernel))
private theorem g105397 : Mixed 105398 105401 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s105401x0_1 : Sum (candidate 105401) 1 126 (-388) := checked (by decide +kernel)
private theorem p105401x0_1 : Sum (page 105401) 0 32 8733 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105401x1_2 : Sum (page 105401) 32 32 (-7057) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105401x2_3 : Sum (page 105401) 64 9 4383 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105401x1_3 : Sum (page 105401) 32 41 (-2674) := join (a:=32) (n:=32) (m:=9) (z:=(-7057)) (w:=4383) p105401x1_2 p105401x2_3
private theorem p105401x0_3 : Sum (page 105401) 0 73 6059 := join (a:=0) (n:=32) (m:=41) (z:=8733) (w:=(-2674)) p105401x0_1 p105401x1_3
private theorem r105401 : Mixed 105401 105402 := rect_one (certify (K:=126) (blocks:=73) (s:=(-388)) (t:=6059) (by decide +kernel) s105401x0_1 p105401x0_3 (by decide +kernel))
private theorem g105401 : Mixed 105402 105407 := from_sparse (skip_interval (n:=5) (w:=0x201810da02) (by decide +kernel))
private theorem s105407x0_1 : Sum (candidate 105407) 1 126 (-380) := checked (by decide +kernel)
private theorem p105407x0_1 : Sum (page 105407) 0 32 8726 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105407x1_2 : Sum (page 105407) 32 32 (-7066) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105407x2_3 : Sum (page 105407) 64 9 4391 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105407x1_3 : Sum (page 105407) 32 41 (-2675) := join (a:=32) (n:=32) (m:=9) (z:=(-7066)) (w:=4391) p105407x1_2 p105407x2_3
private theorem p105407x0_3 : Sum (page 105407) 0 73 6051 := join (a:=0) (n:=32) (m:=41) (z:=8726) (w:=(-2675)) p105407x0_1 p105407x1_3
private theorem r105407 : Mixed 105407 105408 := rect_one (certify (K:=126) (blocks:=73) (s:=(-380)) (t:=6051) (by decide +kernel) s105407x0_1 p105407x0_3 (by decide +kernel))
private theorem g105407 : Mixed 105408 105437 := from_sparse (skip_interval (n:=29) (w:=0x40d8087608098080604038083210018085e04878081208028080e04018082e40) (by decide +kernel))
private theorem s105437x0_1 : Sum (candidate 105437) 1 126 (-348) := checked (by decide +kernel)
private theorem p105437x0_1 : Sum (page 105437) 0 32 8644 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105437x1_2 : Sum (page 105437) 32 32 (-7027) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105437x2_3 : Sum (page 105437) 64 9 4402 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105437x1_3 : Sum (page 105437) 32 41 (-2625) := join (a:=32) (n:=32) (m:=9) (z:=(-7027)) (w:=4402) p105437x1_2 p105437x2_3
private theorem p105437x0_3 : Sum (page 105437) 0 73 6019 := join (a:=0) (n:=32) (m:=41) (z:=8644) (w:=(-2625)) p105437x0_1 p105437x1_3
private theorem r105437 : Mixed 105437 105438 := rect_one (certify (K:=126) (blocks:=73) (s:=(-348)) (t:=6019) (by decide +kernel) s105437x0_1 p105437x0_3 (by decide +kernel))
private theorem g105437 : Mixed 105438 105449 := from_sparse (skip_interval (n:=11) (w:=0x200602028101a0201880c202) (by decide +kernel))
private theorem s105449x0_1 : Sum (candidate 105449) 1 126 (-354) := checked (by decide +kernel)
private theorem p105449x0_1 : Sum (page 105449) 0 32 8659 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105449x1_2 : Sum (page 105449) 32 32 (-7023) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105449x2_3 : Sum (page 105449) 64 9 4389 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105449x1_3 : Sum (page 105449) 32 41 (-2634) := join (a:=32) (n:=32) (m:=9) (z:=(-7023)) (w:=4389) p105449x1_2 p105449x2_3
private theorem p105449x0_3 : Sum (page 105449) 0 73 6025 := join (a:=0) (n:=32) (m:=41) (z:=8659) (w:=(-2634)) p105449x0_1 p105449x1_3
private theorem r105449 : Mixed 105449 105450 := rect_one (certify (K:=126) (blocks:=73) (s:=(-354)) (t:=6025) (by decide +kernel) s105449x0_1 p105449x0_3 (by decide +kernel))
private theorem g105449 : Mixed 105450 105467 := from_sparse (skip_interval (n:=17) (w:=0x2018220e02518100602058400a02048102202) (by decide +kernel))
private theorem s105467x0_1 : Sum (candidate 105467) 1 126 (-398) := checked (by decide +kernel)
private theorem p105467x0_1 : Sum (page 105467) 0 32 8709 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105467x1_2 : Sum (page 105467) 32 32 (-7042) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105467x2_3 : Sum (page 105467) 64 9 4402 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105467x1_3 : Sum (page 105467) 32 41 (-2640) := join (a:=32) (n:=32) (m:=9) (z:=(-7042)) (w:=4402) p105467x1_2 p105467x2_3
private theorem p105467x0_3 : Sum (page 105467) 0 73 6069 := join (a:=0) (n:=32) (m:=41) (z:=8709) (w:=(-2640)) p105467x0_1 p105467x1_3
private theorem r105467 : Mixed 105467 105468 := rect_one (certify (K:=126) (blocks:=73) (s:=(-398)) (t:=6069) (by decide +kernel) s105467x0_1 p105467x0_3 (by decide +kernel))
private theorem g105467 : Mixed 105468 105491 := from_sparse (skip_interval (n:=23) (w:=0x83610128080a040180a72080580806040c8083a67048080e04) (by decide +kernel))
private theorem s105491x0_1 : Sum (candidate 105491) 1 126 (-414) := checked (by decide +kernel)
private theorem p105491x0_1 : Sum (page 105491) 0 32 8684 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105491x1_2 : Sum (page 105491) 32 32 (-6994) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105491x2_3 : Sum (page 105491) 64 9 4395 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105491x1_3 : Sum (page 105491) 32 41 (-2599) := join (a:=32) (n:=32) (m:=9) (z:=(-6994)) (w:=4395) p105491x1_2 p105491x2_3
private theorem p105491x0_3 : Sum (page 105491) 0 73 6085 := join (a:=0) (n:=32) (m:=41) (z:=8684) (w:=(-2599)) p105491x0_1 p105491x1_3
private theorem r105491 : Mixed 105491 105492 := rect_one (certify (K:=126) (blocks:=73) (s:=(-414)) (t:=6085) (by decide +kernel) s105491x0_1 p105491x0_3 (by decide +kernel))
private theorem g105491 : Mixed 105492 105499 := from_sparse (skip_interval (n:=7) (w:=0x86208018083e04) (by decide +kernel))
private theorem s105499x0_1 : Sum (candidate 105499) 1 126 (-434) := checked (by decide +kernel)
private theorem p105499x0_1 : Sum (page 105499) 0 32 8679 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105499x1_2 : Sum (page 105499) 32 32 (-6974) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105499x2_3 : Sum (page 105499) 64 9 4400 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105499x1_3 : Sum (page 105499) 32 41 (-2574) := join (a:=32) (n:=32) (m:=9) (z:=(-6974)) (w:=4400) p105499x1_2 p105499x2_3
private theorem p105499x0_3 : Sum (page 105499) 0 73 6105 := join (a:=0) (n:=32) (m:=41) (z:=8679) (w:=(-2574)) p105499x0_1 p105499x1_3
private theorem r105499 : Mixed 105499 105500 := rect_one (certify (K:=126) (blocks:=73) (s:=(-434)) (t:=6105) (by decide +kernel) s105499x0_1 p105499x0_3 (by decide +kernel))
private theorem g105499 : Mixed 105500 105503 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s105503x0_1 : Sum (candidate 105503) 1 126 (-440) := checked (by decide +kernel)
private theorem p105503x0_1 : Sum (page 105503) 0 32 8700 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105503x1_2 : Sum (page 105503) 32 32 (-6988) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105503x2_3 : Sum (page 105503) 64 9 4399 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105503x1_3 : Sum (page 105503) 32 41 (-2589) := join (a:=32) (n:=32) (m:=9) (z:=(-6988)) (w:=4399) p105503x1_2 p105503x2_3
private theorem p105503x0_3 : Sum (page 105503) 0 73 6111 := join (a:=0) (n:=32) (m:=41) (z:=8700) (w:=(-2589)) p105503x0_1 p105503x1_3
private theorem r105503 : Mixed 105503 105504 := rect_one (certify (K:=126) (blocks:=73) (s:=(-440)) (t:=6111) (by decide +kernel) s105503x0_1 p105503x0_3 (by decide +kernel))
private theorem g105503 : Mixed 105504 105509 := from_sparse (skip_interval (n:=5) (w:=0x4048080a20) (by decide +kernel))
private theorem s105509x0_1 : Sum (candidate 105509) 1 126 (-442) := checked (by decide +kernel)
private theorem p105509x0_1 : Sum (page 105509) 0 32 8699 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105509x1_2 : Sum (page 105509) 32 32 (-6987) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105509x2_3 : Sum (page 105509) 64 9 4401 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105509x1_3 : Sum (page 105509) 32 41 (-2586) := join (a:=32) (n:=32) (m:=9) (z:=(-6987)) (w:=4401) p105509x1_2 p105509x2_3
private theorem p105509x0_3 : Sum (page 105509) 0 73 6113 := join (a:=0) (n:=32) (m:=41) (z:=8699) (w:=(-2586)) p105509x0_1 p105509x1_3
private theorem r105509 : Mixed 105509 105510 := rect_one (certify (K:=126) (blocks:=73) (s:=(-442)) (t:=6113) (by decide +kernel) s105509x0_1 p105509x0_3 (by decide +kernel))
private theorem g105509 : Mixed 105510 105517 := from_sparse (skip_interval (n:=7) (w:=0x100a02018200e02) (by decide +kernel))
private theorem h0_1 : Mixed 104947 104948 := r104947
private theorem h1_2 : Mixed 104948 104953 := g104947
private theorem h2_3 : Mixed 104953 104954 := r104953
private theorem h1_3 : Mixed 104948 104954 := mixed_join (b:=104953) h1_2 h2_3
private theorem h0_3 : Mixed 104947 104954 := mixed_join (b:=104948) h0_1 h1_3
private theorem h3_4 : Mixed 104954 104959 := g104953
private theorem h4_5 : Mixed 104959 104960 := r104959
private theorem h5_6 : Mixed 104960 104971 := g104959
private theorem h4_6 : Mixed 104959 104971 := mixed_join (b:=104960) h4_5 h5_6
private theorem h3_6 : Mixed 104954 104971 := mixed_join (b:=104959) h3_4 h4_6
private theorem h0_6 : Mixed 104947 104971 := mixed_join (b:=104954) h0_3 h3_6
private theorem h6_7 : Mixed 104971 104972 := r104971
private theorem h7_8 : Mixed 104972 104987 := g104971
private theorem h8_9 : Mixed 104987 104988 := r104987
private theorem h7_9 : Mixed 104972 104988 := mixed_join (b:=104987) h7_8 h8_9
private theorem h6_9 : Mixed 104971 104988 := mixed_join (b:=104972) h6_7 h7_9
private theorem h9_10 : Mixed 104988 104999 := g104987
private theorem h10_11 : Mixed 104999 105000 := r104999
private theorem h11_12 : Mixed 105000 105019 := g104999
private theorem h10_12 : Mixed 104999 105019 := mixed_join (b:=105000) h10_11 h11_12
private theorem h9_12 : Mixed 104988 105019 := mixed_join (b:=104999) h9_10 h10_12
private theorem h6_12 : Mixed 104971 105019 := mixed_join (b:=104988) h6_9 h9_12
private theorem h0_12 : Mixed 104947 105019 := mixed_join (b:=104971) h0_6 h6_12
private theorem h12_13 : Mixed 105019 105020 := r105019
private theorem h13_14 : Mixed 105020 105023 := g105019
private theorem h14_15 : Mixed 105023 105024 := r105023
private theorem h13_15 : Mixed 105020 105024 := mixed_join (b:=105023) h13_14 h14_15
private theorem h12_15 : Mixed 105019 105024 := mixed_join (b:=105020) h12_13 h13_15
private theorem h15_16 : Mixed 105024 105031 := g105023
private theorem h16_17 : Mixed 105031 105032 := r105031
private theorem h17_18 : Mixed 105032 105037 := g105031
private theorem h16_18 : Mixed 105031 105037 := mixed_join (b:=105032) h16_17 h17_18
private theorem h15_18 : Mixed 105024 105037 := mixed_join (b:=105031) h15_16 h16_18
private theorem h12_18 : Mixed 105019 105037 := mixed_join (b:=105024) h12_15 h15_18
private theorem h18_19 : Mixed 105037 105038 := r105037
private theorem h19_20 : Mixed 105038 105071 := g105037
private theorem h20_21 : Mixed 105071 105072 := r105071
private theorem h19_21 : Mixed 105038 105072 := mixed_join (b:=105071) h19_20 h20_21
private theorem h18_21 : Mixed 105037 105072 := mixed_join (b:=105038) h18_19 h19_21
private theorem h21_22 : Mixed 105072 105097 := g105071
private theorem h22_23 : Mixed 105097 105098 := r105097
private theorem h23_24 : Mixed 105098 105107 := g105097
private theorem h22_24 : Mixed 105097 105107 := mixed_join (b:=105098) h22_23 h23_24
private theorem h21_24 : Mixed 105072 105107 := mixed_join (b:=105097) h21_22 h22_24
private theorem h18_24 : Mixed 105037 105107 := mixed_join (b:=105072) h18_21 h21_24
private theorem h12_24 : Mixed 105019 105107 := mixed_join (b:=105037) h12_18 h18_24
private theorem h0_24 : Mixed 104947 105107 := mixed_join (b:=105019) h0_12 h12_24
private theorem h24_25 : Mixed 105107 105108 := r105107
private theorem h25_26 : Mixed 105108 105137 := g105107
private theorem h26_27 : Mixed 105137 105138 := r105137
private theorem h25_27 : Mixed 105108 105138 := mixed_join (b:=105137) h25_26 h26_27
private theorem h24_27 : Mixed 105107 105138 := mixed_join (b:=105108) h24_25 h25_27
private theorem h27_28 : Mixed 105138 105143 := g105137
private theorem h28_29 : Mixed 105143 105144 := r105143
private theorem h29_30 : Mixed 105144 105167 := g105143
private theorem h28_30 : Mixed 105143 105167 := mixed_join (b:=105144) h28_29 h29_30
private theorem h27_30 : Mixed 105138 105167 := mixed_join (b:=105143) h27_28 h28_30
private theorem h24_30 : Mixed 105107 105167 := mixed_join (b:=105138) h24_27 h27_30
private theorem h30_31 : Mixed 105167 105168 := r105167
private theorem h31_32 : Mixed 105168 105173 := g105167
private theorem h32_33 : Mixed 105173 105174 := r105173
private theorem h31_33 : Mixed 105168 105174 := mixed_join (b:=105173) h31_32 h32_33
private theorem h30_33 : Mixed 105167 105174 := mixed_join (b:=105168) h30_31 h31_33
private theorem h33_34 : Mixed 105174 105199 := g105173
private theorem h34_35 : Mixed 105199 105200 := r105199
private theorem h35_36 : Mixed 105200 105211 := g105199
private theorem h34_36 : Mixed 105199 105211 := mixed_join (b:=105200) h34_35 h35_36
private theorem h33_36 : Mixed 105174 105211 := mixed_join (b:=105199) h33_34 h34_36
private theorem h30_36 : Mixed 105167 105211 := mixed_join (b:=105174) h30_33 h33_36
private theorem h24_36 : Mixed 105107 105211 := mixed_join (b:=105167) h24_30 h30_36
private theorem h36_37 : Mixed 105211 105212 := r105211
private theorem h37_38 : Mixed 105212 105227 := g105211
private theorem h38_39 : Mixed 105227 105228 := r105227
private theorem h37_39 : Mixed 105212 105228 := mixed_join (b:=105227) h37_38 h38_39
private theorem h36_39 : Mixed 105211 105228 := mixed_join (b:=105212) h36_37 h37_39
private theorem h39_40 : Mixed 105228 105229 := g105227
private theorem h40_41 : Mixed 105229 105230 := r105229
private theorem h41_42 : Mixed 105230 105239 := g105229
private theorem h40_42 : Mixed 105229 105239 := mixed_join (b:=105230) h40_41 h41_42
private theorem h39_42 : Mixed 105228 105239 := mixed_join (b:=105229) h39_40 h40_42
private theorem h36_42 : Mixed 105211 105239 := mixed_join (b:=105228) h36_39 h39_42
private theorem h42_43 : Mixed 105239 105240 := r105239
private theorem h43_44 : Mixed 105240 105251 := g105239
private theorem h44_45 : Mixed 105251 105252 := r105251
private theorem h43_45 : Mixed 105240 105252 := mixed_join (b:=105251) h43_44 h44_45
private theorem h42_45 : Mixed 105239 105252 := mixed_join (b:=105240) h42_43 h43_45
private theorem h45_46 : Mixed 105252 105253 := g105251
private theorem h46_47 : Mixed 105253 105254 := r105253
private theorem h47_48 : Mixed 105254 105263 := g105253
private theorem h46_48 : Mixed 105253 105263 := mixed_join (b:=105254) h46_47 h47_48
private theorem h45_48 : Mixed 105252 105263 := mixed_join (b:=105253) h45_46 h46_48
private theorem h42_48 : Mixed 105239 105263 := mixed_join (b:=105252) h42_45 h45_48
private theorem h36_48 : Mixed 105211 105263 := mixed_join (b:=105239) h36_42 h42_48
private theorem h24_48 : Mixed 105107 105263 := mixed_join (b:=105211) h24_36 h36_48
private theorem h0_48 : Mixed 104947 105263 := mixed_join (b:=105107) h0_24 h24_48
private theorem h48_49 : Mixed 105263 105264 := r105263
private theorem h49_50 : Mixed 105264 105269 := g105263
private theorem h50_51 : Mixed 105269 105270 := r105269
private theorem h49_51 : Mixed 105264 105270 := mixed_join (b:=105269) h49_50 h50_51
private theorem h48_51 : Mixed 105263 105270 := mixed_join (b:=105264) h48_49 h49_51
private theorem h51_52 : Mixed 105270 105277 := g105269
private theorem h52_53 : Mixed 105277 105278 := r105277
private theorem h53_54 : Mixed 105278 105319 := g105277
private theorem h52_54 : Mixed 105277 105319 := mixed_join (b:=105278) h52_53 h53_54
private theorem h51_54 : Mixed 105270 105319 := mixed_join (b:=105277) h51_52 h52_54
private theorem h48_54 : Mixed 105263 105319 := mixed_join (b:=105270) h48_51 h51_54
private theorem h54_55 : Mixed 105319 105320 := r105319
private theorem h55_56 : Mixed 105320 105323 := g105319
private theorem h56_57 : Mixed 105323 105324 := r105323
private theorem h55_57 : Mixed 105320 105324 := mixed_join (b:=105323) h55_56 h56_57
private theorem h54_57 : Mixed 105319 105324 := mixed_join (b:=105320) h54_55 h55_57
private theorem h57_58 : Mixed 105324 105331 := g105323
private theorem h58_59 : Mixed 105331 105332 := r105331
private theorem h59_60 : Mixed 105332 105337 := g105331
private theorem h58_60 : Mixed 105331 105337 := mixed_join (b:=105332) h58_59 h59_60
private theorem h57_60 : Mixed 105324 105337 := mixed_join (b:=105331) h57_58 h58_60
private theorem h54_60 : Mixed 105319 105337 := mixed_join (b:=105324) h54_57 h57_60
private theorem h48_60 : Mixed 105263 105337 := mixed_join (b:=105319) h48_54 h54_60
private theorem h60_61 : Mixed 105337 105338 := r105337
private theorem h61_62 : Mixed 105338 105341 := g105337
private theorem h62_63 : Mixed 105341 105342 := r105341
private theorem h61_63 : Mixed 105338 105342 := mixed_join (b:=105341) h61_62 h62_63
private theorem h60_63 : Mixed 105337 105342 := mixed_join (b:=105338) h60_61 h61_63
private theorem h63_64 : Mixed 105342 105359 := g105341
private theorem h64_65 : Mixed 105359 105360 := r105359
private theorem h65_66 : Mixed 105360 105361 := g105359
private theorem h64_66 : Mixed 105359 105361 := mixed_join (b:=105360) h64_65 h65_66
private theorem h63_66 : Mixed 105342 105361 := mixed_join (b:=105359) h63_64 h64_66
private theorem h60_66 : Mixed 105337 105361 := mixed_join (b:=105342) h60_63 h63_66
private theorem h66_67 : Mixed 105361 105362 := r105361
private theorem h67_68 : Mixed 105362 105367 := g105361
private theorem h68_69 : Mixed 105367 105368 := r105367
private theorem h67_69 : Mixed 105362 105368 := mixed_join (b:=105367) h67_68 h68_69
private theorem h66_69 : Mixed 105361 105368 := mixed_join (b:=105362) h66_67 h67_69
private theorem h69_70 : Mixed 105368 105373 := g105367
private theorem h70_71 : Mixed 105373 105374 := r105373
private theorem h71_72 : Mixed 105374 105379 := g105373
private theorem h70_72 : Mixed 105373 105379 := mixed_join (b:=105374) h70_71 h71_72
private theorem h69_72 : Mixed 105368 105379 := mixed_join (b:=105373) h69_70 h70_72
private theorem h66_72 : Mixed 105361 105379 := mixed_join (b:=105368) h66_69 h69_72
private theorem h60_72 : Mixed 105337 105379 := mixed_join (b:=105361) h60_66 h66_72
private theorem h48_72 : Mixed 105263 105379 := mixed_join (b:=105337) h48_60 h60_72
private theorem h72_73 : Mixed 105379 105380 := r105379
private theorem h73_74 : Mixed 105380 105389 := g105379
private theorem h74_75 : Mixed 105389 105390 := r105389
private theorem h73_75 : Mixed 105380 105390 := mixed_join (b:=105389) h73_74 h74_75
private theorem h72_75 : Mixed 105379 105390 := mixed_join (b:=105380) h72_73 h73_75
private theorem h75_76 : Mixed 105390 105397 := g105389
private theorem h76_77 : Mixed 105397 105398 := r105397
private theorem h77_78 : Mixed 105398 105401 := g105397
private theorem h76_78 : Mixed 105397 105401 := mixed_join (b:=105398) h76_77 h77_78
private theorem h75_78 : Mixed 105390 105401 := mixed_join (b:=105397) h75_76 h76_78
private theorem h72_78 : Mixed 105379 105401 := mixed_join (b:=105390) h72_75 h75_78
private theorem h78_79 : Mixed 105401 105402 := r105401
private theorem h79_80 : Mixed 105402 105407 := g105401
private theorem h80_81 : Mixed 105407 105408 := r105407
private theorem h79_81 : Mixed 105402 105408 := mixed_join (b:=105407) h79_80 h80_81
private theorem h78_81 : Mixed 105401 105408 := mixed_join (b:=105402) h78_79 h79_81
private theorem h81_82 : Mixed 105408 105437 := g105407
private theorem h82_83 : Mixed 105437 105438 := r105437
private theorem h83_84 : Mixed 105438 105449 := g105437
private theorem h82_84 : Mixed 105437 105449 := mixed_join (b:=105438) h82_83 h83_84
private theorem h81_84 : Mixed 105408 105449 := mixed_join (b:=105437) h81_82 h82_84
private theorem h78_84 : Mixed 105401 105449 := mixed_join (b:=105408) h78_81 h81_84
private theorem h72_84 : Mixed 105379 105449 := mixed_join (b:=105401) h72_78 h78_84
private theorem h84_85 : Mixed 105449 105450 := r105449
private theorem h85_86 : Mixed 105450 105467 := g105449
private theorem h86_87 : Mixed 105467 105468 := r105467
private theorem h85_87 : Mixed 105450 105468 := mixed_join (b:=105467) h85_86 h86_87
private theorem h84_87 : Mixed 105449 105468 := mixed_join (b:=105450) h84_85 h85_87
private theorem h87_88 : Mixed 105468 105491 := g105467
private theorem h88_89 : Mixed 105491 105492 := r105491
private theorem h89_90 : Mixed 105492 105499 := g105491
private theorem h88_90 : Mixed 105491 105499 := mixed_join (b:=105492) h88_89 h89_90
private theorem h87_90 : Mixed 105468 105499 := mixed_join (b:=105491) h87_88 h88_90
private theorem h84_90 : Mixed 105449 105499 := mixed_join (b:=105468) h84_87 h87_90
private theorem h90_91 : Mixed 105499 105500 := r105499
private theorem h91_92 : Mixed 105500 105503 := g105499
private theorem h92_93 : Mixed 105503 105504 := r105503
private theorem h91_93 : Mixed 105500 105504 := mixed_join (b:=105503) h91_92 h92_93
private theorem h90_93 : Mixed 105499 105504 := mixed_join (b:=105500) h90_91 h91_93
private theorem h93_94 : Mixed 105504 105509 := g105503
private theorem h94_95 : Mixed 105509 105510 := r105509
private theorem h95_96 : Mixed 105510 105517 := g105509
private theorem h94_96 : Mixed 105509 105517 := mixed_join (b:=105510) h94_95 h95_96
private theorem h93_96 : Mixed 105504 105517 := mixed_join (b:=105509) h93_94 h94_96
private theorem h90_96 : Mixed 105499 105517 := mixed_join (b:=105504) h90_93 h93_96
private theorem h84_96 : Mixed 105449 105517 := mixed_join (b:=105499) h84_90 h90_96
private theorem h72_96 : Mixed 105379 105517 := mixed_join (b:=105449) h72_84 h84_96
private theorem h48_96 : Mixed 105263 105517 := mixed_join (b:=105379) h48_72 h72_96
private theorem h0_96 : Mixed 104947 105517 := mixed_join (b:=105263) h0_48 h48_96
public theorem rows : Mixed 104947 105517 := h0_96
end ButheNumeric.Rect.RectGroup211
