module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup142
private theorem s67489x0_1 : Sum (candidate 67489) 1 159 (-799) := checked (by decide +kernel)
private theorem p67489x0_1 : Sum (page 67489) 0 32 13647 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67489x1_2 : Sum (page 67489) 32 32 (-11025) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67489x2_3 : Sum (page 67489) 64 27 (-10090) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67489x1_3 : Sum (page 67489) 32 59 (-21115) := join (a:=32) (n:=32) (m:=27) (z:=(-11025)) (w:=(-10090)) p67489x1_2 p67489x2_3
private theorem p67489x0_3 : Sum (page 67489) 0 91 (-7468) := join (a:=0) (n:=32) (m:=59) (z:=13647) (w:=(-21115)) p67489x0_1 p67489x1_3
private theorem r67489 : Mixed 67489 67490 := rect_one (certify (K:=159) (blocks:=91) (s:=(-799)) (t:=(-7468)) (by decide +kernel) s67489x0_1 p67489x0_3 (by decide +kernel))
private theorem g67489 : Mixed 67490 67493 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s67493x0_1 : Sum (candidate 67493) 1 159 (-808) := checked (by decide +kernel)
private theorem p67493x0_1 : Sum (page 67493) 0 32 13633 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67493x1_2 : Sum (page 67493) 32 32 (-11005) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67493x2_3 : Sum (page 67493) 64 27 (-10087) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67493x1_3 : Sum (page 67493) 32 59 (-21092) := join (a:=32) (n:=32) (m:=27) (z:=(-11005)) (w:=(-10087)) p67493x1_2 p67493x2_3
private theorem p67493x0_3 : Sum (page 67493) 0 91 (-7459) := join (a:=0) (n:=32) (m:=59) (z:=13633) (w:=(-21092)) p67493x0_1 p67493x1_3
private theorem r67493 : Mixed 67493 67494 := rect_one (certify (K:=159) (blocks:=91) (s:=(-808)) (t:=(-7459)) (by decide +kernel) s67493x0_1 p67493x0_3 (by decide +kernel))
private theorem g67493 : Mixed 67494 67499 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s67499x0_1 : Sum (candidate 67499) 1 158 (-766) := checked (by decide +kernel)
private theorem p67499x0_1 : Sum (page 67499) 0 32 13633 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67499x1_2 : Sum (page 67499) 32 32 (-10987) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67499x2_3 : Sum (page 67499) 64 27 (-10095) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67499x1_3 : Sum (page 67499) 32 59 (-21082) := join (a:=32) (n:=32) (m:=27) (z:=(-10987)) (w:=(-10095)) p67499x1_2 p67499x2_3
private theorem p67499x0_3 : Sum (page 67499) 0 91 (-7449) := join (a:=0) (n:=32) (m:=59) (z:=13633) (w:=(-21082)) p67499x0_1 p67499x1_3
private theorem r67499 : Mixed 67499 67500 := rect_one (certify (K:=158) (blocks:=91) (s:=(-766)) (t:=(-7449)) (by decide +kernel) s67499x0_1 p67499x0_3 (by decide +kernel))
private theorem g67499 : Mixed 67500 67511 := from_sparse (skip_interval (n:=11) (w:=0x81204058080a10018080e04) (by decide +kernel))
private theorem s67511x0_1 : Sum (candidate 67511) 1 158 (-741) := checked (by decide +kernel)
private theorem p67511x0_1 : Sum (page 67511) 0 32 13617 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67511x1_2 : Sum (page 67511) 32 32 (-10973) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67511x2_3 : Sum (page 67511) 64 27 (-10118) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67511x1_3 : Sum (page 67511) 32 59 (-21091) := join (a:=32) (n:=32) (m:=27) (z:=(-10973)) (w:=(-10118)) p67511x1_2 p67511x2_3
private theorem p67511x0_3 : Sum (page 67511) 0 91 (-7474) := join (a:=0) (n:=32) (m:=59) (z:=13617) (w:=(-21091)) p67511x0_1 p67511x1_3
private theorem r67511 : Mixed 67511 67512 := rect_one (certify (K:=158) (blocks:=91) (s:=(-741)) (t:=(-7474)) (by decide +kernel) s67511x0_1 p67511x0_3 (by decide +kernel))
private theorem g67511 : Mixed 67512 67523 := from_sparse (skip_interval (n:=11) (w:=0x806407d808d604018096a08) (by decide +kernel))
private theorem s67523x0_1 : Sum (candidate 67523) 1 158 (-732) := checked (by decide +kernel)
private theorem p67523x0_1 : Sum (page 67523) 0 32 13624 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67523x1_2 : Sum (page 67523) 32 32 (-10992) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67523x2_3 : Sum (page 67523) 64 27 (-10115) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67523x1_3 : Sum (page 67523) 32 59 (-21107) := join (a:=32) (n:=32) (m:=27) (z:=(-10992)) (w:=(-10115)) p67523x1_2 p67523x2_3
private theorem p67523x0_3 : Sum (page 67523) 0 91 (-7483) := join (a:=0) (n:=32) (m:=59) (z:=13624) (w:=(-21107)) p67523x0_1 p67523x1_3
private theorem r67523 : Mixed 67523 67524 := rect_one (certify (K:=158) (blocks:=91) (s:=(-732)) (t:=(-7483)) (by decide +kernel) s67523x0_1 p67523x0_3 (by decide +kernel))
private theorem g67523 : Mixed 67524 67531 := from_sparse (skip_interval (n:=7) (w:=0x80e080d8083204) (by decide +kernel))
private theorem s67531x0_1 : Sum (candidate 67531) 1 158 (-811) := checked (by decide +kernel)
private theorem p67531x0_1 : Sum (page 67531) 0 32 13668 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67531x1_2 : Sum (page 67531) 32 32 (-10962) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67531x2_3 : Sum (page 67531) 64 27 (-10110) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67531x1_3 : Sum (page 67531) 32 59 (-21072) := join (a:=32) (n:=32) (m:=27) (z:=(-10962)) (w:=(-10110)) p67531x1_2 p67531x2_3
private theorem p67531x0_3 : Sum (page 67531) 0 91 (-7404) := join (a:=0) (n:=32) (m:=59) (z:=13668) (w:=(-21072)) p67531x0_1 p67531x1_3
private theorem r67531 : Mixed 67531 67532 := rect_one (certify (K:=158) (blocks:=91) (s:=(-811)) (t:=(-7404)) (by decide +kernel) s67531x0_1 p67531x0_3 (by decide +kernel))
private theorem g67531 : Mixed 67532 67537 := from_sparse (skip_interval (n:=5) (w:=0x10028080604) (by decide +kernel))
private theorem s67537x0_1 : Sum (candidate 67537) 1 158 (-815) := checked (by decide +kernel)
private theorem p67537x0_1 : Sum (page 67537) 0 32 13662 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67537x1_2 : Sum (page 67537) 32 32 (-10969) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67537x2_3 : Sum (page 67537) 64 27 (-10093) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67537x1_3 : Sum (page 67537) 32 59 (-21062) := join (a:=32) (n:=32) (m:=27) (z:=(-10969)) (w:=(-10093)) p67537x1_2 p67537x2_3
private theorem p67537x0_3 : Sum (page 67537) 0 91 (-7400) := join (a:=0) (n:=32) (m:=59) (z:=13662) (w:=(-21062)) p67537x0_1 p67537x1_3
private theorem r67537 : Mixed 67537 67538 := rect_one (certify (K:=158) (blocks:=91) (s:=(-815)) (t:=(-7400)) (by decide +kernel) s67537x0_1 p67537x0_3 (by decide +kernel))
private theorem g67537 : Mixed 67538 67547 := from_sparse (skip_interval (n:=9) (w:=0x2048200e02088100602) (by decide +kernel))
private theorem s67547x0_1 : Sum (candidate 67547) 1 158 (-724) := checked (by decide +kernel)
private theorem p67547x0_1 : Sum (page 67547) 0 32 13672 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67547x1_2 : Sum (page 67547) 32 32 (-11047) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67547x2_3 : Sum (page 67547) 64 27 (-10116) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67547x1_3 : Sum (page 67547) 32 59 (-21163) := join (a:=32) (n:=32) (m:=27) (z:=(-11047)) (w:=(-10116)) p67547x1_2 p67547x2_3
private theorem p67547x0_3 : Sum (page 67547) 0 91 (-7491) := join (a:=0) (n:=32) (m:=59) (z:=13672) (w:=(-21163)) p67547x0_1 p67547x1_3
private theorem r67547 : Mixed 67547 67548 := rect_one (certify (K:=158) (blocks:=91) (s:=(-724)) (t:=(-7491)) (by decide +kernel) s67547x0_1 p67547x0_3 (by decide +kernel))
private theorem g67547 : Mixed 67548 67559 := from_sparse (skip_interval (n:=11) (w:=0x80604028085620018083e04) (by decide +kernel))
private theorem s67559x0_1 : Sum (candidate 67559) 1 158 (-708) := checked (by decide +kernel)
private theorem p67559x0_1 : Sum (page 67559) 0 32 13647 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67559x1_2 : Sum (page 67559) 32 32 (-11044) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67559x2_3 : Sum (page 67559) 64 27 (-10110) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67559x1_3 : Sum (page 67559) 32 59 (-21154) := join (a:=32) (n:=32) (m:=27) (z:=(-11044)) (w:=(-10110)) p67559x1_2 p67559x2_3
private theorem p67559x0_3 : Sum (page 67559) 0 91 (-7507) := join (a:=0) (n:=32) (m:=59) (z:=13647) (w:=(-21154)) p67559x0_1 p67559x1_3
private theorem r67559 : Mixed 67559 67560 := rect_one (certify (K:=158) (blocks:=91) (s:=(-708)) (t:=(-7507)) (by decide +kernel) s67559x0_1 p67559x0_3 (by decide +kernel))
private theorem g67559 : Mixed 67560 67567 := from_sparse (skip_interval (n:=7) (w:=0x80a04048081a08) (by decide +kernel))
private theorem s67567x0_1 : Sum (candidate 67567) 1 158 (-721) := checked (by decide +kernel)
private theorem p67567x0_1 : Sum (page 67567) 0 32 13599 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67567x1_2 : Sum (page 67567) 32 32 (-10980) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67567x2_3 : Sum (page 67567) 64 27 (-10113) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67567x1_3 : Sum (page 67567) 32 59 (-21093) := join (a:=32) (n:=32) (m:=27) (z:=(-10980)) (w:=(-10113)) p67567x1_2 p67567x2_3
private theorem p67567x0_3 : Sum (page 67567) 0 91 (-7494) := join (a:=0) (n:=32) (m:=59) (z:=13599) (w:=(-21093)) p67567x0_1 p67567x1_3
private theorem r67567 : Mixed 67567 67568 := rect_one (certify (K:=158) (blocks:=91) (s:=(-721)) (t:=(-7494)) (by decide +kernel) s67567x0_1 p67567x0_3 (by decide +kernel))
private theorem g67567 : Mixed 67568 67577 := from_sparse (skip_interval (n:=9) (w:=0x8018081604628080610) (by decide +kernel))
private theorem s67577x0_1 : Sum (candidate 67577) 1 158 (-717) := checked (by decide +kernel)
private theorem p67577x0_1 : Sum (page 67577) 0 32 13571 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67577x1_2 : Sum (page 67577) 32 32 (-10954) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67577x2_3 : Sum (page 67577) 64 27 (-10115) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67577x1_3 : Sum (page 67577) 32 59 (-21069) := join (a:=32) (n:=32) (m:=27) (z:=(-10954)) (w:=(-10115)) p67577x1_2 p67577x2_3
private theorem p67577x0_3 : Sum (page 67577) 0 91 (-7498) := join (a:=0) (n:=32) (m:=59) (z:=13571) (w:=(-21069)) p67577x0_1 p67577x1_3
private theorem r67577 : Mixed 67577 67578 := rect_one (certify (K:=158) (blocks:=91) (s:=(-717)) (t:=(-7498)) (by decide +kernel) s67577x0_1 p67577x0_3 (by decide +kernel))
private theorem g67577 : Mixed 67578 67579 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s67579x0_1 : Sum (candidate 67579) 1 158 (-697) := checked (by decide +kernel)
private theorem p67579x0_1 : Sum (page 67579) 0 32 13539 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67579x1_2 : Sum (page 67579) 32 32 (-10942) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67579x2_3 : Sum (page 67579) 64 27 (-10115) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67579x1_3 : Sum (page 67579) 32 59 (-21057) := join (a:=32) (n:=32) (m:=27) (z:=(-10942)) (w:=(-10115)) p67579x1_2 p67579x2_3
private theorem p67579x0_3 : Sum (page 67579) 0 91 (-7518) := join (a:=0) (n:=32) (m:=59) (z:=13539) (w:=(-21057)) p67579x0_1 p67579x1_3
private theorem r67579 : Mixed 67579 67580 := rect_one (certify (K:=158) (blocks:=91) (s:=(-697)) (t:=(-7518)) (by decide +kernel) s67579x0_1 p67579x0_3 (by decide +kernel))
private theorem g67579 : Mixed 67580 67589 := from_sparse (skip_interval (n:=9) (w:=0x4018080a21098083604) (by decide +kernel))
private theorem s67589x0_1 : Sum (candidate 67589) 1 158 (-730) := checked (by decide +kernel)
private theorem p67589x0_1 : Sum (page 67589) 0 32 13516 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67589x1_2 : Sum (page 67589) 32 32 (-10914) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67589x2_3 : Sum (page 67589) 64 27 (-10087) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67589x1_3 : Sum (page 67589) 32 59 (-21001) := join (a:=32) (n:=32) (m:=27) (z:=(-10914)) (w:=(-10087)) p67589x1_2 p67589x2_3
private theorem p67589x0_3 : Sum (page 67589) 0 91 (-7485) := join (a:=0) (n:=32) (m:=59) (z:=13516) (w:=(-21001)) p67589x0_1 p67589x1_3
private theorem r67589 : Mixed 67589 67590 := rect_one (certify (K:=158) (blocks:=91) (s:=(-730)) (t:=(-7485)) (by decide +kernel) s67589x0_1 p67589x0_3 (by decide +kernel))
private theorem g67589 : Mixed 67590 67601 := from_sparse (skip_interval (n:=11) (w:=0x4012020b8100a02018220202) (by decide +kernel))
private theorem s67601x0_1 : Sum (candidate 67601) 1 158 (-805) := checked (by decide +kernel)
private theorem p67601x0_1 : Sum (page 67601) 0 32 13585 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67601x1_2 : Sum (page 67601) 32 32 (-10927) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67601x2_3 : Sum (page 67601) 64 27 (-10068) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67601x1_3 : Sum (page 67601) 32 59 (-20995) := join (a:=32) (n:=32) (m:=27) (z:=(-10927)) (w:=(-10068)) p67601x1_2 p67601x2_3
private theorem p67601x0_3 : Sum (page 67601) 0 91 (-7410) := join (a:=0) (n:=32) (m:=59) (z:=13585) (w:=(-20995)) p67601x0_1 p67601x1_3
private theorem r67601 : Mixed 67601 67602 := rect_one (certify (K:=158) (blocks:=91) (s:=(-805)) (t:=(-7410)) (by decide +kernel) s67601x0_1 p67601x0_3 (by decide +kernel))
private theorem g67601 : Mixed 67602 67607 := from_sparse (skip_interval (n:=5) (w:=0x2018108602) (by decide +kernel))
private theorem s67607x0_1 : Sum (candidate 67607) 1 158 (-819) := checked (by decide +kernel)
private theorem p67607x0_1 : Sum (page 67607) 0 32 13616 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67607x1_2 : Sum (page 67607) 32 32 (-10934) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67607x2_3 : Sum (page 67607) 64 27 (-10078) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67607x1_3 : Sum (page 67607) 32 59 (-21012) := join (a:=32) (n:=32) (m:=27) (z:=(-10934)) (w:=(-10078)) p67607x1_2 p67607x2_3
private theorem p67607x0_3 : Sum (page 67607) 0 91 (-7396) := join (a:=0) (n:=32) (m:=59) (z:=13616) (w:=(-21012)) p67607x0_1 p67607x1_3
private theorem r67607 : Mixed 67607 67608 := rect_one (certify (K:=158) (blocks:=91) (s:=(-819)) (t:=(-7396)) (by decide +kernel) s67607x0_1 p67607x0_3 (by decide +kernel))
private theorem g67607 : Mixed 67608 67619 := from_sparse (skip_interval (n:=11) (w:=0x81220028080e04018082208) (by decide +kernel))
private theorem s67619x0_1 : Sum (candidate 67619) 1 158 (-833) := checked (by decide +kernel)
private theorem p67619x0_1 : Sum (page 67619) 0 32 13620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67619x1_2 : Sum (page 67619) 32 32 (-10934) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67619x2_3 : Sum (page 67619) 64 27 (-10068) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67619x1_3 : Sum (page 67619) 32 59 (-21002) := join (a:=32) (n:=32) (m:=27) (z:=(-10934)) (w:=(-10068)) p67619x1_2 p67619x2_3
private theorem p67619x0_3 : Sum (page 67619) 0 91 (-7382) := join (a:=0) (n:=32) (m:=59) (z:=13620) (w:=(-21002)) p67619x0_1 p67619x1_3
private theorem r67619 : Mixed 67619 67620 := rect_one (certify (K:=158) (blocks:=91) (s:=(-833)) (t:=(-7382)) (by decide +kernel) s67619x0_1 p67619x0_3 (by decide +kernel))
private theorem g67619 : Mixed 67620 67631 := from_sparse (skip_interval (n:=11) (w:=0x8060403808fa08018082604) (by decide +kernel))
private theorem s67631x0_1 : Sum (candidate 67631) 1 158 (-796) := checked (by decide +kernel)
private theorem p67631x0_1 : Sum (page 67631) 0 32 13640 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67631x1_2 : Sum (page 67631) 32 32 (-10975) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67631x2_3 : Sum (page 67631) 64 27 (-10084) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67631x1_3 : Sum (page 67631) 32 59 (-21059) := join (a:=32) (n:=32) (m:=27) (z:=(-10975)) (w:=(-10084)) p67631x1_2 p67631x2_3
private theorem p67631x0_3 : Sum (page 67631) 0 91 (-7419) := join (a:=0) (n:=32) (m:=59) (z:=13640) (w:=(-21059)) p67631x0_1 p67631x1_3
private theorem r67631 : Mixed 67631 67632 := rect_one (certify (K:=158) (blocks:=91) (s:=(-796)) (t:=(-7419)) (by decide +kernel) s67631x0_1 p67631x0_3 (by decide +kernel))
private theorem g67631 : Mixed 67632 67651 := from_sparse (skip_interval (n:=19) (w:=0x87a40018080a040880806083c809de04288085e10) (by decide +kernel))
private theorem s67651x0_1 : Sum (candidate 67651) 1 158 (-847) := checked (by decide +kernel)
private theorem p67651x0_1 : Sum (page 67651) 0 32 13625 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67651x1_2 : Sum (page 67651) 32 32 (-10960) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67651x2_3 : Sum (page 67651) 64 27 (-10033) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67651x1_3 : Sum (page 67651) 32 59 (-20993) := join (a:=32) (n:=32) (m:=27) (z:=(-10960)) (w:=(-10033)) p67651x1_2 p67651x2_3
private theorem p67651x0_3 : Sum (page 67651) 0 91 (-7368) := join (a:=0) (n:=32) (m:=59) (z:=13625) (w:=(-20993)) p67651x0_1 p67651x1_3
private theorem r67651 : Mixed 67651 67652 := rect_one (certify (K:=158) (blocks:=91) (s:=(-847)) (t:=(-7368)) (by decide +kernel) s67651x0_1 p67651x0_3 (by decide +kernel))
private theorem g67651 : Mixed 67652 67679 := from_sparse (skip_interval (n:=27) (w:=0x806040c8083e080480862044e8080610238081604018083a08028081204) (by decide +kernel))
private theorem s67679x0_1 : Sum (candidate 67679) 1 158 (-772) := checked (by decide +kernel)
private theorem p67679x0_1 : Sum (page 67679) 0 32 13607 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67679x1_2 : Sum (page 67679) 32 32 (-10999) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67679x2_3 : Sum (page 67679) 64 27 (-10051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67679x1_3 : Sum (page 67679) 32 59 (-21050) := join (a:=32) (n:=32) (m:=27) (z:=(-10999)) (w:=(-10051)) p67679x1_2 p67679x2_3
private theorem p67679x0_3 : Sum (page 67679) 0 91 (-7443) := join (a:=0) (n:=32) (m:=59) (z:=13607) (w:=(-21050)) p67679x0_1 p67679x1_3
private theorem r67679 : Mixed 67679 67680 := rect_one (certify (K:=158) (blocks:=91) (s:=(-772)) (t:=(-7443)) (by decide +kernel) s67679x0_1 p67679x0_3 (by decide +kernel))
private theorem g67679 : Mixed 67680 67699 := from_sparse (skip_interval (n:=19) (w:=0x80e10018091604068083608388080a04018086a20) (by decide +kernel))
private theorem s67699x0_1 : Sum (candidate 67699) 1 158 (-814) := checked (by decide +kernel)
private theorem p67699x0_1 : Sum (page 67699) 0 32 13587 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67699x1_2 : Sum (page 67699) 32 32 (-10944) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67699x2_3 : Sum (page 67699) 64 27 (-10044) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67699x1_3 : Sum (page 67699) 32 59 (-20988) := join (a:=32) (n:=32) (m:=27) (z:=(-10944)) (w:=(-10044)) p67699x1_2 p67699x2_3
private theorem p67699x0_3 : Sum (page 67699) 0 91 (-7401) := join (a:=0) (n:=32) (m:=59) (z:=13587) (w:=(-20988)) p67699x0_1 p67699x1_3
private theorem r67699 : Mixed 67699 67700 := rect_one (certify (K:=158) (blocks:=91) (s:=(-814)) (t:=(-7401)) (by decide +kernel) s67699x0_1 p67699x0_3 (by decide +kernel))
private theorem g67699 : Mixed 67700 67709 := from_sparse (skip_interval (n:=9) (w:=0x4048080a08278080604) (by decide +kernel))
private theorem s67709x0_1 : Sum (candidate 67709) 1 158 (-805) := checked (by decide +kernel)
private theorem p67709x0_1 : Sum (page 67709) 0 32 13569 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67709x1_2 : Sum (page 67709) 32 32 (-10910) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67709x2_3 : Sum (page 67709) 64 27 (-10069) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67709x1_3 : Sum (page 67709) 32 59 (-20979) := join (a:=32) (n:=32) (m:=27) (z:=(-10910)) (w:=(-10069)) p67709x1_2 p67709x2_3
private theorem p67709x0_3 : Sum (page 67709) 0 91 (-7410) := join (a:=0) (n:=32) (m:=59) (z:=13569) (w:=(-20979)) p67709x0_1 p67709x1_3
private theorem r67709 : Mixed 67709 67710 := rect_one (certify (K:=158) (blocks:=91) (s:=(-805)) (t:=(-7410)) (by decide +kernel) s67709x0_1 p67709x0_3 (by decide +kernel))
private theorem g67709 : Mixed 67710 67723 := from_sparse (skip_interval (n:=13) (w:=0x2788200602068100a0201a000e02) (by decide +kernel))
private theorem s67723x0_1 : Sum (candidate 67723) 1 158 (-766) := checked (by decide +kernel)
private theorem p67723x0_1 : Sum (page 67723) 0 32 13541 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67723x1_2 : Sum (page 67723) 32 32 (-10951) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67723x2_3 : Sum (page 67723) 64 27 (-10039) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67723x1_3 : Sum (page 67723) 32 59 (-20990) := join (a:=32) (n:=32) (m:=27) (z:=(-10951)) (w:=(-10039)) p67723x1_2 p67723x2_3
private theorem p67723x0_3 : Sum (page 67723) 0 91 (-7449) := join (a:=0) (n:=32) (m:=59) (z:=13541) (w:=(-20990)) p67723x0_1 p67723x1_3
private theorem r67723 : Mixed 67723 67724 := rect_one (certify (K:=158) (blocks:=91) (s:=(-766)) (t:=(-7449)) (by decide +kernel) s67723x0_1 p67723x0_3 (by decide +kernel))
private theorem g67723 : Mixed 67724 67733 := from_sparse (skip_interval (n:=9) (w:=0x401808b210058081204) (by decide +kernel))
private theorem s67733x0_1 : Sum (candidate 67733) 1 158 (-798) := checked (by decide +kernel)
private theorem p67733x0_1 : Sum (page 67733) 0 32 13555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67733x1_2 : Sum (page 67733) 32 32 (-10944) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67733x2_3 : Sum (page 67733) 64 27 (-10028) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67733x1_3 : Sum (page 67733) 32 59 (-20972) := join (a:=32) (n:=32) (m:=27) (z:=(-10944)) (w:=(-10028)) p67733x1_2 p67733x2_3
private theorem p67733x0_3 : Sum (page 67733) 0 91 (-7417) := join (a:=0) (n:=32) (m:=59) (z:=13555) (w:=(-20972)) p67733x0_1 p67733x1_3
private theorem r67733 : Mixed 67733 67734 := rect_one (certify (K:=158) (blocks:=91) (s:=(-798)) (t:=(-7417)) (by decide +kernel) s67733x0_1 p67733x0_3 (by decide +kernel))
private theorem g67733 : Mixed 67734 67741 := from_sparse (skip_interval (n:=7) (w:=0x100e02018200a02) (by decide +kernel))
private theorem s67741x0_1 : Sum (candidate 67741) 1 158 (-825) := checked (by decide +kernel)
private theorem p67741x0_1 : Sum (page 67741) 0 32 13544 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67741x1_2 : Sum (page 67741) 32 32 (-10936) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67741x2_3 : Sum (page 67741) 64 27 (-9998) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67741x1_3 : Sum (page 67741) 32 59 (-20934) := join (a:=32) (n:=32) (m:=27) (z:=(-10936)) (w:=(-9998)) p67741x1_2 p67741x2_3
private theorem p67741x0_3 : Sum (page 67741) 0 91 (-7390) := join (a:=0) (n:=32) (m:=59) (z:=13544) (w:=(-20934)) p67741x0_1 p67741x1_3
private theorem r67741 : Mixed 67741 67742 := rect_one (certify (K:=158) (blocks:=91) (s:=(-825)) (t:=(-7390)) (by decide +kernel) s67741x0_1 p67741x0_3 (by decide +kernel))
private theorem g67741 : Mixed 67742 67751 := from_sparse (skip_interval (n:=9) (w:=0x2018104a02028803602) (by decide +kernel))
private theorem s67751x0_1 : Sum (candidate 67751) 1 158 (-817) := checked (by decide +kernel)
private theorem p67751x0_1 : Sum (page 67751) 0 32 13600 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67751x1_2 : Sum (page 67751) 32 32 (-10989) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67751x2_3 : Sum (page 67751) 64 27 (-10009) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67751x1_3 : Sum (page 67751) 32 59 (-20998) := join (a:=32) (n:=32) (m:=27) (z:=(-10989)) (w:=(-10009)) p67751x1_2 p67751x2_3
private theorem p67751x0_3 : Sum (page 67751) 0 91 (-7398) := join (a:=0) (n:=32) (m:=59) (z:=13600) (w:=(-20998)) p67751x0_1 p67751x1_3
private theorem r67751 : Mixed 67751 67752 := rect_one (certify (K:=158) (blocks:=91) (s:=(-817)) (t:=(-7398)) (by decide +kernel) s67751x0_1 p67751x0_3 (by decide +kernel))
private theorem g67751 : Mixed 67752 67757 := from_sparse (skip_interval (n:=5) (w:=0x4018080e08) (by decide +kernel))
private theorem s67757x0_1 : Sum (candidate 67757) 1 158 (-847) := checked (by decide +kernel)
private theorem p67757x0_1 : Sum (page 67757) 0 32 13637 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67757x1_2 : Sum (page 67757) 32 32 (-10973) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67757x2_3 : Sum (page 67757) 64 27 (-10032) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67757x1_3 : Sum (page 67757) 32 59 (-21005) := join (a:=32) (n:=32) (m:=27) (z:=(-10973)) (w:=(-10032)) p67757x1_2 p67757x2_3
private theorem p67757x0_3 : Sum (page 67757) 0 91 (-7368) := join (a:=0) (n:=32) (m:=59) (z:=13637) (w:=(-21005)) p67757x0_1 p67757x1_3
private theorem r67757 : Mixed 67757 67758 := rect_one (certify (K:=158) (blocks:=91) (s:=(-847)) (t:=(-7368)) (by decide +kernel) s67757x0_1 p67757x0_3 (by decide +kernel))
private theorem g67757 : Mixed 67758 67759 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s67759x0_1 : Sum (candidate 67759) 1 158 (-847) := checked (by decide +kernel)
private theorem p67759x0_1 : Sum (page 67759) 0 32 13631 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67759x1_2 : Sum (page 67759) 32 32 (-10969) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67759x2_3 : Sum (page 67759) 64 27 (-10030) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67759x1_3 : Sum (page 67759) 32 59 (-20999) := join (a:=32) (n:=32) (m:=27) (z:=(-10969)) (w:=(-10030)) p67759x1_2 p67759x2_3
private theorem p67759x0_3 : Sum (page 67759) 0 91 (-7368) := join (a:=0) (n:=32) (m:=59) (z:=13631) (w:=(-20999)) p67759x0_1 p67759x1_3
private theorem r67759 : Mixed 67759 67760 := rect_one (certify (K:=158) (blocks:=91) (s:=(-847)) (t:=(-7368)) (by decide +kernel) s67759x0_1 p67759x0_3 (by decide +kernel))
private theorem g67759 : Mixed 67760 67763 := from_sparse (skip_interval (n:=3) (w:=0x81210) (by decide +kernel))
private theorem s67763x0_1 : Sum (candidate 67763) 1 158 (-828) := checked (by decide +kernel)
private theorem p67763x0_1 : Sum (page 67763) 0 32 13632 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67763x1_2 : Sum (page 67763) 32 32 (-10982) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67763x2_3 : Sum (page 67763) 64 27 (-10037) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67763x1_3 : Sum (page 67763) 32 59 (-21019) := join (a:=32) (n:=32) (m:=27) (z:=(-10982)) (w:=(-10037)) p67763x1_2 p67763x2_3
private theorem p67763x0_3 : Sum (page 67763) 0 91 (-7387) := join (a:=0) (n:=32) (m:=59) (z:=13632) (w:=(-21019)) p67763x0_1 p67763x1_3
private theorem r67763 : Mixed 67763 67764 := rect_one (certify (K:=158) (blocks:=91) (s:=(-828)) (t:=(-7387)) (by decide +kernel) s67763x0_1 p67763x0_3 (by decide +kernel))
private theorem g67763 : Mixed 67764 67777 := from_sparse (skip_interval (n:=13) (w:=0x400c8080604058095208018080a04) (by decide +kernel))
private theorem s67777x0_1 : Sum (candidate 67777) 1 158 (-852) := checked (by decide +kernel)
private theorem p67777x0_1 : Sum (page 67777) 0 32 13647 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67777x1_2 : Sum (page 67777) 32 32 (-10944) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67777x2_3 : Sum (page 67777) 64 27 (-10066) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67777x1_3 : Sum (page 67777) 32 59 (-21010) := join (a:=32) (n:=32) (m:=27) (z:=(-10944)) (w:=(-10066)) p67777x1_2 p67777x2_3
private theorem p67777x0_3 : Sum (page 67777) 0 91 (-7363) := join (a:=0) (n:=32) (m:=59) (z:=13647) (w:=(-21010)) p67777x0_1 p67777x1_3
private theorem r67777 : Mixed 67777 67778 := rect_one (certify (K:=158) (blocks:=91) (s:=(-852)) (t:=(-7363)) (by decide +kernel) s67777x0_1 p67777x0_3 (by decide +kernel))
private theorem g67777 : Mixed 67778 67783 := from_sparse (skip_interval (n:=5) (w:=0x2038101202) (by decide +kernel))
private theorem s67783x0_1 : Sum (candidate 67783) 1 160 (-893) := checked (by decide +kernel)
private theorem p67783x0_1 : Sum (page 67783) 0 32 13631 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67783x1_2 : Sum (page 67783) 32 32 (-10941) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67783x2_3 : Sum (page 67783) 64 26 (-2276) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67783x1_3 : Sum (page 67783) 32 58 (-13217) := join (a:=32) (n:=32) (m:=26) (z:=(-10941)) (w:=(-2276)) p67783x1_2 p67783x2_3
private theorem p67783x0_3 : Sum (page 67783) 0 90 414 := join (a:=0) (n:=32) (m:=58) (z:=13631) (w:=(-13217)) p67783x0_1 p67783x1_3
private theorem r67783 : Mixed 67783 67784 := rect_one (certify (K:=160) (blocks:=90) (s:=(-893)) (t:=414) (by decide +kernel) s67783x0_1 p67783x0_3 (by decide +kernel))
private theorem g67783 : Mixed 67784 67789 := from_sparse (skip_interval (n:=5) (w:=0x41a8080608) (by decide +kernel))
private theorem s67789x0_1 : Sum (candidate 67789) 1 160 (-880) := checked (by decide +kernel)
private theorem p67789x0_1 : Sum (page 67789) 0 32 13602 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67789x1_2 : Sum (page 67789) 32 32 (-10935) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67789x2_3 : Sum (page 67789) 64 26 (-2266) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67789x1_3 : Sum (page 67789) 32 58 (-13201) := join (a:=32) (n:=32) (m:=26) (z:=(-10935)) (w:=(-2266)) p67789x1_2 p67789x2_3
private theorem p67789x0_3 : Sum (page 67789) 0 90 401 := join (a:=0) (n:=32) (m:=58) (z:=13602) (w:=(-13201)) p67789x0_1 p67789x1_3
private theorem r67789 : Mixed 67789 67790 := rect_one (certify (K:=160) (blocks:=90) (s:=(-880)) (t:=401) (by decide +kernel) s67789x0_1 p67789x0_3 (by decide +kernel))
private theorem g67789 : Mixed 67790 67801 := from_sparse (skip_interval (n:=11) (w:=0x212e020f8100a02058400602) (by decide +kernel))
private theorem s67801x0_1 : Sum (candidate 67801) 1 160 (-842) := checked (by decide +kernel)
private theorem p67801x0_1 : Sum (page 67801) 0 32 13535 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67801x1_2 : Sum (page 67801) 32 32 (-10918) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67801x2_3 : Sum (page 67801) 64 26 (-2254) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67801x1_3 : Sum (page 67801) 32 58 (-13172) := join (a:=32) (n:=32) (m:=26) (z:=(-10918)) (w:=(-2254)) p67801x1_2 p67801x2_3
private theorem p67801x0_3 : Sum (page 67801) 0 90 363 := join (a:=0) (n:=32) (m:=58) (z:=13535) (w:=(-13172)) p67801x0_1 p67801x1_3
private theorem r67801 : Mixed 67801 67802 := rect_one (certify (K:=160) (blocks:=90) (s:=(-842)) (t:=363) (by decide +kernel) s67801x0_1 p67801x0_3 (by decide +kernel))
private theorem g67801 : Mixed 67802 67807 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s67807x0_1 : Sum (candidate 67807) 1 160 (-855) := checked (by decide +kernel)
private theorem p67807x0_1 : Sum (page 67807) 0 32 13543 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67807x1_2 : Sum (page 67807) 32 32 (-10939) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67807x2_3 : Sum (page 67807) 64 26 (-2228) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67807x1_3 : Sum (page 67807) 32 58 (-13167) := join (a:=32) (n:=32) (m:=26) (z:=(-10939)) (w:=(-2228)) p67807x1_2 p67807x2_3
private theorem p67807x0_3 : Sum (page 67807) 0 90 376 := join (a:=0) (n:=32) (m:=58) (z:=13543) (w:=(-13167)) p67807x0_1 p67807x1_3
private theorem r67807 : Mixed 67807 67808 := rect_one (certify (K:=160) (blocks:=90) (s:=(-855)) (t:=376) (by decide +kernel) s67807x0_1 p67807x0_3 (by decide +kernel))
private theorem g67807 : Mixed 67808 67819 := from_sparse (skip_interval (n:=11) (w:=0x89208048082204098080620) (by decide +kernel))
private theorem s67819x0_1 : Sum (candidate 67819) 1 159 (-828) := checked (by decide +kernel)
private theorem p67819x0_1 : Sum (page 67819) 0 32 13532 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67819x1_2 : Sum (page 67819) 32 32 (-10944) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67819x2_3 : Sum (page 67819) 64 26 (-2236) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67819x1_3 : Sum (page 67819) 32 58 (-13180) := join (a:=32) (n:=32) (m:=26) (z:=(-10944)) (w:=(-2236)) p67819x1_2 p67819x2_3
private theorem p67819x0_3 : Sum (page 67819) 0 90 352 := join (a:=0) (n:=32) (m:=58) (z:=13532) (w:=(-13180)) p67819x0_1 p67819x1_3
private theorem r67819 : Mixed 67819 67820 := rect_one (certify (K:=159) (blocks:=90) (s:=(-828)) (t:=352) (by decide +kernel) s67819x0_1 p67819x0_3 (by decide +kernel))
private theorem g67819 : Mixed 67820 67829 := from_sparse (skip_interval (n:=9) (w:=0x4018083210038080604) (by decide +kernel))
private theorem s67829x0_1 : Sum (candidate 67829) 1 159 (-802) := checked (by decide +kernel)
private theorem p67829x0_1 : Sum (page 67829) 0 32 13556 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67829x1_2 : Sum (page 67829) 32 32 (-10995) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67829x2_3 : Sum (page 67829) 64 26 (-2235) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67829x1_3 : Sum (page 67829) 32 58 (-13230) := join (a:=32) (n:=32) (m:=26) (z:=(-10995)) (w:=(-2235)) p67829x1_2 p67829x2_3
private theorem p67829x0_3 : Sum (page 67829) 0 90 326 := join (a:=0) (n:=32) (m:=58) (z:=13556) (w:=(-13230)) p67829x0_1 p67829x1_3
private theorem r67829 : Mixed 67829 67830 := rect_one (certify (K:=159) (blocks:=90) (s:=(-802)) (t:=326) (by decide +kernel) s67829x0_1 p67829x0_3 (by decide +kernel))
private theorem g67829 : Mixed 67830 67843 := from_sparse (skip_interval (n:=13) (w:=0x259c000602038100a02048203a02) (by decide +kernel))
private theorem s67843x0_1 : Sum (candidate 67843) 1 159 (-816) := checked (by decide +kernel)
private theorem p67843x0_1 : Sum (page 67843) 0 32 13589 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67843x1_2 : Sum (page 67843) 32 32 (-11008) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67843x2_3 : Sum (page 67843) 64 26 (-2241) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67843x1_3 : Sum (page 67843) 32 58 (-13249) := join (a:=32) (n:=32) (m:=26) (z:=(-11008)) (w:=(-2241)) p67843x1_2 p67843x2_3
private theorem p67843x0_3 : Sum (page 67843) 0 90 340 := join (a:=0) (n:=32) (m:=58) (z:=13589) (w:=(-13249)) p67843x0_1 p67843x1_3
private theorem r67843 : Mixed 67843 67844 := rect_one (certify (K:=159) (blocks:=90) (s:=(-816)) (t:=340) (by decide +kernel) s67843x0_1 p67843x0_3 (by decide +kernel))
private theorem g67843 : Mixed 67844 67853 := from_sparse (skip_interval (n:=9) (w:=0x40d8082608068080604) (by decide +kernel))
private theorem s67853x0_1 : Sum (candidate 67853) 1 159 (-823) := checked (by decide +kernel)
private theorem p67853x0_1 : Sum (page 67853) 0 32 13557 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67853x1_2 : Sum (page 67853) 32 32 (-10955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67853x2_3 : Sum (page 67853) 64 26 (-2255) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67853x1_3 : Sum (page 67853) 32 58 (-13210) := join (a:=32) (n:=32) (m:=26) (z:=(-10955)) (w:=(-2255)) p67853x1_2 p67853x2_3
private theorem p67853x0_3 : Sum (page 67853) 0 90 347 := join (a:=0) (n:=32) (m:=58) (z:=13557) (w:=(-13210)) p67853x0_1 p67853x1_3
private theorem r67853 : Mixed 67853 67854 := rect_one (certify (K:=159) (blocks:=90) (s:=(-823)) (t:=347) (by decide +kernel) s67853x0_1 p67853x0_3 (by decide +kernel))
private theorem g67853 : Mixed 67854 67867 := from_sparse (skip_interval (n:=13) (w:=0x2028200602278101602018400a02) (by decide +kernel))
private theorem s67867x0_1 : Sum (candidate 67867) 1 159 (-857) := checked (by decide +kernel)
private theorem p67867x0_1 : Sum (page 67867) 0 32 13546 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67867x1_2 : Sum (page 67867) 32 32 (-10918) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67867x2_3 : Sum (page 67867) 64 26 (-2247) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67867x1_3 : Sum (page 67867) 32 58 (-13165) := join (a:=32) (n:=32) (m:=26) (z:=(-10918)) (w:=(-2247)) p67867x1_2 p67867x2_3
private theorem p67867x0_3 : Sum (page 67867) 0 90 381 := join (a:=0) (n:=32) (m:=58) (z:=13546) (w:=(-13165)) p67867x0_1 p67867x1_3
private theorem r67867 : Mixed 67867 67868 := rect_one (certify (K:=159) (blocks:=90) (s:=(-857)) (t:=381) (by decide +kernel) s67867x0_1 p67867x0_3 (by decide +kernel))
private theorem g67867 : Mixed 67868 67883 := from_sparse (skip_interval (n:=15) (w:=0x8060803808ce04018081a20218081204) (by decide +kernel))
private theorem s67883x0_1 : Sum (candidate 67883) 1 159 (-905) := checked (by decide +kernel)
private theorem p67883x0_1 : Sum (page 67883) 0 32 13595 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67883x1_2 : Sum (page 67883) 32 32 (-10927) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67883x2_3 : Sum (page 67883) 64 26 (-2239) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67883x1_3 : Sum (page 67883) 32 58 (-13166) := join (a:=32) (n:=32) (m:=26) (z:=(-10927)) (w:=(-2239)) p67883x1_2 p67883x2_3
private theorem p67883x0_3 : Sum (page 67883) 0 90 429 := join (a:=0) (n:=32) (m:=58) (z:=13595) (w:=(-13166)) p67883x0_1 p67883x1_3
private theorem r67883 : Mixed 67883 67884 := rect_one (certify (K:=159) (blocks:=90) (s:=(-905)) (t:=429) (by decide +kernel) s67883x0_1 p67883x0_3 (by decide +kernel))
private theorem g67883 : Mixed 67884 67891 := from_sparse (skip_interval (n:=7) (w:=0x83a10048080a04) (by decide +kernel))
private theorem s67891x0_1 : Sum (candidate 67891) 1 159 (-861) := checked (by decide +kernel)
private theorem p67891x0_1 : Sum (page 67891) 0 32 13522 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67891x1_2 : Sum (page 67891) 32 32 (-10897) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67891x2_3 : Sum (page 67891) 64 26 (-2240) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67891x1_3 : Sum (page 67891) 32 58 (-13137) := join (a:=32) (n:=32) (m:=26) (z:=(-10897)) (w:=(-2240)) p67891x1_2 p67891x2_3
private theorem p67891x0_3 : Sum (page 67891) 0 90 385 := join (a:=0) (n:=32) (m:=58) (z:=13522) (w:=(-13137)) p67891x0_1 p67891x1_3
private theorem r67891 : Mixed 67891 67892 := rect_one (certify (K:=159) (blocks:=90) (s:=(-861)) (t:=385) (by decide +kernel) s67891x0_1 p67891x0_3 (by decide +kernel))
private theorem g67891 : Mixed 67892 67901 := from_sparse (skip_interval (n:=9) (w:=0x4018085608028080604) (by decide +kernel))
private theorem s67901x0_1 : Sum (candidate 67901) 1 159 (-829) := checked (by decide +kernel)
private theorem p67901x0_1 : Sum (page 67901) 0 32 13533 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67901x1_2 : Sum (page 67901) 32 32 (-10922) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67901x2_3 : Sum (page 67901) 64 26 (-2258) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67901x1_3 : Sum (page 67901) 32 58 (-13180) := join (a:=32) (n:=32) (m:=26) (z:=(-10922)) (w:=(-2258)) p67901x1_2 p67901x2_3
private theorem p67901x0_3 : Sum (page 67901) 0 90 353 := join (a:=0) (n:=32) (m:=58) (z:=13533) (w:=(-13180)) p67901x0_1 p67901x1_3
private theorem r67901 : Mixed 67901 67902 := rect_one (certify (K:=159) (blocks:=90) (s:=(-829)) (t:=353) (by decide +kernel) s67901x0_1 p67901x0_3 (by decide +kernel))
private theorem g67901 : Mixed 67902 67927 := from_sparse (skip_interval (n:=25) (w:=0x20c8101202038402e02018100a023882006021d8100e020d9001602) (by decide +kernel))
private theorem s67927x0_1 : Sum (candidate 67927) 1 159 (-939) := checked (by decide +kernel)
private theorem p67927x0_1 : Sum (page 67927) 0 32 13576 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67927x1_2 : Sum (page 67927) 32 32 (-10857) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67927x2_3 : Sum (page 67927) 64 26 (-2256) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67927x1_3 : Sum (page 67927) 32 58 (-13113) := join (a:=32) (n:=32) (m:=26) (z:=(-10857)) (w:=(-2256)) p67927x1_2 p67927x2_3
private theorem p67927x0_3 : Sum (page 67927) 0 90 463 := join (a:=0) (n:=32) (m:=58) (z:=13576) (w:=(-13113)) p67927x0_1 p67927x1_3
private theorem r67927 : Mixed 67927 67928 := rect_one (certify (K:=159) (blocks:=90) (s:=(-939)) (t:=463) (by decide +kernel) s67927x0_1 p67927x0_3 (by decide +kernel))
private theorem g67927 : Mixed 67928 67931 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s67931x0_1 : Sum (candidate 67931) 1 159 (-954) := checked (by decide +kernel)
private theorem p67931x0_1 : Sum (page 67931) 0 32 13634 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67931x1_2 : Sum (page 67931) 32 32 (-10918) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67931x2_3 : Sum (page 67931) 64 26 (-2238) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67931x1_3 : Sum (page 67931) 32 58 (-13156) := join (a:=32) (n:=32) (m:=26) (z:=(-10918)) (w:=(-2238)) p67931x1_2 p67931x2_3
private theorem p67931x0_3 : Sum (page 67931) 0 90 478 := join (a:=0) (n:=32) (m:=58) (z:=13634) (w:=(-13156)) p67931x0_1 p67931x1_3
private theorem r67931 : Mixed 67931 67932 := rect_one (certify (K:=159) (blocks:=90) (s:=(-954)) (t:=478) (by decide +kernel) s67931x0_1 p67931x0_3 (by decide +kernel))
private theorem g67931 : Mixed 67932 67933 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s67933x0_1 : Sum (candidate 67933) 1 159 (-932) := checked (by decide +kernel)
private theorem p67933x0_1 : Sum (page 67933) 0 32 13594 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67933x1_2 : Sum (page 67933) 32 32 (-10908) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67933x2_3 : Sum (page 67933) 64 26 (-2230) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67933x1_3 : Sum (page 67933) 32 58 (-13138) := join (a:=32) (n:=32) (m:=26) (z:=(-10908)) (w:=(-2230)) p67933x1_2 p67933x2_3
private theorem p67933x0_3 : Sum (page 67933) 0 90 456 := join (a:=0) (n:=32) (m:=58) (z:=13594) (w:=(-13138)) p67933x0_1 p67933x1_3
private theorem r67933 : Mixed 67933 67934 := rect_one (certify (K:=159) (blocks:=90) (s:=(-932)) (t:=456) (by decide +kernel) s67933x0_1 p67933x0_3 (by decide +kernel))
private theorem g67933 : Mixed 67934 67939 := from_sparse (skip_interval (n:=5) (w:=0x2148800602) (by decide +kernel))
private theorem s67939x0_1 : Sum (candidate 67939) 1 159 (-908) := checked (by decide +kernel)
private theorem p67939x0_1 : Sum (page 67939) 0 32 13561 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67939x1_2 : Sum (page 67939) 32 32 (-10886) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67939x2_3 : Sum (page 67939) 64 26 (-2243) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67939x1_3 : Sum (page 67939) 32 58 (-13129) := join (a:=32) (n:=32) (m:=26) (z:=(-10886)) (w:=(-2243)) p67939x1_2 p67939x2_3
private theorem p67939x0_3 : Sum (page 67939) 0 90 432 := join (a:=0) (n:=32) (m:=58) (z:=13561) (w:=(-13129)) p67939x0_1 p67939x1_3
private theorem r67939 : Mixed 67939 67940 := rect_one (certify (K:=159) (blocks:=90) (s:=(-908)) (t:=432) (by decide +kernel) s67939x0_1 p67939x0_3 (by decide +kernel))
private theorem g67939 : Mixed 67940 67943 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s67943x0_1 : Sum (candidate 67943) 1 159 (-902) := checked (by decide +kernel)
private theorem p67943x0_1 : Sum (page 67943) 0 32 13538 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67943x1_2 : Sum (page 67943) 32 32 (-10879) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67943x2_3 : Sum (page 67943) 64 26 (-2233) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67943x1_3 : Sum (page 67943) 32 58 (-13112) := join (a:=32) (n:=32) (m:=26) (z:=(-10879)) (w:=(-2233)) p67943x1_2 p67943x2_3
private theorem p67943x0_3 : Sum (page 67943) 0 90 426 := join (a:=0) (n:=32) (m:=58) (z:=13538) (w:=(-13112)) p67943x0_1 p67943x1_3
private theorem r67943 : Mixed 67943 67944 := rect_one (certify (K:=159) (blocks:=90) (s:=(-902)) (t:=426) (by decide +kernel) s67943x0_1 p67943x0_3 (by decide +kernel))
private theorem g67943 : Mixed 67944 67957 := from_sparse (skip_interval (n:=13) (w:=0x4028080610068080e04018080a08) (by decide +kernel))
private theorem s67957x0_1 : Sum (candidate 67957) 1 159 (-875) := checked (by decide +kernel)
private theorem p67957x0_1 : Sum (page 67957) 0 32 13563 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67957x1_2 : Sum (page 67957) 32 32 (-10915) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67957x2_3 : Sum (page 67957) 64 26 (-2249) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67957x1_3 : Sum (page 67957) 32 58 (-13164) := join (a:=32) (n:=32) (m:=26) (z:=(-10915)) (w:=(-2249)) p67957x1_2 p67957x2_3
private theorem p67957x0_3 : Sum (page 67957) 0 90 399 := join (a:=0) (n:=32) (m:=58) (z:=13563) (w:=(-13164)) p67957x0_1 p67957x1_3
private theorem r67957 : Mixed 67957 67958 := rect_one (certify (K:=159) (blocks:=90) (s:=(-875)) (t:=399) (by decide +kernel) s67957x0_1 p67957x0_3 (by decide +kernel))
private theorem g67957 : Mixed 67958 67961 := from_sparse (skip_interval (n:=3) (w:=0x20a202) (by decide +kernel))
private theorem s67961x0_1 : Sum (candidate 67961) 1 159 (-871) := checked (by decide +kernel)
private theorem p67961x0_1 : Sum (page 67961) 0 32 13542 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67961x1_2 : Sum (page 67961) 32 32 (-10900) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67961x2_3 : Sum (page 67961) 64 26 (-2247) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67961x1_3 : Sum (page 67961) 32 58 (-13147) := join (a:=32) (n:=32) (m:=26) (z:=(-10900)) (w:=(-2247)) p67961x1_2 p67961x2_3
private theorem p67961x0_3 : Sum (page 67961) 0 90 395 := join (a:=0) (n:=32) (m:=58) (z:=13542) (w:=(-13147)) p67961x0_1 p67961x1_3
private theorem r67961 : Mixed 67961 67962 := rect_one (certify (K:=159) (blocks:=90) (s:=(-871)) (t:=395) (by decide +kernel) s67961x0_1 p67961x0_3 (by decide +kernel))
private theorem g67961 : Mixed 67962 67967 := from_sparse (skip_interval (n:=5) (w:=0x2018106202) (by decide +kernel))
private theorem h0_1 : Mixed 67489 67490 := r67489
private theorem h1_2 : Mixed 67490 67493 := g67489
private theorem h2_3 : Mixed 67493 67494 := r67493
private theorem h1_3 : Mixed 67490 67494 := mixed_join (b:=67493) h1_2 h2_3
private theorem h0_3 : Mixed 67489 67494 := mixed_join (b:=67490) h0_1 h1_3
private theorem h3_4 : Mixed 67494 67499 := g67493
private theorem h4_5 : Mixed 67499 67500 := r67499
private theorem h5_6 : Mixed 67500 67511 := g67499
private theorem h4_6 : Mixed 67499 67511 := mixed_join (b:=67500) h4_5 h5_6
private theorem h3_6 : Mixed 67494 67511 := mixed_join (b:=67499) h3_4 h4_6
private theorem h0_6 : Mixed 67489 67511 := mixed_join (b:=67494) h0_3 h3_6
private theorem h6_7 : Mixed 67511 67512 := r67511
private theorem h7_8 : Mixed 67512 67523 := g67511
private theorem h8_9 : Mixed 67523 67524 := r67523
private theorem h7_9 : Mixed 67512 67524 := mixed_join (b:=67523) h7_8 h8_9
private theorem h6_9 : Mixed 67511 67524 := mixed_join (b:=67512) h6_7 h7_9
private theorem h9_10 : Mixed 67524 67531 := g67523
private theorem h10_11 : Mixed 67531 67532 := r67531
private theorem h11_12 : Mixed 67532 67537 := g67531
private theorem h10_12 : Mixed 67531 67537 := mixed_join (b:=67532) h10_11 h11_12
private theorem h9_12 : Mixed 67524 67537 := mixed_join (b:=67531) h9_10 h10_12
private theorem h6_12 : Mixed 67511 67537 := mixed_join (b:=67524) h6_9 h9_12
private theorem h0_12 : Mixed 67489 67537 := mixed_join (b:=67511) h0_6 h6_12
private theorem h12_13 : Mixed 67537 67538 := r67537
private theorem h13_14 : Mixed 67538 67547 := g67537
private theorem h14_15 : Mixed 67547 67548 := r67547
private theorem h13_15 : Mixed 67538 67548 := mixed_join (b:=67547) h13_14 h14_15
private theorem h12_15 : Mixed 67537 67548 := mixed_join (b:=67538) h12_13 h13_15
private theorem h15_16 : Mixed 67548 67559 := g67547
private theorem h16_17 : Mixed 67559 67560 := r67559
private theorem h17_18 : Mixed 67560 67567 := g67559
private theorem h16_18 : Mixed 67559 67567 := mixed_join (b:=67560) h16_17 h17_18
private theorem h15_18 : Mixed 67548 67567 := mixed_join (b:=67559) h15_16 h16_18
private theorem h12_18 : Mixed 67537 67567 := mixed_join (b:=67548) h12_15 h15_18
private theorem h18_19 : Mixed 67567 67568 := r67567
private theorem h19_20 : Mixed 67568 67577 := g67567
private theorem h20_21 : Mixed 67577 67578 := r67577
private theorem h19_21 : Mixed 67568 67578 := mixed_join (b:=67577) h19_20 h20_21
private theorem h18_21 : Mixed 67567 67578 := mixed_join (b:=67568) h18_19 h19_21
private theorem h21_22 : Mixed 67578 67579 := g67577
private theorem h22_23 : Mixed 67579 67580 := r67579
private theorem h23_24 : Mixed 67580 67589 := g67579
private theorem h22_24 : Mixed 67579 67589 := mixed_join (b:=67580) h22_23 h23_24
private theorem h21_24 : Mixed 67578 67589 := mixed_join (b:=67579) h21_22 h22_24
private theorem h18_24 : Mixed 67567 67589 := mixed_join (b:=67578) h18_21 h21_24
private theorem h12_24 : Mixed 67537 67589 := mixed_join (b:=67567) h12_18 h18_24
private theorem h0_24 : Mixed 67489 67589 := mixed_join (b:=67537) h0_12 h12_24
private theorem h24_25 : Mixed 67589 67590 := r67589
private theorem h25_26 : Mixed 67590 67601 := g67589
private theorem h26_27 : Mixed 67601 67602 := r67601
private theorem h25_27 : Mixed 67590 67602 := mixed_join (b:=67601) h25_26 h26_27
private theorem h24_27 : Mixed 67589 67602 := mixed_join (b:=67590) h24_25 h25_27
private theorem h27_28 : Mixed 67602 67607 := g67601
private theorem h28_29 : Mixed 67607 67608 := r67607
private theorem h29_30 : Mixed 67608 67619 := g67607
private theorem h28_30 : Mixed 67607 67619 := mixed_join (b:=67608) h28_29 h29_30
private theorem h27_30 : Mixed 67602 67619 := mixed_join (b:=67607) h27_28 h28_30
private theorem h24_30 : Mixed 67589 67619 := mixed_join (b:=67602) h24_27 h27_30
private theorem h30_31 : Mixed 67619 67620 := r67619
private theorem h31_32 : Mixed 67620 67631 := g67619
private theorem h32_33 : Mixed 67631 67632 := r67631
private theorem h31_33 : Mixed 67620 67632 := mixed_join (b:=67631) h31_32 h32_33
private theorem h30_33 : Mixed 67619 67632 := mixed_join (b:=67620) h30_31 h31_33
private theorem h33_34 : Mixed 67632 67651 := g67631
private theorem h34_35 : Mixed 67651 67652 := r67651
private theorem h35_36 : Mixed 67652 67679 := g67651
private theorem h34_36 : Mixed 67651 67679 := mixed_join (b:=67652) h34_35 h35_36
private theorem h33_36 : Mixed 67632 67679 := mixed_join (b:=67651) h33_34 h34_36
private theorem h30_36 : Mixed 67619 67679 := mixed_join (b:=67632) h30_33 h33_36
private theorem h24_36 : Mixed 67589 67679 := mixed_join (b:=67619) h24_30 h30_36
private theorem h36_37 : Mixed 67679 67680 := r67679
private theorem h37_38 : Mixed 67680 67699 := g67679
private theorem h38_39 : Mixed 67699 67700 := r67699
private theorem h37_39 : Mixed 67680 67700 := mixed_join (b:=67699) h37_38 h38_39
private theorem h36_39 : Mixed 67679 67700 := mixed_join (b:=67680) h36_37 h37_39
private theorem h39_40 : Mixed 67700 67709 := g67699
private theorem h40_41 : Mixed 67709 67710 := r67709
private theorem h41_42 : Mixed 67710 67723 := g67709
private theorem h40_42 : Mixed 67709 67723 := mixed_join (b:=67710) h40_41 h41_42
private theorem h39_42 : Mixed 67700 67723 := mixed_join (b:=67709) h39_40 h40_42
private theorem h36_42 : Mixed 67679 67723 := mixed_join (b:=67700) h36_39 h39_42
private theorem h42_43 : Mixed 67723 67724 := r67723
private theorem h43_44 : Mixed 67724 67733 := g67723
private theorem h44_45 : Mixed 67733 67734 := r67733
private theorem h43_45 : Mixed 67724 67734 := mixed_join (b:=67733) h43_44 h44_45
private theorem h42_45 : Mixed 67723 67734 := mixed_join (b:=67724) h42_43 h43_45
private theorem h45_46 : Mixed 67734 67741 := g67733
private theorem h46_47 : Mixed 67741 67742 := r67741
private theorem h47_48 : Mixed 67742 67751 := g67741
private theorem h46_48 : Mixed 67741 67751 := mixed_join (b:=67742) h46_47 h47_48
private theorem h45_48 : Mixed 67734 67751 := mixed_join (b:=67741) h45_46 h46_48
private theorem h42_48 : Mixed 67723 67751 := mixed_join (b:=67734) h42_45 h45_48
private theorem h36_48 : Mixed 67679 67751 := mixed_join (b:=67723) h36_42 h42_48
private theorem h24_48 : Mixed 67589 67751 := mixed_join (b:=67679) h24_36 h36_48
private theorem h0_48 : Mixed 67489 67751 := mixed_join (b:=67589) h0_24 h24_48
private theorem h48_49 : Mixed 67751 67752 := r67751
private theorem h49_50 : Mixed 67752 67757 := g67751
private theorem h50_51 : Mixed 67757 67758 := r67757
private theorem h49_51 : Mixed 67752 67758 := mixed_join (b:=67757) h49_50 h50_51
private theorem h48_51 : Mixed 67751 67758 := mixed_join (b:=67752) h48_49 h49_51
private theorem h51_52 : Mixed 67758 67759 := g67757
private theorem h52_53 : Mixed 67759 67760 := r67759
private theorem h53_54 : Mixed 67760 67763 := g67759
private theorem h52_54 : Mixed 67759 67763 := mixed_join (b:=67760) h52_53 h53_54
private theorem h51_54 : Mixed 67758 67763 := mixed_join (b:=67759) h51_52 h52_54
private theorem h48_54 : Mixed 67751 67763 := mixed_join (b:=67758) h48_51 h51_54
private theorem h54_55 : Mixed 67763 67764 := r67763
private theorem h55_56 : Mixed 67764 67777 := g67763
private theorem h56_57 : Mixed 67777 67778 := r67777
private theorem h55_57 : Mixed 67764 67778 := mixed_join (b:=67777) h55_56 h56_57
private theorem h54_57 : Mixed 67763 67778 := mixed_join (b:=67764) h54_55 h55_57
private theorem h57_58 : Mixed 67778 67783 := g67777
private theorem h58_59 : Mixed 67783 67784 := r67783
private theorem h59_60 : Mixed 67784 67789 := g67783
private theorem h58_60 : Mixed 67783 67789 := mixed_join (b:=67784) h58_59 h59_60
private theorem h57_60 : Mixed 67778 67789 := mixed_join (b:=67783) h57_58 h58_60
private theorem h54_60 : Mixed 67763 67789 := mixed_join (b:=67778) h54_57 h57_60
private theorem h48_60 : Mixed 67751 67789 := mixed_join (b:=67763) h48_54 h54_60
private theorem h60_61 : Mixed 67789 67790 := r67789
private theorem h61_62 : Mixed 67790 67801 := g67789
private theorem h62_63 : Mixed 67801 67802 := r67801
private theorem h61_63 : Mixed 67790 67802 := mixed_join (b:=67801) h61_62 h62_63
private theorem h60_63 : Mixed 67789 67802 := mixed_join (b:=67790) h60_61 h61_63
private theorem h63_64 : Mixed 67802 67807 := g67801
private theorem h64_65 : Mixed 67807 67808 := r67807
private theorem h65_66 : Mixed 67808 67819 := g67807
private theorem h64_66 : Mixed 67807 67819 := mixed_join (b:=67808) h64_65 h65_66
private theorem h63_66 : Mixed 67802 67819 := mixed_join (b:=67807) h63_64 h64_66
private theorem h60_66 : Mixed 67789 67819 := mixed_join (b:=67802) h60_63 h63_66
private theorem h66_67 : Mixed 67819 67820 := r67819
private theorem h67_68 : Mixed 67820 67829 := g67819
private theorem h68_69 : Mixed 67829 67830 := r67829
private theorem h67_69 : Mixed 67820 67830 := mixed_join (b:=67829) h67_68 h68_69
private theorem h66_69 : Mixed 67819 67830 := mixed_join (b:=67820) h66_67 h67_69
private theorem h69_70 : Mixed 67830 67843 := g67829
private theorem h70_71 : Mixed 67843 67844 := r67843
private theorem h71_72 : Mixed 67844 67853 := g67843
private theorem h70_72 : Mixed 67843 67853 := mixed_join (b:=67844) h70_71 h71_72
private theorem h69_72 : Mixed 67830 67853 := mixed_join (b:=67843) h69_70 h70_72
private theorem h66_72 : Mixed 67819 67853 := mixed_join (b:=67830) h66_69 h69_72
private theorem h60_72 : Mixed 67789 67853 := mixed_join (b:=67819) h60_66 h66_72
private theorem h48_72 : Mixed 67751 67853 := mixed_join (b:=67789) h48_60 h60_72
private theorem h72_73 : Mixed 67853 67854 := r67853
private theorem h73_74 : Mixed 67854 67867 := g67853
private theorem h74_75 : Mixed 67867 67868 := r67867
private theorem h73_75 : Mixed 67854 67868 := mixed_join (b:=67867) h73_74 h74_75
private theorem h72_75 : Mixed 67853 67868 := mixed_join (b:=67854) h72_73 h73_75
private theorem h75_76 : Mixed 67868 67883 := g67867
private theorem h76_77 : Mixed 67883 67884 := r67883
private theorem h77_78 : Mixed 67884 67891 := g67883
private theorem h76_78 : Mixed 67883 67891 := mixed_join (b:=67884) h76_77 h77_78
private theorem h75_78 : Mixed 67868 67891 := mixed_join (b:=67883) h75_76 h76_78
private theorem h72_78 : Mixed 67853 67891 := mixed_join (b:=67868) h72_75 h75_78
private theorem h78_79 : Mixed 67891 67892 := r67891
private theorem h79_80 : Mixed 67892 67901 := g67891
private theorem h80_81 : Mixed 67901 67902 := r67901
private theorem h79_81 : Mixed 67892 67902 := mixed_join (b:=67901) h79_80 h80_81
private theorem h78_81 : Mixed 67891 67902 := mixed_join (b:=67892) h78_79 h79_81
private theorem h81_82 : Mixed 67902 67927 := g67901
private theorem h82_83 : Mixed 67927 67928 := r67927
private theorem h83_84 : Mixed 67928 67931 := g67927
private theorem h82_84 : Mixed 67927 67931 := mixed_join (b:=67928) h82_83 h83_84
private theorem h81_84 : Mixed 67902 67931 := mixed_join (b:=67927) h81_82 h82_84
private theorem h78_84 : Mixed 67891 67931 := mixed_join (b:=67902) h78_81 h81_84
private theorem h72_84 : Mixed 67853 67931 := mixed_join (b:=67891) h72_78 h78_84
private theorem h84_85 : Mixed 67931 67932 := r67931
private theorem h85_86 : Mixed 67932 67933 := g67931
private theorem h86_87 : Mixed 67933 67934 := r67933
private theorem h85_87 : Mixed 67932 67934 := mixed_join (b:=67933) h85_86 h86_87
private theorem h84_87 : Mixed 67931 67934 := mixed_join (b:=67932) h84_85 h85_87
private theorem h87_88 : Mixed 67934 67939 := g67933
private theorem h88_89 : Mixed 67939 67940 := r67939
private theorem h89_90 : Mixed 67940 67943 := g67939
private theorem h88_90 : Mixed 67939 67943 := mixed_join (b:=67940) h88_89 h89_90
private theorem h87_90 : Mixed 67934 67943 := mixed_join (b:=67939) h87_88 h88_90
private theorem h84_90 : Mixed 67931 67943 := mixed_join (b:=67934) h84_87 h87_90
private theorem h90_91 : Mixed 67943 67944 := r67943
private theorem h91_92 : Mixed 67944 67957 := g67943
private theorem h92_93 : Mixed 67957 67958 := r67957
private theorem h91_93 : Mixed 67944 67958 := mixed_join (b:=67957) h91_92 h92_93
private theorem h90_93 : Mixed 67943 67958 := mixed_join (b:=67944) h90_91 h91_93
private theorem h93_94 : Mixed 67958 67961 := g67957
private theorem h94_95 : Mixed 67961 67962 := r67961
private theorem h95_96 : Mixed 67962 67967 := g67961
private theorem h94_96 : Mixed 67961 67967 := mixed_join (b:=67962) h94_95 h95_96
private theorem h93_96 : Mixed 67958 67967 := mixed_join (b:=67961) h93_94 h94_96
private theorem h90_96 : Mixed 67943 67967 := mixed_join (b:=67958) h90_93 h93_96
private theorem h84_96 : Mixed 67931 67967 := mixed_join (b:=67943) h84_90 h90_96
private theorem h72_96 : Mixed 67853 67967 := mixed_join (b:=67931) h72_84 h84_96
private theorem h48_96 : Mixed 67751 67967 := mixed_join (b:=67853) h48_72 h72_96
private theorem h0_96 : Mixed 67489 67967 := mixed_join (b:=67751) h0_48 h48_96
public theorem rows : Mixed 67489 67967 := h0_96
end ButheNumeric.Rect.RectGroup142
