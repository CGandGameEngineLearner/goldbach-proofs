module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup140
private theorem s66463x0_1 : Sum (candidate 66463) 1 161 (-809) := checked (by decide +kernel)
private theorem p66463x0_1 : Sum (page 66463) 0 32 13797 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66463x1_2 : Sum (page 66463) 32 32 (-11162) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66463x2_3 : Sum (page 66463) 64 27 (-10197) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66463x1_3 : Sum (page 66463) 32 59 (-21359) := join (a:=32) (n:=32) (m:=27) (z:=(-11162)) (w:=(-10197)) p66463x1_2 p66463x2_3
private theorem p66463x0_3 : Sum (page 66463) 0 91 (-7562) := join (a:=0) (n:=32) (m:=59) (z:=13797) (w:=(-21359)) p66463x0_1 p66463x1_3
private theorem r66463 : Mixed 66463 66464 := rect_one (certify (K:=161) (blocks:=91) (s:=(-809)) (t:=(-7562)) (by decide +kernel) s66463x0_1 p66463x0_3 (by decide +kernel))
private theorem g66463 : Mixed 66464 66467 := from_sparse (skip_interval (n:=3) (w:=0x81220) (by decide +kernel))
private theorem s66467x0_1 : Sum (candidate 66467) 1 161 (-794) := checked (by decide +kernel)
private theorem p66467x0_1 : Sum (page 66467) 0 32 13824 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66467x1_2 : Sum (page 66467) 32 32 (-11180) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66467x2_3 : Sum (page 66467) 64 27 (-10221) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66467x1_3 : Sum (page 66467) 32 59 (-21401) := join (a:=32) (n:=32) (m:=27) (z:=(-11180)) (w:=(-10221)) p66467x1_2 p66467x2_3
private theorem p66467x0_3 : Sum (page 66467) 0 91 (-7577) := join (a:=0) (n:=32) (m:=59) (z:=13824) (w:=(-21401)) p66467x0_1 p66467x1_3
private theorem r66467 : Mixed 66467 66468 := rect_one (certify (K:=161) (blocks:=91) (s:=(-794)) (t:=(-7577)) (by decide +kernel) s66467x0_1 p66467x0_3 (by decide +kernel))
private theorem g66467 : Mixed 66468 66491 := from_sparse (skip_interval (n:=23) (w:=0x80608088080a040480826100380806040c8081608018081a04) (by decide +kernel))
private theorem s66491x0_1 : Sum (candidate 66491) 1 161 (-799) := checked (by decide +kernel)
private theorem p66491x0_1 : Sum (page 66491) 0 32 13872 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66491x1_2 : Sum (page 66491) 32 32 (-11229) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66491x2_3 : Sum (page 66491) 64 27 (-10215) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66491x1_3 : Sum (page 66491) 32 59 (-21444) := join (a:=32) (n:=32) (m:=27) (z:=(-11229)) (w:=(-10215)) p66491x1_2 p66491x2_3
private theorem p66491x0_3 : Sum (page 66491) 0 91 (-7572) := join (a:=0) (n:=32) (m:=59) (z:=13872) (w:=(-21444)) p66491x0_1 p66491x1_3
private theorem r66491 : Mixed 66491 66492 := rect_one (certify (K:=161) (blocks:=91) (s:=(-799)) (t:=(-7572)) (by decide +kernel) s66491x0_1 p66491x0_3 (by decide +kernel))
private theorem g66491 : Mixed 66492 66499 := from_sparse (skip_interval (n:=7) (w:=0x83a40018086204) (by decide +kernel))
private theorem s66499x0_1 : Sum (candidate 66499) 1 161 (-782) := checked (by decide +kernel)
private theorem p66499x0_1 : Sum (page 66499) 0 32 13887 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66499x1_2 : Sum (page 66499) 32 32 (-11256) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66499x2_3 : Sum (page 66499) 64 27 (-10220) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66499x1_3 : Sum (page 66499) 32 59 (-21476) := join (a:=32) (n:=32) (m:=27) (z:=(-11256)) (w:=(-10220)) p66499x1_2 p66499x2_3
private theorem p66499x0_3 : Sum (page 66499) 0 91 (-7589) := join (a:=0) (n:=32) (m:=59) (z:=13887) (w:=(-21476)) p66499x0_1 p66499x1_3
private theorem r66499 : Mixed 66499 66500 := rect_one (certify (K:=161) (blocks:=91) (s:=(-782)) (t:=(-7589)) (by decide +kernel) s66499x0_1 p66499x0_3 (by decide +kernel))
private theorem g66499 : Mixed 66500 66509 := from_sparse (skip_interval (n:=9) (w:=0x4018080a0824808a204) (by decide +kernel))
private theorem s66509x0_1 : Sum (candidate 66509) 1 161 (-779) := checked (by decide +kernel)
private theorem p66509x0_1 : Sum (page 66509) 0 32 13838 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66509x1_2 : Sum (page 66509) 32 32 (-11195) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66509x2_3 : Sum (page 66509) 64 27 (-10235) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66509x1_3 : Sum (page 66509) 32 59 (-21430) := join (a:=32) (n:=32) (m:=27) (z:=(-11195)) (w:=(-10235)) p66509x1_2 p66509x2_3
private theorem p66509x0_3 : Sum (page 66509) 0 91 (-7592) := join (a:=0) (n:=32) (m:=59) (z:=13838) (w:=(-21430)) p66509x0_1 p66509x1_3
private theorem r66509 : Mixed 66509 66510 := rect_one (certify (K:=161) (blocks:=91) (s:=(-779)) (t:=(-7592)) (by decide +kernel) s66509x0_1 p66509x0_3 (by decide +kernel))
private theorem g66509 : Mixed 66510 66523 := from_sparse (skip_interval (n:=13) (w:=0x2038201202058100a0201841c602) (by decide +kernel))
private theorem s66523x0_1 : Sum (candidate 66523) 1 161 (-798) := checked (by decide +kernel)
private theorem p66523x0_1 : Sum (page 66523) 0 32 13825 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66523x1_2 : Sum (page 66523) 32 32 (-11157) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66523x2_3 : Sum (page 66523) 64 27 (-10241) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66523x1_3 : Sum (page 66523) 32 59 (-21398) := join (a:=32) (n:=32) (m:=27) (z:=(-11157)) (w:=(-10241)) p66523x1_2 p66523x2_3
private theorem p66523x0_3 : Sum (page 66523) 0 91 (-7573) := join (a:=0) (n:=32) (m:=59) (z:=13825) (w:=(-21398)) p66523x0_1 p66523x1_3
private theorem r66523 : Mixed 66523 66524 := rect_one (certify (K:=161) (blocks:=91) (s:=(-798)) (t:=(-7573)) (by decide +kernel) s66523x0_1 p66523x0_3 (by decide +kernel))
private theorem g66523 : Mixed 66524 66529 := from_sparse (skip_interval (n:=5) (w:=0x20238080604) (by decide +kernel))
private theorem s66529x0_1 : Sum (candidate 66529) 1 161 (-809) := checked (by decide +kernel)
private theorem p66529x0_1 : Sum (page 66529) 0 32 13865 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66529x1_2 : Sum (page 66529) 32 32 (-11185) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66529x2_3 : Sum (page 66529) 64 27 (-10242) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66529x1_3 : Sum (page 66529) 32 59 (-21427) := join (a:=32) (n:=32) (m:=27) (z:=(-11185)) (w:=(-10242)) p66529x1_2 p66529x2_3
private theorem p66529x0_3 : Sum (page 66529) 0 91 (-7562) := join (a:=0) (n:=32) (m:=59) (z:=13865) (w:=(-21427)) p66529x0_1 p66529x1_3
private theorem r66529 : Mixed 66529 66530 := rect_one (certify (K:=161) (blocks:=91) (s:=(-809)) (t:=(-7562)) (by decide +kernel) s66529x0_1 p66529x0_3 (by decide +kernel))
private theorem g66529 : Mixed 66530 66533 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s66533x0_1 : Sum (candidate 66533) 1 161 (-835) := checked (by decide +kernel)
private theorem p66533x0_1 : Sum (page 66533) 0 32 13864 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66533x1_2 : Sum (page 66533) 32 32 (-11174) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66533x2_3 : Sum (page 66533) 64 27 (-10226) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66533x1_3 : Sum (page 66533) 32 59 (-21400) := join (a:=32) (n:=32) (m:=27) (z:=(-11174)) (w:=(-10226)) p66533x1_2 p66533x2_3
private theorem p66533x0_3 : Sum (page 66533) 0 91 (-7536) := join (a:=0) (n:=32) (m:=59) (z:=13864) (w:=(-21400)) p66533x0_1 p66533x1_3
private theorem r66533 : Mixed 66533 66534 := rect_one (certify (K:=161) (blocks:=91) (s:=(-835)) (t:=(-7536)) (by decide +kernel) s66533x0_1 p66533x0_3 (by decide +kernel))
private theorem g66533 : Mixed 66534 66541 := from_sparse (skip_interval (n:=7) (w:=0x101602048200a02) (by decide +kernel))
private theorem s66541x0_1 : Sum (candidate 66541) 1 161 (-882) := checked (by decide +kernel)
private theorem p66541x0_1 : Sum (page 66541) 0 32 13896 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66541x1_2 : Sum (page 66541) 32 32 (-11150) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66541x2_3 : Sum (page 66541) 64 27 (-10235) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66541x1_3 : Sum (page 66541) 32 59 (-21385) := join (a:=32) (n:=32) (m:=27) (z:=(-11150)) (w:=(-10235)) p66541x1_2 p66541x2_3
private theorem p66541x0_3 : Sum (page 66541) 0 91 (-7489) := join (a:=0) (n:=32) (m:=59) (z:=13896) (w:=(-21385)) p66541x0_1 p66541x1_3
private theorem r66541 : Mixed 66541 66542 := rect_one (certify (K:=161) (blocks:=91) (s:=(-882)) (t:=(-7489)) (by decide +kernel) s66541x0_1 p66541x0_3 (by decide +kernel))
private theorem g66541 : Mixed 66542 66553 := from_sparse (skip_interval (n:=11) (w:=0x207a02018101a02028400602) (by decide +kernel))
private theorem s66553x0_1 : Sum (candidate 66553) 1 161 (-849) := checked (by decide +kernel)
private theorem p66553x0_1 : Sum (page 66553) 0 32 13808 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66553x1_2 : Sum (page 66553) 32 32 (-11085) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66553x2_3 : Sum (page 66553) 64 27 (-10245) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66553x1_3 : Sum (page 66553) 32 59 (-21330) := join (a:=32) (n:=32) (m:=27) (z:=(-11085)) (w:=(-10245)) p66553x1_2 p66553x2_3
private theorem p66553x0_3 : Sum (page 66553) 0 91 (-7522) := join (a:=0) (n:=32) (m:=59) (z:=13808) (w:=(-21330)) p66553x0_1 p66553x1_3
private theorem r66553 : Mixed 66553 66554 := rect_one (certify (K:=161) (blocks:=91) (s:=(-849)) (t:=(-7522)) (by decide +kernel) s66553x0_1 p66553x0_3 (by decide +kernel))
private theorem g66553 : Mixed 66554 66569 := from_sparse (skip_interval (n:=15) (w:=0x200602028100e0201904ca02098103602) (by decide +kernel))
private theorem s66569x0_1 : Sum (candidate 66569) 1 161 (-822) := checked (by decide +kernel)
private theorem p66569x0_1 : Sum (page 66569) 0 32 13780 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66569x1_2 : Sum (page 66569) 32 32 (-11097) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66569x2_3 : Sum (page 66569) 64 27 (-10232) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66569x1_3 : Sum (page 66569) 32 59 (-21329) := join (a:=32) (n:=32) (m:=27) (z:=(-11097)) (w:=(-10232)) p66569x1_2 p66569x2_3
private theorem p66569x0_3 : Sum (page 66569) 0 91 (-7549) := join (a:=0) (n:=32) (m:=59) (z:=13780) (w:=(-21329)) p66569x0_1 p66569x1_3
private theorem r66569 : Mixed 66569 66570 := rect_one (certify (K:=161) (blocks:=91) (s:=(-822)) (t:=(-7549)) (by decide +kernel) s66569x0_1 p66569x0_3 (by decide +kernel))
private theorem g66569 : Mixed 66570 66571 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s66571x0_1 : Sum (candidate 66571) 1 161 (-836) := checked (by decide +kernel)
private theorem p66571x0_1 : Sum (page 66571) 0 32 13775 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66571x1_2 : Sum (page 66571) 32 32 (-11093) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66571x2_3 : Sum (page 66571) 64 27 (-10217) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66571x1_3 : Sum (page 66571) 32 59 (-21310) := join (a:=32) (n:=32) (m:=27) (z:=(-11093)) (w:=(-10217)) p66571x1_2 p66571x2_3
private theorem p66571x0_3 : Sum (page 66571) 0 91 (-7535) := join (a:=0) (n:=32) (m:=59) (z:=13775) (w:=(-21310)) p66571x0_1 p66571x1_3
private theorem r66571 : Mixed 66571 66572 := rect_one (certify (K:=161) (blocks:=91) (s:=(-836)) (t:=(-7535)) (by decide +kernel) s66571x0_1 p66571x0_3 (by decide +kernel))
private theorem g66571 : Mixed 66572 66587 := from_sparse (skip_interval (n:=15) (w:=0x80608058091604018080e100c8081204) (by decide +kernel))
private theorem s66587x0_1 : Sum (candidate 66587) 1 161 (-869) := checked (by decide +kernel)
private theorem p66587x0_1 : Sum (page 66587) 0 32 13772 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66587x1_2 : Sum (page 66587) 32 32 (-11091) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66587x2_3 : Sum (page 66587) 64 27 (-10183) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66587x1_3 : Sum (page 66587) 32 59 (-21274) := join (a:=32) (n:=32) (m:=27) (z:=(-11091)) (w:=(-10183)) p66587x1_2 p66587x2_3
private theorem p66587x0_3 : Sum (page 66587) 0 91 (-7502) := join (a:=0) (n:=32) (m:=59) (z:=13772) (w:=(-21274)) p66587x0_1 p66587x1_3
private theorem r66587 : Mixed 66587 66588 := rect_one (certify (K:=161) (blocks:=91) (s:=(-869)) (t:=(-7502)) (by decide +kernel) s66587x0_1 p66587x0_3 (by decide +kernel))
private theorem g66587 : Mixed 66588 66593 := from_sparse (skip_interval (n:=5) (w:=0x20048082204) (by decide +kernel))
private theorem s66593x0_1 : Sum (candidate 66593) 1 161 (-841) := checked (by decide +kernel)
private theorem p66593x0_1 : Sum (page 66593) 0 32 13783 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66593x1_2 : Sum (page 66593) 32 32 (-11138) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66593x2_3 : Sum (page 66593) 64 27 (-10175) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66593x1_3 : Sum (page 66593) 32 59 (-21313) := join (a:=32) (n:=32) (m:=27) (z:=(-11138)) (w:=(-10175)) p66593x1_2 p66593x2_3
private theorem p66593x0_3 : Sum (page 66593) 0 91 (-7530) := join (a:=0) (n:=32) (m:=59) (z:=13783) (w:=(-21313)) p66593x0_1 p66593x1_3
private theorem r66593 : Mixed 66593 66594 := rect_one (certify (K:=161) (blocks:=91) (s:=(-841)) (t:=(-7530)) (by decide +kernel) s66593x0_1 p66593x0_3 (by decide +kernel))
private theorem g66593 : Mixed 66594 66601 := from_sparse (skip_interval (n:=7) (w:=0x201a02018100a02) (by decide +kernel))
private theorem s66601x0_1 : Sum (candidate 66601) 1 161 (-854) := checked (by decide +kernel)
private theorem p66601x0_1 : Sum (page 66601) 0 32 13811 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66601x1_2 : Sum (page 66601) 32 32 (-11119) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66601x2_3 : Sum (page 66601) 64 27 (-10209) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66601x1_3 : Sum (page 66601) 32 59 (-21328) := join (a:=32) (n:=32) (m:=27) (z:=(-11119)) (w:=(-10209)) p66601x1_2 p66601x2_3
private theorem p66601x0_3 : Sum (page 66601) 0 91 (-7517) := join (a:=0) (n:=32) (m:=59) (z:=13811) (w:=(-21328)) p66601x0_1 p66601x1_3
private theorem r66601 : Mixed 66601 66602 := rect_one (certify (K:=161) (blocks:=91) (s:=(-854)) (t:=(-7517)) (by decide +kernel) s66601x0_1 p66601x0_3 (by decide +kernel))
private theorem g66601 : Mixed 66602 66617 := from_sparse (skip_interval (n:=15) (w:=0x2006020e81076020d8405602028100602) (by decide +kernel))
private theorem s66617x0_1 : Sum (candidate 66617) 1 161 (-895) := checked (by decide +kernel)
private theorem p66617x0_1 : Sum (page 66617) 0 32 13842 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66617x1_2 : Sum (page 66617) 32 32 (-11117) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66617x2_3 : Sum (page 66617) 64 27 (-10201) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66617x1_3 : Sum (page 66617) 32 59 (-21318) := join (a:=32) (n:=32) (m:=27) (z:=(-11117)) (w:=(-10201)) p66617x1_2 p66617x2_3
private theorem p66617x0_3 : Sum (page 66617) 0 91 (-7476) := join (a:=0) (n:=32) (m:=59) (z:=13842) (w:=(-21318)) p66617x0_1 p66617x1_3
private theorem r66617 : Mixed 66617 66618 := rect_one (certify (K:=161) (blocks:=91) (s:=(-895)) (t:=(-7476)) (by decide +kernel) s66617x0_1 p66617x0_3 (by decide +kernel))
private theorem g66617 : Mixed 66618 66629 := from_sparse (skip_interval (n:=11) (w:=0x1012023e9002202018100e02) (by decide +kernel))
private theorem s66629x0_1 : Sum (candidate 66629) 1 161 (-878) := checked (by decide +kernel)
private theorem p66629x0_1 : Sum (page 66629) 0 32 13861 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66629x1_2 : Sum (page 66629) 32 32 (-11136) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66629x2_3 : Sum (page 66629) 64 27 (-10218) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66629x1_3 : Sum (page 66629) 32 59 (-21354) := join (a:=32) (n:=32) (m:=27) (z:=(-11136)) (w:=(-10218)) p66629x1_2 p66629x2_3
private theorem p66629x0_3 : Sum (page 66629) 0 91 (-7493) := join (a:=0) (n:=32) (m:=59) (z:=13861) (w:=(-21354)) p66629x0_1 p66629x1_3
private theorem r66629 : Mixed 66629 66630 := rect_one (certify (K:=161) (blocks:=91) (s:=(-878)) (t:=(-7493)) (by decide +kernel) s66629x0_1 p66629x0_3 (by decide +kernel))
private theorem g66629 : Mixed 66630 66643 := from_sparse (skip_interval (n:=13) (w:=0x2338400602128100a02018202e02) (by decide +kernel))
private theorem s66643x0_1 : Sum (candidate 66643) 1 161 (-887) := checked (by decide +kernel)
private theorem p66643x0_1 : Sum (page 66643) 0 32 13823 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66643x1_2 : Sum (page 66643) 32 32 (-11127) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66643x2_3 : Sum (page 66643) 64 27 (-10180) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66643x1_3 : Sum (page 66643) 32 59 (-21307) := join (a:=32) (n:=32) (m:=27) (z:=(-11127)) (w:=(-10180)) p66643x1_2 p66643x2_3
private theorem p66643x0_3 : Sum (page 66643) 0 91 (-7484) := join (a:=0) (n:=32) (m:=59) (z:=13823) (w:=(-21307)) p66643x0_1 p66643x1_3
private theorem r66643 : Mixed 66643 66644 := rect_one (certify (K:=161) (blocks:=91) (s:=(-887)) (t:=(-7484)) (by decide +kernel) s66643x0_1 p66643x0_3 (by decide +kernel))
private theorem g66643 : Mixed 66644 66653 := from_sparse (skip_interval (n:=9) (w:=0x4018081608038081204) (by decide +kernel))
private theorem s66653x0_1 : Sum (candidate 66653) 1 161 (-853) := checked (by decide +kernel)
private theorem p66653x0_1 : Sum (page 66653) 0 32 13801 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66653x1_2 : Sum (page 66653) 32 32 (-11154) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66653x2_3 : Sum (page 66653) 64 27 (-10165) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66653x1_3 : Sum (page 66653) 32 59 (-21319) := join (a:=32) (n:=32) (m:=27) (z:=(-11154)) (w:=(-10165)) p66653x1_2 p66653x2_3
private theorem p66653x0_3 : Sum (page 66653) 0 91 (-7518) := join (a:=0) (n:=32) (m:=59) (z:=13801) (w:=(-21319)) p66653x0_1 p66653x1_3
private theorem r66653 : Mixed 66653 66654 := rect_one (certify (K:=161) (blocks:=91) (s:=(-853)) (t:=(-7518)) (by decide +kernel) s66653x0_1 p66653x0_3 (by decide +kernel))
private theorem g66653 : Mixed 66654 66683 := from_sparse (skip_interval (n:=29) (w:=0x20482106020681006021e840f20201811460202820a202038117e02018800a02) (by decide +kernel))
private theorem s66683x0_1 : Sum (candidate 66683) 1 160 (-814) := checked (by decide +kernel)
private theorem p66683x0_1 : Sum (page 66683) 0 32 13810 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66683x1_2 : Sum (page 66683) 32 32 (-11153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66683x2_3 : Sum (page 66683) 64 27 (-10162) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66683x1_3 : Sum (page 66683) 32 59 (-21315) := join (a:=32) (n:=32) (m:=27) (z:=(-11153)) (w:=(-10162)) p66683x1_2 p66683x2_3
private theorem p66683x0_3 : Sum (page 66683) 0 91 (-7505) := join (a:=0) (n:=32) (m:=59) (z:=13810) (w:=(-21315)) p66683x0_1 p66683x1_3
private theorem r66683 : Mixed 66683 66684 := rect_one (certify (K:=160) (blocks:=91) (s:=(-814)) (t:=(-7505)) (by decide +kernel) s66683x0_1 p66683x0_3 (by decide +kernel))
private theorem g66683 : Mixed 66684 66697 := from_sparse (skip_interval (n:=13) (w:=0x8028080604088086280018080a04) (by decide +kernel))
private theorem s66697x0_1 : Sum (candidate 66697) 1 160 (-770) := checked (by decide +kernel)
private theorem p66697x0_1 : Sum (page 66697) 0 32 13787 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66697x1_2 : Sum (page 66697) 32 32 (-11141) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66697x2_3 : Sum (page 66697) 64 27 (-10195) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66697x1_3 : Sum (page 66697) 32 59 (-21336) := join (a:=32) (n:=32) (m:=27) (z:=(-11141)) (w:=(-10195)) p66697x1_2 p66697x2_3
private theorem p66697x0_3 : Sum (page 66697) 0 91 (-7549) := join (a:=0) (n:=32) (m:=59) (z:=13787) (w:=(-21336)) p66697x0_1 p66697x1_3
private theorem r66697 : Mixed 66697 66698 := rect_one (certify (K:=160) (blocks:=91) (s:=(-770)) (t:=(-7549)) (by decide +kernel) s66697x0_1 p66697x0_3 (by decide +kernel))
private theorem g66697 : Mixed 66698 66701 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s66701x0_1 : Sum (candidate 66701) 1 160 (-738) := checked (by decide +kernel)
private theorem p66701x0_1 : Sum (page 66701) 0 32 13757 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66701x1_2 : Sum (page 66701) 32 32 (-11133) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66701x2_3 : Sum (page 66701) 64 27 (-10205) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66701x1_3 : Sum (page 66701) 32 59 (-21338) := join (a:=32) (n:=32) (m:=27) (z:=(-11133)) (w:=(-10205)) p66701x1_2 p66701x2_3
private theorem p66701x0_3 : Sum (page 66701) 0 91 (-7581) := join (a:=0) (n:=32) (m:=59) (z:=13757) (w:=(-21338)) p66701x0_1 p66701x1_3
private theorem r66701 : Mixed 66701 66702 := rect_one (certify (K:=160) (blocks:=91) (s:=(-738)) (t:=(-7581)) (by decide +kernel) s66701x0_1 p66701x0_3 (by decide +kernel))
private theorem g66701 : Mixed 66702 66713 := from_sparse (skip_interval (n:=11) (w:=0x200602098105202018400e02) (by decide +kernel))
private theorem s66713x0_1 : Sum (candidate 66713) 1 160 (-788) := checked (by decide +kernel)
private theorem p66713x0_1 : Sum (page 66713) 0 32 13764 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66713x1_2 : Sum (page 66713) 32 32 (-11084) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66713x2_3 : Sum (page 66713) 64 27 (-10211) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66713x1_3 : Sum (page 66713) 32 59 (-21295) := join (a:=32) (n:=32) (m:=27) (z:=(-11084)) (w:=(-10211)) p66713x1_2 p66713x2_3
private theorem p66713x0_3 : Sum (page 66713) 0 91 (-7531) := join (a:=0) (n:=32) (m:=59) (z:=13764) (w:=(-21295)) p66713x0_1 p66713x1_3
private theorem r66713 : Mixed 66713 66714 := rect_one (certify (K:=160) (blocks:=91) (s:=(-788)) (t:=(-7531)) (by decide +kernel) s66713x0_1 p66713x0_3 (by decide +kernel))
private theorem g66713 : Mixed 66714 66721 := from_sparse (skip_interval (n:=7) (w:=0x8112020d8100a02) (by decide +kernel))
private theorem s66721x0_1 : Sum (candidate 66721) 1 160 (-779) := checked (by decide +kernel)
private theorem p66721x0_1 : Sum (page 66721) 0 32 13763 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66721x1_2 : Sum (page 66721) 32 32 (-11109) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66721x2_3 : Sum (page 66721) 64 27 (-10194) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66721x1_3 : Sum (page 66721) 32 59 (-21303) := join (a:=32) (n:=32) (m:=27) (z:=(-11109)) (w:=(-10194)) p66721x1_2 p66721x2_3
private theorem p66721x0_3 : Sum (page 66721) 0 91 (-7540) := join (a:=0) (n:=32) (m:=59) (z:=13763) (w:=(-21303)) p66721x0_1 p66721x1_3
private theorem r66721 : Mixed 66721 66722 := rect_one (certify (K:=160) (blocks:=91) (s:=(-779)) (t:=(-7540)) (by decide +kernel) s66721x0_1 p66721x0_3 (by decide +kernel))
private theorem g66721 : Mixed 66722 66733 := from_sparse (skip_interval (n:=11) (w:=0x100e02018206a020c8100602) (by decide +kernel))
private theorem s66733x0_1 : Sum (candidate 66733) 1 160 (-766) := checked (by decide +kernel)
private theorem p66733x0_1 : Sum (page 66733) 0 32 13791 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66733x1_2 : Sum (page 66733) 32 32 (-11145) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66733x2_3 : Sum (page 66733) 64 27 (-10199) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66733x1_3 : Sum (page 66733) 32 59 (-21344) := join (a:=32) (n:=32) (m:=27) (z:=(-11145)) (w:=(-10199)) p66733x1_2 p66733x2_3
private theorem p66733x0_3 : Sum (page 66733) 0 91 (-7553) := join (a:=0) (n:=32) (m:=59) (z:=13791) (w:=(-21344)) p66733x0_1 p66733x1_3
private theorem r66733 : Mixed 66733 66734 := rect_one (certify (K:=160) (blocks:=91) (s:=(-766)) (t:=(-7553)) (by decide +kernel) s66733x0_1 p66733x0_3 (by decide +kernel))
private theorem g66733 : Mixed 66734 66739 := from_sparse (skip_interval (n:=5) (w:=0x2058401202) (by decide +kernel))
private theorem s66739x0_1 : Sum (candidate 66739) 1 160 (-757) := checked (by decide +kernel)
private theorem p66739x0_1 : Sum (page 66739) 0 32 13794 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66739x1_2 : Sum (page 66739) 32 32 (-11167) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66739x2_3 : Sum (page 66739) 64 27 (-10189) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66739x1_3 : Sum (page 66739) 32 59 (-21356) := join (a:=32) (n:=32) (m:=27) (z:=(-11167)) (w:=(-10189)) p66739x1_2 p66739x2_3
private theorem p66739x0_3 : Sum (page 66739) 0 91 (-7562) := join (a:=0) (n:=32) (m:=59) (z:=13794) (w:=(-21356)) p66739x0_1 p66739x1_3
private theorem r66739 : Mixed 66739 66740 := rect_one (certify (K:=160) (blocks:=91) (s:=(-757)) (t:=(-7562)) (by decide +kernel) s66739x0_1 p66739x0_3 (by decide +kernel))
private theorem g66739 : Mixed 66740 66749 := from_sparse (skip_interval (n:=9) (w:=0x4018080a080f8080604) (by decide +kernel))
private theorem s66749x0_1 : Sum (candidate 66749) 1 160 (-778) := checked (by decide +kernel)
private theorem p66749x0_1 : Sum (page 66749) 0 32 13780 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66749x1_2 : Sum (page 66749) 32 32 (-11131) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66749x2_3 : Sum (page 66749) 64 27 (-10190) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66749x1_3 : Sum (page 66749) 32 59 (-21321) := join (a:=32) (n:=32) (m:=27) (z:=(-11131)) (w:=(-10190)) p66749x1_2 p66749x2_3
private theorem p66749x0_3 : Sum (page 66749) 0 91 (-7541) := join (a:=0) (n:=32) (m:=59) (z:=13780) (w:=(-21321)) p66749x0_1 p66749x1_3
private theorem r66749 : Mixed 66749 66750 := rect_one (certify (K:=160) (blocks:=91) (s:=(-778)) (t:=(-7541)) (by decide +kernel) s66749x0_1 p66749x0_3 (by decide +kernel))
private theorem g66749 : Mixed 66750 66751 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s66751x0_1 : Sum (candidate 66751) 1 160 (-776) := checked (by decide +kernel)
private theorem p66751x0_1 : Sum (page 66751) 0 32 13768 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66751x1_2 : Sum (page 66751) 32 32 (-11122) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66751x2_3 : Sum (page 66751) 64 27 (-10189) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66751x1_3 : Sum (page 66751) 32 59 (-21311) := join (a:=32) (n:=32) (m:=27) (z:=(-11122)) (w:=(-10189)) p66751x1_2 p66751x2_3
private theorem p66751x0_3 : Sum (page 66751) 0 91 (-7543) := join (a:=0) (n:=32) (m:=59) (z:=13768) (w:=(-21311)) p66751x0_1 p66751x1_3
private theorem r66751 : Mixed 66751 66752 := rect_one (certify (K:=160) (blocks:=91) (s:=(-776)) (t:=(-7543)) (by decide +kernel) s66751x0_1 p66751x0_3 (by decide +kernel))
private theorem g66751 : Mixed 66752 66763 := from_sparse (skip_interval (n:=11) (w:=0x8ca0801809e204028081240) (by decide +kernel))
private theorem s66763x0_1 : Sum (candidate 66763) 1 160 (-813) := checked (by decide +kernel)
private theorem p66763x0_1 : Sum (page 66763) 0 32 13799 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66763x1_2 : Sum (page 66763) 32 32 (-11123) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66763x2_3 : Sum (page 66763) 64 27 (-10182) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66763x1_3 : Sum (page 66763) 32 59 (-21305) := join (a:=32) (n:=32) (m:=27) (z:=(-11123)) (w:=(-10182)) p66763x1_2 p66763x2_3
private theorem p66763x0_3 : Sum (page 66763) 0 91 (-7506) := join (a:=0) (n:=32) (m:=59) (z:=13799) (w:=(-21305)) p66763x0_1 p66763x1_3
private theorem r66763 : Mixed 66763 66764 := rect_one (certify (K:=160) (blocks:=91) (s:=(-813)) (t:=(-7506)) (by decide +kernel) s66763x0_1 p66763x0_3 (by decide +kernel))
private theorem g66763 : Mixed 66764 66791 := from_sparse (skip_interval (n:=27) (w:=0x81204188080a200180816041580806080c8080e040d8082e10598080604) (by decide +kernel))
private theorem s66791x0_1 : Sum (candidate 66791) 1 160 (-806) := checked (by decide +kernel)
private theorem p66791x0_1 : Sum (page 66791) 0 32 13830 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66791x1_2 : Sum (page 66791) 32 32 (-11152) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66791x2_3 : Sum (page 66791) 64 27 (-10191) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66791x1_3 : Sum (page 66791) 32 59 (-21343) := join (a:=32) (n:=32) (m:=27) (z:=(-11152)) (w:=(-10191)) p66791x1_2 p66791x2_3
private theorem p66791x0_3 : Sum (page 66791) 0 91 (-7513) := join (a:=0) (n:=32) (m:=59) (z:=13830) (w:=(-21343)) p66791x0_1 p66791x1_3
private theorem r66791 : Mixed 66791 66792 := rect_one (certify (K:=160) (blocks:=91) (s:=(-806)) (t:=(-7513)) (by decide +kernel) s66791x0_1 p66791x0_3 (by decide +kernel))
private theorem g66791 : Mixed 66792 66797 := from_sparse (skip_interval (n:=5) (w:=0x4018082208) (by decide +kernel))
private theorem s66797x0_1 : Sum (candidate 66797) 1 160 (-824) := checked (by decide +kernel)
private theorem p66797x0_1 : Sum (page 66797) 0 32 13818 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66797x1_2 : Sum (page 66797) 32 32 (-11122) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66797x2_3 : Sum (page 66797) 64 27 (-10191) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66797x1_3 : Sum (page 66797) 32 59 (-21313) := join (a:=32) (n:=32) (m:=27) (z:=(-11122)) (w:=(-10191)) p66797x1_2 p66797x2_3
private theorem p66797x0_3 : Sum (page 66797) 0 91 (-7495) := join (a:=0) (n:=32) (m:=59) (z:=13818) (w:=(-21313)) p66797x0_1 p66797x1_3
private theorem r66797 : Mixed 66797 66798 := rect_one (certify (K:=160) (blocks:=91) (s:=(-824)) (t:=(-7495)) (by decide +kernel) s66797x0_1 p66797x0_3 (by decide +kernel))
private theorem g66797 : Mixed 66798 66809 := from_sparse (skip_interval (n:=11) (w:=0x201202028101602018408602) (by decide +kernel))
private theorem s66809x0_1 : Sum (candidate 66809) 1 160 (-748) := checked (by decide +kernel)
private theorem p66809x0_1 : Sum (page 66809) 0 32 13771 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66809x1_2 : Sum (page 66809) 32 32 (-11153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66809x2_3 : Sum (page 66809) 64 27 (-10189) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66809x1_3 : Sum (page 66809) 32 59 (-21342) := join (a:=32) (n:=32) (m:=27) (z:=(-11153)) (w:=(-10189)) p66809x1_2 p66809x2_3
private theorem p66809x0_3 : Sum (page 66809) 0 91 (-7571) := join (a:=0) (n:=32) (m:=59) (z:=13771) (w:=(-21342)) p66809x0_1 p66809x1_3
private theorem r66809 : Mixed 66809 66810 := rect_one (certify (K:=160) (blocks:=91) (s:=(-748)) (t:=(-7571)) (by decide +kernel) s66809x0_1 p66809x0_3 (by decide +kernel))
private theorem g66809 : Mixed 66810 66821 := from_sparse (skip_interval (n:=11) (w:=0x10060236c000a02018108e02) (by decide +kernel))
private theorem s66821x0_1 : Sum (candidate 66821) 1 160 (-766) := checked (by decide +kernel)
private theorem p66821x0_1 : Sum (page 66821) 0 32 13742 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66821x1_2 : Sum (page 66821) 32 32 (-11109) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66821x2_3 : Sum (page 66821) 64 27 (-10186) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66821x1_3 : Sum (page 66821) 32 59 (-21295) := join (a:=32) (n:=32) (m:=27) (z:=(-11109)) (w:=(-10186)) p66821x1_2 p66821x2_3
private theorem p66821x0_3 : Sum (page 66821) 0 91 (-7553) := join (a:=0) (n:=32) (m:=59) (z:=13742) (w:=(-21295)) p66821x0_1 p66821x1_3
private theorem r66821 : Mixed 66821 66822 := rect_one (certify (K:=160) (blocks:=91) (s:=(-766)) (t:=(-7553)) (by decide +kernel) s66821x0_1 p66821x0_3 (by decide +kernel))
private theorem g66821 : Mixed 66822 66841 := from_sparse (skip_interval (n:=19) (w:=0x20b202018100a02068400602038102202798202602) (by decide +kernel))
private theorem s66841x0_1 : Sum (candidate 66841) 1 160 (-782) := checked (by decide +kernel)
private theorem p66841x0_1 : Sum (page 66841) 0 32 13737 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66841x1_2 : Sum (page 66841) 32 32 (-11080) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66841x2_3 : Sum (page 66841) 64 27 (-10194) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66841x1_3 : Sum (page 66841) 32 59 (-21274) := join (a:=32) (n:=32) (m:=27) (z:=(-11080)) (w:=(-10194)) p66841x1_2 p66841x2_3
private theorem p66841x0_3 : Sum (page 66841) 0 91 (-7537) := join (a:=0) (n:=32) (m:=59) (z:=13737) (w:=(-21274)) p66841x0_1 p66841x1_3
private theorem r66841 : Mixed 66841 66842 := rect_one (certify (K:=160) (blocks:=91) (s:=(-782)) (t:=(-7537)) (by decide +kernel) s66841x0_1 p66841x0_3 (by decide +kernel))
private theorem g66841 : Mixed 66842 66851 := from_sparse (skip_interval (n:=9) (w:=0x2018801602028101202) (by decide +kernel))
private theorem s66851x0_1 : Sum (candidate 66851) 1 160 (-834) := checked (by decide +kernel)
private theorem p66851x0_1 : Sum (page 66851) 0 32 13779 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66851x1_2 : Sum (page 66851) 32 32 (-11065) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66851x2_3 : Sum (page 66851) 64 27 (-10199) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66851x1_3 : Sum (page 66851) 32 59 (-21264) := join (a:=32) (n:=32) (m:=27) (z:=(-11065)) (w:=(-10199)) p66851x1_2 p66851x2_3
private theorem p66851x0_3 : Sum (page 66851) 0 91 (-7485) := join (a:=0) (n:=32) (m:=59) (z:=13779) (w:=(-21264)) p66851x0_1 p66851x1_3
private theorem r66851 : Mixed 66851 66852 := rect_one (certify (K:=160) (blocks:=91) (s:=(-834)) (t:=(-7485)) (by decide +kernel) s66851x0_1 p66851x0_3 (by decide +kernel))
private theorem g66851 : Mixed 66852 66853 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s66853x0_1 : Sum (candidate 66853) 1 160 (-819) := checked (by decide +kernel)
private theorem p66853x0_1 : Sum (page 66853) 0 32 13782 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66853x1_2 : Sum (page 66853) 32 32 (-11079) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66853x2_3 : Sum (page 66853) 64 27 (-10203) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66853x1_3 : Sum (page 66853) 32 59 (-21282) := join (a:=32) (n:=32) (m:=27) (z:=(-11079)) (w:=(-10203)) p66853x1_2 p66853x2_3
private theorem p66853x0_3 : Sum (page 66853) 0 91 (-7500) := join (a:=0) (n:=32) (m:=59) (z:=13782) (w:=(-21282)) p66853x0_1 p66853x1_3
private theorem r66853 : Mixed 66853 66854 := rect_one (certify (K:=160) (blocks:=91) (s:=(-819)) (t:=(-7500)) (by decide +kernel) s66853x0_1 p66853x0_3 (by decide +kernel))
private theorem g66853 : Mixed 66854 66863 := from_sparse (skip_interval (n:=9) (w:=0x2048101a02038200602) (by decide +kernel))
private theorem s66863x0_1 : Sum (candidate 66863) 1 160 (-840) := checked (by decide +kernel)
private theorem p66863x0_1 : Sum (page 66863) 0 32 13765 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66863x1_2 : Sum (page 66863) 32 32 (-11024) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66863x2_3 : Sum (page 66863) 64 27 (-10220) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66863x1_3 : Sum (page 66863) 32 59 (-21244) := join (a:=32) (n:=32) (m:=27) (z:=(-11024)) (w:=(-10220)) p66863x1_2 p66863x2_3
private theorem p66863x0_3 : Sum (page 66863) 0 91 (-7479) := join (a:=0) (n:=32) (m:=59) (z:=13765) (w:=(-21244)) p66863x0_1 p66863x1_3
private theorem r66863 : Mixed 66863 66864 := rect_one (certify (K:=160) (blocks:=91) (s:=(-840)) (t:=(-7479)) (by decide +kernel) s66863x0_1 p66863x0_3 (by decide +kernel))
private theorem g66863 : Mixed 66864 66877 := from_sparse (skip_interval (n:=13) (w:=0x4358080608038081604018080a10) (by decide +kernel))
private theorem s66877x0_1 : Sum (candidate 66877) 1 160 (-819) := checked (by decide +kernel)
private theorem p66877x0_1 : Sum (page 66877) 0 32 13752 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66877x1_2 : Sum (page 66877) 32 32 (-11036) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66877x2_3 : Sum (page 66877) 64 27 (-10216) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66877x1_3 : Sum (page 66877) 32 59 (-21252) := join (a:=32) (n:=32) (m:=27) (z:=(-11036)) (w:=(-10216)) p66877x1_2 p66877x2_3
private theorem p66877x0_3 : Sum (page 66877) 0 91 (-7500) := join (a:=0) (n:=32) (m:=59) (z:=13752) (w:=(-21252)) p66877x0_1 p66877x1_3
private theorem r66877 : Mixed 66877 66878 := rect_one (certify (K:=160) (blocks:=91) (s:=(-819)) (t:=(-7500)) (by decide +kernel) s66877x0_1 p66877x0_3 (by decide +kernel))
private theorem g66877 : Mixed 66878 66883 := from_sparse (skip_interval (n:=5) (w:=0x2179003602) (by decide +kernel))
private theorem s66883x0_1 : Sum (candidate 66883) 1 160 (-822) := checked (by decide +kernel)
private theorem p66883x0_1 : Sum (page 66883) 0 32 13775 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66883x1_2 : Sum (page 66883) 32 32 (-11058) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66883x2_3 : Sum (page 66883) 64 27 (-10214) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66883x1_3 : Sum (page 66883) 32 59 (-21272) := join (a:=32) (n:=32) (m:=27) (z:=(-11058)) (w:=(-10214)) p66883x1_2 p66883x2_3
private theorem p66883x0_3 : Sum (page 66883) 0 91 (-7497) := join (a:=0) (n:=32) (m:=59) (z:=13775) (w:=(-21272)) p66883x0_1 p66883x1_3
private theorem r66883 : Mixed 66883 66884 := rect_one (certify (K:=160) (blocks:=91) (s:=(-822)) (t:=(-7497)) (by decide +kernel) s66883x0_1 p66883x0_3 (by decide +kernel))
private theorem g66883 : Mixed 66884 66889 := from_sparse (skip_interval (n:=5) (w:=0x8698080604) (by decide +kernel))
private theorem s66889x0_1 : Sum (candidate 66889) 1 160 (-831) := checked (by decide +kernel)
private theorem p66889x0_1 : Sum (page 66889) 0 32 13757 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66889x1_2 : Sum (page 66889) 32 32 (-11077) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66889x2_3 : Sum (page 66889) 64 27 (-10168) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66889x1_3 : Sum (page 66889) 32 59 (-21245) := join (a:=32) (n:=32) (m:=27) (z:=(-11077)) (w:=(-10168)) p66889x1_2 p66889x2_3
private theorem p66889x0_3 : Sum (page 66889) 0 91 (-7488) := join (a:=0) (n:=32) (m:=59) (z:=13757) (w:=(-21245)) p66889x0_1 p66889x1_3
private theorem r66889 : Mixed 66889 66890 := rect_one (certify (K:=160) (blocks:=91) (s:=(-831)) (t:=(-7488)) (by decide +kernel) s66889x0_1 p66889x0_3 (by decide +kernel))
private theorem g66889 : Mixed 66890 66919 := from_sparse (skip_interval (n:=29) (w:=0x21e8101202038801a02018102e020282006024a8100e02048400a024b8100602) (by decide +kernel))
private theorem s66919x0_1 : Sum (candidate 66919) 1 160 (-766) := checked (by decide +kernel)
private theorem p66919x0_1 : Sum (page 66919) 0 32 13710 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66919x1_2 : Sum (page 66919) 32 32 (-11061) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66919x2_3 : Sum (page 66919) 64 27 (-10202) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66919x1_3 : Sum (page 66919) 32 59 (-21263) := join (a:=32) (n:=32) (m:=27) (z:=(-11061)) (w:=(-10202)) p66919x1_2 p66919x2_3
private theorem p66919x0_3 : Sum (page 66919) 0 91 (-7553) := join (a:=0) (n:=32) (m:=59) (z:=13710) (w:=(-21263)) p66919x0_1 p66919x1_3
private theorem r66919 : Mixed 66919 66920 := rect_one (certify (K:=160) (blocks:=91) (s:=(-766)) (t:=(-7553)) (by decide +kernel) s66919x0_1 p66919x0_3 (by decide +kernel))
private theorem g66919 : Mixed 66920 66923 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s66923x0_1 : Sum (candidate 66923) 1 160 (-743) := checked (by decide +kernel)
private theorem p66923x0_1 : Sum (page 66923) 0 32 13740 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66923x1_2 : Sum (page 66923) 32 32 (-11094) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66923x2_3 : Sum (page 66923) 64 27 (-10222) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66923x1_3 : Sum (page 66923) 32 59 (-21316) := join (a:=32) (n:=32) (m:=27) (z:=(-11094)) (w:=(-10222)) p66923x1_2 p66923x2_3
private theorem p66923x0_3 : Sum (page 66923) 0 91 (-7576) := join (a:=0) (n:=32) (m:=59) (z:=13740) (w:=(-21316)) p66923x0_1 p66923x1_3
private theorem r66923 : Mixed 66923 66924 := rect_one (certify (K:=160) (blocks:=91) (s:=(-743)) (t:=(-7576)) (by decide +kernel) s66923x0_1 p66923x0_3 (by decide +kernel))
private theorem g66923 : Mixed 66924 66931 := from_sparse (skip_interval (n:=7) (w:=0x82210018083204) (by decide +kernel))
private theorem s66931x0_1 : Sum (candidate 66931) 1 160 (-778) := checked (by decide +kernel)
private theorem p66931x0_1 : Sum (page 66931) 0 32 13799 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66931x1_2 : Sum (page 66931) 32 32 (-11140) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66931x2_3 : Sum (page 66931) 64 27 (-10200) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66931x1_3 : Sum (page 66931) 32 59 (-21340) := join (a:=32) (n:=32) (m:=27) (z:=(-11140)) (w:=(-10200)) p66931x1_2 p66931x2_3
private theorem p66931x0_3 : Sum (page 66931) 0 91 (-7541) := join (a:=0) (n:=32) (m:=59) (z:=13799) (w:=(-21340)) p66931x0_1 p66931x1_3
private theorem r66931 : Mixed 66931 66932 := rect_one (certify (K:=160) (blocks:=91) (s:=(-778)) (t:=(-7541)) (by decide +kernel) s66931x0_1 p66931x0_3 (by decide +kernel))
private theorem g66931 : Mixed 66932 66943 := from_sparse (skip_interval (n:=11) (w:=0x80e04018081a08028083604) (by decide +kernel))
private theorem s66943x0_1 : Sum (candidate 66943) 1 160 (-766) := checked (by decide +kernel)
private theorem p66943x0_1 : Sum (page 66943) 0 32 13784 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66943x1_2 : Sum (page 66943) 32 32 (-11168) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66943x2_3 : Sum (page 66943) 64 27 (-10169) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66943x1_3 : Sum (page 66943) 32 59 (-21337) := join (a:=32) (n:=32) (m:=27) (z:=(-11168)) (w:=(-10169)) p66943x1_2 p66943x2_3
private theorem p66943x0_3 : Sum (page 66943) 0 91 (-7553) := join (a:=0) (n:=32) (m:=59) (z:=13784) (w:=(-21337)) p66943x0_1 p66943x1_3
private theorem r66943 : Mixed 66943 66944 := rect_one (certify (K:=160) (blocks:=91) (s:=(-766)) (t:=(-7553)) (by decide +kernel) s66943x0_1 p66943x0_3 (by decide +kernel))
private theorem g66943 : Mixed 66944 66947 := from_sparse (skip_interval (n:=3) (w:=0x80680) (by decide +kernel))
private theorem s66947x0_1 : Sum (candidate 66947) 1 160 (-769) := checked (by decide +kernel)
private theorem p66947x0_1 : Sum (page 66947) 0 32 13759 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66947x1_2 : Sum (page 66947) 32 32 (-11148) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66947x2_3 : Sum (page 66947) 64 27 (-10161) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66947x1_3 : Sum (page 66947) 32 59 (-21309) := join (a:=32) (n:=32) (m:=27) (z:=(-11148)) (w:=(-10161)) p66947x1_2 p66947x2_3
private theorem p66947x0_3 : Sum (page 66947) 0 91 (-7550) := join (a:=0) (n:=32) (m:=59) (z:=13759) (w:=(-21309)) p66947x0_1 p66947x1_3
private theorem r66947 : Mixed 66947 66948 := rect_one (certify (K:=160) (blocks:=91) (s:=(-769)) (t:=(-7550)) (by decide +kernel) s66947x0_1 p66947x0_3 (by decide +kernel))
private theorem g66947 : Mixed 66948 66949 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s66949x0_1 : Sum (candidate 66949) 1 160 (-793) := checked (by decide +kernel)
private theorem p66949x0_1 : Sum (page 66949) 0 32 13769 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66949x1_2 : Sum (page 66949) 32 32 (-11151) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66949x2_3 : Sum (page 66949) 64 27 (-10144) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66949x1_3 : Sum (page 66949) 32 59 (-21295) := join (a:=32) (n:=32) (m:=27) (z:=(-11151)) (w:=(-10144)) p66949x1_2 p66949x2_3
private theorem p66949x0_3 : Sum (page 66949) 0 91 (-7526) := join (a:=0) (n:=32) (m:=59) (z:=13769) (w:=(-21295)) p66949x0_1 p66949x1_3
private theorem r66949 : Mixed 66949 66950 := rect_one (certify (K:=160) (blocks:=91) (s:=(-793)) (t:=(-7526)) (by decide +kernel) s66949x0_1 p66949x0_3 (by decide +kernel))
private theorem g66949 : Mixed 66950 66959 := from_sparse (skip_interval (n:=9) (w:=0x2018100a020b8201202) (by decide +kernel))
private theorem s66959x0_1 : Sum (candidate 66959) 1 160 (-858) := checked (by decide +kernel)
private theorem p66959x0_1 : Sum (page 66959) 0 32 13805 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66959x1_2 : Sum (page 66959) 32 32 (-11119) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66959x2_3 : Sum (page 66959) 64 27 (-10147) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66959x1_3 : Sum (page 66959) 32 59 (-21266) := join (a:=32) (n:=32) (m:=27) (z:=(-11119)) (w:=(-10147)) p66959x1_2 p66959x2_3
private theorem p66959x0_3 : Sum (page 66959) 0 91 (-7461) := join (a:=0) (n:=32) (m:=59) (z:=13805) (w:=(-21266)) p66959x0_1 p66959x1_3
private theorem r66959 : Mixed 66959 66960 := rect_one (certify (K:=160) (blocks:=91) (s:=(-858)) (t:=(-7461)) (by decide +kernel) s66959x0_1 p66959x0_3 (by decide +kernel))
private theorem g66959 : Mixed 66960 66973 := from_sparse (skip_interval (n:=13) (w:=0x4608081208538080a04018083a10) (by decide +kernel))
private theorem s66973x0_1 : Sum (candidate 66973) 1 160 (-831) := checked (by decide +kernel)
private theorem p66973x0_1 : Sum (page 66973) 0 32 13762 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66973x1_2 : Sum (page 66973) 32 32 (-11113) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66973x2_3 : Sum (page 66973) 64 27 (-10137) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66973x1_3 : Sum (page 66973) 32 59 (-21250) := join (a:=32) (n:=32) (m:=27) (z:=(-11113)) (w:=(-10137)) p66973x1_2 p66973x2_3
private theorem p66973x0_3 : Sum (page 66973) 0 91 (-7488) := join (a:=0) (n:=32) (m:=59) (z:=13762) (w:=(-21250)) p66973x0_1 p66973x1_3
private theorem r66973 : Mixed 66973 66974 := rect_one (certify (K:=160) (blocks:=91) (s:=(-831)) (t:=(-7488)) (by decide +kernel) s66973x0_1 p66973x0_3 (by decide +kernel))
private theorem g66973 : Mixed 66974 66977 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem h0_1 : Mixed 66463 66464 := r66463
private theorem h1_2 : Mixed 66464 66467 := g66463
private theorem h2_3 : Mixed 66467 66468 := r66467
private theorem h1_3 : Mixed 66464 66468 := mixed_join (b:=66467) h1_2 h2_3
private theorem h0_3 : Mixed 66463 66468 := mixed_join (b:=66464) h0_1 h1_3
private theorem h3_4 : Mixed 66468 66491 := g66467
private theorem h4_5 : Mixed 66491 66492 := r66491
private theorem h5_6 : Mixed 66492 66499 := g66491
private theorem h4_6 : Mixed 66491 66499 := mixed_join (b:=66492) h4_5 h5_6
private theorem h3_6 : Mixed 66468 66499 := mixed_join (b:=66491) h3_4 h4_6
private theorem h0_6 : Mixed 66463 66499 := mixed_join (b:=66468) h0_3 h3_6
private theorem h6_7 : Mixed 66499 66500 := r66499
private theorem h7_8 : Mixed 66500 66509 := g66499
private theorem h8_9 : Mixed 66509 66510 := r66509
private theorem h7_9 : Mixed 66500 66510 := mixed_join (b:=66509) h7_8 h8_9
private theorem h6_9 : Mixed 66499 66510 := mixed_join (b:=66500) h6_7 h7_9
private theorem h9_10 : Mixed 66510 66523 := g66509
private theorem h10_11 : Mixed 66523 66524 := r66523
private theorem h11_12 : Mixed 66524 66529 := g66523
private theorem h10_12 : Mixed 66523 66529 := mixed_join (b:=66524) h10_11 h11_12
private theorem h9_12 : Mixed 66510 66529 := mixed_join (b:=66523) h9_10 h10_12
private theorem h6_12 : Mixed 66499 66529 := mixed_join (b:=66510) h6_9 h9_12
private theorem h0_12 : Mixed 66463 66529 := mixed_join (b:=66499) h0_6 h6_12
private theorem h12_13 : Mixed 66529 66530 := r66529
private theorem h13_14 : Mixed 66530 66533 := g66529
private theorem h14_15 : Mixed 66533 66534 := r66533
private theorem h13_15 : Mixed 66530 66534 := mixed_join (b:=66533) h13_14 h14_15
private theorem h12_15 : Mixed 66529 66534 := mixed_join (b:=66530) h12_13 h13_15
private theorem h15_16 : Mixed 66534 66541 := g66533
private theorem h16_17 : Mixed 66541 66542 := r66541
private theorem h17_18 : Mixed 66542 66553 := g66541
private theorem h16_18 : Mixed 66541 66553 := mixed_join (b:=66542) h16_17 h17_18
private theorem h15_18 : Mixed 66534 66553 := mixed_join (b:=66541) h15_16 h16_18
private theorem h12_18 : Mixed 66529 66553 := mixed_join (b:=66534) h12_15 h15_18
private theorem h18_19 : Mixed 66553 66554 := r66553
private theorem h19_20 : Mixed 66554 66569 := g66553
private theorem h20_21 : Mixed 66569 66570 := r66569
private theorem h19_21 : Mixed 66554 66570 := mixed_join (b:=66569) h19_20 h20_21
private theorem h18_21 : Mixed 66553 66570 := mixed_join (b:=66554) h18_19 h19_21
private theorem h21_22 : Mixed 66570 66571 := g66569
private theorem h22_23 : Mixed 66571 66572 := r66571
private theorem h23_24 : Mixed 66572 66587 := g66571
private theorem h22_24 : Mixed 66571 66587 := mixed_join (b:=66572) h22_23 h23_24
private theorem h21_24 : Mixed 66570 66587 := mixed_join (b:=66571) h21_22 h22_24
private theorem h18_24 : Mixed 66553 66587 := mixed_join (b:=66570) h18_21 h21_24
private theorem h12_24 : Mixed 66529 66587 := mixed_join (b:=66553) h12_18 h18_24
private theorem h0_24 : Mixed 66463 66587 := mixed_join (b:=66529) h0_12 h12_24
private theorem h24_25 : Mixed 66587 66588 := r66587
private theorem h25_26 : Mixed 66588 66593 := g66587
private theorem h26_27 : Mixed 66593 66594 := r66593
private theorem h25_27 : Mixed 66588 66594 := mixed_join (b:=66593) h25_26 h26_27
private theorem h24_27 : Mixed 66587 66594 := mixed_join (b:=66588) h24_25 h25_27
private theorem h27_28 : Mixed 66594 66601 := g66593
private theorem h28_29 : Mixed 66601 66602 := r66601
private theorem h29_30 : Mixed 66602 66617 := g66601
private theorem h28_30 : Mixed 66601 66617 := mixed_join (b:=66602) h28_29 h29_30
private theorem h27_30 : Mixed 66594 66617 := mixed_join (b:=66601) h27_28 h28_30
private theorem h24_30 : Mixed 66587 66617 := mixed_join (b:=66594) h24_27 h27_30
private theorem h30_31 : Mixed 66617 66618 := r66617
private theorem h31_32 : Mixed 66618 66629 := g66617
private theorem h32_33 : Mixed 66629 66630 := r66629
private theorem h31_33 : Mixed 66618 66630 := mixed_join (b:=66629) h31_32 h32_33
private theorem h30_33 : Mixed 66617 66630 := mixed_join (b:=66618) h30_31 h31_33
private theorem h33_34 : Mixed 66630 66643 := g66629
private theorem h34_35 : Mixed 66643 66644 := r66643
private theorem h35_36 : Mixed 66644 66653 := g66643
private theorem h34_36 : Mixed 66643 66653 := mixed_join (b:=66644) h34_35 h35_36
private theorem h33_36 : Mixed 66630 66653 := mixed_join (b:=66643) h33_34 h34_36
private theorem h30_36 : Mixed 66617 66653 := mixed_join (b:=66630) h30_33 h33_36
private theorem h24_36 : Mixed 66587 66653 := mixed_join (b:=66617) h24_30 h30_36
private theorem h36_37 : Mixed 66653 66654 := r66653
private theorem h37_38 : Mixed 66654 66683 := g66653
private theorem h38_39 : Mixed 66683 66684 := r66683
private theorem h37_39 : Mixed 66654 66684 := mixed_join (b:=66683) h37_38 h38_39
private theorem h36_39 : Mixed 66653 66684 := mixed_join (b:=66654) h36_37 h37_39
private theorem h39_40 : Mixed 66684 66697 := g66683
private theorem h40_41 : Mixed 66697 66698 := r66697
private theorem h41_42 : Mixed 66698 66701 := g66697
private theorem h40_42 : Mixed 66697 66701 := mixed_join (b:=66698) h40_41 h41_42
private theorem h39_42 : Mixed 66684 66701 := mixed_join (b:=66697) h39_40 h40_42
private theorem h36_42 : Mixed 66653 66701 := mixed_join (b:=66684) h36_39 h39_42
private theorem h42_43 : Mixed 66701 66702 := r66701
private theorem h43_44 : Mixed 66702 66713 := g66701
private theorem h44_45 : Mixed 66713 66714 := r66713
private theorem h43_45 : Mixed 66702 66714 := mixed_join (b:=66713) h43_44 h44_45
private theorem h42_45 : Mixed 66701 66714 := mixed_join (b:=66702) h42_43 h43_45
private theorem h45_46 : Mixed 66714 66721 := g66713
private theorem h46_47 : Mixed 66721 66722 := r66721
private theorem h47_48 : Mixed 66722 66733 := g66721
private theorem h46_48 : Mixed 66721 66733 := mixed_join (b:=66722) h46_47 h47_48
private theorem h45_48 : Mixed 66714 66733 := mixed_join (b:=66721) h45_46 h46_48
private theorem h42_48 : Mixed 66701 66733 := mixed_join (b:=66714) h42_45 h45_48
private theorem h36_48 : Mixed 66653 66733 := mixed_join (b:=66701) h36_42 h42_48
private theorem h24_48 : Mixed 66587 66733 := mixed_join (b:=66653) h24_36 h36_48
private theorem h0_48 : Mixed 66463 66733 := mixed_join (b:=66587) h0_24 h24_48
private theorem h48_49 : Mixed 66733 66734 := r66733
private theorem h49_50 : Mixed 66734 66739 := g66733
private theorem h50_51 : Mixed 66739 66740 := r66739
private theorem h49_51 : Mixed 66734 66740 := mixed_join (b:=66739) h49_50 h50_51
private theorem h48_51 : Mixed 66733 66740 := mixed_join (b:=66734) h48_49 h49_51
private theorem h51_52 : Mixed 66740 66749 := g66739
private theorem h52_53 : Mixed 66749 66750 := r66749
private theorem h53_54 : Mixed 66750 66751 := g66749
private theorem h52_54 : Mixed 66749 66751 := mixed_join (b:=66750) h52_53 h53_54
private theorem h51_54 : Mixed 66740 66751 := mixed_join (b:=66749) h51_52 h52_54
private theorem h48_54 : Mixed 66733 66751 := mixed_join (b:=66740) h48_51 h51_54
private theorem h54_55 : Mixed 66751 66752 := r66751
private theorem h55_56 : Mixed 66752 66763 := g66751
private theorem h56_57 : Mixed 66763 66764 := r66763
private theorem h55_57 : Mixed 66752 66764 := mixed_join (b:=66763) h55_56 h56_57
private theorem h54_57 : Mixed 66751 66764 := mixed_join (b:=66752) h54_55 h55_57
private theorem h57_58 : Mixed 66764 66791 := g66763
private theorem h58_59 : Mixed 66791 66792 := r66791
private theorem h59_60 : Mixed 66792 66797 := g66791
private theorem h58_60 : Mixed 66791 66797 := mixed_join (b:=66792) h58_59 h59_60
private theorem h57_60 : Mixed 66764 66797 := mixed_join (b:=66791) h57_58 h58_60
private theorem h54_60 : Mixed 66751 66797 := mixed_join (b:=66764) h54_57 h57_60
private theorem h48_60 : Mixed 66733 66797 := mixed_join (b:=66751) h48_54 h54_60
private theorem h60_61 : Mixed 66797 66798 := r66797
private theorem h61_62 : Mixed 66798 66809 := g66797
private theorem h62_63 : Mixed 66809 66810 := r66809
private theorem h61_63 : Mixed 66798 66810 := mixed_join (b:=66809) h61_62 h62_63
private theorem h60_63 : Mixed 66797 66810 := mixed_join (b:=66798) h60_61 h61_63
private theorem h63_64 : Mixed 66810 66821 := g66809
private theorem h64_65 : Mixed 66821 66822 := r66821
private theorem h65_66 : Mixed 66822 66841 := g66821
private theorem h64_66 : Mixed 66821 66841 := mixed_join (b:=66822) h64_65 h65_66
private theorem h63_66 : Mixed 66810 66841 := mixed_join (b:=66821) h63_64 h64_66
private theorem h60_66 : Mixed 66797 66841 := mixed_join (b:=66810) h60_63 h63_66
private theorem h66_67 : Mixed 66841 66842 := r66841
private theorem h67_68 : Mixed 66842 66851 := g66841
private theorem h68_69 : Mixed 66851 66852 := r66851
private theorem h67_69 : Mixed 66842 66852 := mixed_join (b:=66851) h67_68 h68_69
private theorem h66_69 : Mixed 66841 66852 := mixed_join (b:=66842) h66_67 h67_69
private theorem h69_70 : Mixed 66852 66853 := g66851
private theorem h70_71 : Mixed 66853 66854 := r66853
private theorem h71_72 : Mixed 66854 66863 := g66853
private theorem h70_72 : Mixed 66853 66863 := mixed_join (b:=66854) h70_71 h71_72
private theorem h69_72 : Mixed 66852 66863 := mixed_join (b:=66853) h69_70 h70_72
private theorem h66_72 : Mixed 66841 66863 := mixed_join (b:=66852) h66_69 h69_72
private theorem h60_72 : Mixed 66797 66863 := mixed_join (b:=66841) h60_66 h66_72
private theorem h48_72 : Mixed 66733 66863 := mixed_join (b:=66797) h48_60 h60_72
private theorem h72_73 : Mixed 66863 66864 := r66863
private theorem h73_74 : Mixed 66864 66877 := g66863
private theorem h74_75 : Mixed 66877 66878 := r66877
private theorem h73_75 : Mixed 66864 66878 := mixed_join (b:=66877) h73_74 h74_75
private theorem h72_75 : Mixed 66863 66878 := mixed_join (b:=66864) h72_73 h73_75
private theorem h75_76 : Mixed 66878 66883 := g66877
private theorem h76_77 : Mixed 66883 66884 := r66883
private theorem h77_78 : Mixed 66884 66889 := g66883
private theorem h76_78 : Mixed 66883 66889 := mixed_join (b:=66884) h76_77 h77_78
private theorem h75_78 : Mixed 66878 66889 := mixed_join (b:=66883) h75_76 h76_78
private theorem h72_78 : Mixed 66863 66889 := mixed_join (b:=66878) h72_75 h75_78
private theorem h78_79 : Mixed 66889 66890 := r66889
private theorem h79_80 : Mixed 66890 66919 := g66889
private theorem h80_81 : Mixed 66919 66920 := r66919
private theorem h79_81 : Mixed 66890 66920 := mixed_join (b:=66919) h79_80 h80_81
private theorem h78_81 : Mixed 66889 66920 := mixed_join (b:=66890) h78_79 h79_81
private theorem h81_82 : Mixed 66920 66923 := g66919
private theorem h82_83 : Mixed 66923 66924 := r66923
private theorem h83_84 : Mixed 66924 66931 := g66923
private theorem h82_84 : Mixed 66923 66931 := mixed_join (b:=66924) h82_83 h83_84
private theorem h81_84 : Mixed 66920 66931 := mixed_join (b:=66923) h81_82 h82_84
private theorem h78_84 : Mixed 66889 66931 := mixed_join (b:=66920) h78_81 h81_84
private theorem h72_84 : Mixed 66863 66931 := mixed_join (b:=66889) h72_78 h78_84
private theorem h84_85 : Mixed 66931 66932 := r66931
private theorem h85_86 : Mixed 66932 66943 := g66931
private theorem h86_87 : Mixed 66943 66944 := r66943
private theorem h85_87 : Mixed 66932 66944 := mixed_join (b:=66943) h85_86 h86_87
private theorem h84_87 : Mixed 66931 66944 := mixed_join (b:=66932) h84_85 h85_87
private theorem h87_88 : Mixed 66944 66947 := g66943
private theorem h88_89 : Mixed 66947 66948 := r66947
private theorem h89_90 : Mixed 66948 66949 := g66947
private theorem h88_90 : Mixed 66947 66949 := mixed_join (b:=66948) h88_89 h89_90
private theorem h87_90 : Mixed 66944 66949 := mixed_join (b:=66947) h87_88 h88_90
private theorem h84_90 : Mixed 66931 66949 := mixed_join (b:=66944) h84_87 h87_90
private theorem h90_91 : Mixed 66949 66950 := r66949
private theorem h91_92 : Mixed 66950 66959 := g66949
private theorem h92_93 : Mixed 66959 66960 := r66959
private theorem h91_93 : Mixed 66950 66960 := mixed_join (b:=66959) h91_92 h92_93
private theorem h90_93 : Mixed 66949 66960 := mixed_join (b:=66950) h90_91 h91_93
private theorem h93_94 : Mixed 66960 66973 := g66959
private theorem h94_95 : Mixed 66973 66974 := r66973
private theorem h95_96 : Mixed 66974 66977 := g66973
private theorem h94_96 : Mixed 66973 66977 := mixed_join (b:=66974) h94_95 h95_96
private theorem h93_96 : Mixed 66960 66977 := mixed_join (b:=66973) h93_94 h94_96
private theorem h90_96 : Mixed 66949 66977 := mixed_join (b:=66960) h90_93 h93_96
private theorem h84_96 : Mixed 66931 66977 := mixed_join (b:=66949) h84_90 h90_96
private theorem h72_96 : Mixed 66863 66977 := mixed_join (b:=66931) h72_84 h84_96
private theorem h48_96 : Mixed 66733 66977 := mixed_join (b:=66863) h48_72 h72_96
private theorem h0_96 : Mixed 66463 66977 := mixed_join (b:=66733) h0_48 h48_96
public theorem rows : Mixed 66463 66977 := h0_96
end ButheNumeric.Rect.RectGroup140
