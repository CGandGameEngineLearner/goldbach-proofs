import Conjectures.TriangleLogSaving.Dn06.Tools
import Conjectures.TriangleLogSaving.Dn06.Projection
import Conjectures.TriangleLogSaving.Dn03.BoundAll
import Conjectures.TriangleLogSaving.Dn06.Sweep00
import Conjectures.TriangleLogSaving.Dn06.Sweep01
import Conjectures.TriangleLogSaving.Dn06.Sweep02
import Conjectures.TriangleLogSaving.Dn06.Sweep03
import Conjectures.TriangleLogSaving.Dn06.Sweep04
import Conjectures.TriangleLogSaving.Dn06.Sweep05
import Conjectures.TriangleLogSaving.Dn06.Sweep06
import Conjectures.TriangleLogSaving.Dn06.Sweep07
import Conjectures.TriangleLogSaving.Dn06.Sweep08
import Conjectures.TriangleLogSaving.Dn06.Sweep09
import Conjectures.TriangleLogSaving.Dn06.Sweep10
import Conjectures.TriangleLogSaving.Dn06.Sweep11
import Conjectures.TriangleLogSaving.Dn06.Sweep12
import Conjectures.TriangleLogSaving.Dn06.Sweep13
import Conjectures.TriangleLogSaving.Dn06.Sweep14
import Conjectures.TriangleLogSaving.Dn06.Sweep15
import Conjectures.TriangleLogSaving.Dn06.Sweep16
import Conjectures.TriangleLogSaving.Dn06.Sweep17

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

lemma force1014284 : forces 1014284 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6170317 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3235019 : forces 3235019 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw4764691 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force5008434 : forces 5008434 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6928487 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force6984044 : forces 6984044 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6101027 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force7171869 : forces 7171869 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5934197 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force7313324 : forces 7313324 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw7475641 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force9203339 : forces 9203339 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6240011 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force10261809 : forces 10261809 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6862087 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force11643084 : forces 11643084 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw7012333 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force14954819 : forces 14954819 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5661941 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force19863744 : forces 19863744 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6632519 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force21479084 : forces 21479084 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6348997 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force33265824 : forces 33265824 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw1760779 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force33770034 : forces 33770034 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6142837 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force41772539 : forces 41772539 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6347567 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force44183129 : forces 44183129 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6153041 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force54241359 : forces 54241359 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw587149 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force57592589 : forces 57592589 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6721367 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force58128879 : forces 58128879 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6949697 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force62360799 : forces 62360799 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw2891281 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force69280124 : forces 69280124 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw7660729 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force82988819 : forces 82988819 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw2161639 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force83239559 : forces 83239559 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5378993 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force122074019 : forces 122074019 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6841379 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force159432719 : forces 159432719 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw4252841 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force175428314 : forces 175428314 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3999439 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force203358509 : forces 203358509 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw7993963 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1859073864 : forces 1859073864 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw1430063 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1996060733 : forces 1996060733 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw1734011 checkedRows)
    (list_cover (Or.inr force1859073864) (list_cover (Or.inl rfl) list_nil))

lemma force203821868 : forces 203821868 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw1958731 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force1996060733) list_nil))

lemma force217410804 : forces 217410804 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw4142863 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force220326293 : forces 220326293 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw2515603 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force687616809 : forces 687616809 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw7929217 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force222796833 : forces 222796833 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6455833 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force687616809) list_nil))

lemma force225340434 : forces 225340434 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw2180993 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force265449098 : forces 265449098 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw1834831 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force278922509 : forces 278922509 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw4839817 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2778704964 : forces 2778704964 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw745873 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2173507683 : forces 2173507683 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw1193683 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2778704964) list_nil))

lemma force2413323453 : forces 2413323453 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3798349 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force836693748 : forces 836693748 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw106453 checkedRows)
    (list_cover (Or.inr force54241359) (list_cover (Or.inl rfl) (list_cover (Or.inr force2173507683) (list_cover (Or.inr force2413323453) list_nil))))

lemma force282180278 : forces 282180278 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw7921621 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force836693748) list_nil))

lemma force491228078 : forces 491228078 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3199837 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force377476944 : forces 377476944 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw8125081 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force491228078) list_nil))

lemma force498966029 : forces 498966029 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3829729 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2773714494 : forces 2773714494 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw2655799 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force525098054 : forces 525098054 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw8030773 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2773714494) list_nil))

lemma force539054579 : forces 539054579 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5002463 checkedRows)
    (list_cover (Or.inr force203821868) (list_cover (Or.inl rfl) list_nil))

lemma force585049598 : forces 585049598 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6801607 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force585419214 : forces 585419214 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw1152317 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force592611569 : forces 592611569 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5191723 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force669345324 : forces 669345324 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw8172707 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force673780349 : forces 673780349 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw2349803 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force730775784 : forces 730775784 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5837719 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force840213689 : forces 840213689 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw327737 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force911039973 : forces 911039973 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5070707 checkedRows)
    (list_cover (Or.inr force498966029) (list_cover (Or.inl rfl) list_nil))

lemma force1017081863 : forces 1017081863 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw4388689 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1142085473 : forces 1142085473 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw2080961 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1153751958 : forces 1153751958 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6304699 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1233573194 : forces 1233573194 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw629767 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1264338824 : forces 1264338824 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw371939 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3317519504 : forces 3317519504 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3598643 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1298365833 : forces 1298365833 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw8378231 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force3317519504) list_nil))

lemma force1366380794 : forces 1366380794 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3871103 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1382670629 : forces 1382670629 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw1025153 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3051017279 : forces 3051017279 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw1079297 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2981290554 : forces 2981290554 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw380287 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force3051017279) list_nil))

lemma force1445576904 : forces 1445576904 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5418013 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2981290554) list_nil))

lemma force2864702528 : forces 2864702528 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3467803 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1527748278 : forces 1527748278 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5347817 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2864702528) list_nil))

lemma force1591531778 : forces 1591531778 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5478509 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1609133918 : forces 1609133918 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw805333 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1716300278 : forces 1716300278 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6751793 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1725799983 : forces 1725799983 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw2857531 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1733160758 : forces 1733160758 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5178599 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1798383864 : forces 1798383864 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6953249 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2872912469 : forces 2872912469 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw2263931 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1798644419 : forces 1798644419 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw7161787 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2872912469) list_nil))

lemma force1815349643 : forces 1815349643 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6394433 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1948528743 : forces 1948528743 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw8562643 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1991857494 : forces 1991857494 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3915047 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2055168378 : forces 2055168378 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw4340131 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2711402969 : forces 2711402969 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw4209497 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2159794649 : forces 2159794649 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw7198561 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2711402969) list_nil))

lemma force2163926244 : forces 2163926244 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3119737 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2617865213 : forces 2617865213 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw1933979 checkedRows)
    (list_cover (Or.inr force1948528743) (list_cover (Or.inl rfl) list_nil))

lemma force2214843783 : forces 2214843783 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5757449 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2617865213) list_nil))

lemma force2235208658 : forces 2235208658 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3763327 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2299895934 : forces 2299895934 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5809633 checkedRows)
    (list_cover (Or.inr force585049598) (list_cover (Or.inl rfl) list_nil))

lemma force2400387953 : forces 2400387953 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw2747021 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2649116433 : forces 2649116433 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw8227321 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2664937868 : forces 2664937868 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw8605601 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2903966373 : forces 2903966373 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw4885493 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2967646778 : forces 2967646778 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5994817 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3008802858 : forces 3008802858 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3474049 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3010070663 : forces 3010070663 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw1066111 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3022737023 : forces 3022737023 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw4868819 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3047093543 : forces 3047093543 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw7164757 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3050054123 : forces 3050054123 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw7228321 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3053439303 : forces 3053439303 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw7582541 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3064742238 : forces 3064742238 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw7655027 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3067331783 : forces 3067331783 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6614197 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3079804334 : forces 3079804334 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw4336523 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3084653303 : forces 3084653303 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw9066803 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3092398733 : forces 3092398733 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw4264063 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3105300153 : forces 3105300153 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw410317 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3140528928 : forces 3140528928 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6565411 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3153671409 : forces 3153671409 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw1477639 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3156718763 : forces 3156718763 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5340443 checkedRows)
    (list_cover (Or.inr force225340434) (list_cover (Or.inl rfl) list_nil))

lemma force3159014084 : forces 3159014084 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5788001 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3160602128 : forces 3160602128 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5447543 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3175163493 : forces 3175163493 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3050093 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3185913638 : forces 3185913638 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw4850557 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3189075698 : forces 3189075698 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5839931 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3190601234 : forces 3190601234 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw2486831 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3197076444 : forces 3197076444 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3205597 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3207121754 : forces 3207121754 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5805061 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3211616823 : forces 3211616823 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw2301251 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3224766368 : forces 3224766368 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6768269 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3228978638 : forces 3228978638 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6703111 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3241795548 : forces 3241795548 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw4707713 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3248133978 : forces 3248133978 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6415051 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3261487878 : forces 3261487878 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3708967 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3263035388 : forces 3263035388 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3318373 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3264795903 : forces 3264795903 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw1184473 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3277756473 : forces 3277756473 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5523599 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3294056108 : forces 3294056108 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw690787 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3297053373 : forces 3297053373 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6198601 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3300103413 : forces 3300103413 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3233903 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3311440304 : forces 3311440304 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3631487 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3313217598 : forces 3313217598 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw4968283 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3319951278 : forces 3319951278 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw469037 checkedRows)
    (list_cover (Or.inr force3079804334) (list_cover (Or.inl rfl) list_nil))

lemma force3320066904 : forces 3320066904 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw1398451 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3321543783 : forces 3321543783 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw2489183 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3325803038 : forces 3325803038 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw1563973 checkedRows)
    (list_cover (Or.inr force2055168378) (list_cover (Or.inl rfl) list_nil))

lemma force3330000464 : forces 3330000464 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw7479053 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3332341199 : forces 3332341199 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw2003971 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3332480478 : forces 3332480478 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6430927 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3345347264 : forces 3345347264 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw499033 checkedRows)
    (list_cover (Or.inr force1264338824) (list_cover (Or.inl rfl) list_nil))

lemma force3345854118 : forces 3345854118 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw7170851 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3352647183 : forces 3352647183 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw1506499 checkedRows)
    (list_cover (Or.inr force1733160758) (list_cover (Or.inl rfl) list_nil))

lemma force3355266528 : forces 3355266528 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6078851 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3357974268 : forces 3357974268 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3812791 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3358505504 : forces 3358505504 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw2884639 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3364446003 : forces 3364446003 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw7131049 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3366551724 : forces 3366551724 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw199931 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3368612238 : forces 3368612238 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw4958761 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3371545338 : forces 3371545338 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw3381173 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3377750283 : forces 3377750283 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6178309 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3379478478 : forces 3379478478 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw9173209 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3381602418 : forces 3381602418 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw5812559 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3383758088 : forces 3383758088 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw2049119 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3388407573 : forces 3388407573 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (sw6512747 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma discharged : ∀ j ∈ removed, forces j :=
  (list_cover (force1014284) (list_cover (force3235019) (list_cover (force5008434) (list_cover (force6984044) (list_cover (force7171869) (list_cover (force7313324) (list_cover (force9203339) (list_cover (force10261809) (list_cover (force11643084) (list_cover (force14954819) (list_cover (force19863744) (list_cover (force21479084) (list_cover (force33265824) (list_cover (force33770034) (list_cover (force41772539) (list_cover (force44183129) (list_cover (force54241359) (list_cover (force57592589) (list_cover (force58128879) (list_cover (force62360799) (list_cover (force69280124) (list_cover (force82988819) (list_cover (force83239559) (list_cover (force122074019) (list_cover (force159432719) (list_cover (force175428314) (list_cover (force203358509) (list_cover (force203821868) (list_cover (force217410804) (list_cover (force220326293) (list_cover (force222796833) (list_cover (force225340434) (list_cover (force265449098) (list_cover (force278922509) (list_cover (force282180278) (list_cover (force377476944) (list_cover (force491228078) (list_cover (force498966029) (list_cover (force525098054) (list_cover (force539054579) (list_cover (force585049598) (list_cover (force585419214) (list_cover (force592611569) (list_cover (force669345324) (list_cover (force673780349) (list_cover (force687616809) (list_cover (force730775784) (list_cover (force836693748) (list_cover (force840213689) (list_cover (force911039973) (list_cover (force1017081863) (list_cover (force1142085473) (list_cover (force1153751958) (list_cover (force1233573194) (list_cover (force1264338824) (list_cover (force1298365833) (list_cover (force1366380794) (list_cover (force1382670629) (list_cover (force1445576904) (list_cover (force1527748278) (list_cover (force1591531778) (list_cover (force1609133918) (list_cover (force1716300278) (list_cover (force1725799983) (list_cover (force1733160758) (list_cover (force1798383864) (list_cover (force1798644419) (list_cover (force1815349643) (list_cover (force1859073864) (list_cover (force1948528743) (list_cover (force1991857494) (list_cover (force1996060733) (list_cover (force2055168378) (list_cover (force2159794649) (list_cover (force2163926244) (list_cover (force2173507683) (list_cover (force2214843783) (list_cover (force2235208658) (list_cover (force2299895934) (list_cover (force2400387953) (list_cover (force2413323453) (list_cover (force2617865213) (list_cover (force2649116433) (list_cover (force2664937868) (list_cover (force2711402969) (list_cover (force2773714494) (list_cover (force2778704964) (list_cover (force2864702528) (list_cover (force2872912469) (list_cover (force2903966373) (list_cover (force2967646778) (list_cover (force2981290554) (list_cover (force3008802858) (list_cover (force3010070663) (list_cover (force3022737023) (list_cover (force3047093543) (list_cover (force3050054123) (list_cover (force3051017279) (list_cover (force3053439303) (list_cover (force3064742238) (list_cover (force3067331783) (list_cover (force3079804334) (list_cover (force3084653303) (list_cover (force3092398733) (list_cover (force3105300153) (list_cover (force3140528928) (list_cover (force3153671409) (list_cover (force3156718763) (list_cover (force3159014084) (list_cover (force3160602128) (list_cover (force3175163493) (list_cover (force3185913638) (list_cover (force3189075698) (list_cover (force3190601234) (list_cover (force3197076444) (list_cover (force3207121754) (list_cover (force3211616823) (list_cover (force3224766368) (list_cover (force3228978638) (list_cover (force3241795548) (list_cover (force3248133978) (list_cover (force3261487878) (list_cover (force3263035388) (list_cover (force3264795903) (list_cover (force3277756473) (list_cover (force3294056108) (list_cover (force3297053373) (list_cover (force3300103413) (list_cover (force3311440304) (list_cover (force3313217598) (list_cover (force3317519504) (list_cover (force3319951278) (list_cover (force3320066904) (list_cover (force3321543783) (list_cover (force3325803038) (list_cover (force3330000464) (list_cover (force3332341199) (list_cover (force3332480478) (list_cover (force3345347264) (list_cover (force3345854118) (list_cover (force3352647183) (list_cover (force3355266528) (list_cover (force3357974268) (list_cover (force3358505504) (list_cover (force3364446003) (list_cover (force3366551724) (list_cover (force3368612238) (list_cover (force3371545338) (list_cover (force3377750283) (list_cover (force3379478478) (list_cover (force3381602418) (list_cover (force3383758088) (list_cover (force3388407573) list_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end JDN
end
