import Conjectures.TriangleLogSaving.Dn04.Locked
import Conjectures.TriangleLogSaving.Dn04.Check00
import Conjectures.TriangleLogSaving.Dn04.Check01
import Conjectures.TriangleLogSaving.Dn04.Check02
import Conjectures.TriangleLogSaving.Dn04.Check03
import Conjectures.TriangleLogSaving.Dn04.Check04
import Conjectures.TriangleLogSaving.Dn04.Check05
import Conjectures.TriangleLogSaving.Dn04.Check06
import Conjectures.TriangleLogSaving.Dn04.Check07
import Conjectures.TriangleLogSaving.Dn04.Check08
import Conjectures.TriangleLogSaving.Dn04.Check09
import Conjectures.TriangleLogSaving.Dn04.Check10
import Conjectures.TriangleLogSaving.Dn04.Check11
import Conjectures.TriangleLogSaving.Dn04.Check12
import Conjectures.TriangleLogSaving.Dn04.Check13
import Conjectures.TriangleLogSaving.Dn04.Check14
import Conjectures.TriangleLogSaving.Dn04.Check15
import Conjectures.TriangleLogSaving.Dn04.Check16
import Conjectures.TriangleLogSaving.Dn04.Check17
import Conjectures.TriangleLogSaving.Dn04.Check18
import Conjectures.TriangleLogSaving.Dn04.Check19
import Conjectures.TriangleLogSaving.Dn04.Check20
import Conjectures.TriangleLogSaving.Dn04.Check21
import Conjectures.TriangleLogSaving.Dn04.Check22
import Conjectures.TriangleLogSaving.Dn04.Check23
import Conjectures.TriangleLogSaving.Dn04.Check24
import Conjectures.TriangleLogSaving.Dn04.Check25
import Conjectures.TriangleLogSaving.Dn04.Check26
import Conjectures.TriangleLogSaving.Dn04.Check27
import Conjectures.TriangleLogSaving.Dn04.Check28
import Conjectures.TriangleLogSaving.Dn04.Check29
import Conjectures.TriangleLogSaving.Dn04.Check30
import Conjectures.TriangleLogSaving.Dn04.Check31
import Conjectures.TriangleLogSaving.Dn04.Check32
import Conjectures.TriangleLogSaving.Dn04.Check33
import Conjectures.TriangleLogSaving.Dn04.Check34
import Conjectures.TriangleLogSaving.Dn04.Check35
import Conjectures.TriangleLogSaving.Dn04.Check36
import Conjectures.TriangleLogSaving.Dn04.Check37
import Conjectures.TriangleLogSaving.Dn04.Check38
import Conjectures.TriangleLogSaving.Dn04.Check39
import Conjectures.TriangleLogSaving.Dn04.Check40
import Conjectures.TriangleLogSaving.Dn04.Check41
import Conjectures.TriangleLogSaving.Dn04.Check42
import Conjectures.TriangleLogSaving.Dn04.Check43
import Conjectures.TriangleLogSaving.Dn04.Check44
import Conjectures.TriangleLogSaving.Dn04.Check45
import Conjectures.TriangleLogSaving.Dn04.Check46
import Conjectures.TriangleLogSaving.Dn04.Check47

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

lemma force1212883068 : forces 1212883068 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit500041 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1220855853 : forces 1220855853 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3081937 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1230635324 : forces 1230635324 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit362339 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1236670799 : forces 1236670799 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit383077 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2041055798 : forces 2041055798 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1563047 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1253711624 : forces 1253711624 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit879583 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2041055798) list_nil))

lemma force1271782293 : forces 1271782293 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit451181 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1277307533 : forces 1277307533 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1116077 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1321543529 : forces 1321543529 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit429551 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1325437629 : forces 1325437629 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2865007 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1606344504 : forces 1606344504 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4024183 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1973476148 : forces 1973476148 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6934127 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1360590264 : forces 1360590264 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit127997 checkedRows)
    (list_cover (Or.inr force583666598) (list_cover (Or.inl rfl) (list_cover (Or.inr force1606344504) (list_cover (Or.inr force1973476148) list_nil))))

lemma force1403167514 : forces 1403167514 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1742539 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1408499313 : forces 1408499313 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit407263 checkedRows)
    (list_cover (Or.inr force107907149) (list_cover (Or.inl rfl) list_nil))

lemma force2514279698 : forces 2514279698 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit7145923 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1415197319 : forces 1415197319 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6948283 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2514279698) list_nil))

lemma force1848373163 : forces 1848373163 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1314463 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1425175154 : forces 1425175154 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit376547 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force1848373163) list_nil))

lemma force2671604889 : forces 2671604889 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit65963 checkedRows)
    (list_cover (Or.inr force253882829) (list_cover (Or.inr force1360590264) (list_cover (Or.inl rfl) list_nil)))

lemma force1433540808 : forces 1433540808 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit501257 checkedRows)
    (list_cover (Or.inr force1023471873) (list_cover (Or.inr force1062027953) (list_cover (Or.inl rfl) (list_cover (Or.inr force2671604889) list_nil))))

lemma force1434510623 : forces 1434510623 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit520357 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1465756014 : forces 1465756014 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3641371 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2180095488 : forces 2180095488 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5012543 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2549108198 : forces 2549108198 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2774771 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1469078403 : forces 1469078403 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1529069 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2180095488) (list_cover (Or.inr force2549108198) list_nil)))

lemma force1571492034 : forces 1571492034 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit800329 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1471428054 : forces 1471428054 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit321901 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force1571492034) list_nil))

lemma force1471828839 : forces 1471828839 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5358809 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1486574894 : forces 1486574894 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1704971 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1503663653 : forces 1503663653 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1413521 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1513823484 : forces 1513823484 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2288843 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3151663743 : forces 3151663743 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3269789 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1536373508 : forces 1536373508 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2918807 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force3151663743) list_nil))

lemma force1559894403 : forces 1559894403 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5244011 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1570295528 : forces 1570295528 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit193939 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1570935933 : forces 1570935933 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2191513 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1585730648 : forces 1585730648 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3009317 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1602566823 : forces 1602566823 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit357083 checkedRows)
    (list_cover (Or.inr force1028377359) (list_cover (Or.inl rfl) list_nil))

lemma force1623216893 : forces 1623216893 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2628911 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1644038183 : forces 1644038183 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2554843 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1661961774 : forces 1661961774 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3616351 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1665821463 : forces 1665821463 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1173397 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1671221829 : forces 1671221829 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit906317 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1672203323 : forces 1672203323 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit821329 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1680821688 : forces 1680821688 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2508167 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1693648283 : forces 1693648283 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2234923 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1715673453 : forces 1715673453 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2038721 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1744673453 : forces 1744673453 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit325709 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1765191449 : forces 1765191449 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1507481 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1800003203 : forces 1800003203 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3916301 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3375330663 : forces 3375330663 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4070861 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1802259533 : forces 1802259533 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5074423 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force3375330663) list_nil))

lemma force1819378353 : forces 1819378353 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1332517 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1832576984 : forces 1832576984 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2070811 checkedRows)
    (list_cover (Or.inr force926023089) (list_cover (Or.inl rfl) list_nil))

lemma force1841247608 : forces 1841247608 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1687729 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1848206729 : forces 1848206729 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1051151 checkedRows)
    (list_cover (Or.inr force422845973) (list_cover (Or.inr force1570935933) (list_cover (Or.inl rfl) list_nil)))

lemma force1849486254 : forces 1849486254 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1117169 checkedRows)
    (list_cover (Or.inr force298955634) (list_cover (Or.inl rfl) list_nil))

lemma force1859649393 : forces 1859649393 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1926773 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1865381508 : forces 1865381508 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6899899 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1875512574 : forces 1875512574 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4605917 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1961125868 : forces 1961125868 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit421009 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1877493804 : forces 1877493804 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit790879 checkedRows)
    (list_cover (Or.inr force1403167514) (list_cover (Or.inl rfl) (list_cover (Or.inr force1961125868) list_nil)))

lemma force1879110608 : forces 1879110608 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1118893 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1899359903 : forces 1899359903 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2135641 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1909605819 : forces 1909605819 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit917753 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2347049549 : forces 2347049549 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit761441 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1917647279 : forces 1917647279 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5508163 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2347049549) list_nil))

lemma force1927016483 : forces 1927016483 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit331997 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2735605973 : forces 2735605973 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit719189 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1958697024 : forces 1958697024 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1740283 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2735605973) list_nil))

lemma force1970046978 : forces 1970046978 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4549691 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1978440728 : forces 1978440728 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit542071 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2028522953 : forces 2028522953 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4587643 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2048429184 : forces 2048429184 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit663797 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2055158954 : forces 2055158954 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2540099 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2063713383 : forces 2063713383 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5501233 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2064176769 : forces 2064176769 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit303493 checkedRows)
    (list_cover (Or.inr force1715673453) (list_cover (Or.inl rfl) list_nil))

lemma force2079266373 : forces 2079266373 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit7590019 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2087709489 : forces 2087709489 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit534649 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2095106603 : forces 2095106603 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit870097 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2102856698 : forces 2102856698 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1037087 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2447385204 : forces 2447385204 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2421527 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2123532023 : forces 2123532023 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2329879 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2447385204) list_nil))

lemma force2126814459 : forces 2126814459 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit869579 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2144307419 : forces 2144307419 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4306447 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2144566674 : forces 2144566674 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5934527 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2151627398 : forces 2151627398 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit821063 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2829409284 : forces 2829409284 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1870907 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2164831184 : forces 2164831184 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit288947 checkedRows)
    (list_cover (Or.inr force187216964) (list_cover (Or.inr force897570594) (list_cover (Or.inl rfl) (list_cover (Or.inr force2829409284) list_nil))))

lemma force2202094244 : forces 2202094244 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5507297 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2207621654 : forces 2207621654 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1775549 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2208707093 : forces 2208707093 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit673199 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2209000913 : forces 2209000913 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3027539 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2247866268 : forces 2247866268 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit7337039 checkedRows)
    (list_cover (Or.inr force661374968) (list_cover (Or.inl rfl) list_nil))

lemma force2285781449 : forces 2285781449 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit7839157 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2370159164 : forces 2370159164 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3546397 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2297748894 : forces 2297748894 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit7241027 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2370159164) list_nil))

lemma force2307562649 : forces 2307562649 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2470301 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2309487159 : forces 2309487159 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit257381 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2310650298 : forces 2310650298 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1217669 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2311463123 : forces 2311463123 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2261353 checkedRows)
    (list_cover (Or.inr force208626758) (list_cover (Or.inl rfl) list_nil))

lemma force2315760218 : forces 2315760218 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit736243 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2319704958 : forces 2319704958 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1103257 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2341366433 : forces 2341366433 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5208799 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2767863438 : forces 2767863438 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2458457 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2343637634 : forces 2343637634 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit483139 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2767863438) list_nil))

lemma force2367020348 : forces 2367020348 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit8481139 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2373114959 : forces 2373114959 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1998119 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2385565844 : forces 2385565844 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3317299 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2392954989 : forces 2392954989 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit742967 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2398307373 : forces 2398307373 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3460447 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2420492883 : forces 2420492883 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1597469 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2432568458 : forces 2432568458 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit948187 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2434377909 : forces 2434377909 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6463573 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2468477309 : forces 2468477309 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit440131 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2637586049 : forces 2637586049 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1105333 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3365456189 : forces 3365456189 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5261741 checkedRows)
    (list_cover (Or.inr force2637586049) (list_cover (Or.inl rfl) list_nil))

lemma force2848205663 : forces 2848205663 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit305021 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3092536508 : forces 3092536508 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit132421 checkedRows)
    (list_cover (Or.inr force1195598633) (list_cover (Or.inr force1471828839) (list_cover (Or.inr force2420492883) (list_cover (Or.inr force2848205663) (list_cover (Or.inl rfl) (list_cover (Or.inr force3365456189) list_nil))))))

lemma force2469644454 : forces 2469644454 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit203387 checkedRows)
    (list_cover (Or.inr force122965248) (list_cover (Or.inr force524775633) (list_cover (Or.inr force1277307533) (list_cover (Or.inr force1559894403) (list_cover (Or.inl rfl) (list_cover (Or.inr force3092536508) list_nil))))))

lemma force2564879324 : forces 2564879324 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit946607 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2472540963 : forces 2472540963 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit321163 checkedRows)
    (list_cover (Or.inr force494176883) (list_cover (Or.inl rfl) (list_cover (Or.inr force2564879324) list_nil)))

lemma force2480879774 : forces 2480879774 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit438499 checkedRows)
    (list_cover (Or.inr force2385565844) (list_cover (Or.inl rfl) list_nil))

lemma force2483802438 : forces 2483802438 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6252937 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2484611778 : forces 2484611778 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit748301 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2489804088 : forces 2489804088 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1917511 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2491760114 : forces 2491760114 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit748717 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2492035964 : forces 2492035964 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2428189 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2495058519 : forces 2495058519 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit451637 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2500432799 : forces 2500432799 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1170583 checkedRows)
    (list_cover (Or.inr force578741384) (list_cover (Or.inl rfl) list_nil))

lemma force2517598368 : forces 2517598368 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2145131 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2543978043 : forces 2543978043 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5817517 checkedRows)
    (list_cover (Or.inr force1236670799) (list_cover (Or.inl rfl) list_nil))

lemma force3197814363 : forces 3197814363 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5854957 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2556429608 : forces 2556429608 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit685973 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force3197814363) list_nil))

lemma force2560311843 : forces 2560311843 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit660409 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2588426598 : forces 2588426598 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2746169 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2647110743 : forces 2647110743 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3461951 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2990426714 : forces 2990426714 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1988579 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2662918158 : forces 2662918158 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit549511 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2990426714) list_nil))

lemma force2672754933 : forces 2672754933 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6864587 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2677826648 : forces 2677826648 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2416607 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2678247194 : forces 2678247194 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit974653 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2681336873 : forces 2681336873 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2733737 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2689013234 : forces 2689013234 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit267713 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2714226093 : forces 2714226093 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1343669 checkedRows)
    (list_cover (Or.inr force2102856698) (list_cover (Or.inl rfl) list_nil))

lemma force2845890663 : forces 2845890663 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5080709 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2721673218 : forces 2721673218 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit752833 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2845890663) list_nil))

lemma force2725349954 : forces 2725349954 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit162847 checkedRows)
    (list_cover (Or.inr force1471428054) (list_cover (Or.inl rfl) list_nil))

lemma force2733121974 : forces 2733121974 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3989329 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2748468723 : forces 2748468723 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4221421 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2751173493 : forces 2751173493 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit840911 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2776904403 : forces 2776904403 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit440863 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2792405229 : forces 2792405229 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit190667 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2792517464 : forces 2792517464 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit813677 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2984328419 : forces 2984328419 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit90437 checkedRows)
    (list_cover (Or.inr force1109583543) (list_cover (Or.inr force2480879774) (list_cover (Or.inr force2748468723) (list_cover (Or.inl rfl) list_nil))))

lemma force2792815034 : forces 2792815034 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit766237 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2984328419) list_nil))

lemma force2805844829 : forces 2805844829 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit448387 checkedRows)
    (list_cover (Or.inr force858500088) (list_cover (Or.inl rfl) list_nil))

lemma force2806713984 : forces 2806713984 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2036449 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2828321778 : forces 2828321778 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1049479 checkedRows)
    (list_cover (Or.inr force1877493804) (list_cover (Or.inl rfl) list_nil))

lemma force2835335823 : forces 2835335823 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit574741 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2840676774 : forces 2840676774 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3707293 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2857798169 : forces 2857798169 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit498469 checkedRows)
    (list_cover (Or.inr force508009049) (list_cover (Or.inl rfl) list_nil))

lemma force2940424739 : forces 2940424739 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit728729 checkedRows)
    (list_cover (Or.inr force2689013234) (list_cover (Or.inl rfl) list_nil))

lemma force2858457809 : forces 2858457809 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit242059 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2940424739) list_nil))

lemma force2863181729 : forces 2863181729 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1938203 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2865726183 : forces 2865726183 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1598999 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2890163799 : forces 2890163799 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit709673 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2907723198 : forces 2907723198 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1161317 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2918854059 : forces 2918854059 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit304553 checkedRows)
    (list_cover (Or.inr force696573714) (list_cover (Or.inl rfl) list_nil))

lemma force2928047243 : forces 2928047243 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit791227 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2938008834 : forces 2938008834 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit699757 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2943834318 : forces 2943834318 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit366973 checkedRows)
    (list_cover (Or.inr force662904078) (list_cover (Or.inr force2751173493) (list_cover (Or.inl rfl) list_nil)))

lemma force2948016729 : forces 2948016729 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit7625551 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2951645219 : forces 2951645219 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3559627 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2988505163 : forces 2988505163 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1891447 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2991027239 : forces 2991027239 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5291639 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3004092753 : forces 3004092753 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5041009 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3025823294 : forces 3025823294 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1102571 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3300600398 : forces 3300600398 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2114381 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3062463744 : forces 3062463744 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit684217 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force3300600398) list_nil))

lemma force3093563858 : forces 3093563858 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit678133 checkedRows)
    (list_cover (Or.inr force589569659) (list_cover (Or.inl rfl) list_nil))

lemma force3112977438 : forces 3112977438 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6171089 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3126503643 : forces 3126503643 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1502021 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3127377528 : forces 3127377528 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1334339 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3131991368 : forces 3131991368 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit7680247 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3137347259 : forces 3137347259 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit9138851 checkedRows)
    (list_cover (Or.inr force2863181729) (list_cover (Or.inl rfl) list_nil))

lemma force3146758869 : forces 3146758869 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit469613 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3146924274 : forces 3146924274 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit448531 checkedRows)
    (list_cover (Or.inr force1765191449) (list_cover (Or.inl rfl) list_nil))

lemma force3148168503 : forces 3148168503 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3919219 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3149072813 : forces 3149072813 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3031019 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3149704548 : forces 3149704548 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3867011 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3217554813 : forces 3217554813 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1382099 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3224514974 : forces 3224514974 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit979567 checkedRows)
    (list_cover (Or.inr force592892564) (list_cover (Or.inr force2806713984) (list_cover (Or.inl rfl) list_nil)))

lemma force3229249629 : forces 3229249629 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1184369 checkedRows)
    (list_cover (Or.inr force599948384) (list_cover (Or.inl rfl) list_nil))

lemma force3255062423 : forces 3255062423 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1875061 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3270826524 : forces 3270826524 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit472391 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3286483289 : forces 3286483289 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6699389 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3299103689 : forces 3299103689 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit587269 checkedRows)
    (list_cover (Or.inr force959842914) (list_cover (Or.inl rfl) list_nil))

lemma force3334317119 : forces 3334317119 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3688453 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3364060949 : forces 3364060949 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6156343 checkedRows)
    (list_cover (Or.inr force681463218) (list_cover (Or.inl rfl) list_nil))

lemma force3375649134 : forces 3375649134 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1831187 checkedRows)
    (list_cover (Or.inr force2055158954) (list_cover (Or.inl rfl) list_nil))

lemma force3391116278 : forces 3391116278 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6190661 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3395616089 : forces 3395616089 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2839937 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3396996878 : forces 3396996878 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2383811 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3398449989 : forces 3398449989 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit590669 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3399679169 : forces 3399679169 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3226777 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

end JD4
end
