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

lemma force2537625888 : forces 2537625888 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1038409 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force709386018 : forces 709386018 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3776863 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1887542379 : forces 1887542379 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit703121 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3255173768 : forces 3255173768 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2360203 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2070950903 : forces 2070950903 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4500007 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force3255173768) list_nil))

lemma force1488609848 : forces 1488609848 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit115201 checkedRows)
    (list_cover (Or.inr force709386018) (list_cover (Or.inl rfl) (list_cover (Or.inr force1887542379) (list_cover (Or.inr force2070950903) (list_cover (Or.inr force2537625888) list_nil)))))

lemma force1816467989 : forces 1816467989 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3589073 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1558450058 : forces 1558450058 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1405367 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1309427348 : forces 1309427348 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4880177 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3124600304 : forces 3124600304 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3081479 checkedRows)
    (list_cover (Or.inr force1309427348) (list_cover (Or.inl rfl) list_nil))

lemma force1775221173 : forces 1775221173 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit346627 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1631215703 : forces 1631215703 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6168353 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force980956613 : forces 980956613 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit156887 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1854326843 : forces 1854326843 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2801087 checkedRows)
    (list_cover (Or.inr force980956613) (list_cover (Or.inl rfl) list_nil))

lemma force2438903814 : forces 2438903814 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit121013 checkedRows)
    (list_cover (Or.inr force709386018) (list_cover (Or.inr force1558450058) (list_cover (Or.inr force1631215703) (list_cover (Or.inr force1775221173) (list_cover (Or.inr force1854326843) (list_cover (Or.inl rfl) (list_cover (Or.inr force3124600304) list_nil)))))))

lemma force6462104 : forces 6462104 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit327011 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force1488609848) (list_cover (Or.inr force1816467989) (list_cover (Or.inr force2438903814) list_nil))))

lemma force2855535309 : forces 2855535309 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit7551083 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force14766869 : forces 14766869 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit476639 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2855535309) list_nil))

lemma force21980123 : forces 21980123 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2709709 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force912646074 : forces 912646074 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1095979 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force638374748 : forces 638374748 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2798687 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force912646074) list_nil))

lemma force22687544 : forces 22687544 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit424027 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force638374748) list_nil))

lemma force30654498 : forces 30654498 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6181057 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force34538873 : forces 34538873 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2141417 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force36065514 : forces 36065514 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4742081 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force43385024 : forces 43385024 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4225189 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2004034634 : forces 2004034634 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3622963 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force686919548 : forces 686919548 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1124719 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1395903539 : forces 1395903539 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit534629 checkedRows)
    (list_cover (Or.inr force686919548) (list_cover (Or.inl rfl) list_nil))

lemma force1195186893 : forces 1195186893 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit347041 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force1395903539) list_nil))

lemma force891414734 : forces 891414734 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4410829 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2695674893 : forces 2695674893 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4255879 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1370686319 : forces 1370686319 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6996103 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2695674893) list_nil))

lemma force1511902728 : forces 1511902728 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit632321 checkedRows)
    (list_cover (Or.inr force36065514) (list_cover (Or.inl rfl) list_nil))

lemma force1840537304 : forces 1840537304 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4134883 checkedRows)
    (list_cover (Or.inr force1511902728) (list_cover (Or.inl rfl) list_nil))

lemma force49884359 : forces 49884359 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit106861 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force891414734) (list_cover (Or.inr force1195186893) (list_cover (Or.inr force1370686319) (list_cover (Or.inr force1840537304) (list_cover (Or.inr force2004034634) list_nil))))))

lemma force50069994 : forces 50069994 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5953637 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force80915489 : forces 80915489 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1239191 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force828371343 : forces 828371343 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2406227 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force81208304 : forces 81208304 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6278681 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force828371343) list_nil))

lemma force88343229 : forces 88343229 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3136769 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force102835304 : forces 102835304 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit800587 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3184927268 : forces 3184927268 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1997311 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force104116394 : forces 104116394 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2366701 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force3184927268) list_nil))

lemma force107907149 : forces 107907149 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3165919 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force110283128 : forces 110283128 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2653867 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force111454053 : forces 111454053 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit363271 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2066937399 : forces 2066937399 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4812077 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1582063049 : forces 1582063049 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1708543 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2066937399) list_nil))

lemma force1671650169 : forces 1671650169 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1849831 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force112554549 : forces 112554549 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit189671 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force1582063049) (list_cover (Or.inr force1671650169) list_nil)))

lemma force118371474 : forces 118371474 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3487333 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force122965248 : forces 122965248 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1566637 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force123933983 : forces 123933983 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit142697 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force147338534 : forces 147338534 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2293037 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force147980229 : forces 147980229 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2558879 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force382963488 : forces 382963488 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit665017 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2608279109 : forces 2608279109 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1681957 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2966928248 : forces 2966928248 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit760343 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2965024013 : forces 2965024013 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit126949 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2966928248) list_nil))

lemma force1786356798 : forces 1786356798 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit443147 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2965024013) list_nil))

lemma force543612549 : forces 543612549 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit409483 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force1786356798) list_nil))

lemma force1933483113 : forces 1933483113 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3668893 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force927544718 : forces 927544718 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2671969 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1357814574 : forces 1357814574 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3149009 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1932712208 : forces 1932712208 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit7131533 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2588242799 : forces 2588242799 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit747731 checkedRows)
    (list_cover (Or.inr force1932712208) (list_cover (Or.inl rfl) list_nil))

lemma force2613837839 : forces 2613837839 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3731549 checkedRows)
    (list_cover (Or.inr force147980229) (list_cover (Or.inl rfl) list_nil))

lemma force1964363699 : forces 1964363699 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit724331 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2678025593 : forces 2678025593 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit489539 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force281649788 : forces 281649788 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit432161 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force464274494 : forces 464274494 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit537287 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2487662483 : forces 2487662483 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit53323 checkedRows)
    (list_cover (Or.inr force281649788) (list_cover (Or.inr force382963488) (list_cover (Or.inr force464274494) (list_cover (Or.inr force543612549) (list_cover (Or.inr force927544718) (list_cover (Or.inr force1357814574) (list_cover (Or.inr force1933483113) (list_cover (Or.inr force1964363699) (list_cover (Or.inl rfl) (list_cover (Or.inr force2588242799) (list_cover (Or.inr force2608279109) (list_cover (Or.inr force2613837839) (list_cover (Or.inr force2678025593) list_nil)))))))))))))

lemma force152846894 : forces 152846894 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit482399 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2487662483) list_nil))

lemma force156045944 : forces 156045944 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1408217 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force163118309 : forces 163118309 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit382021 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force163325388 : forces 163325388 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit479951 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force177820368 : forces 177820368 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5038013 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force179446824 : forces 179446824 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1943663 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1868126414 : forces 1868126414 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit567323 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2923576838 : forces 2923576838 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5887711 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force258195053 : forces 258195053 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit810253 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1656059799 : forces 1656059799 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit697387 checkedRows)
    (list_cover (Or.inr force258195053) (list_cover (Or.inl rfl) list_nil))

lemma force2506067478 : forces 2506067478 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit269701 checkedRows)
    (list_cover (Or.inr force179446824) (list_cover (Or.inr force1656059799) (list_cover (Or.inl rfl) list_nil)))

lemma force187216964 : forces 187216964 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit121369 checkedRows)
    (list_cover (Or.inr force50069994) (list_cover (Or.inl rfl) (list_cover (Or.inr force1868126414) (list_cover (Or.inr force2506067478) (list_cover (Or.inr force2923576838) list_nil)))))

lemma force191307674 : forces 191307674 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4309741 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force195640694 : forces 195640694 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit466853 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force197514569 : forces 197514569 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2168701 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force205508763 : forces 205508763 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1034387 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force208626758 : forces 208626758 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5601923 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force218694033 : forces 218694033 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4930589 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2640444594 : forces 2640444594 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit217499 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force232060703 : forces 232060703 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4731599 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2640444594) list_nil))

lemma force244320039 : forces 244320039 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1920271 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force253882829 : forces 253882829 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit533671 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force268260584 : forces 268260584 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1025149 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force270334929 : forces 270334929 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2235731 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force283683573 : forces 283683573 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2344627 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force284201234 : forces 284201234 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3126269 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force298955634 : forces 298955634 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3878893 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force299557248 : forces 299557248 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2655943 checkedRows)
    (list_cover (Or.inr force111454053) (list_cover (Or.inl rfl) list_nil))

lemma force2895744269 : forces 2895744269 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1101697 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force300558323 : forces 300558323 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit600403 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2895744269) list_nil))

lemma force305959523 : forces 305959523 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6080023 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force311008194 : forces 311008194 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4671703 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force320047739 : forces 320047739 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2950307 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force329018669 : forces 329018669 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2692199 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force341608274 : forces 341608274 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1158863 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force364674639 : forces 364674639 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit316177 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force365890394 : forces 365890394 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit365377 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3184107264 : forces 3184107264 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2379383 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1644125924 : forces 1644125924 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit510457 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1606160238 : forces 1606160238 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4373053 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1162481514 : forces 1162481514 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1347103 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force1606160238) list_nil))

lemma force1317178653 : forces 1317178653 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1218433 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2992567083 : forces 2992567083 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3978683 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1375486173 : forces 1375486173 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit501707 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2992567083) list_nil))

lemma force368643629 : forces 368643629 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit60737 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force1162481514) (list_cover (Or.inr force1317178653) (list_cover (Or.inr force1375486173) (list_cover (Or.inr force1644125924) (list_cover (Or.inr force3184107264) list_nil))))))

lemma force370725399 : forces 370725399 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2762197 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1907399373 : forces 1907399373 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3733397 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force382834968 : forces 382834968 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4955101 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force1907399373) list_nil))

lemma force400152849 : forces 400152849 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1545751 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2308353324 : forces 2308353324 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5751007 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force788072588 : forces 788072588 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit281117 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2308353324) list_nil))

lemma force402665648 : forces 402665648 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6423449 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force788072588) list_nil))

lemma force413233013 : forces 413233013 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3157579 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force422845973 : forces 422845973 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1727881 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force427065209 : forces 427065209 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3460421 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force438580359 : forces 438580359 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit943249 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force443051399 : forces 443051399 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4166867 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force454691829 : forces 454691829 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1642031 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3385566674 : forces 3385566674 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2400469 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force465021113 : forces 465021113 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4857199 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force3385566674) list_nil))

lemma force3181771814 : forces 3181771814 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1952833 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1200164264 : forces 1200164264 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit743089 checkedRows)
    (list_cover (Or.inr force311008194) (list_cover (Or.inr force413233013) (list_cover (Or.inl rfl) (list_cover (Or.inr force3181771814) list_nil))))

lemma force468816899 : forces 468816899 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit188249 checkedRows)
    (list_cover (Or.inr force177820368) (list_cover (Or.inl rfl) (list_cover (Or.inr force1200164264) list_nil)))

lemma force484730454 : forces 484730454 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3173257 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force494176883 : forces 494176883 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4027151 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2893519664 : forces 2893519664 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit9094993 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2512646379 : forces 2512646379 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit746183 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force508009049 : forces 508009049 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit189019 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2512646379) (list_cover (Or.inr force2893519664) list_nil)))

lemma force515166423 : forces 515166423 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1589981 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force524775633 : forces 524775633 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1370407 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force527955428 : forces 527955428 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2437159 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force813143858 : forces 813143858 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5074603 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force548306264 : forces 548306264 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit635617 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force813143858) list_nil))

lemma force554411834 : forces 554411834 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4430663 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force567470969 : forces 567470969 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit655211 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1825605693 : forces 1825605693 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1790279 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1662886269 : forces 1662886269 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5014249 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force572244129 : forces 572244129 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit382589 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force1662886269) (list_cover (Or.inr force1825605693) list_nil)))

lemma force578741384 : forces 578741384 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit214729 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force583470834 : forces 583470834 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit637349 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force583666598 : forces 583666598 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2238277 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force589569659 : forces 589569659 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4128031 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force592892564 : forces 592892564 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4055983 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force595632209 : forces 595632209 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1816187 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force599948384 : forces 599948384 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit718343 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1419986544 : forces 1419986544 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit596933 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force599949714 : forces 599949714 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2713813 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force1419986544) list_nil))

lemma force3315845423 : forces 3315845423 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4085857 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force600979013 : forces 600979013 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3934589 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force3315845423) list_nil))

lemma force601773554 : forces 601773554 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1178269 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force608202404 : forces 608202404 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1249519 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2779876043 : forces 2779876043 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit887113 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force747688944 : forces 747688944 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit7339313 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1691896404 : forces 1691896404 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1446919 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3050009624 : forces 3050009624 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6622523 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force639740658 : forces 639740658 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit107053 checkedRows)
    (list_cover (Or.inr force427065209) (list_cover (Or.inl rfl) (list_cover (Or.inr force747688944) (list_cover (Or.inr force1691896404) (list_cover (Or.inr force2779876043) (list_cover (Or.inr force3050009624) list_nil))))))

lemma force652645434 : forces 652645434 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1001639 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force661374968 : forces 661374968 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2024249 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force662904078 : forces 662904078 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit770873 checkedRows)
    (list_cover (Or.inr force244320039) (list_cover (Or.inl rfl) list_nil))

lemma force676361369 : forces 676361369 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1046369 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force681463218 : forces 681463218 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1705141 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force688648034 : forces 688648034 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2102341 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force690758829 : forces 690758829 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit378671 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force694852968 : forces 694852968 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5662087 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2474794088 : forces 2474794088 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit953621 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2512363709 : forces 2512363709 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit311869 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force696573714 : forces 696573714 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit95597 checkedRows)
    (list_cover (Or.inr force694852968) (list_cover (Or.inl rfl) (list_cover (Or.inr force2474794088) (list_cover (Or.inr force2512363709) list_nil))))

lemma force696603059 : forces 696603059 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1299269 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force703585869 : forces 703585869 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2191159 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force712500108 : forces 712500108 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit848087 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3246862883 : forces 3246862883 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit335567 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force753244469 : forces 753244469 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1037791 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force3246862883) list_nil))

lemma force761215499 : forces 761215499 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2475547 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force774673989 : forces 774673989 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3641069 checkedRows)
    (list_cover (Or.inr force688648034) (list_cover (Or.inl rfl) list_nil))

lemma force821792213 : forces 821792213 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1306601 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1470428594 : forces 1470428594 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2184997 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3193909563 : forces 3193909563 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit723053 checkedRows)
    (list_cover (Or.inr force1470428594) (list_cover (Or.inl rfl) list_nil))

lemma force822908228 : forces 822908228 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6678877 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force3193909563) list_nil))

lemma force858500088 : forces 858500088 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1470173 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force892118624 : forces 892118624 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit828071 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force895551479 : forces 895551479 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1846171 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force897570594 : forces 897570594 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1181171 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force897843308 : forces 897843308 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit637711 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force898720338 : forces 898720338 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1943867 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1999124234 : forces 1999124234 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1222567 checkedRows)
    (list_cover (Or.inr force821792213) (list_cover (Or.inl rfl) list_nil))

lemma force2504148698 : forces 2504148698 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit271829 checkedRows)
    (list_cover (Or.inr force1999124234) (list_cover (Or.inl rfl) list_nil))

lemma force925863059 : forces 925863059 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit439949 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2504148698) list_nil))

lemma force926023089 : forces 926023089 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit633559 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force930437013 : forces 930437013 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1470281 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force931709744 : forces 931709744 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2435149 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force934119324 : forces 934119324 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit438937 checkedRows)
    (list_cover (Or.inr force43385024) (list_cover (Or.inl rfl) list_nil))

lemma force944363264 : forces 944363264 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5250919 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force946609589 : forces 946609589 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit583783 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force948892308 : forces 948892308 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2691223 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force950531153 : forces 950531153 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2473193 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force959842914 : forces 959842914 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit3293233 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force960925593 : forces 960925593 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2673677 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force962004528 : forces 962004528 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5796863 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force965624438 : forces 965624438 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5106707 checkedRows)
    (list_cover (Or.inr force21980123) (list_cover (Or.inl rfl) list_nil))

lemma force980412704 : forces 980412704 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit7077737 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force999899129 : forces 999899129 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit794743 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3219574778 : forces 3219574778 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2442197 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2019760244 : forces 2019760244 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4192477 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1704383238 : forces 1704383238 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1099727 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1006820243 : forces 1006820243 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit687179 checkedRows)
    (list_cover (Or.inr force944363264) (list_cover (Or.inl rfl) (list_cover (Or.inr force1704383238) (list_cover (Or.inr force2019760244) (list_cover (Or.inr force3219574778) list_nil)))))

lemma force3007354823 : forces 3007354823 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1059769 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3048108399 : forces 3048108399 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit506903 checkedRows)
    (list_cover (Or.inr force3007354823) (list_cover (Or.inl rfl) list_nil))

lemma force1023471873 : forces 1023471873 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit433229 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force3048108399) list_nil))

lemma force1028377359 : forces 1028377359 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4789721 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1029083603 : forces 1029083603 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1457333 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force3042389004 : forces 3042389004 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6818183 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1451563694 : forces 1451563694 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit177209 checkedRows)
    (list_cover (Or.inr force123933983) (list_cover (Or.inl rfl) (list_cover (Or.inr force3042389004) list_nil)))

lemma force1031473034 : forces 1031473034 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit212167 checkedRows)
    (list_cover (Or.inr force898720338) (list_cover (Or.inl rfl) (list_cover (Or.inr force1451563694) list_nil)))

lemma force3066474189 : forces 3066474189 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit7170971 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1051346723 : forces 1051346723 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit287137 checkedRows)
    (list_cover (Or.inr force30654498) (list_cover (Or.inr force364674639) (list_cover (Or.inl rfl) (list_cover (Or.inr force3066474189) list_nil))))

lemma force1062027953 : forces 1062027953 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit816817 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2288111859 : forces 2288111859 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1360223 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1072344033 : forces 1072344033 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit198929 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2288111859) list_nil))

lemma force1080463479 : forces 1080463479 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit6771211 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1084649864 : forces 1084649864 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1073909 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1109583543 : forces 1109583543 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit2856923 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1137029178 : forces 1137029178 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit4726277 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1140604554 : forces 1140604554 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit860087 checkedRows)
    (list_cover (Or.inr force608202404) (list_cover (Or.inl rfl) list_nil))

lemma force1142931363 : forces 1142931363 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit5388407 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1147531149 : forces 1147531149 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit7186679 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2791005168 : forces 2791005168 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit264263 checkedRows)
    (list_cover (Or.inr force320047739) (list_cover (Or.inl rfl) list_nil))

lemma force2988125103 : forces 2988125103 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit322727 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1180431228 : forces 1180431228 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit126023 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2791005168) (list_cover (Or.inr force2988125103) list_nil)))

lemma force1183191809 : forces 1183191809 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit749137 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1187704299 : forces 1187704299 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit569117 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force1189592534 : forces 1189592534 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit638117 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2204280878 : forces 2204280878 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit380231 checkedRows)
    (list_cover (Or.inr force600979013) (list_cover (Or.inl rfl) list_nil))

lemma force2289160424 : forces 2289160424 :=
  drop_forced (i := 0) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit999091 checkedRows)
    (list_cover (Or.inr force2204280878) (list_cover (Or.inl rfl) list_nil))

lemma force1850788268 : forces 1850788268 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1114909 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

lemma force2446065734 : forces 2446065734 :=
  drop_forced (i := 2) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit1715873 checkedRows)
    (list_cover (Or.inr force1850788268) (list_cover (Or.inl rfl) list_nil))

lemma force1195598633 : forces 1195598633 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit227399 checkedRows)
    (list_cover (Or.inl rfl) (list_cover (Or.inr force2289160424) (list_cover (Or.inr force2446065734) list_nil)))

lemma force1208484428 : forces 1208484428 :=
  drop_forced (i := 1) (by decide) (mem_Icc.mpr (by decide)) (by decide) (hit628363 checkedRows)
    (list_cover (Or.inl rfl) list_nil)

end JD4
end
