import Conjectures.TriangleLogSaving.Dn04.Forced
import Conjectures.TriangleLogSaving.Dn04.Match00
import Conjectures.TriangleLogSaving.Dn04.Match01
import Conjectures.TriangleLogSaving.Dn04.Match02
import Conjectures.TriangleLogSaving.Dn04.Match03
import Conjectures.TriangleLogSaving.Dn04.Match04
import Conjectures.TriangleLogSaving.Dn04.Match05
import Conjectures.TriangleLogSaving.Dn04.Match06
import Conjectures.TriangleLogSaving.Dn04.Match07
import Conjectures.TriangleLogSaving.Dn04.Match08

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

lemma linked0 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 3374299278 + sign S T 102722004 ≤ 1 ∧ -1 ≤ sign S T 3374299278 + sign S T 102722004 := by
  exact block H (by decide) (by decide) (test0 checkedRows) list_nil

lemma linked1 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 49025669 + sign S T 3349562388 ≤ 1 ∧ -1 ≤ sign S T 49025669 + sign S T 3349562388 := by
  rw [add_comm (sign S T 49025669) (sign S T 3349562388)]
  exact block H (by decide) (by decide) (test1 checkedRows) list_nil

lemma linked2 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 49025669 + sign S T 3311913903 ≤ 1 ∧ -1 ≤ sign S T 49025669 + sign S T 3311913903 := by
  rw [add_comm (sign S T 49025669) (sign S T 3311913903)]
  exact block H (by decide) (by decide) (test2 checkedRows) list_nil

lemma linked3 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 3251560233 + sign S T 2297620964 ≤ 1 ∧ -1 ≤ sign S T 3251560233 + sign S T 2297620964 := by
  rw [add_comm (sign S T 3251560233) (sign S T 2297620964)]
  exact block H (by decide) (by decide) (test3 checkedRows) list_nil

lemma linked4 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 102722004 + sign S T 3365903613 ≤ 1 ∧ -1 ≤ sign S T 102722004 + sign S T 3365903613 := by
  rw [add_comm (sign S T 102722004) (sign S T 3365903613)]
  exact block H (by decide) (by decide) (test4 checkedRows) list_nil

lemma linked5 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 128714429 + sign S T 2880354453 ≤ 1 ∧ -1 ≤ sign S T 128714429 + sign S T 2880354453 := by
  rw [add_comm (sign S T 128714429) (sign S T 2880354453)]
  exact block H (by decide) (by decide) (test5 checkedRows) list_nil

lemma linked6 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 128714429 + sign S T 3164091663 ≤ 1 ∧ -1 ≤ sign S T 128714429 + sign S T 3164091663 := by
  rw [add_comm (sign S T 128714429) (sign S T 3164091663)]
  exact block H (by decide) (by decide) (test6 checkedRows) list_nil

lemma linked7 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 440914859 + sign S T 3349562388 ≤ 1 ∧ -1 ≤ sign S T 440914859 + sign S T 3349562388 := by
  rw [add_comm (sign S T 440914859) (sign S T 3349562388)]
  exact block H (by decide) (by decide) (test7 checkedRows) list_nil

lemma linked8 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 853663494 + sign S T 3348382343 ≤ 1 ∧ -1 ≤ sign S T 853663494 + sign S T 3348382343 := by
  rw [add_comm (sign S T 853663494) (sign S T 3348382343)]
  exact block H (by decide) (by decide) (test8 checkedRows) list_nil

lemma linked9 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 180123489 + sign S T 2737287123 ≤ 1 ∧ -1 ≤ sign S T 180123489 + sign S T 2737287123 := by
  rw [add_comm (sign S T 180123489) (sign S T 2737287123)]
  exact block H (by decide) (by decide) (test9 checkedRows) list_nil

lemma linked10 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 300315804 + sign S T 3348382343 ≤ 1 ∧ -1 ≤ sign S T 300315804 + sign S T 3348382343 := by
  rw [add_comm (sign S T 300315804) (sign S T 3348382343)]
  exact block H (by decide) (by decide) (test10 checkedRows) list_nil

lemma linked11 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 300315804 + sign S T 3311913903 ≤ 1 ∧ -1 ≤ sign S T 300315804 + sign S T 3311913903 := by
  rw [add_comm (sign S T 300315804) (sign S T 3311913903)]
  exact block H (by decide) (by decide) (test11 checkedRows) list_nil

lemma linked12 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 3349562388 + sign S T 85596884 ≤ 1 ∧ -1 ≤ sign S T 3349562388 + sign S T 85596884 := by
  exact block H (by decide) (by decide) (test12 checkedRows) list_nil

lemma linked13 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 2805034503 + sign S T 476663714 ≤ 1 ∧ -1 ≤ sign S T 2805034503 + sign S T 476663714 := by
  exact block H (by decide) (by decide) (test13 checkedRows) list_nil

lemma linked14 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 688250399 + sign S T 3359755278 ≤ 1 ∧ -1 ≤ sign S T 688250399 + sign S T 3359755278 := by
  rw [add_comm (sign S T 688250399) (sign S T 3359755278)]
  exact block H (by decide) (by decide) (test14 checkedRows) list_nil

lemma linked15 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 1282159869 + sign S T 3348382343 ≤ 1 ∧ -1 ≤ sign S T 1282159869 + sign S T 3348382343 := by
  rw [add_comm (sign S T 1282159869) (sign S T 3348382343)]
  exact block H (by decide) (by decide) (test15 checkedRows) list_nil

lemma linked16 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 3348382343 + sign S T 118067604 ≤ 1 ∧ -1 ≤ sign S T 3348382343 + sign S T 118067604 := by
  exact block H (by decide) (by decide) (test16 checkedRows) list_nil

lemma linked17 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 3104715213 + sign S T 85596884 ≤ 1 ∧ -1 ≤ sign S T 3104715213 + sign S T 85596884 := by
  exact block H (by decide) (by decide) (test17 checkedRows) list_nil

lemma linked18 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 3104715213 + sign S T 2839040789 ≤ 1 ∧ -1 ≤ sign S T 3104715213 + sign S T 2839040789 := by
  rw [add_comm (sign S T 3104715213) (sign S T 2839040789)]
  exact block H (by decide) (by decide) (test18 checkedRows) list_nil

lemma linked19 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 3164091663 + sign S T 12628329 ≤ 1 ∧ -1 ≤ sign S T 3164091663 + sign S T 12628329 := by
  exact block H (by decide) (by decide) (test19 checkedRows) list_nil

lemma linked20 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 3164091663 + sign S T 241317104 ≤ 1 ∧ -1 ≤ sign S T 3164091663 + sign S T 241317104 := by
  exact block H (by decide) (by decide) (test20 checkedRows) list_nil

lemma linked21 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 3017106918 + sign S T 118067604 ≤ 1 ∧ -1 ≤ sign S T 3017106918 + sign S T 118067604 := by
  exact block H (by decide) (by decide) (test21 checkedRows) list_nil

lemma linked22 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 2574240968 + sign S T 649969674 ≤ 1 ∧ -1 ≤ sign S T 2574240968 + sign S T 649969674 := by
  exact block H (by decide) (by decide) (test22 checkedRows) list_nil

lemma linked23 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 3220408653 + sign S T 500517134 ≤ 1 ∧ -1 ≤ sign S T 3220408653 + sign S T 500517134 := by
  exact block H (by decide) (by decide) (test23 checkedRows) (list_cover (And.intro force3004092753 force284201234) list_nil)

lemma linked24 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 2889173273 + sign S T 2137344519 ≤ 1 ∧ -1 ≤ sign S T 2889173273 + sign S T 2137344519 := by
  rw [add_comm (sign S T 2889173273) (sign S T 2137344519)]
  exact block H (by decide) (by decide) (test24 checkedRows) (list_cover (And.intro force1147531149 force1899359903) list_nil)

lemma linked25 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 2177456019 + sign S T 3196831118 ≤ 1 ∧ -1 ≤ sign S T 2177456019 + sign S T 3196831118 := by
  exact block H (by decide) (by decide) (test25 checkedRows) (list_cover (And.intro force1661961774 force2681336873) list_nil)

lemma linked26 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 440914859 + sign S T 2827867863 ≤ 1 ∧ -1 ≤ sign S T 440914859 + sign S T 2827867863 := by
  rw [add_comm (sign S T 440914859) (sign S T 2827867863)]
  exact block H (by decide) (by decide) (test26 checkedRows) (list_cover (And.intro force3148168503 force761215499) list_nil)

lemma linked27 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 2995358013 + sign S T 735950084 ≤ 1 ∧ -1 ≤ sign S T 2995358013 + sign S T 735950084 := by
  exact block H (by decide) (by decide) (test27 checkedRows) (list_cover (And.intro force2588426598 force329018669) list_nil)

lemma linked28 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 667541159 + sign S T 2177456019 ≤ 1 ∧ -1 ≤ sign S T 667541159 + sign S T 2177456019 := by
  exact block H (by decide) (by decide) (test28 checkedRows) (list_cover (And.intro force2492035964 force515166423) list_nil)

lemma linked29 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 513512634 + sign S T 2405629818 ≤ 1 ∧ -1 ≤ sign S T 513512634 + sign S T 2405629818 := by
  rw [add_comm (sign S T 513512634) (sign S T 2405629818)]
  exact block H (by decide) (by decide) (test29 checkedRows) (list_cover (And.intro force3217554813 force1325437629) list_nil)

lemma linked30 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 3332305478 + sign S T 957906654 ≤ 1 ∧ -1 ≤ sign S T 3332305478 + sign S T 957906654 := by
  exact block H (by decide) (by decide) (test30 checkedRows) (list_cover (And.intro force3149072813 force774673989) list_nil)

lemma linked31 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 1044418559 + sign S T 3220408653 ≤ 1 ∧ -1 ≤ sign S T 1044418559 + sign S T 3220408653 := by
  rw [add_comm (sign S T 1044418559) (sign S T 3220408653)]
  exact block H (by decide) (by decide) (test31 checkedRows) (list_cover (And.intro force2517598368 force341608274) list_nil)

lemma linked32 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 1697866664 + sign S T 3311913903 ≤ 1 ∧ -1 ≤ sign S T 1697866664 + sign S T 3311913903 := by
  exact block H (by decide) (by decide) (test32 checkedRows) (list_cover (And.intro force696603059 force2310650298) list_nil)

lemma linked33 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 3311913903 + sign S T 1148254889 ≤ 1 ∧ -1 ≤ sign S T 3311913903 + sign S T 1148254889 := by
  exact block H (by decide) (by decide) (test33 checkedRows) (list_cover (And.intro force2319704958 force156045944) list_nil)

lemma linked34 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 2813260034 + sign S T 2536458888 ≤ 1 ∧ -1 ≤ sign S T 2813260034 + sign S T 2536458888 := by
  rw [add_comm (sign S T 2813260034) (sign S T 2536458888)]
  exact block H (by decide) (by decide) (test34 checkedRows) (list_cover (And.intro force2714226093 force2991027239) list_nil)

lemma linked35 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 3304079118 + sign S T 1370560224 ≤ 1 ∧ -1 ≤ sign S T 3304079118 + sign S T 1370560224 := by
  exact block H (by decide) (by decide) (test35 checkedRows) (list_cover (And.intro force3255062423 force1321543529) list_nil)

lemma linked36 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 225802689 + sign S T 3220408653 ≤ 1 ∧ -1 ≤ sign S T 225802689 + sign S T 3220408653 := by
  rw [add_comm (sign S T 225802689) (sign S T 3220408653)]
  exact block H (by decide) (by decide) (test36 checkedRows) (list_cover (And.intro force3185913638 force191307674) (list_cover (And.intro force3112977438 force118371474) list_nil))

lemma linked37 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 3220408653 + sign S T 174820499 ≤ 1 ∧ -1 ≤ sign S T 3220408653 + sign S T 174820499 := by
  exact block H (by decide) (by decide) (test37 checkedRows) (list_cover (And.intro force3149704548 force104116394) (list_cover (And.intro force3126503643 force80915489) list_nil))

lemma linked38 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 3327801659 + sign S T 3055500018 ≤ 1 ∧ -1 ≤ sign S T 3327801659 + sign S T 3055500018 := by
  rw [add_comm (sign S T 3327801659) (sign S T 3055500018)]
  exact block H (by decide) (by decide) (test38 checkedRows) (list_cover (And.intro force3127377528 force3399679169) (list_cover (And.intro force3229249629 force14766869) list_nil))

lemma linked39 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 692980439 + sign S T 1058273823 ≤ 1 ∧ -1 ≤ sign S T 692980439 + sign S T 1058273823 := by
  exact block H (by decide) (by decide) (test39 checkedRows) (list_cover (And.intro force595632209 force960925593) (list_cover (And.intro force2500432799 force2865726183) list_nil))

lemma linked40 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 2873534498 + sign S T 180123489 ≤ 1 ∧ -1 ≤ sign S T 2873534498 + sign S T 180123489 := by
  exact block H (by decide) (by decide) (test40 checkedRows) (list_cover (And.intro force3093563858 force400152849) (list_cover (And.intro force3131991368 force438580359) (list_cover (And.intro force3396996878 force703585869) list_nil)))

lemma linked41 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 867559683 + sign S T 667541159 ≤ 1 ∧ -1 ≤ sign S T 867559683 + sign S T 667541159 := by
  rw [add_comm (sign S T 867559683) (sign S T 667541159)]
  exact block H (by decide) (by decide) (test41 checkedRows) (list_cover (And.intro force980412704 force1180431228) (list_cover (And.intro force2951645219 force3151663743) list_nil))

lemma linked42 {S T : Finset ℕ} (H : Hyp S T) :
    sign S T 2724161118 + sign S T 1233155354 ≤ 1 ∧ -1 ≤ sign S T 2724161118 + sign S T 1233155354 := by
  rw [add_comm (sign S T 2724161118) (sign S T 1233155354)]
  exact block H (by decide) (by decide) (test42 checkedRows) (list_cover (And.intro force368643629 force1859649393) list_nil)

end JD4
end
