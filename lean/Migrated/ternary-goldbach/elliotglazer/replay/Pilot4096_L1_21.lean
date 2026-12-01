module
public import LadderCheck
public import Pilot4096_L0_21
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c2688 : Covers 99999730838286630917 99999732537567732737 := ranges rs2688 99999732437239201793 (prime_of_thm2B (R := 23841794118223) (k := 2839114) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2704 : Covers 99999729248729300997 99999730938615161857 := ranges rs2704 99999730838286630913 (prime_of_thm2B (R := 23841793737003) (k := 2457894) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2720 : Covers 99999727652419141637 99999729349057831937 := ranges rs2720 99999729248729300993 (prime_of_thm2B (R := 23841793358023) (k := 2078913) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2736 : Covers 99999726059212767237 99999727752747672577 := ranges rs2736 99999727652419141633 (prime_of_thm2B (R := 23841792977433) (k := 1698322) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2752 : Covers 99999724465083645957 99999726159541298177 := ranges rs2752 99999726059212767233 (prime_of_thm2B (R := 23841792597583) (k := 1318470) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2768 : Covers 99999722870828695557 99999724565412176897 := ranges rs2768 99999724465083645953 (prime_of_thm2B (R := 23841792217513) (k := 938396) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2784 : Covers 99999721276825403397 99999722971157226497 := ranges rs2784 99999722870828695553 (prime_of_thm2B (R := 23841791837413) (k := 558288) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2800 : Covers 99999719682192965637 99999721377153934337 := ranges rs2800 99999721276825403393 (prime_of_thm2B (R := 23841791457373) (k := 178205) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
