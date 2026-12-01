module
public import LadderCheck
public import Pilot4096_L0_13
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c1664 : Covers 99999832837552340997 99999834537127044097 := ranges rs1664 99999834436798513153 (prime_of_thm2B (R := 23841818436813) (k := 1991879) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1680 : Covers 99999831241158295557 99999832937880871937 := ranges rs1680 99999832837552340993 (prime_of_thm2B (R := 23841818055523) (k := 1610587) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1696 : Covers 99999829646274199557 99999831341486826497 := ranges rs1696 99999831241158295553 (prime_of_thm2B (R := 23841817674913) (k := 1229975) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1712 : Covers 99999828055668293637 99999829746602730497 := ranges rs1712 99999829646274199553 (prime_of_thm2B (R := 23841817294663) (k := 849721) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1728 : Covers 99999826462294147077 99999828155996824577 := ranges rs1728 99999828055668293633 (prime_of_thm2B (R := 23841816915433) (k := 470480) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1744 : Covers 99999824862334943237 99999826562622678017 := ranges rs1744 99999826462294147073 (prime_of_thm2B (R := 23841816535543) (k := 90489) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1760 : Covers 99999823269086625797 99999824962663474177 := ranges rs1760 99999824862334943233 (prime_of_thm2B (R := 23841816154083) (k := 8097761) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1776 : Covers 99999821679655124997 99999823369415156737 := ranges rs1776 99999823269086625793 (prime_of_thm2B (R := 23841815774223) (k := 7717901) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
