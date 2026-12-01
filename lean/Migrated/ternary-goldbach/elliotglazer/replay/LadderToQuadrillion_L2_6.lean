module
public import LadderCheck
public import LadderToQuadrillion_L1_14
public import LadderToQuadrillion_L1_15
public import LadderToQuadrillion_L1_16
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1377 : Covers 809959415611397 813254419670017 := merge c1888 c1872 (by decide +kernel)
theorem a1378 : Covers 806768389128197 810059744142337 := merge c1920 c1904 (by decide +kernel)
theorem a1380 : Covers 803569812897797 806868717659137 := merge c1952 c1936 (by decide +kernel)
theorem a1381 : Covers 798780379103237 802075005674497 := merge c2000 c1984 (by decide +kernel)
theorem a1385 : Covers 795588220157957 798880707634177 := merge c2032 c2016 (by decide +kernel)
theorem a1386 : Covers 790792662679557 794089889719297 := merge c2080 c2064 (by decide +kernel)
theorem a1389 : Covers 787598112980997 790892991210497 := merge c2112 c2096 (by decide +kernel)
theorem a1390 : Covers 782806246490117 786100747232257 := merge c2160 c2144 (by decide +kernel)
end LadderToQuadrillion
