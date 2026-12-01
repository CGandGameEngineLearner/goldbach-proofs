module
public import LadderCheck
public import Pilot4096_L0_3
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c384 : Covers 99999960351104827397 99999962051979764737 := ranges rs384 99999961951651233793 (prime_of_thm2B (R := 23841848838723) (k := 7227969) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c400 : Covers 99999958757269307397 99999960451433358337 := ranges rs400 99999960351104827393 (prime_of_thm2B (R := 23841848457123) (k := 6846369) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c416 : Covers 99999957162888527877 99999958857597838337 := ranges rs416 99999958757269307393 (prime_of_thm2B (R := 23841848077123) (k := 6466369) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c432 : Covers 99999955571024330757 99999957263217058817 := ranges rs432 99999957162888527873 (prime_of_thm2B (R := 23841847696993) (k := 6086239) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c448 : Covers 99999953979663450117 99999955671352861697 := ranges rs448 99999955571024330753 (prime_of_thm2B (R := 23841847317463) (k := 5706709) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c464 : Covers 99999952384234094597 99999954079991981057 := ranges rs464 99999953979663450113 (prime_of_thm2B (R := 23841846938053) (k := 5327298) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c480 : Covers 99999950785700954117 99999952484562625537 := ranges rs480 99999952384234094593 (prime_of_thm2B (R := 23841846557673) (k := 4946918) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c496 : Covers 99999949192368750597 99999950886029485057 := ranges rs496 99999950785700954113 (prime_of_thm2B (R := 23841846176553) (k := 4565798) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
