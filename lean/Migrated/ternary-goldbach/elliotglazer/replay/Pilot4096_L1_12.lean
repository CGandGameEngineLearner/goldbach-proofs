module
public import LadderCheck
public import Pilot4096_L0_12
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c1536 : Covers 99999845597086482437 99999847288062862337 := ranges rs1536 99999847187734331393 (prime_of_thm2B (R := 23841821476873) (k := 5031942) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1552 : Covers 99999844004509253637 99999845697415013377 := ranges rs1552 99999845597086482433 (prime_of_thm2B (R := 23841821097633) (k := 4652702) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1568 : Covers 99999842410589847557 99999844104837784577 := ranges rs1568 99999844004509253633 (prime_of_thm2B (R := 23841820717933) (k := 4273002) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1584 : Covers 99999840815454093317 99999842510918378497 := ranges rs1584 99999842410589847553 (prime_of_thm2B (R := 23841820337913) (k := 3892982) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1600 : Covers 99999839219731136517 99999840915782624257 := ranges rs1600 99999840815454093313 (prime_of_thm2B (R := 23841819957603) (k := 3512671) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1616 : Covers 99999837627489452037 99999839320059667457 := ranges rs1616 99999839219731136513 (prime_of_thm2B (R := 23841819577153) (k := 3132221) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1632 : Covers 99999836031724552197 99999837727817982977 := ranges rs1632 99999837627489452033 (prime_of_thm2B (R := 23841819197533) (k := 2752600) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1648 : Covers 99999834436798513157 99999836132053083137 := ranges rs1648 99999836031724552193 (prime_of_thm2B (R := 23841818817073) (k := 2372140) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
