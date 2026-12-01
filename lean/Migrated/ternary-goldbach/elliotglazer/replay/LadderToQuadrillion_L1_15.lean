module
public import LadderCheck
public import LadderToQuadrillion_L0_15
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c1920 : Covers 806768389128197 808460959343617 := ranges rs1920 808360630812673 (prime_of_thm2B (R := 192728193) (k := 8178816) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1936 : Covers 805167003860997 806868717659137 := ranges rs1936 806768389128193 (prime_of_thm2B (R := 192348573) (k := 7799196) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1952 : Covers 803569812897797 805267332391937 := ranges rs1952 805167003860993 (prime_of_thm2B (R := 191966773) (k := 7417396) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1968 : Covers 801974677143557 803670141428737 := ranges rs1968 803569812897793 (prime_of_thm2B (R := 191585973) (k := 7036596) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1984 : Covers 800377318408197 802075005674497 := ranges rs1984 801974677143553 (prime_of_thm2B (R := 191205663) (k := 6656286) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2000 : Covers 798780379103237 800477646939137 := ranges rs2000 800377318408193 (prime_of_thm2B (R := 190824823) (k := 6275446) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2016 : Covers 797186291924997 798880707634177 := ranges rs2016 798780379103233 (prime_of_thm2B (R := 190444083) (k := 5894706) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2032 : Covers 795588220157957 797286620455937 := ranges rs2032 797186291924993 (prime_of_thm2B (R := 190064023) (k := 5514646) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
