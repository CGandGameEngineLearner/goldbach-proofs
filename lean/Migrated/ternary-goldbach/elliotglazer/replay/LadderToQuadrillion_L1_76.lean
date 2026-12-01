module
public import LadderCheck
public import LadderToQuadrillion_L0_76
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c9728 : Covers 27320828035077 29021199655937 := ranges rs9728 28920871124993 (prime_of_thm2B (R := 6895273) (k := 6895273) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9744 : Covers 25724392046597 27421156566017 := ranges rs9744 27320828035073 (prime_of_thm2B (R := 6513793) (k := 6513793) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9760 : Covers 24130137096197 25824720577537 := ranges rs9760 25724392046593 (prime_of_thm2B (R := 6133173) (k := 6133173) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9776 : Covers 22531478126597 24230465627137 := ranges rs9776 24130137096193 (prime_of_thm2B (R := 5753073) (k := 5753073) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9792 : Covers 20930722004997 22631806657537 := ranges rs9792 22531478126593 (prime_of_thm2B (R := 5371923) (k := 5371923) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9808 : Covers 19332398579717 21031050535937 := ranges rs9808 20930722004993 (prime_of_thm2B (R := 4990273) (k := 4990273) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9824 : Covers 17735752876037 19432727110657 := ranges rs9824 19332398579713 (prime_of_thm2B (R := 4609203) (k := 4609203) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9840 : Covers 16139987976197 17836081406977 := ranges rs9840 17735752876033 (prime_of_thm2B (R := 4228533) (k := 4228533) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
