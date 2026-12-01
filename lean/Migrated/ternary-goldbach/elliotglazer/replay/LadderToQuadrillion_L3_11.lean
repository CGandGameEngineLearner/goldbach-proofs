module
public import LadderCheck
public import LadderToQuadrillion_L1_54
public import LadderToQuadrillion_L1_55
public import LadderToQuadrillion_L1_56
public import LadderToQuadrillion_L1_57
public import LadderToQuadrillion_L1_58
public import LadderToQuadrillion_L2_22
public import LadderToQuadrillion_L2_23
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1691 : Covers 305269636595717 310162418820097 := merge a1690 c6912 (by decide +kernel)
theorem a1695 : Covers 297278229184517 302170508092417 := merge a1694 c6992 (by decide +kernel)
theorem a1700 : Covers 289295420096517 294180988118017 := merge a1699 c7072 (by decide +kernel)
theorem a1704 : Covers 281313701527557 286203673568257 := merge a1703 c7152 (by decide +kernel)
theorem a1710 : Covers 273320909996037 278218725385217 := merge a1709 c7232 (by decide +kernel)
theorem a1714 : Covers 265331348078597 270229037638657 := merge a1713 c7312 (by decide +kernel)
theorem a1719 : Covers 257352649408517 262240692069377 := merge a1718 c7392 (by decide +kernel)
theorem a1723 : Covers 249365813788677 254256331088897 := merge a1722 c7472 (by decide +kernel)
end LadderToQuadrillion
