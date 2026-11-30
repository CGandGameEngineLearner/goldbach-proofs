import FiberPart00
import FiberPart01
import FiberPart02
import FiberPart03
import FiberPart04
import FiberPart05
import FiberPart06
import FiberPart07
import FiberPart08
import FiberPart09
import FiberPart10
import FiberPart11
import FiberPart12
import FiberPart13
import FiberPart14
import FiberPart15
import FiberPart16
import FiberPart17
import FiberPart18
import FiberPart19
import FiberPart20
import FiberPart21
import FiberPart22
import FiberPart23
import TrueMu
namespace ButheAnchor.Seven
private theorem f0_1 : Span FiberWitness 707107 719395 := FiberPart00.checked
private theorem f1_2 : Span FiberWitness 719395 731683 := FiberPart01.checked
private theorem f2_3 : Span FiberWitness 731683 743971 := FiberPart02.checked
private theorem f1_3 : Span FiberWitness 719395 743971 := span_join (lo:=719395) (cut:=731683) (hi:=743971) f1_2 f2_3
private theorem f0_3 : Span FiberWitness 707107 743971 := span_join (lo:=707107) (cut:=719395) (hi:=743971) f0_1 f1_3
private theorem f3_4 : Span FiberWitness 743971 756259 := FiberPart03.checked
private theorem f4_5 : Span FiberWitness 756259 768547 := FiberPart04.checked
private theorem f5_6 : Span FiberWitness 768547 780835 := FiberPart05.checked
private theorem f4_6 : Span FiberWitness 756259 780835 := span_join (lo:=756259) (cut:=768547) (hi:=780835) f4_5 f5_6
private theorem f3_6 : Span FiberWitness 743971 780835 := span_join (lo:=743971) (cut:=756259) (hi:=780835) f3_4 f4_6
private theorem f0_6 : Span FiberWitness 707107 780835 := span_join (lo:=707107) (cut:=743971) (hi:=780835) f0_3 f3_6
private theorem f6_7 : Span FiberWitness 780835 793123 := FiberPart06.checked
private theorem f7_8 : Span FiberWitness 793123 805411 := FiberPart07.checked
private theorem f8_9 : Span FiberWitness 805411 817699 := FiberPart08.checked
private theorem f7_9 : Span FiberWitness 793123 817699 := span_join (lo:=793123) (cut:=805411) (hi:=817699) f7_8 f8_9
private theorem f6_9 : Span FiberWitness 780835 817699 := span_join (lo:=780835) (cut:=793123) (hi:=817699) f6_7 f7_9
private theorem f9_10 : Span FiberWitness 817699 829987 := FiberPart09.checked
private theorem f10_11 : Span FiberWitness 829987 842275 := FiberPart10.checked
private theorem f11_12 : Span FiberWitness 842275 854563 := FiberPart11.checked
private theorem f10_12 : Span FiberWitness 829987 854563 := span_join (lo:=829987) (cut:=842275) (hi:=854563) f10_11 f11_12
private theorem f9_12 : Span FiberWitness 817699 854563 := span_join (lo:=817699) (cut:=829987) (hi:=854563) f9_10 f10_12
private theorem f6_12 : Span FiberWitness 780835 854563 := span_join (lo:=780835) (cut:=817699) (hi:=854563) f6_9 f9_12
private theorem f0_12 : Span FiberWitness 707107 854563 := span_join (lo:=707107) (cut:=780835) (hi:=854563) f0_6 f6_12
private theorem f12_13 : Span FiberWitness 854563 866851 := FiberPart12.checked
private theorem f13_14 : Span FiberWitness 866851 879139 := FiberPart13.checked
private theorem f14_15 : Span FiberWitness 879139 891427 := FiberPart14.checked
private theorem f13_15 : Span FiberWitness 866851 891427 := span_join (lo:=866851) (cut:=879139) (hi:=891427) f13_14 f14_15
private theorem f12_15 : Span FiberWitness 854563 891427 := span_join (lo:=854563) (cut:=866851) (hi:=891427) f12_13 f13_15
private theorem f15_16 : Span FiberWitness 891427 903715 := FiberPart15.checked
private theorem f16_17 : Span FiberWitness 903715 916003 := FiberPart16.checked
private theorem f17_18 : Span FiberWitness 916003 928291 := FiberPart17.checked
private theorem f16_18 : Span FiberWitness 903715 928291 := span_join (lo:=903715) (cut:=916003) (hi:=928291) f16_17 f17_18
private theorem f15_18 : Span FiberWitness 891427 928291 := span_join (lo:=891427) (cut:=903715) (hi:=928291) f15_16 f16_18
private theorem f12_18 : Span FiberWitness 854563 928291 := span_join (lo:=854563) (cut:=891427) (hi:=928291) f12_15 f15_18
private theorem f18_19 : Span FiberWitness 928291 940579 := FiberPart18.checked
private theorem f19_20 : Span FiberWitness 940579 952867 := FiberPart19.checked
private theorem f20_21 : Span FiberWitness 952867 965155 := FiberPart20.checked
private theorem f19_21 : Span FiberWitness 940579 965155 := span_join (lo:=940579) (cut:=952867) (hi:=965155) f19_20 f20_21
private theorem f18_21 : Span FiberWitness 928291 965155 := span_join (lo:=928291) (cut:=940579) (hi:=965155) f18_19 f19_21
private theorem f21_22 : Span FiberWitness 965155 977443 := FiberPart21.checked
private theorem f22_23 : Span FiberWitness 977443 989731 := FiberPart22.checked
private theorem f23_24 : Span FiberWitness 989731 1000000 := FiberPart23.checked
private theorem f22_24 : Span FiberWitness 977443 1000000 := span_join (lo:=977443) (cut:=989731) (hi:=1000000) f22_23 f23_24
private theorem f21_24 : Span FiberWitness 965155 1000000 := span_join (lo:=965155) (cut:=977443) (hi:=1000000) f21_22 f22_24
private theorem f18_24 : Span FiberWitness 928291 1000000 := span_join (lo:=928291) (cut:=965155) (hi:=1000000) f18_21 f21_24
private theorem f12_24 : Span FiberWitness 854563 1000000 := span_join (lo:=854563) (cut:=928291) (hi:=1000000) f12_18 f18_24
private theorem f0_24 : Span FiberWitness 707107 1000000 := span_join (lo:=707107) (cut:=854563) (hi:=1000000) f0_12 f12_24
theorem tail_correct {q : ℕ} (lo : 707107 ≤ q) (hi : q < R) : FiberTruth q :=
  fiber_truth muValue_correct (by omega) (f0_24 q lo hi)
end ButheAnchor.Seven
