module

public import EHP.Certificates.RadialDescentCheck

@[expose] public section
namespace EHP.Certificates.SexticSmallThird.MiddleFourth

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def seeds6 : Array ℕ := #[100000000000000, 0, 75000000000000, 60000000000000]


def bounds6_2 : Array ℕ := #[100000000000000, 0, 75000000000000, 60000000000000, 78533978381387]

def contour6_2 : RadialSamplingRow := ⟨71/50, 495983/1000000, 1326259/1000000, 419319/1000000⟩

def band6_2_0 : DescentRadiusBand := ⟨217/256, 0, 1, 16536631/20000000⟩

private theorem cell6_2_0 : band6_2_0.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (0) := by
  decide +kernel

def band6_2_1 : DescentRadiusBand := ⟨221/256, 223/512, 217544/341309, 10588561/12500000⟩

private theorem cell6_2_1 : band6_2_1.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (217/256) := by
  decide +kernel

def band6_2_2 : DescentRadiusBand := ⟨111/128, 467/1024, 831888/1350725, 4261521/5000000⟩

private theorem cell6_2_2 : band6_2_2.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (221/256) := by
  decide +kernel

def band6_2_3 : DescentRadiusBand := ⟨223/256, 59/128, 12844/21045, 10719853/12500000⟩

private theorem cell6_2_3 : band6_2_3.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (111/128) := by
  decide +kernel

def band6_2_4 : DescentRadiusBand := ⟨227/256, 239/512, 67624/111839, 10693127/12500000⟩

private theorem cell6_2_4 : band6_2_4.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (223/256) := by
  decide +kernel

def band6_2_5 : DescentRadiusBand := ⟨251/256, 251/512, 6616/11385, 84012971/100000000⟩

private theorem cell6_2_5 : band6_2_5.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (227/256) := by
  decide +kernel

def band6_2_6 : DescentRadiusBand := ⟨1, 189/256, 20932/55141, 18309317/25000000⟩

private theorem cell6_2_6 : band6_2_6.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (251/256) := by
  decide +kernel

def step6_2 : ConditionalDescentStep :=
  ⟨2, 1351/1000, 138832971/125000000, bounds6_2, [band6_2_0, band6_2_1, band6_2_2, band6_2_3, band6_2_4, band6_2_5, band6_2_6]⟩

theorem checked6_2 : step6_2.radialCheck 6 seeds6 (73/100) contour6_2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step6_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell6_2_0, cell6_2_1, cell6_2_2, cell6_2_3, cell6_2_4, cell6_2_5, cell6_2_6, by decide +kernel⟩

end EHP.Certificates.SexticSmallThird.MiddleFourth
