module

public import EHP.Certificates.RadialDescentCheck

@[expose] public section
namespace EHP.Certificates.SmallRadialDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def seeds6 : Array ℕ := #[100000000000000, 0, 25000000000000, 25000000000000]


def bounds6_2 : Array ℕ := #[100000000000000, 0, 25000000000000, 25000000000000, 42629500794080]

def contour6_2 : RadialSamplingRow := ⟨71/50, 495983/1000000, 1326259/1000000, 419319/1000000⟩

def band6_2_0 : DescentRadiusBand := ⟨189/256, 0, 1, 70828811/100000000⟩

private theorem cell6_2_0 : band6_2_0.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (0) := by
  decide +kernel

def band6_2_1 : DescentRadiusBand := ⟨191/256, 331/1024, 1064464/1397781, 71561657/100000000⟩

private theorem cell6_2_1 : band6_2_1.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (189/256) := by
  decide +kernel

def band6_2_2 : DescentRadiusBand := ⟨3/4, 169/512, 263496/349517, 71933797/100000000⟩

private theorem cell6_2_2 : band6_2_2.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (191/256) := by
  decide +kernel

def band6_2_3 : DescentRadiusBand := ⟨97/128, 341/1024, 1048576/1398101, 35931887/50000000⟩

private theorem cell6_2_3 : band6_2_3.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (3/4) := by
  decide +kernel

def band6_2_4 : DescentRadiusBand := ⟨205/256, 349/1024, 1037408/1397925, 71103079/100000000⟩

private theorem cell6_2_4 : band6_2_4.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (97/128) := by
  decide +kernel

def band6_2_5 : DescentRadiusBand := ⟨1, 391/1024, 322416/463567, 12956271/20000000⟩

private theorem cell6_2_5 : band6_2_5.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (205/256) := by
  decide +kernel

def step6_2 : ConditionalDescentStep :=
  ⟨2, 1351/1000, 138832971/125000000, bounds6_2, [band6_2_0, band6_2_1, band6_2_2, band6_2_3, band6_2_4, band6_2_5]⟩

theorem checked6_2 : step6_2.radialCheck 6 seeds6 (73/100) contour6_2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step6_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell6_2_0, cell6_2_1, cell6_2_2, cell6_2_3, cell6_2_4, cell6_2_5, by decide +kernel⟩

end EHP.Certificates.SmallRadialDescent
