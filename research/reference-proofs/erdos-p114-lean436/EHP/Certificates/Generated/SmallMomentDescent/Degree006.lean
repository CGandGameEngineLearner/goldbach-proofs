module

public import EHP.Certificates.RadialDescentCheck

@[expose] public section
namespace EHP.Certificates.SmallMomentDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def seeds6 : Array ℕ := #[100000000000000, 0, 40000000000000, 40000000000000]


def bounds6_2 : Array ℕ := #[100000000000000, 0, 40000000000000, 40000000000000, 55260421625518]

def contour6_2 : RadialSamplingRow := ⟨71/50, 495983/1000000, 1326259/1000000, 419319/1000000⟩

def band6_2_0 : DescentRadiusBand := ⟨101/128, 0, 1, 15175949/20000000⟩

private theorem cell6_2_0 : band6_2_0.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (0) := by
  decide +kernel

def band6_2_1 : DescentRadiusBand := ⟨51/64, 379/1024, 329312/464615, 3836073/5000000⟩

private theorem cell6_2_1 : band6_2_1.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (101/128) := by
  decide +kernel

def band6_2_2 : DescentRadiusBand := ⟨205/256, 387/1024, 74944/107065, 77149359/100000000⟩

private theorem cell6_2_2 : band6_2_2.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (51/64) := by
  decide +kernel

def band6_2_3 : DescentRadiusBand := ⟨103/128, 391/1024, 322416/463567, 77457839/100000000⟩

private theorem cell6_2_3 : band6_2_3.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (205/256) := by
  decide +kernel

def band6_2_4 : DescentRadiusBand := ⟨211/256, 395/1024, 960096/1389461, 77047871/100000000⟩

private theorem cell6_2_4 : band6_2_4.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (103/128) := by
  decide +kernel

def band6_2_5 : DescentRadiusBand := ⟨1, 417/1024, 921808/1380925, 74926111/100000000⟩

private theorem cell6_2_5 : band6_2_5.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (211/256) := by
  decide +kernel

def step6_2 : ConditionalDescentStep :=
  ⟨2, 1351/1000, 138832971/125000000, bounds6_2, [band6_2_0, band6_2_1, band6_2_2, band6_2_3, band6_2_4, band6_2_5]⟩

theorem checked6_2 : step6_2.radialCheck 6 seeds6 (73/100) contour6_2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step6_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell6_2_0, cell6_2_1, cell6_2_2, cell6_2_3, cell6_2_4, cell6_2_5, by decide +kernel⟩

end EHP.Certificates.SmallMomentDescent
