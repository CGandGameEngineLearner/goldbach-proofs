module

public import EHP.Certificates.RadialDescentCheck

@[expose] public section
namespace EHP.Certificates.SmallUnseededDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def seeds6 : Array ℕ := #[100000000000000, 0]


def bounds6_3 : Array ℕ := #[100000000000000, 0, 121865346466673, 107205506158526]

def contour6_3 : RadialSamplingRow := ⟨37/25, 57073/125000, 10107/8000, 413707/1000000⟩

def band6_3_0 : DescentRadiusBand := ⟨57/64, 0, 1, 12082071/25000000⟩

private theorem cell6_3_0 : band6_3_0.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (0) := by
  decide +kernel

def band6_3_1 : DescentRadiusBand := ⟨229/256, 515/1024, 347128/522743, 12096179/25000000⟩

private theorem cell6_3_1 : band6_3_1.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (57/64) := by
  decide +kernel

def band6_3_2 : DescentRadiusBand := ⟨115/128, 261/512, 85397/129767, 151379/312500⟩

private theorem cell6_3_2 : band6_3_2.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (229/256) := by
  decide +kernel

def band6_3_3 : DescentRadiusBand := ⟨231/256, 529/1024, 111988/171765, 6062247/12500000⟩

private theorem cell6_3_3 : band6_3_3.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (115/128) := by
  decide +kernel

def band6_3_4 : DescentRadiusBand := ⟨29/32, 67/128, 20641/31964, 9710961/20000000⟩

private theorem cell6_3_4 : band6_3_4.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (231/256) := by
  decide +kernel

def band6_3_5 : DescentRadiusBand := ⟨233/256, 17/32, 211/330, 48611767/100000000⟩

private theorem cell6_3_5 : band6_3_5.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (29/32) := by
  decide +kernel

def band6_3_6 : DescentRadiusBand := ⟨117/128, 551/1024, 318214/502799, 48668863/100000000⟩

private theorem cell6_3_6 : band6_3_6.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (233/256) := by
  decide +kernel

def band6_3_7 : DescentRadiusBand := ⟨235/256, 559/1024, 34652/55335, 24363047/50000000⟩

private theorem cell6_3_7 : band6_3_7.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (117/128) := by
  decide +kernel

def band6_3_8 : DescentRadiusBand := ⟨59/64, 71/128, 1271/2052, 48783459/100000000⟩

private theorem cell6_3_8 : band6_3_8.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (235/256) := by
  decide +kernel

def band6_3_9 : DescentRadiusBand := ⟨237/256, 9/16, 583/952, 48840959/100000000⟩

private theorem cell6_3_9 : band6_3_9.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (59/64) := by
  decide +kernel

def band6_3_10 : DescentRadiusBand := ⟨119/128, 585/1024, 291458/481583, 9779719/20000000⟩

private theorem cell6_3_10 : band6_3_10.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (237/256) := by
  decide +kernel

def band6_3_11 : DescentRadiusBand := ⟨239/256, 297/512, 10154/16985, 48956367/100000000⟩

private theorem cell6_3_11 : band6_3_11.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (119/128) := by
  decide +kernel

def band6_3_12 : DescentRadiusBand := ⟨15/16, 603/1024, 277058/469415, 12253569/25000000⟩

private theorem cell6_3_12 : band6_3_12.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (239/256) := by
  decide +kernel

def band6_3_13 : DescentRadiusBand := ⟨121/128, 613/1024, 5984/10275, 24565253/50000000⟩

private theorem cell6_3_13 : band6_3_13.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (15/16) := by
  decide +kernel

def band6_3_14 : DescentRadiusBand := ⟨61/64, 317/512, 7026/12415, 6155911/12500000⟩

private theorem cell6_3_14 : band6_3_14.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (121/128) := by
  decide +kernel

def band6_3_15 : DescentRadiusBand := ⟨123/128, 657/1024, 235208/429023, 49364627/100000000⟩

private theorem cell6_3_15 : band6_3_15.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (61/64) := by
  decide +kernel

def band6_3_16 : DescentRadiusBand := ⟨31/32, 683/1024, 215572/407495, 49482527/100000000⟩

private theorem cell6_3_16 : band6_3_16.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (123/128) := by
  decide +kernel

def band6_3_17 : DescentRadiusBand := ⟨125/128, 713/1024, 193456/380975, 4960099/10000000⟩

private theorem cell6_3_17 : band6_3_17.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (31/32) := by
  decide +kernel

def band6_3_18 : DescentRadiusBand := ⟨251/256, 187/256, 701/1449, 9932087/20000000⟩

private theorem cell6_3_18 : band6_3_18.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (125/128) := by
  decide +kernel

def band6_3_19 : DescentRadiusBand := ⟨63/64, 3/4, 301/640, 49720023/100000000⟩

private theorem cell6_3_19 : band6_3_19.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (251/256) := by
  decide +kernel

def band6_3_20 : DescentRadiusBand := ⟨253/256, 99/128, 2153/4727, 24889877/50000000⟩

private theorem cell6_3_20 : band6_3_20.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (63/64) := by
  decide +kernel

def band6_3_21 : DescentRadiusBand := ⟨127/128, 819/1024, 10882/24805, 12459907/25000000⟩

private theorem cell6_3_21 : band6_3_21.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (253/256) := by
  decide +kernel

def band6_3_22 : DescentRadiusBand := ⟨1, 853/1024, 32596/77805, 4995981/10000000⟩

private theorem cell6_3_22 : band6_3_22.valid 6 3 seeds6 bounds6_3 (73/100) (451/1000) (523596541/500000000) (127/128) := by
  decide +kernel

def step6_3 : ConditionalDescentStep :=
  ⟨3, 451/1000, 523596541/500000000, bounds6_3, [band6_3_0, band6_3_1, band6_3_2, band6_3_3, band6_3_4, band6_3_5, band6_3_6, band6_3_7, band6_3_8, band6_3_9, band6_3_10, band6_3_11, band6_3_12, band6_3_13, band6_3_14, band6_3_15, band6_3_16, band6_3_17, band6_3_18, band6_3_19, band6_3_20, band6_3_21, band6_3_22]⟩

theorem checked6_3 : step6_3.radialCheck 6 seeds6 (73/100) contour6_3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step6_3, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell6_3_0, cell6_3_1, cell6_3_2, cell6_3_3, cell6_3_4, cell6_3_5, cell6_3_6, cell6_3_7, cell6_3_8, cell6_3_9, cell6_3_10, cell6_3_11, cell6_3_12, cell6_3_13, cell6_3_14, cell6_3_15, cell6_3_16, cell6_3_17, cell6_3_18, cell6_3_19, cell6_3_20, cell6_3_21, cell6_3_22, by decide +kernel⟩

def bounds6_2 : Array ℕ := #[100000000000000, 0, 121865346466673, 107205506158526, 117275727812703]

def contour6_2 : RadialSamplingRow := ⟨71/50, 495983/1000000, 1326259/1000000, 419319/1000000⟩

def band6_2_0 : DescentRadiusBand := ⟨233/256, 0, 1, 45713517/50000000⟩

private theorem cell6_2_0 : band6_2_0.valid 6 4 bounds6_3 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (0) := by
  decide +kernel

def band6_2_1 : DescentRadiusBand := ⟨239/256, 543/1024, 692368/1276093, 47601233/50000000⟩

private theorem cell6_2_1 : band6_2_1.valid 6 4 bounds6_3 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (233/256) := by
  decide +kernel

def band6_2_2 : DescentRadiusBand := ⟨15/16, 593/1024, 602640/1208093, 95862229/100000000⟩

private theorem cell6_2_2 : band6_2_2.valid 6 4 bounds6_3 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (239/256) := by
  decide +kernel

def band6_2_3 : DescentRadiusBand := ⟨241/256, 301/512, 29312/59713, 96531201/100000000⟩

private theorem cell6_2_3 : band6_2_3.valid 6 4 bounds6_3 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (15/16) := by
  decide +kernel

def band6_2_4 : DescentRadiusBand := ⟨123/128, 153/256, 35548/73645, 24038611/25000000⟩

private theorem cell6_2_4 : band6_2_4.valid 6 4 bounds6_3 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (241/256) := by
  decide +kernel

def band6_2_5 : DescentRadiusBand := ⟨1, 671/1024, 468832/1072061, 46884217/50000000⟩

private theorem cell6_2_5 : band6_2_5.valid 6 4 bounds6_3 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (123/128) := by
  decide +kernel

def step6_2 : ConditionalDescentStep :=
  ⟨2, 1351/1000, 138832971/125000000, bounds6_2, [band6_2_0, band6_2_1, band6_2_2, band6_2_3, band6_2_4, band6_2_5]⟩

theorem checked6_2 : step6_2.radialCheck 6 bounds6_3 (73/100) contour6_2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step6_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell6_2_0, cell6_2_1, cell6_2_2, cell6_2_3, cell6_2_4, cell6_2_5, by decide +kernel⟩

end EHP.Certificates.SmallUnseededDescent
