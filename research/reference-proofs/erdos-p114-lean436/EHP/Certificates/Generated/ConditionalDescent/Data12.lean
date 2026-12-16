module

public import EHP.Certificates.ConditionalMomentChain

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def bounds12_7 : Array ℕ := #[100000000000000, 0, 138017908734930, 137680347729026, 144020617705037, 56205822117371]

def band12_7_0 : DescentRadiusBand := ⟨25/32, 0, 1, 49934171/100000000⟩

def band12_7_1 : DescentRadiusBand := ⟨51/64, 1/4, 131/192, 50003357/100000000⟩

def band12_7_2 : DescentRadiusBand := ⟨13/16, 1/4, 257/384, 25036367/50000000⟩

def band12_7_3 : DescentRadiusBand := ⟨53/64, 1/2, 31/48, 1566947/3125000⟩

def band12_7_4 : DescentRadiusBand := ⟨55/64, 1/2, 119/192, 25141013/50000000⟩

def band12_7_5 : DescentRadiusBand := ⟨57/64, 1/2, 109/192, 196963/390625⟩

def band12_7_6 : DescentRadiusBand := ⟨15/16, 1/2, 33/64, 50634761/100000000⟩

def band12_7_7 : DescentRadiusBand := ⟨31/32, 1/2, 7/16, 12694311/25000000⟩

def band12_7_8 : DescentRadiusBand := ⟨63/64, 3/4, 47/128, 50848787/100000000⟩

def band12_7_9 : DescentRadiusBand := ⟨1, 3/4, 79/256, 12730133/25000000⟩

def step12_7 : ConditionalDescentStep :=
  ⟨7, 15250895800219/100000000000000, 1008442061/1000000000, bounds12_7, [band12_7_0, band12_7_1, band12_7_2, band12_7_3, band12_7_4, band12_7_5, band12_7_6, band12_7_7, band12_7_8, band12_7_9]⟩

def bounds12_6 : Array ℕ := #[100000000000000, 0, 85534123752704, 62043124282879, 65513072094173, 27128749280522, 6887026773505]

def band12_6_0 : DescentRadiusBand := ⟨35/64, 0, 1, 50201371/100000000⟩

def band12_6_1 : DescentRadiusBand := ⟨9/16, 1/5, 215/256, 25156877/50000000⟩

def band12_6_2 : DescentRadiusBand := ⟨37/64, 1/5, 53/64, 50426641/100000000⟩

def band12_6_3 : DescentRadiusBand := ⟨19/32, 1/5, 209/256, 12635009/25000000⟩

def band12_6_4 : DescentRadiusBand := ⟨39/64, 1/5, 103/128, 25326971/50000000⟩

def band12_6_5 : DescentRadiusBand := ⟨5/8, 1/4, 19/24, 50768363/100000000⟩

def band12_6_6 : DescentRadiusBand := ⟨41/64, 1/4, 7/9, 25441651/50000000⟩

def band12_6_7 : DescentRadiusBand := ⟨43/64, 1/4, 55/72, 12778687/25000000⟩

def band12_6_8 : DescentRadiusBand := ⟨11/16, 1/4, 53/72, 25615631/50000000⟩

def band12_6_9 : DescentRadiusBand := ⟨45/64, 1/4, 13/18, 12837077/25000000⟩

def band12_6_10 : DescentRadiusBand := ⟨23/32, 1/4, 17/24, 51465891/100000000⟩

def band12_6_11 : DescentRadiusBand := ⟨47/64, 1/4, 25/36, 25792007/50000000⟩

def band12_6_12 : DescentRadiusBand := ⟨3/4, 1/4, 49/72, 1292567/2500000⟩

def band12_6_13 : DescentRadiusBand := ⟨49/64, 2/5, 2/3, 51821893/100000000⟩

def band12_6_14 : DescentRadiusBand := ⟨25/32, 2/5, 31/48, 51941657/100000000⟩

def band12_6_15 : DescentRadiusBand := ⟨51/64, 2/5, 5/8, 6507747/12500000⟩

def band12_6_16 : DescentRadiusBand := ⟨13/16, 2/5, 29/48, 26091427/50000000⟩

def band12_6_17 : DescentRadiusBand := ⟨53/64, 2/5, 7/12, 26152147/50000000⟩

def band12_6_18 : DescentRadiusBand := ⟨27/32, 2/5, 9/16, 52426301/100000000⟩

def band12_6_19 : DescentRadiusBand := ⟨55/64, 2/5, 13/24, 52548879/100000000⟩

def band12_6_20 : DescentRadiusBand := ⟨7/8, 2/5, 25/48, 52672031/100000000⟩

def band12_6_21 : DescentRadiusBand := ⟨57/64, 2/5, 1/2, 52795761/100000000⟩

def band12_6_22 : DescentRadiusBand := ⟨29/32, 1/2, 53/112, 26460037/50000000⟩

def band12_6_23 : DescentRadiusBand := ⟨59/64, 1/2, 25/56, 26522487/50000000⟩

def band12_6_24 : DescentRadiusBand := ⟨15/16, 1/2, 47/112, 10634093/20000000⟩

def band12_6_25 : DescentRadiusBand := ⟨61/64, 3/5, 25/64, 6662069/12500000⟩

def band12_6_26 : DescentRadiusBand := ⟨31/32, 3/5, 91/256, 53423237/100000000⟩

def band12_6_27 : DescentRadiusBand := ⟨63/64, 3/5, 41/128, 26775263/50000000⟩

def band12_6_28 : DescentRadiusBand := ⟨1, 3/4, 41/152, 6709803/12500000⟩

def step12_6 : ConditionalDescentStep :=
  ⟨6, 24489300576637/100000000000000, 505757547/500000000, bounds12_6, [band12_6_0, band12_6_1, band12_6_2, band12_6_3, band12_6_4, band12_6_5, band12_6_6, band12_6_7, band12_6_8, band12_6_9, band12_6_10, band12_6_11, band12_6_12, band12_6_13, band12_6_14, band12_6_15, band12_6_16, band12_6_17, band12_6_18, band12_6_19, band12_6_20, band12_6_21, band12_6_22, band12_6_23, band12_6_24, band12_6_25, band12_6_26, band12_6_27, band12_6_28]⟩

def bounds12_5 : Array ℕ := #[100000000000000, 0, 69381081175770, 44565251946389, 31788720665132, 15912455411846, 4346101979232, 751501221508]

def band12_5_0 : DescentRadiusBand := ⟨35/64, 0, 1, 5264781/10000000⟩

def band12_5_1 : DescentRadiusBand := ⟨9/16, 1/6, 523/640, 52853863/100000000⟩

def band12_5_2 : DescentRadiusBand := ⟨37/64, 1/6, 129/160, 1658173/3125000⟩

def band12_5_3 : DescentRadiusBand := ⟨19/32, 1/4, 127/160, 53270847/100000000⟩

def band12_5_4 : DescentRadiusBand := ⟨39/64, 1/4, 187/240, 6685227/12500000⟩

def band12_5_5 : DescentRadiusBand := ⟨5/8, 1/4, 367/480, 26847231/50000000⟩

def band12_5_6 : DescentRadiusBand := ⟨21/32, 1/4, 3/4, 54124869/100000000⟩

def band12_5_7 : DescentRadiusBand := ⟨11/16, 1/4, 173/240, 6820279/12500000⟩

def band12_5_8 : DescentRadiusBand := ⟨47/64, 1/4, 83/120, 55231691/100000000⟩

def band12_5_9 : DescentRadiusBand := ⟨3/4, 1/3, 247/384, 5545851/10000000⟩

def band12_5_10 : DescentRadiusBand := ⟨49/64, 1/3, 5/8, 69609/125000⟩

def band12_5_11 : DescentRadiusBand := ⟨51/64, 1/3, 233/384, 14037571/25000000⟩

def band12_5_12 : DescentRadiusBand := ⟨27/32, 1/3, 73/128, 28429767/50000000⟩

def band12_5_13 : DescentRadiusBand := ⟨57/64, 1/3, 33/64, 5758693/10000000⟩

def band12_5_14 : DescentRadiusBand := ⟨59/64, 1/2, 113/256, 58082289/100000000⟩

def band12_5_15 : DescentRadiusBand := ⟨15/16, 1/2, 99/256, 58333179/100000000⟩

def band12_5_16 : DescentRadiusBand := ⟨61/64, 1/2, 23/64, 11717249/20000000⟩

def band12_5_17 : DescentRadiusBand := ⟨31/32, 2/3, 53/160, 14710379/25000000⟩

def band12_5_18 : DescentRadiusBand := ⟨63/64, 2/3, 23/80, 29549511/50000000⟩

def band12_5_19 : DescentRadiusBand := ⟨1, 3/4, 85/352, 59358791/100000000⟩

def step12_5 : ConditionalDescentStep :=
  ⟨5, 2547306245041/6250000000000, 50832027/50000000, bounds12_5, [band12_5_0, band12_5_1, band12_5_2, band12_5_3, band12_5_4, band12_5_5, band12_5_6, band12_5_7, band12_5_8, band12_5_9, band12_5_10, band12_5_11, band12_5_12, band12_5_13, band12_5_14, band12_5_15, band12_5_16, band12_5_17, band12_5_18, band12_5_19]⟩

def bounds12_4 : Array ℕ := #[100000000000000, 0, 69381081175770, 44565251946389, 23608461012048, 10886187405563, 4346101979232, 751501221508, 150557233746]

def band12_4_0 : DescentRadiusBand := ⟨35/64, 0, 1, 58258807/100000000⟩

def band12_4_1 : DescentRadiusBand := ⟨9/16, 1/7, 77/96, 58710639/100000000⟩

def band12_4_2 : DescentRadiusBand := ⟨37/64, 1/4, 26/33, 29584767/50000000⟩

def band12_4_3 : DescentRadiusBand := ⟨19/32, 1/4, 17/22, 2981783/5000000⟩

def band12_4_4 : DescentRadiusBand := ⟨39/64, 1/4, 25/33, 15027297/25000000⟩

def band12_4_5 : DescentRadiusBand := ⟨5/8, 1/4, 49/66, 7573787/12500000⟩

def band12_4_6 : DescentRadiusBand := ⟨41/64, 1/4, 8/11, 61079167/100000000⟩

def band12_4_7 : DescentRadiusBand := ⟨21/32, 1/4, 47/66, 7696999/12500000⟩

def band12_4_8 : DescentRadiusBand := ⟨43/64, 1/4, 23/33, 12416193/20000000⟩

def band12_4_9 : DescentRadiusBand := ⟨11/16, 1/4, 15/22, 6259429/10000000⟩

def band12_4_10 : DescentRadiusBand := ⟨45/64, 2/7, 2/3, 31558087/50000000⟩

def band12_4_11 : DescentRadiusBand := ⟨23/32, 2/7, 13/20, 31823417/50000000⟩

def band12_4_12 : DescentRadiusBand := ⟨47/64, 2/7, 19/30, 16046623/25000000⟩

def band12_4_13 : DescentRadiusBand := ⟨3/4, 2/7, 37/60, 64735381/100000000⟩

def band12_4_14 : DescentRadiusBand := ⟨49/64, 2/7, 3/5, 65293737/100000000⟩

def band12_4_15 : DescentRadiusBand := ⟨25/32, 2/7, 7/12, 6586181/10000000⟩

def band12_4_16 : DescentRadiusBand := ⟨51/64, 2/7, 17/30, 33219927/50000000⟩

def band12_4_17 : DescentRadiusBand := ⟨13/16, 2/7, 11/20, 13405627/20000000⟩

def band12_4_18 : DescentRadiusBand := ⟨53/64, 3/7, 17/32, 33813463/50000000⟩

def band12_4_19 : DescentRadiusBand := ⟨27/32, 3/7, 65/128, 2132391/3125000⟩

def band12_4_20 : DescentRadiusBand := ⟨55/64, 3/7, 31/64, 17214297/25000000⟩

def band12_4_21 : DescentRadiusBand := ⟨7/8, 3/7, 59/128, 69489259/100000000⟩

def band12_4_22 : DescentRadiusBand := ⟨57/64, 3/7, 7/16, 70133041/100000000⟩

def band12_4_23 : DescentRadiusBand := ⟨29/32, 3/7, 53/128, 70788863/100000000⟩

def band12_4_24 : DescentRadiusBand := ⟨59/64, 1/2, 7/18, 71457067/100000000⟩

def band12_4_25 : DescentRadiusBand := ⟨15/16, 1/2, 13/36, 14427601/20000000⟩

def band12_4_26 : DescentRadiusBand := ⟨61/64, 4/7, 1/3, 72832047/100000000⟩

def band12_4_27 : DescentRadiusBand := ⟨31/32, 4/7, 3/10, 73539573/100000000⟩

def band12_4_28 : DescentRadiusBand := ⟨63/64, 4/7, 4/15, 3713049/5000000⟩

def band12_4_29 : DescentRadiusBand := ⟨1, 5/7, 7/32, 73519191/100000000⟩

def step12_4 : ConditionalDescentStep :=
  ⟨4, 36353574926109/50000000000000, 1026171387/1000000000, bounds12_4, [band12_4_0, band12_4_1, band12_4_2, band12_4_3, band12_4_4, band12_4_5, band12_4_6, band12_4_7, band12_4_8, band12_4_9, band12_4_10, band12_4_11, band12_4_12, band12_4_13, band12_4_14, band12_4_15, band12_4_16, band12_4_17, band12_4_18, band12_4_19, band12_4_20, band12_4_21, band12_4_22, band12_4_23, band12_4_24, band12_4_25, band12_4_26, band12_4_27, band12_4_28, band12_4_29]⟩

def bounds12_3 : Array ℕ := #[100000000000000, 0, 69381081175770, 44565251946389, 23608461012048, 10886187405563, 4346101979232, 751501221508, 150557233746, 243696076230]

def band12_3_0 : DescentRadiusBand := ⟨49/64, 0, 1, 54837931/50000000⟩

def band12_3_1 : DescentRadiusBand := ⟨1, 3/8, 145/256, 10963767/10000000⟩

def step12_3 : ConditionalDescentStep :=
  ⟨3, 147336590181147/100000000000000, 523596541/500000000, bounds12_3, [band12_3_0, band12_3_1]⟩

def bounds12_2 : Array ℕ := #[100000000000000, 0, 69381081175770, 44565251946389, 23608461012048, 10886187405563, 4346101979232, 751501221508, 150557233746, 243696076230, 9318119478820]

def band12_2_0 : DescentRadiusBand := ⟨27/64, 0, 1, 44704439/20000000⟩

def band12_2_1 : DescentRadiusBand := ⟨1, 1/9, 441/512, 112314631/50000000⟩

def step12_2 : ConditionalDescentStep :=
  ⟨2, 77905672144937/20000000000000, 138832971/125000000, bounds12_2, [band12_2_0, band12_2_1]⟩

def row12 : CollinearMomentRow :=
  ⟨91/200, 209046322933863/281474976710656, 716983/500000, 149035651215919/100000000000000, 100000000000000,
    #[0, 0, 9318119478820, 243696076230, 150557233746, 751501221508, 4346101979232, 10886187405563, 23608461012048, 44565251946389, 69381081175770, 0],
    #[0, 0, 182515967580725, 3545062268870, 1626595996165, 6029905473694, 25899028099943, 48179479249939, 77599105191285, 108789791202269, 125786948419863, 0],
    #[0, 0, 115635135292950, 100271816879376, 129813318603223, 128375922523864, 139807783990796, 142929344205957, 153454868058368, 160905452718752, 185376142800106, 220721330804264, 199551692957595, 234274344011651, 238292517061024, 259710695457900, 273237528423949, 292421469676680, 310187848142844, 330662605349384, 351705308236552, 375319188178017, 399739101171825, 424985100407985, 453453847915355],
    #[0, 0, 209644914033105, 244777030205106, 426685897076500, 568158976600890, 833134091991125, 1146838368738186, 1657901568494657, 2340701820534250, 3631001528414488, 5821221911321340, 7086348798794692]⟩

end EHP.Certificates.ConditionalDescent
