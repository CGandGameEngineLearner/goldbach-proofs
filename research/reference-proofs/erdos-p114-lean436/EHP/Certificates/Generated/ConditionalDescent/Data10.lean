module

public import EHP.Certificates.ConditionalMomentChain

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def bounds10_5 : Array ℕ := #[100000000000000, 0, 96160980652123, 78690047639844, 65496406332429, 20460436288638]

def band10_5_0 : DescentRadiusBand := ⟨97/128, 0, 1, 5049787/10000000⟩

def band10_5_1 : DescentRadiusBand := ⟨49/64, 1/4, 539/768, 12639409/25000000⟩

def band10_5_2 : DescentRadiusBand := ⟨99/128, 1/4, 89/128, 50617543/100000000⟩

def band10_5_3 : DescentRadiusBand := ⟨25/32, 1/4, 529/768, 50677593/100000000⟩

def band10_5_4 : DescentRadiusBand := ⟨101/128, 1/4, 131/192, 10147557/20000000⟩

def band10_5_5 : DescentRadiusBand := ⟨51/64, 1/4, 173/256, 50798121/100000000⟩

def band10_5_6 : DescentRadiusBand := ⟨103/128, 1/4, 257/384, 254293/500000⟩

def band10_5_7 : DescentRadiusBand := ⟨13/16, 1/2, 253/384, 6364903/12500000⟩

def band10_5_8 : DescentRadiusBand := ⟨105/128, 1/2, 31/48, 6372499/12500000⟩

def band10_5_9 : DescentRadiusBand := ⟨107/128, 1/2, 81/128, 12775491/25000000⟩

def band10_5_10 : DescentRadiusBand := ⟨27/32, 1/2, 233/384, 5116317/10000000⟩

def band10_5_11 : DescentRadiusBand := ⟨109/128, 1/2, 19/32, 25612261/50000000⟩

def band10_5_12 : DescentRadiusBand := ⟨111/128, 1/2, 223/384, 51347669/100000000⟩

def band10_5_13 : DescentRadiusBand := ⟨115/128, 1/2, 71/128, 51595747/100000000⟩

def band10_5_14 : DescentRadiusBand := ⟨15/16, 1/2, 193/384, 51909237/100000000⟩

def band10_5_15 : DescentRadiusBand := ⟨31/32, 1/2, 7/16, 10432557/20000000⟩

def band10_5_16 : DescentRadiusBand := ⟨127/128, 3/4, 47/128, 52354577/100000000⟩

def band10_5_17 : DescentRadiusBand := ⟨1, 3/4, 143/512, 26209411/50000000⟩

def step10_5 : ConditionalDescentStep :=
  ⟨5, 63/250, 50832027/50000000, bounds10_5, [band10_5_0, band10_5_1, band10_5_2, band10_5_3, band10_5_4, band10_5_5, band10_5_6, band10_5_7, band10_5_8, band10_5_9, band10_5_10, band10_5_11, band10_5_12, band10_5_13, band10_5_14, band10_5_15, band10_5_16, band10_5_17]⟩

def bounds10_4 : Array ℕ := #[100000000000000, 0, 69268240213437, 43922815527112, 31703012051199, 12960320865872, 2713192484494]

def band10_4_0 : DescentRadiusBand := ⟨69/128, 0, 1, 12944811/25000000⟩

def band10_4_1 : DescentRadiusBand := ⟨35/64, 1/5, 433/512, 1621713/3125000⟩

def band10_4_2 : DescentRadiusBand := ⟨71/128, 1/5, 215/256, 26005453/50000000⟩

def band10_4_3 : DescentRadiusBand := ⟨9/16, 1/5, 427/512, 13031879/25000000⟩

def band10_4_4 : DescentRadiusBand := ⟨73/128, 1/5, 53/64, 1044893/2000000⟩

def band10_4_5 : DescentRadiusBand := ⟨37/64, 1/5, 421/512, 6545289/12500000⟩

def band10_4_6 : DescentRadiusBand := ⟨75/128, 1/5, 209/256, 10496101/20000000⟩

def band10_4_7 : DescentRadiusBand := ⟨19/32, 1/5, 415/512, 52599233/100000000⟩

def band10_4_8 : DescentRadiusBand := ⟨77/128, 1/5, 103/128, 52718499/100000000⟩

def band10_4_9 : DescentRadiusBand := ⟨39/64, 1/4, 115/144, 13209577/25000000⟩

def band10_4_10 : DescentRadiusBand := ⟨79/128, 1/4, 19/24, 26479331/50000000⟩

def band10_4_11 : DescentRadiusBand := ⟨5/8, 1/4, 113/144, 10615913/20000000⟩

def band10_4_12 : DescentRadiusBand := ⟨81/128, 1/4, 7/9, 26600511/50000000⟩

def band10_4_13 : DescentRadiusBand := ⟨41/64, 1/4, 37/48, 13330759/25000000⟩

def band10_4_14 : DescentRadiusBand := ⟨83/128, 1/4, 55/72, 53445611/100000000⟩

def band10_4_15 : DescentRadiusBand := ⟨21/32, 1/4, 109/144, 53568751/100000000⟩

def band10_4_16 : DescentRadiusBand := ⟨85/128, 1/4, 3/4, 2684623/5000000⟩

def band10_4_17 : DescentRadiusBand := ⟨43/64, 1/4, 107/144, 53816741/100000000⟩

def band10_4_18 : DescentRadiusBand := ⟨87/128, 1/4, 53/72, 53941599/100000000⟩

def band10_4_19 : DescentRadiusBand := ⟨11/16, 1/4, 35/48, 27033519/50000000⟩

def band10_4_20 : DescentRadiusBand := ⟨89/128, 1/4, 13/18, 54193061/100000000⟩

def band10_4_21 : DescentRadiusBand := ⟨45/64, 1/4, 103/144, 54319673/100000000⟩

def band10_4_22 : DescentRadiusBand := ⟨91/128, 1/4, 17/24, 54446879/100000000⟩

def band10_4_23 : DescentRadiusBand := ⟨23/32, 1/4, 101/144, 54574681/100000000⟩

def band10_4_24 : DescentRadiusBand := ⟨93/128, 1/4, 25/36, 10940617/20000000⟩

def band10_4_25 : DescentRadiusBand := ⟨47/64, 1/4, 11/16, 27416047/50000000⟩

def band10_4_26 : DescentRadiusBand := ⟨95/128, 1/4, 49/72, 27480857/50000000⟩

def band10_4_27 : DescentRadiusBand := ⟨3/4, 1/4, 97/144, 55091947/100000000⟩

def band10_4_28 : DescentRadiusBand := ⟨97/128, 2/5, 2/3, 138057/250000⟩

def band10_4_29 : DescentRadiusBand := ⟨99/128, 2/5, 21/32, 27743189/50000000⟩

def band10_4_30 : DescentRadiusBand := ⟨51/64, 2/5, 61/96, 27943249/50000000⟩

def band10_4_31 : DescentRadiusBand := ⟨53/64, 2/5, 29/48, 28214527/50000000⟩

def band10_4_32 : DescentRadiusBand := ⟨55/64, 2/5, 9/16, 56982247/100000000⟩

def band10_4_33 : DescentRadiusBand := ⟨111/128, 2/5, 25/48, 11424449/20000000⟩

def band10_4_34 : DescentRadiusBand := ⟨7/8, 2/5, 49/96, 14315733/25000000⟩

def band10_4_35 : DescentRadiusBand := ⟨113/128, 2/5, 1/2, 57404313/100000000⟩

def band10_4_36 : DescentRadiusBand := ⟨115/128, 1/2, 109/224, 28844591/50000000⟩

def band10_4_37 : DescentRadiusBand := ⟨117/128, 1/2, 103/224, 57976891/100000000⟩

def band10_4_38 : DescentRadiusBand := ⟨119/128, 1/2, 97/224, 11653497/20000000⟩

def band10_4_39 : DescentRadiusBand := ⟨15/16, 1/2, 13/32, 58413877/100000000⟩

def band10_4_40 : DescentRadiusBand := ⟨121/128, 3/5, 25/64, 29280503/50000000⟩

def band10_4_41 : DescentRadiusBand := ⟨61/64, 3/5, 191/512, 58708879/100000000⟩

def band10_4_42 : DescentRadiusBand := ⟨123/128, 3/5, 91/256, 23543/40000⟩

def band10_4_43 : DescentRadiusBand := ⟨31/32, 3/5, 173/512, 94411/160000⟩

def band10_4_44 : DescentRadiusBand := ⟨125/128, 3/5, 41/128, 59157011/100000000⟩

def band10_4_45 : DescentRadiusBand := ⟨63/64, 3/4, 91/304, 59307913/100000000⟩

def band10_4_46 : DescentRadiusBand := ⟨127/128, 3/4, 41/152, 29729793/50000000⟩

def band10_4_47 : DescentRadiusBand := ⟨1, 4/5, 19/80, 59612037/100000000⟩

def step10_4 : ConditionalDescentStep :=
  ⟨4, 463/1000, 1026171387/1000000000, bounds10_4, [band10_4_0, band10_4_1, band10_4_2, band10_4_3, band10_4_4, band10_4_5, band10_4_6, band10_4_7, band10_4_8, band10_4_9, band10_4_10, band10_4_11, band10_4_12, band10_4_13, band10_4_14, band10_4_15, band10_4_16, band10_4_17, band10_4_18, band10_4_19, band10_4_20, band10_4_21, band10_4_22, band10_4_23, band10_4_24, band10_4_25, band10_4_26, band10_4_27, band10_4_28, band10_4_29, band10_4_30, band10_4_31, band10_4_32, band10_4_33, band10_4_34, band10_4_35, band10_4_36, band10_4_37, band10_4_38, band10_4_39, band10_4_40, band10_4_41, band10_4_42, band10_4_43, band10_4_44, band10_4_45, band10_4_46, band10_4_47]⟩

def bounds10_3 : Array ℕ := #[100000000000000, 0, 69268240213437, 43922815527112, 31703012051199, 12960320865872, 2713192484494, 1156762778291]

def band10_3_0 : DescentRadiusBand := ⟨117/128, 0, 1, 40214479/50000000⟩

def band10_3_1 : DescentRadiusBand := ⟨59/64, 1/2, 205/512, 81002697/100000000⟩

def band10_3_2 : DescentRadiusBand := ⟨119/128, 1/2, 99/256, 2039617/2500000⟩

def band10_3_3 : DescentRadiusBand := ⟨121/128, 1/2, 191/512, 82774101/100000000⟩

def band10_3_4 : DescentRadiusBand := ⟨1, 1/2, 177/512, 41040039/50000000⟩

def step10_3 : ConditionalDescentStep :=
  ⟨3, 237/250, 523596541/500000000, bounds10_3, [band10_3_0, band10_3_1, band10_3_2, band10_3_3, band10_3_4]⟩

def bounds10_2 : Array ℕ := #[100000000000000, 0, 69268240213437, 43922815527112, 31703012051199, 12960320865872, 2713192484494, 1156762778291, 6680230191118]

def band10_2_0 : DescentRadiusBand := ⟨19/32, 0, 1, 149458759/100000000⟩

def band10_2_1 : DescentRadiusBand := ⟨1, 1/4, 25/33, 7673531/5000000⟩

def step10_2 : ConditionalDescentStep :=
  ⟨2, 617/250, 138832971/125000000, bounds10_2, [band10_2_0, band10_2_1]⟩

def row10 : CollinearMomentRow :=
  ⟨6377/10000, 103654795246787/140737488355328, 288457/200000, 29478390327779/20000000000000, 100000000000000,
    #[0, 0, 6680230191118, 1156762778291, 2713192484494, 12960320865872, 31703012051199, 43922815527112, 69268240213437, 0],
    #[0, 0, 77153318895380, 9839818606919, 16998202319348, 59802280308815, 107741276884161, 109938894530379, 127695311122011, 0],
    #[0, 0, 110829184341500, 92237912606936, 137502769431889, 117589573994590, 132149416408055, 134594773013977, 153407964724898, 205272473839445, 162443175005933, 205136789734744, 200594531430692, 224866988328174, 229827800555716, 248816724983009, 261053598052078, 279631562216251, 297601478646413, 313679074747652, 335707149401441],
    #[0, 0, 204312497795218, 230871678513796, 467297048298591, 542588778333106, 827918597491877, 1144909031265301, 1771785295549875, 3218950507126335, 3458640721258644]⟩

end EHP.Certificates.ConditionalDescent
