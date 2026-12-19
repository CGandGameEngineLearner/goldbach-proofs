module

public import EHP.Certificates.ConditionalMomentChain

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def bounds9_4 : Array ℕ := #[100000000000000, 0, 81955415150131, 60691977153408, 37398221474470, 8331237626345]

def band9_4_0 : DescentRadiusBand := ⟨153/256, 0, 1, 50035627/100000000⟩

def band9_4_1 : DescentRadiusBand := ⟨157/256, 1/4, 1283/1536, 12555969/25000000⟩

def band9_4_2 : DescentRadiusBand := ⟨5/8, 1/4, 421/512, 25182997/50000000⟩

def band9_4_3 : DescentRadiusBand := ⟨163/256, 1/4, 13/16, 1262723/2500000⟩

def band9_4_4 : DescentRadiusBand := ⟨165/256, 1/4, 411/512, 10120931/20000000⟩

def band9_4_5 : DescentRadiusBand := ⟨167/256, 1/4, 1223/1536, 50700753/100000000⟩

def band9_4_6 : DescentRadiusBand := ⟨169/256, 1/4, 1213/1536, 25398609/50000000⟩

def band9_4_7 : DescentRadiusBand := ⟨171/256, 1/4, 401/512, 1017881/2000000⟩

def band9_4_8 : DescentRadiusBand := ⟨173/256, 1/4, 1193/1536, 12747813/25000000⟩

def band9_4_9 : DescentRadiusBand := ⟨87/128, 1/4, 1183/1536, 6379999/12500000⟩

def band9_4_10 : DescentRadiusBand := ⟨175/256, 1/4, 589/768, 25544413/50000000⟩

def band9_4_11 : DescentRadiusBand := ⟨11/16, 1/4, 391/512, 51137753/100000000⟩

def band9_4_12 : DescentRadiusBand := ⟨177/256, 1/4, 73/96, 25593387/50000000⟩

def band9_4_13 : DescentRadiusBand := ⟨89/128, 1/4, 1163/1536, 51235889/100000000⟩

def band9_4_14 : DescentRadiusBand := ⟨179/256, 1/4, 193/256, 25642549/50000000⟩

def band9_4_15 : DescentRadiusBand := ⟨45/64, 1/4, 1153/1536, 25667201/50000000⟩

def band9_4_16 : DescentRadiusBand := ⟨181/256, 1/4, 287/384, 51383801/100000000⟩

def band9_4_17 : DescentRadiusBand := ⟨91/128, 1/4, 381/512, 10286659/20000000⟩

def band9_4_18 : DescentRadiusBand := ⟨183/256, 1/4, 569/768, 12870721/25000000⟩

def band9_4_19 : DescentRadiusBand := ⟨23/32, 1/4, 1133/1536, 5153257/10000000⟩

def band9_4_20 : DescentRadiusBand := ⟨185/256, 1/4, 47/64, 51582351/100000000⟩

def band9_4_21 : DescentRadiusBand := ⟨93/128, 1/4, 1123/1536, 12908057/25000000⟩

def band9_4_22 : DescentRadiusBand := ⟨187/256, 1/4, 559/768, 25841101/50000000⟩

def band9_4_23 : DescentRadiusBand := ⟨47/64, 1/4, 371/512, 51732273/100000000⟩

def band9_4_24 : DescentRadiusBand := ⟨189/256, 1/4, 277/384, 51782441/100000000⟩

def band9_4_25 : DescentRadiusBand := ⟨95/128, 1/4, 1103/1536, 25916353/50000000⟩

def band9_4_26 : DescentRadiusBand := ⟨191/256, 1/4, 183/256, 51883069/100000000⟩

def band9_4_27 : DescentRadiusBand := ⟨3/4, 1/4, 1093/1536, 5193353/10000000⟩

def band9_4_28 : DescentRadiusBand := ⟨193/256, 1/4, 17/24, 5198409/10000000⟩

def band9_4_29 : DescentRadiusBand := ⟨97/128, 1/4, 361/512, 52034747/100000000⟩

def band9_4_30 : DescentRadiusBand := ⟨195/256, 1/4, 539/768, 203459/390625⟩

def band9_4_31 : DescentRadiusBand := ⟨49/64, 1/4, 1073/1536, 1303409/2500000⟩

def band9_4_32 : DescentRadiusBand := ⟨197/256, 1/4, 89/128, 10437463/20000000⟩

def band9_4_33 : DescentRadiusBand := ⟨99/128, 1/4, 1063/1536, 5223837/10000000⟩

def band9_4_34 : DescentRadiusBand := ⟨199/256, 1/4, 529/768, 2091581/4000000⟩

def band9_4_35 : DescentRadiusBand := ⟨25/32, 1/4, 351/512, 2617039/5000000⟩

def band9_4_36 : DescentRadiusBand := ⟨201/256, 1/4, 131/192, 10478427/20000000⟩

def band9_4_37 : DescentRadiusBand := ⟨101/128, 1/4, 1043/1536, 6555449/12500000⟩

def band9_4_38 : DescentRadiusBand := ⟨203/256, 1/4, 173/256, 1049903/2000000⟩

def band9_4_39 : DescentRadiusBand := ⟨51/64, 1/4, 1033/1536, 52546809/100000000⟩

def band9_4_40 : DescentRadiusBand := ⟨205/256, 1/4, 257/384, 5259857/10000000⟩

def band9_4_41 : DescentRadiusBand := ⟨103/128, 1/2, 511/768, 52650433/100000000⟩

def band9_4_42 : DescentRadiusBand := ⟨207/256, 1/2, 253/384, 26351199/50000000⟩

def band9_4_43 : DescentRadiusBand := ⟨13/16, 1/2, 167/256, 52754467/100000000⟩

def band9_4_44 : DescentRadiusBand := ⟨209/256, 1/2, 31/48, 26403319/50000000⟩

def band9_4_45 : DescentRadiusBand := ⟨105/128, 1/2, 491/768, 1651841/3125000⟩

def band9_4_46 : DescentRadiusBand := ⟨211/256, 1/2, 81/128, 5291129/10000000⟩

def band9_4_47 : DescentRadiusBand := ⟨53/64, 1/2, 481/768, 13240943/25000000⟩

def band9_4_48 : DescentRadiusBand := ⟨213/256, 1/2, 119/192, 26508179/50000000⟩

def band9_4_49 : DescentRadiusBand := ⟨107/128, 1/2, 157/256, 53069049/100000000⟩

def band9_4_50 : DescentRadiusBand := ⟨215/256, 1/2, 233/384, 13280461/25000000⟩

def band9_4_51 : DescentRadiusBand := ⟨27/32, 1/2, 461/768, 10634949/20000000⟩

def band9_4_52 : DescentRadiusBand := ⟨217/256, 1/2, 19/32, 53227751/100000000⟩

def band9_4_53 : DescentRadiusBand := ⟨109/128, 1/2, 451/768, 53280863/100000000⟩

def band9_4_54 : DescentRadiusBand := ⟨219/256, 1/2, 223/384, 53334081/100000000⟩

def band9_4_55 : DescentRadiusBand := ⟨55/64, 1/2, 147/256, 10677481/20000000⟩

def band9_4_56 : DescentRadiusBand := ⟨221/256, 1/2, 109/192, 13360209/25000000⟩

def band9_4_57 : DescentRadiusBand := ⟨111/128, 1/2, 431/768, 85591/160000⟩

def band9_4_58 : DescentRadiusBand := ⟨223/256, 1/2, 71/128, 2677401/5000000⟩

def band9_4_59 : DescentRadiusBand := ⟨7/8, 1/2, 421/768, 53601773/100000000⟩

def band9_4_60 : DescentRadiusBand := ⟨225/256, 1/2, 13/24, 10731127/20000000⟩

def band9_4_61 : DescentRadiusBand := ⟨113/128, 1/2, 137/256, 13427401/25000000⟩

def band9_4_62 : DescentRadiusBand := ⟨227/256, 1/2, 203/384, 53763683/100000000⟩

def band9_4_63 : DescentRadiusBand := ⟨57/64, 1/2, 401/768, 5381787/10000000⟩

def band9_4_64 : DescentRadiusBand := ⟨229/256, 1/2, 33/64, 53872167/100000000⟩

def band9_4_65 : DescentRadiusBand := ⟨115/128, 1/2, 391/768, 53926573/100000000⟩

def band9_4_66 : DescentRadiusBand := ⟨231/256, 1/2, 193/384, 53981089/100000000⟩

def band9_4_67 : DescentRadiusBand := ⟨29/32, 1/2, 127/256, 13508929/25000000⟩

def band9_4_68 : DescentRadiusBand := ⟨233/256, 1/2, 47/96, 54090453/100000000⟩

def band9_4_69 : DescentRadiusBand := ⟨235/256, 1/2, 371/768, 27100131/50000000⟩

def band9_4_70 : DescentRadiusBand := ⟨119/128, 1/2, 361/768, 13591453/25000000⟩

def band9_4_71 : DescentRadiusBand := ⟨61/64, 1/2, 173/384, 27349983/50000000⟩

def band9_4_72 : DescentRadiusBand := ⟨249/256, 1/2, 79/192, 27490791/50000000⟩

def band9_4_73 : DescentRadiusBand := ⟨1, 3/4, 361/1024, 221523/400000⟩

def step9_4 : ConditionalDescentStep :=
  ⟨4, 39313/100000, 1026171387/1000000000, bounds9_4, [band9_4_0, band9_4_1, band9_4_2, band9_4_3, band9_4_4, band9_4_5, band9_4_6, band9_4_7, band9_4_8, band9_4_9, band9_4_10, band9_4_11, band9_4_12, band9_4_13, band9_4_14, band9_4_15, band9_4_16, band9_4_17, band9_4_18, band9_4_19, band9_4_20, band9_4_21, band9_4_22, band9_4_23, band9_4_24, band9_4_25, band9_4_26, band9_4_27, band9_4_28, band9_4_29, band9_4_30, band9_4_31, band9_4_32, band9_4_33, band9_4_34, band9_4_35, band9_4_36, band9_4_37, band9_4_38, band9_4_39, band9_4_40, band9_4_41, band9_4_42, band9_4_43, band9_4_44, band9_4_45, band9_4_46, band9_4_47, band9_4_48, band9_4_49, band9_4_50, band9_4_51, band9_4_52, band9_4_53, band9_4_54, band9_4_55, band9_4_56, band9_4_57, band9_4_58, band9_4_59, band9_4_60, band9_4_61, band9_4_62, band9_4_63, band9_4_64, band9_4_65, band9_4_66, band9_4_67, band9_4_68, band9_4_69, band9_4_70, band9_4_71, band9_4_72, band9_4_73]⟩

def bounds9_3 : Array ℕ := #[100000000000000, 0, 81955415150131, 60691977153408, 32579292625819, 8331237626345, 1916130442077]

def band9_3_0 : DescentRadiusBand := ⟨41/64, 0, 1, 29660007/50000000⟩

def band9_3_1 : DescentRadiusBand := ⟨43/64, 1/4, 55/72, 1889071/3125000⟩

def band9_3_2 : DescentRadiusBand := ⟨89/128, 1/4, 53/72, 30663321/50000000⟩

def band9_3_3 : DescentRadiusBand := ⟨91/128, 1/4, 103/144, 30962571/50000000⟩

def band9_3_4 : DescentRadiusBand := ⟨185/256, 1/4, 101/144, 3119087/5000000⟩

def band9_3_5 : DescentRadiusBand := ⟨187/256, 1/4, 199/288, 31344949/50000000⟩

def band9_3_6 : DescentRadiusBand := ⟨189/256, 1/4, 197/288, 15750279/25000000⟩

def band9_3_7 : DescentRadiusBand := ⟨95/128, 1/4, 65/96, 63157887/100000000⟩

def band9_3_8 : DescentRadiusBand := ⟨191/256, 1/4, 97/144, 63315439/100000000⟩

def band9_3_9 : DescentRadiusBand := ⟨3/4, 1/4, 193/288, 3173689/5000000⟩

def band9_3_10 : DescentRadiusBand := ⟨193/256, 2/5, 2/3, 31816457/50000000⟩

def band9_3_11 : DescentRadiusBand := ⟨97/128, 2/5, 127/192, 63792849/100000000⟩

def band9_3_12 : DescentRadiusBand := ⟨195/256, 2/5, 21/32, 63953589/100000000⟩

def band9_3_13 : DescentRadiusBand := ⟨49/64, 2/5, 125/192, 32057571/50000000⟩

def band9_3_14 : DescentRadiusBand := ⟨197/256, 2/5, 31/48, 64277513/100000000⟩

def band9_3_15 : DescentRadiusBand := ⟨99/128, 2/5, 41/64, 16110177/25000000⟩

def band9_3_16 : DescentRadiusBand := ⟨199/256, 2/5, 61/96, 32302367/50000000⟩

def band9_3_17 : DescentRadiusBand := ⟨25/32, 2/5, 121/192, 32384799/50000000⟩

def band9_3_18 : DescentRadiusBand := ⟨201/256, 2/5, 5/8, 12987061/20000000⟩

def band9_3_19 : DescentRadiusBand := ⟨101/128, 2/5, 119/192, 32550931/50000000⟩

def band9_3_20 : DescentRadiusBand := ⟨203/256, 2/5, 59/96, 2610771/4000000⟩

def band9_3_21 : DescentRadiusBand := ⟨51/64, 2/5, 39/64, 4089847/6250000⟩

def band9_3_22 : DescentRadiusBand := ⟨205/256, 2/5, 29/48, 65606699/100000000⟩

def band9_3_23 : DescentRadiusBand := ⟨103/128, 2/5, 115/192, 32888361/50000000⟩

def band9_3_24 : DescentRadiusBand := ⟨207/256, 2/5, 19/32, 65947629/100000000⟩

def band9_3_25 : DescentRadiusBand := ⟨13/16, 2/5, 113/192, 66119427/100000000⟩

def band9_3_26 : DescentRadiusBand := ⟨209/256, 2/5, 7/12, 66292121/100000000⟩

def band9_3_27 : DescentRadiusBand := ⟨105/128, 2/5, 37/64, 66465721/100000000⟩

def band9_3_28 : DescentRadiusBand := ⟨211/256, 2/5, 55/96, 8330029/12500000⟩

def band9_3_29 : DescentRadiusBand := ⟨53/64, 2/5, 109/192, 66815661/100000000⟩

def band9_3_30 : DescentRadiusBand := ⟨213/256, 2/5, 9/16, 66992017/100000000⟩

def band9_3_31 : DescentRadiusBand := ⟨107/128, 2/5, 107/192, 33584653/50000000⟩

def band9_3_32 : DescentRadiusBand := ⟨215/256, 2/5, 53/96, 4209221/6250000⟩

def band9_3_33 : DescentRadiusBand := ⟨27/32, 2/5, 35/64, 13505343/20000000⟩

def band9_3_34 : DescentRadiusBand := ⟨217/256, 2/5, 13/24, 67706849/100000000⟩

def band9_3_35 : DescentRadiusBand := ⟨109/128, 2/5, 103/192, 67887947/100000000⟩

def band9_3_36 : DescentRadiusBand := ⟨219/256, 2/5, 17/32, 68070017/100000000⟩

def band9_3_37 : DescentRadiusBand := ⟨55/64, 2/5, 101/192, 13650613/20000000⟩

def band9_3_38 : DescentRadiusBand := ⟨221/256, 2/5, 25/48, 68437101/100000000⟩

def band9_3_39 : DescentRadiusBand := ⟨111/128, 2/5, 33/64, 17155533/25000000⟩

def band9_3_40 : DescentRadiusBand := ⟨223/256, 2/5, 49/96, 34404083/50000000⟩

def band9_3_41 : DescentRadiusBand := ⟨7/8, 2/5, 97/192, 17248803/25000000⟩

def band9_3_42 : DescentRadiusBand := ⟨225/256, 2/5, 1/2, 69183277/100000000⟩

def band9_3_43 : DescentRadiusBand := ⟨113/128, 1/2, 221/448, 6937237/10000000⟩

def band9_3_44 : DescentRadiusBand := ⟨227/256, 1/2, 109/224, 1113/1600⟩

def band9_3_45 : DescentRadiusBand := ⟨229/256, 1/2, 215/448, 69945903/100000000⟩

def band9_3_46 : DescentRadiusBand := ⟨231/256, 1/2, 209/448, 17583389/25000000⟩

def band9_3_47 : DescentRadiusBand := ⟨233/256, 1/2, 29/64, 7072553/10000000⟩

def band9_3_48 : DescentRadiusBand := ⟨235/256, 1/2, 197/448, 35560949/50000000⟩

def band9_3_49 : DescentRadiusBand := ⟨119/128, 1/2, 191/448, 1434497/2000000⟩

def band9_3_50 : DescentRadiusBand := ⟨241/256, 1/2, 13/32, 1130283/1562500⟩

def band9_3_51 : DescentRadiusBand := ⟨245/256, 3/5, 391/1024, 73172297/100000000⟩

def band9_3_52 : DescentRadiusBand := ⟨31/32, 3/5, 355/1024, 73810671/100000000⟩

def band9_3_53 : DescentRadiusBand := ⟨125/128, 3/5, 41/128, 74242479/100000000⟩

def band9_3_54 : DescentRadiusBand := ⟨251/256, 3/4, 91/304, 74460283/100000000⟩

def band9_3_55 : DescentRadiusBand := ⟨63/64, 3/4, 173/608, 9334921/12500000⟩

def band9_3_56 : DescentRadiusBand := ⟨253/256, 3/4, 41/152, 74899747/100000000⟩

def band9_3_57 : DescentRadiusBand := ⟨127/128, 3/4, 155/608, 7512143/10000000⟩

def band9_3_58 : DescentRadiusBand := ⟨1, 4/5, 19/80, 18892189/25000000⟩

def step9_3 : ConditionalDescentStep :=
  ⟨3, 82707/100000, 523596541/500000000, bounds9_3, [band9_3_0, band9_3_1, band9_3_2, band9_3_3, band9_3_4, band9_3_5, band9_3_6, band9_3_7, band9_3_8, band9_3_9, band9_3_10, band9_3_11, band9_3_12, band9_3_13, band9_3_14, band9_3_15, band9_3_16, band9_3_17, band9_3_18, band9_3_19, band9_3_20, band9_3_21, band9_3_22, band9_3_23, band9_3_24, band9_3_25, band9_3_26, band9_3_27, band9_3_28, band9_3_29, band9_3_30, band9_3_31, band9_3_32, band9_3_33, band9_3_34, band9_3_35, band9_3_36, band9_3_37, band9_3_38, band9_3_39, band9_3_40, band9_3_41, band9_3_42, band9_3_43, band9_3_44, band9_3_45, band9_3_46, band9_3_47, band9_3_48, band9_3_49, band9_3_50, band9_3_51, band9_3_52, band9_3_53, band9_3_54, band9_3_55, band9_3_56, band9_3_57, band9_3_58]⟩

def bounds9_2 : Array ℕ := #[100000000000000, 0, 81955415150131, 60691977153408, 32579292625819, 8331237626345, 1916130442077, 11845819577825]

def band9_2_0 : DescentRadiusBand := ⟨165/256, 0, 1, 33337433/25000000⟩

def band9_2_1 : DescentRadiusBand := ⟨21/32, 1/4, 281/384, 17395561/12500000⟩

def band9_2_2 : DescentRadiusBand := ⟨169/256, 1/4, 173/240, 70608547/50000000⟩

def band9_2_3 : DescentRadiusBand := ⟨85/128, 1/4, 459/640, 141725843/100000000⟩

def band9_2_4 : DescentRadiusBand := ⟨179/256, 1/4, 137/192, 70445523/50000000⟩

def band9_2_5 : DescentRadiusBand := ⟨1, 1/4, 1307/1920, 33443433/25000000⟩

def step9_2 : ConditionalDescentStep :=
  ⟨2, 54813/25000, 138832971/125000000, bounds9_2, [band9_2_0, band9_2_1, band9_2_2, band9_2_3, band9_2_4, band9_2_5]⟩

end EHP.Certificates.ConditionalDescent
