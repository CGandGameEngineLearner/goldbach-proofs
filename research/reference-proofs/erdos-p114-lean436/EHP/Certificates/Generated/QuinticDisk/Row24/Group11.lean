module

public import EHP.Certificates.QuinticDiskData

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem d24b0215 : Covered 24 1007 ⟨64,96,⟨0,49152⟩,⟨73728,98304⟩⟩ :=
  ⟨(.imagPart (.angle (.imagPart (.packed 1353728 266240 286720 219136) (.realPart (.packed 1380352 247808 399360 229376) (.packed 1437696 241664 270336 133120))) (.imagPart (.packed 1327104 309248 290816 215040) (.realPart (.packed 1361920 294912 391168 212992) (.packed 1417216 286720 262144 122880)))) (.realPart (.angle (.imagPart (.packed 1396736 215040 401408 157696) (.packed 1411072 182272 405504 90112)) (.imagPart (.packed 1384448 262144 382976 135168) (.packed 1404928 231424 368640 57344))) (.realPart (.angle (.imagPart (.packed 1456128 215040 333824 108544) (.angle (.packed 1474560 200704 378880 77824) (.packed 1472512 227328 362496 0))) (.imagPart (.packed 1441792 262144 311296 86016) (.angle (.packed 1468416 249856 346112 0) (.packed 1462272 272384 331776 0)))) .outside))), by decide +kernel⟩

theorem d24b0216 : Covered 24 1007 ⟨96,128,⟨0,49152⟩,⟨73728,98304⟩⟩ :=
  ⟨(.imagPart (.angle (.imagPart (.packed 1298432 346112 296960 212992) (.realPart (.packed 1341440 335872 385024 0) (.packed 1394688 325632 260096 116736))) (.imagPart (.packed 1261568 380928 307200 210944) (.realPart (.packed 1316864 374784 382976 0) (.packed 1368064 362496 262144 112640)))) (.angle (.realPart (.imagPart (.packed 1366016 303104 366592 116736) (.angle (.packed 1400832 290816 397312 0) (.packed 1392640 309248 387072 0))) (.realPart (.imagPart (.packed 1425408 303104 290816 67584) (.angle (.packed 1456128 290816 315392 0) (.packed 1449984 309248 303104 0))) .outside)) (.realPart (.imagPart (.packed 1345536 339968 352256 98304) (.angle (.packed 1384448 327680 376832 0) (.packed 1376256 344064 366592 0))) (.realPart (.angle (.imagPart (.packed 1417216 358400 339968 0) (.packed 1439744 327680 290816 6144)) (.imagPart (.packed 1404928 376832 337920 0) (.imagPart (.packed 1431552 380928 360448 0) .outside))) .outside)))), by decide +kernel⟩

theorem d24b0217 : Covered 24 1007 ⟨64,96,⟨49152,98304⟩,⟨49152,98304⟩⟩ :=
  ⟨(.imagPart (.realPart (.angle (.imagPart (.packed 1290240 133120 546816 118784) (.realPart (.packed 1294336 0 675840 137216) (.packed 1361920 106496 565248 65536))) (.imagPart (.packed 1292288 184320 509952 79872) (.angle (.packed 1308672 159744 569344 61440) (.packed 1310720 184320 548864 43008)))) (.imagPart (.realPart (.angle (.angle (.packed 1423360 161792 462848 69632) (.packed 1423360 188416 442368 51200)) (.angle (.packed 1423360 212992 419840 32768) (.packed 1423360 237568 399360 14336))) .outside) .outside)) (.imagPart (.realPart (.realPart (.angle (.packed 1300480 0 702464 92160) (.packed 1312768 112640 659456 0)) .outside) .outside) .outside)), by decide +kernel⟩

theorem d24b0218 : Covered 24 1007 ⟨96,128,⟨49152,98304⟩,⟨49152,98304⟩⟩ :=
  ⟨(.realPart (.imagPart (.angle (.imagPart (.realPart (.packed 1292288 233472 600064 0) (.packed 1355776 241664 471040 0)) (.angle (.packed 1312768 208896 526336 22528) (.realPart (.packed 1314816 231424 634880 0) (.packed 1376256 241664 503808 0)))) (.imagPart (.realPart (.packed 1290240 280576 571392 0) (.packed 1347584 282624 428032 10240)) (.angle (.realPart (.packed 1314816 253952 618496 0) (.packed 1374208 262144 479242 0)) (.realPart (.packed 1314816 274432 600064 0) (.packed 1372160 284672 452631 0))))) (.imagPart (.realPart (.angle (.packed 1320960 159744 610306 0) (.angle (.packed 1331200 217088 618499 0) (.packed 1333248 237568 593936 0))) .outside) .outside)) (.imagPart (.imagPart (.realPart (.angle (.angle (.imagPart (.packed 1421312 288768 432128 0) (.packed 1429504 272384 425986 0)) (.imagPart (.packed 1415168 309248 419840 0) (.packed 1427456 292864 407563 0))) (.angle (.imagPart (.packed 1409024 327680 407552 0) (.packed 1421312 313344 387092 0)) (.angle (.packed 1406976 323584 360458 0) (.imagPart (.packed 1402880 364544 428032 0) (.packed 1415168 350208 409612 0))))) .outside) .outside) .outside)), by decide +kernel⟩

end EHP.Certificates.QuinticDisk
