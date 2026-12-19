module

public import EHP.Certificates.QuinticDiskData

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem d21b0249 : Covered 21 962 ⟨96,128,⟨0,49152⟩,⟨73728,98304⟩⟩ :=
  ⟨(.imagPart (.angle (.imagPart (.packed 1280000 327680 239616 169984) (.angle (.packed 1327104 315392 237568 100352) (.packed 1314816 331776 241664 102400))) (.imagPart (.packed 1243136 360448 251904 174080) (.angle (.packed 1300480 346112 247808 104448) (.packed 1284096 360448 253952 108544)))) (.angle (.imagPart (.realPart (.packed 1351680 284672 296960 67584) (.realPart (.angle (.packed 1421312 303104 272384 0) (.packed 1413120 321536 268288 0)) .outside)) (.realPart (.angle (.packed 1384448 272384 323584 0) (.packed 1378304 290816 307200 0)) (.imagPart (.imagPart (.realPart (.angle (.packed 1441792 321536 325632 0) (.packed 1435648 342016 321536 0)) .outside) .outside) .outside))) (.imagPart (.realPart (.packed 1331200 319488 278528 51200) (.realPart (.angle (.packed 1402880 337920 266240 0) (.packed 1390592 354304 264192 0)) .outside)) (.realPart (.angle (.packed 1370112 307200 292864 0) (.imagPart (.packed 1359872 354304 362496 0) (.packed 1374208 339968 335876 0))) (.imagPart (.imagPart (.realPart (.angle (.packed 1427456 360448 319488 0) (.packed 1417216 378880 317440 0)) .outside) .outside) .outside))))), by decide +kernel⟩

theorem d21b0250 : Covered 21 962 ⟨64,96,⟨49152,98304⟩,⟨49152,98304⟩⟩ :=
  ⟨(.imagPart (.realPart (.angle (.imagPart (.realPart (.packed 1271808 0 614400 151552) (.packed 1337344 129024 495616 75776)) (.realPart (.packed 1275904 0 636928 102400) (.packed 1345536 94208 512000 22528))) (.imagPart (.realPart (.packed 1275904 169984 585728 0) (.packed 1341440 178176 452608 0)) (.angle (.packed 1290240 145408 516096 18432) (.realPart (.packed 1294336 169984 624640 0) (.packed 1359872 180224 489473 0))))) (.imagPart (.realPart (.angle (.angle (.packed 1406976 149504 397312 16384) (.imagPart (.packed 1411072 198656 413696 0) (.packed 1417216 180224 415747 0))) (.angle (.imagPart (.packed 1411072 223232 393216 0) (.packed 1417216 204800 391184 0)) (.angle (.packed 1411072 231424 352268 0) (.imagPart (.packed 1411072 270336 401408 0) (.packed 1419264 251904 393232 0))))) .outside) .outside)) (.imagPart (.realPart (.realPart (.angle (.packed 1282048 0 663552 57344) (.packed 1294336 98304 614400 0)) .outside) .outside) .outside)), by decide +kernel⟩

theorem d21b0251 : Covered 21 962 ⟨96,128,⟨49152,98304⟩,⟨49152,73728⟩⟩ :=
  ⟨(.imagPart (.angle (.imagPart (.angle (.packed 1282048 229376 468992 0) (.packed 1282048 251904 450560 0)) (.angle (.realPart (.packed 1296384 192512 606208 0) (.packed 1359872 202752 460815 0)) (.imagPart (.packed 1302528 239616 493573 0) (.realPart (.packed 1310720 221184 628736 0) (.packed 1372160 231424 487451 0))))) (.realPart (.imagPart (.packed 1273856 262144 518144 0) (.packed 1292288 223232 499729 0)) (.imagPart (.angle (.packed 1341440 280576 432128 0) (.packed 1335296 296960 411649 0)) (.angle (.imagPart (.packed 1361920 272384 473103 0) (.packed 1372160 253952 460840 0)) (.imagPart (.packed 1359872 294912 450586 0) (.realPart (.packed 1370112 274432 522262 0) .outside)))))) (.imagPart (.realPart (.angle (.angle (.packed 1310720 155648 616448 0) (.packed 1312768 178176 589837 0)) (.angle (.packed 1316864 198656 561180 0) (.packed 1316864 219136 528428 0))) .outside) .outside)), by decide +kernel⟩

theorem d21b0252 : Covered 21 962 ⟨96,128,⟨49152,98304⟩,⟨73728,98304⟩⟩ :=
  ⟨(.imagPart (.imagPart (.realPart (.angle (.angle (.imagPart (.packed 1406976 270336 354317 0) (.realPart (.packed 1415168 253952 436226 0) .outside)) (.imagPart (.packed 1400832 290816 333847 0) (.realPart (.packed 1413120 276480 417804 0) .outside))) (.angle (.imagPart (.realPart (.packed 1396736 311296 413696 0) (.packed 1423360 311296 315424 0)) (.realPart (.packed 1409024 294912 397334 0) .outside)) (.imagPart (.angle (.packed 1392640 335872 352272 0) (.packed 1388544 342016 346131 0)) (.realPart (.packed 1402880 313344 376864 0) .outside)))) .outside) .outside) .outside), by decide +kernel⟩

end EHP.Certificates.QuinticDisk
