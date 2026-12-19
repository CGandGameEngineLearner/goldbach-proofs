module

public import EHP.Certificates.QuinticDiskData

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem d17b0342 : Covered 17 834 ⟨96,128,⟨49152,73728⟩,⟨49152,73728⟩⟩ :=
  ⟨(.angle (.realPart (.imagPart (.packed 1245184 188416 444416 0) (.packed 1259520 151552 423984 0)) (.imagPart (.angle (.packed 1316864 206848 311337 0) (.imagPart (.packed 1316864 256000 372754 0) (.packed 1327104 237568 350257 0))) (.angle (.imagPart (.packed 1335296 196608 362560 0) (.realPart (.packed 1343488 0 471081 0) .outside)) (.realPart (.packed 1333248 192512 354376 0) (.imagPart (.angle (.packed 1370112 229376 383031 0) (.packed 1368064 239616 364607 0)) .outside))))) (.imagPart (.realPart (.packed 1243136 227328 387096 0) (.angle (.imagPart (.packed 1312768 272384 350236 0) (.packed 1325056 258048 311363 0)) (.imagPart (.packed 1306624 288768 329766 0) (.angle (.packed 1323008 282624 350258 0) (.packed 1320960 288768 337976 0))))) (.realPart (.angle (.packed 1269760 202752 442409 0) (.packed 1269760 221184 401468 0)) (.angle (.imagPart (.angle (.packed 1337344 245760 344137 0) (.packed 1337344 256000 319572 0)) (.realPart (.packed 1343488 219136 393295 0) .outside)) (.imagPart (.realPart (.packed 1333248 258048 385087 0) (.angle (.packed 1366016 268288 286820 0) (.imagPart (.packed 1361920 292864 358469 0) (.packed 1368064 284672 331868 0)))) (.realPart (.angle (.packed 1345536 247808 417860 0) (.packed 1345536 256000 399437 0)) .outside)))))), by decide +kernel⟩

theorem d17b0343 : Covered 17 834 ⟨96,128,⟨73728,98304⟩,⟨49152,73728⟩⟩ :=
  ⟨(.imagPart (.realPart (.angle (.angle (.packed 1280000 126976 505907 0) (.packed 1284096 147456 458827 0)) (.angle (.imagPart (.packed 1292288 190464 497724 0) (.packed 1300480 174080 485461 0)) (.imagPart (.packed 1292288 210944 458831 0) (.realPart (.packed 1302528 0 550977 0) .outside)))) .outside) .outside), by decide +kernel⟩

theorem d17b0344 : Covered 17 834 ⟨96,112,⟨49152,61440⟩,⟨73728,86016⟩⟩ :=
  ⟨(.angle (.imagPart (.realPart (.packed 1380352 239616 254018 0) (.imagPart (.realPart (.angle (.packed 1413120 268288 301098 0) (.packed 1411072 278528 288816 0)) .outside) .outside)) (.realPart (.angle (.packed 1392640 231424 290886 0) (.packed 1390592 241664 258133 0)) .outside)) (.imagPart (.realPart (.angle (.packed 1380352 268288 297005 0) (.packed 1376256 276480 282676 0)) (.imagPart (.angle (.realPart (.packed 1409024 286720 276534 0) .outside) (.realPart (.packed 1406976 296960 262204 0) .outside)) .outside)) (.realPart (.angle (.imagPart (.packed 1390592 268288 319546 0) (.packed 1394688 258048 292945 0)) (.imagPart (.packed 1388544 276480 303170 0) (.packed 1394688 268288 260193 0))) .outside))), by decide +kernel⟩

theorem d17b0345 : Covered 17 834 ⟨112,128,⟨49152,61440⟩,⟨73728,86016⟩⟩ :=
  ⟨(.angle (.imagPart (.realPart (.angle (.packed 1374208 284672 268347 0) (.packed 1372160 292864 249923 0)) (.imagPart (.angle (.realPart (.packed 1402880 305152 0 0) .outside) (.packed 1398784 311296 0 0)) .outside)) (.realPart (.angle (.imagPart (.packed 1386496 286720 284747 0) (.realPart (.packed 1392640 278528 348219 0) .outside)) (.realPart (.packed 1384448 278528 280654 0) (.imagPart (.packed 1398784 296960 262229 0) .outside))) .outside)) (.imagPart (.realPart (.angle (.packed 1368064 301056 229453 0) (.imagPart (.packed 1366016 327680 309290 0) (.packed 1372160 319488 278595 0))) (.imagPart (.angle (.packed 1396736 317440 0 0) (.packed 1392640 325632 0 0)) .outside)) (.realPart (.angle (.realPart (.packed 1382400 286720 247901 0) (.imagPart (.angle (.packed 1396736 311296 0 0) (.packed 1396736 315392 0 0)) .outside)) (.imagPart (.angle (.packed 1380352 317440 286793 0) (.packed 1378304 321536 280652 0)) (.realPart (.packed 1384448 305152 301137 0) .outside))) .outside))), by decide +kernel⟩

theorem d17b0346 : Covered 17 834 ⟨96,128,⟨49152,61440⟩,⟨86016,98304⟩⟩ :=
  ⟨.outside, by decide +kernel⟩

theorem d17b0347 : Covered 17 834 ⟨96,128,⟨61440,73728⟩,⟨73728,98304⟩⟩ :=
  ⟨.outside, by decide +kernel⟩

theorem d17b0348 : Covered 17 834 ⟨96,128,⟨73728,98304⟩,⟨73728,98304⟩⟩ :=
  ⟨.outside, by decide +kernel⟩

end EHP.Certificates.QuinticDisk
