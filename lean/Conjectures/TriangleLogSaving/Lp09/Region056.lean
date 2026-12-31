import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts8400 : List Cut := [
  (0x1104408240418aa660440090287a0c,(branchAt 383 (branchAt 141 (branchAt 67 (leaf [24610710573,49288876255,18074365212,9247478982]) (leaf [138945854461,75136405,38143962906,23246046464])) (branchAt 311 (leaf [212980419484,19901538631,16309145156,42393743522]) (leaf [17819254800,83304186165,7661794022,11590457053]))) (branchAt 656 (branchAt 573 (leaf [27970908335,46064531013,1568768676,58446117972]) (leaf [62730996882,53038619371,16249403421,14468796674])) (branchAt 901 (leaf [27026735458,178709628,23185752654,102080611997]) (branchAt 1552 (leaf [96761592832,35784768333]) (leaf [170123145371,12138229617,15220686989])))))),
  nil,
  nil,
  nil,
  nil,
  (0x80000000000,(leaf [77745839754])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x4000000000000000000000000,(leaf [14815145439])),
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band08400 : Verified 8400 8425 :=
  of_run (data := cuts8400) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts8425 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x400000000000080000000400008000,(leaf [7812955403,323065142507,52378120568,9341884756])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x10000000000000000000000410,(leaf [20914516112,70994929118,63114398790])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band08425 : Verified 8425 8450 :=
  of_run (data := cuts8425) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts8450 : List Cut := [
  nil,
  (0x80000000000000020002000000000,(leaf [7901194378,24368572959,126988346500])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x1000000400000020040006000200,(branchAt 153 (leaf [77820964361,122524743635,21094227984]) (leaf [28801038395,82681287619,191715089428,190189531998]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x9000000000000100040040000480400,(branchAt 657 (leaf [13195323500,283152063941,33531933527,22726974453]) (leaf [353732812977,9184029625,15224111276,17580613939]))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band08450 : Verified 8450 8475 :=
  of_run (data := cuts8450) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts8475 : List Cut := [
  (0x800004000000000000020000000000,(leaf [133821275019,41148318113,14327858670])),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x142080010000040008000004140008,(branchAt 596 (branchAt 147 (leaf [7775380438,9203266595,11779351714,67418405977]) (leaf [33466217638,81350775098])) (branchAt 1082 (leaf [35579967028,12864920019,13437003949]) (leaf [33264595212,45186947171,48292279261,114745331887])))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band08475 : Verified 8475 8500 :=
  of_run (data := cuts8475) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts8500 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x52e1451484901873b16a3cb14b85583,(branchAt 446 (branchAt 147 (branchAt 94 (branchAt 56 (branchAt 35 (leaf [39269859247,7878666979,84730602]) (leaf [98069851693,19618434512,172878286374])) (branchAt 61 (leaf [110823010857,220291263873,9231782276,25879072552]) (leaf [11005334045,83728332626]))) (branchAt 122 (branchAt 106 (leaf [17158642102,27961098,16447478044]) (leaf [13154503777,15475519065,189264586093])) (branchAt 127 (leaf [35690153812,42635966717,111574352299]) (leaf [206437502819,7315586983,342889360050])))) (branchAt 354 (branchAt 183 (branchAt 153 (leaf [45920874,14513430326,55621781503]) (leaf [23959735850,13522510616,119180925211])) (branchAt 311 (leaf [8373057895,147860663812,29021076640]) (leaf [11939694626,163110801975,337956992212]))) (branchAt 404 (branchAt 388 (leaf [17438493690,70966452189,11918321040]) (leaf [77421147020,9134036425,9455212738])) (branchAt 426 (leaf [57612638617,39610017009,10681977830]) (leaf [10738340394,49609735517,8294342667]))))) (branchAt 903 (branchAt 668 (branchAt 573 (branchAt 569 (leaf [50981569514,14176439862,24755957712,41572748018]) (leaf [17221394383,80525991813])) (branchAt 643 (leaf [128819349878,14097939367,7944577823]) (leaf [9218651700,89871925025,29490094179]))) (branchAt 848 (branchAt 814 (leaf [53819159050,7671010900,9851414279]) (leaf [22066056125,57861000253,105962376157])) (branchAt 879 (branchAt 877 (leaf [28936437240,29480549238]) (leaf [7359993470,12666562581,145001058472])) (leaf [10144045817])))) (branchAt 1411 (branchAt 1124 (branchAt 1035 (leaf [248810203455,10590397862,8901457438]) (leaf [18083276929,10785399252,17130466400,221367139779])) (branchAt 1282 (leaf [115333496315,47073436]) (leaf [16117343267,21628622700,11766987752]))) (branchAt 1607 (branchAt 1569 (leaf [25124049618,9407650692,11855132109]) (leaf [213140514876,7863012747,14843786320])) (branchAt 1861 (leaf [31474660670,15507334866,94326541031]) (leaf [24006703338,187034247731,33418923903,27341298626]))))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band08500 : Verified 8500 8525 :=
  of_run (data := cuts8500) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts8525 : List Cut := [
  nil,
  (0x10110410080040003c840d0180c0c81,(branchAt 356 (branchAt 74 (branchAt 39 (leaf [47688211496,153355830946,36920546277]) (leaf [28294663150,332115014063,389027481561])) (branchAt 173 (leaf [78831021813,264051139864,44070503182]) (leaf [47112962,11691118485,20197535126,13195499624]))) (branchAt 642 (branchAt 620 (leaf [24421898913,43554654308,20826587236]) (leaf [8231272372,19688007831,30981365810])) (branchAt 1103 (leaf [20940258649,40370847139,19489935360]) (leaf [8891728401,51462576764,23761805993,9448262671]))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x1006010400840a044104cb09491b41,(branchAt 446 (branchAt 106 (branchAt 27 (branchAt 12 (leaf [8955034682,35945013930,260071595443]) (leaf [18781986239,93458595617])) (leaf [44743993785,10477193235,31084790032])) (branchAt 278 (leaf [30842509,12116499514,59229644712,123173016626]) (branchAt 312 (leaf [221206696681,27253759411]) (leaf [22254527639,6953727003,57851585578])))) (branchAt 794 (branchAt 587 (leaf [14881259165,19911038873,8492167613,56310205695]) (branchAt 635 (leaf [8605260564,9275838645]) (leaf [9203213636,158345019576,7690121739]))) (branchAt 1049 (leaf [12836843492,132534369073,84578056371,112227561]) (branchAt 1445 (leaf [27812805,47958775329]) (leaf [30292408112,196046761542,224443458939])))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band08525 : Verified 8525 8550 :=
  of_run (data := cuts8525) (by decide +kernel) (by decide +kernel)

theorem Region056 : Verified 8400 8550 :=
  (join (join band08400 (join band08425 band08450)) (join band08475 (join band08500 band08525)))

end LP09
