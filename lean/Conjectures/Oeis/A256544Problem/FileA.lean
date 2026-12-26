import Conjectures.Oeis.A256544Problem.Ruling
import Conjectures.Oeis.A256544Problem.Verdict00
import Conjectures.Oeis.A256544Problem.Verdict03
import Conjectures.Oeis.A256544Problem.Verdict06
import Conjectures.Oeis.A256544Problem.Verdict07
import Conjectures.Oeis.A256544Problem.Verdict08
import Conjectures.Oeis.A256544Problem.Verdict09
import Conjectures.Oeis.A256544Problem.Verdict10
import Conjectures.Oeis.A256544Problem.Verdict11
import Conjectures.Oeis.A256544Problem.Verdict12
import Conjectures.Oeis.A256544Problem.Verdict13
import Conjectures.Oeis.A256544Problem.Verdict14
import Conjectures.Oeis.A256544Problem.Verdict15
import Conjectures.Oeis.A256544Problem.Verdict16

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad.Grid

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf000 : Archive catalogue 0 18 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 0 82765 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 1 185165 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 2 78733 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 3 181133 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 4 74701 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 5 177101 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 6 70669 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 7 173069 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 8 66637 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 9 169037 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 10 62605 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 11 165005 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 12 58573 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 13 160973 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 14 156941 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 15 152909 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 16 148877 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 17 144845 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf018 : Archive catalogue 18 36 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 18 140813 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 19 136781 (by decide +kernel) (Sheet.full zgroup019 zmatch019 zrate019)))
  (Archive.join
  (Archive.leaf 20 132749 (by decide +kernel) (Sheet.full zgroup020 zmatch020 zrate020))
  (Archive.leaf 21 128717 (by decide +kernel) (Sheet.full zgroup021 zmatch021 zrate021))))
  (Archive.join
  (Archive.join
  (Archive.leaf 22 124685 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 23 120653 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 24 116621 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 25 112589 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 26 108557 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 27 210957 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 28 104525 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 29 206925 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 30 100493 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 31 202893 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 32 96461 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 33 198861 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 34 92429 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 35 194829 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf036 : Archive catalogue 36 54 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 36 88397 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 37 190797 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 38 84365 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 39 186765 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 40 80333 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 41 182733 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 42 76301 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 43 178701 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 44 72269 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 45 174669 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 46 68237 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 47 170637 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 48 64205 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 49 166605 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 50 60173 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 51 162573 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 52 158541 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 53 154509 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf054 : Archive catalogue 54 72 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 54 150477 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 55 146445 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 56 142413 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 57 138381 (by decide +kernel) (Sheet.full zgroup057 zmatch057 zrate057))))
  (Archive.join
  (Archive.join
  (Archive.leaf 58 134349 (by decide +kernel) (Sheet.full zgroup058 zmatch058 zrate058))
  (Archive.leaf 59 74638 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 60 177038 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 61 70606 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 62 173006 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 63 66574 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 64 168974 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 65 62542 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 66 164942 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 67 160910 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 68 156878 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 69 152846 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 70 148814 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 71 144782 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf072 : Archive catalogue 72 90 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 72 140750 (by decide +kernel) (Sheet.full zgroup072 zmatch072 zrate072))
  (Archive.leaf 73 136718 (by decide +kernel) (Sheet.full zgroup073 zmatch073 zrate073)))
  (Archive.join
  (Archive.leaf 74 132686 (by decide +kernel) (Sheet.full zgroup074 zmatch074 zrate074))
  (Archive.leaf 75 128654 (by decide +kernel) (Sheet.full zgroup075 zmatch075 zrate075))))
  (Archive.join
  (Archive.join
  (Archive.leaf 76 124622 (by decide +kernel) (Sheet.full zgroup076 zmatch076 zrate076))
  (Archive.leaf 77 120590 (by decide +kernel) (Sheet.full zgroup077 zmatch077 zrate077)))
  (Archive.join
  (Archive.leaf 78 116558 (by decide +kernel) (Sheet.full zgroup078 zmatch078 zrate078))
  (Archive.join
  (Archive.leaf 79 112526 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 80 108494 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 81 104462 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 82 206862 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 83 100430 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 84 202830 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 85 96398 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 86 198798 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 87 92366 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 88 194766 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 89 88334 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf090 : Archive catalogue 90 108 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 90 190734 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 91 84302 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 92 186702 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 93 80270 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 94 182670 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 95 76238 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 96 178638 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 97 72206 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 98 174606 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 99 68174 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 100 170574 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 101 64142 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 102 166542 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 103 162510 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 104 158478 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 105 154446 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 106 150414 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 107 146382 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf108 : Archive catalogue 108 126 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 108 142350 (by decide +kernel) (Sheet.full zgroup108 zmatch108 zrate108))
  (Archive.leaf 109 138318 (by decide +kernel) (Sheet.full zgroup109 zmatch109 zrate109)))
  (Archive.join
  (Archive.leaf 110 134286 (by decide +kernel) (Sheet.full zgroup110 zmatch110 zrate110))
  (Archive.leaf 111 66511 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 112 168911 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 113 164879 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 114 160847 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 115 156815 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 116 152783 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 117 148751 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 118 144719 (by decide +kernel) (Sheet.full zgroup118 zmatch118 zrate118)))
  (Archive.join
  (Archive.leaf 119 140687 (by decide +kernel) (Sheet.full zgroup119 zmatch119 zrate119))
  (Archive.leaf 120 136655 (by decide +kernel) (Sheet.full zgroup120 zmatch120 zrate120))))
  (Archive.join
  (Archive.join
  (Archive.leaf 121 132623 (by decide +kernel) (Sheet.full zgroup121 zmatch121 zrate121))
  (Archive.leaf 122 128591 (by decide +kernel) (Sheet.full zgroup122 zmatch122 zrate122)))
  (Archive.join
  (Archive.leaf 123 124559 (by decide +kernel) (Sheet.full zgroup123 zmatch123 zrate123))
  (Archive.join
  (Archive.leaf 124 120527 (by decide +kernel) (Sheet.full zgroup124 zmatch124 zrate124))
  (Archive.leaf 125 116495 (by decide +kernel) (Sheet.full zgroup125 zmatch125 zrate125)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf126 : Archive catalogue 126 144 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 126 112463 (by decide +kernel) (Sheet.full zgroup126 zmatch126 zrate126))
  (Archive.leaf 127 108431 (by decide +kernel) (Sheet.full zgroup127 zmatch127 zrate127)))
  (Archive.join
  (Archive.leaf 128 104399 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 129 100367 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 130 202767 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 131 96335 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 132 198735 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 133 92303 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 134 194703 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 135 88271 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 136 190671 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 137 84239 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 138 186639 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 139 80207 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 140 182607 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 141 76175 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 142 178575 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 143 72143 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf144 : Archive catalogue 144 162 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 144 174543 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 145 68111 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 146 170511 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 147 166479 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 148 162447 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 149 158415 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 150 154383 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 151 150351 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 152 146319 (by decide +kernel) (Sheet.full zgroup152 zmatch152 zrate152))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 153 142287 (by decide +kernel) (Sheet.full zgroup153 zmatch153 zrate153))
  (Archive.leaf 154 138255 (by decide +kernel) (Sheet.full zgroup154 zmatch154 zrate154)))
  (Archive.join
  (Archive.leaf 155 134223 (by decide +kernel) (Sheet.full zgroup155 zmatch155 zrate155))
  (Archive.leaf 156 160784 (by decide +kernel) (Sheet.empty 0x8010000006406000006405000002bc4000002bc3000006081 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 157 156752 (by decide +kernel) (Sheet.empty 0x8010000006406000006405000002bc4000002bc3000006081 (by decide +kernel)))
  (Archive.leaf 158 152720 (by decide +kernel) (Sheet.empty 0x8010000006406000006405000002bc4000002bc3000006081 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 159 148688 (by decide +kernel) (Sheet.empty 0x8010000006406000006405000002bc4000002bc3000006081 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 160 144656 (by decide +kernel) (Sheet.full zgroup160 zmatch160 zrate160))
  (Archive.leaf 161 140624 (by decide +kernel) (Sheet.full zgroup161 zmatch161 zrate161)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf162 : Archive catalogue 162 180 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 162 136592 (by decide +kernel) (Sheet.full zgroup162 zmatch162 zrate162))
  (Archive.leaf 163 132560 (by decide +kernel) (Sheet.full zgroup163 zmatch163 zrate163)))
  (Archive.join
  (Archive.leaf 164 128528 (by decide +kernel) (Sheet.full zgroup164 zmatch164 zrate164))
  (Archive.leaf 165 124496 (by decide +kernel) (Sheet.full zgroup165 zmatch165 zrate165))))
  (Archive.join
  (Archive.join
  (Archive.leaf 166 120464 (by decide +kernel) (Sheet.full zgroup166 zmatch166 zrate166))
  (Archive.leaf 167 116432 (by decide +kernel) (Sheet.full zgroup167 zmatch167 zrate167)))
  (Archive.join
  (Archive.leaf 168 112400 (by decide +kernel) (Sheet.full zgroup168 zmatch168 zrate168))
  (Archive.join
  (Archive.leaf 169 108368 (by decide +kernel) (Sheet.full zgroup169 zmatch169 zrate169))
  (Archive.leaf 170 104336 (by decide +kernel) (Sheet.full zgroup170 zmatch170 zrate170))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 171 100304 (by decide +kernel) (Sheet.full zgroup171 zmatch171 zrate171))
  (Archive.leaf 172 96272 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 173 198672 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 174 92240 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 175 194640 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 176 88208 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 177 190608 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 178 84176 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 179 186576 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf180 : Archive catalogue 180 198 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 180 80144 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 181 182544 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 182 76112 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 183 178512 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 184 72080 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))
  (Archive.leaf 185 174480 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 186 170448 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 187 166416 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 188 162384 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 189 158352 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 190 154320 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 191 150288 (by decide +kernel) (Sheet.full zgroup191 zmatch191 zrate191))
  (Archive.leaf 192 146256 (by decide +kernel) (Sheet.full zgroup192 zmatch192 zrate192))))
  (Archive.join
  (Archive.join
  (Archive.leaf 193 142224 (by decide +kernel) (Sheet.full zgroup193 zmatch193 zrate193))
  (Archive.leaf 194 138192 (by decide +kernel) (Sheet.full zgroup194 zmatch194 zrate194)))
  (Archive.join
  (Archive.leaf 195 134160 (by decide +kernel) (Sheet.full zgroup195 zmatch195 zrate195))
  (Archive.join
  (Archive.leaf 196 152657 (by decide +kernel) (Sheet.empty 0x8010000006406000006405000002bc4000002bc3000006081 (by decide +kernel)))
  (Archive.leaf 197 148625 (by decide +kernel) (Sheet.empty 0x8010000006406000006405000002bc4000002bc3000006081 (by decide +kernel))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf198 : Archive catalogue 198 216 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 198 144593 (by decide +kernel) (Sheet.full zgroup198 zmatch198 zrate198))
  (Archive.leaf 199 140561 (by decide +kernel) (Sheet.full zgroup199 zmatch199 zrate199)))
  (Archive.join
  (Archive.leaf 200 136529 (by decide +kernel) (Sheet.full zgroup200 zmatch200 zrate200))
  (Archive.leaf 201 132497 (by decide +kernel) (Sheet.full zgroup201 zmatch201 zrate201))))
  (Archive.join
  (Archive.join
  (Archive.leaf 202 128465 (by decide +kernel) (Sheet.full zgroup202 zmatch202 zrate202))
  (Archive.leaf 203 124433 (by decide +kernel) (Sheet.full zgroup203 zmatch203 zrate203)))
  (Archive.join
  (Archive.leaf 204 120401 (by decide +kernel) (Sheet.full zgroup204 zmatch204 zrate204))
  (Archive.join
  (Archive.leaf 205 116369 (by decide +kernel) (Sheet.full zgroup205 zmatch205 zrate205))
  (Archive.leaf 206 112337 (by decide +kernel) (Sheet.full zgroup206 zmatch206 zrate206))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 207 108305 (by decide +kernel) (Sheet.full zgroup207 zmatch207 zrate207))
  (Archive.leaf 208 104273 (by decide +kernel) (Sheet.full zgroup208 zmatch208 zrate208)))
  (Archive.join
  (Archive.leaf 209 100241 (by decide +kernel) (Sheet.full zgroup209 zmatch209 zrate209))
  (Archive.leaf 210 96209 (by decide +kernel) (Sheet.full zgroup210 zmatch210 zrate210))))
  (Archive.join
  (Archive.join
  (Archive.leaf 211 92177 (by decide +kernel) (Sheet.full zgroup211 zmatch211 zrate211))
  (Archive.leaf 212 194577 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 213 88145 (by decide +kernel) (Sheet.full zgroup213 zmatch213 zrate213))
  (Archive.join
  (Archive.leaf 214 190545 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 215 84113 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf216 : Archive catalogue 216 234 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 216 186513 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 217 80081 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 218 182481 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 219 76049 (by decide +kernel) (Sheet.empty 0x8010000002bc8000002bc7000006404000006403000006080 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 220 178449 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 221 174417 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 222 170385 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 223 166353 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 224 162321 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 225 158289 (by decide +kernel) (Sheet.full zgroup225 zmatch225 zrate225))
  (Archive.leaf 226 154257 (by decide +kernel) (Sheet.full zgroup226 zmatch226 zrate226)))
  (Archive.join
  (Archive.leaf 227 150225 (by decide +kernel) (Sheet.full zgroup227 zmatch227 zrate227))
  (Archive.leaf 228 146193 (by decide +kernel) (Sheet.full zgroup228 zmatch228 zrate228))))
  (Archive.join
  (Archive.join
  (Archive.leaf 229 142161 (by decide +kernel) (Sheet.full zgroup229 zmatch229 zrate229))
  (Archive.leaf 230 138129 (by decide +kernel) (Sheet.full zgroup230 zmatch230 zrate230)))
  (Archive.join
  (Archive.leaf 231 134097 (by decide +kernel) (Sheet.full zgroup231 zmatch231 zrate231))
  (Archive.join
  (Archive.leaf 232 144530 (by decide +kernel) (Sheet.empty 0x8010000006406000006405000002bc4000002bc3000006081 (by decide +kernel)))
  (Archive.leaf 233 140498 (by decide +kernel) (Sheet.full zgroup233 zmatch233 zrate233)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf234 : Archive catalogue 234 252 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 234 136466 (by decide +kernel) (Sheet.full zgroup234 zmatch234 zrate234))
  (Archive.leaf 235 132434 (by decide +kernel) (Sheet.full zgroup235 zmatch235 zrate235)))
  (Archive.join
  (Archive.leaf 236 128402 (by decide +kernel) (Sheet.full zgroup236 zmatch236 zrate236))
  (Archive.leaf 237 124370 (by decide +kernel) (Sheet.full zgroup237 zmatch237 zrate237))))
  (Archive.join
  (Archive.join
  (Archive.leaf 238 120338 (by decide +kernel) (Sheet.full zgroup238 zmatch238 zrate238))
  (Archive.leaf 239 116306 (by decide +kernel) (Sheet.full zgroup239 zmatch239 zrate239)))
  (Archive.join
  (Archive.leaf 240 112274 (by decide +kernel) (Sheet.full zgroup240 zmatch240 zrate240))
  (Archive.join
  (Archive.leaf 241 108242 (by decide +kernel) (Sheet.full zgroup241 zmatch241 zrate241))
  (Archive.leaf 242 104210 (by decide +kernel) (Sheet.full zgroup242 zmatch242 zrate242))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 243 100178 (by decide +kernel) (Sheet.full zgroup243 zmatch243 zrate243))
  (Archive.leaf 244 96146 (by decide +kernel) (Sheet.full zgroup244 zmatch244 zrate244)))
  (Archive.join
  (Archive.leaf 245 92114 (by decide +kernel) (Sheet.full zgroup245 zmatch245 zrate245))
  (Archive.leaf 246 88082 (by decide +kernel) (Sheet.full zgroup246 zmatch246 zrate246))))
  (Archive.join
  (Archive.join
  (Archive.leaf 247 190482 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 248 84050 (by decide +kernel) (Sheet.full zgroup248 zmatch248 zrate248)))
  (Archive.join
  (Archive.leaf 249 186450 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 250 80018 (by decide +kernel) (Sheet.full zgroup250 zmatch250 zrate250))
  (Archive.leaf 251 182418 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf252 : Archive catalogue 252 270 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 252 178386 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 253 174354 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 254 170322 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 255 166290 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 256 162258 (by decide +kernel) (Sheet.full zgroup256 zmatch256 zrate256))
  (Archive.leaf 257 158226 (by decide +kernel) (Sheet.full zgroup257 zmatch257 zrate257)))
  (Archive.join
  (Archive.leaf 258 154194 (by decide +kernel) (Sheet.full zgroup258 zmatch258 zrate258))
  (Archive.join
  (Archive.leaf 259 150162 (by decide +kernel) (Sheet.full zgroup259 zmatch259 zrate259))
  (Archive.leaf 260 146130 (by decide +kernel) (Sheet.full zgroup260 zmatch260 zrate260))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 261 142098 (by decide +kernel) (Sheet.full zgroup261 zmatch261 zrate261))
  (Archive.leaf 262 138066 (by decide +kernel) (Sheet.full zgroup262 zmatch262 zrate262)))
  (Archive.join
  (Archive.leaf 263 134034 (by decide +kernel) (Sheet.full zgroup263 zmatch263 zrate263))
  (Archive.leaf 264 136403 (by decide +kernel) (Sheet.full zgroup264 zmatch264 zrate264))))
  (Archive.join
  (Archive.join
  (Archive.leaf 265 132371 (by decide +kernel) (Sheet.full zgroup265 zmatch265 zrate265))
  (Archive.leaf 266 128339 (by decide +kernel) (Sheet.full zgroup266 zmatch266 zrate266)))
  (Archive.join
  (Archive.leaf 267 124307 (by decide +kernel) (Sheet.full zgroup267 zmatch267 zrate267))
  (Archive.join
  (Archive.leaf 268 120275 (by decide +kernel) (Sheet.full zgroup268 zmatch268 zrate268))
  (Archive.leaf 269 116243 (by decide +kernel) (Sheet.full zgroup269 zmatch269 zrate269)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf270 : Archive catalogue 270 288 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 270 112211 (by decide +kernel) (Sheet.full zgroup270 zmatch270 zrate270))
  (Archive.leaf 271 108179 (by decide +kernel) (Sheet.full zgroup271 zmatch271 zrate271)))
  (Archive.join
  (Archive.leaf 272 104147 (by decide +kernel) (Sheet.full zgroup272 zmatch272 zrate272))
  (Archive.leaf 273 100115 (by decide +kernel) (Sheet.full zgroup273 zmatch273 zrate273))))
  (Archive.join
  (Archive.join
  (Archive.leaf 274 96083 (by decide +kernel) (Sheet.full zgroup274 zmatch274 zrate274))
  (Archive.leaf 275 92051 (by decide +kernel) (Sheet.full zgroup275 zmatch275 zrate275)))
  (Archive.join
  (Archive.leaf 276 88019 (by decide +kernel) (Sheet.full zgroup276 zmatch276 zrate276))
  (Archive.join
  (Archive.leaf 277 83987 (by decide +kernel) (Sheet.full zgroup277 zmatch277 zrate277))
  (Archive.leaf 278 186387 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 279 182355 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 280 178323 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel))))
  (Archive.join
  (Archive.leaf 281 174291 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 282 170259 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))))
  (Archive.join
  (Archive.join
  (Archive.leaf 283 166227 (by decide +kernel) (Sheet.full zgroup283 zmatch283 zrate283))
  (Archive.leaf 284 162195 (by decide +kernel) (Sheet.full zgroup284 zmatch284 zrate284)))
  (Archive.join
  (Archive.leaf 285 158163 (by decide +kernel) (Sheet.full zgroup285 zmatch285 zrate285))
  (Archive.join
  (Archive.leaf 286 154131 (by decide +kernel) (Sheet.full zgroup286 zmatch286 zrate286))
  (Archive.leaf 287 150099 (by decide +kernel) (Sheet.full zgroup287 zmatch287 zrate287)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf288 : Archive catalogue 288 306 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 288 146067 (by decide +kernel) (Sheet.full zgroup288 zmatch288 zrate288))
  (Archive.leaf 289 142035 (by decide +kernel) (Sheet.full zgroup289 zmatch289 zrate289)))
  (Archive.join
  (Archive.leaf 290 138003 (by decide +kernel) (Sheet.full zgroup290 zmatch290 zrate290))
  (Archive.leaf 291 133971 (by decide +kernel) (Sheet.full zgroup291 zmatch291 zrate291))))
  (Archive.join
  (Archive.join
  (Archive.leaf 292 128276 (by decide +kernel) (Sheet.full zgroup292 zmatch292 zrate292))
  (Archive.leaf 293 124244 (by decide +kernel) (Sheet.full zgroup293 zmatch293 zrate293)))
  (Archive.join
  (Archive.leaf 294 120212 (by decide +kernel) (Sheet.full zgroup294 zmatch294 zrate294))
  (Archive.join
  (Archive.leaf 295 116180 (by decide +kernel) (Sheet.full zgroup295 zmatch295 zrate295))
  (Archive.leaf 296 112148 (by decide +kernel) (Sheet.full zgroup296 zmatch296 zrate296))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 297 108116 (by decide +kernel) (Sheet.full zgroup297 zmatch297 zrate297))
  (Archive.leaf 298 104084 (by decide +kernel) (Sheet.full zgroup298 zmatch298 zrate298)))
  (Archive.join
  (Archive.leaf 299 100052 (by decide +kernel) (Sheet.full zgroup299 zmatch299 zrate299))
  (Archive.leaf 300 96020 (by decide +kernel) (Sheet.full zgroup300 zmatch300 zrate300))))
  (Archive.join
  (Archive.join
  (Archive.leaf 301 91988 (by decide +kernel) (Sheet.full zgroup301 zmatch301 zrate301))
  (Archive.leaf 302 87956 (by decide +kernel) (Sheet.full zgroup302 zmatch302 zrate302)))
  (Archive.join
  (Archive.leaf 303 182292 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.join
  (Archive.leaf 304 178260 (by decide +kernel) (Sheet.empty 0x4810000002bce000002bcd000003844000003843000001000 (by decide +kernel)))
  (Archive.leaf 305 174228 (by decide +kernel) (Sheet.full zgroup305 zmatch305 zrate305)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf306 : Archive catalogue 306 324 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 306 170196 (by decide +kernel) (Sheet.full zgroup306 zmatch306 zrate306))
  (Archive.leaf 307 166164 (by decide +kernel) (Sheet.full zgroup307 zmatch307 zrate307)))
  (Archive.join
  (Archive.leaf 308 162132 (by decide +kernel) (Sheet.full zgroup308 zmatch308 zrate308))
  (Archive.leaf 309 158100 (by decide +kernel) (Sheet.full zgroup309 zmatch309 zrate309))))
  (Archive.join
  (Archive.join
  (Archive.leaf 310 154068 (by decide +kernel) (Sheet.full zgroup310 zmatch310 zrate310))
  (Archive.leaf 311 150036 (by decide +kernel) (Sheet.full zgroup311 zmatch311 zrate311)))
  (Archive.join
  (Archive.leaf 312 146004 (by decide +kernel) (Sheet.full zgroup312 zmatch312 zrate312))
  (Archive.join
  (Archive.leaf 313 141972 (by decide +kernel) (Sheet.full zgroup313 zmatch313 zrate313))
  (Archive.leaf 314 137940 (by decide +kernel) (Sheet.full zgroup314 zmatch314 zrate314))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 315 133908 (by decide +kernel) (Sheet.full zgroup315 zmatch315 zrate315))
  (Archive.leaf 316 120149 (by decide +kernel) (Sheet.full zgroup316 zmatch316 zrate316)))
  (Archive.join
  (Archive.leaf 317 116117 (by decide +kernel) (Sheet.full zgroup317 zmatch317 zrate317))
  (Archive.leaf 318 112085 (by decide +kernel) (Sheet.full zgroup318 zmatch318 zrate318))))
  (Archive.join
  (Archive.join
  (Archive.leaf 319 108053 (by decide +kernel) (Sheet.full zgroup319 zmatch319 zrate319))
  (Archive.leaf 320 104021 (by decide +kernel) (Sheet.full zgroup320 zmatch320 zrate320)))
  (Archive.join
  (Archive.leaf 321 99989 (by decide +kernel) (Sheet.full zgroup321 zmatch321 zrate321))
  (Archive.join
  (Archive.leaf 322 95957 (by decide +kernel) (Sheet.full zgroup322 zmatch322 zrate322))
  (Archive.leaf 323 91925 (by decide +kernel) (Sheet.full zgroup323 zmatch323 zrate323)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf324 : Archive catalogue 324 342 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 324 178197 (by decide +kernel) (Sheet.full zgroup324 zmatch324 zrate324))
  (Archive.leaf 325 174165 (by decide +kernel) (Sheet.full zgroup325 zmatch325 zrate325)))
  (Archive.join
  (Archive.leaf 326 170133 (by decide +kernel) (Sheet.full zgroup326 zmatch326 zrate326))
  (Archive.leaf 327 166101 (by decide +kernel) (Sheet.full zgroup327 zmatch327 zrate327))))
  (Archive.join
  (Archive.join
  (Archive.leaf 328 162069 (by decide +kernel) (Sheet.full zgroup328 zmatch328 zrate328))
  (Archive.leaf 329 158037 (by decide +kernel) (Sheet.full zgroup329 zmatch329 zrate329)))
  (Archive.join
  (Archive.leaf 330 154005 (by decide +kernel) (Sheet.full zgroup330 zmatch330 zrate330))
  (Archive.join
  (Archive.leaf 331 149973 (by decide +kernel) (Sheet.full zgroup331 zmatch331 zrate331))
  (Archive.leaf 332 145941 (by decide +kernel) (Sheet.full zgroup332 zmatch332 zrate332))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 333 141909 (by decide +kernel) (Sheet.full zgroup333 zmatch333 zrate333))
  (Archive.leaf 334 137877 (by decide +kernel) (Sheet.full zgroup334 zmatch334 zrate334)))
  (Archive.join
  (Archive.leaf 335 133845 (by decide +kernel) (Sheet.full zgroup335 zmatch335 zrate335))
  (Archive.leaf 336 112022 (by decide +kernel) (Sheet.full zgroup336 zmatch336 zrate336))))
  (Archive.join
  (Archive.join
  (Archive.leaf 337 107990 (by decide +kernel) (Sheet.full zgroup337 zmatch337 zrate337))
  (Archive.leaf 338 103958 (by decide +kernel) (Sheet.full zgroup338 zmatch338 zrate338)))
  (Archive.join
  (Archive.leaf 339 99926 (by decide +kernel) (Sheet.full zgroup339 zmatch339 zrate339))
  (Archive.join
  (Archive.leaf 340 95894 (by decide +kernel) (Sheet.full zgroup340 zmatch340 zrate340))
  (Archive.leaf 341 174102 (by decide +kernel) (Sheet.full zgroup341 zmatch341 zrate341)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf342 : Archive catalogue 342 351 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 342 170070 (by decide +kernel) (Sheet.full zgroup342 zmatch342 zrate342))
  (Archive.leaf 343 166038 (by decide +kernel) (Sheet.full zgroup343 zmatch343 zrate343)))
  (Archive.join
  (Archive.leaf 344 162006 (by decide +kernel) (Sheet.full zgroup344 zmatch344 zrate344))
  (Archive.leaf 345 157974 (by decide +kernel) (Sheet.full zgroup345 zmatch345 zrate345))))
  (Archive.join
  (Archive.join
  (Archive.leaf 346 153942 (by decide +kernel) (Sheet.full zgroup346 zmatch346 zrate346))
  (Archive.leaf 347 149910 (by decide +kernel) (Sheet.full zgroup347 zmatch347 zrate347)))
  (Archive.join
  (Archive.leaf 348 145878 (by decide +kernel) (Sheet.full zgroup348 zmatch348 zrate348))
  (Archive.join
  (Archive.leaf 349 141846 (by decide +kernel) (Sheet.full zgroup349 zmatch349 zrate349))
  (Archive.leaf 350 137814 (by decide +kernel) (Sheet.full zgroup350 zmatch350 zrate350))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
theorem registerFileA : Archive catalogue 0 351 :=
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  kleaf000
  kleaf018)
  (Archive.join
  kleaf036
  (Archive.join
  kleaf054
  kleaf072)))
  (Archive.join
  (Archive.join
  kleaf090
  kleaf108)
  (Archive.join
  kleaf126
  (Archive.join
  kleaf144
  kleaf162))))
  (Archive.join
  (Archive.join
  (Archive.join
  kleaf180
  kleaf198)
  (Archive.join
  kleaf216
  (Archive.join
  kleaf234
  kleaf252)))
  (Archive.join
  (Archive.join
  kleaf270
  kleaf288)
  (Archive.join
  kleaf306
  (Archive.join
  kleaf324
  kleaf342)))))
end Triad.Grid

namespace Triad.Grid

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf351 : Archive catalogue 351 369 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 351 133782 (by decide +kernel) (Sheet.full zgroup351 zmatch351 zrate351))
  (Archive.leaf 352 103895 (by decide +kernel) (Sheet.full zgroup352 zmatch352 zrate352)))
  (Archive.join
  (Archive.leaf 353 99863 (by decide +kernel) (Sheet.full zgroup353 zmatch353 zrate353))
  (Archive.leaf 354 170007 (by decide +kernel) (Sheet.full zgroup354 zmatch354 zrate354))))
  (Archive.join
  (Archive.join
  (Archive.leaf 355 165975 (by decide +kernel) (Sheet.full zgroup355 zmatch355 zrate355))
  (Archive.leaf 356 161943 (by decide +kernel) (Sheet.full zgroup356 zmatch356 zrate356)))
  (Archive.join
  (Archive.leaf 357 157911 (by decide +kernel) (Sheet.full zgroup357 zmatch357 zrate357))
  (Archive.join
  (Archive.leaf 358 153879 (by decide +kernel) (Sheet.full zgroup358 zmatch358 zrate358))
  (Archive.leaf 359 149847 (by decide +kernel) (Sheet.full zgroup359 zmatch359 zrate359))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 360 145815 (by decide +kernel) (Sheet.full zgroup360 zmatch360 zrate360))
  (Archive.leaf 361 141783 (by decide +kernel) (Sheet.full zgroup361 zmatch361 zrate361)))
  (Archive.join
  (Archive.leaf 362 137751 (by decide +kernel) (Sheet.full zgroup362 zmatch362 zrate362))
  (Archive.leaf 363 133719 (by decide +kernel) (Sheet.full zgroup363 zmatch363 zrate363))))
  (Archive.join
  (Archive.join
  (Archive.leaf 364 165912 (by decide +kernel) (Sheet.full zgroup364 zmatch364 zrate364))
  (Archive.leaf 365 161880 (by decide +kernel) (Sheet.full zgroup365 zmatch365 zrate365)))
  (Archive.join
  (Archive.leaf 366 157848 (by decide +kernel) (Sheet.full zgroup366 zmatch366 zrate366))
  (Archive.join
  (Archive.leaf 367 153816 (by decide +kernel) (Sheet.full zgroup367 zmatch367 zrate367))
  (Archive.leaf 368 149784 (by decide +kernel) (Sheet.full zgroup368 zmatch368 zrate368)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf369 : Archive catalogue 369 387 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 369 145752 (by decide +kernel) (Sheet.full zgroup369 zmatch369 zrate369))
  (Archive.leaf 370 141720 (by decide +kernel) (Sheet.full zgroup370 zmatch370 zrate370)))
  (Archive.join
  (Archive.leaf 371 137688 (by decide +kernel) (Sheet.full zgroup371 zmatch371 zrate371))
  (Archive.leaf 372 133656 (by decide +kernel) (Sheet.full zgroup372 zmatch372 zrate372))))
  (Archive.join
  (Archive.join
  (Archive.leaf 373 161817 (by decide +kernel) (Sheet.full zgroup373 zmatch373 zrate373))
  (Archive.leaf 374 157785 (by decide +kernel) (Sheet.full zgroup374 zmatch374 zrate374)))
  (Archive.join
  (Archive.leaf 375 153753 (by decide +kernel) (Sheet.full zgroup375 zmatch375 zrate375))
  (Archive.join
  (Archive.leaf 376 149721 (by decide +kernel) (Sheet.full zgroup376 zmatch376 zrate376))
  (Archive.leaf 377 145689 (by decide +kernel) (Sheet.full zgroup377 zmatch377 zrate377))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 378 141657 (by decide +kernel) (Sheet.full zgroup378 zmatch378 zrate378))
  (Archive.leaf 379 137625 (by decide +kernel) (Sheet.full zgroup379 zmatch379 zrate379)))
  (Archive.join
  (Archive.leaf 380 133593 (by decide +kernel) (Sheet.full zgroup380 zmatch380 zrate380))
  (Archive.leaf 381 157722 (by decide +kernel) (Sheet.full zgroup381 zmatch381 zrate381))))
  (Archive.join
  (Archive.join
  (Archive.leaf 382 153690 (by decide +kernel) (Sheet.full zgroup382 zmatch382 zrate382))
  (Archive.leaf 383 149658 (by decide +kernel) (Sheet.full zgroup383 zmatch383 zrate383)))
  (Archive.join
  (Archive.leaf 384 145626 (by decide +kernel) (Sheet.full zgroup384 zmatch384 zrate384))
  (Archive.join
  (Archive.leaf 385 141594 (by decide +kernel) (Sheet.full zgroup385 zmatch385 zrate385))
  (Archive.leaf 386 137562 (by decide +kernel) (Sheet.full zgroup386 zmatch386 zrate386)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf387 : Archive catalogue 387 405 :=
   (Archive.join
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 387 133530 (by decide +kernel) (Sheet.full zgroup387 zmatch387 zrate387))
  (Archive.leaf 388 153627 (by decide +kernel) (Sheet.full zgroup388 zmatch388 zrate388)))
  (Archive.join
  (Archive.leaf 389 149595 (by decide +kernel) (Sheet.full zgroup389 zmatch389 zrate389))
  (Archive.leaf 390 145563 (by decide +kernel) (Sheet.full zgroup390 zmatch390 zrate390))))
  (Archive.join
  (Archive.join
  (Archive.leaf 391 141531 (by decide +kernel) (Sheet.full zgroup391 zmatch391 zrate391))
  (Archive.leaf 392 137499 (by decide +kernel) (Sheet.full zgroup392 zmatch392 zrate392)))
  (Archive.join
  (Archive.leaf 393 133467 (by decide +kernel) (Sheet.full zgroup393 zmatch393 zrate393))
  (Archive.join
  (Archive.leaf 394 149532 (by decide +kernel) (Sheet.full zgroup394 zmatch394 zrate394))
  (Archive.leaf 395 145500 (by decide +kernel) (Sheet.full zgroup395 zmatch395 zrate395))))))
  (Archive.join
  (Archive.join
  (Archive.join
  (Archive.leaf 396 141468 (by decide +kernel) (Sheet.full zgroup396 zmatch396 zrate396))
  (Archive.leaf 397 137436 (by decide +kernel) (Sheet.full zgroup397 zmatch397 zrate397)))
  (Archive.join
  (Archive.leaf 398 133404 (by decide +kernel) (Sheet.full zgroup398 zmatch398 zrate398))
  (Archive.leaf 399 145437 (by decide +kernel) (Sheet.full zgroup399 zmatch399 zrate399))))
  (Archive.join
  (Archive.join
  (Archive.leaf 400 141405 (by decide +kernel) (Sheet.full zgroup400 zmatch400 zrate400))
  (Archive.leaf 401 137373 (by decide +kernel) (Sheet.full zgroup401 zmatch401 zrate401)))
  (Archive.join
  (Archive.leaf 402 133341 (by decide +kernel) (Sheet.full zgroup402 zmatch402 zrate402))
  (Archive.join
  (Archive.leaf 403 141342 (by decide +kernel) (Sheet.full zgroup403 zmatch403 zrate403))
  (Archive.leaf 404 137310 (by decide +kernel) (Sheet.full zgroup404 zmatch404 zrate404)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem kleaf405 : Archive catalogue 405 409 :=
   (Archive.join
  (Archive.join
  (Archive.leaf 405 133278 (by decide +kernel) (Sheet.full zgroup405 zmatch405 zrate405))
  (Archive.leaf 406 137247 (by decide +kernel) (Sheet.full zgroup406 zmatch406 zrate406)))
  (Archive.join
  (Archive.leaf 407 133215 (by decide +kernel) (Sheet.full zgroup407 zmatch407 zrate407))
  (Archive.leaf 408 133152 (by decide +kernel) (Sheet.full zgroup408 zmatch408 zrate408))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
theorem registerFileB : Archive catalogue 351 409 :=
  (Archive.join
  (Archive.join
  kleaf351
  kleaf369)
  (Archive.join
  kleaf387
  kleaf405))
end Triad.Grid

end A256544ProblemProof
