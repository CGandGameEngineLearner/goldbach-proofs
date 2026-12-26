import Conjectures.Oeis.A153330Goal3.Middle.Sift0
import Conjectures.Oeis.A153330Goal3.Middle.Sift1
import Conjectures.Oeis.A153330Goal3.Middle.Sift2
import Conjectures.Oeis.A153330Goal3.Middle.Sift3
import Conjectures.Oeis.A153330Goal3.Middle.Sift4
import Conjectures.Oeis.A153330Goal3.Middle.Sift5
import Conjectures.Oeis.A153330Goal3.Middle.Sift6
import Conjectures.Oeis.A153330Goal3.Middle.Sift7
import Conjectures.Oeis.A153330Goal3.Middle.Sift8
import Conjectures.Oeis.A153330Goal3.Middle.Sift9
import Conjectures.Oeis.A153330Goal3.Middle.Sift10
import Conjectures.Oeis.A153330Goal3.Middle.Sift11
import Conjectures.Oeis.A153330Goal3.Middle.Sift12
import Conjectures.Oeis.A153330Goal3.Middle.Sift13
import Conjectures.Oeis.A153330Goal3.Middle.Sift14
import Conjectures.Oeis.A153330Goal3.Middle.Sift15
import Conjectures.Oeis.A153330Goal3.Middle.Sift16
import Conjectures.Oeis.A153330Goal3.Middle.Sift17
import Conjectures.Oeis.A153330Goal3.Middle.Sift18
import Conjectures.Oeis.A153330Goal3.Middle.Sift19
import Conjectures.Oeis.A153330Goal3.Middle.Sift20
import Conjectures.Oeis.A153330Goal3.Middle.Sift21
import Conjectures.Oeis.A153330Goal3.Middle.Sift22
import Conjectures.Oeis.A153330Goal3.Middle.Sift23
import Conjectures.Oeis.A153330Goal3.Middle.Sift24
import Conjectures.Oeis.A153330Goal3.Middle.Sift25
import Conjectures.Oeis.A153330Goal3.Middle.Sift26
import Conjectures.Oeis.A153330Goal3.Middle.Sift27
import Conjectures.Oeis.A153330Goal3.Middle.Sift28
import Conjectures.Oeis.A153330Goal3.Middle.Sift29
import Conjectures.Oeis.A153330Goal3.Middle.Sift30

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Mid

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem checked : inspect 21 ⟨0,0,0,0⟩ = true :=
  (fork 20 ⟨0,0,0,0⟩
  (show Done 20 ⟨1,0,0,0⟩ from ⟨by decide +kernel⟩)
  (fork 19 ⟨1,1,1,2⟩
   (show Done 19 ⟨2,1,1,1⟩ from ⟨by decide +kernel⟩)
   (fork 18 ⟨2,3,2,8⟩
    (fork 17 ⟨3,3,2,4⟩
     (show Done 17 ⟨4,3,2,2⟩ from ⟨by decide +kernel⟩)
     (fork 16 ⟨4,11,3,20⟩
      (show Done 16 ⟨5,11,3,10⟩ from ⟨by decide +kernel⟩)
      (fork 15 ⟨5,27,4,71⟩
       (fork 14 ⟨6,27,5,107⟩
        (fork 13 ⟨7,27,6,161⟩
         (fork 12 ⟨8,27,7,242⟩
          done0
          (fork 11 ⟨9,283,8,3644⟩
           done1
           done2))
         done3)
        done4)
       done5)))
    (fork 17 ⟨3,7,3,26⟩
     (fork 16 ⟨4,7,3,13⟩
      (fork 15 ⟨5,7,4,20⟩
       done6
       (fork 14 ⟨6,39,5,152⟩
        done7
        (fork 13 ⟨7,103,6,593⟩
         (fork 12 ⟨8,103,7,890⟩
          done8
          (fork 11 ⟨9,359,8,4616⟩
           done9
           done10))
         done11)))
      (show Done 16 ⟨5,23,3,20⟩ from ⟨by decide +kernel⟩))
     (fork 16 ⟨4,15,4,80⟩
      (fork 15 ⟨5,15,4,40⟩
       (show Done 15 ⟨6,15,4,20⟩ from ⟨by decide +kernel⟩)
       (fork 14 ⟨6,47,5,182⟩
        done12
        (fork 13 ⟨7,111,6,638⟩
         done13
         (fork 12 ⟨8,239,7,2051⟩
          (fork 11 ⟨9,239,8,3077⟩
           done14
           done15)
          done16))))
      (fork 15 ⟨5,31,5,242⟩
       (fork 14 ⟨6,31,5,121⟩
        (fork 13 ⟨7,31,6,182⟩
         done17
         (fork 12 ⟨8,159,7,1367⟩
          (fork 11 ⟨9,159,8,2051⟩
           done18
           done19)
          done20))
        (show Done 14 ⟨7,95,5,182⟩ from ⟨by decide +kernel⟩))
       (fork 14 ⟨6,63,6,728⟩
        (fork 13 ⟨7,63,6,364⟩
         (show Done 13 ⟨8,63,6,182⟩ from ⟨by decide +kernel⟩)
         (fork 12 ⟨8,191,7,1640⟩
          done21
          (fork 11 ⟨9,447,8,5741⟩
           done22
           done23)))
        (fork 13 ⟨7,127,7,2186⟩
         (fork 12 ⟨8,127,7,1093⟩
          (fork 11 ⟨9,127,8,1640⟩
           done24
           done25)
          (show Done 12 ⟨9,383,7,1640⟩ from ⟨by decide +kernel⟩))
         (fork 12 ⟨8,255,8,6560⟩
          (fork 11 ⟨9,255,8,3280⟩
           done26
           done27)
          (fork 11 ⟨9,511,9,19682⟩
           done28
           (fork 10 ⟨10,1023,10,59048⟩
            done29
            done30))))))))))).ok
end Strata.Mid

end A153330Goal3Proof
