import Conjectures.ArxivProblems.BalancedDenseHalf.Block

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH.Large

def ch385 : Chart := (.cutU
  (.cutX
    (.cutU
      (.solve ⟨true, (19/100), false, (0), (7/20)⟩)
      (.solve ⟨true, (19/100), false, (21/100), (2/5)⟩))
    (.cutX
      (.cutG
        (.cutX
          (.cutU
            (.cutG
              (.cutG
                (.cutU
                  (.cutU
                    (.solve ⟨true, (107/625), false, (-1/1000), (0)⟩)
                    (.cutX
                      (.solve ⟨true, (903/5000), false, (0), (2/5)⟩)
                      (.solve ⟨true, (107/625), false, (21/100), (1/20)⟩)))
                  (.cutX
                    (.solve ⟨true, (903/5000), false, (21/100), (2/5)⟩)
                    (.solve ⟨true, (107/625), false, (21/100), (2/5)⟩)))
                (.solve ⟨true, (107/625), false, (21/100), (0)⟩))
              (.solve ⟨false, (107/625), false, (21/100), (0)⟩))
            (.solve ⟨true, (107/625), false, (21/100), (9/20)⟩))
          (.solve ⟨true, (61/400), false, (11/50), (2/5)⟩))
        (.solve ⟨true, (61/400), false, (23/100), (0)⟩))
      (.solve ⟨true, (23/200), false, (23/100), (3/10)⟩)))
  (.cutX
    (.cutG
      (.cutU
        (.solve ⟨true, (19/100), false, (23/100), (9/20)⟩)
        (.solve ⟨false, (19/100), false, (11/50), (3/5)⟩))
      (.cutU
        (.solve ⟨false, (19/100), false, (11/50), (1/2)⟩)
        (.cutU
          (.solve ⟨false, (19/100), false, (11/50), (11/20)⟩)
          (.cutX
            (.cutG
              (.solve ⟨false, (1787/10000), false, (23/100), (3/5)⟩)
              (.solve ⟨false, (211/1250), false, (49/200), (11/20)⟩))
            (.cutU
              (.solve ⟨false, (114/625), false, (1/4), (3/5)⟩)
              (.cutG
                (.solve ⟨false, (1787/10000), false, (49/200), (13/20)⟩)
                (.cutG
                  (.cutU
                    (.solve ⟨false, (903/5000), false, (49/200), (1/2)⟩)
                    (.cutX
                      (.solve ⟨false, (867/5000), false, (49/200), (3/5)⟩)
                      (.cutG
                        (.solve ⟨false, (1759/10000), false, (1/4), (3/5)⟩)
                        .empty)))
                  .empty)))))))
    (.cutX
      (.cutG
        (.cutX
          (.solve ⟨true, (107/625), false, (23/100), (1/2)⟩)
          (.solve ⟨true, (61/400), false, (6/25), (1/2)⟩))
        (.cutU
          (.cutX
            (.solve ⟨true, (107/625), false, (23/100), (2/5)⟩)
            (.solve ⟨true, (61/400), false, (6/25), (9/20)⟩))
          (.cutG
            (.cutX
              (.cutU
                (.solve ⟨true, (107/625), false, (6/25), (9/20)⟩)
                (.cutX
                  (.solve ⟨false, (1787/10000), false, (49/200), (11/20)⟩)
                  (.solve ⟨false, (107/625), false, (49/200), (3/5)⟩)))
              (.solve ⟨true, (61/400), false, (49/200), (1/2)⟩))
            (.cutU
              (.cutX
                (.solve ⟨true, (107/625), false, (49/200), (2/5)⟩)
                (.solve ⟨true, (61/400), false, (49/200), (9/20)⟩))
              (.cutX
                (.cutG
                  (.cutX
                    (.cutU
                      (.solve ⟨false, (903/5000), false, (1/4), (9/20)⟩)
                      (.solve ⟨false, (867/5000), false, (49/200), (11/20)⟩))
                    (.solve ⟨false, (107/625), false, (49/200), (1/2)⟩))
                  (.cutU
                    (.cutX
                      (.solve ⟨false, (903/5000), false, (1/4), (7/20)⟩)
                      (.solve ⟨true, (107/625), false, (1/4), (2/5)⟩))
                    .empty))
                (.cutG
                  (.solve ⟨true, (61/400), false, (1/4), (1/2)⟩)
                  (.cutU
                    (.solve ⟨true, (61/400), false, (1/4), (1/2)⟩)
                    .empty)))))))
      (.solve ⟨true, (23/200), false, (1/4), (1/2)⟩))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
theorem ch385_ok : Chart.valid (77/200) (7/20) (1/2) 0 1 0 (1/3) ch385 = true := by
  decide +kernel

end BDH.Large
