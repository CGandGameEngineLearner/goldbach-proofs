import Conjectures.ArxivProblems.BalancedDenseHalf.Block

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH.Large

def ch380 : Chart := (.cutX
  (.cutU
    (.cutG
      (.cutX
        (.cutU
          (.cutG
            (.cutU
              (.cutG
                (.cutU
                  (.solve ⟨true, (69/400), false, (-1/1000), (0)⟩)
                  (.cutX
                    (.cutG
                      (.cutU
                        (.solve ⟨true, (453/2500), false, (0), (2/5)⟩)
                        (.cutX
                          (.solve ⟨true, (116/625), false, (0), (9/20)⟩)
                          (.solve ⟨true, (453/2500), false, (21/100), (2/5)⟩)))
                      (.solve ⟨true, (453/2500), false, (21/100), (0)⟩))
                    (.solve ⟨true, (69/400), false, (21/100), (1/10)⟩)))
                (.solve ⟨false, (69/400), false, (0), (0)⟩))
              (.solve ⟨true, (69/400), false, (21/100), (2/5)⟩))
            (.solve ⟨false, (69/400), false, (21/100), (0)⟩))
          (.solve ⟨true, (69/400), false, (11/50), (9/20)⟩))
        (.solve ⟨true, (31/200), false, (11/50), (2/5)⟩))
      (.solve ⟨true, (31/200), false, (23/100), (0)⟩))
    (.cutG
      (.cutX
        (.solve ⟨true, (69/400), false, (23/100), (1/2)⟩)
        (.solve ⟨true, (31/200), false, (6/25), (1/2)⟩))
      (.cutU
        (.cutX
          (.solve ⟨true, (69/400), false, (6/25), (2/5)⟩)
          (.solve ⟨true, (31/200), false, (6/25), (9/20)⟩))
        (.cutG
          (.cutX
            (.cutU
              (.solve ⟨true, (69/400), false, (49/200), (9/20)⟩)
              (.cutU
                (.solve ⟨true, (69/400), false, (1/4), (11/20)⟩)
                (.cutX
                  (.solve ⟨false, (1787/10000), false, (1/4), (3/5)⟩)
                  (.solve ⟨false, (69/400), false, (1/4), (13/20)⟩))))
            (.solve ⟨true, (31/200), false, (49/200), (11/20)⟩))
          (.cutU
            (.cutX
              (.solve ⟨true, (69/400), false, (49/200), (9/20)⟩)
              (.solve ⟨true, (31/200), false, (1/4), (9/20)⟩))
            (.cutX
              (.cutG
                (.cutU
                  (.cutX
                    (.solve ⟨false, (453/2500), false, (1/4), (1/2)⟩)
                    (.solve ⟨true, (69/400), false, (1/4), (9/20)⟩))
                  (.cutX
                    (.cutU
                      (.solve ⟨false, (903/5000), true, (0), (0)⟩)
                      (.cutG
                        (.solve ⟨false, (1759/10000), false, (1/4), (3/5)⟩)
                        .empty))
                    (.cutX
                      (.solve ⟨false, (867/5000), false, (1/4), (11/20)⟩)
                      (.solve ⟨false, (69/400), false, (1/4), (11/20)⟩))))
                (.cutU
                  (.cutX
                    (.solve ⟨false, (453/2500), false, (1/4), (2/5)⟩)
                    (.solve ⟨true, (69/400), false, (1/4), (9/20)⟩))
                  .empty))
              (.cutG
                (.solve ⟨true, (31/200), false, (1/4), (11/20)⟩)
                (.cutU
                  (.solve ⟨true, (31/200), false, (1/4), (1/2)⟩)
                  .empty))))))))
  (.solve ⟨true, (3/25), false, (49/200), (9/20)⟩))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
theorem ch380_ok : Chart.valid (19/50) (43/100) (1/2) 0 1 0 (1/3) ch380 = true := by
  decide +kernel

end BDH.Large
