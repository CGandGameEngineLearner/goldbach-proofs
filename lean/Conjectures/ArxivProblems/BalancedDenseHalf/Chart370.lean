import Conjectures.ArxivProblems.BalancedDenseHalf.Block

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH.Large

def ch370 : Chart := (.cutX
  (.cutU
    (.cutG
      (.cutU
        (.cutG
          (.cutU
            (.cutU
              (.solve ⟨true, (4/25), false, (0), (0)⟩)
              (.solve ⟨true, (4/25), false, (21/100), (3/20)⟩))
            (.solve ⟨true, (4/25), false, (21/100), (2/5)⟩))
          (.solve ⟨true, (4/25), false, (21/100), (0)⟩))
        (.solve ⟨true, (4/25), false, (11/50), (9/20)⟩))
      (.solve ⟨true, (4/25), false, (23/100), (0)⟩))
    (.cutG
      (.solve ⟨true, (4/25), false, (6/25), (11/20)⟩)
      (.cutU
        (.cutX
          (.solve ⟨true, (7/40), false, (6/25), (9/20)⟩)
          (.solve ⟨true, (4/25), false, (49/200), (9/20)⟩))
        (.cutG
          (.cutX
            (.cutU
              (.solve ⟨true, (7/40), false, (1/4), (9/20)⟩)
              (.cutU
                (.solve ⟨true, (7/40), true, (0), (0)⟩)
                (.cutG
                  (.cutX
                    (.solve ⟨false, (73/400), true, (0), (0)⟩)
                    (.solve ⟨true, (7/40), true, (0), (0)⟩))
                  (.cutG
                    (.cutX
                      (.solve ⟨false, (1817/10000), true, (0), (0)⟩)
                      (.cutU
                        (.solve ⟨true, (7/40), true, (0), (0)⟩)
                        (.solve ⟨false, (7/40), true, (0), (0)⟩)))
                    (.cutX
                      (.cutU
                        (.solve ⟨false, (73/400), true, (0), (0)⟩)
                        (.cutG
                          (.solve ⟨false, (1801/10000), true, (0), (0)⟩)
                          (.solve ⟨false, (1787/10000), true, (0), (0)⟩)))
                      (.cutU
                        (.solve ⟨true, (7/40), true, (0), (0)⟩)
                        (.solve ⟨false, (7/40), true, (0), (0)⟩)))))))
            (.solve ⟨true, (4/25), false, (1/4), (11/20)⟩))
          (.cutU
            (.cutX
              (.solve ⟨true, (7/40), false, (1/4), (9/20)⟩)
              (.solve ⟨true, (4/25), false, (1/4), (9/20)⟩))
            (.cutG
              (.cutX
                (.cutU
                  (.cutG
                    (.solve ⟨true, (7/40), true, (0), (0)⟩)
                    (.cutX
                      (.cutU
                        (.solve ⟨true, (73/400), true, (0), (0)⟩)
                        (.solve ⟨false, (73/400), true, (0), (0)⟩))
                      (.solve ⟨true, (7/40), true, (0), (0)⟩)))
                  (.cutG
                    (.cutX
                      (.cutU
                        (.solve ⟨false, (73/400), true, (0), (0)⟩)
                        (.cutU
                          (.solve ⟨false, (1797/10000), true, (0), (0)⟩)
                          (.cutG
                            (.solve ⟨false, (1773/10000), true, (0), (0)⟩)
                            .empty)))
                      (.cutU
                        (.solve ⟨true, (7/40), true, (0), (0)⟩)
                        (.solve ⟨false, (7/40), true, (0), (0)⟩)))
                    (.cutU
                      (.cutX
                        (.solve ⟨false, (903/5000), true, (0), (0)⟩)
                        (.cutX
                          (.solve ⟨false, (1787/10000), true, (0), (0)⟩)
                          (.solve ⟨true, (7/40), true, (0), (0)⟩)))
                      .empty)))
                (.cutU
                  (.solve ⟨true, (4/25), false, (1/4), (11/20)⟩)
                  (.cutG
                    (.solve ⟨true, (4/25), true, (0), (0)⟩)
                    (.cutU
                      (.solve ⟨true, (4/25), true, (0), (0)⟩)
                      .empty))))
              (.cutU
                (.cutX
                  (.cutG
                    (.cutX
                      (.cutU
                        (.solve ⟨true, (73/400), true, (0), (0)⟩)
                        (.solve ⟨false, (73/400), true, (0), (0)⟩))
                      (.solve ⟨true, (7/40), true, (0), (0)⟩))
                    (.cutU
                      (.cutG
                        (.solve ⟨true, (7/40), true, (0), (0)⟩)
                        .empty)
                      .empty))
                  (.solve ⟨true, (4/25), false, (1/4), (1/2)⟩))
                .empty)))))))
  (.solve ⟨true, (13/100), false, (1/4), (9/20)⟩))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
theorem ch370_ok : Chart.valid (37/100) (11/25) (1/2) 0 1 0 (1/3) ch370 = true := by
  decide +kernel

end BDH.Large
