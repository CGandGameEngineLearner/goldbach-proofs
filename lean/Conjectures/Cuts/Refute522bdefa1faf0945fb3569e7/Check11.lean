import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 780000000 in
lemma root11 : ([16,17,18] : List ℕ).all goodRoot = true := by
  decide +kernel

end KAO
