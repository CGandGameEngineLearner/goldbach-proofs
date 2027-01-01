import Mathlib
import Conjectures.Oeis.KimberlingPairedGapDensity.Directory

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis17 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 8704) :
    Covered v certifiedRows 9216 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis18 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 9216) :
    Covered v certifiedRows 9728 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis19 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 9728) :
    Covered v certifiedRows 10240 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis2 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 1024) :
    Covered v certifiedRows 1536 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis20 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 10240) :
    Covered v certifiedRows 10752 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis21 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 10752) :
    Covered v certifiedRows 11264 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis22 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 11264) :
    Covered v certifiedRows 11776 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis23 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 11776) :
    Covered v certifiedRows 12288 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis24 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 12288) :
    Covered v certifiedRows 12800 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps
