import Mathlib
import Conjectures.Oeis.KimberlingPairedGapDensity.Directory

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis0 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 0) :
    Covered v certifiedRows 512 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis1 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 512) :
    Covered v certifiedRows 1024 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis10 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 5120) :
    Covered v certifiedRows 5632 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis11 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 5632) :
    Covered v certifiedRows 6144 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis12 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 6144) :
    Covered v certifiedRows 6656 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis13 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 6656) :
    Covered v certifiedRows 7168 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis14 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 7168) :
    Covered v certifiedRows 7680 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis15 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 7680) :
    Covered v certifiedRows 8192 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps

namespace MatchedGaps
namespace Kimberling.Paired
open Deduced Patterns

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem basis16 {v : ℕ → Prop} (hp : Valid v assumptionTable) (h : Covered v certifiedRows 8192) :
    Covered v certifiedRows 8704 :=
  Ribbon.seed 512 hp h (by decide +kernel)

end Kimberling.Paired
end MatchedGaps
