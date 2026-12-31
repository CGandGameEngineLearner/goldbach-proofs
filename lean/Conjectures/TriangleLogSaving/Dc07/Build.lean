import Conjectures.TriangleLogSaving.Dc07.Scopes
import Conjectures.TriangleLogSaving.Dc07.Split
import Conjectures.TriangleLogSaving.Dc07.Exchange
import Conjectures.TriangleLogSaving.Dc07.Funds
import Conjectures.TriangleLogSaving.Da09.Flow

-- The integral layered flow theorem comes from our verified DA09 proof.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lanes

open scoped Topology

open Wdg
variable {K Z N D : ℕ} {X V d δ : ℝ}

theorem construct (g : Site K Z N D X V d δ) (k : ℕ) (hp : 0 < k)
    (hk : k ≤ (gold N).card)
    (hb : (k:ℝ)*128*10^10*(log Z)^3 ≤ sg N*X*min (δ^2) (1/(K:ℝ))) :
    hit N K D k := by
  have G : Grid K Z N D X V d δ :=
    ⟨g, fun _ hj _ hi => (scopes g hj hi).1,
      fun _ hj _ hi => (scopes g hj hi).2,
      fun _ hj _ hi _ hm _ hr _ h1 h2 => apart g hj hi hm hr h1 h2,
      fun _ hj _ hi => corner g hj hi⟩
  obtain ⟨R,hR,hd⟩ := Lad.layers (2*K) (net K Z N V δ) k (funds G k hb)
  exact exchange G k hp hk R hR hd

end Lanes
