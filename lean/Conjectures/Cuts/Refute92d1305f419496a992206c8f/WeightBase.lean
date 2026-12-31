import Conjectures.Cuts.Refute92d1305f419496a992206c8f.BridgeBase
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Base

-- These weights use our verified GR05 prime and roughness conventions.
open Finset Real
noncomputable section
namespace AsymG
open Crown

def shifted (n D x : ℕ) := pw x * rough n (x+D)
def phi (n D x : ℕ) := cash n * rough n x * rough n (x+D)
def psi (n x : ℕ) := cash n * rough n x
def model (n D : ℕ) (d : ℤ) := corr (J n D) (band n) (phi n D) (psi n) d

end AsymG
