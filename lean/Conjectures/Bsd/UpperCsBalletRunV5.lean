import Mathlib
import Conjectures.Bsd.ClosureUpperAssemblyBalletV5

noncomputable section

open Conjectures.Bsd.UpperAssemblyBalletV5.BalletV5
open Conjectures.Bsd.PatchUpperBalletAirV4.BalletV4
open Conjectures.Bsd.ErUpperMegaA.NSA

theorem Conjectures.Bsd.UpperCsBalletRunV5 :
    (Conjectures.Bsd.UpperAssemblyBalletV5.BalletV5.CsBalletRunV5) := by
  intro G κ d q ε V p z K hfit happrox
  refine ⟨fun _ => p.raw.y.base, ?_, ?_, ?_⟩
  · show (V.nd p.raw.y.base p.raw.y.base).val ≤ std 0
    rw [V.nd_self]
    exact le_rfl
  · intro k hk
    exact happrox k hk
  · intro r W hG reach hinit hmono hstep e he
    exact p.vote_coherent r W (fun _ => p.raw.y.base) e he hG reach hinit hmono hstep

