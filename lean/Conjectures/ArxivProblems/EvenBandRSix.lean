import Mathlib

theorem Conjectures.ArxivProblems.EvenBandRSix : (((Finset.Ioo 2 64).filter (Nat.Coprime 66)).gcd (fun k => Nat.choose 66 k) = 264) := by
  decide
