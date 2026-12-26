import Conjectures.Oeis.A256544Problem.SmallMod
import Conjectures.Oeis.A256544Problem.Medium0
import Conjectures.Oeis.A256544Problem.Meet
import Conjectures.Oeis.A256544Problem.FileA

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad
open Local

theorem finiteMod {m n : ℕ} (hm : 0 < m) (hu : m<938) : Rep m n := by
  by_cases hl : m<120
  · exact smallMod hm hl
  by_cases h : n<38*m
  · exact start hm h
  exact ((medium0.join medium1).join medium2).represent (by omega) hu (by omega)

end Triad

namespace Triad

theorem collection : Grid.Catalogue Grid.catalogue :=
  ⟨Grid.allRows,Grid.registerFileA.join Grid.registerFileB⟩

theorem represent_all (m : ℕ) (hm : 0 < m) (n : ℕ) : Rep m n := by
  by_cases h₁ : m<938
  · exact finiteMod hm h₁
  by_cases h₂ : n<38*m
  · exact start hm h₂
  exact Grid.far collection (by omega) (by omega)

end Triad

end A256544ProblemProof
