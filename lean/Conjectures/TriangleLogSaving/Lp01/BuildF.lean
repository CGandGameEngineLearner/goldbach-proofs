import Conjectures.TriangleLogSaving.Lp01.BuildFAux
import Conjectures.TriangleLogSaving.Lp01.Blocks

namespace LP01

theorem buildF (_hw : ∀ i, w i ∈ I) (_hl : ∀ i, readAt (w i) = probe i)
    (he : ∀ i, ∀ B Y : Finset ℕ, B ⊆ A → Y ⊆ A → same B Y →
      (b B (w i) = b Y (w i) ↔ p B (probe i) = p Y (probe i))) :
    ∃ F : Finset (Finset ℕ), F.card ≤ 4692 ∧ (∀ Y ∈ F, Y ⊆ A) ∧
      (∀ J : Finset ℕ, J ⊆ A → J.card ≤ 12 →
        ∃ Y ∈ F, ∃ B ∈ F, same Y B ∧ Y ∩ J = B ∩ J ∧ G Y ≠ G B) ∧
      (∀ U : Finset ℕ, U ⊆ I → ok F U → 12 ≤ U.card) ∧
      ok F probes ∧
      ∃ B Y : Finset ℕ, B ⊆ A ∧ Y ⊆ A ∧ B ∉ F ∧ Y ∉ F ∧ same B Y ∧
        (∀ i, p B (probe i) = p Y (probe i)) ∧ G B = G Y + 2 :=
  buildFAux he pair0 pair1 pair2 pair3 pair4 pair5 pair6 pair7
    pair8 pair9 pair10 pair11 cross0 cross1 cross2 cross3 escapePair

end LP01
