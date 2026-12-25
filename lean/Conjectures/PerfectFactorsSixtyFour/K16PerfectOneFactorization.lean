import Mathlib

/- Fifteen cyclic translates of a starter on the first fifteen vertices.
Each nibble of M stores one neighbour. For each ordered pair of distinct
colours, H records the position on the alternating cycle starting at 15.
The kernel checks that every other vertex has a lower neighbour. -/
namespace CycleWitnessSixteen
private def neighbour (i : Fin 15) (x : Fin 16) : Fin 16 :=
  ⟨((0xef85716db9c340a2d1f74605ca8b23e9c80f635e4b97a12dbc7ef524d3a86901a0b6df413c29758e9dea5cf302b1864786cd94bf2e1a0753725bc83af1d09e646314ab729f0ce8d5542039a618febd7c4b31e289507fdac635a20d1784e6fc9b2a491ec0673d5fb8179380dbe562c4fa096827ecad451b3f : ℕ) >>> (4 * (16 * i.val + x.val))) % 16, Nat.mod_lt _ (by decide)⟩

private def height (i j : Fin 15) (x : Fin 16) : ℕ :=
  ((0x1fca35eb4d98726013fb7d2ace9856401d2f48ce93ba75601c5bf7da64893e20128a7f3be954d6c01ed4a3f52c986b701bde96af7c452830194cbe8df5327a601be478a59f23c6d01d527bc3a4fe86901936ac87d2ef4b501c8427d569baf3e01593e64278bacfd0146db25c3789eaf0f146db25c3789ea0000000000000000061fca35eb4d98720413fb7d2ace9856061d2f48ce93ba75021c5bf7da64893e0c128a7f3be954d6071ed4a3f52c986b031bde96af7c452806194cbe8df5327a0d1be478a59f23c6091d527bc3a4fe86051936ac87d2ef4b0e1c8427d569baf30d1593e64278bacf0fd1593e64278bac0af146db25c3789e00000000000000000261fca35eb4d98706413fb7d2ace9850561d2f48ce93ba70e21c5bf7da6489306c128a7f3be954d0b71ed4a3f52c9860831bde96af7c4520a6194cbe8df532706d1be478a59f23c0691d527bc3a4fe80b51936ac87d2ef403e1c8427d569baf0f3e1c8427d569ba0cfd1593e64278ba0eaf146db25c3789000000000000000007261fca35eb4d98056413fb7d2ace9807561d2f48ce93ba03e21c5bf7da64890d6c128a7f3be95406b71ed4a3f52c9802831bde96af7c4507a6194cbe8df5320c6d1be478a59f2308691d527bc3a4fe04b51936ac87d2ef0f4b51936ac87d2e0af3e1c8427d569b0acfd1593e64278b09eaf146db25c3780000000000000000087261fca35eb4d90856413fb7d2ace90a7561d2f48ce93b093e21c5bf7da64804d6c128a7f3be95086b71ed4a3f52c9052831bde96af7c4027a6194cbe8df5303c6d1be478a59f20e8691d527bc3a4f0fe8691d527bc3a40ef4b51936ac87d20baf3e1c8427d5690bacfd1593e64278089eaf146db25c3700000000000000000987261fca35eb4d09856413fb7d2ace0ba7561d2f48ce930893e21c5bf7da64054d6c128a7f3be90986b71ed4a3f52c0452831bde96af7c0327a6194cbe8df5023c6d1be478a59f0f23c6d1be478a5904fe8691d527bc3a02ef4b51936ac87d09baf3e1c8427d5608bacfd1593e64270789eaf146db25c300000000000000000d987261fca35eb40e9856413fb7d2ac03ba7561d2f48ce904893e21c5bf7da60954d6c128a7f3be0c986b71ed4a3f520c452831bde96af705327a6194cbe8df0f5327a6194cbe8d09f23c6d1be478a50a4fe8691d527bc30d2ef4b51936ac87069baf3e1c8427d5078bacfd1593e64203789eaf146db25c000000000000000004d987261fca35eb0ce9856413fb7d2a093ba7561d2f48ce064893e21c5bf7da0e954d6c128a7f3b02c986b71ed4a3f507c452831bde96af0f7c452831bde96a0df5327a6194cbe8059f23c6d1be478a03a4fe8691d527bc07d2ef4b51936ac80569baf3e1c8427d0278bacfd1593e640c3789eaf146db2500000000000000000b4d987261fca35e0ace9856413fb7d20e93ba7561d2f48c0a64893e21c5bf7d0be954d6c128a7f3052c986b71ed4a3f0f52c986b71ed4a30af7c452831bde9608df5327a6194cbe0a59f23c6d1be4780c3a4fe8691d527b087d2ef4b51936ac0d569baf3e1c842704278bacfd1593e605c3789eaf146db200000000000000000eb4d987261fca3502ace9856413fb7d0ce93ba7561d2f480da64893e21c5bf703be954d6c128a7f0f3be954d6c128a703f52c986b71ed4a06af7c452831bde90e8df5327a6194cb08a59f23c6d1be470bc3a4fe8691d5270c87d2ef4b51936a07d569baf3e1c842064278bacfd1593e025c3789eaf146db000000000000000005eb4d987261fca30d2ace9856413fb708ce93ba7561d2f407da64893e21c5bf0f7da64893e21c5b07f3be954d6c128a0a3f52c986b71ed4096af7c452831bde0be8df5327a6194c078a59f23c6d1be407bc3a4fe8691d520ac87d2ef4b51936027d569baf3e1c840e64278bacfd15930b25c3789eaf146d0000000000000000035eb4d987261fca07d2ace9856413fb048ce93ba7561d2f0f48ce93ba7561d20bf7da64893e21c50a7f3be954d6c12804a3f52c986b71ed0e96af7c452831bd0cbe8df5327a61940478a59f23c6d1be027bc3a4fe8691d506ac87d2ef4b51930427d569baf3e1c803e64278bacfd1590db25c3789eaf14600000000000000000a35eb4d987261fc0b7d2ace9856413f0fb7d2ace985641302f48ce93ba7561d05bf7da64893e21c08a7f3be954d6c120d4a3f52c986b71e0de96af7c452831b04cbe8df5327a6190e478a59f23c6d1b0527bc3a4fe8691d036ac87d2ef4b51908427d569baf3e1c093e64278bacfd1506db25c3789eaf1400000000000000000ca35eb4d987261f0fca35eb4d98726103fb7d2ace9856410d2f48ce93ba75610c5bf7da64893e21028a7f3be954d6c10ed4a3f52c986b710bde96af7c452831094cbe8df5327a610be478a59f23c6d10d527bc3a4fe86910936ac87d2ef4b510c8427d569baf3e10593e64278bacfd1046db25c3789eaf10000000000000000 : ℕ) >>> (4 * (16 * (15 * i.val + j.val) + x.val))) % 16

set_option maxHeartbeats 0 in
private theorem first : ∀ i x, neighbour i (neighbour i x) = x ∧ neighbour i x ≠ x := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem edge : ∀ x y, x ≠ y →
    ∃ i, neighbour i x = y ∧ ∀ j, neighbour j x = y → j = i := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem falls : ∀ i j, i ≠ j → ∀ x : Fin 16, x ≠ 15 →
    height i j (neighbour i x) < height i j x ∨ height i j (neighbour j x) < height i j x := by
  decide +kernel

private theorem fixed (i j : Fin 15) (h : i ≠ j) (c : Fin 16 → Bool)
    (hi : ∀ x, c (neighbour i x) = c x) (hj : ∀ x, c (neighbour j x) = c x)
    (x : Fin 16) : c x = c 15 := by
  by_cases hx : x = 15
  · rw [hx]
  · rcases falls i j h x hx with hlt | hlt
    · exact (hi x).symm.trans (fixed i j h c hi hj (neighbour i x))
    · exact (hj x).symm.trans (fixed i j h c hi hj (neighbour j x))
termination_by height i j x
decreasing_by all_goals assumption

end CycleWitnessSixteen

open CycleWitnessSixteen

theorem Conjectures.PerfectFactorsSixtyFour.K16PerfectOneFactorization : (∃ m : Fin 15 → Fin 16 → Fin 16, (∀ i x, m i (m i x) = x ∧ m i x ≠ x) ∧ (∀ x y, x ≠ y → ∃ i, m i x = y ∧ ∀ j, m j x = y → j = i) ∧ (∀ i j, i ≠ j → ∀ c : Fin 16 → Bool, (∀ x, c (m i x) = c x) → (∀ x, c (m j x) = c x) → ∀ x y, c x = c y)) := by
  refine ⟨neighbour, first, edge, ?_⟩
  intro i j h c hi hj x y
  exact (fixed i j h c hi hj x).trans (fixed i j h c hi hj y).symm
