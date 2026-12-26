import Mathlib
import Conjectures.Collatz.InverseGridSplit.Cumulative
import Conjectures.Collatz.InverseGridSplit.Target

namespace IGRID

theorem uniform_near {k y : ℕ} {ε t : ℝ}
    (hk : 3^10 ≤ k) (hy : Y k y) (hs : 253*scale k ≤ ε)
    (ht : |value k (rem k y) - t| ≤ scale k) :
    |U k y (idx k y) - t| ≤ ε ∧ |U k y (idx k y-1) - (E-t)| ≤ ε := by
  have hr : rem k y < 3^k := Nat.mod_lt _ (by positivity)
  have hh := near_E (H:=rem k y + 3^k) (by omega : 0 < k) (by omega) (by omega)
  have hu := (abs_sub_le _ _ _).trans (add_le_add (top_bound hk hy) ht)
  have hv := (abs_sub_le _ _ _).trans (add_le_add (pair_bound hk hy) hh)
  constructor
  · linarith only [hu,hs,scale_nonneg k]
  · obtain ⟨h₁,h₂⟩ := abs_le.mp hu
    obtain ⟨h₃,h₄⟩ := abs_le.mp hv
    rw [abs_le]
    constructor <;> linarith only [hs,h₁,h₂,h₃,h₄]

theorem threshold {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, 3^10 ≤ k ∧ 253*scale k ≤ ε := by
  obtain ⟨K,hK⟩ := exists_nat_gt (253*Real.exp 4 / ε)
  refine ⟨max K (3^10),fun k hk => ⟨(le_max_right _ _).trans hk,?_⟩⟩
  have hp : 0 < k := by omega
  have hh : 253*Real.exp 4 / ε ≤ k := hK.le.trans (by exact_mod_cast (show K ≤ k by omega))
  rw [scale,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (k:ℝ)),mul_comm ε]
  exact (div_le_iff₀ he).mp hh

end IGRID

theorem Conjectures.Collatz.InverseGridSplit : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); let E := Real.exp (Real.log 3 / Real.log 2); ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k → let m := k ^ 2; let n := m + 2 * k; let Y : ℕ → Prop := fun y => 3 ^ k < y ∧ y < 2 * 3 ^ k ∧ y % 3 ≠ 0; let b : ℕ → ℕ := fun y => 2 ^ (n - m) * y / 3 ^ k; let U : ℕ → ℕ → ℝ := fun y j => let N := ((I n).filter (fun x => Tn n x = y ∧ x / 2 ^ m = j)).card; ((q k * N : ℕ) : ℝ) / (Nat.choose m k : ℝ); let near : ℕ → ℝ → Prop := fun y t => |U y (b y) - t| ≤ ε ∧ |U y (b y - 1) - (E - t)| ≤ ε; (∀ y : ℕ, Y y → (∃ t : ℝ, 1 ≤ t ∧ t ≤ E ∧ near y t) ∧ (∀ j : ℕ, j ≠ b y → j ≠ b y - 1 → U y j ≤ ε)) ∧ (∀ t : ℝ, 1 ≤ t → t ≤ E → ∃ y : ℕ, Y y ∧ near y t))) := by
  intro T Tn I q E ε hε
  obtain ⟨K,hK⟩ := IGRID.threshold hε
  refine ⟨K,?_⟩
  intro k hk hkp m n Y b U near
  obtain ⟨hk',hs⟩ := hK k hk
  have hb (y : ℕ) : b y = IGRID.idx k y := by
    change 2^(k^2+2*k-k^2)*y / 3^k = _
    rw [Nat.add_sub_cancel_left]
    rfl
  have hn {y : ℕ} (hy : Y y) {t : ℝ}
      (ht : |IGRID.value k (IGRID.rem k y) - t| ≤ IGRID.scale k) : near y t := by
    unfold near
    rw [hb]
    exact IGRID.uniform_near hk' hy hs ht
  constructor
  · intro y hy
    obtain ⟨hl,hu⟩ := IGRID.below_E hkp
      (show IGRID.rem k y < 3^k from Nat.mod_lt _ (by positivity))
    refine ⟨⟨_,hl,hu,hn hy (by rw [sub_self,abs_zero];exact IGRID.scale_nonneg k)⟩,?_⟩
    intro j hj hj'
    rw [hb] at hj hj'
    refine (IGRID.outside hk' hy hj hj').trans ?_
    linarith only [hs,IGRID.scale_nonneg k]
  · intro t ht ht'
    obtain ⟨y,hy,hh⟩ := IGRID.realize_value hkp ht ht'
    exact ⟨y,hy,hn hy hh⟩
