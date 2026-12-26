import Conjectures.Collatz.InverseSegmentCounts.Product
import Conjectures.Collatz.InverseSegmentCounts.Band

theorem Conjectures.Collatz.InverseSegmentCounts : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ d : ℕ, ∀ m h : ℕ → ℕ, (∀ i < d, 0 < m i ∧ ∃ L : ℕ, 4 ≤ L ∧ h i ≤ 3 ^ (L * (L+1) / 2) ∧ 3 ^ (L+4) * h i ≤ m i) → let a : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, m i; let n := a d; let k := ∑ i ∈ Finset.range d, h i; ∀ y : ℕ, 0 < k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → let U := ((I n).filter (fun x => Tn n x = y ∧ ∀ j < d, ((Finset.Ico (a j) (a (j+1))).filter (fun i => Tn i x % 2 = 1)).card = h j)).card; let V := q k * U * ∏ i ∈ Finset.range d, m i; (∏ i ∈ Finset.range d, (Nat.choose (m i) (h i) * (m i - 13 * h i))) ≤ V ∧ V ≤ ∏ i ∈ Finset.range d, (Nat.choose (m i) (h i) * (m i + 13 * h i)))) := by
  classical
  intro T X I q d m h hv a n k y hk hl hu hz U V
  have he : U = (ISEG.family m h d y).card :=
    congrArg Finset.card (ISEG.band_eq d m h y hl hu)
  have hs : V = ISEG.norm m h d * (ISEG.family m h d y).card := by
    have hf : Branch26.factor (ISEG.size h d) = q k :=
      ite_eq_right (show ISEG.size h d ≠ 0 from hk.ne')
    unfold V
    rw [he,ISEG.norm,hf]
    ring
  rw [hs]
  exact ISEG.product_bound d m h hv y (lt_trans (by positivity) hl) (fun _ => hz)
