import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Lattice.Fold

private def colT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def colTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => colT y) k
private def colO (t x : ℕ) : Finset ℕ := (Finset.range t).filter (fun i => colTn i x % 2 = 1)
private def colM (A x : ℕ) : ℕ := (Finset.range A).sup (fun i => colTn i x)

private lemma colT_pos {y : ℕ} (hy : 1 ≤ y) : 1 ≤ colT y := by
  unfold colT; split <;> omega

private lemma colTn_pos {x : ℕ} (hx : 1 ≤ x) : ∀ t : ℕ, 1 ≤ colTn t x
  | 0 => hx
  | t + 1 => colT_pos (colTn_pos hx t)

theorem Conjectures.Collatz.PeakExtrema : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => x ≥ 1 ∧ A > 0 ∧ Tn A x = x ∧ (∀ j : ℕ, 0 < j → j < A → Tn j x ≠ x); let M : ℕ → ℕ → ℕ := fun A x => (Finset.range A).sup (fun i => Tn i x); ∀ x A : ℕ, C x A → (∀ i < A, x ≤ Tn i x) → x % 2 = 1 ∧ 2 * M A x = 3 * ((O A x).sup (fun i => Tn i x)) + 1)) := by
  dsimp only
  intro x A ⟨hx1, hA0, hret, _⟩ hmin
  change colTn A x = x at hret
  have hmin' : ∀ i < A, x ≤ colTn i x := hmin
  have hnext : ∀ i < A, colT (colTn i x) ≤ colM A x := by
    intro i hi
    have hsucc : colT (colTn i x) = colTn (i + 1) x := rfl
    rw [hsucc]
    by_cases hlt : i + 1 < A
    · exact Finset.le_sup (f := fun j => colTn j x) (Finset.mem_range.mpr hlt)
    · have heq : i + 1 = A := by omega
      rw [heq, hret]
      exact Finset.le_sup (f := fun j => colTn j x) (Finset.mem_range.mpr hA0)
  have hxodd : x % 2 = 1 := by
    by_contra hne
    have hev : x % 2 = 0 := by omega
    have h1 : colTn 1 x = x / 2 := by change colT x = x / 2; unfold colT; rw [if_pos hev]
    by_cases hA1 : A = 1
    · subst hA1; rw [h1] at hret; omega
    · have hle := hmin' 1 (by omega)
      rw [h1] at hle; omega
  refine ⟨hxodd, ?_⟩
  have h0inO : 0 ∈ colO A x := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hA0, hxodd⟩
  have hMpos : 1 ≤ colM A x := le_trans hx1 (Finset.le_sup (f := fun j => colTn j x) (Finset.mem_range.mpr hA0))
  -- Find i0 < A achieving colM A x
  have hneR : (Finset.range A).Nonempty := ⟨0, Finset.mem_range.mpr hA0⟩
  obtain ⟨i0, hi0mem, hi0eq⟩ := Finset.exists_mem_eq_sup (Finset.range A) hneR (fun j => colTn j x)
  have hi0 : i0 < A := Finset.mem_range.mp hi0mem
  -- Predecessor index p < A such that colT (colTn p x) = colTn i0 x = colM A x
  let p := if i0 = 0 then A - 1 else i0 - 1
  have hp : p < A := by dsimp [p]; split <;> omega
  have hTp : colT (colTn p x) = colM A x := by
    unfold colM; rw [hi0eq]
    dsimp [p]
    split
    · rename_i h0
      subst h0
      have hA : (A - 1) + 1 = A := by omega
      change colTn ((A - 1) + 1) x = colTn 0 x
      rw [hA, hret]; rfl
    · rename_i h0
      have hi : (i0 - 1) + 1 = i0 := by omega
      change colTn ((i0 - 1) + 1) x = colTn i0 x
      rw [hi]
  have hp_le : colTn p x ≤ colM A x :=
    Finset.le_sup (f := fun j => colTn j x) (Finset.mem_range.mpr hp)
  have hp_odd : colTn p x % 2 = 1 := by
    by_contra hne
    have hev : colTn p x % 2 = 0 := by omega
    have h1 : colT (colTn p x) = colTn p x / 2 := by unfold colT; rw [if_pos hev]
    rw [h1] at hTp
    omega
  have h2M_eq : 2 * colM A x = 3 * colTn p x + 1 := by
    have h1 : colT (colTn p x) = (3 * colTn p x + 1) / 2 := by unfold colT; rw [if_neg (by omega)]
    rw [h1] at hTp
    omega
  have hp_inO : p ∈ colO A x := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hp_odd⟩
  have hle1 : 2 * colM A x ≤ 3 * ((colO A x).sup (fun i => colTn i x)) + 1 := by
    have hsup : colTn p x ≤ (colO A x).sup (fun i => colTn i x) :=
      Finset.le_sup (f := fun i => colTn i x) hp_inO
    omega
  -- Reverse inequality: get j0 in colO A x achieving Mo
  obtain ⟨j0, hj0mem, hj0eq⟩ := Finset.exists_mem_eq_sup (colO A x) ⟨0, h0inO⟩ (fun i => colTn i x)
  have hj0 : j0 < A := Finset.mem_range.mp (Finset.mem_filter.mp hj0mem).1
  have hj0odd : colTn j0 x % 2 = 1 := (Finset.mem_filter.mp hj0mem).2
  have hTj0 : colT (colTn j0 x) = (3 * colTn j0 x + 1) / 2 := by unfold colT; rw [if_neg (by omega)]
  have hj0_le : colT (colTn j0 x) ≤ colM A x := hnext j0 hj0
  rw [hTj0] at hj0_le
  have hle2 : 3 * ((colO A x).sup (fun i => colTn i x)) + 1 ≤ 2 * colM A x := by
    rw [hj0eq]
    omega
  change 2 * colM A x = 3 * ((colO A x).sup (fun i => colTn i x)) + 1
  omega
