import Conjectures.TriangleLogSaving.Gq03.Petals

-- Uses our GQ10 Board construction, adapted from GQ05, GL06 and GR05.
namespace StarAP
open Finset

theorem mainGood {N h r x : ℕ} (hx : rowOK N (unit h r) r 0 x) : center N (unit h r) x := by
  simpa using (hx 0 (by simp [offs])).1

private theorem auxReady {N h r : ℕ} {t : Picks}
    (ht : ∀ i : Fin 5, rowOK N (unit h r) r (Fin.natAdd 4 i) (t i))
    (x : ℤ) (hx : x ∈ auxSet (unit h r) t) :
    center N (unit h r) x ∧ x % 5 = 1 := by
  have good (i : Fin 5) (hi : i ≠ 0) (j : ℤ) (hj : j ∈ offs (Fin.natAdd 4 i)) :
      center N (unit h r) ((t i:ℤ)+j*r) ∧ ((t i:ℤ)+j*r) % 5 = 1 := by
    have he : Fin.natAdd 4 i ≠ 4 := by fin_cases i <;> first | decide | exact (hi rfl).elim
    simpa only [ite_eq_right he] using ht i j hj
  have hd1 : D (unit h r) 1 = r := rfl
  have hd2 : D (unit h r) 1 + D (unit h r) 2 = 11*(r:ℤ) := by
    change (r:ℤ)+10*r = _
    ring
  have hd3 : 2*D (unit h r) 3 = 200*(r:ℤ) := by
    change 2*(100*(r:ℤ)) = _
    ring
  simp only [auxSet, mem_insert, mem_singleton, hd2, hd3] at hx
  simp only [hd1] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa using good 1 (by decide) 0 (by decide)
  · simpa using good 1 (by decide) 1 (by decide)
  · simpa using good 2 (by decide) 1 (by decide)
  · exact good 2 (by decide) 11 (by decide)
  · simpa using good 3 (by decide) 0 (by decide)
  · exact good 3 (by decide) 11 (by decide)
  · simpa using good 4 (by decide) 0 (by decide)
  · exact good 4 (by decide) 200 (by decide)

theorem ready {N h r m : ℕ} {U : USet} {t : Picks} (hc : chart 3000 N h r)
    (hd : Dry N m (unit h r) U t)
    (hu : ∀ i : Fin 4, ∀ x ∈ U i,
      rowOK N (unit h r) r i.castSucc.castSucc.castSucc.castSucc.castSucc x)
    (ht : ∀ i : Fin 5, rowOK N (unit h r) r (Fin.natAdd 4 i) (t i))
    (ho : ∀ b : ℤ, (∀ x ∈ U 0, 0 < (x:ℤ)+b ∧ (x:ℤ)+b ≤ H (unit h r)+S (unit h r) ∧
     Real.sqrt (Real.log ((H (unit h r) + S (unit h r) : ℤ) : ℝ)) < Real.log ((x:ℤ)+b).toNat.minFac) → b ∈ rest (unit h r)) :
    Ready N m (unit h r) U t := by
  have anchor : center N (unit h r) (t 0) ∧ (t 0:ℤ) % 5 = 4 := by
    simpa using ht 0 0 (by decide)
  have good (x : ℤ) (hx : x ∈ core (unit h r) U t) :
      center N (unit h r) x ∧ x % 5 = 1 := by
    rcases mem_union.mp hx with hm | ha
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
      have hz : (0:ℤ) ∈ offs i.castSucc.castSucc.castSucc.castSucc.castSucc := by
        fin_cases i <;> decide
      have he : i.castSucc.castSucc.castSucc.castSucc.castSucc ≠ 4 := by fin_cases i <;> decide
      simpa [he] using hu i y hi 0 hz
    exact auxReady ht x ha
  obtain ⟨_,_,_,_,hh,hr⟩ := hc
  refine ⟨hd, ?_, ?_, anchor.2, fun x hx => (good x hx).2, ?_, ho⟩
  · change ((h:ℤ)+1000*r) % 2 = 0
    omega
  · intro i
    fin_cases i <;> simp [D, unit] <;> omega
  · intro x hx
    rcases mem_insert.mp hx with rfl | he
    · exact anchor.1
    exact (good x he).1

end StarAP
