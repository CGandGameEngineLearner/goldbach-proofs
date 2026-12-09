import B23ShoulderGeometry

/-! Finite error accounting on the two original bands. -/
namespace B23ShoulderAssembly

open Finset B23ShoulderSigned B23ShoulderRecords B23ShoulderEnumeration
  B23ShoulderCandidates B23ShoulderGeometry
open scoped BigOperators Classical
noncomputable section

def pairWeight (n : ℕ) (r : Row × Row) : ℂ :=
  rowWeight (cutoff n) r.1 * rowWeight (cutoff n) r.2

def targetPairs (n : ℕ) (s t : Finset Row) : Finset (Row × Row) :=
  (s ×ˢ t).filter fun r => physical r.1+physical r.2=n

private theorem fullCircle_as_pairs (n : ℕ) (s t : Finset Row) :
    block n (cutoff n) (fun h => if h=0 then 1 else 0) s t =
      ∑ r ∈ targetPairs n s t, pairWeight n r := by
  unfold block
  rw [← sum_product s t (fun r => term n (cutoff n) (fun h => if h=0 then 1 else 0) r.1 r.2)]
  rw [targetPairs,sum_filter]
  apply sum_congr rfl
  intro r _
  unfold term pairWeight
  have he : (physical r.1:ℤ)+(physical r.2:ℤ)-(n:ℤ) = 0 ↔
      physical r.1+physical r.2=n := by
    rw [sub_eq_zero,← Nat.cast_add]
    exact Nat.cast_inj
  by_cases h : physical r.1+physical r.2=n
  · simp only [h,he,ite_true,mul_one]
  · simp only [h,he,ite_false,mul_zero]

def orientedTargetPairs (dir : Direction) (L R : ℕ × ℕ) (α : ℝ) (k n : ℕ) :
    Finset (Row × Row) :=
  (targetPairs n (rows n L.1 L.2 (cutoff n)) (rows n R.1 R.2 (cutoff n))).filter
    fun r => marked α k n r.1.1 ∧ (dir = .reversed → ¬marked α k n r.2.1)

def truePrimes (r : Row × Row) : Prop := r.1.2.Prime ∧ r.2.2.Prime

def primePowerError (dir : Direction) (L R : ℕ × ℕ) (α : ℝ) (k n : ℕ) : ℂ :=
  ∑ r ∈ (orientedTargetPairs dir L R α k n).filter (fun r => ¬truePrimes r), pairWeight n r

def squareError (dir : Direction) (L R : ℕ × ℕ) (α : ℝ) (k n : ℕ) : ℂ :=
  ∑ r ∈ (orientedTargetPairs dir L R α k n).filter
    (fun r => truePrimes r ∧ rowLargeSquare α n r.1.1), pairWeight n r

theorem mark_split_prime_and_square (dir : Direction) (L R : ℕ × ℕ) (α : ℝ) (k n : ℕ) :
    (∑ r ∈ orientedTargetPairs dir L R α k n, pairWeight n r) =
      (∑ r ∈ markedPrimePairs dir L R α k n, pairWeight n r) +
        primePowerError dir L R α k n + squareError dir L R α k n := by
  let A := orientedTargetPairs dir L R α k n
  let S (r : Row × Row) := rowLargeSquare α n r.1.1
  have hA : markedPrimePairs dir L R α k n = (A.filter truePrimes).filter (fun r => ¬S r) := by
    ext r
    simp only [markedPrimePairs,A,orientedTargetPairs,targetPairs,truePrimes,S,mem_filter]
    tauto
  rw [hA,primePowerError,squareError]
  change (∑ r ∈ A, pairWeight n r) = _
  rw [← sum_filter_add_sum_filter_not A truePrimes (pairWeight n)]
  rw [← sum_filter_add_sum_filter_not (A.filter truePrimes) S (pairWeight n)]
  rw [filter_filter]
  abel

def independentWindowSum (dir : Direction) (L R : ℕ × ℕ) (α : ℝ) (k n i j : ℕ)
    (δ Cβ η E : ℝ) : ℂ :=
  let A := pairAtoms α k n (markedWindowPairs dir L R α k n i j)
  let T := boundsFor L R n i j
  ∑ P ∈ A.image atomPattern,
    let C := candidatePool dir α k n P
    rectangleSum C n P T α δ Cβ η E +
      ∑ z ∈ C.filter (bad α n P T δ Cβ E), discrepancy C n P T α δ Cβ η E z

private theorem clipped_positive (W : ℕ × ℕ) (hW₁ : 0 < W.1) (hW₂ : 0 < W.2) (i : ℕ) :
    0 < (clipped W i).1 ∧ 0 < (clipped W i).2 := by
  have hpow : (1:ℕ) ≤ 2^i := pow_pos (by decide : 0 < (2:ℕ)) i
  have h₂ : (1:ℕ) < 2^(i+1) := by rw [pow_succ]; omega
  exact ⟨hW₁.trans_le (le_max_left _ _),lt_min hW₂ (by omega)⟩

theorem oriented_fullCircle_accounting (dir : Direction) (L R : ℕ × ℕ) (α : ℝ) (k n : ℕ)
    (δ Cβ η σ E : ℝ)
    (hL₁ : 0 < L.1) (hL₂ : 0 < L.2) (hR₁ : 0 < R.1) (hR₂ : 0 < R.2) (hU : 0 < cutoff n)
    (hL : 1 ≤ Real.log (n:ℝ)) (hα : 0 < α) (hα' : α < 1)
    (hk : 1 ≤ k) (hn : 0 < n) (hη : 0 < η) (hδ : 0 < δ) (hσ : 0 ≤ σ) (hσδ : σ ≤ δ/2)
    (hexp : Real.exp (2*η) ≤ 1+σ) (hE : 5*η+2*σ/δ ≤ E) :
    (∑ r ∈ orientedTargetPairs dir L R α k n, pairWeight n r) =
      (∑ i ∈ range (Nat.log 2 n+1), ∑ j ∈ range (Nat.log 2 n+1),
        independentWindowSum dir L R α k n i j δ Cβ η E) +
        primePowerError dir L R α k n + squareError dir L R α k n := by
  rw [mark_split_prime_and_square,← marked_dyadic_window_partition]
  congr 2
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  obtain ⟨h₁,h₂⟩ := clipped_positive L hL₁ hL₂ i
  obtain ⟨h₃,h₄⟩ := clipped_positive R hR₁ hR₂ j
  exact marked_windows_sum_independent dir L R α k n i j δ Cβ η σ E
    hL₁ hU h₁ h₂ h₃ h₄ hL hα hα' hk hn hη hδ hσ hσδ hexp hE

def orientedRectanglesAndBad (dir : Direction) (L R : ℕ × ℕ) (α : ℝ) (k n : ℕ)
    (δ Cβ η E : ℝ) : ℂ :=
  ∑ i ∈ range (Nat.log 2 n+1), ∑ j ∈ range (Nat.log 2 n+1),
    independentWindowSum dir L R α k n i j δ Cβ η E

def doubleUnmarkedFullCircle (α : ℝ) (k n : ℕ) : ℂ :=
  block n (cutoff n) (fun h => if h=0 then 1 else 0)
    ((rows n (B₁ n) (Q n) (cutoff n)).filter (fun r => ¬marked α k n r.1))
    ((rows n (Q n) (B₃ n) (cutoff n)).filter (fun r => ¬marked α k n r.1))

/-- The complete signed accounting on the two original bands. Each error
is a finite sum against the corresponding original weight. -/
theorem frozenBlock_exact_accounting (α : ℝ) (k n : ℕ) (δ Cβ η σ E : ℝ)
    (hL : 1 ≤ Real.log (n:ℝ)) (hα : 0 < α) (hα' : α < 1)
    (hk : 1 ≤ k) (hn : 0 < n) (hη : 0 < η) (hδ : 0 < δ) (hσ : 0 ≤ σ) (hσδ : σ ≤ δ/2)
    (hexp : Real.exp (2*η) ≤ 1+σ) (hE : 5*η+2*σ/δ ≤ E) :
    let L := (B₁ n,Q n)
    let R := (Q n,B₃ n)
    frozenBlock n (kernel n) =
      orientedRectanglesAndBad .original L R α k n δ Cβ η E +
      orientedRectanglesAndBad .reversed R L α k n δ Cβ η E +
      primePowerError .original L R α k n + primePowerError .reversed R L α k n +
      squareError .original L R α k n + squareError .reversed R L α k n +
      doubleUnmarkedFullCircle α k n - frozenBlock n (wideKernel n) := by
  intro L R
  let U := cutoff n
  let s := rows n (B₁ n) (Q n) U
  let t := rows n (Q n) (B₃ n) U
  let P := fun r : Row => marked α k n r.1
  let K : ℤ → ℂ := fun h => if h=0 then 1 else 0
  have hBefore : frozenBlock n (kernel n) =
      block n U K (s.filter P) t +
      block n U K (t.filter P) (s.filter (fun r => ¬P r)) +
      doubleUnmarkedFullCircle α k n - frozenBlock n (wideKernel n) :=
    frozenBlock_prepend_marked_partition α k n
  have hf : targetPairs n (s.filter P) t = orientedTargetPairs .original L R α k n := by
    ext r
    constructor
    · intro h
      obtain ⟨hpair,htarget⟩ := mem_filter.mp h
      obtain ⟨hs,ht⟩ := mem_product.mp hpair
      obtain ⟨hs,hm⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hs,ht⟩,htarget⟩,
        hm,fun h => Direction.noConfusion h⟩
    · intro h
      obtain ⟨hpair,hm,_⟩ := mem_filter.mp h
      obtain ⟨hpair,htarget⟩ := mem_filter.mp hpair
      obtain ⟨hs,ht⟩ := mem_product.mp hpair
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hs,hm⟩,ht⟩,htarget⟩
  have hr : targetPairs n (t.filter P) (s.filter (fun r => ¬P r)) =
      orientedTargetPairs .reversed R L α k n := by
    ext r
    constructor
    · intro h
      obtain ⟨hpair,htarget⟩ := mem_filter.mp h
      obtain ⟨ht,hs⟩ := mem_product.mp hpair
      obtain ⟨ht,hm⟩ := mem_filter.mp ht
      obtain ⟨hs,hnm⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ht,hs⟩,htarget⟩,hm,fun _ => hnm⟩
    · intro h
      obtain ⟨hpair,hm,hnm⟩ := mem_filter.mp h
      obtain ⟨hpair,htarget⟩ := mem_filter.mp hpair
      obtain ⟨ht,hs⟩ := mem_product.mp hpair
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨ht,hm⟩,
        mem_filter.mpr ⟨hs,hnm rfl⟩⟩,htarget⟩
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have hFloor {a : ℝ} (ha : 0 ≤ a) : 1 ≤ ⌊(n:ℝ)^a⌋₊ := Nat.le_floor (Real.one_le_rpow hn' ha)
  have hB₁ : 1 ≤ B₁ n := hFloor (by norm_num)
  have hQ : 1 ≤ Q n := hFloor (by norm_num)
  have hB₃ : 1 ≤ B₃ n := hFloor (by norm_num)
  have hU : 0 < cutoff n := hFloor (by norm_num)
  rw [hBefore,fullCircle_as_pairs,fullCircle_as_pairs,hf,hr]
  rw [oriented_fullCircle_accounting .original L R α k n δ Cβ η σ E hB₁ hQ hQ hB₃
      hU hL hα hα' hk hn hη hδ hσ hσδ hexp hE,
    oriented_fullCircle_accounting .reversed R L α k n δ Cβ η σ E hQ hB₃ hB₁ hQ
      hU hL hα hα' hk hn hη hδ hσ hσδ hexp hE]
  unfold orientedRectanglesAndBad
  abel

end
end B23ShoulderAssembly
