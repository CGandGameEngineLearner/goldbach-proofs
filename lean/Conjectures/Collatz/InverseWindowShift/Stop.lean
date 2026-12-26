import Conjectures.Collatz.InverseWindowShift.Defs

/- Choose the largest r for which at least r odd steps occur after
l - 2r. The initial segment has exactly k - r odd steps. Maximality gives a
sparse suffix at every scale for that segment. -/
namespace IWIN
open Branch26 Finset IRAD

variable {n l k x m y a r : ℕ}

theorem same_rem (hl : l ≤ n) (hw : W l x = W n x) : R l x = R n x := by
  induction n, hl using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have h := wmono x hn
    change W l x ≤ W n x at h
    rw [ws] at hw
    rw [rs]
    split_ifs at * <;> first | omega | exact ih hw

theorem stop_at (hl : l ≤ n) (hw : W n x = k) (hr : 2^l ≤ R n x) :
    ∃ r ∈ Icc 1 k, W (l-2*r) x = k-r ∧ R (l-2*r) x < 2^(l-2*r) := by
  let A := (Icc 0 k).filter fun r => W (l-2*r) x + r ≤ k
  have ha : A.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩,?_⟩⟩
    simpa using (wmono x hl).trans hw.le
  let r := A.max' ha
  have hm : r ∈ A := max'_mem A ha
  obtain ⟨hrk,hwk⟩ := mem_filter.mp hm
  have hrk' := (mem_Icc.mp hrk).2
  have hb (u : ℕ) (hu : r < u) (hui : u ≤ k) : k < W (l-2*u) x + u := by
    by_contra! h
    exact hu.not_ge (le_max' A u (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hui⟩,h⟩))
  have he : W (l-2*r) x = k-r := by
    by_cases hy : r < k
    · have h := hb (r+1) (by omega) hy
      have hh : W (l-2*(r+1)) x ≤ W (l-2*r) x := wmono x (by omega)
      omega
    · omega
  have hh : R (l-2*r) x < 2^(l-2*r) := by
    apply remainder he
    intro s hs hsk
    have h := hb (r+s) (by omega) (by omega)
    rw [show l-2*(r+s) = l-2*r-2*s by omega] at h
    omega
  have hpos : 1 ≤ r := by
    by_contra! h
    have hz : r = 0 := by omega
    simp only [hz,mul_zero,Nat.sub_zero] at he hh
    rw [same_rem hl (he.trans hw.symm)] at hh
    omega
  exact ⟨r,mem_Icc.mpr ⟨hpos,hrk'⟩,he,hh⟩

def slice (k l r : ℕ) (S : Finset ℕ) :=
  S.filter fun x => W (l-2*r) x = k-r ∧ R (l-2*r) x < 2^(l-2*r)

theorem cover (hl : l ≤ n) (hm : 2^l ≤ 2^m * 3^k)
    (hlo : 3^k < y) (hhi : y < 2*3^k) (a : ℕ) :
    win m a (pool n y) ⊆ win m a (hits n m k y (3^k)) ∪
      (Icc 1 k).biUnion fun r => slice k l r (win m a (pool n y)) := by
  intro x hx
  obtain ⟨hp,hw⟩ := mem_filter.mp hx
  obtain ⟨hi,he⟩ := mem_filter.mp hp
  have h := weight (k:=k) hi (by rwa [he]) (by rwa [he])
  by_cases hg : 2^n * y < 3^k*x + 2^m*3^k
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,he,hg⟩,hw⟩)
  · have eq := affine n x
    rw [he,h] at eq
    obtain ⟨r,hr,hr'⟩ := stop_at hl h (by omega)
    exact mem_union_right _ (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hx,hr'⟩⟩)
end IWIN
