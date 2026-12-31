
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Flags
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Integral


namespace LanglandsGroups.HigherRankBT
noncomputable section
open Matrix
open scoped Matrix

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  {π : R} {n : ℕ}

namespace Building
open scoped Pointwise
variable [IsFractionRing R F] (hp : Irreducible π) [NeZero n]

/-- Integer-indexed chain, with the column of index n−1 shrinking first. -/
def tower (hp : Irreducible π) (g : G n F) (z : ℤ) :=
  lattice R (g * diagFrame F hp (fun i => (i.val + z) / n))

theorem tower_translate (g : G n F) (z m : ℤ) :
    tower hp g (z + n * m) = uniform F hp ^ m • tower hp g z := by
  unfold tower
  rw [← lattice_shift]
  congr 3
  funext i
  rw [← add_assoc,Int.add_mul_ediv_left _ _ (by exact_mod_cast NeZero.ne n),add_comm]

theorem tower_period (g : G n F) (z : ℤ) :
    tower hp g (z + n) = uniform F hp • tower hp g z := by
  simpa using tower_translate hp g z 1

theorem tower_first (g : G n F) {k : ℕ} (hk : k ≤ n) :
    tower hp g k = chain hp g k := by
  unfold tower chain
  congr 3
  funext i
  unfold cut
  split
  · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  · have e : (i.val : ℤ) + k = (i.val + k - (n : ℤ)) + n * 1 := by omega
    rw [e, Int.add_mul_ediv_left _ _ (by exact_mod_cast NeZero.ne n),
      Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

theorem tower_strict (g : G n F) : StrictAnti (tower hp g) := by
  apply strictAnti_int_of_succ_lt
  intro z
  have hn : 0 < (n : ℤ) := by exact_mod_cast NeZero.pos n
  let k := (z % n).toNat
  have hk : k < n := by have := Int.emod_lt_of_pos z hn; unfold k; omega
  have hz : z = (k : ℤ) + n * (z / n) := by
    rw [show (k : ℤ) = z % n from Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')]
    exact (Int.emod_add_mul_ediv _ _).symm
  generalize hq : z / (n : ℤ) = q at hz
  rw [hz,show (k : ℤ) + n*q + 1 = ((k+1 : ℕ) : ℤ) + n*q by omega,
    tower_translate,tower_translate,tower_first hp _ hk,tower_first hp _ hk.le]
  have e := chain_strict hp g (Nat.lt_succ_self k) hk
  unfold chain at *
  rw [← lattice_scale, ← lattice_scale, lt_iff_le_not_ge,lattice_left (central _),lattice_left (central _),
    ← lt_iff_le_not_ge]
  exact e

theorem faceFix_all (J : Set (Fin n)) (a : G n F) :
    a ∈ faceFix hp F J ↔ ∀ k ∈ J, ∀ m : ℤ,
      tower hp a (k.val + n*m) = tower hp (1 : G n F) (k.val + n*m) := by
  constructor
  · intro h k hk m
    rw [tower_translate,tower_translate,tower_first _ _ k.isLt.le,tower_first _ _ k.isLt.le,h k hk]
  · intro h k hk
    simpa only [mul_zero,add_zero,tower_first hp _ k.isLt.le] using h k hk 0

end Building
end
end LanglandsGroups.HigherRankBT
