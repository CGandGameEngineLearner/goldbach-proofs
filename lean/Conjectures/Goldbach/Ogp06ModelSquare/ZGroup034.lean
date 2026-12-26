import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup033
import Conjectures.Goldbach.Ogp06SquareLiouville.Ramanujan

-- Bases
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k j : ℕ} {W : ℕ → ℝ}

structure Base (J : ℕ) (W : ℕ → ℝ) (c : ℝ) : Prop where
  size : 96 ≤ J
  good : Weight W
  support : supported J W
  power : ∀ p : ℕ, p.Prime → J < p → geom W 4 p
  pos : 0 < c
  easy : uniform W c

lemma Base.mul (h : Base J W c) : PosMul W := weight h.good

lemma Base.gentle (h : Base J W c) : gentle W :=
  (show Mark.Field J J W from ⟨h.mul,h.support,h.size,le_rfl,h.power⟩).gentle

lemma Base.prices (h : Base J W c) : primeMass W := prime_mass h.good h.gentle

lemma rough_factorial (hn : 0 < n) :
    n.Coprime J.factorial ↔ Rough J n := by
  constructor
  · intro h p hp
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    exact lt_of_not_ge fun he => (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,h1,h2,(Nat.Prime.dvd_factorial h1).mpr he⟩) h
  intro h
  by_contra hu
  obtain ⟨p,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp hu
  exact (h p (hp.mem_primeFactors hd hn.ne')).not_ge ((Nat.Prime.dvd_factorial hp).mp he)

def onRough (W : ℕ → ℝ) (r : ℕ) := Sift.strip (small r) W

lemma onRough_val (W : ℕ → ℝ) (r : ℕ) (hn : 0 < n) :
    onRough W r n = if Rough r n then W n else 0 := by
  rw [onRough,Sift.strip,small_rough r hn]

lemma onRough_supp (W : ℕ → ℝ) (r : ℕ) : supported r (onRough W r) :=
  fun n hn h => by rw [onRough_val W r hn,ite_eq_right h]

lemma onRough_mul (hw : PosMul W) (r : ℕ) : PosMul (onRough W r) :=
  hw.strip (small_primes r)

lemma onRough_pow (W : ℕ → ℝ) (hp : p.Prime) (he : r < p) (j : ℕ) :
    onRough W r (p^j) = W (p^j) := by
  have ht : p ∉ small r := fun h => he.not_ge (mem_small.mp h).2
  rw [onRough,Sift.strip,ite_eq_left (clear_pow (small_primes r) hp ht _)]

lemma Base.field (h : Base J W c) (hr : J ≤ r) (hn : r ≤ N) : Mark.Field r N (onRough W r) := by
  refine ⟨onRough_mul h.mul _,onRough_supp _ _,h.size.trans hr,hn,?_⟩
  intro p hp he k
  rw [onRough_pow W hp he]
  exact h.power p hp (hr.trans_lt he) k

lemma make {χ : DirichletCharacter ℂ N} {α : ℕ → ℂ} (f : Form N k χ α)
    (he : ¬CM α) : ∃ J : ℕ, ∃ c : ℝ, Base J (onRough (wt k α) J) c := by
  obtain ⟨j,hj⟩ := f.ramanujan
  let J := max 96 j
  let q := J.factorial
  have hp : 0 < q := Nat.factorial_pos _
  let : NeZero q := ⟨hp.ne'⟩
  have hf := Exclude.form (q:=q) f
  have hu : onRough (wt k α) J = wt k (Exclude.remove q α) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h|h
    · rw [h,hf.weights.zero,onRough,Sift.strip,f.weights.zero,ite_self]
    simp only [q,onRough_val _ _ h,Exclude.wt_remove,rough_factorial h]
  refine ⟨J,mass k (Exclude.remove q α),le_max_left _ _,hu.symm ▸ hf.weights,
    onRough_supp _ _,?_,mass_pos hf,?_⟩
  · intro p ht h k'
    rw [onRough_pow _ ht h]
    exact square_geom (hj p (le_trans (le_max_right _ _) h.le) ht) _
  · rw [hu]
    exact sharp hf (Exclude.noncm hp he)
end Scale

end DM
end
