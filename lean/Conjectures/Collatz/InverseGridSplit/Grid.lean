import Conjectures.Collatz.InverseGridSplit.Uniform
import Conjectures.Collatz.InverseGridSplit.Residue

/- A cell is the difference of two cumulative counts. Its cumulative
threshold, when positive, determines a radius up to a factor of two.
The factor of two treats grid points on the boundary exactly. -/
noncomputable section
namespace IGRID
open Finset Branch26 IRAD

def idx (k y : ℕ) := 2^(2*k)*y / 3^k
def rem (k y : ℕ) := 2^(2*k)*y % (3^k)
def height (k y j : ℕ) := 2^(2*k)*y - 3^k*j
def band (k : ℕ) := Ico (2^(k^2+2*k)) (2^(k^2+2*k+1) : ℕ)
def cell (k y j : ℕ) :=
  (band k).filter fun x => X (k^2+2*k) x = y ∧ x / 2^(k^2) = j
def tailSet (k y j : ℕ) :=
  (band k).filter fun x => X (k^2+2*k) x = y ∧ j ≤ x / 2^(k^2)
def U (k y j : ℕ) := mass k (cell k y j)
def V (k y j : ℕ) := mass k (tailSet k y j)

variable {k y j : ℕ}

theorem idx_pos (hy : Y k y) : 0 < idx k y := by
  apply Nat.div_pos _ (by positivity)
  exact hy.1.le.trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem diff (k y j : ℕ) : U k y j = V k y j - V k y (j+1) := by
  have he : tailSet k y j = cell k y j ∪ tailSet k y (j+1) := by
    ext x
    by_cases ha : x ∈ band k <;> by_cases hb : X (k^2+2*k) x = y <;>
      simp [tailSet,cell,ha,hb] <;> omega
  have hd : Disjoint (cell k y j) (tailSet k y (j+1)) := by
    rw [disjoint_left]
    intro x hx hz
    have h1 := (mem_filter.mp hx).2.2
    have h2 := (mem_filter.mp hz).2.2
    omega
  rw [eq_sub_iff_add_eq]
  unfold U V mass
  rw [he,card_union_of_disjoint hd,mul_add,Nat.cast_add,add_div]

theorem end_height (k y : ℕ) : height k y (idx k y) = rem k y := by
  unfold height idx rem
  have he := Nat.div_add_mod (2^(2*k)*y) (3^k)
  omega

theorem mass_after (hy : Y k y) (hj : idx k y < j) : V k y j = 0 := by
  have he : tailSet k y j = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,ha,hb⟩ := mem_filter.mp hx
    have hw := weight hx (k:=k) (by rw [ha];exact hy.1) (by rw [ha];exact hy.2.1)
    have hh := affine (k^2+2*k) x
    rw [hw,ha,pow_add,mul_assoc] at hh
    have ht := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^(k^2))).mp hb
    apply hj.not_ge
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 3^k)).mpr
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(k^2))
    rw [show 2^(k^2)*(j*3^k) = 3^k*(j*2^(k^2)) by ring,hh]
    exact (Nat.mul_le_mul_left _ ht).trans (Nat.le_add_right _ _)
  simp [V,mass,he]

theorem height_eq (hj : j ≤ idx k y) :
    3^k*j+height k y j = 2^(2*k)*y := by
  have ht := (Nat.le_div_iff_mul_le (by positivity : 0 < 3^k)).mp hj
  rw [mul_comm] at ht
  exact Nat.add_sub_of_le ht

theorem prev_height (hj : j < idx k y) :
    height k y j = height k y (j+1)+3^k := by
  have h0 := height_eq hj.le
  have h1 := height_eq (show j+1 ≤ idx k y by omega)
  rw [Nat.mul_succ] at h1
  omega

theorem height_pos (hk : 0 < k) (hy : Y k y) (hj : j ≤ idx k y) :
    0 < height k y j := by
  have hm : height k y (idx k y) ≤ height k y j :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hj) _
  rw [end_height] at hm
  have he : rem k y % 3 ≠ 0 := unit_mod hk hy.2.2
  omega

theorem sandwich (hk : 0 < k) (hy : Y k y) (hj : j ≤ idx k y) :
    mass k (ball k y (height k y j)) ≤ V k y j ∧
      V k y j ≤ mass k (ball k y (2*height k y j)) := by
  have he : 2^(k^2+2*k)*y = 3^k*(j*2^(k^2)) + 2^(k^2)*height k y j := by
    rw [pow_add,mul_assoc,← height_eq hj]
    ring
  constructor
  · apply mass_mono
    intro x hx
    obtain ⟨hx,hx',hh⟩ := mem_filter.mp hx
    rw [he] at hh
    exact mem_filter.mpr ⟨hx,hx',(Nat.le_div_iff_mul_le (by positivity)).mpr
      (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hh)).le⟩
  · apply mass_mono
    intro x hx
    obtain ⟨hx,hx',hh⟩ := mem_filter.mp hx
    have hd := (Nat.le_div_iff_mul_le (by positivity)).mp hh
    have hp := Nat.mul_le_mul_left (3^k) hd
    have hu := Nat.mul_lt_mul_of_pos_left
      (show height k y j < 2*height k y j by have := height_pos hk hy hj; omega)
      (by positivity : 0 < 2^(k^2))
    exact mem_filter.mpr ⟨hx,hx',he.trans_lt (Nat.add_lt_add_of_le_of_lt hp hu)⟩

end IGRID
end
