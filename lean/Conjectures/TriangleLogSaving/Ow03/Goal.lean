import Conjectures.TriangleLogSaving.Ow03.Base

namespace OW03
open PairErasure Finset OV01 OV03 OW02

def Robust (H : Rows) :=
  ∀ C ∈ M ∪ H, ∀ w v : ℕ → ℝ, Pos w → Pos v →
    (∀ U ∈ (M ∪ H).erase C, (obs U w)^2 = (obs U v)^2) → ∀ x ∈ D, w x = v x

abbrev Vec := ℕ → ℤ
def Small (f : Vec) : Prop := ∀ i ∈ I, |f i| < 2^36

def det2 (X Y : Vec) (i j : ℕ) : ℤ := X i * Y j - X j * Y i

def det3 (X Y Z : Vec) (i j k : ℕ) : ℤ :=
  det2 Y Z i j * X k - det2 X Z i j * Y k + det2 X Y i j * Z k

def det4 (X Y Z W : Vec) (i j k e : ℕ) : ℤ :=
  det3 X Y Z i j k * W e - det3 X Y W i j k * Z e +
  det3 X Z W i j k * Y e - det3 Y Z W i j k * X e

def HasMinor (v : ℕ → ℝ) (t : Trio) (e : ℕ) : Prop :=
  ∃ X Y Z W : Vec, Small X ∧ Small Y ∧ Small Z ∧ Small W ∧
    (∑ i ∈ I, (X i : ℝ) * lin v i = 0) ∧ (∑ i ∈ I, (Y i : ℝ) * lin v i = 0) ∧
    (∑ i ∈ I, (Z i : ℝ) * lin v i = 0) ∧ (∑ i ∈ I, (W i : ℝ) * lin v i = 0) ∧
    det4 X Y Z W t.1 t.2.1 t.2.2 e ≠ 0

end OW03
