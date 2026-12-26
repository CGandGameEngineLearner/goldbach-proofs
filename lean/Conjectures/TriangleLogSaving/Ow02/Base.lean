import Conjectures.TriangleLogSaving.Ov03.Result

namespace OW02
open Finset PairErasure OV01 OV03
open scoped Classical

def unique (H : Rows) : Prop :=
  ∀ w v : ℕ → ℝ, Pos w → Pos v →
    (∀ C ∈ M ∪ H, (obs C w)^2 = (obs C v)^2) → ∀ x ∈ D, w x = v x

def safe (H : Rows) : Prop := OU02.free (M ∪ H)

noncomputable def sols := OU02.fixes.powersetCard 2
noncomputable def both := sols.filter unique

def cross (C E : Finset ℕ) : Bool :=
  let t := OU02.mark C &&& OU02.mark E
  (t != 0) && (t != OU02.mark C) && (t != OU02.mark E)

def clique (C E : Finset ℕ) (i j : ℕ) : Bool :=
  cross C E && hit C (i,j) && hit E (i,j) && edge i j

def volume (C E : Finset ℕ) (i j k : ℕ) : ℤ :=
  z 171 i * (OU02.value C j * OU02.value E k - OU02.value C k * OU02.value E j) +
  OU02.value C i * (OU02.value E j * z 171 k - OU02.value E k * z 171 j) +
  OU02.value E i * (z 171 j * OU02.value C k - z 171 k * OU02.value C j)

def Sing (C E : Finset ℕ) : Prop :=
  ∃ t ∈ shared, volume C E t.1 t.2.1 t.2.2 = 0

def Quartet (C E : Finset ℕ) : Prop :=
  ∃ i ∈ I, ∃ j ∈ I, i < j ∧ clique C E i j = true

def Clash (C E : Finset ℕ) : Prop :=
  ∃ p ∈ OV03.pairs, clique C E p.1 p.2 = true

def Balanced (C E : Finset ℕ) (i j : ℕ) : Prop :=
  ∀ d : ℕ → ℝ, ∃ m : ℕ → ℝ, (∀ x ∈ D, |d x| < m x) ∧
    obs (row i) m = 0 ∧ obs (row j) m = 0 ∧ obs C m = 0 ∧ obs E m = 0

end OW02
