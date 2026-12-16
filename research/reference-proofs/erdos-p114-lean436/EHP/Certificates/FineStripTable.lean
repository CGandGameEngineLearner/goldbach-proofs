module

public import EHP.FineStripArea
public import EHP.Certificates.PairedHeightTable

@[expose] public section
namespace EHP.Certificates.FineStrip

/-- For each absolute-value bin, one natural number contains the two
dyadic heights for each signed-product bin, in increasing order. -/
structure HeightTable where
  maxX : ℕ
  maxY : ℕ
  maxA : ℕ
  bits : ℕ
  row : ℕ → Array ℕ

def HeightTable.height (t : HeightTable) (s : Bin) : ℕ × ℕ :=
  if s.x ≤ t.maxX ∧ s.y ≤ t.maxY ∧ -(t.maxA : ℤ) ≤ s.prod ∧ s.prod ≤ (t.maxA : ℤ) then
    let j := (s.prod + t.maxA).toNat
    let pair := ((t.row s.x)[s.y]?.getD 0) >>> (2 * t.bits * j)
    ((pair >>> t.bits) % (2 ^ t.bits), pair % (2 ^ t.bits))
  else (0, 0)

theorem HeightTable.valid_of_cells (t : HeightTable) (g : Grid) (m d : ℕ)
    (caps : ℕ → ℚ) (v top : ℚ)
    (cells : ∀ x : Fin (t.maxX+1), ∀ y : Fin (t.maxY+1), ∀ j : Fin (2*t.maxA+1),
      let s : Bin := ⟨x.val, y.val, (j.val : ℤ) - t.maxA⟩
      g.valid m d caps v top s (t.height s)) :
    ∀ s, g.valid m d caps v top s (t.height s) := by
  rintro ⟨x,y,a⟩
  by_cases inside : x ≤ t.maxX ∧ y ≤ t.maxY ∧ -(t.maxA : ℤ) ≤ a ∧ a ≤ (t.maxA : ℤ)
  · obtain ⟨hx,hy,hl,hu⟩ := inside
    let j := (a + (t.maxA : ℤ)).toNat
    have hj : (j : ℤ) = a + t.maxA := Int.toNat_of_nonneg (by omega)
    have bound : j < 2*t.maxA+1 := by omega
    have h := cells ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨j,bound⟩
    dsimp only at h
    simpa only [show (j : ℤ) - t.maxA = a by omega] using h
  · simp [HeightTable.height, inside, Grid.valid]

/-- Primitive recursion keeps the finite angular sum convenient for
closed numerical comparisons in the kernel. -/
def Grid.massSum (g : Grid) (n d : ℕ) (height : Bin → ℕ × ℕ) (b : Phase) : ℕ :=
  PairedStripGrid.heightSum (fun i => let h := height (g.bin n d b i); h.1 + h.2) g.count

theorem Grid.massSum_eq (g : Grid) (n d : ℕ) (height : Bin → ℕ × ℕ) (b : Phase) :
    g.massSum n d height b = g.mass n d height b :=
  PairedStripGrid.heightSum_eq _ _

end EHP.Certificates.FineStrip
