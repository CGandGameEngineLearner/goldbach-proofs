import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Common.DPart4

/- DifferentialRanks -/
section
section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

variable {x y : AdjoinRoot H}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

variable {x y : AdjoinRoot H}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

variable {x y : AdjoinRoot H}

variable [Fact (Irreducible H)]

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

variable {x y : AdjoinRoot H}

theorem monic_diff_box (hf : f ∈ M F k) (hg : g ∈ M F k) : f-g ∈ box F k := by
  have hi := mem_M.mp hf
  have hj := mem_M.mp hg
  have he : f.degree = k := by rw [degree_eq_natDegree hi.monic.ne_zero,hi.natDegree_eq]
  have ht : f.degree = g.degree := by rw [he,degree_eq_natDegree hj.monic.ne_zero,hj.natDegree_eq]
  exact mem_box.mpr ((degree_sub_lt_left ht hi.monic.ne_zero (hi.monic.trans hj.monic.symm)).trans_eq he)

variable [Fact (Irreducible H)]

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

variable {x y : AdjoinRoot H}

end
end GFGStep

end
end

/- UnsignedBounds -/
section
section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}

theorem dvd_common_iff_any : p ∣ common f g ↔ p ∣ f ∧ p ∣ g := by
  rw [common,dvd_normalize_iff]
  exact ⟨fun he => ⟨he.trans (gcd_dvd_left ..),he.trans (gcd_dvd_right ..)⟩,
    fun he => dvd_gcd he.1 he.2⟩

theorem common_isUnit : IsUnit (common f g) ↔ IsCoprime f g := by
  rw [← gcd_isUnit_iff]
  exact ⟨fun he => isUnit_of_dvd_unit (dvd_normalize_iff.mpr (dvd_refl _)) he,
    fun he => isUnit_of_dvd_unit (normalize_dvd_iff.mpr (dvd_refl _)) he⟩

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
variable [Fintype F]

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
variable [Fintype F]
variable {K : Type} [Field K] [Algebra F K] {p₁ p₂ : ℕ}

end
end GFGStep

end

end

section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
variable [Fintype F]

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
variable [Fintype F]

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
variable [Fintype F]

end
end GFGStep

end

end

section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}

end
end GFGStep

end

end

section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}

end
end GFGStep

end

end

section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}

theorem factor_small (hf : f.Monic) (hd : f ∣ w) (hw : w.degree < ↑l) :
    (w /ₘ f).degree < ↑(l-f.natDegree) := by
  obtain ⟨a,rfl⟩ := hd
  rw [mul_divByMonic_cancel_left _ hf]
  by_cases ha : a=0
  · simp [ha]
  rw [degree_mul,degree_eq_natDegree hf.ne_zero,degree_eq_natDegree ha,
    ← Nat.cast_add,Nat.cast_lt] at hw
  rw [degree_eq_natDegree ha,Nat.cast_lt]
  omega

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}

variable [Fintype F]

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}

variable [Fintype F]

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}

variable [Fintype F]

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}

variable [Fintype F]

end
end GFGStep

end

end
end

/- JacobiMoments -/
section
section
section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {a b z y : F} {χ : F →* ℝ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {a b z y : F} {χ : F →* ℝ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {a b z y : F} {χ : F →* ℝ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

variable {z y x : F[X]}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

variable {z y x : F[X]}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

variable {z y x : F[X]}

end
end GFGStep

end

end

section
section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

variable {z y x : F[X]}
variable {I J K : Finset F[X]} {e : ℕ}

omit [Fintype F] in
theorem thin_difference (h : D ∣ a-x) (h' : D ∣ a-y) : D ∣ x-y := by
  rw [show x-y = (a-y)-(a-x) by ring]
  exact dvd_sub h' h

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

variable {z y x : F[X]}
variable {I J K : Finset F[X]} {e : ℕ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

variable {z y x : F[X]}
variable {I J K : Finset F[X]} {e : ℕ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

variable {z y x : F[X]}
variable {I J K : Finset F[X]} {e : ℕ}

end
end GFGStep

end

end

section
section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

variable {z y x : F[X]}
variable {I J K : Finset F[X]} {e : ℕ}

theorem box_difference (hx : x ∈ box F l) (hy : y ∈ box F l) : x-y ∈ box F l :=
  mem_box.mpr ((degree_sub_le ..).trans_lt (max_lt (mem_box.mp hx) (mem_box.mp hy)))

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

variable {z y x : F[X]}
variable {I J K : Finset F[X]} {e : ℕ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

variable {z y x : F[X]}
variable {I J K : Finset F[X]} {e : ℕ}

section
variable {α β : Type}

end

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

variable {z y x : F[X]}
variable {I J K : Finset F[X]} {e : ℕ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

variable {z y x : F[X]}
variable {I J K : Finset F[X]} {e : ℕ}

end
end GFGStep

end

end
end

/- InverseAverages -/
section
section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}

theorem complex_card_bound {I : Type} {s : Finset I} {w : I → ℂ} (hb : 0 ≤ b₀)
    (hc : (s.card:ℝ) ≤ a₀) (hw : ∀ x ∈ s, ‖w x‖ ≤ b₀) :
    ‖∑ x ∈ s, w x‖ ≤ a₀*b₀ := by
  refine (norm_sum_le ..).trans <| (sum_le_card_nsmul s _ b₀ hw).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hb

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}

end
end GFGStep

end

end

section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}

end
end GFGStep

end

end

section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}

end
end GFGStep

end

end
end

/- DiagonalStrip -/
section
section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}

def unitLiftCount (N D c : F[X]) (m : ℕ) (ψ : AddChar F[X] ℂ) : ℂ :=
  ∑ y ∈ M F m with D ∣ N-c*y, ψ y

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}

omit [Fintype F] in
theorem common_product (hu : u.Monic) (hc : c.Monic) (D : F[X]) :
    common (u*c) (u*D) = u ↔ IsCoprime c D := by
  obtain ⟨hm,h₁,h₂,h₃⟩ := common_facts (hu.mul hc) (u*D)
  rw [← isRelPrime_iff_isCoprime]
  constructor
  · intro he z hz hz'
    have h := h₃ (u*z) (mul_dvd_mul_left u hz) (mul_dvd_mul_left u hz')
    rw [he] at h
    exact isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_left hu.ne_zero).mp (by rwa [mul_one]))
  intro h
  obtain ⟨z,hz⟩ := h₃ u (dvd_mul_right ..) (dvd_mul_right ..)
  rw [hz] at hm h₁ h₂ ⊢
  have hi := h ((mul_dvd_mul_iff_left hu.ne_zero).mp h₁) ((mul_dvd_mul_iff_left hu.ne_zero).mp h₂)
  rw [(hu.of_mul_monic_left hm).eq_one_of_isUnit hi,mul_one]

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}

theorem complementary_coeff (hN : N ∈ M F (n+1)) (hg : g ∈ M F (n+1)) :
    N-g ∈ M F n ↔ g.nextCoeff + (1-N.nextCoeff) = 0 := by
  have hd := (mem_M.mp hN).natDegree_sub_lt (by omega) (mem_M.mp hg)
  rw [mem_M,isMonicOfDegree_iff,and_iff_right (Nat.le_of_lt_succ hd),coeff_sub]
  simp only [Polynomial.nextCoeff,(mem_M.mp hN).natDegree_eq,(mem_M.mp hg).natDegree_eq,
    Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  constructor <;> intro h <;> linear_combination -h

end
end GFGStep

end

end

section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}

end
end GFGStep

end

end
end

/- ReciprocalCosts -/
section
section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}

omit [Fintype F] in
theorem largeParts (hf : f.IsMonicOfDegree n) (hl : 0 < L) :
    ((normalizedFactors f).filter (L ≤ ·.natDegree)).card ≤ n / L := by
  let S := (normalizedFactors f).filter (L ≤ ·.natDegree)
  have hs : S ≤ normalizedFactors f := Multiset.filter_le _ _
  have hd : S.prod ∣ f := by
    simpa only [prod_normalizedFactors_eq hf.ne_zero,hf.monic.normalize_eq_self] using
      Multiset.prod_dvd_prod_of_le hs
  have hm (p : F[X]) (hp : p ∈ S) : p.Monic :=
    (support_valid hf.monic p (Multiset.mem_toFinset.mpr (Multiset.subset_of_le hs hp))).1
  have ha := Multiset.sum_map_le_sum_map (s := S) (fun _ => L) natDegree
    (fun _ h => (Multiset.mem_filter.mp h).2)
  rw [← natDegree_multiset_prod_of_monic _ hm] at ha
  have he := ha.trans ((natDegree_le_of_dvd hd hf.ne_zero).trans_eq hf.natDegree_eq)
  apply (Nat.le_div_iff_mul_le hl).mpr
  simpa using he

theorem divisor_number_split (hf : f.IsMonicOfDegree n) (hl : 0 < L) :
    (monDiv n f).card ≤ (n+1)^(Fintype.card F^L) * 2^(n/L) := by
  let S := GFG.box F L
  let T (a : F[X]) := (normalizedFactors a).filter (L ≤ ·.natDegree)
  let U := Fintype.piFinset (fun _ : ↥S => range (n+1))
  let V := (T f).powerset.toFinset
  let R (a : F[X]) := ((fun p : ↥S => (normalizedFactors a).count p.val), T a)
  have hc : (monDiv n f).card ≤ (U ×ˢ V).card := by
    apply card_le_card_of_injOn R
    · intro a ha
      obtain ⟨hm,hd⟩ := (mem_monDiv hf).mp ha
      have hx := (dvd_iff_normalizedFactors_le_normalizedFactors hm.ne_zero hf.ne_zero).mp hd
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_, Multiset.mem_toFinset.mpr
        (Multiset.mem_powerset.mpr (Multiset.filter_le_filter _ hx))⟩
      intro p
      exact mem_range.mpr (Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans
        ((Multiset.card_le_card hx).trans (number_factors hf))))
    · intro a ha b hb he
      have ha' := ((mem_monDiv hf).mp ha).1
      have hb' := ((mem_monDiv hf).mp hb).1
      have hx : normalizedFactors a = normalizedFactors b := by
        apply Multiset.ext.mpr
        intro p
        by_cases hp : L ≤ p.natDegree
        · have h : T a = T b := congrArg Prod.snd he
          simpa only [T,Multiset.count_filter,ite_eq_left hp] using
            congrArg (Multiset.count p) h
        have hm : p ∈ S := mem_box.mpr (degree_le_natDegree.trans_lt
          (by exact_mod_cast (lt_of_not_ge hp)))
        exact congrFun (congrArg Prod.fst he) ⟨p,hm⟩
      have hi := congrArg Multiset.prod hx
      rwa [prod_normalizedFactors_eq ha'.ne_zero,prod_normalizedFactors_eq hb'.ne_zero,
        ha'.normalize_eq_self,hb'.normalize_eq_self] at hi
  rw [card_product] at hc
  refine hc.trans (Nat.mul_le_mul ?_ ?_)
  · simp [U,Fintype.card_piFinset,S,card_box]
  refine (Multiset.toFinset_card_le _).trans ?_
  rw [Multiset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) (largeParts hf hl)

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}

structure DivisorLimit (F : Type) [Field F] [Fintype F] (d : ℕ) (A : ℝ) : Prop where
  big : (d:ℝ)+1 ≤ A
  divBound : ∀ {f : F[X]} {n : ℕ}, f.IsMonicOfDegree n → n ≤ 6*d →
    ((monDiv n f).card:ℝ) ≤ A

theorem DivisorLimit.one (h : DivisorLimit F d W₀) : 1 ≤ W₀ :=
  le_trans (by simp) h.big

theorem DivisorLimit.pos (h : DivisorLimit F d W₀) : 0 < W₀ :=
  zero_lt_one.trans_le h.one

theorem poly_growth (k : ℕ) (hb : 1 < B₀) : ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, ((n:ℝ)+1)^k ≤ C * B₀^n := by
  obtain ⟨C,hC⟩ := (tendsto_pow_const_div_const_pow_of_one_lt k hb).bddAbove_range
  have hb' := zero_lt_one.trans hb
  refine ⟨(1+|C|)*B₀,by positivity,fun n => ?_⟩
  have h : ((n+1:ℕ):ℝ)^k / B₀^(n+1) ≤ C := hC (Set.mem_range_self _)
  rw [Nat.cast_succ] at h
  rw [mul_assoc,← pow_succ']
  exact (div_le_iff₀ (by positivity)).mp (h.trans (by linarith [le_abs_self C]))

theorem divisor_growth (F : Type) [Field F] [Fintype F] (ha : 1 < A₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, DivisorLimit F d (C * A₀^d) := by
  let b := A₀^((1:ℝ)/12)
  have ha' := zero_lt_one.trans ha
  have hb : 1 < b := Real.one_lt_rpow ha (by norm_num)
  have hb' := zero_lt_one.trans hb
  have hb12 : b^12 = A₀ := by
    unfold b
    rw [← Real.rpow_mul_natCast ha'.le]
    norm_num
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (2:ℝ) hb
  have hL' : 0 < L := Nat.pos_of_ne_zero (fun h => by simp [h] at hL)
  let k := Fintype.card F^L
  have hk : 0 < k := by unfold k;positivity
  obtain ⟨C,hC,hP⟩ := poly_growth k hb
  refine ⟨C,hC,fun d => ?_⟩
  have he (n : ℕ) (hn : n ≤ 6*d) : ((n:ℝ)+1)^k * 2^(n/L) ≤ C * A₀^d := by
    have h1 : (2:ℝ)^(n/L) ≤ b^n := by
      refine (pow_le_pow_left₀ (by norm_num) hL.le _).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ hb.le (Nat.mul_div_le n L)
    refine (mul_le_mul (hP n) h1 (by positivity) (by positivity)).trans ?_
    rw [mul_assoc,← pow_add,← hb12,← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le (by omega)) hC.le
  constructor
  · refine le_trans ?_ (he d (by omega))
    have hd : 1 ≤ (d:ℝ)+1 := by simp
    exact le_trans (le_self_pow₀ hd hk.ne') (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num)))
  intro f n hf hn
  exact le_trans (by exact_mod_cast divisor_number_split hf hL') (he n hn)

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}

end
end GFGStep

end

end

section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}

end
end GFGStep

end

end

section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}

end
end GFGStep

end

end
end

/- GrowthLemmas -/
section
section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

theorem log_at_zero (ω : F[X] →* ℂ) : logSum ω 0 = 0 := by
  have h := convolution ω 0
  simpa [lCoeff_zero] using h

theorem mu_log_product (ω : F[X] →* ℂ) : PowerSeries.mk (logSum ω) *
    PowerSeries.mk (muSum ω) = -(PowerSeries.X * PowerSeries.derivative
    (PowerSeries.mk (muSum ω))) := by
  let A := PowerSeries.mk (muSum ω)
  let B := PowerSeries.mk (lCoeff ω)
  have ha : A * B = 1 := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one]
    simpa only [A,B,PowerSeries.coeff_mk] using mu_convolution ω n
  have hb : A * PowerSeries.derivative B + B * PowerSeries.derivative A = 0 := by
    simpa only [PowerSeries.derivative.leibniz,smul_eq_mul,PowerSeries.derivative_one] using
      congrArg PowerSeries.derivative ha
  have hl : PowerSeries.mk (logSum ω) = PowerSeries.X * PowerSeries.derivative B * A := by
    unfold A B
    rw [log_series,mu_series]
  rw [hl]
  change PowerSeries.X * PowerSeries.derivative B * A * A = -(PowerSeries.X * PowerSeries.derivative A)
  calc
    _ = PowerSeries.X * (A * PowerSeries.derivative B) * A := by ring
    _ = -(PowerSeries.X * PowerSeries.derivative A) * (A * B) := by
      rw [eq_neg_of_add_eq_zero_left hb]
      ring
    _ = -(PowerSeries.X * PowerSeries.derivative A) := by rw [ha,mul_one]

theorem mu_log_sum (ω : F[X] →* ℂ) (n : ℕ) :
    (∑ i ∈ range (n+1), logSum ω i * muSum ω (n-i)) = -((n:ℂ) * muSum ω n) := by
  have h := congrArg (PowerSeries.coeff n) (mu_log_product ω)
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_neg] at h
  simp only [PowerSeries.coeff_mk] at h
  rw [h]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,PowerSeries.coeff_mk,
      Nat.cast_succ,mul_comm]

def LogRec (P X : ℕ → ℂ) := ∀ n : ℕ, (n:ℝ)*‖X n‖ ≤
    ∑ i ∈ range n, ‖P (i+1)‖ * ‖X (n-1-i)‖

theorem logRec_of {P X : ℕ → ℂ} (h₀ : P 0 = 0) (h : ∀ n,
    ‖∑ i ∈ range (n+1), P i * X (n-i)‖ = ‖(n:ℂ) * X n‖) : LogRec P X := by
  intro n
  rw [← Complex.norm_natCast,← norm_mul,← h n,sum_range_succ',h₀,zero_mul,add_zero]
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,show n-(i+1)=n-1-i by omega]

theorem lCoeff_rec (ω : F[X] →* ℂ) : LogRec (logSum ω) (lCoeff ω) :=
  logRec_of (log_at_zero ω) (fun n => congrArg norm (convolution ω n))

theorem muSum_rec (ω : F[X] →* ℂ) : LogRec (logSum ω) (muSum ω) :=
  logRec_of (log_at_zero ω) (fun n => by rw [mu_log_sum,norm_neg])

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

theorem geom_log_loss (hb : 1 < b₁) (hr : 1 ≤ r₀) (ha : 0 ≤ A₀) (hT : 0 ≤ c₁)
    (n : ℕ) :
    (∑ i ∈ range n, A₀*(b₁-1)*(b₁*r₀)^(i+1) * (c₁ * (b₁*(b₁*r₀))^(n-1-i))) ≤
      A₀ * (c₁ * (b₁*(b₁*r₀))^n) := by
  have hp := zero_lt_one.trans hb
  have hr' := zero_lt_one.trans_le hr
  have he : (∑ i ∈ range n, A₀*(b₁-1)*(b₁*r₀)^(i+1) * (c₁ * (b₁*(b₁*r₀))^(n-1-i))) =
      (A₀*c₁*(b₁*r₀)^n)*((∑ i ∈ range n, b₁^(n-1-i))*(b₁-1)) := by
    rw [sum_mul,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have ht : (b₁*r₀)^(i+1)*(b₁*r₀)^(n-1-i) = (b₁*r₀)^n := by
      rw [← pow_add,show i+1+(n-1-i)=n by omega]
    rw [mul_pow b₁ (b₁*r₀),← ht]
    ring
  rw [he,sum_range_reflect (fun i => b₁^i),geom_sum_mul,mul_pow b₁ (b₁*r₀)]
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
    (by positivity : 0 ≤ A₀*c₁*(b₁*r₀)^n)) ?_
  exact le_of_eq (by ring)

theorem logRec_bound {P X : ℕ → ℂ} (hrec : LogRec P X) (hb : 1 < b₁) (hr : 1 ≤ r₀)
    (ha : 0 ≤ A₀) (hT : 0 ≤ c₁) (hP : ∀ i : ℕ, 0 < i →
      ‖P i‖ ≤ A₀*(b₁-1)*(b₁*r₀)^i)
    (hX : ∀ i : ℕ, (i:ℝ) ≤ A₀ → ‖X i‖ ≤ c₁) (n : ℕ) :
    ‖X n‖ ≤ c₁ * (b₁*(b₁*r₀))^n := by
  have hp := zero_lt_one.trans hb
  have hr' := zero_lt_one.trans_le hr
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt (n:ℝ) A₀ with hn | hn
    · exact (hX n hn).trans (le_mul_of_one_le_right hT
        (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hb.le
          (one_le_mul_of_one_le_of_one_le hb.le hr))))
    apply le_of_mul_le_mul_left _ (ha.trans_lt hn)
    refine (hrec n).trans (le_trans ?_ ((geom_log_loss hb hr ha hT n).trans
      (mul_le_mul_of_nonneg_right hn.le (by positivity))))
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    have h := sub_pos.mpr hb
    exact mul_le_mul (hP _ (Nat.succ_pos i)) (ih (n-1-i) (by omega)) (norm_nonneg _) (by positivity)

theorem logRec_constant (hB : 1 < B₀) (hb : 1 < b₁) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d i : ℕ, min (B₀^i) (d:ℝ) ≤
      (C+ε*d)*(b₁-1)*b₁^i := by
  have hb' := sub_pos.mpr hb
  have hp := zero_lt_one.trans hb
  have hq := zero_lt_one.trans hB
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (1/(ε*(b₁-1))) hb
  let C := B₀^l/(b₁-1)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc.le,fun d i => ?_⟩
  rcases le_total i l with h|h
  · refine le_trans (min_le_left ..) ((pow_le_pow_right₀ hB.le h).trans ?_)
    have ht : B₀^l = C*(b₁-1) := (div_mul_cancel₀ _ hb'.ne').symm
    rw [ht]
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hb'.le)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb.le))
  refine le_trans (min_le_right ..) ?_
  have ht : 1 ≤ ε*(b₁-1)*b₁^i := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hl.le.trans (pow_le_pow_right₀ hb.le h))
  refine le_trans (le_mul_of_one_le_right (by positivity) ht) ?_
  rw [← mul_assoc,← mul_assoc,mul_comm (d:ℝ)]
  gcongr
  exact le_add_of_nonneg_left hc.le

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

theorem logRec_rate (hB : 1 < B₀) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (P X : ℕ → ℂ), LogRec P X →
      (∀ i : ℕ, 0 < i → ‖P i‖ ≤ B₀^i) →
      (∀ i : ℕ, 0 < i → ‖P i‖ ≤ (d:ℝ)*Real.sqrt B₀^i) →
      (∀ i : ℕ, ‖X i‖ ≤ B₀^i) →
      ∀ n, ‖X n‖ ≤ C * B₀^(ε*(d+n:ℕ)) * Real.sqrt B₀^n := by
  have hq := zero_lt_one.trans hB
  let b := B₀^(ε/2)
  have hb : 1 < b := Real.one_lt_rpow hB (by positivity)
  obtain ⟨C,hC,h⟩ := logRec_constant hB hb hε
  have hr : 1 ≤ Real.sqrt B₀ := Real.one_le_sqrt.mpr hB.le
  refine ⟨B₀^C,by positivity,fun d P X hrec h₁ h₂ h₃ n => ?_⟩
  let t := C+ε*d
  have ht : 0 ≤ t := by unfold t;positivity
  have hu (i : ℕ) (hi : 0 < i) :
      ‖P i‖ ≤ t*(b-1)*(b*Real.sqrt B₀)^i := by
    have ha : ‖P i‖ ≤ min (B₀^i) (d:ℝ) * Real.sqrt B₀^i := by
      rw [min_mul_of_nonneg _ _ (by positivity)]
      exact le_min ((h₁ i hi).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)))
        (h₂ i hi)
    rw [mul_pow,← mul_assoc]
    exact ha.trans (mul_le_mul_of_nonneg_right (h d i) (by positivity))
  have hx (i : ℕ) (hi : (i:ℝ) ≤ t) : ‖X i‖ ≤ B₀^t := by
    refine (h₃ i).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hB.le hi
  refine (logRec_bound hrec hb hr ht (by positivity) hu hx n).trans_eq ?_
  have he : b*b = B₀^ε := by rw [show b = B₀^(ε/2) from rfl,← Real.rpow_add hq];ring_nf
  rw [← mul_assoc b,he,mul_pow,← Real.rpow_mul_natCast hq.le,← mul_assoc,
    ← Real.rpow_add hq,← Real.rpow_add hq]
  rw [Nat.cast_add]
  congr 2
  unfold t
  ring

theorem weight_trivial {A : F[X] → ℂ} (hA : ∀ f : F[X], f.Monic → ‖A f‖ ≤ 1) (n : ℕ) :
    ‖∑ f ∈ M F n, A f‖ ≤ q F^n := by
  refine (norm_sum_le ..).trans (le_trans (sum_le_sum (g := fun _ => 1)
    (fun f hf => hA f (mem_M.mp hf).monic)) ?_)
  rw [sum_const,nsmul_eq_mul,mul_one,card_M,Nat.cast_pow]
  exact le_rfl

theorem log_trivial (hω : ∀ f : F[X], f.Monic → ‖ω f‖ ≤ 1) (i : ℕ) (hi : 0 < i) :
    ‖logSum ω i‖ ≤ q F^i := by
  rw [← weight_total F hi]
  refine (norm_sum_le ..).trans (sum_le_sum fun f hf => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (L_nonneg f)]
  exact mul_le_of_le_one_right (L_nonneg f) (hω f (mem_M.mp hf).monic)

omit [Fintype F] in
theorem ray_trivial [Fintype (RayGroup D k)] (χ : RayDual D k) (f : F[X]) (hf : f.Monic) :
    ‖rayWeight χ f‖ ≤ 1 := by
  rw [rayWeight_monic _ _ hf]
  split <;> simp [AddChar.norm_apply]

theorem ray_lindelof (F : Type) [Field F] [Fintype F] (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : F[X]} {k : ℕ} [Fintype (RayGroup D k)],
    D.Monic → ∀ χ : RayDual D k, χ ≠ 1 → ∀ n : ℕ,
      max ‖muSum (rayWeight χ) n‖ ‖lCoeff (rayWeight χ) n‖ ≤
        C * q F^(ε*(D.natDegree+k+n:ℕ)) * Real.sqrt (q F)^n := by
  have hB : 1 < q F := by unfold q;exact_mod_cast (Fintype.one_lt_card (α := F))
  obtain ⟨C,hC,h⟩ := logRec_rate hB hε
  refine ⟨C,hC,fun {D} {k} _ hD χ hχ n => ?_⟩
  have h₁ := log_trivial (ray_trivial χ)
  have h₂ (i : ℕ) (hi : 0 < i) := (ray_estimates hD hχ hi).1
  apply max_le
  · refine h (D.natDegree+k) _ _ (muSum_rec _) h₁ h₂ ?_ n
    intro i
    apply weight_trivial
    intro f hf
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mu_le _)).trans (ray_trivial χ _ hf)
  exact h (D.natDegree+k) _ _ (lCoeff_rec _) h₁ h₂ (weight_trivial (ray_trivial χ)) n

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

theorem radical_size (hD : D.Monic) :
    2^(primesOf D).card ≤ (monDiv D.natDegree D).card := by
  rw [← card_powerset]
  have hs (b : Finset F[X]) (hb : b ∈ (primesOf D).powerset) : Valid b :=
    (support_valid hD).sub (mem_powerset.mp hb)
  apply card_le_card_of_injOn prodP
  · intro b hb
    exact (mem_monDiv (show D.IsMonicOfDegree D.natDegree from ⟨rfl,hD⟩)).mpr
      ⟨(hs _ hb).mon,subset_divides hD hb⟩
  intro a ha b hb he
  ext p
  constructor
  · intro hp
    rw [← (hs b hb).mem (hs a ha _ hp),← he]
    exact (hs a ha).mem (hs a ha _ hp) |>.mpr hp
  intro hp
  rw [← (hs a ha).mem (hs b hb _ hp),he]
  exact (hs b hb).mem (hs b hb _ hp) |>.mpr hp

theorem remove_set (W : F[X] →* ℂ) {s : Finset F[X]} (hs : Valid s)
    (hW : ∀ p : F[X], Good p → ‖W p‖ ≤ 1)
    {A R : ℝ} (hA : 0 ≤ A) (hR : 2 ≤ R) (hu : ∀ n, ‖muSum W n‖ ≤ A * R^n)
    (n : ℕ) :
    ‖screened W (prodP s) n‖ ≤ 2^s.card * A * R^n := by
  have hr : 0 < R := by linarith
  induction s using Finset.induction_on generalizing n with
  | empty => simpa [screened,muSum,prodP,isCoprime_one_right] using hu n
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self ..)
    have hsmall := ih (hs.sub (subset_insert ..))
    let b := prodP s
    have he : prodP (insert p s) = p*b := by simp [prodP,hn,b]
    rw [he,card_insert_of_notMem hn]
    let D := (2:ℝ)^(s.card+1) * A
    have hD : 0 ≤ D := by unfold D; positivity
    have hb' (l : ℕ) : ‖screened W b l‖ ≤ D/2 * R^l := by
      refine (hsmall l).trans_eq ?_
      rw [show D = 2^(s.card+1)*A by rfl,pow_succ]
      ring
    change _ ≤ D * R^n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      have hc' : ‖screened W b n - screened W (p*b) n‖ ≤ D/2*R^n := by
        rw [screened_recur W hp]
        split
        · rename_i hn
          rw [norm_mul,norm_neg]
          have hle : ‖if IsCoprime p b then W p else 0‖ ≤ 1 := by
            split
            · exact hW _ hp
            · simp
          refine (mul_le_of_le_one_left (norm_nonneg _) hle).trans ?_
          have hl : n-p.natDegree < n := Nat.sub_lt (hp.pos.trans_le hn) hp.pos
          refine (ihn _ hl).trans ?_
          have hpow : 2 * R^(n-p.natDegree) ≤ R^n := by
            calc
              _ ≤ R * R^(n-p.natDegree) := by gcongr
              _ ≤ R^n := by
                rw [← pow_succ']
                exact pow_le_pow_right₀ (by linarith) hl
          exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hpow
            (show 0 ≤ D/2 by positivity))
        · rw [norm_zero]
          positivity
      have htri := norm_sub_le (screened W b n) (screened W b n - screened W (p*b) n)
      rw [sub_sub_cancel] at htri
      exact htri.trans ((add_le_add (hb' n) hc').trans_eq (by ring))

theorem remove_cost (W : F[X] →* ℂ) (hD : D.Monic) (hw : DivisorLimit F d W₀)
    (hd : D.natDegree ≤ 6*d) (hW : ∀ p, Good p → ‖W p‖ ≤ 1)
    {A R : ℝ} (hA : 0 ≤ A) (hR : 2 ≤ R) (hu : ∀ n, ‖muSum W n‖ ≤ A * R^n)
    (n : ℕ) : ‖screened W D n‖ ≤ W₀ * A * R^n := by
  have hc : (2:ℝ)^(primesOf D).card ≤ W₀ :=
    (by exact_mod_cast radical_size hD : (2:ℝ)^(primesOf D).card ≤
      ((monDiv D.natDegree D).card:ℝ)).trans
        (hw.divBound (show D.IsMonicOfDegree D.natDegree from ⟨rfl,hD⟩) hd)
  have he : screened W D n = screened W (prodP (primesOf D)) n := by
    simp only [screened,radical_cop hD]
  rw [he]
  exact (remove_set W (show Valid (primesOf D) from support_valid hD) hW hA hR hu n).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hA)
      (pow_nonneg (by linarith) _))

theorem leading_mu_flat (ψ : AddChar F ℂ) (n : ℕ) :
    ‖muSum (leadingChar ψ) n‖ ≤ q F := by
  have hq : 1 ≤ q F := by unfold q; exact_mod_cast Fintype.card_pos
  have hq0 : 0 < q F := by linarith
  rw [← PowerSeries.coeff_mk n (muSum _),leading_mu_series,map_sub,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_X,PowerSeries.coeff_one]
  split_ifs <;> simp <;> try omega
  all_goals first | exact hq0.le | simp [q]

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

theorem DivisorLimit.raise (hw : DivisorLimit F d W₀) (h : W₀ ≤ B₀) :
    DivisorLimit F d B₀ :=
  ⟨hw.big.trans h,fun hf hd => (hw.divBound hf hd).trans h⟩

structure RayLimit (F : Type) [Field F] [Fintype F] (d : ℕ) (W₀ : ℝ)
    : Prop extends DivisorLimit F d W₀ where
  price : ∀ {D E : F[X]} {k t : ℕ} [Fintype (RayGroup D k)],
    D.Monic → E.Monic → D.natDegree+k ≤ 2*d → E.natDegree ≤ d → t ≤ d →
    ∀ χ : RayDual D k, ‖screened (rayWeight χ) E t‖ ≤ W₀^5 * Real.sqrt (q F)^t

theorem principal_tame (hD : D.Monic) (hw : DivisorLimit F d W₀) (hd : D.natDegree ≤ 2*d)
    (hs : 2 ≤ r₀) (k n : ℕ) :
    ‖muSum (rayWeight (D := D) (k := k) 1) n‖ ≤ W₀ * q F * r₀^n := by
  let ψ := (1 : AddChar F ℂ)
  have he : muSum (rayWeight (D := D) (k := k) 1) n = screened (leadingChar ψ) D n := by
    apply sum_congr rfl
    intro f hf
    rw [rayWeight_monic _ _ (mem_M.mp hf).monic,leadingChar_monic _ (mem_M.mp hf).monic]
    split <;> simp [ψ]
  have hv (p : F[X]) (hp : Good p) : ‖leadingChar ψ p‖ ≤ 1 := by
    rw [leadingChar_monic _ hp.1,AddChar.norm_apply]
  have hq : 0 ≤ q F := by unfold q;positivity
  rw [he]
  exact remove_cost _ hD hw (by omega) hv hq hs (fun n => (leading_mu_flat _ _).trans
    (le_mul_of_one_le_right hq (one_le_pow₀ (by linarith)))) n

theorem tame_ray (hQ : 4 ≤ q F) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ d, RayLimit F d (C * (q F^ε)^d) := by
  have hq : 1 < q F := by linarith
  have hq' := zero_lt_one.trans hq
  have hb := Real.one_lt_rpow hq hε
  obtain ⟨A,hA,ha⟩ := ray_lindelof F hε
  obtain ⟨B,hB,hw⟩ := divisor_growth F hb
  let C := A+B+q F
  have hC : 0 < C := by unfold C;positivity
  refine ⟨C,hC,fun d => ?_⟩
  let W := C * (q F^ε)^d
  let R := q F^ε * Real.sqrt (q F)
  have hr : 2 ≤ R := by
    have : 2 ≤ Real.sqrt (q F) := (Real.le_sqrt (by norm_num) hq'.le).mpr (by norm_num;linarith)
    exact this.trans (le_mul_of_one_le_left (by positivity) hb.le)
  have hu : C ≤ W := le_mul_of_one_le_right hC.le (one_le_pow₀ hb.le)
  have hv : DivisorLimit F d W :=
    (hw d).raise (mul_le_mul_of_nonneg_right (by unfold C;linarith) (by positivity))
  have hp := hv.pos
  have hc : 1 ≤ C := by unfold C;linarith
  have hy : (q F^ε)^d ≤ W := le_mul_of_one_le_left (by positivity) hc
  refine ⟨hv,?_⟩
  intro D E k t inst hD hE hd he ht χ
  have hz (n : ℕ) : ‖muSum (rayWeight χ) n‖ ≤ W^3 * R^n := by
    by_cases h : χ = 1
    · subst χ
      refine (principal_tame hD hv (by omega) hr k n).trans ?_
      have hg : q F ≤ W := (by unfold C;linarith : q F ≤ C).trans hu
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith : 0 ≤ R) n)
      exact (mul_le_mul_of_nonneg_left hg hp.le).trans (by
        rw [← sq];exact pow_le_pow_right₀ hv.one (by decide))
    have hx := (le_max_left ..).trans (ha hD χ h n)
    refine hx.trans ?_
    rw [Real.rpow_mul_natCast hq'.le,
      pow_add,← mul_assoc,mul_assoc _ ((q F^ε)^n),← mul_pow]
    have hd' : (q F^ε)^(D.natDegree+k) ≤ W^2 := by
      refine (pow_le_pow_right₀ hb.le hd).trans ?_
      rw [mul_comm 2,pow_mul]
      exact pow_le_pow_left₀ (by positivity) hy _
    rw [show 3 = 2+1 by decide,pow_succ W,mul_comm (W^2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      ((by unfold C;linarith : A ≤ C).trans hu) hd' (by positivity) hp.le) (by positivity)
  refine (remove_cost _ hE hv (by omega) (fun _ h => ray_trivial _ _ h.1)
    (by positivity) hr hz t).trans ?_
  have hy' := (pow_le_pow_right₀ hb.le ht).trans hy
  unfold R
  rw [mul_pow (q F^ε) (Real.sqrt (q F)),← mul_assoc _ ((q F^ε)^t)]
  change W * W^3 * (q F^ε)^t * Real.sqrt (q F)^t ≤ W^5 * Real.sqrt (q F)^t
  exact mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left hy'
    (by positivity : 0 ≤ W*W^3)) (le_of_eq (by ring))) (by positivity)

end
end GFGStep

end

end

section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

def rowMu (D E : F[X]) (t : ℕ) (x : Tag D 1) : ℂ :=
  ∑ c ∈ tagClass D t x, if IsCoprime c E then (mu c:ℂ) else 0

theorem rowMu_fourier [Fintype (RayGroup D 1)] (χ : RayDual D 1) (E : F[X]) (t : ℕ) :
    charSum univ id (rowMu D E t) χ = screened (rayWeight χ) E t := by
  rw [screened,charSum]
  calc
    _ = ∑ x : Tag D 1, ∑ f ∈ tagClass D t x,
        (if IsCoprime f E then (mu f:ℂ) else 0) * χ (label D 1 f) := by
      apply sum_congr rfl
      intro x _
      rw [rowMu,sum_mul]
      exact sum_congr rfl fun f hf => by rw [(mem_tagClass.mp hf).2];rfl
    _ = _ := by
      rw [sum_together,unitBox,sum_filter]
      apply sum_congr rfl
      intro f hf
      rw [rayWeight_monic _ _ (mem_M.mp hf).monic]
      by_cases h : IsCoprime f D <;> by_cases h' : IsCoprime f E <;> simp [h,h',label]

theorem rowMu_energy [Fintype (RayGroup D 1)] (hw : RayLimit F d W₀)
    (hD : D.Monic) (hE : E.Monic) (hd : D.natDegree+1 ≤ 2*d)
    (he : E.natDegree ≤ d) (ht : t ≤ d) :
    ∑ x : Tag D 1, ‖rowMu D E t x‖ ^ 2 ≤
      (W₀^5 * Real.sqrt (q F)^t)^2 := by
  have hc : 0 < (Fintype.card (Tag D 1):ℝ) := by positivity
  have ha := spectrum_sq (univ : Finset (Tag D 1)) id
    (rowMu D E t) Function.injective_id.injOn
  apply le_of_mul_le_mul_left _ hc
  rw [← ha]
  simp_rw [rowMu_fourier]
  have hh := sum_le_sum (s := (univ : Finset (RayDual D 1))) (fun χ _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hw.price hD hE hd he ht χ) 2)
  rwa [sum_const,nsmul_eq_mul,card_univ,AddChar.card_eq] at hh

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

theorem monic_class_count (hD : D.Monic) (S : Finset F[X]) (hs : S ⊆ M F l)
    (h : ∀ x ∈ S, ∀ y ∈ S, D ∣ x-y) :
    S.card ≤ Fintype.card F^(l-D.natDegree) := by
  obtain he|⟨u,hu⟩ := S.eq_empty_or_nonempty
  · simp [he]
  rw [← card_box]
  apply card_le_card_of_injOn (fun x => (x-u) /ₘ D)
  · intro x hx
    exact mem_box.mpr (factor_small hD (h _ hx _ hu)
      (mem_box.mp (monic_diff_box (hs hx) (hs hu))))
  intro x hx y hy e
  obtain ⟨v,hv⟩ := h _ hx _ hu
  obtain ⟨w,hw⟩ := h _ hy _ hu
  dsimp only at e
  rw [hv,hw,mul_divByMonic_cancel_left _ hD,mul_divByMonic_cancel_left _ hD] at e
  exact sub_left_inj.mp (hv.trans ((congrArg (D * ·) e).trans hw.symm))

theorem common_tame (hw : DivisorLimit F d W₀) (hN : IsMonicOfDegree N t) (ht : t ≤ 6*d)
     (j : ℕ) :
    (∑ c ∈ M F j, q F ^ (common c N).natDegree) ≤ W₀ * q F ^ j := by
  have hq : 0 < q F := by unfold q;positivity
  calc
    _ ≤ ∑ c ∈ M F j, ∑ v ∈ monDiv t N with v ∣ c, q F ^ v.natDegree := by
      apply sum_le_sum
      intro c hc
      obtain ⟨hm,hd,he,_⟩ := common_facts (mem_M.mp hc).monic N
      exact single_le_sum (s := (monDiv t N).filter (· ∣ c)) (f := fun v => q F ^ v.natDegree)
        (fun _ _ => by positivity)
        (mem_filter.mpr ⟨(mem_monDiv hN).mpr ⟨hm,he⟩,hd⟩)
    _ = ∑ v ∈ monDiv t N, ∑ c ∈ M F j with v ∣ c, q F ^ v.natDegree := by
      simp_rw [sum_filter];rw [sum_comm]
    _ ≤ ∑ _v ∈ monDiv t N, q F ^ j :=
      sum_le_sum fun _ hv => divisor_mass ((mem_monDiv hN).mp hv).1 j
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hw.divBound hN ht) (by positivity)

def liftBox (N D c : F[X]) (m : ℕ) := (M F m).filter fun y => D ∣ N-c*y

theorem liftBox_card (hD : D.Monic) (hc : IsCoprime c D) (N : F[X]) (m : ℕ) :
    ((liftBox N D c m).card:ℝ) ≤ q F^(m-D.natDegree) := by
  unfold q
  norm_cast
  apply monic_class_count hD _ (filter_subset _ _)
  intro x hx y hy
  apply hc.symm.dvd_of_dvd_mul_left
  rw [mul_sub]
  exact thin_difference (mem_filter.mp hx).2 (mem_filter.mp hy).2

theorem lift_inverse_card (hD : D.Monic) (hy : y.Monic) (N : F[X])
    (S : Finset F[X]) (hs : S ⊆ M F (D.natDegree+1)) (hd : ∀ f ∈ S, D ∣ N-f*y) :
    S.card ≤ Fintype.card F^(1+(common y D).natDegree) := by
  obtain ⟨hu,⟨a,ha⟩,⟨b,hb⟩,_⟩ := common_facts hy D
  have ha' : a.Monic := hu.of_mul_monic_left (ha ▸ hy)
  have hb' : b.Monic := hu.of_mul_monic_left (hb ▸ hD)
  have hc := (common_product hu ha' b).mp (by rw [← ha,← hb])
  have he : D.natDegree = (common y D).natDegree+b.natDegree := by
    exact (congrArg natDegree hb).trans (natDegree_mul hu.ne_zero hb'.ne_zero)
  rw [show 1+(common y D).natDegree = D.natDegree+1-b.natDegree by omega]
  apply monic_class_count hb' _ hs
  intro f hf g hg
  have hi := thin_difference (hd f hf) (hd g hg)
  rw [← sub_mul,ha,mul_left_comm] at hi
  conv_lhs at hi => rw [hb]
  rw [mul_dvd_mul_iff_left hu.ne_zero] at hi
  exact hc.symm.dvd_of_dvd_mul_right hi

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

theorem lift_total [Fintype (RayGroup D 1)] (hw : DivisorLimit F d W₀)
    (hD : D.Monic) (hd : D.natDegree ≤ 6*d) (N : F[X]) (m : ℕ)
    (φ : Tag D 1 → F[X]) (hφ : ∀ x, φ x ∈ M F (D.natDegree+1))
    (hi : Function.Injective φ) :
    (∑ x, ((liftBox N D (φ x) m).card:ℝ)) ≤ q F * (W₀*q F^m) := by
  have hq : 0 ≤ q F := by unfold q;positivity
  calc
    _ = ∑ y ∈ M F m, (((univ.filter (fun x => D ∣ N-φ x*y)).card):ℝ) := by
      simp only [liftBox,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      rw [sum_comm]
    _ ≤ ∑ y ∈ M F m, q F^(1+(common y D).natDegree) := by
      apply sum_le_sum
      intro y hy
      unfold q
      norm_cast
      rw [← card_image_of_injective _ hi]
      apply lift_inverse_card hD (mem_M.mp hy).monic N
      · rintro _ hx
        obtain ⟨x,_,rfl⟩ := mem_image.mp hx
        exact hφ x
      intro _ hx
      obtain ⟨x,hu,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hu).2
    _ ≤ _ := by
      simp_rw [pow_add,pow_one]
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (common_tame hw ⟨rfl,hD⟩ hd m) hq

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

theorem lift_sq [Fintype (RayGroup D 1)] (hw : DivisorLimit F d W₀)
    (hD : D.Monic) (hd : D.natDegree ≤ 6*d) (N : F[X]) (m : ℕ)
    (φ : Tag D 1 → F[X]) (hφ : ∀ x, φ x ∈ M F (D.natDegree+1))
    (hi : Function.Injective φ) (hc : ∀ x, IsCoprime (φ x) D)
    (ξ : AddChar F ℂ) (ψ : AddChar F[X] ℂ) :
    ∑ x, ‖ξ (φ x).nextCoeff * unitLiftCount N D (φ x) m ψ‖^2 ≤
      (W₀ * Real.sqrt (q F)^(m-D.natDegree+1+m))^2 := by
  have hq : 0 ≤ q F := by unfold q;positivity
  have hp := hw.pos
  calc
    _ ≤ ∑ x, q F^(m-D.natDegree) * ((liftBox N D (φ x) m).card:ℝ) := by
      apply sum_le_sum
      intro x _
      rw [norm_mul,AddChar.norm_apply,one_mul]
      have hn : ‖unitLiftCount N D (φ x) m ψ‖ ≤ ((liftBox N D (φ x) m).card:ℝ) := by
        unfold unitLiftCount liftBox
        refine (norm_sum_le _ (fun y => ψ y)).trans ?_
        simp [phase_norm]
      exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (liftBox_card hD (hc x) N m) (by positivity))
    _ ≤ q F^(m-D.natDegree)*(q F*(W₀*q F^m)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (lift_total hw hD hd N m φ hφ hi) (by positivity)
    _ ≤ _ := by
      rw [mul_pow,← pow_mul,mul_comm _ 2,pow_mul,Real.sq_sqrt hq,pow_add,pow_add,pow_one]
      calc
        _ = W₀ * (q F^(m-D.natDegree)*q F*q F^m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [hw.one]) (by positivity)

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

theorem link_ray_price {ε : ℝ} (hw : RayLimit F d (A₀ * (q F^(ε/11))^d)) (k : ℕ) :
    (d:ℝ)^4 * ((A₀ * (q F^(ε/11))^d)^7 * q F^k * Real.sqrt (q F)^(d+1)) ≤
      (A₀^11 * Real.sqrt (q F)) * q F ^ ((1/2+ε)*d+k) := by
  have hq : 0 < q F := by unfold q;positivity
  have hp := hw.toDivisorLimit.pos
  have hd : (d:ℝ) ≤ A₀ * (q F^(ε/11))^d := (by linarith [hw.big])
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd 4)
    (by positivity)).trans_eq ?_
  have he : ((1/2+ε)*(d:ℝ)+k) = (ε/11*d)*11 + ((1/2)*d) + (k:ℝ) := by ring
  rw [he,Real.rpow_add hq,Real.rpow_add hq,Real.rpow_natCast,
    Real.rpow_mul_natCast hq.le (1/2),← Real.sqrt_eq_rpow]
  have hv : q F^((ε/11*d)*11) = ((q F^(ε/11))^d)^11 := by
    rw [← Real.rpow_mul_natCast hq.le,← Real.rpow_mul_natCast hq.le]
    norm_num
  rw [hv,pow_succ (Real.sqrt (q F))]
  ring

end
end GFGStep

end

end
end

/- LargeRegion -/
section
section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Good Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

end

section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

def gated (N Q c : F[X]) (m : ℕ) :=
  (liftBox N Q c m).filter fun B =>
    IsCoprime B N ∧ c.nextCoeff+B.nextCoeff + (1-N.nextCoeff) = 0

theorem gated_equiv (hN : N ∈ M F (n+1)) (hc : c ∈ M F j) (hb : B ∈ M F (n+1-j))
    (hj : j ≤ n+1) (hq : Q ∈ M F k) (hk : k ≤ n) :
    (∃ z ∈ M F (n-k), B*c + Q*z = N ∧ IsCoprime (Q*z) N) ↔
      IsCoprime c (Q*N) ∧ B ∈ gated N Q c (n+1-j) := by
  have ht := (mem_M.mp hc).mul (mem_M.mp hb)
  rw [Nat.add_sub_of_le hj] at ht
  have he := complementary_coeff hN (mem_M.mpr ht)
  rw [Monic.nextCoeff_mul (mem_M.mp hc).monic (mem_M.mp hb).monic] at he
  simp only [gated,liftBox,mem_filter,← he,hb,true_and]
  constructor
  · rintro ⟨z,hz,h,hg⟩
    have ha := good_of_eq h hg
    have hq' := (good_form ha.1 h).1
    have hm := (mem_M.mp hq).mul (mem_M.mp hz)
    rw [Nat.add_sub_of_le hk] at hm
    rw [← h,mul_comm c B,add_sub_cancel_left]
    rw [h]
    exact ⟨hq'.symm.mul_right ha.2.1,dvd_mul_right ..,ha.1.2.1,mem_M.mpr hm⟩
  rintro ⟨hu,⟨z,hz⟩,hi,h⟩
  rw [hz] at h
  have hz' : IsMonicOfDegree z (n-k) := (mem_M.mp hq).of_mul_left
    (by rw [Nat.add_sub_of_le hk];exact mem_M.mp h)
  have heq : B*c+Q*z=N := by rw [← hz,mul_comm c B,add_sub_cancel]
  exact ⟨z,mem_M.mpr hz',heq,cop_other heq (hi.mul_left hu.of_mul_right_right)⟩

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

theorem cell_gate_sum (hN : N ∈ M F (n+1)) (hc : c ∈ M F j) (hb : B ∈ M F (n+1-j))
    (hj : j ≤ n+1) (hq : Q ∈ M F k) (hk : k ≤ n) :
    (∑ z ∈ M F (n-k), if B*c+Q*z=N ∧ IsCoprime (Q*z) N then mu c*sideMu false Q z else 0)
      = if IsCoprime c (Q*N) ∧ B ∈ gated N Q c (n+1-j) then mu c*mu Q else 0 := by
  split
  · rename_i h
    obtain ⟨z,hz,he⟩ := (gated_equiv hN hc hb hj hq hk).mpr h
    rw [sum_eq_single_of_mem z hz,ite_eq_left he]
    · rfl
    intro x _ hne
    exact ite_eq_right fun hx => hne (mul_left_cancel₀ (mem_M.mp hq).ne_zero
      (add_left_cancel (hx.1.trans he.1.symm)))
  rename_i h
  apply sum_eq_zero
  exact fun z hz => ite_eq_right fun he => h ((gated_equiv hN hc hb hj hq hk).mp ⟨z,hz,he⟩)

def gateSum (N Q : F[X]) (j m : ℕ) :=
  ∑ c ∈ unitBox (Q*N) j, (mu c:ℂ) * ((gated N Q c m).card:ℂ)

theorem grid_gate (hN : N ∈ M F (n+1)) (hj : j ≤ n+1) (hk : k ≤ n) :
    (grid n N j k false:ℂ) =
      ∑ Q ∈ M F k, (mu Q:ℂ) * gateSum N Q j (n+1-j) := by
  unfold grid cell
  rw [sum_comm,Complex.ofReal_sum]
  apply sum_congr rfl
  intro Q hq
  rw [sum_comm,Complex.ofReal_sum,gateSum,unitBox,sum_filter,mul_sum]
  apply sum_congr rfl
  intro c hc
  rw [sum_congr rfl fun B hb => cell_gate_sum hN hc hb hj hq hk]
  by_cases hu : IsCoprime c (Q*N)
  · simp only [hu,true_and,ite_true,← sum_filter]
    have he : {B ∈ M F (n+1-j) | B ∈ gated N Q c (n+1-j)} = gated N Q c (n+1-j) := by
      ext B
      exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_filter.mp (mem_filter.mp h).1).1)
    rw [he,sum_const,nsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
    ring
  simp [hu]

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

theorem gated_eq (h : Q ∣ c-f) (hc : c.nextCoeff = f.nextCoeff) (N : F[X]) (m : ℕ) :
    gated N Q c m = gated N Q f m := by
  unfold gated liftBox
  rw [hc]
  congr 1
  ext y
  simp only [mem_filter]
  apply and_congr_right
  intro _
  have ha : Q ∣ (N-f*y)-(N-c*y) := by
    rw [sub_sub_sub_cancel_left,← sub_mul]
    exact dvd_mul_of_dvd_left h y
  exact ⟨fun hd => (dvd_sub_left hd).mp ha,fun hd => (dvd_sub_right hd).mp ha⟩

theorem gateSum_rows [Fintype (RayGroup Q 1)] (N : F[X]) (j m : ℕ)
    (φ : Tag Q 1 → F[X]) (hφ : ∀ x, (φ x).Monic)
    (hc : ∀ x, IsCoprime (φ x) Q) (ht : ∀ x, rayTag Q 1 (φ x) = x.toMul) :
    gateSum N Q j m = ∑ x, rowMu Q (Q*N) j x * ((gated N Q (φ x) m).card:ℂ) := by
  symm
  calc
    _ = ∑ x : Tag Q 1, ∑ f ∈ tagClass Q j x,
        if IsCoprime f (Q*N) then (mu f:ℂ)*((gated N Q f m).card:ℂ) else 0 := by
      apply sum_congr rfl
      intro x _
      rw [rowMu,sum_mul]
      apply sum_congr rfl
      intro f hf
      obtain ⟨hu,hx⟩ := mem_tagClass.mp hf
      obtain ⟨hm,hi⟩ := mem_filter.mp hu
      have he : rayTag Q 1 f = rayTag Q 1 (φ x) := by rw [ht,← hx];rfl
      obtain ⟨hf',he'⟩ := (tag_eq 1 (mem_M.mp hm).monic (hφ x) hi (hc x)).mp he
      have hn := X_pow_dvd_iff.mp he' 1 (by decide)
      rw [coeff_sub,coeff_one_reverse,coeff_one_reverse,sub_eq_zero] at hn
      rw [gated_eq hf' hn]
      split <;> simp
    _ = _ := by
      rw [sum_together,gateSum,unitBox,unitBox,sum_filter,sum_filter]
      apply sum_congr rfl
      intro f _
      by_cases h : IsCoprime f (Q*N)
      · rw [ite_eq_left h,ite_eq_left h.of_mul_right_left]
      simp [h]

theorem gated_sq [Fintype (RayGroup Q 1)] (hw : DivisorLimit F d W₀)
    (hQ : Q.Monic) (hd : Q.natDegree ≤ 6*d) (N : F[X]) (m : ℕ)
    (φ : Tag Q 1 → F[X]) (hφ : ∀ x, φ x ∈ M F (Q.natDegree+1))
    (hi : Function.Injective φ) (hc : ∀ x, IsCoprime (φ x) Q) :
    ∑ x, ((gated N Q (φ x) m).card:ℝ)^2 ≤
      (W₀ * Real.sqrt (q F)^(m-Q.natDegree+1+m))^2 := by
  refine le_trans ?_ (lift_sq hw hQ hd N m φ hφ hi hc 1 1)
  apply sum_le_sum
  intro x _
  simp only [unitLiftCount,one_apply,one_mul,sum_const,nsmul_eq_mul,mul_one,Complex.norm_natCast]
  exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (card_filter_le ..)) 2

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

theorem gateSum_price (hw : RayLimit F (2*d) W₀)
    (hN : N ∈ M F d) (hd : 0 < d) (hj : j ≤ d) (hQ : Q ∈ M F k) (hk : k ≤ d) :
    ‖gateSum N Q j (d-j)‖ ≤ W₀^6 * Real.sqrt (q F)^(d+1+(d-j-k)) := by
  have hq := (mem_M.mp hQ).monic
  have ht := (mem_M.mp hQ).natDegree_eq
  have hm := (mem_M.mp hN).monic
  let _ := rayFintype hq.ne_zero 1
  have hp := hw.toDivisorLimit.pos
  choose φ hφ hc hct using (fun x : Tag Q 1 => ray_surjective hq
    (le_refl (Q.natDegree+1)) x.toMul)
  have hi : Function.Injective φ := by
    intro x y h
    have hx := hct x
    rw [h,hct] at hx
    exact congrArg Additive.ofMul hx.symm
  rw [gateSum_rows N j (d-j) φ (fun x => (hφ x).monic) hc hct]
  refine (norm_sum_le ..).trans ?_
  simp_rw [norm_mul,Complex.norm_natCast]
  have hs := gated_sq hw.toDivisorLimit hq (by omega) N (d-j) φ
    (fun x => mem_M.mpr (hφ x)) hi hc
  have hr := rowMu_energy hw hq (hq.mul hm) (by omega)
    (by rw [natDegree_mul hq.ne_zero hm.ne_zero,ht,(mem_M.mp hN).natDegree_eq];omega)
    (by omega : j ≤ 2*d)
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ (fun x => ‖rowMu Q (Q*N) j x‖)
    (fun x => ((gated N Q (φ x) (d-j)).card:ℝ))).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt hr) (Real.sqrt_le_sqrt hs)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_sq (by positivity),Real.sqrt_sq (by positivity),mul_mul_mul_comm,
    ← pow_succ,← pow_add,show j+(d-j-Q.natDegree+1+(d-j))=d+1+(d-j-k) by omega]

theorem grid_first_ray (hw : RayLimit F (2*(n+1)) W₀)
    (hN : N ∈ M F (n+1)) (hj : j ≤ n+1) (hk : k ≤ n) :
    |grid n N j k false| ≤ W₀^7 * q F^max k (n+1-j) * Real.sqrt (q F)^(n+1+1) := by
  have hq : 1 ≤ q F := by unfold q;exact_mod_cast Fintype.card_pos
  have hq' := zero_lt_one.trans_le hq
  have hp := hw.toDivisorLimit.pos
  rw [← Real.norm_eq_abs,← Complex.norm_real,grid_gate hN hj hk]
  have hb : ((M F k).card:ℝ) ≤ q F^k := by rw [card_M,Nat.cast_pow];exact le_rfl
  refine (complex_card_bound (by positivity : 0 ≤ W₀^6 * Real.sqrt (q F)^(n+1+1+(n+1-j-k)))
    hb ?_).trans ?_
  · intro Q hQ
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mu_le _)).trans
      (gateSum_price hw hN (by omega) hj hQ (by omega))
  rw [pow_add (Real.sqrt (q F)) (n+1+1)]
  calc
    _ = W₀^6 * (q F^k * Real.sqrt (q F)^(n+1-j-k)) * Real.sqrt (q F)^(n+1+1) := by ring
    _ ≤ _ := by
      rw [show max k (n+1-j) = k+(n+1-j-k) by omega,pow_add (q F)]
      have hr : Real.sqrt (q F) ≤ q F := by
        apply (Real.sqrt_le_iff).mpr
        exact ⟨hq'.le,by nlinarith⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (pow_le_pow_right₀ hw.toDivisorLimit.one (by decide))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr _) (by positivity))
        (by positivity) (by positivity)) (by positivity)

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

theorem RayLimit.lower (hw : RayLimit F (2*d) W₀) : RayLimit F d W₀ where
  big := le_trans (add_le_add_left (Nat.cast_le.mpr (by omega : d ≤ 2*d)) 1) hw.big
  divBound hf ht := hw.divBound hf (by omega)
  price := by
    intro D E k t _ hD hE hd he ht
    exact hw.price hD hE (by omega) (by omega) (by omega)

theorem ray_twice (hr : 4 ≤ q F) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, RayLimit F (2*d) (C * (q F^ε)^d) := by
  obtain ⟨C,hC,h⟩ := tame_ray hr (by positivity : 0 < ε/2)
  have hq : 0 ≤ q F := by linarith
  refine ⟨C,hC,fun d => ?_⟩
  have hd := h (2*d)
  rw [pow_mul,← Real.rpow_mul_natCast hq, Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    at hd
  exact hd

theorem grid_ray_price (hr : 4 ≤ q F) {θ : ℝ} (hθ : θ < 11/24) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ N ∈ M F (n+1), ∀ j k : ℕ,
    j ≤ n+1 → k ≤ n → ((max k (n+1-j):ℕ):ℝ) ≤ θ*((n:ℝ)+1) →
    ((n:ℝ)+1)^4 * |grid n N j k false| ≤ C * target (q F) n := by
  have hq : 1 ≤ q F := by linarith
  have hp := zero_lt_one.trans_le hq
  let ε := 11/24-θ
  have he : 0 < ε := sub_pos.mpr hθ
  obtain ⟨C,hC,hw⟩ := ray_twice hr (by positivity : 0 < ε/11)
  refine ⟨C^11 * Real.sqrt (q F),by positivity,fun n N hN j k hj hk hm => ?_⟩
  have ht := grid_first_ray (hw (n+1)) hN hj hk
  have hu := (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ((n+1:ℕ):ℝ)^4)).trans
    (link_ray_price (hw (n+1)).lower (max k (n+1-j)))
  rw [Nat.cast_succ] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq
    (by unfold ε;linarith)) (by positivity))

def highCut (n : ℕ) := 783*n/1000

def rayCut (n : ℕ) := 527*(n+1)/1150

theorem low_col (hn : 2 ≤ n) (hj : highCut n < j) : n+1-j ≤ rayCut n := by
  unfold highCut at hj
  unfold rayCut
  omega

theorem first_band (hr : 4 ≤ q F) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ N ∈ M F (n+1), ∀ j k : ℕ,
    highCut n < j → j ≤ n+1 → k ≤ rayCut n →
    ((n:ℝ)+1)^4 * |grid n N j k false| ≤ C * target (q F) n := by
  obtain ⟨C,hC,h⟩ := grid_ray_price hr (by norm_num : (527:ℝ)/1150 < 11/24)
  refine ⟨C,hC,fun n hn N hN j k hj hj' hk => h n N hN j k hj' ?_ ?_⟩
  · unfold rayCut at hk;omega
  have he := max_le hk (low_col hn hj)
  unfold rayCut at he
  have hu : 1150*(↑(max k (n+1-j)):ℝ) ≤ 527*((n:ℝ)+1) := by
    exact_mod_cast (show 1150*max k (n+1-j) ≤ 527*(n+1) by omega)
  linarith

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

theorem grid_reflect (hk : k ≤ n) (j : ℕ) (N : F[X]) :
    grid n N j (n-k) false = grid n N j k true := by
  unfold grid cell
  rw [Nat.sub_sub_self hk]
  apply sum_congr rfl
  intro B _
  simp_rw [sum_comm (s := M F j) (t := M F k)]
  rw [sum_comm (s := M F (n-k))]
  apply sum_congr rfl
  intro Q _
  rw [sum_comm (s := M F (n-k))]
  apply sum_congr rfl
  intro c _
  exact sum_congr rfl fun z _ => by rw [mul_comm z Q];rfl

theorem piece_grid_full (hN : N ∈ M F (n+1)) (hj : j ≤ n+1) :
    -piece n N j = ∑ k ∈ range (n+1), (k:ℝ)*grid n N j k false := by
  rw [piece_eq_rows (mem_M.mp hN) hj,neg_neg,split_degrees]
  unfold row
  apply congrArg₂ (· + ·)
  · rfl
  simp only [sideDegree,sideRange,ite_true]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [grid_reflect (by omega)]

def firstBlock (n : ℕ) (N : F[X]) (r : ℕ) :=
  ∑ j ∈ Icc (r+1) (n+1), ∑ k ∈ range (rayCut n+1), (j:ℝ)*k*grid n N j k false

def secondBlock (n : ℕ) (N : F[X]) (r : ℕ) :=
  ∑ j ∈ Icc (r+1) (n+1), ∑ k ∈ Icc (rayCut n+1) n, (j:ℝ)*k*grid n N j (n-k) true

def selectedTail (n : ℕ) (N : F[X]) (r : ℕ) :=
  -(∑ j ∈ Icc (r+1) (n+1), (j:ℝ)*piece n N j)

theorem selected_blocks (hN : N ∈ M F (n+1)) (r : ℕ) :
    selectedTail n N r = firstBlock n N r + secondBlock n N r := by
  have he : rayCut n ≤ n := by unfold rayCut;omega
  rw [selectedTail,firstBlock,secondBlock,← sum_neg_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [← mul_neg,piece_grid_full hN (mem_Icc.mp hj).2,← sum_range_add_sum_Ico
    (fun i => (i:ℝ)*grid n N j i false) (Nat.succ_le_succ he),
    show Ico (rayCut n+1) n.succ = Icc (rayCut n+1) n by ext; simp,mul_add,mul_sum,mul_sum]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun i _ => (mul_assoc ..).symm
  apply sum_congr rfl
  intro i hi
  have ha := grid_reflect (Nat.sub_le n i) j N
  rw [Nat.sub_sub_self (mem_Icc.mp hi).2] at ha
  rw [← ha,mul_assoc]

theorem weighted_grid_estimate {s : Finset ℕ} {V : ℕ → ℕ → ℝ} (hr : 0 ≤ A₀)
    (hc : (s.card:ℝ) ≤ (n:ℝ)+1) (hs : ∀ k ∈ s, k ≤ n)
    (h : ∀ j, r < j → j ≤ n+1 → ∀ k ∈ s, ((n:ℝ)+1)^4 * |V j k| ≤ A₀) :
    |∑ j ∈ Icc (r+1) (n+1), ∑ k ∈ s, (j:ℝ)*k*V j k| ≤ A₀ := by
  let d := (n:ℝ)+1
  let B := A₀/d^4
  have hd : 0 < d := by unfold d;positivity
  have hp : 0 < d^4 := by positivity
  have hb : 0 ≤ B := by unfold B;positivity
  have he : d*(d*(d*d*B)) = A₀ := (show d*(d*(d*d*B)) = d^4*B by ring).trans
    (mul_div_cancel₀ _ hp.ne')
  refine le_trans ?_ he.le
  apply abs_sum_card (by positivity)
  · rw [Nat.card_Icc];unfold d;exact_mod_cast (show n+1+1-(r+1) ≤ n+1 by omega)
  intro j hj
  have hj' := mem_Icc.mp hj
  apply abs_sum_card (by positivity) hc
  intro k hk
  apply abs_weight (by positivity)
  · unfold d
    exact mul_le_mul (by exact_mod_cast hj'.2)
      (by exact_mod_cast ((hs k hk).trans (Nat.le_succ _))) (by positivity) (by positivity)
  exact (le_div_iff₀' hp).mpr (h j hj'.1 hj'.2 k hk)

theorem first_block (hr : 4 ≤ q F) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ N ∈ M F (n+1), ∀ r, highCut n ≤ r →
      |firstBlock n N r| ≤ C * target (q F) n := by
  obtain ⟨C,hC,h⟩ := first_band hr
  refine ⟨C,hC,fun n hn N hN r hr' => ?_⟩
  have hh : rayCut n ≤ n := by unfold rayCut;omega
  have ht := target_pos (by linarith : 0 < q F) n
  apply weighted_grid_estimate (by positivity)
  · rw [card_range];exact_mod_cast Nat.succ_le_succ hh
  · intro k hk;rw [mem_range] at hk;omega
  intro j hj hj' k hk
  exact h n hn N hN j k (hr'.trans_lt hj) hj' (Nat.le_of_lt_succ (mem_range.mp hk))

end
end GFGStep

end

end

section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

def selectedHead (n : ℕ) (N : F[X]) (h : ℕ) :=
  -(∑ j ∈ range (h+1), (j:ℝ)*piece n N j)

theorem selected_head (hN : N ∈ M F (n+1)) (hh : h ≤ n) :
    restricted n N = selectedHead n N h + selectedTail n N h := by
  have he (a : ℕ) (ha : a ≤ n) :
      selectedHead n N a + selectedTail n N a =
        -(∑ j ∈ range (n+1+1), (j:ℝ)*piece n N j) := by
    rw [selectedHead,selectedTail,← neg_add,
      show Icc (a+1) (n+1) = Ico (a+1) (n+1+1) by ext; simp,
      sum_range_add_sum_Ico _ (by omega)]
  exact (restricted_eq (mem_M.mp hN)).trans ((he _ (cut_le n)).trans (he _ hh).symm)

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

end
end

/- PrimitiveCells -/
section
section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

theorem sieve_dvd (hN : IsMonicOfDegree N d) (y : F[X]) :
    (if IsCoprime y N then (1:ℂ) else 0) =
      ∑ u ∈ monDiv d N with u ∣ y, (mu u : ℂ) := by
  have hc := (common_facts hN.monic y).1
  have hh : IsMonicOfDegree (common N y) (common N y).natDegree := ⟨rfl,hc⟩
  have hs : (monDiv d N).filter (· ∣ y) = monDiv (common N y).natDegree (common N y) := by
    ext u
    rw [mem_filter,mem_monDiv hN,mem_monDiv hh,dvd_common_iff_any,and_assoc]
  have he : (common N y).natDegree = 0 ↔ IsCoprime y N := by
    rw [isCoprime_comm,← common_isUnit]
    exact ⟨fun h => by rw [hc.natDegree_eq_zero.mp h];exact isUnit_one,
      fun h => hc.natDegree_eq_zero.mpr (hc.eq_one_of_isUnit h)⟩
  rw [hs,← Complex.ofReal_sum,mu_divisors hh]
  simp [he,apply_ite Complex.ofReal]

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

end

section
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

end
end GFGStep

end

end
end
