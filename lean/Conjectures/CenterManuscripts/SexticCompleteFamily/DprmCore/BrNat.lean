import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BrPoly
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BrEnc

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
Bridge B3: assembling T1 (`DPRMNat`) from the Partrec hypothesis.
-/

namespace DprmCore

open Dioph Encodable
open scoped Vector3

/-- Index map from `Fin 2` to `Fin2 2`. -/
def fin2Idx : Fin 2 → Fin2 2 := fun i => if i = 0 then Fin2.fz else Fin2.fs Fin2.fz

theorem graph_vec_dioph (g : ℕ →. ℕ) (h : Dioph {v : Fin 2 → ℕ | v 1 ∈ g (v 0)}) :
    Dioph {v : Vector3 ℕ 2 | v &1 ∈ g (v &0)} := by
  refine Dioph.ext (reindex_dioph (Fin2 2) fin2Idx h) fun v => ?_
  exact Iff.rfl

/-- The domain of a function with Diophantine graph, evaluated at the code
of a tuple, is Diophantine. -/
theorem dioph_dom_encode {k : ℕ} (g : ℕ →. ℕ) (h : Dioph {v : Fin 2 → ℕ | v 1 ∈ g (v 0)}) :
    Dioph {v : Fin k → ℕ | (g (@encode _ Primcodable.toEncodable v)).Dom} := by
  have hE : DiophFn fun u : Option (Fin k) → ℕ =>
      @encode _ Primcodable.toEncodable (u ∘ some) :=
    reindex_diophFn some (encode_finArrow_diophFn k)
  have h1 : Dioph {u : Option (Fin k) → ℕ |
      u none ∈ g (@encode _ Primcodable.toEncodable (u ∘ some))} :=
    dioph_comp2 (S := fun a b => b ∈ g a) hE (proj_dioph none) (graph_vec_dioph g h)
  refine Dioph.ext (ex1_dioph h1) fun v => ?_
  constructor
  · rintro ⟨x, hx⟩
    exact Part.dom_iff_mem.2 ⟨x, hx⟩
  · intro hd
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 hd
    exact ⟨x, hx⟩

/-- T1 from the Partrec hypothesis. -/
theorem dprmNat_of (hP : PartrecDiophStatement) : DPRMNat := by
  intro k V hV
  obtain ⟨g, hg, hgV⟩ := rePred_nat_partrec hV
  have hD := dioph_dom_encode (k := k) g (hP g hg)
  obtain ⟨m, Q, hQ⟩ := dioph_to_mv hD
  exact ⟨m, Q, fun v => (hgV v).trans (hQ v)⟩

end DprmCore
