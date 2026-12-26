import Conjectures.TriangleLogSaving.Ov01.Model
import Conjectures.TriangleLogSaving.Ou02.Classification
import Conjectures.TriangleLogSaving.Ou02.Upper

namespace OV03
open PairErasure Finset OV01
open scoped Classical

abbrev Rows := Finset (Finset ℕ)

def Mode (C : Finset ℕ) (F : Rows) : Prop :=
  ∃ w v : ℕ → ℝ, Pos w ∧ Pos v ∧ (¬ ∀ x ∈ D, w x = v x) ∧
    (∀ U ∈ insert C M, (obs U w)^2 = (obs U v)^2) ∧
    (∀ U, U ∈ F ↔ U ∈ insert C M ∧ obs U w ≠ obs U v)

noncomputable def modes (C : Finset ℕ) :=
  ((insert C M).powersetCard 3).filter (Mode C)

noncomputable def core :=
  (M.powersetCard 3).filter fun F => ∀ C ∈ OU02.fixes, Mode C F

noncomputable def hist (n : ℕ) :=
  (OU02.fixes.filter fun C => (modes C).card = n).card

theorem fix_eq : OU02.fixes = OU02.winners := OU02.classify_fixes OU02.upper

theorem fix_mem {b : ℕ} (hb : b ∈ range 42) : OU02.winner b ∈ OU02.fixes :=
  OU02.admitted (mem_image_of_mem _ hb)

theorem fix_sub {C : Finset ℕ} (hc : C ∈ OU02.fixes) : C ⊆ D :=
  mem_powerset.mp (mem_filter.mp hc).1

theorem fix_out {C : Finset ℕ} (hc : C ∈ OU02.fixes) : C ∉ M := by
  rw [← OU02.original]
  exact (mem_filter.mp hc).2.2.2.1

theorem fix_double {C : Finset ℕ} (hc : C ∈ OU02.fixes) :
    ∀ F ∈ (insert C M).powersetCard 2, Full (insert C M \ F) := by
  rw [← OU02.original]
  exact (mem_filter.mp hc).2.2.2.2.2

end OV03
