import Conjectures.TriangleLogSaving.Lp01.PData
import Conjectures.TriangleLogSaving.Lp01.Columns

namespace LP01

theorem compare_certified {l r : Finset ℕ} {n a b q d : ℕ}
    (s : Sheet l n a q) (t : Sheet r n b q) (hb : a = b + d) :
    l ⊆ A ∧ r ⊆ A ∧ same l r ∧ G l = G r + d :=
  ⟨s.1,t.1,sameSheet s t,by rw [s.2.2.1,t.2.2.1,hb]⟩

end LP01
