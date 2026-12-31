import Conjectures.TriangleLogSaving.Dn06.Sieve

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

def stripes (R : Rows) (d : ℕ) (keys : List ℕ) (errs : List (ℕ × ℕ)) : Bool :=
  (List.range ((mhi d - mlo d)/2048+1)).all fun i =>
    (List.range' (mlo d + 2048*i) (min 2048 (mhi d - (mlo d + 2048*i)))).all
      (testRow R d keys errs)

lemma stripes_ok {R : Rows} (htab : RowsOK R) {d : ℕ} {keys : List ℕ} {errs : List (ℕ × ℕ)}
    (hd : 0 < d) (h : stripes R d keys errs = true) : hits d keys := by
  apply sweep_ok htab (errs := errs) hd
  apply List.all_eq_true.mpr
  intro m hm
  obtain ⟨hlo,hhi⟩ := List.mem_range'_1.mp hm
  have hs : (m - mlo d)/2048 < (mhi d - mlo d)/2048+1 := by omega
  have ht := List.all_eq_true.mp h _ (List.mem_range.mpr hs)
  exact List.all_eq_true.mp ht _ (List.mem_range'_1.mpr (by omega))

end JDN
end
