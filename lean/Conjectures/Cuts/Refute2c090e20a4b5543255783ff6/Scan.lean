import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Assemble
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.ScanABCD
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.ScanE
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.ScanF
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.ScanG

open OA09Flags
namespace OA09Search


open OA09Fix

theorem scan :
    (per 17).all (inspect (tailOwners.map per)) = true := by
  change out17.all _ = true
  rw [← probe_eq, out17]
  simp only [List.all_append, checkedA, checkedB, checkedC, checkedD, checkedE, checkedF, checkedG, Bool.and_self]

theorem covered {r : Table} (h : Laws r)
    (g : ∀ i ∈ I, grade (r i) = grade (KAO.r i))
    (hb : countEd r I ≤ 6) :
    ∃ k < 736, ∀ y, (shows book (target k) y ∨
      (∃ i ∈ fixedIndices, mark (KAO.r i) = y)) ↔ ∃ i ∈ I, mark (r i) = y := by
  classical
  have cp := choices h g
  unfold hasChoice at cp
  choose! f hf hv using cp
  obtain ⟨budget,flags,rows⟩ := gather h hb hv owners_ok.1 owners_ok.2
  have good := OA09Flags.passes_of h flags
  obtain ⟨k,hk,eq⟩ := inspect_ok f per 17 tailOwners
    (fun i hi => hf i (by rw [← owners_ok.2]; exact List.mem_toFinset.mpr hi)) budget good scan
  refine ⟨k,hk,?_⟩
  rw [eq]
  exact rows

end OA09Search
