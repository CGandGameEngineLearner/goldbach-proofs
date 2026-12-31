import Conjectures.TriangleLogSaving.Lc02.Values
import Conjectures.TriangleLogSaving.Lc02.KeyDup

namespace LC02

private def archive : List Batch :=
  [⟨L_0,R_0,F_0⟩,
   ⟨L_1,R_1,F_1⟩,
   ⟨L_2,R_2,F_2⟩,
   ⟨L_3,R_3,F_3⟩,
   ⟨L_4,R_4,F_4⟩,
   ⟨L_5,R_5,F_5⟩,
   ⟨L_6,R_6,F_6⟩,
   ⟨L_7,R_7,F_7⟩,
   ⟨L_8,R_8,F_8⟩,
   ⟨L_9,R_9,F_9⟩,
   ⟨L_10,R_10,F_10⟩,
   ⟨L_11,R_11,F_11⟩]

theorem combined (rules : Batch.Rules)
    (l0 : Valid L_0) (r0 : Valid R_0) (f0 : Valid F_0)
    (l1 : Valid L_1) (r1 : Valid R_1) (f1 : Valid F_1)
    (l2 : Valid L_2) (r2 : Valid R_2) (f2 : Valid F_2)
    (l3 : Valid L_3) (r3 : Valid R_3) (f3 : Valid F_3)
    (l4 : Valid L_4) (r4 : Valid R_4) (f4 : Valid F_4)
    (l5 : Valid L_5) (r5 : Valid R_5) (f5 : Valid F_5)
    (l6 : Valid L_6) (r6 : Valid R_6) (f6 : Valid F_6)
    (l7 : Valid L_7) (r7 : Valid R_7) (f7 : Valid F_7)
    (l8 : Valid L_8) (r8 : Valid R_8) (f8 : Valid F_8)
    (l9 : Valid L_9) (r9 : Valid R_9) (f9 : Valid F_9)
    (l10 : Valid L_10) (r10 : Valid R_10) (f10 : Valid F_10)
    (l11 : Valid L_11) (r11 : Valid R_11) (f11 : Valid F_11)
    : ∃ S T, valid 12 S T := by
  have nd : (archive.flatMap Batch.keys).Nodup := by
    simp only [archive,List.flatMap_cons,List.flatMap_nil,Batch.keys]
    exact every_key
  refine Batch.assemble rules archive ?_ nd
  simp only [archive,List.forall_mem_cons]
  exact ⟨
    ⟨l0,r0,f0,counts_0,perm_ok readEq_0⟩,
    ⟨l1,r1,f1,counts_1,perm_ok readEq_1⟩,
    ⟨l2,r2,f2,counts_2,perm_ok readEq_2⟩,
    ⟨l3,r3,f3,counts_3,perm_ok readEq_3⟩,
    ⟨l4,r4,f4,counts_4,perm_ok readEq_4⟩,
    ⟨l5,r5,f5,counts_5,perm_ok readEq_5⟩,
    ⟨l6,r6,f6,counts_6,perm_ok readEq_6⟩,
    ⟨l7,r7,f7,counts_7,perm_ok readEq_7⟩,
    ⟨l8,r8,f8,counts_8,perm_ok readEq_8⟩,
    ⟨l9,r9,f9,counts_9,perm_ok readEq_9⟩,
    ⟨l10,r10,f10,counts_10,perm_ok readEq_10⟩,
    ⟨l11,r11,f11,counts_11,perm_ok readEq_11⟩,by simp⟩

end LC02
