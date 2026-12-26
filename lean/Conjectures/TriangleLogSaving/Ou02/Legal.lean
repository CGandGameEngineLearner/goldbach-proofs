import Conjectures.TriangleLogSaving.Ou02.Winners

namespace OU02
open Finset
open scoped Classical

namespace Lower

/- The parity check uses XOR certificates as in Ol04.LawCert, with the
   erased set and the target cuts of this problem. -/
open OL.Law

private def combine : List ℕ → ℕ
  | [] => 0
  | i :: xs => (if i = 175 then OL.Law.full else OL.R i) ^^^ combine xs

private def sources (v : ℕ) := (List.range 176).filter fun i =>
  v.testBit i && (i == 175 || decide (i ∉ L))

private lemma validDot {W : Finset ℕ} (hW : W ∈ laws) {xs : List ℕ}
    (hx : ∀ i ∈ xs, i = 175 ∨ i ∈ I \ L) : dot (combine xs) (mark W) = false := by
  obtain ⟨hs,he,hb⟩ := mem_filter.mp hW
  have hsub := mem_powerset.mp hs
  have hw : ∀ x ∈ D, (mark W).testBit x = true ↔ x ∈ W := fun x _ => mem_mark W x
  induction xs with
  | nil =>
    have h : ∀ x ∈ D, (0 : ℕ).testBit x = true ↔ x ∈ (∅ : Finset ℕ) := by simp
    exact (dot_spec hsub h hw).mpr (by simp)
  | cons i xs ih =>
    have hrow : dot (if i = 175 then OL.Law.full else OL.R i) (mark W) = false := by
      rcases hx i (List.mem_cons_self ..) with rfl|hi
      · rw [ite_eq_left rfl,dot_spec hsub full_eq hw,inter_eq_right.mpr (show W ⊆ OL.D from hsub)]
        exact he
      · have hiI := (mem_sdiff.mp hi).1
        have hn : i ≠ 175 := ne_of_lt (mem_range.mp hiI)
        rw [ite_eq_right hn,dot_spec hsub (OL.R_eq _ hiI) hw]
        exact hb _ (mem_image.mpr ⟨i,hi,rfl⟩)
    rw [combine,dot_add,hrow,ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))]
    rfl

private lemma good {C : Finset ℕ} {v : ℕ} (hc : combine (sources v) = mark C) : ok C := by
  intro W hW
  have hv : ∀ i ∈ sources v, i = 175 ∨ i ∈ I \ L := by
    intro i hi
    simp only [sources,List.mem_filter,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,
      beq_iff_eq,decide_eq_true_eq] at hi
    rcases hi.2.2 with h | h
    · exact .inl h
    · by_cases h' : i = 175
      · exact .inl h'
      · exact .inr (mem_sdiff.mpr ⟨mem_range.mpr (by omega : i < 175),h⟩)
  have hz := validDot hW hv
  rw [hc] at hz
  exact (dot_spec (U := C) (u := mark C) (w := mark W)
    (mem_powerset.mp (mem_filter.mp hW).1) (fun x _ => mem_mark C x)
    (fun x _ => mem_mark W x)).mp hz


private def witness : ℕ → ℕ
  | 0 => 0xc913da462e06001c54314d6af1b400f07d6115e0567
  | 1 => 0x157cb718e772882f02f5f076ba5e46a7f831590ae17
  | 2 => 0xa53655034e01dde84e22ac912d127354149f2e5da5
  | 3 => 0x423f4b90ada89f8a25b4f716e53a11e578323d73f0b
  | 4 => 0x423f4b90ada8808a25b4f716653a11e478323d73f0a
  | 5 => 0x824533bcd46936c17fe0efde79a83a7153be1406e8
  | 6 => 0x22292e45bd341588685bc03b6e5b7c2d4c354efb81
  | 7 => 0xc913da462c06001c54314d6af1b400f07d6115e0567
  | 8 => 0xe34bcd7f5839165a59815595a9a65f0255b80065ef
  | 9 => 0x18b434ba57918a3c05caba609fe560e3182353b4c52
  | 10 => 0xdc883a2b0e30213073f4a1625bb2644e0120abe245
  | 11 => 0x42dd7e3e66cf17fb61b69ff24bdb971755c0b27b807
  | 12 => 0x1c9d323c562a9d51d334dd3fddb2e4b30f04a52d6d29
  | 13 => 0x1c9d323c562a1d51d334dd3fddb2e4b30f04a52d6d29
  | 14 => 0x8ab2e71f0c978051d36e89fdcf4fead1bc480922bce
  | 15 => 0xa53655034e01fde84e22ac912d127354149f2e5da5
  | 16 => 0x100d9d3f938c94749e6bc76d9a7891e55740252b74e4
  | 17 => 0xda0f56ee5d0dcb20d326c6fcec745d0340f915ef618
  | 18 => 0xe34bcf7f5839165a59815595a9a65f0255b80065ef
  | 19 => 0x14243ffbb665a942aa456f0e5cce133b539617707f8d
  | 20 => 0xc9173ee9562d8c2f54c46969ed92a55468c239d889e
  | 21 => 0xdeb8e7242792409840497cbf80548141e1528085af5
  | 22 => 0x62292e45bd341588685bc03b6e5b7c2d4c354efb81
  | 23 => 0x8ab2e71f0c978851d36e89fdcf4fead1bc480922bce
  | 24 => 0xfc883a2b0e30213073f4a1625bb2644e0120abe245
  | 25 => 0x1ab434ba57918a3c05caba609fe560e3182353b4c52
  | 26 => 0x177cb718e772882f02f5f076ba5e46a7f831590ae17
  | 27 => 0x14a43ffbb665a942aa456f0e5cce133b539617707f8d
  | 28 => 0xdeb8e7240792409840497cbf80548141e1528085af5
  | 29 => 0x1d05ff68a06b7c293c0a4b41070318a60f579462bb48
  | 30 => 0x42dd7e2e66cf17fb61b69ff24bdb971755c0b27b807
  | 31 => 0x14334722c01f742d6f76542b008fb09463420fb94335
  | 32 => 0x100d9d3f938d94749e6bc76d9a7891e55740252b74e4
  | 33 => 0x1c334722c01f742d6f76542b008fb09463420fb94335
  | 34 => 0xc9173ee9562c8c2f54c46969ed92a55468c239d889e
  | 35 => 0xd05ff68a06b7c293c0a4b41070318a60f579462bb48
  | 36 => 0x824533fcd46936c17fe0efde79a83a7153be1406e8
  | 37 => 0xdf48e7240792409800497caf80548140a552c007af5
  | 38 => 0xda0756ee5d0dcb20d326c6fcec745d0340f915ef618
  | 39 => 0x423f4b90ada9408a25b4f716653a11e478323d73f08
  | 40 => 0x423f4b90ada95f8a25b4f716e53a11e578323d73f09
  | 41 => 0xdeb8e7240792409800497caf80548140a552c087af5
  | _ => 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private lemma passed : ∀ k ∈ range 42, combine (sources (witness k)) = mark (winner k) := by
  decide +kernel

lemma winner_ok {k : ℕ} (h : k ∈ range 42) : ok (winner k) :=
  good (passed k h)

end Lower
end OU02
