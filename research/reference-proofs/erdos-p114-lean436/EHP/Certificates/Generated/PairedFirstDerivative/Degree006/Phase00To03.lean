module

public import EHP.Certificates.Generated.PairedFirstDerivative.Degree006.Data

@[expose] public section
namespace EHP.Certificates.PairedFirstDerivative

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

private theorem area6_0_from0 : ∀ j : Fin 4, 8836 ≤ area6 0 (0+j.val) := by decide +kernel

private theorem area6_0_from4 : ∀ j : Fin 4, 8836 ≤ area6 0 (4+j.val) := by decide +kernel

private theorem area6_0_from8 : ∀ j : Fin 4, 8836 ≤ area6 0 (8+j.val) := by decide +kernel

private theorem area6_0_from12 : ∀ j : Fin 4, 8836 ≤ area6 0 (12+j.val) := by decide +kernel

private theorem area6_0_from16 : ∀ j : Fin 4, 8836 ≤ area6 0 (16+j.val) := by decide +kernel

private theorem area6_0_from20 : ∀ j : Fin 4, 8836 ≤ area6 0 (20+j.val) := by decide +kernel

private theorem area6_0_from24 : ∀ j : Fin 4, 8836 ≤ area6 0 (24+j.val) := by decide +kernel

private theorem area6_0_from28 : ∀ j : Fin 4, 8836 ≤ area6 0 (28+j.val) := by decide +kernel

private theorem area6_0_from32 : ∀ j : Fin 4, 8836 ≤ area6 0 (32+j.val) := by decide +kernel

private theorem area6_0_from36 : ∀ j : Fin 4, 8836 ≤ area6 0 (36+j.val) := by decide +kernel

private theorem area6_0_from40 : ∀ j : Fin 4, 8836 ≤ area6 0 (40+j.val) := by decide +kernel

private theorem area6_0_from44 : ∀ j : Fin 4, 8836 ≤ area6 0 (44+j.val) := by decide +kernel

private theorem area6_0_from48 : ∀ j : Fin 4, 8836 ≤ area6 0 (48+j.val) := by decide +kernel

private theorem area6_0_from52 : ∀ j : Fin 4, 8836 ≤ area6 0 (52+j.val) := by decide +kernel

private theorem area6_0_from56 : ∀ j : Fin 4, 8836 ≤ area6 0 (56+j.val) := by decide +kernel

private theorem area6_0_from60 : ∀ j : Fin 4, 8836 ≤ area6 0 (60+j.val) := by decide +kernel

private theorem area6_0_from64 : ∀ j : Fin 4, 8836 ≤ area6 0 (64+j.val) := by decide +kernel

private theorem area6_0_from68 : ∀ j : Fin 4, 8836 ≤ area6 0 (68+j.val) := by decide +kernel

theorem phase6_0 : ∀ k : Fin 72, 8836 ≤ area6 0 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_0_from0 ⟨0, by decide⟩
  · exact area6_0_from0 ⟨1, by decide⟩
  · exact area6_0_from0 ⟨2, by decide⟩
  · exact area6_0_from0 ⟨3, by decide⟩
  · exact area6_0_from4 ⟨0, by decide⟩
  · exact area6_0_from4 ⟨1, by decide⟩
  · exact area6_0_from4 ⟨2, by decide⟩
  · exact area6_0_from4 ⟨3, by decide⟩
  · exact area6_0_from8 ⟨0, by decide⟩
  · exact area6_0_from8 ⟨1, by decide⟩
  · exact area6_0_from8 ⟨2, by decide⟩
  · exact area6_0_from8 ⟨3, by decide⟩
  · exact area6_0_from12 ⟨0, by decide⟩
  · exact area6_0_from12 ⟨1, by decide⟩
  · exact area6_0_from12 ⟨2, by decide⟩
  · exact area6_0_from12 ⟨3, by decide⟩
  · exact area6_0_from16 ⟨0, by decide⟩
  · exact area6_0_from16 ⟨1, by decide⟩
  · exact area6_0_from16 ⟨2, by decide⟩
  · exact area6_0_from16 ⟨3, by decide⟩
  · exact area6_0_from20 ⟨0, by decide⟩
  · exact area6_0_from20 ⟨1, by decide⟩
  · exact area6_0_from20 ⟨2, by decide⟩
  · exact area6_0_from20 ⟨3, by decide⟩
  · exact area6_0_from24 ⟨0, by decide⟩
  · exact area6_0_from24 ⟨1, by decide⟩
  · exact area6_0_from24 ⟨2, by decide⟩
  · exact area6_0_from24 ⟨3, by decide⟩
  · exact area6_0_from28 ⟨0, by decide⟩
  · exact area6_0_from28 ⟨1, by decide⟩
  · exact area6_0_from28 ⟨2, by decide⟩
  · exact area6_0_from28 ⟨3, by decide⟩
  · exact area6_0_from32 ⟨0, by decide⟩
  · exact area6_0_from32 ⟨1, by decide⟩
  · exact area6_0_from32 ⟨2, by decide⟩
  · exact area6_0_from32 ⟨3, by decide⟩
  · exact area6_0_from36 ⟨0, by decide⟩
  · exact area6_0_from36 ⟨1, by decide⟩
  · exact area6_0_from36 ⟨2, by decide⟩
  · exact area6_0_from36 ⟨3, by decide⟩
  · exact area6_0_from40 ⟨0, by decide⟩
  · exact area6_0_from40 ⟨1, by decide⟩
  · exact area6_0_from40 ⟨2, by decide⟩
  · exact area6_0_from40 ⟨3, by decide⟩
  · exact area6_0_from44 ⟨0, by decide⟩
  · exact area6_0_from44 ⟨1, by decide⟩
  · exact area6_0_from44 ⟨2, by decide⟩
  · exact area6_0_from44 ⟨3, by decide⟩
  · exact area6_0_from48 ⟨0, by decide⟩
  · exact area6_0_from48 ⟨1, by decide⟩
  · exact area6_0_from48 ⟨2, by decide⟩
  · exact area6_0_from48 ⟨3, by decide⟩
  · exact area6_0_from52 ⟨0, by decide⟩
  · exact area6_0_from52 ⟨1, by decide⟩
  · exact area6_0_from52 ⟨2, by decide⟩
  · exact area6_0_from52 ⟨3, by decide⟩
  · exact area6_0_from56 ⟨0, by decide⟩
  · exact area6_0_from56 ⟨1, by decide⟩
  · exact area6_0_from56 ⟨2, by decide⟩
  · exact area6_0_from56 ⟨3, by decide⟩
  · exact area6_0_from60 ⟨0, by decide⟩
  · exact area6_0_from60 ⟨1, by decide⟩
  · exact area6_0_from60 ⟨2, by decide⟩
  · exact area6_0_from60 ⟨3, by decide⟩
  · exact area6_0_from64 ⟨0, by decide⟩
  · exact area6_0_from64 ⟨1, by decide⟩
  · exact area6_0_from64 ⟨2, by decide⟩
  · exact area6_0_from64 ⟨3, by decide⟩
  · exact area6_0_from68 ⟨0, by decide⟩
  · exact area6_0_from68 ⟨1, by decide⟩
  · exact area6_0_from68 ⟨2, by decide⟩
  · exact area6_0_from68 ⟨3, by decide⟩

private theorem area6_1_from0 : ∀ j : Fin 4, 8836 ≤ area6 1 (0+j.val) := by decide +kernel

private theorem area6_1_from4 : ∀ j : Fin 4, 8836 ≤ area6 1 (4+j.val) := by decide +kernel

private theorem area6_1_from8 : ∀ j : Fin 4, 8836 ≤ area6 1 (8+j.val) := by decide +kernel

private theorem area6_1_from12 : ∀ j : Fin 4, 8836 ≤ area6 1 (12+j.val) := by decide +kernel

private theorem area6_1_from16 : ∀ j : Fin 4, 8836 ≤ area6 1 (16+j.val) := by decide +kernel

private theorem area6_1_from20 : ∀ j : Fin 4, 8836 ≤ area6 1 (20+j.val) := by decide +kernel

private theorem area6_1_from24 : ∀ j : Fin 4, 8836 ≤ area6 1 (24+j.val) := by decide +kernel

private theorem area6_1_from28 : ∀ j : Fin 4, 8836 ≤ area6 1 (28+j.val) := by decide +kernel

private theorem area6_1_from32 : ∀ j : Fin 4, 8836 ≤ area6 1 (32+j.val) := by decide +kernel

private theorem area6_1_from36 : ∀ j : Fin 4, 8836 ≤ area6 1 (36+j.val) := by decide +kernel

private theorem area6_1_from40 : ∀ j : Fin 4, 8836 ≤ area6 1 (40+j.val) := by decide +kernel

private theorem area6_1_from44 : ∀ j : Fin 4, 8836 ≤ area6 1 (44+j.val) := by decide +kernel

private theorem area6_1_from48 : ∀ j : Fin 4, 8836 ≤ area6 1 (48+j.val) := by decide +kernel

private theorem area6_1_from52 : ∀ j : Fin 4, 8836 ≤ area6 1 (52+j.val) := by decide +kernel

private theorem area6_1_from56 : ∀ j : Fin 4, 8836 ≤ area6 1 (56+j.val) := by decide +kernel

private theorem area6_1_from60 : ∀ j : Fin 4, 8836 ≤ area6 1 (60+j.val) := by decide +kernel

private theorem area6_1_from64 : ∀ j : Fin 4, 8836 ≤ area6 1 (64+j.val) := by decide +kernel

private theorem area6_1_from68 : ∀ j : Fin 4, 8836 ≤ area6 1 (68+j.val) := by decide +kernel

theorem phase6_1 : ∀ k : Fin 72, 8836 ≤ area6 1 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_1_from0 ⟨0, by decide⟩
  · exact area6_1_from0 ⟨1, by decide⟩
  · exact area6_1_from0 ⟨2, by decide⟩
  · exact area6_1_from0 ⟨3, by decide⟩
  · exact area6_1_from4 ⟨0, by decide⟩
  · exact area6_1_from4 ⟨1, by decide⟩
  · exact area6_1_from4 ⟨2, by decide⟩
  · exact area6_1_from4 ⟨3, by decide⟩
  · exact area6_1_from8 ⟨0, by decide⟩
  · exact area6_1_from8 ⟨1, by decide⟩
  · exact area6_1_from8 ⟨2, by decide⟩
  · exact area6_1_from8 ⟨3, by decide⟩
  · exact area6_1_from12 ⟨0, by decide⟩
  · exact area6_1_from12 ⟨1, by decide⟩
  · exact area6_1_from12 ⟨2, by decide⟩
  · exact area6_1_from12 ⟨3, by decide⟩
  · exact area6_1_from16 ⟨0, by decide⟩
  · exact area6_1_from16 ⟨1, by decide⟩
  · exact area6_1_from16 ⟨2, by decide⟩
  · exact area6_1_from16 ⟨3, by decide⟩
  · exact area6_1_from20 ⟨0, by decide⟩
  · exact area6_1_from20 ⟨1, by decide⟩
  · exact area6_1_from20 ⟨2, by decide⟩
  · exact area6_1_from20 ⟨3, by decide⟩
  · exact area6_1_from24 ⟨0, by decide⟩
  · exact area6_1_from24 ⟨1, by decide⟩
  · exact area6_1_from24 ⟨2, by decide⟩
  · exact area6_1_from24 ⟨3, by decide⟩
  · exact area6_1_from28 ⟨0, by decide⟩
  · exact area6_1_from28 ⟨1, by decide⟩
  · exact area6_1_from28 ⟨2, by decide⟩
  · exact area6_1_from28 ⟨3, by decide⟩
  · exact area6_1_from32 ⟨0, by decide⟩
  · exact area6_1_from32 ⟨1, by decide⟩
  · exact area6_1_from32 ⟨2, by decide⟩
  · exact area6_1_from32 ⟨3, by decide⟩
  · exact area6_1_from36 ⟨0, by decide⟩
  · exact area6_1_from36 ⟨1, by decide⟩
  · exact area6_1_from36 ⟨2, by decide⟩
  · exact area6_1_from36 ⟨3, by decide⟩
  · exact area6_1_from40 ⟨0, by decide⟩
  · exact area6_1_from40 ⟨1, by decide⟩
  · exact area6_1_from40 ⟨2, by decide⟩
  · exact area6_1_from40 ⟨3, by decide⟩
  · exact area6_1_from44 ⟨0, by decide⟩
  · exact area6_1_from44 ⟨1, by decide⟩
  · exact area6_1_from44 ⟨2, by decide⟩
  · exact area6_1_from44 ⟨3, by decide⟩
  · exact area6_1_from48 ⟨0, by decide⟩
  · exact area6_1_from48 ⟨1, by decide⟩
  · exact area6_1_from48 ⟨2, by decide⟩
  · exact area6_1_from48 ⟨3, by decide⟩
  · exact area6_1_from52 ⟨0, by decide⟩
  · exact area6_1_from52 ⟨1, by decide⟩
  · exact area6_1_from52 ⟨2, by decide⟩
  · exact area6_1_from52 ⟨3, by decide⟩
  · exact area6_1_from56 ⟨0, by decide⟩
  · exact area6_1_from56 ⟨1, by decide⟩
  · exact area6_1_from56 ⟨2, by decide⟩
  · exact area6_1_from56 ⟨3, by decide⟩
  · exact area6_1_from60 ⟨0, by decide⟩
  · exact area6_1_from60 ⟨1, by decide⟩
  · exact area6_1_from60 ⟨2, by decide⟩
  · exact area6_1_from60 ⟨3, by decide⟩
  · exact area6_1_from64 ⟨0, by decide⟩
  · exact area6_1_from64 ⟨1, by decide⟩
  · exact area6_1_from64 ⟨2, by decide⟩
  · exact area6_1_from64 ⟨3, by decide⟩
  · exact area6_1_from68 ⟨0, by decide⟩
  · exact area6_1_from68 ⟨1, by decide⟩
  · exact area6_1_from68 ⟨2, by decide⟩
  · exact area6_1_from68 ⟨3, by decide⟩

private theorem area6_2_from0 : ∀ j : Fin 4, 8836 ≤ area6 2 (0+j.val) := by decide +kernel

private theorem area6_2_from4 : ∀ j : Fin 4, 8836 ≤ area6 2 (4+j.val) := by decide +kernel

private theorem area6_2_from8 : ∀ j : Fin 4, 8836 ≤ area6 2 (8+j.val) := by decide +kernel

private theorem area6_2_from12 : ∀ j : Fin 4, 8836 ≤ area6 2 (12+j.val) := by decide +kernel

private theorem area6_2_from16 : ∀ j : Fin 4, 8836 ≤ area6 2 (16+j.val) := by decide +kernel

private theorem area6_2_from20 : ∀ j : Fin 4, 8836 ≤ area6 2 (20+j.val) := by decide +kernel

private theorem area6_2_from24 : ∀ j : Fin 4, 8836 ≤ area6 2 (24+j.val) := by decide +kernel

private theorem area6_2_from28 : ∀ j : Fin 4, 8836 ≤ area6 2 (28+j.val) := by decide +kernel

private theorem area6_2_from32 : ∀ j : Fin 4, 8836 ≤ area6 2 (32+j.val) := by decide +kernel

private theorem area6_2_from36 : ∀ j : Fin 4, 8836 ≤ area6 2 (36+j.val) := by decide +kernel

private theorem area6_2_from40 : ∀ j : Fin 4, 8836 ≤ area6 2 (40+j.val) := by decide +kernel

private theorem area6_2_from44 : ∀ j : Fin 4, 8836 ≤ area6 2 (44+j.val) := by decide +kernel

private theorem area6_2_from48 : ∀ j : Fin 4, 8836 ≤ area6 2 (48+j.val) := by decide +kernel

private theorem area6_2_from52 : ∀ j : Fin 4, 8836 ≤ area6 2 (52+j.val) := by decide +kernel

private theorem area6_2_from56 : ∀ j : Fin 4, 8836 ≤ area6 2 (56+j.val) := by decide +kernel

private theorem area6_2_from60 : ∀ j : Fin 4, 8836 ≤ area6 2 (60+j.val) := by decide +kernel

private theorem area6_2_from64 : ∀ j : Fin 4, 8836 ≤ area6 2 (64+j.val) := by decide +kernel

private theorem area6_2_from68 : ∀ j : Fin 4, 8836 ≤ area6 2 (68+j.val) := by decide +kernel

theorem phase6_2 : ∀ k : Fin 72, 8836 ≤ area6 2 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_2_from0 ⟨0, by decide⟩
  · exact area6_2_from0 ⟨1, by decide⟩
  · exact area6_2_from0 ⟨2, by decide⟩
  · exact area6_2_from0 ⟨3, by decide⟩
  · exact area6_2_from4 ⟨0, by decide⟩
  · exact area6_2_from4 ⟨1, by decide⟩
  · exact area6_2_from4 ⟨2, by decide⟩
  · exact area6_2_from4 ⟨3, by decide⟩
  · exact area6_2_from8 ⟨0, by decide⟩
  · exact area6_2_from8 ⟨1, by decide⟩
  · exact area6_2_from8 ⟨2, by decide⟩
  · exact area6_2_from8 ⟨3, by decide⟩
  · exact area6_2_from12 ⟨0, by decide⟩
  · exact area6_2_from12 ⟨1, by decide⟩
  · exact area6_2_from12 ⟨2, by decide⟩
  · exact area6_2_from12 ⟨3, by decide⟩
  · exact area6_2_from16 ⟨0, by decide⟩
  · exact area6_2_from16 ⟨1, by decide⟩
  · exact area6_2_from16 ⟨2, by decide⟩
  · exact area6_2_from16 ⟨3, by decide⟩
  · exact area6_2_from20 ⟨0, by decide⟩
  · exact area6_2_from20 ⟨1, by decide⟩
  · exact area6_2_from20 ⟨2, by decide⟩
  · exact area6_2_from20 ⟨3, by decide⟩
  · exact area6_2_from24 ⟨0, by decide⟩
  · exact area6_2_from24 ⟨1, by decide⟩
  · exact area6_2_from24 ⟨2, by decide⟩
  · exact area6_2_from24 ⟨3, by decide⟩
  · exact area6_2_from28 ⟨0, by decide⟩
  · exact area6_2_from28 ⟨1, by decide⟩
  · exact area6_2_from28 ⟨2, by decide⟩
  · exact area6_2_from28 ⟨3, by decide⟩
  · exact area6_2_from32 ⟨0, by decide⟩
  · exact area6_2_from32 ⟨1, by decide⟩
  · exact area6_2_from32 ⟨2, by decide⟩
  · exact area6_2_from32 ⟨3, by decide⟩
  · exact area6_2_from36 ⟨0, by decide⟩
  · exact area6_2_from36 ⟨1, by decide⟩
  · exact area6_2_from36 ⟨2, by decide⟩
  · exact area6_2_from36 ⟨3, by decide⟩
  · exact area6_2_from40 ⟨0, by decide⟩
  · exact area6_2_from40 ⟨1, by decide⟩
  · exact area6_2_from40 ⟨2, by decide⟩
  · exact area6_2_from40 ⟨3, by decide⟩
  · exact area6_2_from44 ⟨0, by decide⟩
  · exact area6_2_from44 ⟨1, by decide⟩
  · exact area6_2_from44 ⟨2, by decide⟩
  · exact area6_2_from44 ⟨3, by decide⟩
  · exact area6_2_from48 ⟨0, by decide⟩
  · exact area6_2_from48 ⟨1, by decide⟩
  · exact area6_2_from48 ⟨2, by decide⟩
  · exact area6_2_from48 ⟨3, by decide⟩
  · exact area6_2_from52 ⟨0, by decide⟩
  · exact area6_2_from52 ⟨1, by decide⟩
  · exact area6_2_from52 ⟨2, by decide⟩
  · exact area6_2_from52 ⟨3, by decide⟩
  · exact area6_2_from56 ⟨0, by decide⟩
  · exact area6_2_from56 ⟨1, by decide⟩
  · exact area6_2_from56 ⟨2, by decide⟩
  · exact area6_2_from56 ⟨3, by decide⟩
  · exact area6_2_from60 ⟨0, by decide⟩
  · exact area6_2_from60 ⟨1, by decide⟩
  · exact area6_2_from60 ⟨2, by decide⟩
  · exact area6_2_from60 ⟨3, by decide⟩
  · exact area6_2_from64 ⟨0, by decide⟩
  · exact area6_2_from64 ⟨1, by decide⟩
  · exact area6_2_from64 ⟨2, by decide⟩
  · exact area6_2_from64 ⟨3, by decide⟩
  · exact area6_2_from68 ⟨0, by decide⟩
  · exact area6_2_from68 ⟨1, by decide⟩
  · exact area6_2_from68 ⟨2, by decide⟩
  · exact area6_2_from68 ⟨3, by decide⟩

private theorem area6_3_from0 : ∀ j : Fin 4, 8836 ≤ area6 3 (0+j.val) := by decide +kernel

private theorem area6_3_from4 : ∀ j : Fin 4, 8836 ≤ area6 3 (4+j.val) := by decide +kernel

private theorem area6_3_from8 : ∀ j : Fin 4, 8836 ≤ area6 3 (8+j.val) := by decide +kernel

private theorem area6_3_from12 : ∀ j : Fin 4, 8836 ≤ area6 3 (12+j.val) := by decide +kernel

private theorem area6_3_from16 : ∀ j : Fin 4, 8836 ≤ area6 3 (16+j.val) := by decide +kernel

private theorem area6_3_from20 : ∀ j : Fin 4, 8836 ≤ area6 3 (20+j.val) := by decide +kernel

private theorem area6_3_from24 : ∀ j : Fin 4, 8836 ≤ area6 3 (24+j.val) := by decide +kernel

private theorem area6_3_from28 : ∀ j : Fin 4, 8836 ≤ area6 3 (28+j.val) := by decide +kernel

private theorem area6_3_from32 : ∀ j : Fin 4, 8836 ≤ area6 3 (32+j.val) := by decide +kernel

private theorem area6_3_from36 : ∀ j : Fin 4, 8836 ≤ area6 3 (36+j.val) := by decide +kernel

private theorem area6_3_from40 : ∀ j : Fin 4, 8836 ≤ area6 3 (40+j.val) := by decide +kernel

private theorem area6_3_from44 : ∀ j : Fin 4, 8836 ≤ area6 3 (44+j.val) := by decide +kernel

private theorem area6_3_from48 : ∀ j : Fin 4, 8836 ≤ area6 3 (48+j.val) := by decide +kernel

private theorem area6_3_from52 : ∀ j : Fin 4, 8836 ≤ area6 3 (52+j.val) := by decide +kernel

private theorem area6_3_from56 : ∀ j : Fin 4, 8836 ≤ area6 3 (56+j.val) := by decide +kernel

private theorem area6_3_from60 : ∀ j : Fin 4, 8836 ≤ area6 3 (60+j.val) := by decide +kernel

private theorem area6_3_from64 : ∀ j : Fin 4, 8836 ≤ area6 3 (64+j.val) := by decide +kernel

private theorem area6_3_from68 : ∀ j : Fin 4, 8836 ≤ area6 3 (68+j.val) := by decide +kernel

theorem phase6_3 : ∀ k : Fin 72, 8836 ≤ area6 3 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_3_from0 ⟨0, by decide⟩
  · exact area6_3_from0 ⟨1, by decide⟩
  · exact area6_3_from0 ⟨2, by decide⟩
  · exact area6_3_from0 ⟨3, by decide⟩
  · exact area6_3_from4 ⟨0, by decide⟩
  · exact area6_3_from4 ⟨1, by decide⟩
  · exact area6_3_from4 ⟨2, by decide⟩
  · exact area6_3_from4 ⟨3, by decide⟩
  · exact area6_3_from8 ⟨0, by decide⟩
  · exact area6_3_from8 ⟨1, by decide⟩
  · exact area6_3_from8 ⟨2, by decide⟩
  · exact area6_3_from8 ⟨3, by decide⟩
  · exact area6_3_from12 ⟨0, by decide⟩
  · exact area6_3_from12 ⟨1, by decide⟩
  · exact area6_3_from12 ⟨2, by decide⟩
  · exact area6_3_from12 ⟨3, by decide⟩
  · exact area6_3_from16 ⟨0, by decide⟩
  · exact area6_3_from16 ⟨1, by decide⟩
  · exact area6_3_from16 ⟨2, by decide⟩
  · exact area6_3_from16 ⟨3, by decide⟩
  · exact area6_3_from20 ⟨0, by decide⟩
  · exact area6_3_from20 ⟨1, by decide⟩
  · exact area6_3_from20 ⟨2, by decide⟩
  · exact area6_3_from20 ⟨3, by decide⟩
  · exact area6_3_from24 ⟨0, by decide⟩
  · exact area6_3_from24 ⟨1, by decide⟩
  · exact area6_3_from24 ⟨2, by decide⟩
  · exact area6_3_from24 ⟨3, by decide⟩
  · exact area6_3_from28 ⟨0, by decide⟩
  · exact area6_3_from28 ⟨1, by decide⟩
  · exact area6_3_from28 ⟨2, by decide⟩
  · exact area6_3_from28 ⟨3, by decide⟩
  · exact area6_3_from32 ⟨0, by decide⟩
  · exact area6_3_from32 ⟨1, by decide⟩
  · exact area6_3_from32 ⟨2, by decide⟩
  · exact area6_3_from32 ⟨3, by decide⟩
  · exact area6_3_from36 ⟨0, by decide⟩
  · exact area6_3_from36 ⟨1, by decide⟩
  · exact area6_3_from36 ⟨2, by decide⟩
  · exact area6_3_from36 ⟨3, by decide⟩
  · exact area6_3_from40 ⟨0, by decide⟩
  · exact area6_3_from40 ⟨1, by decide⟩
  · exact area6_3_from40 ⟨2, by decide⟩
  · exact area6_3_from40 ⟨3, by decide⟩
  · exact area6_3_from44 ⟨0, by decide⟩
  · exact area6_3_from44 ⟨1, by decide⟩
  · exact area6_3_from44 ⟨2, by decide⟩
  · exact area6_3_from44 ⟨3, by decide⟩
  · exact area6_3_from48 ⟨0, by decide⟩
  · exact area6_3_from48 ⟨1, by decide⟩
  · exact area6_3_from48 ⟨2, by decide⟩
  · exact area6_3_from48 ⟨3, by decide⟩
  · exact area6_3_from52 ⟨0, by decide⟩
  · exact area6_3_from52 ⟨1, by decide⟩
  · exact area6_3_from52 ⟨2, by decide⟩
  · exact area6_3_from52 ⟨3, by decide⟩
  · exact area6_3_from56 ⟨0, by decide⟩
  · exact area6_3_from56 ⟨1, by decide⟩
  · exact area6_3_from56 ⟨2, by decide⟩
  · exact area6_3_from56 ⟨3, by decide⟩
  · exact area6_3_from60 ⟨0, by decide⟩
  · exact area6_3_from60 ⟨1, by decide⟩
  · exact area6_3_from60 ⟨2, by decide⟩
  · exact area6_3_from60 ⟨3, by decide⟩
  · exact area6_3_from64 ⟨0, by decide⟩
  · exact area6_3_from64 ⟨1, by decide⟩
  · exact area6_3_from64 ⟨2, by decide⟩
  · exact area6_3_from64 ⟨3, by decide⟩
  · exact area6_3_from68 ⟨0, by decide⟩
  · exact area6_3_from68 ⟨1, by decide⟩
  · exact area6_3_from68 ⟨2, by decide⟩
  · exact area6_3_from68 ⟨3, by decide⟩

end EHP.Certificates.PairedFirstDerivative
