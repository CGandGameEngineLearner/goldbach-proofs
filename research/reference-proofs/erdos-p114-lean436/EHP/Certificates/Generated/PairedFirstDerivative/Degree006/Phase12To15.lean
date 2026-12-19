module

public import EHP.Certificates.Generated.PairedFirstDerivative.Degree006.Phase08To11

@[expose] public section
namespace EHP.Certificates.PairedFirstDerivative

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

private theorem area6_12_from0 : ∀ j : Fin 4, 8836 ≤ area6 12 (0+j.val) := by decide +kernel

private theorem area6_12_from4 : ∀ j : Fin 4, 8836 ≤ area6 12 (4+j.val) := by decide +kernel

private theorem area6_12_from8 : ∀ j : Fin 4, 8836 ≤ area6 12 (8+j.val) := by decide +kernel

private theorem area6_12_from12 : ∀ j : Fin 4, 8836 ≤ area6 12 (12+j.val) := by decide +kernel

private theorem area6_12_from16 : ∀ j : Fin 4, 8836 ≤ area6 12 (16+j.val) := by decide +kernel

private theorem area6_12_from20 : ∀ j : Fin 4, 8836 ≤ area6 12 (20+j.val) := by decide +kernel

private theorem area6_12_from24 : ∀ j : Fin 4, 8836 ≤ area6 12 (24+j.val) := by decide +kernel

private theorem area6_12_from28 : ∀ j : Fin 4, 8836 ≤ area6 12 (28+j.val) := by decide +kernel

private theorem area6_12_from32 : ∀ j : Fin 4, 8836 ≤ area6 12 (32+j.val) := by decide +kernel

private theorem area6_12_from36 : ∀ j : Fin 4, 8836 ≤ area6 12 (36+j.val) := by decide +kernel

private theorem area6_12_from40 : ∀ j : Fin 4, 8836 ≤ area6 12 (40+j.val) := by decide +kernel

private theorem area6_12_from44 : ∀ j : Fin 4, 8836 ≤ area6 12 (44+j.val) := by decide +kernel

private theorem area6_12_from48 : ∀ j : Fin 4, 8836 ≤ area6 12 (48+j.val) := by decide +kernel

private theorem area6_12_from52 : ∀ j : Fin 4, 8836 ≤ area6 12 (52+j.val) := by decide +kernel

private theorem area6_12_from56 : ∀ j : Fin 4, 8836 ≤ area6 12 (56+j.val) := by decide +kernel

private theorem area6_12_from60 : ∀ j : Fin 4, 8836 ≤ area6 12 (60+j.val) := by decide +kernel

private theorem area6_12_from64 : ∀ j : Fin 4, 8836 ≤ area6 12 (64+j.val) := by decide +kernel

private theorem area6_12_from68 : ∀ j : Fin 4, 8836 ≤ area6 12 (68+j.val) := by decide +kernel

theorem phase6_12 : ∀ k : Fin 72, 8836 ≤ area6 12 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_12_from0 ⟨0, by decide⟩
  · exact area6_12_from0 ⟨1, by decide⟩
  · exact area6_12_from0 ⟨2, by decide⟩
  · exact area6_12_from0 ⟨3, by decide⟩
  · exact area6_12_from4 ⟨0, by decide⟩
  · exact area6_12_from4 ⟨1, by decide⟩
  · exact area6_12_from4 ⟨2, by decide⟩
  · exact area6_12_from4 ⟨3, by decide⟩
  · exact area6_12_from8 ⟨0, by decide⟩
  · exact area6_12_from8 ⟨1, by decide⟩
  · exact area6_12_from8 ⟨2, by decide⟩
  · exact area6_12_from8 ⟨3, by decide⟩
  · exact area6_12_from12 ⟨0, by decide⟩
  · exact area6_12_from12 ⟨1, by decide⟩
  · exact area6_12_from12 ⟨2, by decide⟩
  · exact area6_12_from12 ⟨3, by decide⟩
  · exact area6_12_from16 ⟨0, by decide⟩
  · exact area6_12_from16 ⟨1, by decide⟩
  · exact area6_12_from16 ⟨2, by decide⟩
  · exact area6_12_from16 ⟨3, by decide⟩
  · exact area6_12_from20 ⟨0, by decide⟩
  · exact area6_12_from20 ⟨1, by decide⟩
  · exact area6_12_from20 ⟨2, by decide⟩
  · exact area6_12_from20 ⟨3, by decide⟩
  · exact area6_12_from24 ⟨0, by decide⟩
  · exact area6_12_from24 ⟨1, by decide⟩
  · exact area6_12_from24 ⟨2, by decide⟩
  · exact area6_12_from24 ⟨3, by decide⟩
  · exact area6_12_from28 ⟨0, by decide⟩
  · exact area6_12_from28 ⟨1, by decide⟩
  · exact area6_12_from28 ⟨2, by decide⟩
  · exact area6_12_from28 ⟨3, by decide⟩
  · exact area6_12_from32 ⟨0, by decide⟩
  · exact area6_12_from32 ⟨1, by decide⟩
  · exact area6_12_from32 ⟨2, by decide⟩
  · exact area6_12_from32 ⟨3, by decide⟩
  · exact area6_12_from36 ⟨0, by decide⟩
  · exact area6_12_from36 ⟨1, by decide⟩
  · exact area6_12_from36 ⟨2, by decide⟩
  · exact area6_12_from36 ⟨3, by decide⟩
  · exact area6_12_from40 ⟨0, by decide⟩
  · exact area6_12_from40 ⟨1, by decide⟩
  · exact area6_12_from40 ⟨2, by decide⟩
  · exact area6_12_from40 ⟨3, by decide⟩
  · exact area6_12_from44 ⟨0, by decide⟩
  · exact area6_12_from44 ⟨1, by decide⟩
  · exact area6_12_from44 ⟨2, by decide⟩
  · exact area6_12_from44 ⟨3, by decide⟩
  · exact area6_12_from48 ⟨0, by decide⟩
  · exact area6_12_from48 ⟨1, by decide⟩
  · exact area6_12_from48 ⟨2, by decide⟩
  · exact area6_12_from48 ⟨3, by decide⟩
  · exact area6_12_from52 ⟨0, by decide⟩
  · exact area6_12_from52 ⟨1, by decide⟩
  · exact area6_12_from52 ⟨2, by decide⟩
  · exact area6_12_from52 ⟨3, by decide⟩
  · exact area6_12_from56 ⟨0, by decide⟩
  · exact area6_12_from56 ⟨1, by decide⟩
  · exact area6_12_from56 ⟨2, by decide⟩
  · exact area6_12_from56 ⟨3, by decide⟩
  · exact area6_12_from60 ⟨0, by decide⟩
  · exact area6_12_from60 ⟨1, by decide⟩
  · exact area6_12_from60 ⟨2, by decide⟩
  · exact area6_12_from60 ⟨3, by decide⟩
  · exact area6_12_from64 ⟨0, by decide⟩
  · exact area6_12_from64 ⟨1, by decide⟩
  · exact area6_12_from64 ⟨2, by decide⟩
  · exact area6_12_from64 ⟨3, by decide⟩
  · exact area6_12_from68 ⟨0, by decide⟩
  · exact area6_12_from68 ⟨1, by decide⟩
  · exact area6_12_from68 ⟨2, by decide⟩
  · exact area6_12_from68 ⟨3, by decide⟩

private theorem area6_13_from0 : ∀ j : Fin 4, 8836 ≤ area6 13 (0+j.val) := by decide +kernel

private theorem area6_13_from4 : ∀ j : Fin 4, 8836 ≤ area6 13 (4+j.val) := by decide +kernel

private theorem area6_13_from8 : ∀ j : Fin 4, 8836 ≤ area6 13 (8+j.val) := by decide +kernel

private theorem area6_13_from12 : ∀ j : Fin 4, 8836 ≤ area6 13 (12+j.val) := by decide +kernel

private theorem area6_13_from16 : ∀ j : Fin 4, 8836 ≤ area6 13 (16+j.val) := by decide +kernel

private theorem area6_13_from20 : ∀ j : Fin 4, 8836 ≤ area6 13 (20+j.val) := by decide +kernel

private theorem area6_13_from24 : ∀ j : Fin 4, 8836 ≤ area6 13 (24+j.val) := by decide +kernel

private theorem area6_13_from28 : ∀ j : Fin 4, 8836 ≤ area6 13 (28+j.val) := by decide +kernel

private theorem area6_13_from32 : ∀ j : Fin 4, 8836 ≤ area6 13 (32+j.val) := by decide +kernel

private theorem area6_13_from36 : ∀ j : Fin 4, 8836 ≤ area6 13 (36+j.val) := by decide +kernel

private theorem area6_13_from40 : ∀ j : Fin 4, 8836 ≤ area6 13 (40+j.val) := by decide +kernel

private theorem area6_13_from44 : ∀ j : Fin 4, 8836 ≤ area6 13 (44+j.val) := by decide +kernel

private theorem area6_13_from48 : ∀ j : Fin 4, 8836 ≤ area6 13 (48+j.val) := by decide +kernel

private theorem area6_13_from52 : ∀ j : Fin 4, 8836 ≤ area6 13 (52+j.val) := by decide +kernel

private theorem area6_13_from56 : ∀ j : Fin 4, 8836 ≤ area6 13 (56+j.val) := by decide +kernel

private theorem area6_13_from60 : ∀ j : Fin 4, 8836 ≤ area6 13 (60+j.val) := by decide +kernel

private theorem area6_13_from64 : ∀ j : Fin 4, 8836 ≤ area6 13 (64+j.val) := by decide +kernel

private theorem area6_13_from68 : ∀ j : Fin 4, 8836 ≤ area6 13 (68+j.val) := by decide +kernel

theorem phase6_13 : ∀ k : Fin 72, 8836 ≤ area6 13 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_13_from0 ⟨0, by decide⟩
  · exact area6_13_from0 ⟨1, by decide⟩
  · exact area6_13_from0 ⟨2, by decide⟩
  · exact area6_13_from0 ⟨3, by decide⟩
  · exact area6_13_from4 ⟨0, by decide⟩
  · exact area6_13_from4 ⟨1, by decide⟩
  · exact area6_13_from4 ⟨2, by decide⟩
  · exact area6_13_from4 ⟨3, by decide⟩
  · exact area6_13_from8 ⟨0, by decide⟩
  · exact area6_13_from8 ⟨1, by decide⟩
  · exact area6_13_from8 ⟨2, by decide⟩
  · exact area6_13_from8 ⟨3, by decide⟩
  · exact area6_13_from12 ⟨0, by decide⟩
  · exact area6_13_from12 ⟨1, by decide⟩
  · exact area6_13_from12 ⟨2, by decide⟩
  · exact area6_13_from12 ⟨3, by decide⟩
  · exact area6_13_from16 ⟨0, by decide⟩
  · exact area6_13_from16 ⟨1, by decide⟩
  · exact area6_13_from16 ⟨2, by decide⟩
  · exact area6_13_from16 ⟨3, by decide⟩
  · exact area6_13_from20 ⟨0, by decide⟩
  · exact area6_13_from20 ⟨1, by decide⟩
  · exact area6_13_from20 ⟨2, by decide⟩
  · exact area6_13_from20 ⟨3, by decide⟩
  · exact area6_13_from24 ⟨0, by decide⟩
  · exact area6_13_from24 ⟨1, by decide⟩
  · exact area6_13_from24 ⟨2, by decide⟩
  · exact area6_13_from24 ⟨3, by decide⟩
  · exact area6_13_from28 ⟨0, by decide⟩
  · exact area6_13_from28 ⟨1, by decide⟩
  · exact area6_13_from28 ⟨2, by decide⟩
  · exact area6_13_from28 ⟨3, by decide⟩
  · exact area6_13_from32 ⟨0, by decide⟩
  · exact area6_13_from32 ⟨1, by decide⟩
  · exact area6_13_from32 ⟨2, by decide⟩
  · exact area6_13_from32 ⟨3, by decide⟩
  · exact area6_13_from36 ⟨0, by decide⟩
  · exact area6_13_from36 ⟨1, by decide⟩
  · exact area6_13_from36 ⟨2, by decide⟩
  · exact area6_13_from36 ⟨3, by decide⟩
  · exact area6_13_from40 ⟨0, by decide⟩
  · exact area6_13_from40 ⟨1, by decide⟩
  · exact area6_13_from40 ⟨2, by decide⟩
  · exact area6_13_from40 ⟨3, by decide⟩
  · exact area6_13_from44 ⟨0, by decide⟩
  · exact area6_13_from44 ⟨1, by decide⟩
  · exact area6_13_from44 ⟨2, by decide⟩
  · exact area6_13_from44 ⟨3, by decide⟩
  · exact area6_13_from48 ⟨0, by decide⟩
  · exact area6_13_from48 ⟨1, by decide⟩
  · exact area6_13_from48 ⟨2, by decide⟩
  · exact area6_13_from48 ⟨3, by decide⟩
  · exact area6_13_from52 ⟨0, by decide⟩
  · exact area6_13_from52 ⟨1, by decide⟩
  · exact area6_13_from52 ⟨2, by decide⟩
  · exact area6_13_from52 ⟨3, by decide⟩
  · exact area6_13_from56 ⟨0, by decide⟩
  · exact area6_13_from56 ⟨1, by decide⟩
  · exact area6_13_from56 ⟨2, by decide⟩
  · exact area6_13_from56 ⟨3, by decide⟩
  · exact area6_13_from60 ⟨0, by decide⟩
  · exact area6_13_from60 ⟨1, by decide⟩
  · exact area6_13_from60 ⟨2, by decide⟩
  · exact area6_13_from60 ⟨3, by decide⟩
  · exact area6_13_from64 ⟨0, by decide⟩
  · exact area6_13_from64 ⟨1, by decide⟩
  · exact area6_13_from64 ⟨2, by decide⟩
  · exact area6_13_from64 ⟨3, by decide⟩
  · exact area6_13_from68 ⟨0, by decide⟩
  · exact area6_13_from68 ⟨1, by decide⟩
  · exact area6_13_from68 ⟨2, by decide⟩
  · exact area6_13_from68 ⟨3, by decide⟩

private theorem area6_14_from0 : ∀ j : Fin 4, 8836 ≤ area6 14 (0+j.val) := by decide +kernel

private theorem area6_14_from4 : ∀ j : Fin 4, 8836 ≤ area6 14 (4+j.val) := by decide +kernel

private theorem area6_14_from8 : ∀ j : Fin 4, 8836 ≤ area6 14 (8+j.val) := by decide +kernel

private theorem area6_14_from12 : ∀ j : Fin 4, 8836 ≤ area6 14 (12+j.val) := by decide +kernel

private theorem area6_14_from16 : ∀ j : Fin 4, 8836 ≤ area6 14 (16+j.val) := by decide +kernel

private theorem area6_14_from20 : ∀ j : Fin 4, 8836 ≤ area6 14 (20+j.val) := by decide +kernel

private theorem area6_14_from24 : ∀ j : Fin 4, 8836 ≤ area6 14 (24+j.val) := by decide +kernel

private theorem area6_14_from28 : ∀ j : Fin 4, 8836 ≤ area6 14 (28+j.val) := by decide +kernel

private theorem area6_14_from32 : ∀ j : Fin 4, 8836 ≤ area6 14 (32+j.val) := by decide +kernel

private theorem area6_14_from36 : ∀ j : Fin 4, 8836 ≤ area6 14 (36+j.val) := by decide +kernel

private theorem area6_14_from40 : ∀ j : Fin 4, 8836 ≤ area6 14 (40+j.val) := by decide +kernel

private theorem area6_14_from44 : ∀ j : Fin 4, 8836 ≤ area6 14 (44+j.val) := by decide +kernel

private theorem area6_14_from48 : ∀ j : Fin 4, 8836 ≤ area6 14 (48+j.val) := by decide +kernel

private theorem area6_14_from52 : ∀ j : Fin 4, 8836 ≤ area6 14 (52+j.val) := by decide +kernel

private theorem area6_14_from56 : ∀ j : Fin 4, 8836 ≤ area6 14 (56+j.val) := by decide +kernel

private theorem area6_14_from60 : ∀ j : Fin 4, 8836 ≤ area6 14 (60+j.val) := by decide +kernel

private theorem area6_14_from64 : ∀ j : Fin 4, 8836 ≤ area6 14 (64+j.val) := by decide +kernel

private theorem area6_14_from68 : ∀ j : Fin 4, 8836 ≤ area6 14 (68+j.val) := by decide +kernel

theorem phase6_14 : ∀ k : Fin 72, 8836 ≤ area6 14 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_14_from0 ⟨0, by decide⟩
  · exact area6_14_from0 ⟨1, by decide⟩
  · exact area6_14_from0 ⟨2, by decide⟩
  · exact area6_14_from0 ⟨3, by decide⟩
  · exact area6_14_from4 ⟨0, by decide⟩
  · exact area6_14_from4 ⟨1, by decide⟩
  · exact area6_14_from4 ⟨2, by decide⟩
  · exact area6_14_from4 ⟨3, by decide⟩
  · exact area6_14_from8 ⟨0, by decide⟩
  · exact area6_14_from8 ⟨1, by decide⟩
  · exact area6_14_from8 ⟨2, by decide⟩
  · exact area6_14_from8 ⟨3, by decide⟩
  · exact area6_14_from12 ⟨0, by decide⟩
  · exact area6_14_from12 ⟨1, by decide⟩
  · exact area6_14_from12 ⟨2, by decide⟩
  · exact area6_14_from12 ⟨3, by decide⟩
  · exact area6_14_from16 ⟨0, by decide⟩
  · exact area6_14_from16 ⟨1, by decide⟩
  · exact area6_14_from16 ⟨2, by decide⟩
  · exact area6_14_from16 ⟨3, by decide⟩
  · exact area6_14_from20 ⟨0, by decide⟩
  · exact area6_14_from20 ⟨1, by decide⟩
  · exact area6_14_from20 ⟨2, by decide⟩
  · exact area6_14_from20 ⟨3, by decide⟩
  · exact area6_14_from24 ⟨0, by decide⟩
  · exact area6_14_from24 ⟨1, by decide⟩
  · exact area6_14_from24 ⟨2, by decide⟩
  · exact area6_14_from24 ⟨3, by decide⟩
  · exact area6_14_from28 ⟨0, by decide⟩
  · exact area6_14_from28 ⟨1, by decide⟩
  · exact area6_14_from28 ⟨2, by decide⟩
  · exact area6_14_from28 ⟨3, by decide⟩
  · exact area6_14_from32 ⟨0, by decide⟩
  · exact area6_14_from32 ⟨1, by decide⟩
  · exact area6_14_from32 ⟨2, by decide⟩
  · exact area6_14_from32 ⟨3, by decide⟩
  · exact area6_14_from36 ⟨0, by decide⟩
  · exact area6_14_from36 ⟨1, by decide⟩
  · exact area6_14_from36 ⟨2, by decide⟩
  · exact area6_14_from36 ⟨3, by decide⟩
  · exact area6_14_from40 ⟨0, by decide⟩
  · exact area6_14_from40 ⟨1, by decide⟩
  · exact area6_14_from40 ⟨2, by decide⟩
  · exact area6_14_from40 ⟨3, by decide⟩
  · exact area6_14_from44 ⟨0, by decide⟩
  · exact area6_14_from44 ⟨1, by decide⟩
  · exact area6_14_from44 ⟨2, by decide⟩
  · exact area6_14_from44 ⟨3, by decide⟩
  · exact area6_14_from48 ⟨0, by decide⟩
  · exact area6_14_from48 ⟨1, by decide⟩
  · exact area6_14_from48 ⟨2, by decide⟩
  · exact area6_14_from48 ⟨3, by decide⟩
  · exact area6_14_from52 ⟨0, by decide⟩
  · exact area6_14_from52 ⟨1, by decide⟩
  · exact area6_14_from52 ⟨2, by decide⟩
  · exact area6_14_from52 ⟨3, by decide⟩
  · exact area6_14_from56 ⟨0, by decide⟩
  · exact area6_14_from56 ⟨1, by decide⟩
  · exact area6_14_from56 ⟨2, by decide⟩
  · exact area6_14_from56 ⟨3, by decide⟩
  · exact area6_14_from60 ⟨0, by decide⟩
  · exact area6_14_from60 ⟨1, by decide⟩
  · exact area6_14_from60 ⟨2, by decide⟩
  · exact area6_14_from60 ⟨3, by decide⟩
  · exact area6_14_from64 ⟨0, by decide⟩
  · exact area6_14_from64 ⟨1, by decide⟩
  · exact area6_14_from64 ⟨2, by decide⟩
  · exact area6_14_from64 ⟨3, by decide⟩
  · exact area6_14_from68 ⟨0, by decide⟩
  · exact area6_14_from68 ⟨1, by decide⟩
  · exact area6_14_from68 ⟨2, by decide⟩
  · exact area6_14_from68 ⟨3, by decide⟩

private theorem area6_15_from0 : ∀ j : Fin 4, 8836 ≤ area6 15 (0+j.val) := by decide +kernel

private theorem area6_15_from4 : ∀ j : Fin 4, 8836 ≤ area6 15 (4+j.val) := by decide +kernel

private theorem area6_15_from8 : ∀ j : Fin 4, 8836 ≤ area6 15 (8+j.val) := by decide +kernel

private theorem area6_15_from12 : ∀ j : Fin 4, 8836 ≤ area6 15 (12+j.val) := by decide +kernel

private theorem area6_15_from16 : ∀ j : Fin 4, 8836 ≤ area6 15 (16+j.val) := by decide +kernel

private theorem area6_15_from20 : ∀ j : Fin 4, 8836 ≤ area6 15 (20+j.val) := by decide +kernel

private theorem area6_15_from24 : ∀ j : Fin 4, 8836 ≤ area6 15 (24+j.val) := by decide +kernel

private theorem area6_15_from28 : ∀ j : Fin 4, 8836 ≤ area6 15 (28+j.val) := by decide +kernel

private theorem area6_15_from32 : ∀ j : Fin 4, 8836 ≤ area6 15 (32+j.val) := by decide +kernel

private theorem area6_15_from36 : ∀ j : Fin 4, 8836 ≤ area6 15 (36+j.val) := by decide +kernel

private theorem area6_15_from40 : ∀ j : Fin 4, 8836 ≤ area6 15 (40+j.val) := by decide +kernel

private theorem area6_15_from44 : ∀ j : Fin 4, 8836 ≤ area6 15 (44+j.val) := by decide +kernel

private theorem area6_15_from48 : ∀ j : Fin 4, 8836 ≤ area6 15 (48+j.val) := by decide +kernel

private theorem area6_15_from52 : ∀ j : Fin 4, 8836 ≤ area6 15 (52+j.val) := by decide +kernel

private theorem area6_15_from56 : ∀ j : Fin 4, 8836 ≤ area6 15 (56+j.val) := by decide +kernel

private theorem area6_15_from60 : ∀ j : Fin 4, 8836 ≤ area6 15 (60+j.val) := by decide +kernel

private theorem area6_15_from64 : ∀ j : Fin 4, 8836 ≤ area6 15 (64+j.val) := by decide +kernel

private theorem area6_15_from68 : ∀ j : Fin 4, 8836 ≤ area6 15 (68+j.val) := by decide +kernel

theorem phase6_15 : ∀ k : Fin 72, 8836 ≤ area6 15 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_15_from0 ⟨0, by decide⟩
  · exact area6_15_from0 ⟨1, by decide⟩
  · exact area6_15_from0 ⟨2, by decide⟩
  · exact area6_15_from0 ⟨3, by decide⟩
  · exact area6_15_from4 ⟨0, by decide⟩
  · exact area6_15_from4 ⟨1, by decide⟩
  · exact area6_15_from4 ⟨2, by decide⟩
  · exact area6_15_from4 ⟨3, by decide⟩
  · exact area6_15_from8 ⟨0, by decide⟩
  · exact area6_15_from8 ⟨1, by decide⟩
  · exact area6_15_from8 ⟨2, by decide⟩
  · exact area6_15_from8 ⟨3, by decide⟩
  · exact area6_15_from12 ⟨0, by decide⟩
  · exact area6_15_from12 ⟨1, by decide⟩
  · exact area6_15_from12 ⟨2, by decide⟩
  · exact area6_15_from12 ⟨3, by decide⟩
  · exact area6_15_from16 ⟨0, by decide⟩
  · exact area6_15_from16 ⟨1, by decide⟩
  · exact area6_15_from16 ⟨2, by decide⟩
  · exact area6_15_from16 ⟨3, by decide⟩
  · exact area6_15_from20 ⟨0, by decide⟩
  · exact area6_15_from20 ⟨1, by decide⟩
  · exact area6_15_from20 ⟨2, by decide⟩
  · exact area6_15_from20 ⟨3, by decide⟩
  · exact area6_15_from24 ⟨0, by decide⟩
  · exact area6_15_from24 ⟨1, by decide⟩
  · exact area6_15_from24 ⟨2, by decide⟩
  · exact area6_15_from24 ⟨3, by decide⟩
  · exact area6_15_from28 ⟨0, by decide⟩
  · exact area6_15_from28 ⟨1, by decide⟩
  · exact area6_15_from28 ⟨2, by decide⟩
  · exact area6_15_from28 ⟨3, by decide⟩
  · exact area6_15_from32 ⟨0, by decide⟩
  · exact area6_15_from32 ⟨1, by decide⟩
  · exact area6_15_from32 ⟨2, by decide⟩
  · exact area6_15_from32 ⟨3, by decide⟩
  · exact area6_15_from36 ⟨0, by decide⟩
  · exact area6_15_from36 ⟨1, by decide⟩
  · exact area6_15_from36 ⟨2, by decide⟩
  · exact area6_15_from36 ⟨3, by decide⟩
  · exact area6_15_from40 ⟨0, by decide⟩
  · exact area6_15_from40 ⟨1, by decide⟩
  · exact area6_15_from40 ⟨2, by decide⟩
  · exact area6_15_from40 ⟨3, by decide⟩
  · exact area6_15_from44 ⟨0, by decide⟩
  · exact area6_15_from44 ⟨1, by decide⟩
  · exact area6_15_from44 ⟨2, by decide⟩
  · exact area6_15_from44 ⟨3, by decide⟩
  · exact area6_15_from48 ⟨0, by decide⟩
  · exact area6_15_from48 ⟨1, by decide⟩
  · exact area6_15_from48 ⟨2, by decide⟩
  · exact area6_15_from48 ⟨3, by decide⟩
  · exact area6_15_from52 ⟨0, by decide⟩
  · exact area6_15_from52 ⟨1, by decide⟩
  · exact area6_15_from52 ⟨2, by decide⟩
  · exact area6_15_from52 ⟨3, by decide⟩
  · exact area6_15_from56 ⟨0, by decide⟩
  · exact area6_15_from56 ⟨1, by decide⟩
  · exact area6_15_from56 ⟨2, by decide⟩
  · exact area6_15_from56 ⟨3, by decide⟩
  · exact area6_15_from60 ⟨0, by decide⟩
  · exact area6_15_from60 ⟨1, by decide⟩
  · exact area6_15_from60 ⟨2, by decide⟩
  · exact area6_15_from60 ⟨3, by decide⟩
  · exact area6_15_from64 ⟨0, by decide⟩
  · exact area6_15_from64 ⟨1, by decide⟩
  · exact area6_15_from64 ⟨2, by decide⟩
  · exact area6_15_from64 ⟨3, by decide⟩
  · exact area6_15_from68 ⟨0, by decide⟩
  · exact area6_15_from68 ⟨1, by decide⟩
  · exact area6_15_from68 ⟨2, by decide⟩
  · exact area6_15_from68 ⟨3, by decide⟩

end EHP.Certificates.PairedFirstDerivative
