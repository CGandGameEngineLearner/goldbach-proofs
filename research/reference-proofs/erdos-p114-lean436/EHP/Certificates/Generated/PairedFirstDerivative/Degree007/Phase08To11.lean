module

public import EHP.Certificates.Generated.PairedFirstDerivative.Degree007.Phase04To07

@[expose] public section
namespace EHP.Certificates.PairedFirstDerivative

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

private theorem area7_8_from0 : ∀ j : Fin 4, 10128 ≤ area7 8 (0+j.val) := by decide +kernel

private theorem area7_8_from4 : ∀ j : Fin 4, 10128 ≤ area7 8 (4+j.val) := by decide +kernel

private theorem area7_8_from8 : ∀ j : Fin 4, 10128 ≤ area7 8 (8+j.val) := by decide +kernel

private theorem area7_8_from12 : ∀ j : Fin 4, 10128 ≤ area7 8 (12+j.val) := by decide +kernel

private theorem area7_8_from16 : ∀ j : Fin 4, 10128 ≤ area7 8 (16+j.val) := by decide +kernel

private theorem area7_8_from20 : ∀ j : Fin 4, 10128 ≤ area7 8 (20+j.val) := by decide +kernel

private theorem area7_8_from24 : ∀ j : Fin 4, 10128 ≤ area7 8 (24+j.val) := by decide +kernel

private theorem area7_8_from28 : ∀ j : Fin 4, 10128 ≤ area7 8 (28+j.val) := by decide +kernel

private theorem area7_8_from32 : ∀ j : Fin 4, 10128 ≤ area7 8 (32+j.val) := by decide +kernel

private theorem area7_8_from36 : ∀ j : Fin 4, 10128 ≤ area7 8 (36+j.val) := by decide +kernel

private theorem area7_8_from40 : ∀ j : Fin 4, 10128 ≤ area7 8 (40+j.val) := by decide +kernel

private theorem area7_8_from44 : ∀ j : Fin 4, 10128 ≤ area7 8 (44+j.val) := by decide +kernel

private theorem area7_8_from48 : ∀ j : Fin 4, 10128 ≤ area7 8 (48+j.val) := by decide +kernel

private theorem area7_8_from52 : ∀ j : Fin 4, 10128 ≤ area7 8 (52+j.val) := by decide +kernel

private theorem area7_8_from56 : ∀ j : Fin 4, 10128 ≤ area7 8 (56+j.val) := by decide +kernel

private theorem area7_8_from60 : ∀ j : Fin 4, 10128 ≤ area7 8 (60+j.val) := by decide +kernel

private theorem area7_8_from64 : ∀ j : Fin 4, 10128 ≤ area7 8 (64+j.val) := by decide +kernel

private theorem area7_8_from68 : ∀ j : Fin 4, 10128 ≤ area7 8 (68+j.val) := by decide +kernel

private theorem area7_8_from72 : ∀ j : Fin 4, 10128 ≤ area7 8 (72+j.val) := by decide +kernel

private theorem area7_8_from76 : ∀ j : Fin 4, 10128 ≤ area7 8 (76+j.val) := by decide +kernel

private theorem area7_8_from80 : ∀ j : Fin 4, 10128 ≤ area7 8 (80+j.val) := by decide +kernel

theorem phase7_8 : ∀ k : Fin 84, 10128 ≤ area7 8 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_8_from0 ⟨0, by decide⟩
  · exact area7_8_from0 ⟨1, by decide⟩
  · exact area7_8_from0 ⟨2, by decide⟩
  · exact area7_8_from0 ⟨3, by decide⟩
  · exact area7_8_from4 ⟨0, by decide⟩
  · exact area7_8_from4 ⟨1, by decide⟩
  · exact area7_8_from4 ⟨2, by decide⟩
  · exact area7_8_from4 ⟨3, by decide⟩
  · exact area7_8_from8 ⟨0, by decide⟩
  · exact area7_8_from8 ⟨1, by decide⟩
  · exact area7_8_from8 ⟨2, by decide⟩
  · exact area7_8_from8 ⟨3, by decide⟩
  · exact area7_8_from12 ⟨0, by decide⟩
  · exact area7_8_from12 ⟨1, by decide⟩
  · exact area7_8_from12 ⟨2, by decide⟩
  · exact area7_8_from12 ⟨3, by decide⟩
  · exact area7_8_from16 ⟨0, by decide⟩
  · exact area7_8_from16 ⟨1, by decide⟩
  · exact area7_8_from16 ⟨2, by decide⟩
  · exact area7_8_from16 ⟨3, by decide⟩
  · exact area7_8_from20 ⟨0, by decide⟩
  · exact area7_8_from20 ⟨1, by decide⟩
  · exact area7_8_from20 ⟨2, by decide⟩
  · exact area7_8_from20 ⟨3, by decide⟩
  · exact area7_8_from24 ⟨0, by decide⟩
  · exact area7_8_from24 ⟨1, by decide⟩
  · exact area7_8_from24 ⟨2, by decide⟩
  · exact area7_8_from24 ⟨3, by decide⟩
  · exact area7_8_from28 ⟨0, by decide⟩
  · exact area7_8_from28 ⟨1, by decide⟩
  · exact area7_8_from28 ⟨2, by decide⟩
  · exact area7_8_from28 ⟨3, by decide⟩
  · exact area7_8_from32 ⟨0, by decide⟩
  · exact area7_8_from32 ⟨1, by decide⟩
  · exact area7_8_from32 ⟨2, by decide⟩
  · exact area7_8_from32 ⟨3, by decide⟩
  · exact area7_8_from36 ⟨0, by decide⟩
  · exact area7_8_from36 ⟨1, by decide⟩
  · exact area7_8_from36 ⟨2, by decide⟩
  · exact area7_8_from36 ⟨3, by decide⟩
  · exact area7_8_from40 ⟨0, by decide⟩
  · exact area7_8_from40 ⟨1, by decide⟩
  · exact area7_8_from40 ⟨2, by decide⟩
  · exact area7_8_from40 ⟨3, by decide⟩
  · exact area7_8_from44 ⟨0, by decide⟩
  · exact area7_8_from44 ⟨1, by decide⟩
  · exact area7_8_from44 ⟨2, by decide⟩
  · exact area7_8_from44 ⟨3, by decide⟩
  · exact area7_8_from48 ⟨0, by decide⟩
  · exact area7_8_from48 ⟨1, by decide⟩
  · exact area7_8_from48 ⟨2, by decide⟩
  · exact area7_8_from48 ⟨3, by decide⟩
  · exact area7_8_from52 ⟨0, by decide⟩
  · exact area7_8_from52 ⟨1, by decide⟩
  · exact area7_8_from52 ⟨2, by decide⟩
  · exact area7_8_from52 ⟨3, by decide⟩
  · exact area7_8_from56 ⟨0, by decide⟩
  · exact area7_8_from56 ⟨1, by decide⟩
  · exact area7_8_from56 ⟨2, by decide⟩
  · exact area7_8_from56 ⟨3, by decide⟩
  · exact area7_8_from60 ⟨0, by decide⟩
  · exact area7_8_from60 ⟨1, by decide⟩
  · exact area7_8_from60 ⟨2, by decide⟩
  · exact area7_8_from60 ⟨3, by decide⟩
  · exact area7_8_from64 ⟨0, by decide⟩
  · exact area7_8_from64 ⟨1, by decide⟩
  · exact area7_8_from64 ⟨2, by decide⟩
  · exact area7_8_from64 ⟨3, by decide⟩
  · exact area7_8_from68 ⟨0, by decide⟩
  · exact area7_8_from68 ⟨1, by decide⟩
  · exact area7_8_from68 ⟨2, by decide⟩
  · exact area7_8_from68 ⟨3, by decide⟩
  · exact area7_8_from72 ⟨0, by decide⟩
  · exact area7_8_from72 ⟨1, by decide⟩
  · exact area7_8_from72 ⟨2, by decide⟩
  · exact area7_8_from72 ⟨3, by decide⟩
  · exact area7_8_from76 ⟨0, by decide⟩
  · exact area7_8_from76 ⟨1, by decide⟩
  · exact area7_8_from76 ⟨2, by decide⟩
  · exact area7_8_from76 ⟨3, by decide⟩
  · exact area7_8_from80 ⟨0, by decide⟩
  · exact area7_8_from80 ⟨1, by decide⟩
  · exact area7_8_from80 ⟨2, by decide⟩
  · exact area7_8_from80 ⟨3, by decide⟩

private theorem area7_9_from0 : ∀ j : Fin 4, 10128 ≤ area7 9 (0+j.val) := by decide +kernel

private theorem area7_9_from4 : ∀ j : Fin 4, 10128 ≤ area7 9 (4+j.val) := by decide +kernel

private theorem area7_9_from8 : ∀ j : Fin 4, 10128 ≤ area7 9 (8+j.val) := by decide +kernel

private theorem area7_9_from12 : ∀ j : Fin 4, 10128 ≤ area7 9 (12+j.val) := by decide +kernel

private theorem area7_9_from16 : ∀ j : Fin 4, 10128 ≤ area7 9 (16+j.val) := by decide +kernel

private theorem area7_9_from20 : ∀ j : Fin 4, 10128 ≤ area7 9 (20+j.val) := by decide +kernel

private theorem area7_9_from24 : ∀ j : Fin 4, 10128 ≤ area7 9 (24+j.val) := by decide +kernel

private theorem area7_9_from28 : ∀ j : Fin 4, 10128 ≤ area7 9 (28+j.val) := by decide +kernel

private theorem area7_9_from32 : ∀ j : Fin 4, 10128 ≤ area7 9 (32+j.val) := by decide +kernel

private theorem area7_9_from36 : ∀ j : Fin 4, 10128 ≤ area7 9 (36+j.val) := by decide +kernel

private theorem area7_9_from40 : ∀ j : Fin 4, 10128 ≤ area7 9 (40+j.val) := by decide +kernel

private theorem area7_9_from44 : ∀ j : Fin 4, 10128 ≤ area7 9 (44+j.val) := by decide +kernel

private theorem area7_9_from48 : ∀ j : Fin 4, 10128 ≤ area7 9 (48+j.val) := by decide +kernel

private theorem area7_9_from52 : ∀ j : Fin 4, 10128 ≤ area7 9 (52+j.val) := by decide +kernel

private theorem area7_9_from56 : ∀ j : Fin 4, 10128 ≤ area7 9 (56+j.val) := by decide +kernel

private theorem area7_9_from60 : ∀ j : Fin 4, 10128 ≤ area7 9 (60+j.val) := by decide +kernel

private theorem area7_9_from64 : ∀ j : Fin 4, 10128 ≤ area7 9 (64+j.val) := by decide +kernel

private theorem area7_9_from68 : ∀ j : Fin 4, 10128 ≤ area7 9 (68+j.val) := by decide +kernel

private theorem area7_9_from72 : ∀ j : Fin 4, 10128 ≤ area7 9 (72+j.val) := by decide +kernel

private theorem area7_9_from76 : ∀ j : Fin 4, 10128 ≤ area7 9 (76+j.val) := by decide +kernel

private theorem area7_9_from80 : ∀ j : Fin 4, 10128 ≤ area7 9 (80+j.val) := by decide +kernel

theorem phase7_9 : ∀ k : Fin 84, 10128 ≤ area7 9 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_9_from0 ⟨0, by decide⟩
  · exact area7_9_from0 ⟨1, by decide⟩
  · exact area7_9_from0 ⟨2, by decide⟩
  · exact area7_9_from0 ⟨3, by decide⟩
  · exact area7_9_from4 ⟨0, by decide⟩
  · exact area7_9_from4 ⟨1, by decide⟩
  · exact area7_9_from4 ⟨2, by decide⟩
  · exact area7_9_from4 ⟨3, by decide⟩
  · exact area7_9_from8 ⟨0, by decide⟩
  · exact area7_9_from8 ⟨1, by decide⟩
  · exact area7_9_from8 ⟨2, by decide⟩
  · exact area7_9_from8 ⟨3, by decide⟩
  · exact area7_9_from12 ⟨0, by decide⟩
  · exact area7_9_from12 ⟨1, by decide⟩
  · exact area7_9_from12 ⟨2, by decide⟩
  · exact area7_9_from12 ⟨3, by decide⟩
  · exact area7_9_from16 ⟨0, by decide⟩
  · exact area7_9_from16 ⟨1, by decide⟩
  · exact area7_9_from16 ⟨2, by decide⟩
  · exact area7_9_from16 ⟨3, by decide⟩
  · exact area7_9_from20 ⟨0, by decide⟩
  · exact area7_9_from20 ⟨1, by decide⟩
  · exact area7_9_from20 ⟨2, by decide⟩
  · exact area7_9_from20 ⟨3, by decide⟩
  · exact area7_9_from24 ⟨0, by decide⟩
  · exact area7_9_from24 ⟨1, by decide⟩
  · exact area7_9_from24 ⟨2, by decide⟩
  · exact area7_9_from24 ⟨3, by decide⟩
  · exact area7_9_from28 ⟨0, by decide⟩
  · exact area7_9_from28 ⟨1, by decide⟩
  · exact area7_9_from28 ⟨2, by decide⟩
  · exact area7_9_from28 ⟨3, by decide⟩
  · exact area7_9_from32 ⟨0, by decide⟩
  · exact area7_9_from32 ⟨1, by decide⟩
  · exact area7_9_from32 ⟨2, by decide⟩
  · exact area7_9_from32 ⟨3, by decide⟩
  · exact area7_9_from36 ⟨0, by decide⟩
  · exact area7_9_from36 ⟨1, by decide⟩
  · exact area7_9_from36 ⟨2, by decide⟩
  · exact area7_9_from36 ⟨3, by decide⟩
  · exact area7_9_from40 ⟨0, by decide⟩
  · exact area7_9_from40 ⟨1, by decide⟩
  · exact area7_9_from40 ⟨2, by decide⟩
  · exact area7_9_from40 ⟨3, by decide⟩
  · exact area7_9_from44 ⟨0, by decide⟩
  · exact area7_9_from44 ⟨1, by decide⟩
  · exact area7_9_from44 ⟨2, by decide⟩
  · exact area7_9_from44 ⟨3, by decide⟩
  · exact area7_9_from48 ⟨0, by decide⟩
  · exact area7_9_from48 ⟨1, by decide⟩
  · exact area7_9_from48 ⟨2, by decide⟩
  · exact area7_9_from48 ⟨3, by decide⟩
  · exact area7_9_from52 ⟨0, by decide⟩
  · exact area7_9_from52 ⟨1, by decide⟩
  · exact area7_9_from52 ⟨2, by decide⟩
  · exact area7_9_from52 ⟨3, by decide⟩
  · exact area7_9_from56 ⟨0, by decide⟩
  · exact area7_9_from56 ⟨1, by decide⟩
  · exact area7_9_from56 ⟨2, by decide⟩
  · exact area7_9_from56 ⟨3, by decide⟩
  · exact area7_9_from60 ⟨0, by decide⟩
  · exact area7_9_from60 ⟨1, by decide⟩
  · exact area7_9_from60 ⟨2, by decide⟩
  · exact area7_9_from60 ⟨3, by decide⟩
  · exact area7_9_from64 ⟨0, by decide⟩
  · exact area7_9_from64 ⟨1, by decide⟩
  · exact area7_9_from64 ⟨2, by decide⟩
  · exact area7_9_from64 ⟨3, by decide⟩
  · exact area7_9_from68 ⟨0, by decide⟩
  · exact area7_9_from68 ⟨1, by decide⟩
  · exact area7_9_from68 ⟨2, by decide⟩
  · exact area7_9_from68 ⟨3, by decide⟩
  · exact area7_9_from72 ⟨0, by decide⟩
  · exact area7_9_from72 ⟨1, by decide⟩
  · exact area7_9_from72 ⟨2, by decide⟩
  · exact area7_9_from72 ⟨3, by decide⟩
  · exact area7_9_from76 ⟨0, by decide⟩
  · exact area7_9_from76 ⟨1, by decide⟩
  · exact area7_9_from76 ⟨2, by decide⟩
  · exact area7_9_from76 ⟨3, by decide⟩
  · exact area7_9_from80 ⟨0, by decide⟩
  · exact area7_9_from80 ⟨1, by decide⟩
  · exact area7_9_from80 ⟨2, by decide⟩
  · exact area7_9_from80 ⟨3, by decide⟩

private theorem area7_10_from0 : ∀ j : Fin 4, 10128 ≤ area7 10 (0+j.val) := by decide +kernel

private theorem area7_10_from4 : ∀ j : Fin 4, 10128 ≤ area7 10 (4+j.val) := by decide +kernel

private theorem area7_10_from8 : ∀ j : Fin 4, 10128 ≤ area7 10 (8+j.val) := by decide +kernel

private theorem area7_10_from12 : ∀ j : Fin 4, 10128 ≤ area7 10 (12+j.val) := by decide +kernel

private theorem area7_10_from16 : ∀ j : Fin 4, 10128 ≤ area7 10 (16+j.val) := by decide +kernel

private theorem area7_10_from20 : ∀ j : Fin 4, 10128 ≤ area7 10 (20+j.val) := by decide +kernel

private theorem area7_10_from24 : ∀ j : Fin 4, 10128 ≤ area7 10 (24+j.val) := by decide +kernel

private theorem area7_10_from28 : ∀ j : Fin 4, 10128 ≤ area7 10 (28+j.val) := by decide +kernel

private theorem area7_10_from32 : ∀ j : Fin 4, 10128 ≤ area7 10 (32+j.val) := by decide +kernel

private theorem area7_10_from36 : ∀ j : Fin 4, 10128 ≤ area7 10 (36+j.val) := by decide +kernel

private theorem area7_10_from40 : ∀ j : Fin 4, 10128 ≤ area7 10 (40+j.val) := by decide +kernel

private theorem area7_10_from44 : ∀ j : Fin 4, 10128 ≤ area7 10 (44+j.val) := by decide +kernel

private theorem area7_10_from48 : ∀ j : Fin 4, 10128 ≤ area7 10 (48+j.val) := by decide +kernel

private theorem area7_10_from52 : ∀ j : Fin 4, 10128 ≤ area7 10 (52+j.val) := by decide +kernel

private theorem area7_10_from56 : ∀ j : Fin 4, 10128 ≤ area7 10 (56+j.val) := by decide +kernel

private theorem area7_10_from60 : ∀ j : Fin 4, 10128 ≤ area7 10 (60+j.val) := by decide +kernel

private theorem area7_10_from64 : ∀ j : Fin 4, 10128 ≤ area7 10 (64+j.val) := by decide +kernel

private theorem area7_10_from68 : ∀ j : Fin 4, 10128 ≤ area7 10 (68+j.val) := by decide +kernel

private theorem area7_10_from72 : ∀ j : Fin 4, 10128 ≤ area7 10 (72+j.val) := by decide +kernel

private theorem area7_10_from76 : ∀ j : Fin 4, 10128 ≤ area7 10 (76+j.val) := by decide +kernel

private theorem area7_10_from80 : ∀ j : Fin 4, 10128 ≤ area7 10 (80+j.val) := by decide +kernel

theorem phase7_10 : ∀ k : Fin 84, 10128 ≤ area7 10 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_10_from0 ⟨0, by decide⟩
  · exact area7_10_from0 ⟨1, by decide⟩
  · exact area7_10_from0 ⟨2, by decide⟩
  · exact area7_10_from0 ⟨3, by decide⟩
  · exact area7_10_from4 ⟨0, by decide⟩
  · exact area7_10_from4 ⟨1, by decide⟩
  · exact area7_10_from4 ⟨2, by decide⟩
  · exact area7_10_from4 ⟨3, by decide⟩
  · exact area7_10_from8 ⟨0, by decide⟩
  · exact area7_10_from8 ⟨1, by decide⟩
  · exact area7_10_from8 ⟨2, by decide⟩
  · exact area7_10_from8 ⟨3, by decide⟩
  · exact area7_10_from12 ⟨0, by decide⟩
  · exact area7_10_from12 ⟨1, by decide⟩
  · exact area7_10_from12 ⟨2, by decide⟩
  · exact area7_10_from12 ⟨3, by decide⟩
  · exact area7_10_from16 ⟨0, by decide⟩
  · exact area7_10_from16 ⟨1, by decide⟩
  · exact area7_10_from16 ⟨2, by decide⟩
  · exact area7_10_from16 ⟨3, by decide⟩
  · exact area7_10_from20 ⟨0, by decide⟩
  · exact area7_10_from20 ⟨1, by decide⟩
  · exact area7_10_from20 ⟨2, by decide⟩
  · exact area7_10_from20 ⟨3, by decide⟩
  · exact area7_10_from24 ⟨0, by decide⟩
  · exact area7_10_from24 ⟨1, by decide⟩
  · exact area7_10_from24 ⟨2, by decide⟩
  · exact area7_10_from24 ⟨3, by decide⟩
  · exact area7_10_from28 ⟨0, by decide⟩
  · exact area7_10_from28 ⟨1, by decide⟩
  · exact area7_10_from28 ⟨2, by decide⟩
  · exact area7_10_from28 ⟨3, by decide⟩
  · exact area7_10_from32 ⟨0, by decide⟩
  · exact area7_10_from32 ⟨1, by decide⟩
  · exact area7_10_from32 ⟨2, by decide⟩
  · exact area7_10_from32 ⟨3, by decide⟩
  · exact area7_10_from36 ⟨0, by decide⟩
  · exact area7_10_from36 ⟨1, by decide⟩
  · exact area7_10_from36 ⟨2, by decide⟩
  · exact area7_10_from36 ⟨3, by decide⟩
  · exact area7_10_from40 ⟨0, by decide⟩
  · exact area7_10_from40 ⟨1, by decide⟩
  · exact area7_10_from40 ⟨2, by decide⟩
  · exact area7_10_from40 ⟨3, by decide⟩
  · exact area7_10_from44 ⟨0, by decide⟩
  · exact area7_10_from44 ⟨1, by decide⟩
  · exact area7_10_from44 ⟨2, by decide⟩
  · exact area7_10_from44 ⟨3, by decide⟩
  · exact area7_10_from48 ⟨0, by decide⟩
  · exact area7_10_from48 ⟨1, by decide⟩
  · exact area7_10_from48 ⟨2, by decide⟩
  · exact area7_10_from48 ⟨3, by decide⟩
  · exact area7_10_from52 ⟨0, by decide⟩
  · exact area7_10_from52 ⟨1, by decide⟩
  · exact area7_10_from52 ⟨2, by decide⟩
  · exact area7_10_from52 ⟨3, by decide⟩
  · exact area7_10_from56 ⟨0, by decide⟩
  · exact area7_10_from56 ⟨1, by decide⟩
  · exact area7_10_from56 ⟨2, by decide⟩
  · exact area7_10_from56 ⟨3, by decide⟩
  · exact area7_10_from60 ⟨0, by decide⟩
  · exact area7_10_from60 ⟨1, by decide⟩
  · exact area7_10_from60 ⟨2, by decide⟩
  · exact area7_10_from60 ⟨3, by decide⟩
  · exact area7_10_from64 ⟨0, by decide⟩
  · exact area7_10_from64 ⟨1, by decide⟩
  · exact area7_10_from64 ⟨2, by decide⟩
  · exact area7_10_from64 ⟨3, by decide⟩
  · exact area7_10_from68 ⟨0, by decide⟩
  · exact area7_10_from68 ⟨1, by decide⟩
  · exact area7_10_from68 ⟨2, by decide⟩
  · exact area7_10_from68 ⟨3, by decide⟩
  · exact area7_10_from72 ⟨0, by decide⟩
  · exact area7_10_from72 ⟨1, by decide⟩
  · exact area7_10_from72 ⟨2, by decide⟩
  · exact area7_10_from72 ⟨3, by decide⟩
  · exact area7_10_from76 ⟨0, by decide⟩
  · exact area7_10_from76 ⟨1, by decide⟩
  · exact area7_10_from76 ⟨2, by decide⟩
  · exact area7_10_from76 ⟨3, by decide⟩
  · exact area7_10_from80 ⟨0, by decide⟩
  · exact area7_10_from80 ⟨1, by decide⟩
  · exact area7_10_from80 ⟨2, by decide⟩
  · exact area7_10_from80 ⟨3, by decide⟩

private theorem area7_11_from0 : ∀ j : Fin 4, 10128 ≤ area7 11 (0+j.val) := by decide +kernel

private theorem area7_11_from4 : ∀ j : Fin 4, 10128 ≤ area7 11 (4+j.val) := by decide +kernel

private theorem area7_11_from8 : ∀ j : Fin 4, 10128 ≤ area7 11 (8+j.val) := by decide +kernel

private theorem area7_11_from12 : ∀ j : Fin 4, 10128 ≤ area7 11 (12+j.val) := by decide +kernel

private theorem area7_11_from16 : ∀ j : Fin 4, 10128 ≤ area7 11 (16+j.val) := by decide +kernel

private theorem area7_11_from20 : ∀ j : Fin 4, 10128 ≤ area7 11 (20+j.val) := by decide +kernel

private theorem area7_11_from24 : ∀ j : Fin 4, 10128 ≤ area7 11 (24+j.val) := by decide +kernel

private theorem area7_11_from28 : ∀ j : Fin 4, 10128 ≤ area7 11 (28+j.val) := by decide +kernel

private theorem area7_11_from32 : ∀ j : Fin 4, 10128 ≤ area7 11 (32+j.val) := by decide +kernel

private theorem area7_11_from36 : ∀ j : Fin 4, 10128 ≤ area7 11 (36+j.val) := by decide +kernel

private theorem area7_11_from40 : ∀ j : Fin 4, 10128 ≤ area7 11 (40+j.val) := by decide +kernel

private theorem area7_11_from44 : ∀ j : Fin 4, 10128 ≤ area7 11 (44+j.val) := by decide +kernel

private theorem area7_11_from48 : ∀ j : Fin 4, 10128 ≤ area7 11 (48+j.val) := by decide +kernel

private theorem area7_11_from52 : ∀ j : Fin 4, 10128 ≤ area7 11 (52+j.val) := by decide +kernel

private theorem area7_11_from56 : ∀ j : Fin 4, 10128 ≤ area7 11 (56+j.val) := by decide +kernel

private theorem area7_11_from60 : ∀ j : Fin 4, 10128 ≤ area7 11 (60+j.val) := by decide +kernel

private theorem area7_11_from64 : ∀ j : Fin 4, 10128 ≤ area7 11 (64+j.val) := by decide +kernel

private theorem area7_11_from68 : ∀ j : Fin 4, 10128 ≤ area7 11 (68+j.val) := by decide +kernel

private theorem area7_11_from72 : ∀ j : Fin 4, 10128 ≤ area7 11 (72+j.val) := by decide +kernel

private theorem area7_11_from76 : ∀ j : Fin 4, 10128 ≤ area7 11 (76+j.val) := by decide +kernel

private theorem area7_11_from80 : ∀ j : Fin 4, 10128 ≤ area7 11 (80+j.val) := by decide +kernel

theorem phase7_11 : ∀ k : Fin 84, 10128 ≤ area7 11 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_11_from0 ⟨0, by decide⟩
  · exact area7_11_from0 ⟨1, by decide⟩
  · exact area7_11_from0 ⟨2, by decide⟩
  · exact area7_11_from0 ⟨3, by decide⟩
  · exact area7_11_from4 ⟨0, by decide⟩
  · exact area7_11_from4 ⟨1, by decide⟩
  · exact area7_11_from4 ⟨2, by decide⟩
  · exact area7_11_from4 ⟨3, by decide⟩
  · exact area7_11_from8 ⟨0, by decide⟩
  · exact area7_11_from8 ⟨1, by decide⟩
  · exact area7_11_from8 ⟨2, by decide⟩
  · exact area7_11_from8 ⟨3, by decide⟩
  · exact area7_11_from12 ⟨0, by decide⟩
  · exact area7_11_from12 ⟨1, by decide⟩
  · exact area7_11_from12 ⟨2, by decide⟩
  · exact area7_11_from12 ⟨3, by decide⟩
  · exact area7_11_from16 ⟨0, by decide⟩
  · exact area7_11_from16 ⟨1, by decide⟩
  · exact area7_11_from16 ⟨2, by decide⟩
  · exact area7_11_from16 ⟨3, by decide⟩
  · exact area7_11_from20 ⟨0, by decide⟩
  · exact area7_11_from20 ⟨1, by decide⟩
  · exact area7_11_from20 ⟨2, by decide⟩
  · exact area7_11_from20 ⟨3, by decide⟩
  · exact area7_11_from24 ⟨0, by decide⟩
  · exact area7_11_from24 ⟨1, by decide⟩
  · exact area7_11_from24 ⟨2, by decide⟩
  · exact area7_11_from24 ⟨3, by decide⟩
  · exact area7_11_from28 ⟨0, by decide⟩
  · exact area7_11_from28 ⟨1, by decide⟩
  · exact area7_11_from28 ⟨2, by decide⟩
  · exact area7_11_from28 ⟨3, by decide⟩
  · exact area7_11_from32 ⟨0, by decide⟩
  · exact area7_11_from32 ⟨1, by decide⟩
  · exact area7_11_from32 ⟨2, by decide⟩
  · exact area7_11_from32 ⟨3, by decide⟩
  · exact area7_11_from36 ⟨0, by decide⟩
  · exact area7_11_from36 ⟨1, by decide⟩
  · exact area7_11_from36 ⟨2, by decide⟩
  · exact area7_11_from36 ⟨3, by decide⟩
  · exact area7_11_from40 ⟨0, by decide⟩
  · exact area7_11_from40 ⟨1, by decide⟩
  · exact area7_11_from40 ⟨2, by decide⟩
  · exact area7_11_from40 ⟨3, by decide⟩
  · exact area7_11_from44 ⟨0, by decide⟩
  · exact area7_11_from44 ⟨1, by decide⟩
  · exact area7_11_from44 ⟨2, by decide⟩
  · exact area7_11_from44 ⟨3, by decide⟩
  · exact area7_11_from48 ⟨0, by decide⟩
  · exact area7_11_from48 ⟨1, by decide⟩
  · exact area7_11_from48 ⟨2, by decide⟩
  · exact area7_11_from48 ⟨3, by decide⟩
  · exact area7_11_from52 ⟨0, by decide⟩
  · exact area7_11_from52 ⟨1, by decide⟩
  · exact area7_11_from52 ⟨2, by decide⟩
  · exact area7_11_from52 ⟨3, by decide⟩
  · exact area7_11_from56 ⟨0, by decide⟩
  · exact area7_11_from56 ⟨1, by decide⟩
  · exact area7_11_from56 ⟨2, by decide⟩
  · exact area7_11_from56 ⟨3, by decide⟩
  · exact area7_11_from60 ⟨0, by decide⟩
  · exact area7_11_from60 ⟨1, by decide⟩
  · exact area7_11_from60 ⟨2, by decide⟩
  · exact area7_11_from60 ⟨3, by decide⟩
  · exact area7_11_from64 ⟨0, by decide⟩
  · exact area7_11_from64 ⟨1, by decide⟩
  · exact area7_11_from64 ⟨2, by decide⟩
  · exact area7_11_from64 ⟨3, by decide⟩
  · exact area7_11_from68 ⟨0, by decide⟩
  · exact area7_11_from68 ⟨1, by decide⟩
  · exact area7_11_from68 ⟨2, by decide⟩
  · exact area7_11_from68 ⟨3, by decide⟩
  · exact area7_11_from72 ⟨0, by decide⟩
  · exact area7_11_from72 ⟨1, by decide⟩
  · exact area7_11_from72 ⟨2, by decide⟩
  · exact area7_11_from72 ⟨3, by decide⟩
  · exact area7_11_from76 ⟨0, by decide⟩
  · exact area7_11_from76 ⟨1, by decide⟩
  · exact area7_11_from76 ⟨2, by decide⟩
  · exact area7_11_from76 ⟨3, by decide⟩
  · exact area7_11_from80 ⟨0, by decide⟩
  · exact area7_11_from80 ⟨1, by decide⟩
  · exact area7_11_from80 ⟨2, by decide⟩
  · exact area7_11_from80 ⟨3, by decide⟩

end EHP.Certificates.PairedFirstDerivative
