module

public import EHP.Certificates.Generated.PairedFirstDerivative.Degree007.Phase16To19

@[expose] public section
namespace EHP.Certificates.PairedFirstDerivative

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

private theorem area7_20_from0 : ∀ j : Fin 4, 10128 ≤ area7 20 (0+j.val) := by decide +kernel

private theorem area7_20_from4 : ∀ j : Fin 4, 10128 ≤ area7 20 (4+j.val) := by decide +kernel

private theorem area7_20_from8 : ∀ j : Fin 4, 10128 ≤ area7 20 (8+j.val) := by decide +kernel

private theorem area7_20_from12 : ∀ j : Fin 4, 10128 ≤ area7 20 (12+j.val) := by decide +kernel

private theorem area7_20_from16 : ∀ j : Fin 4, 10128 ≤ area7 20 (16+j.val) := by decide +kernel

private theorem area7_20_from20 : ∀ j : Fin 4, 10128 ≤ area7 20 (20+j.val) := by decide +kernel

private theorem area7_20_from24 : ∀ j : Fin 4, 10128 ≤ area7 20 (24+j.val) := by decide +kernel

private theorem area7_20_from28 : ∀ j : Fin 4, 10128 ≤ area7 20 (28+j.val) := by decide +kernel

private theorem area7_20_from32 : ∀ j : Fin 4, 10128 ≤ area7 20 (32+j.val) := by decide +kernel

private theorem area7_20_from36 : ∀ j : Fin 4, 10128 ≤ area7 20 (36+j.val) := by decide +kernel

private theorem area7_20_from40 : ∀ j : Fin 4, 10128 ≤ area7 20 (40+j.val) := by decide +kernel

private theorem area7_20_from44 : ∀ j : Fin 4, 10128 ≤ area7 20 (44+j.val) := by decide +kernel

private theorem area7_20_from48 : ∀ j : Fin 4, 10128 ≤ area7 20 (48+j.val) := by decide +kernel

private theorem area7_20_from52 : ∀ j : Fin 4, 10128 ≤ area7 20 (52+j.val) := by decide +kernel

private theorem area7_20_from56 : ∀ j : Fin 4, 10128 ≤ area7 20 (56+j.val) := by decide +kernel

private theorem area7_20_from60 : ∀ j : Fin 4, 10128 ≤ area7 20 (60+j.val) := by decide +kernel

private theorem area7_20_from64 : ∀ j : Fin 4, 10128 ≤ area7 20 (64+j.val) := by decide +kernel

private theorem area7_20_from68 : ∀ j : Fin 4, 10128 ≤ area7 20 (68+j.val) := by decide +kernel

private theorem area7_20_from72 : ∀ j : Fin 4, 10128 ≤ area7 20 (72+j.val) := by decide +kernel

private theorem area7_20_from76 : ∀ j : Fin 4, 10128 ≤ area7 20 (76+j.val) := by decide +kernel

private theorem area7_20_from80 : ∀ j : Fin 4, 10128 ≤ area7 20 (80+j.val) := by decide +kernel

theorem phase7_20 : ∀ k : Fin 84, 10128 ≤ area7 20 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_20_from0 ⟨0, by decide⟩
  · exact area7_20_from0 ⟨1, by decide⟩
  · exact area7_20_from0 ⟨2, by decide⟩
  · exact area7_20_from0 ⟨3, by decide⟩
  · exact area7_20_from4 ⟨0, by decide⟩
  · exact area7_20_from4 ⟨1, by decide⟩
  · exact area7_20_from4 ⟨2, by decide⟩
  · exact area7_20_from4 ⟨3, by decide⟩
  · exact area7_20_from8 ⟨0, by decide⟩
  · exact area7_20_from8 ⟨1, by decide⟩
  · exact area7_20_from8 ⟨2, by decide⟩
  · exact area7_20_from8 ⟨3, by decide⟩
  · exact area7_20_from12 ⟨0, by decide⟩
  · exact area7_20_from12 ⟨1, by decide⟩
  · exact area7_20_from12 ⟨2, by decide⟩
  · exact area7_20_from12 ⟨3, by decide⟩
  · exact area7_20_from16 ⟨0, by decide⟩
  · exact area7_20_from16 ⟨1, by decide⟩
  · exact area7_20_from16 ⟨2, by decide⟩
  · exact area7_20_from16 ⟨3, by decide⟩
  · exact area7_20_from20 ⟨0, by decide⟩
  · exact area7_20_from20 ⟨1, by decide⟩
  · exact area7_20_from20 ⟨2, by decide⟩
  · exact area7_20_from20 ⟨3, by decide⟩
  · exact area7_20_from24 ⟨0, by decide⟩
  · exact area7_20_from24 ⟨1, by decide⟩
  · exact area7_20_from24 ⟨2, by decide⟩
  · exact area7_20_from24 ⟨3, by decide⟩
  · exact area7_20_from28 ⟨0, by decide⟩
  · exact area7_20_from28 ⟨1, by decide⟩
  · exact area7_20_from28 ⟨2, by decide⟩
  · exact area7_20_from28 ⟨3, by decide⟩
  · exact area7_20_from32 ⟨0, by decide⟩
  · exact area7_20_from32 ⟨1, by decide⟩
  · exact area7_20_from32 ⟨2, by decide⟩
  · exact area7_20_from32 ⟨3, by decide⟩
  · exact area7_20_from36 ⟨0, by decide⟩
  · exact area7_20_from36 ⟨1, by decide⟩
  · exact area7_20_from36 ⟨2, by decide⟩
  · exact area7_20_from36 ⟨3, by decide⟩
  · exact area7_20_from40 ⟨0, by decide⟩
  · exact area7_20_from40 ⟨1, by decide⟩
  · exact area7_20_from40 ⟨2, by decide⟩
  · exact area7_20_from40 ⟨3, by decide⟩
  · exact area7_20_from44 ⟨0, by decide⟩
  · exact area7_20_from44 ⟨1, by decide⟩
  · exact area7_20_from44 ⟨2, by decide⟩
  · exact area7_20_from44 ⟨3, by decide⟩
  · exact area7_20_from48 ⟨0, by decide⟩
  · exact area7_20_from48 ⟨1, by decide⟩
  · exact area7_20_from48 ⟨2, by decide⟩
  · exact area7_20_from48 ⟨3, by decide⟩
  · exact area7_20_from52 ⟨0, by decide⟩
  · exact area7_20_from52 ⟨1, by decide⟩
  · exact area7_20_from52 ⟨2, by decide⟩
  · exact area7_20_from52 ⟨3, by decide⟩
  · exact area7_20_from56 ⟨0, by decide⟩
  · exact area7_20_from56 ⟨1, by decide⟩
  · exact area7_20_from56 ⟨2, by decide⟩
  · exact area7_20_from56 ⟨3, by decide⟩
  · exact area7_20_from60 ⟨0, by decide⟩
  · exact area7_20_from60 ⟨1, by decide⟩
  · exact area7_20_from60 ⟨2, by decide⟩
  · exact area7_20_from60 ⟨3, by decide⟩
  · exact area7_20_from64 ⟨0, by decide⟩
  · exact area7_20_from64 ⟨1, by decide⟩
  · exact area7_20_from64 ⟨2, by decide⟩
  · exact area7_20_from64 ⟨3, by decide⟩
  · exact area7_20_from68 ⟨0, by decide⟩
  · exact area7_20_from68 ⟨1, by decide⟩
  · exact area7_20_from68 ⟨2, by decide⟩
  · exact area7_20_from68 ⟨3, by decide⟩
  · exact area7_20_from72 ⟨0, by decide⟩
  · exact area7_20_from72 ⟨1, by decide⟩
  · exact area7_20_from72 ⟨2, by decide⟩
  · exact area7_20_from72 ⟨3, by decide⟩
  · exact area7_20_from76 ⟨0, by decide⟩
  · exact area7_20_from76 ⟨1, by decide⟩
  · exact area7_20_from76 ⟨2, by decide⟩
  · exact area7_20_from76 ⟨3, by decide⟩
  · exact area7_20_from80 ⟨0, by decide⟩
  · exact area7_20_from80 ⟨1, by decide⟩
  · exact area7_20_from80 ⟨2, by decide⟩
  · exact area7_20_from80 ⟨3, by decide⟩

private theorem area7_21_from0 : ∀ j : Fin 4, 10128 ≤ area7 21 (0+j.val) := by decide +kernel

private theorem area7_21_from4 : ∀ j : Fin 4, 10128 ≤ area7 21 (4+j.val) := by decide +kernel

private theorem area7_21_from8 : ∀ j : Fin 4, 10128 ≤ area7 21 (8+j.val) := by decide +kernel

private theorem area7_21_from12 : ∀ j : Fin 4, 10128 ≤ area7 21 (12+j.val) := by decide +kernel

private theorem area7_21_from16 : ∀ j : Fin 4, 10128 ≤ area7 21 (16+j.val) := by decide +kernel

private theorem area7_21_from20 : ∀ j : Fin 4, 10128 ≤ area7 21 (20+j.val) := by decide +kernel

private theorem area7_21_from24 : ∀ j : Fin 4, 10128 ≤ area7 21 (24+j.val) := by decide +kernel

private theorem area7_21_from28 : ∀ j : Fin 4, 10128 ≤ area7 21 (28+j.val) := by decide +kernel

private theorem area7_21_from32 : ∀ j : Fin 4, 10128 ≤ area7 21 (32+j.val) := by decide +kernel

private theorem area7_21_from36 : ∀ j : Fin 4, 10128 ≤ area7 21 (36+j.val) := by decide +kernel

private theorem area7_21_from40 : ∀ j : Fin 4, 10128 ≤ area7 21 (40+j.val) := by decide +kernel

private theorem area7_21_from44 : ∀ j : Fin 4, 10128 ≤ area7 21 (44+j.val) := by decide +kernel

private theorem area7_21_from48 : ∀ j : Fin 4, 10128 ≤ area7 21 (48+j.val) := by decide +kernel

private theorem area7_21_from52 : ∀ j : Fin 4, 10128 ≤ area7 21 (52+j.val) := by decide +kernel

private theorem area7_21_from56 : ∀ j : Fin 4, 10128 ≤ area7 21 (56+j.val) := by decide +kernel

private theorem area7_21_from60 : ∀ j : Fin 4, 10128 ≤ area7 21 (60+j.val) := by decide +kernel

private theorem area7_21_from64 : ∀ j : Fin 4, 10128 ≤ area7 21 (64+j.val) := by decide +kernel

private theorem area7_21_from68 : ∀ j : Fin 4, 10128 ≤ area7 21 (68+j.val) := by decide +kernel

private theorem area7_21_from72 : ∀ j : Fin 4, 10128 ≤ area7 21 (72+j.val) := by decide +kernel

private theorem area7_21_from76 : ∀ j : Fin 4, 10128 ≤ area7 21 (76+j.val) := by decide +kernel

private theorem area7_21_from80 : ∀ j : Fin 4, 10128 ≤ area7 21 (80+j.val) := by decide +kernel

theorem phase7_21 : ∀ k : Fin 84, 10128 ≤ area7 21 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_21_from0 ⟨0, by decide⟩
  · exact area7_21_from0 ⟨1, by decide⟩
  · exact area7_21_from0 ⟨2, by decide⟩
  · exact area7_21_from0 ⟨3, by decide⟩
  · exact area7_21_from4 ⟨0, by decide⟩
  · exact area7_21_from4 ⟨1, by decide⟩
  · exact area7_21_from4 ⟨2, by decide⟩
  · exact area7_21_from4 ⟨3, by decide⟩
  · exact area7_21_from8 ⟨0, by decide⟩
  · exact area7_21_from8 ⟨1, by decide⟩
  · exact area7_21_from8 ⟨2, by decide⟩
  · exact area7_21_from8 ⟨3, by decide⟩
  · exact area7_21_from12 ⟨0, by decide⟩
  · exact area7_21_from12 ⟨1, by decide⟩
  · exact area7_21_from12 ⟨2, by decide⟩
  · exact area7_21_from12 ⟨3, by decide⟩
  · exact area7_21_from16 ⟨0, by decide⟩
  · exact area7_21_from16 ⟨1, by decide⟩
  · exact area7_21_from16 ⟨2, by decide⟩
  · exact area7_21_from16 ⟨3, by decide⟩
  · exact area7_21_from20 ⟨0, by decide⟩
  · exact area7_21_from20 ⟨1, by decide⟩
  · exact area7_21_from20 ⟨2, by decide⟩
  · exact area7_21_from20 ⟨3, by decide⟩
  · exact area7_21_from24 ⟨0, by decide⟩
  · exact area7_21_from24 ⟨1, by decide⟩
  · exact area7_21_from24 ⟨2, by decide⟩
  · exact area7_21_from24 ⟨3, by decide⟩
  · exact area7_21_from28 ⟨0, by decide⟩
  · exact area7_21_from28 ⟨1, by decide⟩
  · exact area7_21_from28 ⟨2, by decide⟩
  · exact area7_21_from28 ⟨3, by decide⟩
  · exact area7_21_from32 ⟨0, by decide⟩
  · exact area7_21_from32 ⟨1, by decide⟩
  · exact area7_21_from32 ⟨2, by decide⟩
  · exact area7_21_from32 ⟨3, by decide⟩
  · exact area7_21_from36 ⟨0, by decide⟩
  · exact area7_21_from36 ⟨1, by decide⟩
  · exact area7_21_from36 ⟨2, by decide⟩
  · exact area7_21_from36 ⟨3, by decide⟩
  · exact area7_21_from40 ⟨0, by decide⟩
  · exact area7_21_from40 ⟨1, by decide⟩
  · exact area7_21_from40 ⟨2, by decide⟩
  · exact area7_21_from40 ⟨3, by decide⟩
  · exact area7_21_from44 ⟨0, by decide⟩
  · exact area7_21_from44 ⟨1, by decide⟩
  · exact area7_21_from44 ⟨2, by decide⟩
  · exact area7_21_from44 ⟨3, by decide⟩
  · exact area7_21_from48 ⟨0, by decide⟩
  · exact area7_21_from48 ⟨1, by decide⟩
  · exact area7_21_from48 ⟨2, by decide⟩
  · exact area7_21_from48 ⟨3, by decide⟩
  · exact area7_21_from52 ⟨0, by decide⟩
  · exact area7_21_from52 ⟨1, by decide⟩
  · exact area7_21_from52 ⟨2, by decide⟩
  · exact area7_21_from52 ⟨3, by decide⟩
  · exact area7_21_from56 ⟨0, by decide⟩
  · exact area7_21_from56 ⟨1, by decide⟩
  · exact area7_21_from56 ⟨2, by decide⟩
  · exact area7_21_from56 ⟨3, by decide⟩
  · exact area7_21_from60 ⟨0, by decide⟩
  · exact area7_21_from60 ⟨1, by decide⟩
  · exact area7_21_from60 ⟨2, by decide⟩
  · exact area7_21_from60 ⟨3, by decide⟩
  · exact area7_21_from64 ⟨0, by decide⟩
  · exact area7_21_from64 ⟨1, by decide⟩
  · exact area7_21_from64 ⟨2, by decide⟩
  · exact area7_21_from64 ⟨3, by decide⟩
  · exact area7_21_from68 ⟨0, by decide⟩
  · exact area7_21_from68 ⟨1, by decide⟩
  · exact area7_21_from68 ⟨2, by decide⟩
  · exact area7_21_from68 ⟨3, by decide⟩
  · exact area7_21_from72 ⟨0, by decide⟩
  · exact area7_21_from72 ⟨1, by decide⟩
  · exact area7_21_from72 ⟨2, by decide⟩
  · exact area7_21_from72 ⟨3, by decide⟩
  · exact area7_21_from76 ⟨0, by decide⟩
  · exact area7_21_from76 ⟨1, by decide⟩
  · exact area7_21_from76 ⟨2, by decide⟩
  · exact area7_21_from76 ⟨3, by decide⟩
  · exact area7_21_from80 ⟨0, by decide⟩
  · exact area7_21_from80 ⟨1, by decide⟩
  · exact area7_21_from80 ⟨2, by decide⟩
  · exact area7_21_from80 ⟨3, by decide⟩

private theorem area7_22_from0 : ∀ j : Fin 4, 10128 ≤ area7 22 (0+j.val) := by decide +kernel

private theorem area7_22_from4 : ∀ j : Fin 4, 10128 ≤ area7 22 (4+j.val) := by decide +kernel

private theorem area7_22_from8 : ∀ j : Fin 4, 10128 ≤ area7 22 (8+j.val) := by decide +kernel

private theorem area7_22_from12 : ∀ j : Fin 4, 10128 ≤ area7 22 (12+j.val) := by decide +kernel

private theorem area7_22_from16 : ∀ j : Fin 4, 10128 ≤ area7 22 (16+j.val) := by decide +kernel

private theorem area7_22_from20 : ∀ j : Fin 4, 10128 ≤ area7 22 (20+j.val) := by decide +kernel

private theorem area7_22_from24 : ∀ j : Fin 4, 10128 ≤ area7 22 (24+j.val) := by decide +kernel

private theorem area7_22_from28 : ∀ j : Fin 4, 10128 ≤ area7 22 (28+j.val) := by decide +kernel

private theorem area7_22_from32 : ∀ j : Fin 4, 10128 ≤ area7 22 (32+j.val) := by decide +kernel

private theorem area7_22_from36 : ∀ j : Fin 4, 10128 ≤ area7 22 (36+j.val) := by decide +kernel

private theorem area7_22_from40 : ∀ j : Fin 4, 10128 ≤ area7 22 (40+j.val) := by decide +kernel

private theorem area7_22_from44 : ∀ j : Fin 4, 10128 ≤ area7 22 (44+j.val) := by decide +kernel

private theorem area7_22_from48 : ∀ j : Fin 4, 10128 ≤ area7 22 (48+j.val) := by decide +kernel

private theorem area7_22_from52 : ∀ j : Fin 4, 10128 ≤ area7 22 (52+j.val) := by decide +kernel

private theorem area7_22_from56 : ∀ j : Fin 4, 10128 ≤ area7 22 (56+j.val) := by decide +kernel

private theorem area7_22_from60 : ∀ j : Fin 4, 10128 ≤ area7 22 (60+j.val) := by decide +kernel

private theorem area7_22_from64 : ∀ j : Fin 4, 10128 ≤ area7 22 (64+j.val) := by decide +kernel

private theorem area7_22_from68 : ∀ j : Fin 4, 10128 ≤ area7 22 (68+j.val) := by decide +kernel

private theorem area7_22_from72 : ∀ j : Fin 4, 10128 ≤ area7 22 (72+j.val) := by decide +kernel

private theorem area7_22_from76 : ∀ j : Fin 4, 10128 ≤ area7 22 (76+j.val) := by decide +kernel

private theorem area7_22_from80 : ∀ j : Fin 4, 10128 ≤ area7 22 (80+j.val) := by decide +kernel

theorem phase7_22 : ∀ k : Fin 84, 10128 ≤ area7 22 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_22_from0 ⟨0, by decide⟩
  · exact area7_22_from0 ⟨1, by decide⟩
  · exact area7_22_from0 ⟨2, by decide⟩
  · exact area7_22_from0 ⟨3, by decide⟩
  · exact area7_22_from4 ⟨0, by decide⟩
  · exact area7_22_from4 ⟨1, by decide⟩
  · exact area7_22_from4 ⟨2, by decide⟩
  · exact area7_22_from4 ⟨3, by decide⟩
  · exact area7_22_from8 ⟨0, by decide⟩
  · exact area7_22_from8 ⟨1, by decide⟩
  · exact area7_22_from8 ⟨2, by decide⟩
  · exact area7_22_from8 ⟨3, by decide⟩
  · exact area7_22_from12 ⟨0, by decide⟩
  · exact area7_22_from12 ⟨1, by decide⟩
  · exact area7_22_from12 ⟨2, by decide⟩
  · exact area7_22_from12 ⟨3, by decide⟩
  · exact area7_22_from16 ⟨0, by decide⟩
  · exact area7_22_from16 ⟨1, by decide⟩
  · exact area7_22_from16 ⟨2, by decide⟩
  · exact area7_22_from16 ⟨3, by decide⟩
  · exact area7_22_from20 ⟨0, by decide⟩
  · exact area7_22_from20 ⟨1, by decide⟩
  · exact area7_22_from20 ⟨2, by decide⟩
  · exact area7_22_from20 ⟨3, by decide⟩
  · exact area7_22_from24 ⟨0, by decide⟩
  · exact area7_22_from24 ⟨1, by decide⟩
  · exact area7_22_from24 ⟨2, by decide⟩
  · exact area7_22_from24 ⟨3, by decide⟩
  · exact area7_22_from28 ⟨0, by decide⟩
  · exact area7_22_from28 ⟨1, by decide⟩
  · exact area7_22_from28 ⟨2, by decide⟩
  · exact area7_22_from28 ⟨3, by decide⟩
  · exact area7_22_from32 ⟨0, by decide⟩
  · exact area7_22_from32 ⟨1, by decide⟩
  · exact area7_22_from32 ⟨2, by decide⟩
  · exact area7_22_from32 ⟨3, by decide⟩
  · exact area7_22_from36 ⟨0, by decide⟩
  · exact area7_22_from36 ⟨1, by decide⟩
  · exact area7_22_from36 ⟨2, by decide⟩
  · exact area7_22_from36 ⟨3, by decide⟩
  · exact area7_22_from40 ⟨0, by decide⟩
  · exact area7_22_from40 ⟨1, by decide⟩
  · exact area7_22_from40 ⟨2, by decide⟩
  · exact area7_22_from40 ⟨3, by decide⟩
  · exact area7_22_from44 ⟨0, by decide⟩
  · exact area7_22_from44 ⟨1, by decide⟩
  · exact area7_22_from44 ⟨2, by decide⟩
  · exact area7_22_from44 ⟨3, by decide⟩
  · exact area7_22_from48 ⟨0, by decide⟩
  · exact area7_22_from48 ⟨1, by decide⟩
  · exact area7_22_from48 ⟨2, by decide⟩
  · exact area7_22_from48 ⟨3, by decide⟩
  · exact area7_22_from52 ⟨0, by decide⟩
  · exact area7_22_from52 ⟨1, by decide⟩
  · exact area7_22_from52 ⟨2, by decide⟩
  · exact area7_22_from52 ⟨3, by decide⟩
  · exact area7_22_from56 ⟨0, by decide⟩
  · exact area7_22_from56 ⟨1, by decide⟩
  · exact area7_22_from56 ⟨2, by decide⟩
  · exact area7_22_from56 ⟨3, by decide⟩
  · exact area7_22_from60 ⟨0, by decide⟩
  · exact area7_22_from60 ⟨1, by decide⟩
  · exact area7_22_from60 ⟨2, by decide⟩
  · exact area7_22_from60 ⟨3, by decide⟩
  · exact area7_22_from64 ⟨0, by decide⟩
  · exact area7_22_from64 ⟨1, by decide⟩
  · exact area7_22_from64 ⟨2, by decide⟩
  · exact area7_22_from64 ⟨3, by decide⟩
  · exact area7_22_from68 ⟨0, by decide⟩
  · exact area7_22_from68 ⟨1, by decide⟩
  · exact area7_22_from68 ⟨2, by decide⟩
  · exact area7_22_from68 ⟨3, by decide⟩
  · exact area7_22_from72 ⟨0, by decide⟩
  · exact area7_22_from72 ⟨1, by decide⟩
  · exact area7_22_from72 ⟨2, by decide⟩
  · exact area7_22_from72 ⟨3, by decide⟩
  · exact area7_22_from76 ⟨0, by decide⟩
  · exact area7_22_from76 ⟨1, by decide⟩
  · exact area7_22_from76 ⟨2, by decide⟩
  · exact area7_22_from76 ⟨3, by decide⟩
  · exact area7_22_from80 ⟨0, by decide⟩
  · exact area7_22_from80 ⟨1, by decide⟩
  · exact area7_22_from80 ⟨2, by decide⟩
  · exact area7_22_from80 ⟨3, by decide⟩

private theorem area7_23_from0 : ∀ j : Fin 4, 10128 ≤ area7 23 (0+j.val) := by decide +kernel

private theorem area7_23_from4 : ∀ j : Fin 4, 10128 ≤ area7 23 (4+j.val) := by decide +kernel

private theorem area7_23_from8 : ∀ j : Fin 4, 10128 ≤ area7 23 (8+j.val) := by decide +kernel

private theorem area7_23_from12 : ∀ j : Fin 4, 10128 ≤ area7 23 (12+j.val) := by decide +kernel

private theorem area7_23_from16 : ∀ j : Fin 4, 10128 ≤ area7 23 (16+j.val) := by decide +kernel

private theorem area7_23_from20 : ∀ j : Fin 4, 10128 ≤ area7 23 (20+j.val) := by decide +kernel

private theorem area7_23_from24 : ∀ j : Fin 4, 10128 ≤ area7 23 (24+j.val) := by decide +kernel

private theorem area7_23_from28 : ∀ j : Fin 4, 10128 ≤ area7 23 (28+j.val) := by decide +kernel

private theorem area7_23_from32 : ∀ j : Fin 4, 10128 ≤ area7 23 (32+j.val) := by decide +kernel

private theorem area7_23_from36 : ∀ j : Fin 4, 10128 ≤ area7 23 (36+j.val) := by decide +kernel

private theorem area7_23_from40 : ∀ j : Fin 4, 10128 ≤ area7 23 (40+j.val) := by decide +kernel

private theorem area7_23_from44 : ∀ j : Fin 4, 10128 ≤ area7 23 (44+j.val) := by decide +kernel

private theorem area7_23_from48 : ∀ j : Fin 4, 10128 ≤ area7 23 (48+j.val) := by decide +kernel

private theorem area7_23_from52 : ∀ j : Fin 4, 10128 ≤ area7 23 (52+j.val) := by decide +kernel

private theorem area7_23_from56 : ∀ j : Fin 4, 10128 ≤ area7 23 (56+j.val) := by decide +kernel

private theorem area7_23_from60 : ∀ j : Fin 4, 10128 ≤ area7 23 (60+j.val) := by decide +kernel

private theorem area7_23_from64 : ∀ j : Fin 4, 10128 ≤ area7 23 (64+j.val) := by decide +kernel

private theorem area7_23_from68 : ∀ j : Fin 4, 10128 ≤ area7 23 (68+j.val) := by decide +kernel

private theorem area7_23_from72 : ∀ j : Fin 4, 10128 ≤ area7 23 (72+j.val) := by decide +kernel

private theorem area7_23_from76 : ∀ j : Fin 4, 10128 ≤ area7 23 (76+j.val) := by decide +kernel

private theorem area7_23_from80 : ∀ j : Fin 4, 10128 ≤ area7 23 (80+j.val) := by decide +kernel

theorem phase7_23 : ∀ k : Fin 84, 10128 ≤ area7 23 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_23_from0 ⟨0, by decide⟩
  · exact area7_23_from0 ⟨1, by decide⟩
  · exact area7_23_from0 ⟨2, by decide⟩
  · exact area7_23_from0 ⟨3, by decide⟩
  · exact area7_23_from4 ⟨0, by decide⟩
  · exact area7_23_from4 ⟨1, by decide⟩
  · exact area7_23_from4 ⟨2, by decide⟩
  · exact area7_23_from4 ⟨3, by decide⟩
  · exact area7_23_from8 ⟨0, by decide⟩
  · exact area7_23_from8 ⟨1, by decide⟩
  · exact area7_23_from8 ⟨2, by decide⟩
  · exact area7_23_from8 ⟨3, by decide⟩
  · exact area7_23_from12 ⟨0, by decide⟩
  · exact area7_23_from12 ⟨1, by decide⟩
  · exact area7_23_from12 ⟨2, by decide⟩
  · exact area7_23_from12 ⟨3, by decide⟩
  · exact area7_23_from16 ⟨0, by decide⟩
  · exact area7_23_from16 ⟨1, by decide⟩
  · exact area7_23_from16 ⟨2, by decide⟩
  · exact area7_23_from16 ⟨3, by decide⟩
  · exact area7_23_from20 ⟨0, by decide⟩
  · exact area7_23_from20 ⟨1, by decide⟩
  · exact area7_23_from20 ⟨2, by decide⟩
  · exact area7_23_from20 ⟨3, by decide⟩
  · exact area7_23_from24 ⟨0, by decide⟩
  · exact area7_23_from24 ⟨1, by decide⟩
  · exact area7_23_from24 ⟨2, by decide⟩
  · exact area7_23_from24 ⟨3, by decide⟩
  · exact area7_23_from28 ⟨0, by decide⟩
  · exact area7_23_from28 ⟨1, by decide⟩
  · exact area7_23_from28 ⟨2, by decide⟩
  · exact area7_23_from28 ⟨3, by decide⟩
  · exact area7_23_from32 ⟨0, by decide⟩
  · exact area7_23_from32 ⟨1, by decide⟩
  · exact area7_23_from32 ⟨2, by decide⟩
  · exact area7_23_from32 ⟨3, by decide⟩
  · exact area7_23_from36 ⟨0, by decide⟩
  · exact area7_23_from36 ⟨1, by decide⟩
  · exact area7_23_from36 ⟨2, by decide⟩
  · exact area7_23_from36 ⟨3, by decide⟩
  · exact area7_23_from40 ⟨0, by decide⟩
  · exact area7_23_from40 ⟨1, by decide⟩
  · exact area7_23_from40 ⟨2, by decide⟩
  · exact area7_23_from40 ⟨3, by decide⟩
  · exact area7_23_from44 ⟨0, by decide⟩
  · exact area7_23_from44 ⟨1, by decide⟩
  · exact area7_23_from44 ⟨2, by decide⟩
  · exact area7_23_from44 ⟨3, by decide⟩
  · exact area7_23_from48 ⟨0, by decide⟩
  · exact area7_23_from48 ⟨1, by decide⟩
  · exact area7_23_from48 ⟨2, by decide⟩
  · exact area7_23_from48 ⟨3, by decide⟩
  · exact area7_23_from52 ⟨0, by decide⟩
  · exact area7_23_from52 ⟨1, by decide⟩
  · exact area7_23_from52 ⟨2, by decide⟩
  · exact area7_23_from52 ⟨3, by decide⟩
  · exact area7_23_from56 ⟨0, by decide⟩
  · exact area7_23_from56 ⟨1, by decide⟩
  · exact area7_23_from56 ⟨2, by decide⟩
  · exact area7_23_from56 ⟨3, by decide⟩
  · exact area7_23_from60 ⟨0, by decide⟩
  · exact area7_23_from60 ⟨1, by decide⟩
  · exact area7_23_from60 ⟨2, by decide⟩
  · exact area7_23_from60 ⟨3, by decide⟩
  · exact area7_23_from64 ⟨0, by decide⟩
  · exact area7_23_from64 ⟨1, by decide⟩
  · exact area7_23_from64 ⟨2, by decide⟩
  · exact area7_23_from64 ⟨3, by decide⟩
  · exact area7_23_from68 ⟨0, by decide⟩
  · exact area7_23_from68 ⟨1, by decide⟩
  · exact area7_23_from68 ⟨2, by decide⟩
  · exact area7_23_from68 ⟨3, by decide⟩
  · exact area7_23_from72 ⟨0, by decide⟩
  · exact area7_23_from72 ⟨1, by decide⟩
  · exact area7_23_from72 ⟨2, by decide⟩
  · exact area7_23_from72 ⟨3, by decide⟩
  · exact area7_23_from76 ⟨0, by decide⟩
  · exact area7_23_from76 ⟨1, by decide⟩
  · exact area7_23_from76 ⟨2, by decide⟩
  · exact area7_23_from76 ⟨3, by decide⟩
  · exact area7_23_from80 ⟨0, by decide⟩
  · exact area7_23_from80 ⟨1, by decide⟩
  · exact area7_23_from80 ⟨2, by decide⟩
  · exact area7_23_from80 ⟨3, by decide⟩

end EHP.Certificates.PairedFirstDerivative
