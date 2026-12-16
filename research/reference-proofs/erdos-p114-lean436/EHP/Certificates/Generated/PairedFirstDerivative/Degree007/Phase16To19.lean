module

public import EHP.Certificates.Generated.PairedFirstDerivative.Degree007.Phase12To15

@[expose] public section
namespace EHP.Certificates.PairedFirstDerivative

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

private theorem area7_16_from0 : ∀ j : Fin 4, 10128 ≤ area7 16 (0+j.val) := by decide +kernel

private theorem area7_16_from4 : ∀ j : Fin 4, 10128 ≤ area7 16 (4+j.val) := by decide +kernel

private theorem area7_16_from8 : ∀ j : Fin 4, 10128 ≤ area7 16 (8+j.val) := by decide +kernel

private theorem area7_16_from12 : ∀ j : Fin 4, 10128 ≤ area7 16 (12+j.val) := by decide +kernel

private theorem area7_16_from16 : ∀ j : Fin 4, 10128 ≤ area7 16 (16+j.val) := by decide +kernel

private theorem area7_16_from20 : ∀ j : Fin 4, 10128 ≤ area7 16 (20+j.val) := by decide +kernel

private theorem area7_16_from24 : ∀ j : Fin 4, 10128 ≤ area7 16 (24+j.val) := by decide +kernel

private theorem area7_16_from28 : ∀ j : Fin 4, 10128 ≤ area7 16 (28+j.val) := by decide +kernel

private theorem area7_16_from32 : ∀ j : Fin 4, 10128 ≤ area7 16 (32+j.val) := by decide +kernel

private theorem area7_16_from36 : ∀ j : Fin 4, 10128 ≤ area7 16 (36+j.val) := by decide +kernel

private theorem area7_16_from40 : ∀ j : Fin 4, 10128 ≤ area7 16 (40+j.val) := by decide +kernel

private theorem area7_16_from44 : ∀ j : Fin 4, 10128 ≤ area7 16 (44+j.val) := by decide +kernel

private theorem area7_16_from48 : ∀ j : Fin 4, 10128 ≤ area7 16 (48+j.val) := by decide +kernel

private theorem area7_16_from52 : ∀ j : Fin 4, 10128 ≤ area7 16 (52+j.val) := by decide +kernel

private theorem area7_16_from56 : ∀ j : Fin 4, 10128 ≤ area7 16 (56+j.val) := by decide +kernel

private theorem area7_16_from60 : ∀ j : Fin 4, 10128 ≤ area7 16 (60+j.val) := by decide +kernel

private theorem area7_16_from64 : ∀ j : Fin 4, 10128 ≤ area7 16 (64+j.val) := by decide +kernel

private theorem area7_16_from68 : ∀ j : Fin 4, 10128 ≤ area7 16 (68+j.val) := by decide +kernel

private theorem area7_16_from72 : ∀ j : Fin 4, 10128 ≤ area7 16 (72+j.val) := by decide +kernel

private theorem area7_16_from76 : ∀ j : Fin 4, 10128 ≤ area7 16 (76+j.val) := by decide +kernel

private theorem area7_16_from80 : ∀ j : Fin 4, 10128 ≤ area7 16 (80+j.val) := by decide +kernel

theorem phase7_16 : ∀ k : Fin 84, 10128 ≤ area7 16 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_16_from0 ⟨0, by decide⟩
  · exact area7_16_from0 ⟨1, by decide⟩
  · exact area7_16_from0 ⟨2, by decide⟩
  · exact area7_16_from0 ⟨3, by decide⟩
  · exact area7_16_from4 ⟨0, by decide⟩
  · exact area7_16_from4 ⟨1, by decide⟩
  · exact area7_16_from4 ⟨2, by decide⟩
  · exact area7_16_from4 ⟨3, by decide⟩
  · exact area7_16_from8 ⟨0, by decide⟩
  · exact area7_16_from8 ⟨1, by decide⟩
  · exact area7_16_from8 ⟨2, by decide⟩
  · exact area7_16_from8 ⟨3, by decide⟩
  · exact area7_16_from12 ⟨0, by decide⟩
  · exact area7_16_from12 ⟨1, by decide⟩
  · exact area7_16_from12 ⟨2, by decide⟩
  · exact area7_16_from12 ⟨3, by decide⟩
  · exact area7_16_from16 ⟨0, by decide⟩
  · exact area7_16_from16 ⟨1, by decide⟩
  · exact area7_16_from16 ⟨2, by decide⟩
  · exact area7_16_from16 ⟨3, by decide⟩
  · exact area7_16_from20 ⟨0, by decide⟩
  · exact area7_16_from20 ⟨1, by decide⟩
  · exact area7_16_from20 ⟨2, by decide⟩
  · exact area7_16_from20 ⟨3, by decide⟩
  · exact area7_16_from24 ⟨0, by decide⟩
  · exact area7_16_from24 ⟨1, by decide⟩
  · exact area7_16_from24 ⟨2, by decide⟩
  · exact area7_16_from24 ⟨3, by decide⟩
  · exact area7_16_from28 ⟨0, by decide⟩
  · exact area7_16_from28 ⟨1, by decide⟩
  · exact area7_16_from28 ⟨2, by decide⟩
  · exact area7_16_from28 ⟨3, by decide⟩
  · exact area7_16_from32 ⟨0, by decide⟩
  · exact area7_16_from32 ⟨1, by decide⟩
  · exact area7_16_from32 ⟨2, by decide⟩
  · exact area7_16_from32 ⟨3, by decide⟩
  · exact area7_16_from36 ⟨0, by decide⟩
  · exact area7_16_from36 ⟨1, by decide⟩
  · exact area7_16_from36 ⟨2, by decide⟩
  · exact area7_16_from36 ⟨3, by decide⟩
  · exact area7_16_from40 ⟨0, by decide⟩
  · exact area7_16_from40 ⟨1, by decide⟩
  · exact area7_16_from40 ⟨2, by decide⟩
  · exact area7_16_from40 ⟨3, by decide⟩
  · exact area7_16_from44 ⟨0, by decide⟩
  · exact area7_16_from44 ⟨1, by decide⟩
  · exact area7_16_from44 ⟨2, by decide⟩
  · exact area7_16_from44 ⟨3, by decide⟩
  · exact area7_16_from48 ⟨0, by decide⟩
  · exact area7_16_from48 ⟨1, by decide⟩
  · exact area7_16_from48 ⟨2, by decide⟩
  · exact area7_16_from48 ⟨3, by decide⟩
  · exact area7_16_from52 ⟨0, by decide⟩
  · exact area7_16_from52 ⟨1, by decide⟩
  · exact area7_16_from52 ⟨2, by decide⟩
  · exact area7_16_from52 ⟨3, by decide⟩
  · exact area7_16_from56 ⟨0, by decide⟩
  · exact area7_16_from56 ⟨1, by decide⟩
  · exact area7_16_from56 ⟨2, by decide⟩
  · exact area7_16_from56 ⟨3, by decide⟩
  · exact area7_16_from60 ⟨0, by decide⟩
  · exact area7_16_from60 ⟨1, by decide⟩
  · exact area7_16_from60 ⟨2, by decide⟩
  · exact area7_16_from60 ⟨3, by decide⟩
  · exact area7_16_from64 ⟨0, by decide⟩
  · exact area7_16_from64 ⟨1, by decide⟩
  · exact area7_16_from64 ⟨2, by decide⟩
  · exact area7_16_from64 ⟨3, by decide⟩
  · exact area7_16_from68 ⟨0, by decide⟩
  · exact area7_16_from68 ⟨1, by decide⟩
  · exact area7_16_from68 ⟨2, by decide⟩
  · exact area7_16_from68 ⟨3, by decide⟩
  · exact area7_16_from72 ⟨0, by decide⟩
  · exact area7_16_from72 ⟨1, by decide⟩
  · exact area7_16_from72 ⟨2, by decide⟩
  · exact area7_16_from72 ⟨3, by decide⟩
  · exact area7_16_from76 ⟨0, by decide⟩
  · exact area7_16_from76 ⟨1, by decide⟩
  · exact area7_16_from76 ⟨2, by decide⟩
  · exact area7_16_from76 ⟨3, by decide⟩
  · exact area7_16_from80 ⟨0, by decide⟩
  · exact area7_16_from80 ⟨1, by decide⟩
  · exact area7_16_from80 ⟨2, by decide⟩
  · exact area7_16_from80 ⟨3, by decide⟩

private theorem area7_17_from0 : ∀ j : Fin 4, 10128 ≤ area7 17 (0+j.val) := by decide +kernel

private theorem area7_17_from4 : ∀ j : Fin 4, 10128 ≤ area7 17 (4+j.val) := by decide +kernel

private theorem area7_17_from8 : ∀ j : Fin 4, 10128 ≤ area7 17 (8+j.val) := by decide +kernel

private theorem area7_17_from12 : ∀ j : Fin 4, 10128 ≤ area7 17 (12+j.val) := by decide +kernel

private theorem area7_17_from16 : ∀ j : Fin 4, 10128 ≤ area7 17 (16+j.val) := by decide +kernel

private theorem area7_17_from20 : ∀ j : Fin 4, 10128 ≤ area7 17 (20+j.val) := by decide +kernel

private theorem area7_17_from24 : ∀ j : Fin 4, 10128 ≤ area7 17 (24+j.val) := by decide +kernel

private theorem area7_17_from28 : ∀ j : Fin 4, 10128 ≤ area7 17 (28+j.val) := by decide +kernel

private theorem area7_17_from32 : ∀ j : Fin 4, 10128 ≤ area7 17 (32+j.val) := by decide +kernel

private theorem area7_17_from36 : ∀ j : Fin 4, 10128 ≤ area7 17 (36+j.val) := by decide +kernel

private theorem area7_17_from40 : ∀ j : Fin 4, 10128 ≤ area7 17 (40+j.val) := by decide +kernel

private theorem area7_17_from44 : ∀ j : Fin 4, 10128 ≤ area7 17 (44+j.val) := by decide +kernel

private theorem area7_17_from48 : ∀ j : Fin 4, 10128 ≤ area7 17 (48+j.val) := by decide +kernel

private theorem area7_17_from52 : ∀ j : Fin 4, 10128 ≤ area7 17 (52+j.val) := by decide +kernel

private theorem area7_17_from56 : ∀ j : Fin 4, 10128 ≤ area7 17 (56+j.val) := by decide +kernel

private theorem area7_17_from60 : ∀ j : Fin 4, 10128 ≤ area7 17 (60+j.val) := by decide +kernel

private theorem area7_17_from64 : ∀ j : Fin 4, 10128 ≤ area7 17 (64+j.val) := by decide +kernel

private theorem area7_17_from68 : ∀ j : Fin 4, 10128 ≤ area7 17 (68+j.val) := by decide +kernel

private theorem area7_17_from72 : ∀ j : Fin 4, 10128 ≤ area7 17 (72+j.val) := by decide +kernel

private theorem area7_17_from76 : ∀ j : Fin 4, 10128 ≤ area7 17 (76+j.val) := by decide +kernel

private theorem area7_17_from80 : ∀ j : Fin 4, 10128 ≤ area7 17 (80+j.val) := by decide +kernel

theorem phase7_17 : ∀ k : Fin 84, 10128 ≤ area7 17 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_17_from0 ⟨0, by decide⟩
  · exact area7_17_from0 ⟨1, by decide⟩
  · exact area7_17_from0 ⟨2, by decide⟩
  · exact area7_17_from0 ⟨3, by decide⟩
  · exact area7_17_from4 ⟨0, by decide⟩
  · exact area7_17_from4 ⟨1, by decide⟩
  · exact area7_17_from4 ⟨2, by decide⟩
  · exact area7_17_from4 ⟨3, by decide⟩
  · exact area7_17_from8 ⟨0, by decide⟩
  · exact area7_17_from8 ⟨1, by decide⟩
  · exact area7_17_from8 ⟨2, by decide⟩
  · exact area7_17_from8 ⟨3, by decide⟩
  · exact area7_17_from12 ⟨0, by decide⟩
  · exact area7_17_from12 ⟨1, by decide⟩
  · exact area7_17_from12 ⟨2, by decide⟩
  · exact area7_17_from12 ⟨3, by decide⟩
  · exact area7_17_from16 ⟨0, by decide⟩
  · exact area7_17_from16 ⟨1, by decide⟩
  · exact area7_17_from16 ⟨2, by decide⟩
  · exact area7_17_from16 ⟨3, by decide⟩
  · exact area7_17_from20 ⟨0, by decide⟩
  · exact area7_17_from20 ⟨1, by decide⟩
  · exact area7_17_from20 ⟨2, by decide⟩
  · exact area7_17_from20 ⟨3, by decide⟩
  · exact area7_17_from24 ⟨0, by decide⟩
  · exact area7_17_from24 ⟨1, by decide⟩
  · exact area7_17_from24 ⟨2, by decide⟩
  · exact area7_17_from24 ⟨3, by decide⟩
  · exact area7_17_from28 ⟨0, by decide⟩
  · exact area7_17_from28 ⟨1, by decide⟩
  · exact area7_17_from28 ⟨2, by decide⟩
  · exact area7_17_from28 ⟨3, by decide⟩
  · exact area7_17_from32 ⟨0, by decide⟩
  · exact area7_17_from32 ⟨1, by decide⟩
  · exact area7_17_from32 ⟨2, by decide⟩
  · exact area7_17_from32 ⟨3, by decide⟩
  · exact area7_17_from36 ⟨0, by decide⟩
  · exact area7_17_from36 ⟨1, by decide⟩
  · exact area7_17_from36 ⟨2, by decide⟩
  · exact area7_17_from36 ⟨3, by decide⟩
  · exact area7_17_from40 ⟨0, by decide⟩
  · exact area7_17_from40 ⟨1, by decide⟩
  · exact area7_17_from40 ⟨2, by decide⟩
  · exact area7_17_from40 ⟨3, by decide⟩
  · exact area7_17_from44 ⟨0, by decide⟩
  · exact area7_17_from44 ⟨1, by decide⟩
  · exact area7_17_from44 ⟨2, by decide⟩
  · exact area7_17_from44 ⟨3, by decide⟩
  · exact area7_17_from48 ⟨0, by decide⟩
  · exact area7_17_from48 ⟨1, by decide⟩
  · exact area7_17_from48 ⟨2, by decide⟩
  · exact area7_17_from48 ⟨3, by decide⟩
  · exact area7_17_from52 ⟨0, by decide⟩
  · exact area7_17_from52 ⟨1, by decide⟩
  · exact area7_17_from52 ⟨2, by decide⟩
  · exact area7_17_from52 ⟨3, by decide⟩
  · exact area7_17_from56 ⟨0, by decide⟩
  · exact area7_17_from56 ⟨1, by decide⟩
  · exact area7_17_from56 ⟨2, by decide⟩
  · exact area7_17_from56 ⟨3, by decide⟩
  · exact area7_17_from60 ⟨0, by decide⟩
  · exact area7_17_from60 ⟨1, by decide⟩
  · exact area7_17_from60 ⟨2, by decide⟩
  · exact area7_17_from60 ⟨3, by decide⟩
  · exact area7_17_from64 ⟨0, by decide⟩
  · exact area7_17_from64 ⟨1, by decide⟩
  · exact area7_17_from64 ⟨2, by decide⟩
  · exact area7_17_from64 ⟨3, by decide⟩
  · exact area7_17_from68 ⟨0, by decide⟩
  · exact area7_17_from68 ⟨1, by decide⟩
  · exact area7_17_from68 ⟨2, by decide⟩
  · exact area7_17_from68 ⟨3, by decide⟩
  · exact area7_17_from72 ⟨0, by decide⟩
  · exact area7_17_from72 ⟨1, by decide⟩
  · exact area7_17_from72 ⟨2, by decide⟩
  · exact area7_17_from72 ⟨3, by decide⟩
  · exact area7_17_from76 ⟨0, by decide⟩
  · exact area7_17_from76 ⟨1, by decide⟩
  · exact area7_17_from76 ⟨2, by decide⟩
  · exact area7_17_from76 ⟨3, by decide⟩
  · exact area7_17_from80 ⟨0, by decide⟩
  · exact area7_17_from80 ⟨1, by decide⟩
  · exact area7_17_from80 ⟨2, by decide⟩
  · exact area7_17_from80 ⟨3, by decide⟩

private theorem area7_18_from0 : ∀ j : Fin 4, 10128 ≤ area7 18 (0+j.val) := by decide +kernel

private theorem area7_18_from4 : ∀ j : Fin 4, 10128 ≤ area7 18 (4+j.val) := by decide +kernel

private theorem area7_18_from8 : ∀ j : Fin 4, 10128 ≤ area7 18 (8+j.val) := by decide +kernel

private theorem area7_18_from12 : ∀ j : Fin 4, 10128 ≤ area7 18 (12+j.val) := by decide +kernel

private theorem area7_18_from16 : ∀ j : Fin 4, 10128 ≤ area7 18 (16+j.val) := by decide +kernel

private theorem area7_18_from20 : ∀ j : Fin 4, 10128 ≤ area7 18 (20+j.val) := by decide +kernel

private theorem area7_18_from24 : ∀ j : Fin 4, 10128 ≤ area7 18 (24+j.val) := by decide +kernel

private theorem area7_18_from28 : ∀ j : Fin 4, 10128 ≤ area7 18 (28+j.val) := by decide +kernel

private theorem area7_18_from32 : ∀ j : Fin 4, 10128 ≤ area7 18 (32+j.val) := by decide +kernel

private theorem area7_18_from36 : ∀ j : Fin 4, 10128 ≤ area7 18 (36+j.val) := by decide +kernel

private theorem area7_18_from40 : ∀ j : Fin 4, 10128 ≤ area7 18 (40+j.val) := by decide +kernel

private theorem area7_18_from44 : ∀ j : Fin 4, 10128 ≤ area7 18 (44+j.val) := by decide +kernel

private theorem area7_18_from48 : ∀ j : Fin 4, 10128 ≤ area7 18 (48+j.val) := by decide +kernel

private theorem area7_18_from52 : ∀ j : Fin 4, 10128 ≤ area7 18 (52+j.val) := by decide +kernel

private theorem area7_18_from56 : ∀ j : Fin 4, 10128 ≤ area7 18 (56+j.val) := by decide +kernel

private theorem area7_18_from60 : ∀ j : Fin 4, 10128 ≤ area7 18 (60+j.val) := by decide +kernel

private theorem area7_18_from64 : ∀ j : Fin 4, 10128 ≤ area7 18 (64+j.val) := by decide +kernel

private theorem area7_18_from68 : ∀ j : Fin 4, 10128 ≤ area7 18 (68+j.val) := by decide +kernel

private theorem area7_18_from72 : ∀ j : Fin 4, 10128 ≤ area7 18 (72+j.val) := by decide +kernel

private theorem area7_18_from76 : ∀ j : Fin 4, 10128 ≤ area7 18 (76+j.val) := by decide +kernel

private theorem area7_18_from80 : ∀ j : Fin 4, 10128 ≤ area7 18 (80+j.val) := by decide +kernel

theorem phase7_18 : ∀ k : Fin 84, 10128 ≤ area7 18 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_18_from0 ⟨0, by decide⟩
  · exact area7_18_from0 ⟨1, by decide⟩
  · exact area7_18_from0 ⟨2, by decide⟩
  · exact area7_18_from0 ⟨3, by decide⟩
  · exact area7_18_from4 ⟨0, by decide⟩
  · exact area7_18_from4 ⟨1, by decide⟩
  · exact area7_18_from4 ⟨2, by decide⟩
  · exact area7_18_from4 ⟨3, by decide⟩
  · exact area7_18_from8 ⟨0, by decide⟩
  · exact area7_18_from8 ⟨1, by decide⟩
  · exact area7_18_from8 ⟨2, by decide⟩
  · exact area7_18_from8 ⟨3, by decide⟩
  · exact area7_18_from12 ⟨0, by decide⟩
  · exact area7_18_from12 ⟨1, by decide⟩
  · exact area7_18_from12 ⟨2, by decide⟩
  · exact area7_18_from12 ⟨3, by decide⟩
  · exact area7_18_from16 ⟨0, by decide⟩
  · exact area7_18_from16 ⟨1, by decide⟩
  · exact area7_18_from16 ⟨2, by decide⟩
  · exact area7_18_from16 ⟨3, by decide⟩
  · exact area7_18_from20 ⟨0, by decide⟩
  · exact area7_18_from20 ⟨1, by decide⟩
  · exact area7_18_from20 ⟨2, by decide⟩
  · exact area7_18_from20 ⟨3, by decide⟩
  · exact area7_18_from24 ⟨0, by decide⟩
  · exact area7_18_from24 ⟨1, by decide⟩
  · exact area7_18_from24 ⟨2, by decide⟩
  · exact area7_18_from24 ⟨3, by decide⟩
  · exact area7_18_from28 ⟨0, by decide⟩
  · exact area7_18_from28 ⟨1, by decide⟩
  · exact area7_18_from28 ⟨2, by decide⟩
  · exact area7_18_from28 ⟨3, by decide⟩
  · exact area7_18_from32 ⟨0, by decide⟩
  · exact area7_18_from32 ⟨1, by decide⟩
  · exact area7_18_from32 ⟨2, by decide⟩
  · exact area7_18_from32 ⟨3, by decide⟩
  · exact area7_18_from36 ⟨0, by decide⟩
  · exact area7_18_from36 ⟨1, by decide⟩
  · exact area7_18_from36 ⟨2, by decide⟩
  · exact area7_18_from36 ⟨3, by decide⟩
  · exact area7_18_from40 ⟨0, by decide⟩
  · exact area7_18_from40 ⟨1, by decide⟩
  · exact area7_18_from40 ⟨2, by decide⟩
  · exact area7_18_from40 ⟨3, by decide⟩
  · exact area7_18_from44 ⟨0, by decide⟩
  · exact area7_18_from44 ⟨1, by decide⟩
  · exact area7_18_from44 ⟨2, by decide⟩
  · exact area7_18_from44 ⟨3, by decide⟩
  · exact area7_18_from48 ⟨0, by decide⟩
  · exact area7_18_from48 ⟨1, by decide⟩
  · exact area7_18_from48 ⟨2, by decide⟩
  · exact area7_18_from48 ⟨3, by decide⟩
  · exact area7_18_from52 ⟨0, by decide⟩
  · exact area7_18_from52 ⟨1, by decide⟩
  · exact area7_18_from52 ⟨2, by decide⟩
  · exact area7_18_from52 ⟨3, by decide⟩
  · exact area7_18_from56 ⟨0, by decide⟩
  · exact area7_18_from56 ⟨1, by decide⟩
  · exact area7_18_from56 ⟨2, by decide⟩
  · exact area7_18_from56 ⟨3, by decide⟩
  · exact area7_18_from60 ⟨0, by decide⟩
  · exact area7_18_from60 ⟨1, by decide⟩
  · exact area7_18_from60 ⟨2, by decide⟩
  · exact area7_18_from60 ⟨3, by decide⟩
  · exact area7_18_from64 ⟨0, by decide⟩
  · exact area7_18_from64 ⟨1, by decide⟩
  · exact area7_18_from64 ⟨2, by decide⟩
  · exact area7_18_from64 ⟨3, by decide⟩
  · exact area7_18_from68 ⟨0, by decide⟩
  · exact area7_18_from68 ⟨1, by decide⟩
  · exact area7_18_from68 ⟨2, by decide⟩
  · exact area7_18_from68 ⟨3, by decide⟩
  · exact area7_18_from72 ⟨0, by decide⟩
  · exact area7_18_from72 ⟨1, by decide⟩
  · exact area7_18_from72 ⟨2, by decide⟩
  · exact area7_18_from72 ⟨3, by decide⟩
  · exact area7_18_from76 ⟨0, by decide⟩
  · exact area7_18_from76 ⟨1, by decide⟩
  · exact area7_18_from76 ⟨2, by decide⟩
  · exact area7_18_from76 ⟨3, by decide⟩
  · exact area7_18_from80 ⟨0, by decide⟩
  · exact area7_18_from80 ⟨1, by decide⟩
  · exact area7_18_from80 ⟨2, by decide⟩
  · exact area7_18_from80 ⟨3, by decide⟩

private theorem area7_19_from0 : ∀ j : Fin 4, 10128 ≤ area7 19 (0+j.val) := by decide +kernel

private theorem area7_19_from4 : ∀ j : Fin 4, 10128 ≤ area7 19 (4+j.val) := by decide +kernel

private theorem area7_19_from8 : ∀ j : Fin 4, 10128 ≤ area7 19 (8+j.val) := by decide +kernel

private theorem area7_19_from12 : ∀ j : Fin 4, 10128 ≤ area7 19 (12+j.val) := by decide +kernel

private theorem area7_19_from16 : ∀ j : Fin 4, 10128 ≤ area7 19 (16+j.val) := by decide +kernel

private theorem area7_19_from20 : ∀ j : Fin 4, 10128 ≤ area7 19 (20+j.val) := by decide +kernel

private theorem area7_19_from24 : ∀ j : Fin 4, 10128 ≤ area7 19 (24+j.val) := by decide +kernel

private theorem area7_19_from28 : ∀ j : Fin 4, 10128 ≤ area7 19 (28+j.val) := by decide +kernel

private theorem area7_19_from32 : ∀ j : Fin 4, 10128 ≤ area7 19 (32+j.val) := by decide +kernel

private theorem area7_19_from36 : ∀ j : Fin 4, 10128 ≤ area7 19 (36+j.val) := by decide +kernel

private theorem area7_19_from40 : ∀ j : Fin 4, 10128 ≤ area7 19 (40+j.val) := by decide +kernel

private theorem area7_19_from44 : ∀ j : Fin 4, 10128 ≤ area7 19 (44+j.val) := by decide +kernel

private theorem area7_19_from48 : ∀ j : Fin 4, 10128 ≤ area7 19 (48+j.val) := by decide +kernel

private theorem area7_19_from52 : ∀ j : Fin 4, 10128 ≤ area7 19 (52+j.val) := by decide +kernel

private theorem area7_19_from56 : ∀ j : Fin 4, 10128 ≤ area7 19 (56+j.val) := by decide +kernel

private theorem area7_19_from60 : ∀ j : Fin 4, 10128 ≤ area7 19 (60+j.val) := by decide +kernel

private theorem area7_19_from64 : ∀ j : Fin 4, 10128 ≤ area7 19 (64+j.val) := by decide +kernel

private theorem area7_19_from68 : ∀ j : Fin 4, 10128 ≤ area7 19 (68+j.val) := by decide +kernel

private theorem area7_19_from72 : ∀ j : Fin 4, 10128 ≤ area7 19 (72+j.val) := by decide +kernel

private theorem area7_19_from76 : ∀ j : Fin 4, 10128 ≤ area7 19 (76+j.val) := by decide +kernel

private theorem area7_19_from80 : ∀ j : Fin 4, 10128 ≤ area7 19 (80+j.val) := by decide +kernel

theorem phase7_19 : ∀ k : Fin 84, 10128 ≤ area7 19 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_19_from0 ⟨0, by decide⟩
  · exact area7_19_from0 ⟨1, by decide⟩
  · exact area7_19_from0 ⟨2, by decide⟩
  · exact area7_19_from0 ⟨3, by decide⟩
  · exact area7_19_from4 ⟨0, by decide⟩
  · exact area7_19_from4 ⟨1, by decide⟩
  · exact area7_19_from4 ⟨2, by decide⟩
  · exact area7_19_from4 ⟨3, by decide⟩
  · exact area7_19_from8 ⟨0, by decide⟩
  · exact area7_19_from8 ⟨1, by decide⟩
  · exact area7_19_from8 ⟨2, by decide⟩
  · exact area7_19_from8 ⟨3, by decide⟩
  · exact area7_19_from12 ⟨0, by decide⟩
  · exact area7_19_from12 ⟨1, by decide⟩
  · exact area7_19_from12 ⟨2, by decide⟩
  · exact area7_19_from12 ⟨3, by decide⟩
  · exact area7_19_from16 ⟨0, by decide⟩
  · exact area7_19_from16 ⟨1, by decide⟩
  · exact area7_19_from16 ⟨2, by decide⟩
  · exact area7_19_from16 ⟨3, by decide⟩
  · exact area7_19_from20 ⟨0, by decide⟩
  · exact area7_19_from20 ⟨1, by decide⟩
  · exact area7_19_from20 ⟨2, by decide⟩
  · exact area7_19_from20 ⟨3, by decide⟩
  · exact area7_19_from24 ⟨0, by decide⟩
  · exact area7_19_from24 ⟨1, by decide⟩
  · exact area7_19_from24 ⟨2, by decide⟩
  · exact area7_19_from24 ⟨3, by decide⟩
  · exact area7_19_from28 ⟨0, by decide⟩
  · exact area7_19_from28 ⟨1, by decide⟩
  · exact area7_19_from28 ⟨2, by decide⟩
  · exact area7_19_from28 ⟨3, by decide⟩
  · exact area7_19_from32 ⟨0, by decide⟩
  · exact area7_19_from32 ⟨1, by decide⟩
  · exact area7_19_from32 ⟨2, by decide⟩
  · exact area7_19_from32 ⟨3, by decide⟩
  · exact area7_19_from36 ⟨0, by decide⟩
  · exact area7_19_from36 ⟨1, by decide⟩
  · exact area7_19_from36 ⟨2, by decide⟩
  · exact area7_19_from36 ⟨3, by decide⟩
  · exact area7_19_from40 ⟨0, by decide⟩
  · exact area7_19_from40 ⟨1, by decide⟩
  · exact area7_19_from40 ⟨2, by decide⟩
  · exact area7_19_from40 ⟨3, by decide⟩
  · exact area7_19_from44 ⟨0, by decide⟩
  · exact area7_19_from44 ⟨1, by decide⟩
  · exact area7_19_from44 ⟨2, by decide⟩
  · exact area7_19_from44 ⟨3, by decide⟩
  · exact area7_19_from48 ⟨0, by decide⟩
  · exact area7_19_from48 ⟨1, by decide⟩
  · exact area7_19_from48 ⟨2, by decide⟩
  · exact area7_19_from48 ⟨3, by decide⟩
  · exact area7_19_from52 ⟨0, by decide⟩
  · exact area7_19_from52 ⟨1, by decide⟩
  · exact area7_19_from52 ⟨2, by decide⟩
  · exact area7_19_from52 ⟨3, by decide⟩
  · exact area7_19_from56 ⟨0, by decide⟩
  · exact area7_19_from56 ⟨1, by decide⟩
  · exact area7_19_from56 ⟨2, by decide⟩
  · exact area7_19_from56 ⟨3, by decide⟩
  · exact area7_19_from60 ⟨0, by decide⟩
  · exact area7_19_from60 ⟨1, by decide⟩
  · exact area7_19_from60 ⟨2, by decide⟩
  · exact area7_19_from60 ⟨3, by decide⟩
  · exact area7_19_from64 ⟨0, by decide⟩
  · exact area7_19_from64 ⟨1, by decide⟩
  · exact area7_19_from64 ⟨2, by decide⟩
  · exact area7_19_from64 ⟨3, by decide⟩
  · exact area7_19_from68 ⟨0, by decide⟩
  · exact area7_19_from68 ⟨1, by decide⟩
  · exact area7_19_from68 ⟨2, by decide⟩
  · exact area7_19_from68 ⟨3, by decide⟩
  · exact area7_19_from72 ⟨0, by decide⟩
  · exact area7_19_from72 ⟨1, by decide⟩
  · exact area7_19_from72 ⟨2, by decide⟩
  · exact area7_19_from72 ⟨3, by decide⟩
  · exact area7_19_from76 ⟨0, by decide⟩
  · exact area7_19_from76 ⟨1, by decide⟩
  · exact area7_19_from76 ⟨2, by decide⟩
  · exact area7_19_from76 ⟨3, by decide⟩
  · exact area7_19_from80 ⟨0, by decide⟩
  · exact area7_19_from80 ⟨1, by decide⟩
  · exact area7_19_from80 ⟨2, by decide⟩
  · exact area7_19_from80 ⟨3, by decide⟩

end EHP.Certificates.PairedFirstDerivative
