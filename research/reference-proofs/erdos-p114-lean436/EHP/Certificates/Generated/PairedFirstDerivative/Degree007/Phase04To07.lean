module

public import EHP.Certificates.Generated.PairedFirstDerivative.Degree007.Phase00To03

@[expose] public section
namespace EHP.Certificates.PairedFirstDerivative

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

private theorem area7_4_from0 : ∀ j : Fin 4, 10128 ≤ area7 4 (0+j.val) := by decide +kernel

private theorem area7_4_from4 : ∀ j : Fin 4, 10128 ≤ area7 4 (4+j.val) := by decide +kernel

private theorem area7_4_from8 : ∀ j : Fin 4, 10128 ≤ area7 4 (8+j.val) := by decide +kernel

private theorem area7_4_from12 : ∀ j : Fin 4, 10128 ≤ area7 4 (12+j.val) := by decide +kernel

private theorem area7_4_from16 : ∀ j : Fin 4, 10128 ≤ area7 4 (16+j.val) := by decide +kernel

private theorem area7_4_from20 : ∀ j : Fin 4, 10128 ≤ area7 4 (20+j.val) := by decide +kernel

private theorem area7_4_from24 : ∀ j : Fin 4, 10128 ≤ area7 4 (24+j.val) := by decide +kernel

private theorem area7_4_from28 : ∀ j : Fin 4, 10128 ≤ area7 4 (28+j.val) := by decide +kernel

private theorem area7_4_from32 : ∀ j : Fin 4, 10128 ≤ area7 4 (32+j.val) := by decide +kernel

private theorem area7_4_from36 : ∀ j : Fin 4, 10128 ≤ area7 4 (36+j.val) := by decide +kernel

private theorem area7_4_from40 : ∀ j : Fin 4, 10128 ≤ area7 4 (40+j.val) := by decide +kernel

private theorem area7_4_from44 : ∀ j : Fin 4, 10128 ≤ area7 4 (44+j.val) := by decide +kernel

private theorem area7_4_from48 : ∀ j : Fin 4, 10128 ≤ area7 4 (48+j.val) := by decide +kernel

private theorem area7_4_from52 : ∀ j : Fin 4, 10128 ≤ area7 4 (52+j.val) := by decide +kernel

private theorem area7_4_from56 : ∀ j : Fin 4, 10128 ≤ area7 4 (56+j.val) := by decide +kernel

private theorem area7_4_from60 : ∀ j : Fin 4, 10128 ≤ area7 4 (60+j.val) := by decide +kernel

private theorem area7_4_from64 : ∀ j : Fin 4, 10128 ≤ area7 4 (64+j.val) := by decide +kernel

private theorem area7_4_from68 : ∀ j : Fin 4, 10128 ≤ area7 4 (68+j.val) := by decide +kernel

private theorem area7_4_from72 : ∀ j : Fin 4, 10128 ≤ area7 4 (72+j.val) := by decide +kernel

private theorem area7_4_from76 : ∀ j : Fin 4, 10128 ≤ area7 4 (76+j.val) := by decide +kernel

private theorem area7_4_from80 : ∀ j : Fin 4, 10128 ≤ area7 4 (80+j.val) := by decide +kernel

theorem phase7_4 : ∀ k : Fin 84, 10128 ≤ area7 4 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_4_from0 ⟨0, by decide⟩
  · exact area7_4_from0 ⟨1, by decide⟩
  · exact area7_4_from0 ⟨2, by decide⟩
  · exact area7_4_from0 ⟨3, by decide⟩
  · exact area7_4_from4 ⟨0, by decide⟩
  · exact area7_4_from4 ⟨1, by decide⟩
  · exact area7_4_from4 ⟨2, by decide⟩
  · exact area7_4_from4 ⟨3, by decide⟩
  · exact area7_4_from8 ⟨0, by decide⟩
  · exact area7_4_from8 ⟨1, by decide⟩
  · exact area7_4_from8 ⟨2, by decide⟩
  · exact area7_4_from8 ⟨3, by decide⟩
  · exact area7_4_from12 ⟨0, by decide⟩
  · exact area7_4_from12 ⟨1, by decide⟩
  · exact area7_4_from12 ⟨2, by decide⟩
  · exact area7_4_from12 ⟨3, by decide⟩
  · exact area7_4_from16 ⟨0, by decide⟩
  · exact area7_4_from16 ⟨1, by decide⟩
  · exact area7_4_from16 ⟨2, by decide⟩
  · exact area7_4_from16 ⟨3, by decide⟩
  · exact area7_4_from20 ⟨0, by decide⟩
  · exact area7_4_from20 ⟨1, by decide⟩
  · exact area7_4_from20 ⟨2, by decide⟩
  · exact area7_4_from20 ⟨3, by decide⟩
  · exact area7_4_from24 ⟨0, by decide⟩
  · exact area7_4_from24 ⟨1, by decide⟩
  · exact area7_4_from24 ⟨2, by decide⟩
  · exact area7_4_from24 ⟨3, by decide⟩
  · exact area7_4_from28 ⟨0, by decide⟩
  · exact area7_4_from28 ⟨1, by decide⟩
  · exact area7_4_from28 ⟨2, by decide⟩
  · exact area7_4_from28 ⟨3, by decide⟩
  · exact area7_4_from32 ⟨0, by decide⟩
  · exact area7_4_from32 ⟨1, by decide⟩
  · exact area7_4_from32 ⟨2, by decide⟩
  · exact area7_4_from32 ⟨3, by decide⟩
  · exact area7_4_from36 ⟨0, by decide⟩
  · exact area7_4_from36 ⟨1, by decide⟩
  · exact area7_4_from36 ⟨2, by decide⟩
  · exact area7_4_from36 ⟨3, by decide⟩
  · exact area7_4_from40 ⟨0, by decide⟩
  · exact area7_4_from40 ⟨1, by decide⟩
  · exact area7_4_from40 ⟨2, by decide⟩
  · exact area7_4_from40 ⟨3, by decide⟩
  · exact area7_4_from44 ⟨0, by decide⟩
  · exact area7_4_from44 ⟨1, by decide⟩
  · exact area7_4_from44 ⟨2, by decide⟩
  · exact area7_4_from44 ⟨3, by decide⟩
  · exact area7_4_from48 ⟨0, by decide⟩
  · exact area7_4_from48 ⟨1, by decide⟩
  · exact area7_4_from48 ⟨2, by decide⟩
  · exact area7_4_from48 ⟨3, by decide⟩
  · exact area7_4_from52 ⟨0, by decide⟩
  · exact area7_4_from52 ⟨1, by decide⟩
  · exact area7_4_from52 ⟨2, by decide⟩
  · exact area7_4_from52 ⟨3, by decide⟩
  · exact area7_4_from56 ⟨0, by decide⟩
  · exact area7_4_from56 ⟨1, by decide⟩
  · exact area7_4_from56 ⟨2, by decide⟩
  · exact area7_4_from56 ⟨3, by decide⟩
  · exact area7_4_from60 ⟨0, by decide⟩
  · exact area7_4_from60 ⟨1, by decide⟩
  · exact area7_4_from60 ⟨2, by decide⟩
  · exact area7_4_from60 ⟨3, by decide⟩
  · exact area7_4_from64 ⟨0, by decide⟩
  · exact area7_4_from64 ⟨1, by decide⟩
  · exact area7_4_from64 ⟨2, by decide⟩
  · exact area7_4_from64 ⟨3, by decide⟩
  · exact area7_4_from68 ⟨0, by decide⟩
  · exact area7_4_from68 ⟨1, by decide⟩
  · exact area7_4_from68 ⟨2, by decide⟩
  · exact area7_4_from68 ⟨3, by decide⟩
  · exact area7_4_from72 ⟨0, by decide⟩
  · exact area7_4_from72 ⟨1, by decide⟩
  · exact area7_4_from72 ⟨2, by decide⟩
  · exact area7_4_from72 ⟨3, by decide⟩
  · exact area7_4_from76 ⟨0, by decide⟩
  · exact area7_4_from76 ⟨1, by decide⟩
  · exact area7_4_from76 ⟨2, by decide⟩
  · exact area7_4_from76 ⟨3, by decide⟩
  · exact area7_4_from80 ⟨0, by decide⟩
  · exact area7_4_from80 ⟨1, by decide⟩
  · exact area7_4_from80 ⟨2, by decide⟩
  · exact area7_4_from80 ⟨3, by decide⟩

private theorem area7_5_from0 : ∀ j : Fin 4, 10128 ≤ area7 5 (0+j.val) := by decide +kernel

private theorem area7_5_from4 : ∀ j : Fin 4, 10128 ≤ area7 5 (4+j.val) := by decide +kernel

private theorem area7_5_from8 : ∀ j : Fin 4, 10128 ≤ area7 5 (8+j.val) := by decide +kernel

private theorem area7_5_from12 : ∀ j : Fin 4, 10128 ≤ area7 5 (12+j.val) := by decide +kernel

private theorem area7_5_from16 : ∀ j : Fin 4, 10128 ≤ area7 5 (16+j.val) := by decide +kernel

private theorem area7_5_from20 : ∀ j : Fin 4, 10128 ≤ area7 5 (20+j.val) := by decide +kernel

private theorem area7_5_from24 : ∀ j : Fin 4, 10128 ≤ area7 5 (24+j.val) := by decide +kernel

private theorem area7_5_from28 : ∀ j : Fin 4, 10128 ≤ area7 5 (28+j.val) := by decide +kernel

private theorem area7_5_from32 : ∀ j : Fin 4, 10128 ≤ area7 5 (32+j.val) := by decide +kernel

private theorem area7_5_from36 : ∀ j : Fin 4, 10128 ≤ area7 5 (36+j.val) := by decide +kernel

private theorem area7_5_from40 : ∀ j : Fin 4, 10128 ≤ area7 5 (40+j.val) := by decide +kernel

private theorem area7_5_from44 : ∀ j : Fin 4, 10128 ≤ area7 5 (44+j.val) := by decide +kernel

private theorem area7_5_from48 : ∀ j : Fin 4, 10128 ≤ area7 5 (48+j.val) := by decide +kernel

private theorem area7_5_from52 : ∀ j : Fin 4, 10128 ≤ area7 5 (52+j.val) := by decide +kernel

private theorem area7_5_from56 : ∀ j : Fin 4, 10128 ≤ area7 5 (56+j.val) := by decide +kernel

private theorem area7_5_from60 : ∀ j : Fin 4, 10128 ≤ area7 5 (60+j.val) := by decide +kernel

private theorem area7_5_from64 : ∀ j : Fin 4, 10128 ≤ area7 5 (64+j.val) := by decide +kernel

private theorem area7_5_from68 : ∀ j : Fin 4, 10128 ≤ area7 5 (68+j.val) := by decide +kernel

private theorem area7_5_from72 : ∀ j : Fin 4, 10128 ≤ area7 5 (72+j.val) := by decide +kernel

private theorem area7_5_from76 : ∀ j : Fin 4, 10128 ≤ area7 5 (76+j.val) := by decide +kernel

private theorem area7_5_from80 : ∀ j : Fin 4, 10128 ≤ area7 5 (80+j.val) := by decide +kernel

theorem phase7_5 : ∀ k : Fin 84, 10128 ≤ area7 5 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_5_from0 ⟨0, by decide⟩
  · exact area7_5_from0 ⟨1, by decide⟩
  · exact area7_5_from0 ⟨2, by decide⟩
  · exact area7_5_from0 ⟨3, by decide⟩
  · exact area7_5_from4 ⟨0, by decide⟩
  · exact area7_5_from4 ⟨1, by decide⟩
  · exact area7_5_from4 ⟨2, by decide⟩
  · exact area7_5_from4 ⟨3, by decide⟩
  · exact area7_5_from8 ⟨0, by decide⟩
  · exact area7_5_from8 ⟨1, by decide⟩
  · exact area7_5_from8 ⟨2, by decide⟩
  · exact area7_5_from8 ⟨3, by decide⟩
  · exact area7_5_from12 ⟨0, by decide⟩
  · exact area7_5_from12 ⟨1, by decide⟩
  · exact area7_5_from12 ⟨2, by decide⟩
  · exact area7_5_from12 ⟨3, by decide⟩
  · exact area7_5_from16 ⟨0, by decide⟩
  · exact area7_5_from16 ⟨1, by decide⟩
  · exact area7_5_from16 ⟨2, by decide⟩
  · exact area7_5_from16 ⟨3, by decide⟩
  · exact area7_5_from20 ⟨0, by decide⟩
  · exact area7_5_from20 ⟨1, by decide⟩
  · exact area7_5_from20 ⟨2, by decide⟩
  · exact area7_5_from20 ⟨3, by decide⟩
  · exact area7_5_from24 ⟨0, by decide⟩
  · exact area7_5_from24 ⟨1, by decide⟩
  · exact area7_5_from24 ⟨2, by decide⟩
  · exact area7_5_from24 ⟨3, by decide⟩
  · exact area7_5_from28 ⟨0, by decide⟩
  · exact area7_5_from28 ⟨1, by decide⟩
  · exact area7_5_from28 ⟨2, by decide⟩
  · exact area7_5_from28 ⟨3, by decide⟩
  · exact area7_5_from32 ⟨0, by decide⟩
  · exact area7_5_from32 ⟨1, by decide⟩
  · exact area7_5_from32 ⟨2, by decide⟩
  · exact area7_5_from32 ⟨3, by decide⟩
  · exact area7_5_from36 ⟨0, by decide⟩
  · exact area7_5_from36 ⟨1, by decide⟩
  · exact area7_5_from36 ⟨2, by decide⟩
  · exact area7_5_from36 ⟨3, by decide⟩
  · exact area7_5_from40 ⟨0, by decide⟩
  · exact area7_5_from40 ⟨1, by decide⟩
  · exact area7_5_from40 ⟨2, by decide⟩
  · exact area7_5_from40 ⟨3, by decide⟩
  · exact area7_5_from44 ⟨0, by decide⟩
  · exact area7_5_from44 ⟨1, by decide⟩
  · exact area7_5_from44 ⟨2, by decide⟩
  · exact area7_5_from44 ⟨3, by decide⟩
  · exact area7_5_from48 ⟨0, by decide⟩
  · exact area7_5_from48 ⟨1, by decide⟩
  · exact area7_5_from48 ⟨2, by decide⟩
  · exact area7_5_from48 ⟨3, by decide⟩
  · exact area7_5_from52 ⟨0, by decide⟩
  · exact area7_5_from52 ⟨1, by decide⟩
  · exact area7_5_from52 ⟨2, by decide⟩
  · exact area7_5_from52 ⟨3, by decide⟩
  · exact area7_5_from56 ⟨0, by decide⟩
  · exact area7_5_from56 ⟨1, by decide⟩
  · exact area7_5_from56 ⟨2, by decide⟩
  · exact area7_5_from56 ⟨3, by decide⟩
  · exact area7_5_from60 ⟨0, by decide⟩
  · exact area7_5_from60 ⟨1, by decide⟩
  · exact area7_5_from60 ⟨2, by decide⟩
  · exact area7_5_from60 ⟨3, by decide⟩
  · exact area7_5_from64 ⟨0, by decide⟩
  · exact area7_5_from64 ⟨1, by decide⟩
  · exact area7_5_from64 ⟨2, by decide⟩
  · exact area7_5_from64 ⟨3, by decide⟩
  · exact area7_5_from68 ⟨0, by decide⟩
  · exact area7_5_from68 ⟨1, by decide⟩
  · exact area7_5_from68 ⟨2, by decide⟩
  · exact area7_5_from68 ⟨3, by decide⟩
  · exact area7_5_from72 ⟨0, by decide⟩
  · exact area7_5_from72 ⟨1, by decide⟩
  · exact area7_5_from72 ⟨2, by decide⟩
  · exact area7_5_from72 ⟨3, by decide⟩
  · exact area7_5_from76 ⟨0, by decide⟩
  · exact area7_5_from76 ⟨1, by decide⟩
  · exact area7_5_from76 ⟨2, by decide⟩
  · exact area7_5_from76 ⟨3, by decide⟩
  · exact area7_5_from80 ⟨0, by decide⟩
  · exact area7_5_from80 ⟨1, by decide⟩
  · exact area7_5_from80 ⟨2, by decide⟩
  · exact area7_5_from80 ⟨3, by decide⟩

private theorem area7_6_from0 : ∀ j : Fin 4, 10128 ≤ area7 6 (0+j.val) := by decide +kernel

private theorem area7_6_from4 : ∀ j : Fin 4, 10128 ≤ area7 6 (4+j.val) := by decide +kernel

private theorem area7_6_from8 : ∀ j : Fin 4, 10128 ≤ area7 6 (8+j.val) := by decide +kernel

private theorem area7_6_from12 : ∀ j : Fin 4, 10128 ≤ area7 6 (12+j.val) := by decide +kernel

private theorem area7_6_from16 : ∀ j : Fin 4, 10128 ≤ area7 6 (16+j.val) := by decide +kernel

private theorem area7_6_from20 : ∀ j : Fin 4, 10128 ≤ area7 6 (20+j.val) := by decide +kernel

private theorem area7_6_from24 : ∀ j : Fin 4, 10128 ≤ area7 6 (24+j.val) := by decide +kernel

private theorem area7_6_from28 : ∀ j : Fin 4, 10128 ≤ area7 6 (28+j.val) := by decide +kernel

private theorem area7_6_from32 : ∀ j : Fin 4, 10128 ≤ area7 6 (32+j.val) := by decide +kernel

private theorem area7_6_from36 : ∀ j : Fin 4, 10128 ≤ area7 6 (36+j.val) := by decide +kernel

private theorem area7_6_from40 : ∀ j : Fin 4, 10128 ≤ area7 6 (40+j.val) := by decide +kernel

private theorem area7_6_from44 : ∀ j : Fin 4, 10128 ≤ area7 6 (44+j.val) := by decide +kernel

private theorem area7_6_from48 : ∀ j : Fin 4, 10128 ≤ area7 6 (48+j.val) := by decide +kernel

private theorem area7_6_from52 : ∀ j : Fin 4, 10128 ≤ area7 6 (52+j.val) := by decide +kernel

private theorem area7_6_from56 : ∀ j : Fin 4, 10128 ≤ area7 6 (56+j.val) := by decide +kernel

private theorem area7_6_from60 : ∀ j : Fin 4, 10128 ≤ area7 6 (60+j.val) := by decide +kernel

private theorem area7_6_from64 : ∀ j : Fin 4, 10128 ≤ area7 6 (64+j.val) := by decide +kernel

private theorem area7_6_from68 : ∀ j : Fin 4, 10128 ≤ area7 6 (68+j.val) := by decide +kernel

private theorem area7_6_from72 : ∀ j : Fin 4, 10128 ≤ area7 6 (72+j.val) := by decide +kernel

private theorem area7_6_from76 : ∀ j : Fin 4, 10128 ≤ area7 6 (76+j.val) := by decide +kernel

private theorem area7_6_from80 : ∀ j : Fin 4, 10128 ≤ area7 6 (80+j.val) := by decide +kernel

theorem phase7_6 : ∀ k : Fin 84, 10128 ≤ area7 6 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_6_from0 ⟨0, by decide⟩
  · exact area7_6_from0 ⟨1, by decide⟩
  · exact area7_6_from0 ⟨2, by decide⟩
  · exact area7_6_from0 ⟨3, by decide⟩
  · exact area7_6_from4 ⟨0, by decide⟩
  · exact area7_6_from4 ⟨1, by decide⟩
  · exact area7_6_from4 ⟨2, by decide⟩
  · exact area7_6_from4 ⟨3, by decide⟩
  · exact area7_6_from8 ⟨0, by decide⟩
  · exact area7_6_from8 ⟨1, by decide⟩
  · exact area7_6_from8 ⟨2, by decide⟩
  · exact area7_6_from8 ⟨3, by decide⟩
  · exact area7_6_from12 ⟨0, by decide⟩
  · exact area7_6_from12 ⟨1, by decide⟩
  · exact area7_6_from12 ⟨2, by decide⟩
  · exact area7_6_from12 ⟨3, by decide⟩
  · exact area7_6_from16 ⟨0, by decide⟩
  · exact area7_6_from16 ⟨1, by decide⟩
  · exact area7_6_from16 ⟨2, by decide⟩
  · exact area7_6_from16 ⟨3, by decide⟩
  · exact area7_6_from20 ⟨0, by decide⟩
  · exact area7_6_from20 ⟨1, by decide⟩
  · exact area7_6_from20 ⟨2, by decide⟩
  · exact area7_6_from20 ⟨3, by decide⟩
  · exact area7_6_from24 ⟨0, by decide⟩
  · exact area7_6_from24 ⟨1, by decide⟩
  · exact area7_6_from24 ⟨2, by decide⟩
  · exact area7_6_from24 ⟨3, by decide⟩
  · exact area7_6_from28 ⟨0, by decide⟩
  · exact area7_6_from28 ⟨1, by decide⟩
  · exact area7_6_from28 ⟨2, by decide⟩
  · exact area7_6_from28 ⟨3, by decide⟩
  · exact area7_6_from32 ⟨0, by decide⟩
  · exact area7_6_from32 ⟨1, by decide⟩
  · exact area7_6_from32 ⟨2, by decide⟩
  · exact area7_6_from32 ⟨3, by decide⟩
  · exact area7_6_from36 ⟨0, by decide⟩
  · exact area7_6_from36 ⟨1, by decide⟩
  · exact area7_6_from36 ⟨2, by decide⟩
  · exact area7_6_from36 ⟨3, by decide⟩
  · exact area7_6_from40 ⟨0, by decide⟩
  · exact area7_6_from40 ⟨1, by decide⟩
  · exact area7_6_from40 ⟨2, by decide⟩
  · exact area7_6_from40 ⟨3, by decide⟩
  · exact area7_6_from44 ⟨0, by decide⟩
  · exact area7_6_from44 ⟨1, by decide⟩
  · exact area7_6_from44 ⟨2, by decide⟩
  · exact area7_6_from44 ⟨3, by decide⟩
  · exact area7_6_from48 ⟨0, by decide⟩
  · exact area7_6_from48 ⟨1, by decide⟩
  · exact area7_6_from48 ⟨2, by decide⟩
  · exact area7_6_from48 ⟨3, by decide⟩
  · exact area7_6_from52 ⟨0, by decide⟩
  · exact area7_6_from52 ⟨1, by decide⟩
  · exact area7_6_from52 ⟨2, by decide⟩
  · exact area7_6_from52 ⟨3, by decide⟩
  · exact area7_6_from56 ⟨0, by decide⟩
  · exact area7_6_from56 ⟨1, by decide⟩
  · exact area7_6_from56 ⟨2, by decide⟩
  · exact area7_6_from56 ⟨3, by decide⟩
  · exact area7_6_from60 ⟨0, by decide⟩
  · exact area7_6_from60 ⟨1, by decide⟩
  · exact area7_6_from60 ⟨2, by decide⟩
  · exact area7_6_from60 ⟨3, by decide⟩
  · exact area7_6_from64 ⟨0, by decide⟩
  · exact area7_6_from64 ⟨1, by decide⟩
  · exact area7_6_from64 ⟨2, by decide⟩
  · exact area7_6_from64 ⟨3, by decide⟩
  · exact area7_6_from68 ⟨0, by decide⟩
  · exact area7_6_from68 ⟨1, by decide⟩
  · exact area7_6_from68 ⟨2, by decide⟩
  · exact area7_6_from68 ⟨3, by decide⟩
  · exact area7_6_from72 ⟨0, by decide⟩
  · exact area7_6_from72 ⟨1, by decide⟩
  · exact area7_6_from72 ⟨2, by decide⟩
  · exact area7_6_from72 ⟨3, by decide⟩
  · exact area7_6_from76 ⟨0, by decide⟩
  · exact area7_6_from76 ⟨1, by decide⟩
  · exact area7_6_from76 ⟨2, by decide⟩
  · exact area7_6_from76 ⟨3, by decide⟩
  · exact area7_6_from80 ⟨0, by decide⟩
  · exact area7_6_from80 ⟨1, by decide⟩
  · exact area7_6_from80 ⟨2, by decide⟩
  · exact area7_6_from80 ⟨3, by decide⟩

private theorem area7_7_from0 : ∀ j : Fin 4, 10128 ≤ area7 7 (0+j.val) := by decide +kernel

private theorem area7_7_from4 : ∀ j : Fin 4, 10128 ≤ area7 7 (4+j.val) := by decide +kernel

private theorem area7_7_from8 : ∀ j : Fin 4, 10128 ≤ area7 7 (8+j.val) := by decide +kernel

private theorem area7_7_from12 : ∀ j : Fin 4, 10128 ≤ area7 7 (12+j.val) := by decide +kernel

private theorem area7_7_from16 : ∀ j : Fin 4, 10128 ≤ area7 7 (16+j.val) := by decide +kernel

private theorem area7_7_from20 : ∀ j : Fin 4, 10128 ≤ area7 7 (20+j.val) := by decide +kernel

private theorem area7_7_from24 : ∀ j : Fin 4, 10128 ≤ area7 7 (24+j.val) := by decide +kernel

private theorem area7_7_from28 : ∀ j : Fin 4, 10128 ≤ area7 7 (28+j.val) := by decide +kernel

private theorem area7_7_from32 : ∀ j : Fin 4, 10128 ≤ area7 7 (32+j.val) := by decide +kernel

private theorem area7_7_from36 : ∀ j : Fin 4, 10128 ≤ area7 7 (36+j.val) := by decide +kernel

private theorem area7_7_from40 : ∀ j : Fin 4, 10128 ≤ area7 7 (40+j.val) := by decide +kernel

private theorem area7_7_from44 : ∀ j : Fin 4, 10128 ≤ area7 7 (44+j.val) := by decide +kernel

private theorem area7_7_from48 : ∀ j : Fin 4, 10128 ≤ area7 7 (48+j.val) := by decide +kernel

private theorem area7_7_from52 : ∀ j : Fin 4, 10128 ≤ area7 7 (52+j.val) := by decide +kernel

private theorem area7_7_from56 : ∀ j : Fin 4, 10128 ≤ area7 7 (56+j.val) := by decide +kernel

private theorem area7_7_from60 : ∀ j : Fin 4, 10128 ≤ area7 7 (60+j.val) := by decide +kernel

private theorem area7_7_from64 : ∀ j : Fin 4, 10128 ≤ area7 7 (64+j.val) := by decide +kernel

private theorem area7_7_from68 : ∀ j : Fin 4, 10128 ≤ area7 7 (68+j.val) := by decide +kernel

private theorem area7_7_from72 : ∀ j : Fin 4, 10128 ≤ area7 7 (72+j.val) := by decide +kernel

private theorem area7_7_from76 : ∀ j : Fin 4, 10128 ≤ area7 7 (76+j.val) := by decide +kernel

private theorem area7_7_from80 : ∀ j : Fin 4, 10128 ≤ area7 7 (80+j.val) := by decide +kernel

theorem phase7_7 : ∀ k : Fin 84, 10128 ≤ area7 7 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_7_from0 ⟨0, by decide⟩
  · exact area7_7_from0 ⟨1, by decide⟩
  · exact area7_7_from0 ⟨2, by decide⟩
  · exact area7_7_from0 ⟨3, by decide⟩
  · exact area7_7_from4 ⟨0, by decide⟩
  · exact area7_7_from4 ⟨1, by decide⟩
  · exact area7_7_from4 ⟨2, by decide⟩
  · exact area7_7_from4 ⟨3, by decide⟩
  · exact area7_7_from8 ⟨0, by decide⟩
  · exact area7_7_from8 ⟨1, by decide⟩
  · exact area7_7_from8 ⟨2, by decide⟩
  · exact area7_7_from8 ⟨3, by decide⟩
  · exact area7_7_from12 ⟨0, by decide⟩
  · exact area7_7_from12 ⟨1, by decide⟩
  · exact area7_7_from12 ⟨2, by decide⟩
  · exact area7_7_from12 ⟨3, by decide⟩
  · exact area7_7_from16 ⟨0, by decide⟩
  · exact area7_7_from16 ⟨1, by decide⟩
  · exact area7_7_from16 ⟨2, by decide⟩
  · exact area7_7_from16 ⟨3, by decide⟩
  · exact area7_7_from20 ⟨0, by decide⟩
  · exact area7_7_from20 ⟨1, by decide⟩
  · exact area7_7_from20 ⟨2, by decide⟩
  · exact area7_7_from20 ⟨3, by decide⟩
  · exact area7_7_from24 ⟨0, by decide⟩
  · exact area7_7_from24 ⟨1, by decide⟩
  · exact area7_7_from24 ⟨2, by decide⟩
  · exact area7_7_from24 ⟨3, by decide⟩
  · exact area7_7_from28 ⟨0, by decide⟩
  · exact area7_7_from28 ⟨1, by decide⟩
  · exact area7_7_from28 ⟨2, by decide⟩
  · exact area7_7_from28 ⟨3, by decide⟩
  · exact area7_7_from32 ⟨0, by decide⟩
  · exact area7_7_from32 ⟨1, by decide⟩
  · exact area7_7_from32 ⟨2, by decide⟩
  · exact area7_7_from32 ⟨3, by decide⟩
  · exact area7_7_from36 ⟨0, by decide⟩
  · exact area7_7_from36 ⟨1, by decide⟩
  · exact area7_7_from36 ⟨2, by decide⟩
  · exact area7_7_from36 ⟨3, by decide⟩
  · exact area7_7_from40 ⟨0, by decide⟩
  · exact area7_7_from40 ⟨1, by decide⟩
  · exact area7_7_from40 ⟨2, by decide⟩
  · exact area7_7_from40 ⟨3, by decide⟩
  · exact area7_7_from44 ⟨0, by decide⟩
  · exact area7_7_from44 ⟨1, by decide⟩
  · exact area7_7_from44 ⟨2, by decide⟩
  · exact area7_7_from44 ⟨3, by decide⟩
  · exact area7_7_from48 ⟨0, by decide⟩
  · exact area7_7_from48 ⟨1, by decide⟩
  · exact area7_7_from48 ⟨2, by decide⟩
  · exact area7_7_from48 ⟨3, by decide⟩
  · exact area7_7_from52 ⟨0, by decide⟩
  · exact area7_7_from52 ⟨1, by decide⟩
  · exact area7_7_from52 ⟨2, by decide⟩
  · exact area7_7_from52 ⟨3, by decide⟩
  · exact area7_7_from56 ⟨0, by decide⟩
  · exact area7_7_from56 ⟨1, by decide⟩
  · exact area7_7_from56 ⟨2, by decide⟩
  · exact area7_7_from56 ⟨3, by decide⟩
  · exact area7_7_from60 ⟨0, by decide⟩
  · exact area7_7_from60 ⟨1, by decide⟩
  · exact area7_7_from60 ⟨2, by decide⟩
  · exact area7_7_from60 ⟨3, by decide⟩
  · exact area7_7_from64 ⟨0, by decide⟩
  · exact area7_7_from64 ⟨1, by decide⟩
  · exact area7_7_from64 ⟨2, by decide⟩
  · exact area7_7_from64 ⟨3, by decide⟩
  · exact area7_7_from68 ⟨0, by decide⟩
  · exact area7_7_from68 ⟨1, by decide⟩
  · exact area7_7_from68 ⟨2, by decide⟩
  · exact area7_7_from68 ⟨3, by decide⟩
  · exact area7_7_from72 ⟨0, by decide⟩
  · exact area7_7_from72 ⟨1, by decide⟩
  · exact area7_7_from72 ⟨2, by decide⟩
  · exact area7_7_from72 ⟨3, by decide⟩
  · exact area7_7_from76 ⟨0, by decide⟩
  · exact area7_7_from76 ⟨1, by decide⟩
  · exact area7_7_from76 ⟨2, by decide⟩
  · exact area7_7_from76 ⟨3, by decide⟩
  · exact area7_7_from80 ⟨0, by decide⟩
  · exact area7_7_from80 ⟨1, by decide⟩
  · exact area7_7_from80 ⟨2, by decide⟩
  · exact area7_7_from80 ⟨3, by decide⟩

end EHP.Certificates.PairedFirstDerivative
