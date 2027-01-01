import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets
import Conjectures.TriangleLogSaving.Gk04.TreeCert09
import Conjectures.TriangleLogSaving.Gk04.TreeCert10
import Conjectures.TriangleLogSaving.Gk04.TreeCert11
import Conjectures.TriangleLogSaving.Gk04.TreeCert12
import Conjectures.TriangleLogSaving.Gk04.TreeCert13
import Conjectures.TriangleLogSaving.Gk04.TreeCert14
import Conjectures.TriangleLogSaving.Gk04.TreeCert15
import Conjectures.TriangleLogSaving.Gk04.TreeCert16
import Conjectures.TriangleLogSaving.Gk04.TreeCert18
import Conjectures.TriangleLogSaving.Gk04.TreeCert19
import Conjectures.TriangleLogSaving.Gk04.TreeCert20
import Conjectures.TriangleLogSaving.Gk04.TreeCert21
import Conjectures.TriangleLogSaving.Gk04.TreeCert22
import Conjectures.TriangleLogSaving.Gk04.TreeCert24
import Conjectures.TriangleLogSaving.Gk04.TreeCert25
import Conjectures.TriangleLogSaving.Gk04.TreeCert26
import Conjectures.TriangleLogSaving.Gk04.TreeCert27
import Conjectures.TriangleLogSaving.Gk04.TreeCert31
import Conjectures.TriangleLogSaving.Gk04.TreeCert32
import Conjectures.TriangleLogSaving.Gk04.TreeCert33
import Conjectures.TriangleLogSaving.Gk04.TreeCert37
import Conjectures.TriangleLogSaving.Gk04.TreeCert38
import Conjectures.TriangleLogSaving.Gk04.TreeCert39
import Conjectures.TriangleLogSaving.Gk04.TreeCert40
import Conjectures.TriangleLogSaving.Gk04.TreeCert41
import Conjectures.TriangleLogSaving.Gk04.TreeCert42

namespace Gk04
open CertTree

def treeCert_m30 : List (List (List CertTree)) := [hp0Cert_m30_32,hp0Cert_m30_35,hp0Cert_m30_44,hp0Cert_m30_47,hp0Cert_m30_51,hp0Cert_m30_59,hp0Cert_m30_60,hp0Cert_m30_65,hp0Cert_m30_74,hp0Cert_m30_77,hp0Cert_m30_80,hp0Cert_m30_81,hp0Cert_m30_84,hp0Cert_m30_87,hp0Cert_m30_95,hp0Cert_m30_96,hp0Cert_m30_102,hp0Cert_m30_107,hp0Cert_m30_110,hp0Cert_m30_116,hp0Cert_m30_117]

theorem checkTree_m30 : checkForSCert (-30) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) treeCert_m30 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-30 : Int))) = 0x304841809324021808900900000000 := by rfl
  have hA : (Nat.land 0x304841809324021808900900000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x304841809324021808900900000000 = [32,35,44,47,51,59,60,65,74,77,80,81,84,87,95,96,102,107,110,116,117] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m30
  refine checkForSCertLoop_cons checkHp0_m30_32 ?_
  refine checkForSCertLoop_cons checkHp0_m30_35 ?_
  refine checkForSCertLoop_cons checkHp0_m30_44 ?_
  refine checkForSCertLoop_cons checkHp0_m30_47 ?_
  refine checkForSCertLoop_cons checkHp0_m30_51 ?_
  refine checkForSCertLoop_cons checkHp0_m30_59 ?_
  refine checkForSCertLoop_cons checkHp0_m30_60 ?_
  refine checkForSCertLoop_cons checkHp0_m30_65 ?_
  refine checkForSCertLoop_cons checkHp0_m30_74 ?_
  refine checkForSCertLoop_cons checkHp0_m30_77 ?_
  refine checkForSCertLoop_cons checkHp0_m30_80 ?_
  refine checkForSCertLoop_cons checkHp0_m30_81 ?_
  refine checkForSCertLoop_cons checkHp0_m30_84 ?_
  refine checkForSCertLoop_cons checkHp0_m30_87 ?_
  refine checkForSCertLoop_cons checkHp0_m30_95 ?_
  refine checkForSCertLoop_cons checkHp0_m30_96 ?_
  refine checkForSCertLoop_cons checkHp0_m30_102 ?_
  refine checkForSCertLoop_cons checkHp0_m30_107 ?_
  refine checkForSCertLoop_cons checkHp0_m30_110 ?_
  refine checkForSCertLoop_cons checkHp0_m30_116 ?_
  refine checkForSCertLoop_cons checkHp0_m30_117 ?_
  rfl

def treeCert_m25 : List (List (List CertTree)) := [hp0Cert_m25_30,hp0Cert_m25_39,hp0Cert_m25_42,hp0Cert_m25_51,hp0Cert_m25_54,hp0Cert_m25_57,hp0Cert_m25_60,hp0Cert_m25_72,hp0Cert_m25_84,hp0Cert_m25_96,hp0Cert_m25_99,hp0Cert_m25_102,hp0Cert_m25_105,hp0Cert_m25_117,hp0Cert_m25_120]

theorem checkTree_m25 : checkForSCert (-25) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) treeCert_m25 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-25 : Int))) = 0x1200249001001001248048040000000 := by rfl
  have hA : (Nat.land 0x1200249001001001248048040000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1200249001001001248048040000000 = [30,39,42,51,54,57,60,72,84,96,99,102,105,117,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m25
  refine checkForSCertLoop_cons checkHp0_m25_30 ?_
  refine checkForSCertLoop_cons checkHp0_m25_39 ?_
  refine checkForSCertLoop_cons checkHp0_m25_42 ?_
  refine checkForSCertLoop_cons checkHp0_m25_51 ?_
  refine checkForSCertLoop_cons checkHp0_m25_54 ?_
  refine checkForSCertLoop_cons checkHp0_m25_57 ?_
  refine checkForSCertLoop_cons checkHp0_m25_60 ?_
  refine checkForSCertLoop_cons checkHp0_m25_72 ?_
  refine checkForSCertLoop_cons checkHp0_m25_84 ?_
  refine checkForSCertLoop_cons checkHp0_m25_96 ?_
  refine checkForSCertLoop_cons checkHp0_m25_99 ?_
  refine checkForSCertLoop_cons checkHp0_m25_102 ?_
  refine checkForSCertLoop_cons checkHp0_m25_105 ?_
  refine checkForSCertLoop_cons checkHp0_m25_117 ?_
  refine checkForSCertLoop_cons checkHp0_m25_120 ?_
  rfl

def treeCert_m21 : List (List (List CertTree)) := [hp0Cert_m21_26,hp0Cert_m21_32,hp0Cert_m21_35,hp0Cert_m21_42,hp0Cert_m21_47,hp0Cert_m21_50,hp0Cert_m21_51,hp0Cert_m21_60,hp0Cert_m21_65,hp0Cert_m21_71,hp0Cert_m21_72,hp0Cert_m21_80,hp0Cert_m21_86,hp0Cert_m21_87,hp0Cert_m21_92,hp0Cert_m21_95,hp0Cert_m21_102,hp0Cert_m21_107,hp0Cert_m21_116,hp0Cert_m21_117]

theorem checkTree_m21 : checkForSCert (-21) (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) treeCert_m21 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-21 : Int))) = 0x30084090c10182100c840904000000 := by rfl
  have hA : (Nat.land 0x30084090c10182100c840904000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x30084090c10182100c840904000000 = [26,32,35,42,47,50,51,60,65,71,72,80,86,87,92,95,102,107,116,117] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m21
  refine checkForSCertLoop_cons checkHp0_m21_26 ?_
  refine checkForSCertLoop_cons checkHp0_m21_32 ?_
  refine checkForSCertLoop_cons checkHp0_m21_35 ?_
  refine checkForSCertLoop_cons checkHp0_m21_42 ?_
  refine checkForSCertLoop_cons checkHp0_m21_47 ?_
  refine checkForSCertLoop_cons checkHp0_m21_50 ?_
  refine checkForSCertLoop_cons checkHp0_m21_51 ?_
  refine checkForSCertLoop_cons checkHp0_m21_60 ?_
  refine checkForSCertLoop_cons checkHp0_m21_65 ?_
  refine checkForSCertLoop_cons checkHp0_m21_71 ?_
  refine checkForSCertLoop_cons checkHp0_m21_72 ?_
  refine checkForSCertLoop_cons checkHp0_m21_80 ?_
  refine checkForSCertLoop_cons checkHp0_m21_86 ?_
  refine checkForSCertLoop_cons checkHp0_m21_87 ?_
  refine checkForSCertLoop_cons checkHp0_m21_92 ?_
  refine checkForSCertLoop_cons checkHp0_m21_95 ?_
  refine checkForSCertLoop_cons checkHp0_m21_102 ?_
  refine checkForSCertLoop_cons checkHp0_m21_107 ?_
  refine checkForSCertLoop_cons checkHp0_m21_116 ?_
  refine checkForSCertLoop_cons checkHp0_m21_117 ?_
  rfl

def treeCert_m15 : List (List (List CertTree)) := [hp0Cert_m15_17,hp0Cert_m15_26,hp0Cert_m15_29,hp0Cert_m15_32,hp0Cert_m15_44,hp0Cert_m15_47,hp0Cert_m15_50,hp0Cert_m15_54,hp0Cert_m15_59,hp0Cert_m15_65,hp0Cert_m15_66,hp0Cert_m15_72,hp0Cert_m15_74,hp0Cert_m15_80,hp0Cert_m15_81,hp0Cert_m15_86,hp0Cert_m15_87,hp0Cert_m15_92,hp0Cert_m15_95,hp0Cert_m15_96,hp0Cert_m15_102,hp0Cert_m15_107,hp0Cert_m15_110,hp0Cert_m15_120]

theorem checkTree_m15 : checkForSCert (-15) (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) treeCert_m15 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-15 : Int))) = 0x100484190c305060844900124020000 := by rfl
  have hA : (Nat.land 0x100484190c305060844900124020000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x100484190c305060844900124020000 = [17,26,29,32,44,47,50,54,59,65,66,72,74,80,81,86,87,92,95,96,102,107,110,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m15
  refine checkForSCertLoop_cons checkHp0_m15_17 ?_
  refine checkForSCertLoop_cons checkHp0_m15_26 ?_
  refine checkForSCertLoop_cons checkHp0_m15_29 ?_
  refine checkForSCertLoop_cons checkHp0_m15_32 ?_
  refine checkForSCertLoop_cons checkHp0_m15_44 ?_
  refine checkForSCertLoop_cons checkHp0_m15_47 ?_
  refine checkForSCertLoop_cons checkHp0_m15_50 ?_
  refine checkForSCertLoop_cons checkHp0_m15_54 ?_
  refine checkForSCertLoop_cons checkHp0_m15_59 ?_
  refine checkForSCertLoop_cons checkHp0_m15_65 ?_
  refine checkForSCertLoop_cons checkHp0_m15_66 ?_
  refine checkForSCertLoop_cons checkHp0_m15_72 ?_
  refine checkForSCertLoop_cons checkHp0_m15_74 ?_
  refine checkForSCertLoop_cons checkHp0_m15_80 ?_
  refine checkForSCertLoop_cons checkHp0_m15_81 ?_
  refine checkForSCertLoop_cons checkHp0_m15_86 ?_
  refine checkForSCertLoop_cons checkHp0_m15_87 ?_
  refine checkForSCertLoop_cons checkHp0_m15_92 ?_
  refine checkForSCertLoop_cons checkHp0_m15_95 ?_
  refine checkForSCertLoop_cons checkHp0_m15_96 ?_
  refine checkForSCertLoop_cons checkHp0_m15_102 ?_
  refine checkForSCertLoop_cons checkHp0_m15_107 ?_
  refine checkForSCertLoop_cons checkHp0_m15_110 ?_
  refine checkForSCertLoop_cons checkHp0_m15_120 ?_
  rfl

def treeCert_m10 : List (List (List CertTree)) := [hp0Cert_m10_15,hp0Cert_m10_21,hp0Cert_m10_24,hp0Cert_m10_39,hp0Cert_m10_42,hp0Cert_m10_54,hp0Cert_m10_57,hp0Cert_m10_60,hp0Cert_m10_81,hp0Cert_m10_84,hp0Cert_m10_87,hp0Cert_m10_96,hp0Cert_m10_102,hp0Cert_m10_105,hp0Cert_m10_117,hp0Cert_m10_120]

theorem checkTree_m10 : checkForSCert (-10) (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) treeCert_m10 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-10 : Int))) = 0x1200241009200001240048001208000 := by rfl
  have hA : (Nat.land 0x1200241009200001240048001208000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1200241009200001240048001208000 = [15,21,24,39,42,54,57,60,81,84,87,96,102,105,117,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m10
  refine checkForSCertLoop_cons checkHp0_m10_15 ?_
  refine checkForSCertLoop_cons checkHp0_m10_21 ?_
  refine checkForSCertLoop_cons checkHp0_m10_24 ?_
  refine checkForSCertLoop_cons checkHp0_m10_39 ?_
  refine checkForSCertLoop_cons checkHp0_m10_42 ?_
  refine checkForSCertLoop_cons checkHp0_m10_54 ?_
  refine checkForSCertLoop_cons checkHp0_m10_57 ?_
  refine checkForSCertLoop_cons checkHp0_m10_60 ?_
  refine checkForSCertLoop_cons checkHp0_m10_81 ?_
  refine checkForSCertLoop_cons checkHp0_m10_84 ?_
  refine checkForSCertLoop_cons checkHp0_m10_87 ?_
  refine checkForSCertLoop_cons checkHp0_m10_96 ?_
  refine checkForSCertLoop_cons checkHp0_m10_102 ?_
  refine checkForSCertLoop_cons checkHp0_m10_105 ?_
  refine checkForSCertLoop_cons checkHp0_m10_117 ?_
  refine checkForSCertLoop_cons checkHp0_m10_120 ?_
  rfl

def treeCert_m7 : List (List (List CertTree)) := [hp0Cert_m7_9,hp0Cert_m7_21,hp0Cert_m7_24,hp0Cert_m7_39,hp0Cert_m7_42,hp0Cert_m7_51,hp0Cert_m7_54,hp0Cert_m7_57,hp0Cert_m7_66,hp0Cert_m7_72,hp0Cert_m7_81,hp0Cert_m7_84,hp0Cert_m7_87,hp0Cert_m7_99,hp0Cert_m7_102,hp0Cert_m7_117]

theorem checkTree_m7 : checkForSCert (-7) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) treeCert_m7 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-7 : Int))) = 0x200048009201040248048001200200 := by rfl
  have hA : (Nat.land 0x200048009201040248048001200200 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x200048009201040248048001200200 = [9,21,24,39,42,51,54,57,66,72,81,84,87,99,102,117] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m7
  refine checkForSCertLoop_cons checkHp0_m7_9 ?_
  refine checkForSCertLoop_cons checkHp0_m7_21 ?_
  refine checkForSCertLoop_cons checkHp0_m7_24 ?_
  refine checkForSCertLoop_cons checkHp0_m7_39 ?_
  refine checkForSCertLoop_cons checkHp0_m7_42 ?_
  refine checkForSCertLoop_cons checkHp0_m7_51 ?_
  refine checkForSCertLoop_cons checkHp0_m7_54 ?_
  refine checkForSCertLoop_cons checkHp0_m7_57 ?_
  refine checkForSCertLoop_cons checkHp0_m7_66 ?_
  refine checkForSCertLoop_cons checkHp0_m7_72 ?_
  refine checkForSCertLoop_cons checkHp0_m7_81 ?_
  refine checkForSCertLoop_cons checkHp0_m7_84 ?_
  refine checkForSCertLoop_cons checkHp0_m7_87 ?_
  refine checkForSCertLoop_cons checkHp0_m7_99 ?_
  refine checkForSCertLoop_cons checkHp0_m7_102 ?_
  refine checkForSCertLoop_cons checkHp0_m7_117 ?_
  rfl

def treeCert_m3 : List (List (List CertTree)) := [hp0Cert_m3_5,hp0Cert_m3_14,hp0Cert_m3_17,hp0Cert_m3_24,hp0Cert_m3_29,hp0Cert_m3_32,hp0Cert_m3_35,hp0Cert_m3_42,hp0Cert_m3_47,hp0Cert_m3_50,hp0Cert_m3_54,hp0Cert_m3_57,hp0Cert_m3_60,hp0Cert_m3_74,hp0Cert_m3_77,hp0Cert_m3_80,hp0Cert_m3_84,hp0Cert_m3_95,hp0Cert_m3_99,hp0Cert_m3_110,hp0Cert_m3_119,hp0Cert_m3_120]

theorem checkTree_m3 : checkForSCert (-3) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) treeCert_m3 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-3 : Int))) = 0x1804008801124001244840921024020 := by rfl
  have hA : (Nat.land 0x1804008801124001244840921024020 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1804008801124001244840921024020 = [5,14,17,24,29,32,35,42,47,50,54,57,60,74,77,80,84,95,99,110,119,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m3
  refine checkForSCertLoop_cons checkHp0_m3_5 ?_
  refine checkForSCertLoop_cons checkHp0_m3_14 ?_
  refine checkForSCertLoop_cons checkHp0_m3_17 ?_
  refine checkForSCertLoop_cons checkHp0_m3_24 ?_
  refine checkForSCertLoop_cons checkHp0_m3_29 ?_
  refine checkForSCertLoop_cons checkHp0_m3_32 ?_
  refine checkForSCertLoop_cons checkHp0_m3_35 ?_
  refine checkForSCertLoop_cons checkHp0_m3_42 ?_
  refine checkForSCertLoop_cons checkHp0_m3_47 ?_
  refine checkForSCertLoop_cons checkHp0_m3_50 ?_
  refine checkForSCertLoop_cons checkHp0_m3_54 ?_
  refine checkForSCertLoop_cons checkHp0_m3_57 ?_
  refine checkForSCertLoop_cons checkHp0_m3_60 ?_
  refine checkForSCertLoop_cons checkHp0_m3_74 ?_
  refine checkForSCertLoop_cons checkHp0_m3_77 ?_
  refine checkForSCertLoop_cons checkHp0_m3_80 ?_
  refine checkForSCertLoop_cons checkHp0_m3_84 ?_
  refine checkForSCertLoop_cons checkHp0_m3_95 ?_
  refine checkForSCertLoop_cons checkHp0_m3_99 ?_
  refine checkForSCertLoop_cons checkHp0_m3_110 ?_
  refine checkForSCertLoop_cons checkHp0_m3_119 ?_
  refine checkForSCertLoop_cons checkHp0_m3_120 ?_
  rfl

def treeCert_p5 : List (List (List CertTree)) := [hp0Cert_p5_0,hp0Cert_p5_9,hp0Cert_p5_21,hp0Cert_p5_24,hp0Cert_p5_30,hp0Cert_p5_39,hp0Cert_p5_42,hp0Cert_p5_54,hp0Cert_p5_60,hp0Cert_p5_66,hp0Cert_p5_72,hp0Cert_p5_81,hp0Cert_p5_87,hp0Cert_p5_102,hp0Cert_p5_105]

theorem checkTree_p5 : checkForSCert (5) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) treeCert_p5 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(5 : Int))) = 0x240008201041040048041200201 := by rfl
  have hA : (Nat.land 0x240008201041040048041200201 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x240008201041040048041200201 = [0,9,21,24,30,39,42,54,60,66,72,81,87,102,105] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p5
  refine checkForSCertLoop_cons checkHp0_p5_0 ?_
  refine checkForSCertLoop_cons checkHp0_p5_9 ?_
  refine checkForSCertLoop_cons checkHp0_p5_21 ?_
  refine checkForSCertLoop_cons checkHp0_p5_24 ?_
  refine checkForSCertLoop_cons checkHp0_p5_30 ?_
  refine checkForSCertLoop_cons checkHp0_p5_39 ?_
  refine checkForSCertLoop_cons checkHp0_p5_42 ?_
  refine checkForSCertLoop_cons checkHp0_p5_54 ?_
  refine checkForSCertLoop_cons checkHp0_p5_60 ?_
  refine checkForSCertLoop_cons checkHp0_p5_66 ?_
  refine checkForSCertLoop_cons checkHp0_p5_72 ?_
  refine checkForSCertLoop_cons checkHp0_p5_81 ?_
  refine checkForSCertLoop_cons checkHp0_p5_87 ?_
  refine checkForSCertLoop_cons checkHp0_p5_102 ?_
  refine checkForSCertLoop_cons checkHp0_p5_105 ?_
  rfl

def treeCert_p15 : List (List (List CertTree)) := [hp0Cert_p15_2,hp0Cert_p15_11,hp0Cert_p15_14,hp0Cert_p15_15,hp0Cert_p15_17,hp0Cert_p15_24,hp0Cert_p15_29,hp0Cert_p15_32,hp0Cert_p15_35,hp0Cert_p15_39,hp0Cert_p15_42,hp0Cert_p15_44,hp0Cert_p15_50,hp0Cert_p15_51,hp0Cert_p15_57,hp0Cert_p15_59,hp0Cert_p15_65,hp0Cert_p15_66,hp0Cert_p15_71,hp0Cert_p15_72,hp0Cert_p15_77,hp0Cert_p15_80,hp0Cert_p15_81,hp0Cert_p15_92,hp0Cert_p15_95,hp0Cert_p15_102]

theorem checkTree_p15 : checkForSCert (15) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) treeCert_p15 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(15 : Int))) = 0x40900321860a0c14892102c804 := by rfl
  have hA : (Nat.land 0x40900321860a0c14892102c804 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x40900321860a0c14892102c804 = [2,11,14,15,17,24,29,32,35,39,42,44,50,51,57,59,65,66,71,72,77,80,81,92,95,102] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p15
  refine checkForSCertLoop_cons checkHp0_p15_2 ?_
  refine checkForSCertLoop_cons checkHp0_p15_11 ?_
  refine checkForSCertLoop_cons checkHp0_p15_14 ?_
  refine checkForSCertLoop_cons checkHp0_p15_15 ?_
  refine checkForSCertLoop_cons checkHp0_p15_17 ?_
  refine checkForSCertLoop_cons checkHp0_p15_24 ?_
  refine checkForSCertLoop_cons checkHp0_p15_29 ?_
  refine checkForSCertLoop_cons checkHp0_p15_32 ?_
  refine checkForSCertLoop_cons checkHp0_p15_35 ?_
  refine checkForSCertLoop_cons checkHp0_p15_39 ?_
  refine checkForSCertLoop_cons checkHp0_p15_42 ?_
  refine checkForSCertLoop_cons checkHp0_p15_44 ?_
  refine checkForSCertLoop_cons checkHp0_p15_50 ?_
  refine checkForSCertLoop_cons checkHp0_p15_51 ?_
  refine checkForSCertLoop_cons checkHp0_p15_57 ?_
  refine checkForSCertLoop_cons checkHp0_p15_59 ?_
  refine checkForSCertLoop_cons checkHp0_p15_65 ?_
  refine checkForSCertLoop_cons checkHp0_p15_66 ?_
  refine checkForSCertLoop_cons checkHp0_p15_71 ?_
  refine checkForSCertLoop_cons checkHp0_p15_72 ?_
  refine checkForSCertLoop_cons checkHp0_p15_77 ?_
  refine checkForSCertLoop_cons checkHp0_p15_80 ?_
  refine checkForSCertLoop_cons checkHp0_p15_81 ?_
  refine checkForSCertLoop_cons checkHp0_p15_92 ?_
  refine checkForSCertLoop_cons checkHp0_p15_95 ?_
  refine checkForSCertLoop_cons checkHp0_p15_102 ?_
  rfl

def treeCert_p30 : List (List (List CertTree)) := [hp0Cert_p30_0,hp0Cert_p30_2,hp0Cert_p30_5,hp0Cert_p30_9,hp0Cert_p30_14,hp0Cert_p30_17,hp0Cert_p30_21,hp0Cert_p30_24,hp0Cert_p30_29,hp0Cert_p30_35,hp0Cert_p30_42,hp0Cert_p30_44,hp0Cert_p30_47,hp0Cert_p30_50,hp0Cert_p30_51,hp0Cert_p30_57,hp0Cert_p30_65,hp0Cert_p30_66,hp0Cert_p30_77,hp0Cert_p30_80,hp0Cert_p30_86,hp0Cert_p30_87]

theorem checkTree_p30 : checkForSCert (30) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) treeCert_p30 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(30 : Int))) = 0xc12006020c940821224225 := by rfl
  have hA : (Nat.land 0xc12006020c940821224225 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0xc12006020c940821224225 = [0,2,5,9,14,17,21,24,29,35,42,44,47,50,51,57,65,66,77,80,86,87] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p30
  refine checkForSCertLoop_cons checkHp0_p30_0 ?_
  refine checkForSCertLoop_cons checkHp0_p30_2 ?_
  refine checkForSCertLoop_cons checkHp0_p30_5 ?_
  refine checkForSCertLoop_cons checkHp0_p30_9 ?_
  refine checkForSCertLoop_cons checkHp0_p30_14 ?_
  refine checkForSCertLoop_cons checkHp0_p30_17 ?_
  refine checkForSCertLoop_cons checkHp0_p30_21 ?_
  refine checkForSCertLoop_cons checkHp0_p30_24 ?_
  refine checkForSCertLoop_cons checkHp0_p30_29 ?_
  refine checkForSCertLoop_cons checkHp0_p30_35 ?_
  refine checkForSCertLoop_cons checkHp0_p30_42 ?_
  refine checkForSCertLoop_cons checkHp0_p30_44 ?_
  refine checkForSCertLoop_cons checkHp0_p30_47 ?_
  refine checkForSCertLoop_cons checkHp0_p30_50 ?_
  refine checkForSCertLoop_cons checkHp0_p30_51 ?_
  refine checkForSCertLoop_cons checkHp0_p30_57 ?_
  refine checkForSCertLoop_cons checkHp0_p30_65 ?_
  refine checkForSCertLoop_cons checkHp0_p30_66 ?_
  refine checkForSCertLoop_cons checkHp0_p30_77 ?_
  refine checkForSCertLoop_cons checkHp0_p30_80 ?_
  refine checkForSCertLoop_cons checkHp0_p30_86 ?_
  refine checkForSCertLoop_cons checkHp0_p30_87 ?_
  rfl

def treeCert_p35 : List (List (List CertTree)) := [hp0Cert_p35_0,hp0Cert_p35_9,hp0Cert_p35_15,hp0Cert_p35_24,hp0Cert_p35_30,hp0Cert_p35_39,hp0Cert_p35_42,hp0Cert_p35_51,hp0Cert_p35_57,hp0Cert_p35_60,hp0Cert_p35_72,hp0Cert_p35_81,hp0Cert_p35_84]

theorem checkTree_p35 : checkForSCert (35) (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) treeCert_p35 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(35 : Int))) = 0x1201001208048041008201 := by rfl
  have hA : (Nat.land 0x1201001208048041008201 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1201001208048041008201 = [0,9,15,24,30,39,42,51,57,60,72,81,84] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p35
  refine checkForSCertLoop_cons checkHp0_p35_0 ?_
  refine checkForSCertLoop_cons checkHp0_p35_9 ?_
  refine checkForSCertLoop_cons checkHp0_p35_15 ?_
  refine checkForSCertLoop_cons checkHp0_p35_24 ?_
  refine checkForSCertLoop_cons checkHp0_p35_30 ?_
  refine checkForSCertLoop_cons checkHp0_p35_39 ?_
  refine checkForSCertLoop_cons checkHp0_p35_42 ?_
  refine checkForSCertLoop_cons checkHp0_p35_51 ?_
  refine checkForSCertLoop_cons checkHp0_p35_57 ?_
  refine checkForSCertLoop_cons checkHp0_p35_60 ?_
  refine checkForSCertLoop_cons checkHp0_p35_72 ?_
  refine checkForSCertLoop_cons checkHp0_p35_81 ?_
  refine checkForSCertLoop_cons checkHp0_p35_84 ?_
  rfl

end Gk04
