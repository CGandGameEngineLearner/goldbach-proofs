import Mathlib
import Conjectures.TriangleLogSaving.Gk05.CertChecker

namespace Gk05
open CertTree

private def c_m118_i0 : List (List CertTree) := []
private theorem th_m118_i0 : checkHp0Cert (-118) 0x1000000000000000000000000000000 hUAList 120 [] c_m118_i0 = true := rfl

theorem verify_hs_m118 : ∃ c, checkForSCert (-118) c = true := by
  refine ⟨[c_m118_i0], ?_⟩
  have hgxMask : Nat.land maskU (shiftMask maskUA (-(-118))) = 0x1000000000000000000000000000000 := rfl
  have hA : (Nat.land 0x1000000000000000000000000000000 maskA == 0) = false := rfl
  have hgx : bitsOfFast 0x1000000000000000000000000000000 = [120] := rfl
  simp only [checkForSCert, hgxMask, hA, Bool.false_eq_true, ↓reduceIte, hgx]
  refine checkForSCertLoop_cons th_m118_i0 ?_
  rfl

private def c_m109_i0 : List (List CertTree) := []
private theorem th_m109_i0 : checkHp0Cert (-109) 0x1000000000000000000000000000000 hUAList 120 [] c_m109_i0 = true := rfl

theorem verify_hs_m109 : ∃ c, checkForSCert (-109) c = true := by
  refine ⟨[c_m109_i0], ?_⟩
  have hgxMask : Nat.land maskU (shiftMask maskUA (-(-109))) = 0x1000000000000000000000000000000 := rfl
  have hA : (Nat.land 0x1000000000000000000000000000000 maskA == 0) = false := rfl
  have hgx : bitsOfFast 0x1000000000000000000000000000000 = [120] := rfl
  simp only [checkForSCert, hgxMask, hA, Bool.false_eq_true, ↓reduceIte, hgx]
  refine checkForSCertLoop_cons th_m109_i0 ?_
  rfl

theorem verify_hs_m50 : ∃ c, checkForSCert (-50) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_m47 : ∃ c, checkForSCert (-47) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_m44 : ∃ c, checkForSCert (-44) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_m41 : ∃ c, checkForSCert (-41) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_m38 : ∃ c, checkForSCert (-38) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_m35 : ∃ c, checkForSCert (-35) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_m32 : ∃ c, checkForSCert (-32) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_m29 : ∃ c, checkForSCert (-29) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_m26 : ∃ c, checkForSCert (-26) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_m23 : ∃ c, checkForSCert (-23) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_m20 : ∃ c, checkForSCert (-20) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_m17 : ∃ c, checkForSCert (-17) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_m14 : ∃ c, checkForSCert (-14) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_m11 : ∃ c, checkForSCert (-11) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p13 : ∃ c, checkForSCert (13) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p16 : ∃ c, checkForSCert (16) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p19 : ∃ c, checkForSCert (19) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p22 : ∃ c, checkForSCert (22) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p25 : ∃ c, checkForSCert (25) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p28 : ∃ c, checkForSCert (28) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p31 : ∃ c, checkForSCert (31) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p34 : ∃ c, checkForSCert (34) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p37 : ∃ c, checkForSCert (37) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p40 : ∃ c, checkForSCert (40) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p43 : ∃ c, checkForSCert (43) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p46 : ∃ c, checkForSCert (46) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p49 : ∃ c, checkForSCert (49) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p52 : ∃ c, checkForSCert (52) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p55 : ∃ c, checkForSCert (55) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p58 : ∃ c, checkForSCert (58) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p60 : ∃ c, checkForSCert (60) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p61 : ∃ c, checkForSCert (61) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p64 : ∃ c, checkForSCert (64) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p67 : ∃ c, checkForSCert (67) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p69 : ∃ c, checkForSCert (69) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p70 : ∃ c, checkForSCert (70) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p73 : ∃ c, checkForSCert (73) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p76 : ∃ c, checkForSCert (76) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p79 : ∃ c, checkForSCert (79) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p82 : ∃ c, checkForSCert (82) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p84 : ∃ c, checkForSCert (84) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p85 : ∃ c, checkForSCert (85) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p88 : ∃ c, checkForSCert (88) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p89 : ∃ c, checkForSCert (89) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p91 : ∃ c, checkForSCert (91) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p94 : ∃ c, checkForSCert (94) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p97 : ∃ c, checkForSCert (97) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p99 : ∃ c, checkForSCert (99) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_m5 : ∃ c, checkForSCert (-5) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_m2 : ∃ c, checkForSCert (-2) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p1 : ∃ c, checkForSCert (1) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p4 : ∃ c, checkForSCert (4) c = true :=
  ⟨[], by rfl⟩

theorem verify_hs_p7 : ∃ c, checkForSCert (7) c = true :=
  ⟨[], by rfl⟩

end Gk05
