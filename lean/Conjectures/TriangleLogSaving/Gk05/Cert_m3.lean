import Mathlib
import Conjectures.TriangleLogSaving.Gk05.CertChecker
import Conjectures.TriangleLogSaving.Gk05.Cert_m3_part0
import Conjectures.TriangleLogSaving.Gk05.Cert_m3_part1

namespace Gk05
open CertTree

theorem verify_hs_m3 : ∃ c, checkForSCert (-3) c = true := by
  refine ⟨[c_m3_i0,c_m3_i1,c_m3_i2,c_m3_i3,c_m3_i4,c_m3_i5,c_m3_i6,c_m3_i7,c_m3_i8,c_m3_i9,c_m3_i10,c_m3_i11,c_m3_i12,c_m3_i13,c_m3_i14,c_m3_i15,c_m3_i16,c_m3_i17,c_m3_i18,c_m3_i19,c_m3_i20,c_m3_i21], ?_⟩
  have hgxMask : Nat.land maskU (shiftMask maskUA (-(-3))) = 0x1804008801124001244840921024020 := rfl
  have hA : (Nat.land 0x1804008801124001244840921024020 maskA == 0) = false := rfl
  have hgx : bitsOfFast 0x1804008801124001244840921024020 = [5,14,17,24,29,32,35,42,47,50,54,57,60,74,77,80,84,95,99,110,119,120] := rfl
  simp only [checkForSCert, hgxMask, hA, Bool.false_eq_true, ↓reduceIte, hgx]
  refine checkForSCertLoop_cons th_m3_i0 ?_
  refine checkForSCertLoop_cons th_m3_i1 ?_
  refine checkForSCertLoop_cons th_m3_i2 ?_
  refine checkForSCertLoop_cons th_m3_i3 ?_
  refine checkForSCertLoop_cons th_m3_i4 ?_
  refine checkForSCertLoop_cons th_m3_i5 ?_
  refine checkForSCertLoop_cons th_m3_i6 ?_
  refine checkForSCertLoop_cons th_m3_i7 ?_
  refine checkForSCertLoop_cons th_m3_i8 ?_
  refine checkForSCertLoop_cons th_m3_i9 ?_
  refine checkForSCertLoop_cons th_m3_i10 ?_
  refine checkForSCertLoop_cons th_m3_i11 ?_
  refine checkForSCertLoop_cons th_m3_i12 ?_
  refine checkForSCertLoop_cons th_m3_i13 ?_
  refine checkForSCertLoop_cons th_m3_i14 ?_
  refine checkForSCertLoop_cons th_m3_i15 ?_
  refine checkForSCertLoop_cons th_m3_i16 ?_
  refine checkForSCertLoop_cons th_m3_i17 ?_
  refine checkForSCertLoop_cons th_m3_i18 ?_
  refine checkForSCertLoop_cons th_m3_i19 ?_
  refine checkForSCertLoop_cons th_m3_i20 ?_
  refine checkForSCertLoop_cons th_m3_i21 ?_
  rfl

end Gk05
