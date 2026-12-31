import Mathlib
import Conjectures.TriangleLogSaving.Gk05.CertChecker
import Conjectures.TriangleLogSaving.Gk05.Cert_m7_part0
import Conjectures.TriangleLogSaving.Gk05.Cert_m7_part1

namespace Gk05
open CertTree

theorem verify_hs_m7 : ∃ c, checkForSCert (-7) c = true := by
  refine ⟨[c_m7_i0,c_m7_i1,c_m7_i2,c_m7_i3,c_m7_i4,c_m7_i5,c_m7_i6,c_m7_i7,c_m7_i8,c_m7_i9,c_m7_i10,c_m7_i11,c_m7_i12,c_m7_i13,c_m7_i14,c_m7_i15], ?_⟩
  have hgxMask : Nat.land maskU (shiftMask maskUA (-(-7))) = 0x200048009201040248048001200200 := rfl
  have hA : (Nat.land 0x200048009201040248048001200200 maskA == 0) = false := rfl
  have hgx : bitsOfFast 0x200048009201040248048001200200 = [9,21,24,39,42,51,54,57,66,72,81,84,87,99,102,117] := rfl
  simp only [checkForSCert, hgxMask, hA, Bool.false_eq_true, ↓reduceIte, hgx]
  refine checkForSCertLoop_cons th_m7_i0 ?_
  refine checkForSCertLoop_cons th_m7_i1 ?_
  refine checkForSCertLoop_cons th_m7_i2 ?_
  refine checkForSCertLoop_cons th_m7_i3 ?_
  refine checkForSCertLoop_cons th_m7_i4 ?_
  refine checkForSCertLoop_cons th_m7_i5 ?_
  refine checkForSCertLoop_cons th_m7_i6 ?_
  refine checkForSCertLoop_cons th_m7_i7 ?_
  refine checkForSCertLoop_cons th_m7_i8 ?_
  refine checkForSCertLoop_cons th_m7_i9 ?_
  refine checkForSCertLoop_cons th_m7_i10 ?_
  refine checkForSCertLoop_cons th_m7_i11 ?_
  refine checkForSCertLoop_cons th_m7_i12 ?_
  refine checkForSCertLoop_cons th_m7_i13 ?_
  refine checkForSCertLoop_cons th_m7_i14 ?_
  refine checkForSCertLoop_cons th_m7_i15 ?_
  rfl

end Gk05
