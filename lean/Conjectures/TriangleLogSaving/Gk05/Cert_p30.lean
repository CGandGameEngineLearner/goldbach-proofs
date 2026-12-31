import Mathlib
import Conjectures.TriangleLogSaving.Gk05.CertChecker
import Conjectures.TriangleLogSaving.Gk05.Cert_p30_part0
import Conjectures.TriangleLogSaving.Gk05.Cert_p30_part1
import Conjectures.TriangleLogSaving.Gk05.Cert_p30_part2
import Conjectures.TriangleLogSaving.Gk05.Cert_p30_part3

namespace Gk05
open CertTree

theorem verify_hs_p30 : ∃ c, checkForSCert (30) c = true := by
  refine ⟨[c_p30_i0,c_p30_i1,c_p30_i2,c_p30_i3,c_p30_i4,c_p30_i5,c_p30_i6,c_p30_i7,c_p30_i8,c_p30_i9,c_p30_i10,c_p30_i11,c_p30_i12,c_p30_i13,c_p30_i14,c_p30_i15,c_p30_i16,c_p30_i17,c_p30_i18,c_p30_i19,c_p30_i20,c_p30_i21], ?_⟩
  have hgxMask : Nat.land maskU (shiftMask maskUA (-(30))) = 0xc12006020c940821224225 := rfl
  have hA : (Nat.land 0xc12006020c940821224225 maskA == 0) = false := rfl
  have hgx : bitsOfFast 0xc12006020c940821224225 = [0,2,5,9,14,17,21,24,29,35,42,44,47,50,51,57,65,66,77,80,86,87] := rfl
  simp only [checkForSCert, hgxMask, hA, Bool.false_eq_true, ↓reduceIte, hgx]
  refine checkForSCertLoop_cons th_p30_i0 ?_
  refine checkForSCertLoop_cons th_p30_i1 ?_
  refine checkForSCertLoop_cons th_p30_i2 ?_
  refine checkForSCertLoop_cons th_p30_i3 ?_
  refine checkForSCertLoop_cons th_p30_i4 ?_
  refine checkForSCertLoop_cons th_p30_i5 ?_
  refine checkForSCertLoop_cons th_p30_i6 ?_
  refine checkForSCertLoop_cons th_p30_i7 ?_
  refine checkForSCertLoop_cons th_p30_i8 ?_
  refine checkForSCertLoop_cons th_p30_i9 ?_
  refine checkForSCertLoop_cons th_p30_i10 ?_
  refine checkForSCertLoop_cons th_p30_i11 ?_
  refine checkForSCertLoop_cons th_p30_i12 ?_
  refine checkForSCertLoop_cons th_p30_i13 ?_
  refine checkForSCertLoop_cons th_p30_i14 ?_
  refine checkForSCertLoop_cons th_p30_i15 ?_
  refine checkForSCertLoop_cons th_p30_i16 ?_
  refine checkForSCertLoop_cons th_p30_i17 ?_
  refine checkForSCertLoop_cons th_p30_i18 ?_
  refine checkForSCertLoop_cons th_p30_i19 ?_
  refine checkForSCertLoop_cons th_p30_i20 ?_
  refine checkForSCertLoop_cons th_p30_i21 ?_
  rfl

end Gk05
