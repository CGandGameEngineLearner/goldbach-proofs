import Mathlib
import Conjectures.TriangleLogSaving.Gk05.CertChecker
import Conjectures.TriangleLogSaving.Gk05.Cert_p15_part0
import Conjectures.TriangleLogSaving.Gk05.Cert_p15_part1

namespace Gk05
open CertTree

theorem verify_hs_p15 : ∃ c, checkForSCert (15) c = true := by
  refine ⟨[c_p15_i0,c_p15_i1,c_p15_i2,c_p15_i3,c_p15_i4,c_p15_i5,c_p15_i6,c_p15_i7,c_p15_i8,c_p15_i9,c_p15_i10,c_p15_i11,c_p15_i12,c_p15_i13,c_p15_i14,c_p15_i15,c_p15_i16,c_p15_i17,c_p15_i18,c_p15_i19,c_p15_i20,c_p15_i21,c_p15_i22,c_p15_i23,c_p15_i24,c_p15_i25], ?_⟩
  have hgxMask : Nat.land maskU (shiftMask maskUA (-(15))) = 0x40900321860a0c14892102c804 := rfl
  have hA : (Nat.land 0x40900321860a0c14892102c804 maskA == 0) = false := rfl
  have hgx : bitsOfFast 0x40900321860a0c14892102c804 = [2,11,14,15,17,24,29,32,35,39,42,44,50,51,57,59,65,66,71,72,77,80,81,92,95,102] := rfl
  simp only [checkForSCert, hgxMask, hA, Bool.false_eq_true, ↓reduceIte, hgx]
  refine checkForSCertLoop_cons th_p15_i0 ?_
  refine checkForSCertLoop_cons th_p15_i1 ?_
  refine checkForSCertLoop_cons th_p15_i2 ?_
  refine checkForSCertLoop_cons th_p15_i3 ?_
  refine checkForSCertLoop_cons th_p15_i4 ?_
  refine checkForSCertLoop_cons th_p15_i5 ?_
  refine checkForSCertLoop_cons th_p15_i6 ?_
  refine checkForSCertLoop_cons th_p15_i7 ?_
  refine checkForSCertLoop_cons th_p15_i8 ?_
  refine checkForSCertLoop_cons th_p15_i9 ?_
  refine checkForSCertLoop_cons th_p15_i10 ?_
  refine checkForSCertLoop_cons th_p15_i11 ?_
  refine checkForSCertLoop_cons th_p15_i12 ?_
  refine checkForSCertLoop_cons th_p15_i13 ?_
  refine checkForSCertLoop_cons th_p15_i14 ?_
  refine checkForSCertLoop_cons th_p15_i15 ?_
  refine checkForSCertLoop_cons th_p15_i16 ?_
  refine checkForSCertLoop_cons th_p15_i17 ?_
  refine checkForSCertLoop_cons th_p15_i18 ?_
  refine checkForSCertLoop_cons th_p15_i19 ?_
  refine checkForSCertLoop_cons th_p15_i20 ?_
  refine checkForSCertLoop_cons th_p15_i21 ?_
  refine checkForSCertLoop_cons th_p15_i22 ?_
  refine checkForSCertLoop_cons th_p15_i23 ?_
  refine checkForSCertLoop_cons th_p15_i24 ?_
  refine checkForSCertLoop_cons th_p15_i25 ?_
  rfl

end Gk05
