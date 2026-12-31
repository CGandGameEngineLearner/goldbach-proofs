import Mathlib
import Conjectures.TriangleLogSaving.Gk05.CertChecker
import Conjectures.TriangleLogSaving.Gk05.Cert_m30_part0
import Conjectures.TriangleLogSaving.Gk05.Cert_m30_part1

namespace Gk05
open CertTree

theorem verify_hs_m30 : ∃ c, checkForSCert (-30) c = true := by
  refine ⟨[c_m30_i0,c_m30_i1,c_m30_i2,c_m30_i3,c_m30_i4,c_m30_i5,c_m30_i6,c_m30_i7,c_m30_i8,c_m30_i9,c_m30_i10,c_m30_i11,c_m30_i12,c_m30_i13,c_m30_i14,c_m30_i15,c_m30_i16,c_m30_i17,c_m30_i18,c_m30_i19,c_m30_i20], ?_⟩
  have hgxMask : Nat.land maskU (shiftMask maskUA (-(-30))) = 0x304841809324021808900900000000 := rfl
  have hA : (Nat.land 0x304841809324021808900900000000 maskA == 0) = false := rfl
  have hgx : bitsOfFast 0x304841809324021808900900000000 = [32,35,44,47,51,59,60,65,74,77,80,81,84,87,95,96,102,107,110,116,117] := rfl
  simp only [checkForSCert, hgxMask, hA, Bool.false_eq_true, ↓reduceIte, hgx]
  refine checkForSCertLoop_cons th_m30_i0 ?_
  refine checkForSCertLoop_cons th_m30_i1 ?_
  refine checkForSCertLoop_cons th_m30_i2 ?_
  refine checkForSCertLoop_cons th_m30_i3 ?_
  refine checkForSCertLoop_cons th_m30_i4 ?_
  refine checkForSCertLoop_cons th_m30_i5 ?_
  refine checkForSCertLoop_cons th_m30_i6 ?_
  refine checkForSCertLoop_cons th_m30_i7 ?_
  refine checkForSCertLoop_cons th_m30_i8 ?_
  refine checkForSCertLoop_cons th_m30_i9 ?_
  refine checkForSCertLoop_cons th_m30_i10 ?_
  refine checkForSCertLoop_cons th_m30_i11 ?_
  refine checkForSCertLoop_cons th_m30_i12 ?_
  refine checkForSCertLoop_cons th_m30_i13 ?_
  refine checkForSCertLoop_cons th_m30_i14 ?_
  refine checkForSCertLoop_cons th_m30_i15 ?_
  refine checkForSCertLoop_cons th_m30_i16 ?_
  refine checkForSCertLoop_cons th_m30_i17 ?_
  refine checkForSCertLoop_cons th_m30_i18 ?_
  refine checkForSCertLoop_cons th_m30_i19 ?_
  refine checkForSCertLoop_cons th_m30_i20 ?_
  rfl

end Gk05
