import Mathlib
import Conjectures.TriangleLogSaving.Gk05.CertChecker
import Conjectures.TriangleLogSaving.Gk05.Cert_m10_part0
import Conjectures.TriangleLogSaving.Gk05.Cert_m10_part1

namespace Gk05
open CertTree

theorem verify_hs_m10 : ∃ c, checkForSCert (-10) c = true := by
  refine ⟨[c_m10_i0,c_m10_i1,c_m10_i2,c_m10_i3,c_m10_i4,c_m10_i5,c_m10_i6,c_m10_i7,c_m10_i8,c_m10_i9,c_m10_i10,c_m10_i11,c_m10_i12,c_m10_i13,c_m10_i14,c_m10_i15], ?_⟩
  have hgxMask : Nat.land maskU (shiftMask maskUA (-(-10))) = 0x1200241009200001240048001208000 := rfl
  have hA : (Nat.land 0x1200241009200001240048001208000 maskA == 0) = false := rfl
  have hgx : bitsOfFast 0x1200241009200001240048001208000 = [15,21,24,39,42,54,57,60,81,84,87,96,102,105,117,120] := rfl
  simp only [checkForSCert, hgxMask, hA, Bool.false_eq_true, ↓reduceIte, hgx]
  refine checkForSCertLoop_cons th_m10_i0 ?_
  refine checkForSCertLoop_cons th_m10_i1 ?_
  refine checkForSCertLoop_cons th_m10_i2 ?_
  refine checkForSCertLoop_cons th_m10_i3 ?_
  refine checkForSCertLoop_cons th_m10_i4 ?_
  refine checkForSCertLoop_cons th_m10_i5 ?_
  refine checkForSCertLoop_cons th_m10_i6 ?_
  refine checkForSCertLoop_cons th_m10_i7 ?_
  refine checkForSCertLoop_cons th_m10_i8 ?_
  refine checkForSCertLoop_cons th_m10_i9 ?_
  refine checkForSCertLoop_cons th_m10_i10 ?_
  refine checkForSCertLoop_cons th_m10_i11 ?_
  refine checkForSCertLoop_cons th_m10_i12 ?_
  refine checkForSCertLoop_cons th_m10_i13 ?_
  refine checkForSCertLoop_cons th_m10_i14 ?_
  refine checkForSCertLoop_cons th_m10_i15 ?_
  rfl

end Gk05
