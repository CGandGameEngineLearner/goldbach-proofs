import Conjectures.TriangleLogSaving.Pa05.Dim.ImportBase
import Conjectures.TriangleLogSaving.Ou02.Upper

/- SPDX-License-Identifier: Apache-2.0
   The upper classification and the 42 verified members are from
   wcwishson, OU02, commit 0d54efb11be5ef5f41dd744a71f34ebe766ff08a
   of goldbach-proofs. -/
namespace CollisionSpan

theorem fixed_enum : OU02.fixes = (Finset.range 42).image fix :=
  (OU02.classify_fixes OU02.upper).trans fix_image.symm

end CollisionSpan
