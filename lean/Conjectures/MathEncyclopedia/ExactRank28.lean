import Conjectures.MathEncyclopedia.ExactRank28.Solution

/-
SPDX-License-Identifier: Apache-2.0
The Elkies curve has rank exactly 28 over the rationals.
Adapted for the Goldbach task L-math-encyclopedia-exact-rank-28, December 2026.

This proof specializes the class group calculation to ordinary ideal
class characters. Nonvanishing follows from the verified Hecke and
Dedekind zeta modules. Theta inversion, endpoint estimates and a strip
bound supply the remaining analytic inputs. The certificate checks
62,295 ideal relations. The proof of independence first removes
triangular pivots, then verifies two complementary projections of
the remaining 9,265-dimensional system.

Primary source, conditional on analytic inputs
https://github.com/ToukoUrsin/elkies-rank-28/tree/735c85d71cfe76cd33e8e3d6c03b0d310c110da8
Copyright 2026 Touko Ursin. Includes work by Michael Stoll and Andrew Yang,
the Formal Conjectures Authors and the Bach class group library.
Here the missing analytic inputs have proofs. This version also replaces
the relation encoding, computations, matrix certificate, verification
and connecting arguments. Other changes include module consolidation,
expanded local language constructs and revised proofs.
The integers from Klagsbrun, Sherman and Weigandt described in the
upstream notice are mathematical data. No licence is claimed for the
pairs. Their original files are not included.

Additional Apache 2.0 sources, selected and adapted
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4
AxiomMath/erh-totally-real c578e9b1b80b7d649bde82eb8f0ff02d176ae301
Lib/Analytic/HalfPlane.lean, New/Reduction/Zeros/HeckeLogDeriv.lean
and New/Reduction/Zeros/PrimeError.lean. Credit to Levent Alpöge,
Anthropic, PBC, and the contributors. See the original ATTRIBUTION.md.
Credit to the Mathlib contributors and to the authors of the verified
Goldbach modules, including OpenAI/math at
0a7d702ba75db81ba09de7600adeefcd637588c1.

Project reference
lsernau/abc-lean, Luke Sernau, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/NOTICE
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/ATTRIBUTION.md
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/LICENSE
This argument is independent of the abc conjecture.

Licensed under the Apache License, Version 2.0 (the “License”).
You may not use this file except in compliance with the License.
You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an “AS IS” BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

The notices below describe the respective upstream repositories and
their original file layouts. The modifications above apply to this port.
Typography and line wrapping are adjusted for distribution.

ToukoUrsin/elkies-rank-28 NOTICE

elkies-rank-28: the Elkies curve has rank exactly 28, in Lean4, conditional on GRH
Copyright 2026 Touko Ursin

This product is licensed under the Apache License, Version 2.0 (see LICENSE), except that no licence is
claimed for the relation data described in section 4.

This product includes material from the four sources below.


1. MichaelStollBayreuth/EllipticCurves

The directory EllipticCurves/ contains 35 of the 42 files under EllipticCurves/ of
MichaelStollBayreuth/EllipticCurves (https://github.com/MichaelStollBayreuth/EllipticCurves), commit
2164fb57f067b75cd515029cddb2be50fd059983 (19 November 2026), licensed under the Apache License, Version 2.0.
They are the files this product imports and they are included unchanged, byte for byte. The other seven
files and the root file EllipticCurves.lean are not included. Copyright lines, as in the file headers:

  Copyright (c) 2026 Michael Stoll. All rights reserved.
  Copyright (c) 2026 Andrew Yang. All rights reserved.      (EllipticCurves/Mathlib/Henselian.lean)

Twelve of the 35 files have no header upstream and are included as they are. According to their headers,
the files under EllipticCurves/Mathlib/Chabauty/ come from the upstream author's Chabauty project, and
EllipticCurves/Mathlib/Henselian.lean comes from the FLT project
(https://github.com/ImperialCollegeLondon/FLT). The upstream repository has no NOTICE file.

Adapted material from the same repository and commit, each file saying so in its header:

  Elkies28/Local/SimpleRoot.lean   about 70 lines: copies, renamed and lightly adapted, of private lemmas
                                   of EllipticCurves/SelmerGroup.lean and EllipticCurves/WeakMordellWeil.lean
  Elkies28/Field.lean              one proof (exists_eq_discr_mul_sq_of_isIntegral) follows the proof of
                                   NumberField.exists_eq_discr_mul_sq
  Elkies28/Units.lean              lemmas following the pattern of EllipticCurves/RankExample.lean
  Elkies28/Upper.lean              final assembly imitating EllipticCurves/RankExample.lean

The changes were made in November 2026.


2. google-deepmind/formal-conjectures

The definition of the curve (Elkies28.elkies28 in Elkies28/Defs.lean) and the statement of the main theorem
(Elkies28.rank_elkies28 in Elkies28/Main.lean) are copied from
FormalConjectures/Wikipedia/EllipticCurveRank.lean of google-deepmind/formal-conjectures
(https://github.com/google-deepmind/formal-conjectures), commit d0fda0934a9d758a213534fe0c14936c4386f777,
licensed under the Apache License, Version 2.0:

  Copyright 2025 The Formal Conjectures Authors.

Changes, made in November 2026: the namespace, the docstrings, and `finrank` written as `Module.finrank`.
The proof is not from that repository, where the statement has none. That repository has no NOTICE file.


3. bach-classgroup, with material from AxiomMath/erh-totally-real

The directory BachClassGroup/ contains 27 of the 85 Lean4 files of the bach-classgroup library (Bach's
class-group bound for totally real number fields, in Lean4), licensed under the Apache License,
Version 2.0. They are the files this product imports and they are included unchanged.

  Copyright 2026 Touko Ursin

The NOTICE file of bach-classgroup is reproduced in full between the two lines of equals signs. It lists ten
files with material copied from AxiomMath/erh-totally-real (https://github.com/AxiomMath/erh-totally-real,
commit c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache License, Version 2.0). Of those ten, only
BachClassGroup/Upstream.lean is included in this product; it carries the “MODIFIED COPY” header described
there. The NOTICE of AxiomMath/erh-totally-real is contained in it, between the two lines of dashes.

============================================================================================================
bach-classgroup: Bach's class-group bound for totally real number fields, in Lean4
Copyright 2026 Touko Ursin

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

This product includes modified copies of parts of AxiomMath/erh-totally-real
(https://github.com/AxiomMath/erh-totally-real), commit c578e9b1b80b7d649bde82eb8f0ff02d176ae301, which is
licensed under the Apache License, Version 2.0. The files below contain the copied material. Each of them
says so in its header (“MODIFIED COPY”), with the upstream source file and the changes made. The changes
were made on 29-30 November 2026. The upstream source files carry no copyright header of their own.

  BachClassGroup/Upstream.lean              definitions and theorem statements (four statements restated as
                                            axioms, one lemma with its proof) from main.lean,
                                            lean/Lib/Analytic/HeckeHalfPlane.lean,
                                            lean/Lib/Adelic/Adeles/Basic.lean,
                                            lean/Lib/General/NumberTheory/TotallyRealBase.lean,
                                            lean/New/Reduction/Zeros/PrimeError.lean,
                                            lean/New/Reduction/Zeros/HeckeLogDeriv.lean,
                                            lean/New/Reduction/Zeros/HeckeConvexity.lean and
                                            lean/New/Reduction/UniformSign.lean
  BachClassGroup/OddThetaC/Block.lean       most of the file, from
  BachClassGroup/OddThetaC/Poisson.lean     lean/New/Reduction/Zeros/HeckeThetaFold.lean
  BachClassGroup/OddThetaC/MellinA.lean
  BachClassGroup/OddThetaC/MellinB.lean
  BachClassGroup/OddThetaC/Inversion.lean
  BachClassGroup/Ray/ThetaInvA.lean
  BachClassGroup/Ray/ThetaInvA/Residue.lean
  BachClassGroup/OddSigns.lean              most of the file, from
                                            lean/New/Reduction/Zeros/HeckeThetaFold.lean and
                                            lean/Lib/ClassField/Global/QuadraticHeckeFamily.lean
  BachClassGroup/Ray/ThetaInvB/Assembly.lean  proof steps (about 40 lines), from
                                            lean/New/Reduction/Zeros/HeckeThetaFold.lean

The NOTICE file of AxiomMath/erh-totally-real at that commit is reproduced in full between the two lines of
dashes. The file names in it (LICENSE, README.md, src/..., lakefile.toml, lake-manifest.json, ATTRIBUTION.md)
are files of the upstream repositories, not of this one. Upstream's ATTRIBUTION.md lists, file by file, the
declarations adapted from Mathlib; none of the declarations copied into this product is listed there.

------------------------------------------------------------------------------------------------------------
GRH: a Lean4 proof of the Generalized Riemann Hypothesis for Dirichlet L-functions (readable edition)
Copyright 2026 Anthropic, PBC

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

This product is a rewriting of Levent Alpöge's Lean4 proof (see README.md). src/Statements.lean and the names and
types of the five theorems in src/Main.lean are taken from that proof unchanged; lakefile.toml is adapted from it.

This product depends on, but does not include, Lean4 (https://github.com/leanprover/lean4) and Mathlib
(https://github.com/leanprover-community/mathlib4), both under the Apache License, Version 2.0, and Mathlib's
dependencies. The build tool fetches Mathlib and its dependencies from their public repositories at the revisions
pinned in lake-manifest.json: batteries, aesop, Qq, ProofWidgets4, importGraph, LeanSearchClient and plausible
under the Apache License, Version 2.0, and Cli (leanprover/lean4-cli) under the MIT License (Copyright (c) 2021
mhuisi).

Some declarations, or parts of their proofs, adapt definitions, statements and proofs from Mathlib, with changes
(copyright the Mathlib authors, Apache License, Version 2.0).
See ATTRIBUTION.md.
------------------------------------------------------------------------------------------------------------

This product depends on, but does not include:

- Lean4 (https://github.com/leanprover/lean4), Apache License, Version 2.0;
- Mathlib (https://github.com/leanprover-community/mathlib4), Apache License, Version 2.0, and its
  dependencies batteries, aesop, Qq, ProofWidgets4, importGraph, LeanSearchClient and plausible (Apache
  License, Version 2.0) and Cli (leanprover/lean4-cli, MIT License, Copyright (c) 2021 mhuisi);
- AxiomMath/DedekindZetaZeroFree (https://github.com/AxiomMath/DedekindZetaZeroFree), Apache License,
  Version 2.0, with the libraries it contains, and TauCeti (https://github.com/TauCetiProject/TauCeti),
  Apache License, Version 2.0.

The build tool fetches them from their public repositories at the revisions pinned in lake-manifest.json.
No MIT-licensed code is included in this product.
============================================================================================================


4. Relation data of Klagsbrun, Sherman and Weigandt

The class-group relations checked in this product come, except for 26 found by this product's authors,
from the data that Zev Klagsbrun, Travis Sherman and James Weigandt published with their paper “The Elkies
curve has rank 28 subject only to GRH” (Math. Comp. 88 (2019); arXiv:1606.07178) at
https://github.com/zevklagsbrun/ElkiesCurve (files Rels28.mag and ExtraRels28.mag, commit
1139b569c35e72e37b0e8d6707bd0f829f9aeb7b). That repository states no licence. This product does not
contain their files. It contains integers computed from their pairs (a, b):

  Elkies28/Rel/Data/DP00.lean ... DP25.lean, DB00.lean ... DB04.lean
        53,143 of the 62,295 packed rows encode one of their relations a + b·α each: the two integers
        b·(c2 + 1) - 3·c3·a and b (c3, c2 the leading coefficients of their cubic), the factorisation of the
        norm and the valuations at the primes up to 19. The factorisations and valuations were recomputed
        by this product's authors; their file has only the pairs.
  Elkies28/Rel/F2D/*.lean (185 files)
        the linear-algebra certificate over the field with two elements, computed by this product's
        authors from those rows
  Elkies28/Rel/Link/*.lean (42 files), Elkies28/Rel/Data/All.lean, Mem.lean, Exc.lean,
  Elkies28/Rel/F2Store.lean, Elkies28/Rel/F2Link.lean
        generated indices and membership proofs that tie the certificate to the rows

No licence is claimed here for the pairs (a, b) themselves. The Apache License of this product covers the
encoding, the Lean4 code and the proofs in those files.


5. Dependencies that are not included

This product depends on, but does not include:

- Lean4 (https://github.com/leanprover/lean4), Apache License, Version 2.0;
- Mathlib (https://github.com/leanprover-community/mathlib4), Apache License, Version 2.0, and its
  dependencies batteries, aesop, Qq, ProofWidgets4, importGraph, LeanSearchClient and plausible (Apache
  License, Version 2.0) and Cli (leanprover/lean4-cli, MIT License, Copyright (c) 2021 mhuisi);
- AxiomMath/DedekindZetaZeroFree (https://github.com/AxiomMath/DedekindZetaZeroFree), Apache License,
  Version 2.0, with the libraries it contains, and TauCeti (https://github.com/TauCetiProject/TauCeti),
  Apache License, Version 2.0.

The build tool fetches them from their public repositories at the revisions pinned in lake-manifest.json.
No MIT-licensed code is included in this product.

AxiomMath/erh-totally-real NOTICE

GRH: a Lean4 proof of the Generalized Riemann Hypothesis for Dirichlet L-functions (readable edition)
Copyright 2026 Anthropic, PBC

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

This product is a rewriting of Levent Alpöge's Lean4 proof (see README.md). src/Statements.lean and the names and
types of the five theorems in src/Main.lean are taken from that proof unchanged; lakefile.toml is adapted from it.

This product depends on, but does not include, Lean4 (https://github.com/leanprover/lean4) and Mathlib
(https://github.com/leanprover-community/mathlib4), both under the Apache License, Version 2.0, and Mathlib's
dependencies. The build tool fetches Mathlib and its dependencies from their public repositories at the revisions
pinned in lake-manifest.json: batteries, aesop, Qq, ProofWidgets4, importGraph, LeanSearchClient and plausible
under the Apache License, Version 2.0, and Cli (leanprover/lean4-cli) under the MIT License (Copyright (c) 2021
mhuisi).

Some declarations, or parts of their proofs, adapt definitions, statements and proofs from Mathlib, with changes
(copyright the Mathlib authors, Apache License, Version 2.0).
See ATTRIBUTION.md.

lsernau/abc-lean NOTICE

abc, Riemann, Vojta and related theorems, in Lean4
Copyright 2026 Anthropic, PBC

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

This product is a rewriting of the public Lean4 proof in the release of Alpöge et al. (https://math.mit.edu/~drew/alpoge-anon-claude/).
The definitions in src/Definitions and the statements of the stronger forms in src/Theorems are adapted, with
changes, from the statement files of that release, and lakefile.toml is adapted from it. The other Lean4 files were
written with that release's proofs as a guide.
The material from the release is included under Apache 2.0.

This product depends on, but does not include, Lean4 (https://github.com/leanprover/lean4) and Mathlib
(https://github.com/leanprover-community/mathlib4), both under the Apache License, Version 2.0, and Mathlib's
dependencies. The build tool fetches Mathlib and its dependencies from their public repositories at the revisions
pinned in lake-manifest.json: batteries, aesop, Qq, ProofWidgets4, importGraph, LeanSearchClient and plausible
under the Apache License, Version 2.0, and Cli (leanprover/lean4-cli) under the MIT License (Copyright (c) 2021
mhuisi).

Some declarations, or parts of their proofs, adapt definitions, statements and proofs from Mathlib, with changes
(copyright the Mathlib authors, Apache License, Version 2.0).
See ATTRIBUTION.md.

Apache License text

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50 %) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, anno-
      tations, el-
      aborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, im-
      port, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a “NOTICE” text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets “[]”
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syn-
      tax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same “printed page” as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the “License”);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

theorem Conjectures.MathEncyclopedia.ExactRank28 : (
by
  classical
  exact
    Module.finrank ℤ (WeierstrassCurve.Affine.Point ({a₁ := 1, a₂ := -1, a₃ := 1, a₄ := -20067762415575526585033208209338542750930230312178956502, a₆ := 34481611795030556467032985690390720374855944359319180361266008296291939448732243429} : WeierstrassCurve.Affine ℚ)) = 28
) := by
  classical
  exact Elkies28.rank_elkies28
