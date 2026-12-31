import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.KhuriMakdisi
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskSeries
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.PadicIntegrals
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindCore

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Foundation 6b: Algebraic Step A and Step B Certificates for Canonical Bidifferential

Provides the verified polynomial identities linking the tangent cubic of `Q_f` to the canonical
symmetric `(3, 3)` bidifferential `B^{(W)}` (Step A, all 3 charts `Z, X, Y`) and evaluating the
exact infinity pairing `⟨B^{(W)}(R, ·), η_j⟩_∞ = P_{η_j}(R) / (etaDen * L_1(R)^3)` (Step B).
-/

namespace BdmtvSplitCartan13.Stage4

/-! ## Section 1: Step A — Tangent Cubic vs Canonical Bidifferential in All 3 Charts -/

def tangCubicZ {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
  let qx := qfDx x1 y1 z1
  let qy := qfDy x1 y1 z1
  let qz := qfDz x1 y1 z1
  let w := -qx * x2 - qy * y2
  x2 ^ 3 * qz ^ 3
  + (-3 * x2 ^ 2 + 2 * x2 * y2 + y2 ^ 2) * (z2 * qz + w) * qz ^ 2
  + (x2 - 3 * y2) * (z2 ^ 2 * qz ^ 2 + z2 * w * qz + w ^ 2) * qz
  + (z2 ^ 3 * qz ^ 3 + z2 ^ 2 * w * qz ^ 2 + z2 * w ^ 2 * qz + w ^ 3)

def tangCubicX {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
  let qx := qfDx x1 y1 z1
  let qy := qfDy x1 y1 z1
  let qz := qfDz x1 y1 z1
  let w := -qy * y2 - qz * z2
  (y2 ^ 3 + 2 * y2 * z2 ^ 2 + z2 ^ 3) * qx ^ 2
  + (-y2 ^ 2 - 3 * z2 ^ 2) * (x2 * qx + w) * qx
  + z2 * (x2 ^ 2 * qx ^ 2 + x2 * w * qx + w ^ 2)

def tangCubicY {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
  let qx := qfDx x1 y1 z1
  let qy := qfDy x1 y1 z1
  let qz := qfDz x1 y1 z1
  let w := -qx * x2 - qz * z2
  (2 * x2 * z2 ^ 2 - 3 * z2 ^ 3) * qy ^ 2
  + (-x2 ^ 2 + z2 ^ 2) * (y2 * qy + w) * qy
  + x2 * (y2 ^ 2 * qy ^ 2 + y2 * w * qy + w ^ 2)

def stepA_Z_q0 {R : Type*} [CommRing R] (x1 y1 z1 : R) : R :=
    -x1 ^ 6 * y1 + 644 * x1 ^ 6 * z1 - 641 * x1 ^ 5 * y1 ^ 2 - 1277 * x1 ^ 5 * y1 * z1
    - 2196 * x1 ^ 5 * z1 ^ 2 + 1917 * x1 ^ 4 * y1 ^ 3 + 1137 * x1 ^ 4 * y1 ^ 2 * z1
    + 5383 * x1 ^ 4 * y1 * z1 ^ 2 + 1544 * x1 ^ 4 * z1 ^ 3 - 2169 * x1 ^ 3 * y1 ^ 4
    - 655 * x1 ^ 3 * y1 ^ 3 * z1 - 4777 * x1 ^ 3 * y1 ^ 2 * z1 ^ 2 - 4529 * x1 ^ 3 * y1 * z1 ^ 3
    + 1122 * x1 ^ 2 * y1 ^ 5 + 204 * x1 ^ 2 * y1 ^ 4 * z1 + 1289 * x1 ^ 2 * y1 ^ 3 * z1 ^ 2
    + 5269 * x1 ^ 2 * y1 ^ 2 * z1 ^ 3 - 228 * x1 * y1 ^ 6 - 37 * x1 * y1 ^ 5 * z1
    + 497 * x1 * y1 ^ 4 * z1 ^ 2 - 2841 * x1 * y1 ^ 3 * z1 ^ 3 - y1 ^ 7 + 2 * y1 ^ 6 * z1
    - 237 * y1 ^ 5 * z1 ^ 2 + 578 * y1 ^ 4 * z1 ^ 3
def stepA_Z_q1 {R : Type*} [CommRing R] (x1 y1 z1 : R) : R :=
    2 * x1 ^ 6 * y1 - 366 * x1 ^ 6 * z1 + 352 * x1 ^ 5 * y1 ^ 2 + 790 * x1 ^ 5 * y1 * z1
    + 1248 * x1 ^ 5 * z1 ^ 2 - 1139 * x1 ^ 4 * y1 ^ 3 - 683 * x1 ^ 4 * y1 ^ 2 * z1
    - 3295 * x1 ^ 4 * y1 * z1 ^ 2 - 879 * x1 ^ 4 * z1 ^ 3 + 1398 * x1 ^ 3 * y1 ^ 4
    + 306 * x1 ^ 3 * y1 ^ 3 * z1 + 3092 * x1 ^ 3 * y1 ^ 2 * z1 ^ 2 + 2741 * x1 ^ 3 * y1 * z1 ^ 3
    - 763 * x1 ^ 2 * y1 ^ 5 - 109 * x1 ^ 2 * y1 ^ 4 * z1 - 793 * x1 ^ 2 * y1 ^ 3 * z1 ^ 2
    - 3371 * x1 ^ 2 * y1 ^ 2 * z1 ^ 3 + 146 * x1 * y1 ^ 6 + 45 * x1 * y1 ^ 5 * z1
    - 369 * x1 * y1 ^ 4 * z1 ^ 2 + 1873 * x1 * y1 ^ 3 * z1 ^ 3 - 6 * y1 ^ 6 * z1
    + 170 * y1 ^ 5 * z1 ^ 2 - 389 * y1 ^ 4 * z1 ^ 3
def stepA_Z_q2 {R : Type*} [CommRing R] (x1 y1 z1 : R) : R :=
    x1 ^ 7 - 3 * x1 ^ 6 * y1 - 288 * x1 ^ 6 * z1 + 277 * x1 ^ 5 * y1 ^ 2 + 629 * x1 ^ 5 * y1 * z1
    + 983 * x1 ^ 5 * z1 ^ 2 - 865 * x1 ^ 4 * y1 ^ 3 - 594 * x1 ^ 4 * y1 ^ 2 * z1
    - 2574 * x1 ^ 4 * y1 * z1 ^ 2 - 714 * x1 ^ 4 * z1 ^ 3 + 1054 * x1 ^ 3 * y1 ^ 4
    + 313 * x1 ^ 3 * y1 ^ 3 * z1 + 2527 * x1 ^ 3 * y1 ^ 2 * z1 ^ 2 + 2153 * x1 ^ 3 * y1 * z1 ^ 3
    - 607 * x1 ^ 2 * y1 ^ 5 - 102 * x1 ^ 2 * y1 ^ 4 * z1 - 751 * x1 ^ 2 * y1 ^ 3 * z1 ^ 2
    - 2769 * x1 ^ 2 * y1 ^ 2 * z1 ^ 3 + 145 * x1 * y1 ^ 6 + 32 * x1 * y1 ^ 5 * z1
    - 293 * x1 * y1 ^ 4 * z1 ^ 2 + 1683 * x1 * y1 ^ 3 * z1 ^ 3 + 2 * y1 ^ 6 * z1
    + 132 * y1 ^ 5 * z1 ^ 2 - 375 * y1 ^ 4 * z1 ^ 3
private def stepA_Z_cof1 {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
    6 * x1 ^ 5 * x2 ^ 3 - 6 * x1 ^ 5 * x2 ^ 2 * y2 - x1 ^ 5 * x2 ^ 2 * z2
    - 647 * x1 ^ 5 * x2 * y2 ^ 2 + 6 * x1 ^ 5 * x2 * y2 * z2 + 366 * x1 ^ 5 * y2 ^ 3
    + 270 * x1 ^ 5 * y2 ^ 2 * z2 + 2 * x1 ^ 4 * y1 * x2 ^ 3 + 1272 * x1 ^ 4 * y1 * x2 ^ 2 * y2
    - 3 * x1 ^ 4 * y1 * x2 ^ 2 * z2 + 602 * x1 ^ 4 * y1 * x2 * y2 ^ 2
    - 556 * x1 ^ 4 * y1 * x2 * y2 * z2 - 817 * x1 ^ 4 * y1 * y2 ^ 3
    - 583 * x1 ^ 4 * y1 * y2 ^ 2 * z2 - 61 * x1 ^ 4 * z1 * x2 ^ 3 + 45 * x1 ^ 4 * z1 * x2 ^ 2 * y2
    + 24 * x1 ^ 4 * z1 * x2 ^ 2 * z2 + 291 * x1 ^ 4 * z1 * x2 * y2 ^ 2
    - 72 * x1 ^ 4 * z1 * x2 * y2 * z2 - 151 * x1 ^ 4 * z1 * y2 ^ 3
    - 52 * x1 ^ 4 * z1 * y2 ^ 2 * z2 - 643 * x1 ^ 3 * y1 ^ 2 * x2 ^ 3
    - 2182 * x1 ^ 3 * y1 ^ 2 * x2 ^ 2 * y2 + 270 * x1 ^ 3 * y1 ^ 2 * x2 ^ 2 * z2
    + 630 * x1 ^ 3 * y1 ^ 2 * x2 * y2 ^ 2 + 1190 * x1 ^ 3 * y1 ^ 2 * x2 * y2 * z2
    + 644 * x1 ^ 3 * y1 ^ 2 * y2 ^ 3 + 462 * x1 ^ 3 * y1 ^ 2 * y2 ^ 2 * z2
    + 18 * x1 ^ 3 * y1 * z1 * x2 ^ 3 - 414 * x1 ^ 3 * y1 * z1 * x2 ^ 2 * y2
    + 28 * x1 ^ 3 * y1 * z1 * x2 ^ 2 * z2 - 260 * x1 ^ 3 * y1 * z1 * x2 * y2 ^ 2
    + 248 * x1 ^ 3 * y1 * z1 * x2 * y2 * z2 + 254 * x1 ^ 3 * y1 * z1 * y2 ^ 3
    + 16 * x1 ^ 3 * y1 * z1 * y2 ^ 2 * z2 + 144 * x1 ^ 3 * z1 ^ 2 * x2 ^ 3
    - 56 * x1 ^ 3 * z1 ^ 2 * x2 ^ 2 * y2 - 138 * x1 ^ 3 * z1 ^ 2 * x2 ^ 2 * z2
    - 181 * x1 ^ 3 * z1 ^ 2 * x2 * y2 ^ 2 + 268 * x1 ^ 3 * z1 ^ 2 * x2 * y2 * z2
    + 75 * x1 ^ 3 * z1 ^ 2 * y2 ^ 3 - 83 * x1 ^ 3 * z1 ^ 2 * y2 ^ 2 * z2
    + 1278 * x1 ^ 2 * y1 ^ 3 * x2 ^ 3 + 975 * x1 ^ 2 * y1 ^ 3 * x2 ^ 2 * y2
    - 591 * x1 ^ 2 * y1 ^ 3 * x2 ^ 2 * z2 - 942 * x1 ^ 2 * y1 ^ 3 * x2 * y2 ^ 2
private def stepA_Z_cof2 {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
    - 924 * x1 ^ 2 * y1 ^ 3 * x2 * y2 * z2 - 173 * x1 ^ 2 * y1 ^ 3 * y2 ^ 3
    - 145 * x1 ^ 2 * y1 ^ 3 * y2 ^ 2 * z2 + 315 * x1 ^ 2 * y1 ^ 2 * z1 * x2 ^ 3
    + 45 * x1 ^ 2 * y1 ^ 2 * z1 * x2 ^ 2 * y2 - 80 * x1 ^ 2 * y1 ^ 2 * z1 * x2 ^ 2 * z2
    + 165 * x1 ^ 2 * y1 ^ 2 * z1 * x2 * y2 ^ 2 - 216 * x1 ^ 2 * y1 ^ 2 * z1 * x2 * y2 * z2
    - 129 * x1 ^ 2 * y1 ^ 2 * z1 * y2 ^ 3 - 4 * x1 ^ 2 * y1 ^ 2 * z1 * y2 ^ 2 * z2
    - 200 * x1 ^ 2 * y1 * z1 ^ 2 * x2 ^ 3 + 306 * x1 ^ 2 * y1 * z1 ^ 2 * x2 ^ 2 * y2
    - 12 * x1 ^ 2 * y1 * z1 ^ 2 * x2 ^ 2 * z2 + 154 * x1 ^ 2 * y1 * z1 ^ 2 * x2 * y2 ^ 2
    - 262 * x1 ^ 2 * y1 * z1 ^ 2 * x2 * y2 * z2 - 108 * x1 ^ 2 * y1 * z1 ^ 2 * y2 ^ 3
    + 168 * x1 ^ 2 * y1 * z1 ^ 2 * y2 ^ 2 * z2 + 22 * x1 ^ 2 * z1 ^ 3 * x2 ^ 3
    - 174 * x1 ^ 2 * z1 ^ 3 * x2 ^ 2 * y2 + 212 * x1 ^ 2 * z1 ^ 3 * x2 ^ 2 * z2
    + 183 * x1 ^ 2 * z1 ^ 3 * x2 * y2 ^ 2 - 288 * x1 ^ 2 * z1 ^ 3 * x2 * y2 * z2
    - 80 * x1 ^ 2 * z1 ^ 3 * y2 ^ 3 + 44 * x1 ^ 2 * z1 ^ 3 * y2 ^ 2 * z2
    - 900 * x1 * y1 ^ 4 * x2 ^ 3 + 192 * x1 * y1 ^ 4 * x2 ^ 2 * y2
    + 462 * x1 * y1 ^ 4 * x2 ^ 2 * z2 + 266 * x1 * y1 ^ 4 * x2 * y2 ^ 2
    + 290 * x1 * y1 ^ 4 * x2 * y2 * z2 - 194 * x1 * y1 ^ 3 * z1 * x2 ^ 3
    + 52 * x1 * y1 ^ 3 * z1 * x2 ^ 2 * y2 + 52 * x1 * y1 ^ 3 * z1 * x2 ^ 2 * z2
    + 82 * x1 * y1 ^ 3 * z1 * x2 * y2 ^ 2 + 72 * x1 * y1 ^ 3 * z1 * x2 * y2 * z2
    - 48 * x1 * y1 ^ 3 * z1 * y2 ^ 3 + 16 * x1 * y1 ^ 3 * z1 * y2 ^ 2 * z2
    - 277 * x1 * y1 ^ 2 * z1 ^ 2 * x2 ^ 3 + 403 * x1 * y1 ^ 2 * z1 ^ 2 * x2 ^ 2 * y2
    + 139 * x1 * y1 ^ 2 * z1 ^ 2 * x2 ^ 2 * z2 - 496 * x1 * y1 ^ 2 * z1 ^ 2 * x2 * y2 ^ 2
    - 168 * x1 * y1 ^ 2 * z1 ^ 2 * x2 * y2 * z2 + 160 * x1 * y1 ^ 2 * z1 ^ 2 * y2 ^ 3
    - 20 * x1 * y1 ^ 2 * z1 ^ 2 * y2 ^ 2 * z2 + 374 * x1 * y1 * z1 ^ 3 * x2 ^ 3
private def stepA_Z_cof3 {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
    - 480 * x1 * y1 * z1 ^ 3 * x2 ^ 2 * y2 - 240 * x1 * y1 * z1 ^ 3 * x2 ^ 2 * z2
    + 296 * x1 * y1 * z1 ^ 3 * x2 * y2 ^ 2 + 608 * x1 * y1 * z1 ^ 3 * x2 * y2 * z2
    - 64 * x1 * y1 * z1 ^ 3 * y2 ^ 3 - 152 * x1 * y1 * z1 ^ 3 * y2 ^ 2 * z2
    - 238 * x1 * z1 ^ 4 * x2 ^ 3 + 390 * x1 * z1 ^ 4 * x2 ^ 2 * y2 - 9 * x1 * z1 ^ 4 * x2 ^ 2 * z2
    - 290 * x1 * z1 ^ 4 * x2 * y2 ^ 2 - 42 * x1 * z1 ^ 4 * x2 * y2 * z2
    + 98 * x1 * z1 ^ 4 * y2 ^ 3 - x1 * z1 ^ 4 * y2 ^ 2 * z2 + 234 * y1 ^ 5 * x2 ^ 3
    - 157 * y1 ^ 5 * x2 ^ 2 * y2 - 145 * y1 ^ 5 * x2 ^ 2 * z2 + 33 * y1 ^ 4 * z1 * x2 ^ 3
    - 17 * y1 ^ 4 * z1 * x2 ^ 2 * y2 - 36 * y1 ^ 4 * z1 * x2 ^ 2 * z2
    - 48 * y1 ^ 4 * z1 * x2 * y2 ^ 2 + 16 * y1 ^ 4 * z1 * x2 * y2 * z2
    + 40 * y1 ^ 3 * z1 ^ 2 * x2 ^ 3 - 172 * y1 ^ 3 * z1 ^ 2 * x2 ^ 2 * y2
    + 152 * y1 ^ 3 * z1 ^ 2 * x2 ^ 2 * z2 + 192 * y1 ^ 3 * z1 ^ 2 * x2 * y2 ^ 2
    - 80 * y1 ^ 3 * z1 ^ 2 * x2 * y2 * z2 - 8 * y1 ^ 3 * z1 ^ 2 * y2 ^ 3
    + 12 * y1 ^ 3 * z1 ^ 2 * y2 ^ 2 * z2 + 83 * y1 ^ 2 * z1 ^ 3 * x2 ^ 3
    - 16 * y1 ^ 2 * z1 ^ 3 * x2 ^ 2 * y2 - 292 * y1 ^ 2 * z1 ^ 3 * x2 ^ 2 * z2
    - 44 * y1 ^ 2 * z1 ^ 3 * x2 * y2 ^ 2 + 136 * y1 ^ 2 * z1 ^ 3 * x2 * y2 * z2
    + 36 * y1 ^ 2 * z1 ^ 3 * y2 ^ 3 - 92 * y1 ^ 2 * z1 ^ 3 * y2 ^ 2 * z2
    - 134 * y1 * z1 ^ 4 * x2 ^ 3 + 214 * y1 * z1 ^ 4 * x2 ^ 2 * y2
    + 299 * y1 * z1 ^ 4 * x2 ^ 2 * z2 - 138 * y1 * z1 ^ 4 * x2 * y2 ^ 2
    - 322 * y1 * z1 ^ 4 * x2 * y2 * z2 - 14 * y1 * z1 ^ 4 * y2 ^ 3
    + 195 * y1 * z1 ^ 4 * y2 ^ 2 * z2 + 99 * z1 ^ 5 * x2 ^ 3 - 203 * z1 ^ 5 * x2 ^ 2 * y2
    - 108 * z1 ^ 5 * x2 ^ 2 * z2 + 161 * z1 ^ 5 * x2 * y2 ^ 2 + 136 * z1 ^ 5 * x2 * y2 * z2
    - 33 * z1 ^ 5 * y2 ^ 3 - 76 * z1 ^ 5 * y2 ^ 2 * z2
private def stepA_Z_cof {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
  stepA_Z_cof1 x1 y1 z1 x2 y2 z2 + stepA_Z_cof2 x1 y1 z1 x2 y2 z2 + stepA_Z_cof3 x1 y1 z1 x2 y2 z2

def stepA_X_q0 {R : Type*} [CommRing R] (x1 y1 z1 : R) : R :=
    -x1 ^ 4 * y1 ^ 2 + 2 * x1 ^ 3 * y1 ^ 3 - x1 ^ 3 * y1 ^ 2 * z1 + x1 ^ 2 * y1 ^ 4
    - x1 ^ 2 * y1 ^ 3 * z1 + 7 * x1 ^ 2 * y1 ^ 2 * z1 ^ 2 - x1 * y1 ^ 5 - 8 * x1 * y1 ^ 3 * z1 ^ 2
    - 5 * x1 * y1 ^ 2 * z1 ^ 3 + 2 * y1 ^ 4 * z1 ^ 2 + 4 * y1 ^ 3 * z1 ^ 3
def stepA_X_q1 {R : Type*} [CommRing R] (x1 y1 z1 : R) : R :=
    -2 * x1 ^ 5 * y1 + 4 * x1 ^ 4 * y1 ^ 2 + 6 * x1 ^ 4 * y1 * z1 - 10 * x1 ^ 3 * y1 ^ 2 * z1
    - 2 * x1 ^ 3 * y1 * z1 ^ 2 - 3 * x1 ^ 2 * y1 ^ 4 + 6 * x1 ^ 2 * y1 ^ 3 * z1
    - 6 * x1 ^ 2 * y1 ^ 2 * z1 ^ 2 - 2 * x1 ^ 2 * y1 * z1 ^ 3 + 2 * x1 * y1 ^ 5
    - 8 * x1 * y1 ^ 4 * z1 + 2 * x1 * y1 ^ 3 * z1 ^ 2 + 18 * x1 * y1 ^ 2 * z1 ^ 3
    + 3 * y1 ^ 5 * z1 + 5 * y1 ^ 4 * z1 ^ 2 - 13 * y1 ^ 3 * z1 ^ 3
def stepA_X_q2 {R : Type*} [CommRing R] (x1 y1 z1 : R) : R :=
    x1 ^ 6 - 3 * x1 ^ 5 * z1 - 6 * x1 ^ 4 * y1 ^ 2 + 2 * x1 ^ 4 * y1 * z1 + x1 ^ 4 * z1 ^ 2
    + 9 * x1 ^ 3 * y1 ^ 3 + 8 * x1 ^ 3 * y1 ^ 2 * z1 - 3 * x1 ^ 3 * y1 * z1 ^ 2 + x1 ^ 3 * z1 ^ 3
    - 3 * x1 ^ 2 * y1 ^ 4 - 21 * x1 ^ 2 * y1 ^ 3 * z1 - 7 * x1 ^ 2 * y1 ^ 2 * z1 ^ 2
    - 3 * x1 * y1 ^ 5 + 21 * x1 * y1 ^ 4 * z1 + 27 * x1 * y1 ^ 3 * z1 ^ 2
    + 10 * x1 * y1 ^ 2 * z1 ^ 3 - 17 * y1 ^ 4 * z1 ^ 2 - 9 * y1 ^ 3 * z1 ^ 3
private def stepA_X_cof {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
    2 * x1 ^ 3 * y1 * y2 * z2 ^ 2 - x1 ^ 3 * z1 * y2 ^ 2 * z2 - 3 * x1 ^ 2 * y1 ^ 2 * x2 * z2 ^ 2
    - 2 * x1 ^ 2 * y1 ^ 2 * y2 ^ 2 * z2 + 2 * x1 ^ 2 * y1 * z1 * y2 ^ 3
    + 4 * x1 * y1 ^ 3 * x2 * y2 * z2 - 4 * x1 * y1 ^ 3 * y2 ^ 3 + 9 * x1 * y1 ^ 3 * y2 ^ 2 * z2
    - 12 * x1 * y1 ^ 3 * y2 * z2 ^ 2 + 6 * x1 * y1 ^ 3 * z2 ^ 3
    - 2 * x1 * y1 ^ 2 * z1 * x2 * y2 ^ 2 + 6 * x1 * y1 ^ 2 * z1 * x2 * z2 ^ 2
    + 2 * x1 * y1 ^ 2 * z1 * y2 ^ 3 - 12 * x1 * y1 ^ 2 * z1 * y2 ^ 2 * z2
    + 16 * x1 * y1 ^ 2 * z1 * y2 * z2 ^ 2 - 25 * x1 * y1 ^ 2 * z1 * z2 ^ 3
    - 2 * y1 ^ 4 * x2 * y2 * z2 + y1 ^ 4 * x2 * z2 ^ 2 + 2 * y1 ^ 4 * y2 ^ 3
    + 5 * y1 ^ 4 * y2 * z2 ^ 2 + 3 * y1 ^ 4 * z2 ^ 3 + y1 ^ 3 * z1 * x2 * y2 ^ 2
    - 2 * y1 ^ 3 * z1 * x2 * y2 * z2 - 2 * y1 ^ 3 * z1 * x2 * z2 ^ 2
    + 8 * y1 ^ 3 * z1 * y2 ^ 2 * z2 + 8 * y1 ^ 3 * z1 * y2 * z2 ^ 2 - 12 * y1 ^ 3 * z1 * z2 ^ 3
    + y1 ^ 2 * z1 ^ 2 * x2 * y2 ^ 2 - y1 ^ 2 * z1 ^ 2 * x2 * z2 ^ 2 - 3 * y1 ^ 2 * z1 ^ 2 * y2 ^ 3
    + 7 * y1 ^ 2 * z1 ^ 2 * y2 ^ 2 * z2 - 24 * y1 ^ 2 * z1 ^ 2 * y2 * z2 ^ 2
    + 22 * y1 ^ 2 * z1 ^ 2 * z2 ^ 3

def stepA_Y_q0 {R : Type*} [CommRing R] (x1 y1 z1 : R) : R :=
    x1 ^ 6 - 3 * x1 ^ 5 * z1 + x1 ^ 4 * y1 ^ 2 + 2 * x1 ^ 4 * y1 * z1 + x1 ^ 4 * z1 ^ 2
    - 4 * x1 ^ 3 * y1 ^ 3 - 10 * x1 ^ 3 * y1 ^ 2 * z1 + 3 * x1 ^ 3 * y1 * z1 ^ 2
    + 7 * x1 ^ 3 * z1 ^ 3 + 4 * x1 ^ 2 * y1 ^ 4 - 2 * x1 ^ 2 * y1 ^ 3 * z1
    + 13 * x1 ^ 2 * y1 ^ 2 * z1 ^ 2 - 13 * x1 ^ 2 * y1 * z1 ^ 3 - x1 * y1 ^ 5
    + 3 * x1 * y1 ^ 4 * z1 - x1 * y1 ^ 3 * z1 ^ 2
def stepA_Y_q1 {R : Type*} [CommRing R] (x1 y1 z1 : R) : R :=
    -5 * x1 ^ 5 * z1 + 5 * x1 ^ 4 * y1 ^ 2 - 2 * x1 ^ 4 * y1 * z1 + 18 * x1 ^ 4 * z1 ^ 2
    - 5 * x1 ^ 3 * y1 ^ 3 + 3 * x1 ^ 3 * y1 ^ 2 * z1 - 6 * x1 ^ 3 * y1 * z1 ^ 2
    - 14 * x1 ^ 3 * z1 ^ 3 + x1 ^ 2 * y1 ^ 4 - 6 * x1 ^ 2 * y1 ^ 3 * z1
    - 4 * x1 ^ 2 * y1 ^ 2 * z1 ^ 2 + 13 * x1 ^ 2 * y1 * z1 ^ 3
def stepA_Y_q2 {R : Type*} [CommRing R] (x1 y1 z1 : R) : R :=
    -18 * x1 ^ 5 * z1 + 12 * x1 ^ 4 * y1 ^ 2 + 6 * x1 ^ 4 * y1 * z1 + 58 * x1 ^ 4 * z1 ^ 2
    - 3 * x1 ^ 3 * y1 ^ 3 - 40 * x1 ^ 3 * y1 * z1 ^ 2 - 36 * x1 ^ 3 * z1 ^ 3
    - 12 * x1 ^ 2 * y1 ^ 4 - 2 * x1 ^ 2 * y1 ^ 3 * z1 - 24 * x1 ^ 2 * y1 ^ 2 * z1 ^ 2
    + 47 * x1 ^ 2 * y1 * z1 ^ 3 - 2 * x1 * y1 ^ 4 * z1 + 6 * x1 * y1 ^ 3 * z1 ^ 2
    - 2 * x1 * y1 ^ 2 * z1 ^ 3
private def stepA_Y_cof {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
    8 * x1 ^ 4 * x2 ^ 2 * z2 - 9 * x1 ^ 4 * x2 * z2 ^ 2 + 5 * x1 ^ 4 * y2 * z2 ^ 2
    + 18 * x1 ^ 4 * z2 ^ 3 - 4 * x1 ^ 3 * y1 * x2 ^ 3 + 2 * x1 ^ 3 * y1 * x2 ^ 2 * y2
    + 14 * x1 ^ 3 * y1 * x2 * z2 ^ 2 + 2 * x1 ^ 3 * y1 * y2 * z2 ^ 2 - 6 * x1 ^ 3 * y1 * z2 ^ 3
    + 8 * x1 ^ 3 * z1 * x2 ^ 3 - 30 * x1 ^ 3 * z1 * x2 ^ 2 * z2 - 10 * x1 ^ 3 * z1 * x2 * y2 * z2
    - 22 * x1 ^ 3 * z1 * x2 * z2 ^ 2 - 3 * x1 ^ 3 * z1 * y2 * z2 ^ 2 - 4 * x1 ^ 3 * z1 * z2 ^ 3
    - 3 * x1 ^ 2 * y1 ^ 2 * x2 ^ 2 * y2 - 2 * x1 ^ 2 * y1 ^ 2 * x2 * z2 ^ 2
    + 16 * x1 ^ 2 * y1 * z1 * x2 ^ 2 * z2 - 4 * x1 ^ 2 * y1 * z1 * x2 * y2 * z2
    - 27 * x1 ^ 2 * y1 * z1 * x2 * z2 ^ 2 - 4 * x1 ^ 2 * y1 * z1 * z2 ^ 3
    - 5 * x1 ^ 2 * z1 ^ 2 * x2 ^ 3 + 3 * x1 ^ 2 * z1 ^ 2 * x2 ^ 2 * y2
    + 14 * x1 ^ 2 * z1 ^ 2 * x2 ^ 2 * z2 + 6 * x1 ^ 2 * z1 ^ 2 * x2 * y2 * z2
    + 16 * x1 ^ 2 * z1 ^ 2 * x2 * z2 ^ 2 + 6 * x1 ^ 2 * z1 ^ 2 * z2 ^ 3 + x1 * y1 ^ 3 * x2 ^ 3
    + 2 * x1 * y1 ^ 2 * z1 * x2 ^ 2 * z2

theorem stepA_chartZ {R : Type*} [CommRing R] {x1 y1 z1 : R} (hQ : qfPoly x1 y1 z1 = 0)
    (x2 y2 z2 : R) :
    tangCubicZ x1 y1 z1 x2 y2 z2 - qfDz x1 y1 z1 ^ 2 * phi0XY x1 y1 z1 x2 y2 z2 =
      (stepA_Z_q0 x1 y1 z1 * x2 + stepA_Z_q1 x1 y1 z1 * y2 + stepA_Z_q2 x1 y1 z1 * z2) *
        (x1 * y2 - y1 * x2) ^ 2 := by
  have hid : tangCubicZ x1 y1 z1 x2 y2 z2 - qfDz x1 y1 z1 ^ 2 * phi0XY x1 y1 z1 x2 y2 z2 -
      (stepA_Z_q0 x1 y1 z1 * x2 + stepA_Z_q1 x1 y1 z1 * y2 + stepA_Z_q2 x1 y1 z1 * z2) *
        (x1 * y2 - y1 * x2) ^ 2 =
      stepA_Z_cof x1 y1 z1 x2 y2 z2 * qfPoly x1 y1 z1 := by
    unfold tangCubicZ qfDx qfDy qfDz phi0XY stepA_Z_q0 stepA_Z_q1 stepA_Z_q2
      stepA_Z_cof stepA_Z_cof1 stepA_Z_cof2 stepA_Z_cof3 qfPoly
    ring
  rw [hQ, mul_zero] at hid
  exact sub_eq_zero.mp hid

theorem stepA_chartX {R : Type*} [CommRing R] {x1 y1 z1 : R} (hQ : qfPoly x1 y1 z1 = 0)
    (x2 y2 z2 : R) :
    y1 ^ 2 * (tangCubicX x1 y1 z1 x2 y2 z2 - qfDx x1 y1 z1 * phi0YZ x1 y1 z1 x2 y2 z2) =
      (stepA_X_q0 x1 y1 z1 * x2 + stepA_X_q1 x1 y1 z1 * y2 + stepA_X_q2 x1 y1 z1 * z2) *
        (y1 * z2 - z1 * y2) ^ 2 := by
  have hid : y1 ^ 2 * (tangCubicX x1 y1 z1 x2 y2 z2 - qfDx x1 y1 z1 * phi0YZ x1 y1 z1 x2 y2 z2) -
      (stepA_X_q0 x1 y1 z1 * x2 + stepA_X_q1 x1 y1 z1 * y2 + stepA_X_q2 x1 y1 z1 * z2) *
        (y1 * z2 - z1 * y2) ^ 2 =
      stepA_X_cof x1 y1 z1 x2 y2 z2 * qfPoly x1 y1 z1 := by
    unfold tangCubicX qfDx qfDy qfDz phi0YZ stepA_X_q0 stepA_X_q1 stepA_X_q2 stepA_X_cof qfPoly
    ring
  rw [hQ, mul_zero] at hid
  exact sub_eq_zero.mp hid

theorem stepA_chartY {R : Type*} [CommRing R] {x1 y1 z1 : R} (hQ : qfPoly x1 y1 z1 = 0)
    (x2 y2 z2 : R) :
    x1 ^ 2 * (tangCubicY x1 y1 z1 x2 y2 z2 - qfDy x1 y1 z1 * phi0ZX x1 y1 z1 x2 y2 z2) =
      (stepA_Y_q0 x1 y1 z1 * x2 + stepA_Y_q1 x1 y1 z1 * y2 + stepA_Y_q2 x1 y1 z1 * z2) *
        (z1 * x2 - x1 * z2) ^ 2 := by
  have hid : x1 ^ 2 * (tangCubicY x1 y1 z1 x2 y2 z2 - qfDy x1 y1 z1 * phi0ZX x1 y1 z1 x2 y2 z2) -
      (stepA_Y_q0 x1 y1 z1 * x2 + stepA_Y_q1 x1 y1 z1 * y2 + stepA_Y_q2 x1 y1 z1 * z2) *
        (z1 * x2 - x1 * z2) ^ 2 =
      stepA_Y_cof x1 y1 z1 x2 y2 z2 * qfPoly x1 y1 z1 := by
    unfold tangCubicY qfDx qfDy qfDz phi0ZX stepA_Y_q0 stepA_Y_q1 stepA_Y_q2 stepA_Y_cof qfPoly
    ring
  rw [hQ, mul_zero] at hid
  exact sub_eq_zero.mp hid

/-! ## Section 2: Step B — Exact Infinity Pairing Identity for `phiWXY / (x1*Y - y1*X)^2` -/

/-- The cubic factor `G_3(x, y, z)` satisfying `Q_f(x, y, -x - y) = (x + y + z) * G_3(x, y, z) + Q_f(x, y, z)`. -/
def g3XY {R : Type*} [CommRing R] (x y z : R) : R :=
  -4 * x ^ 3 + 3 * x ^ 2 * y + 3 * x ^ 2 * z + 11 * x * y ^ 2 - 6 * x * y * z
  + 5 * y ^ 3 - 5 * y ^ 2 * z + 4 * y * z ^ 2 - z ^ 3

/-- Ring-homomorphism polymorphic version of `phiWXY`, `phiWYZ`, `phiWZX` for `Ser2Z7` / `PowerSeries ℤ_[7]`. -/
noncomputable def phiWXY_hom {S : Type*} [CommRing S] (φ : ℤ_[7] →+* S) (x1 y1 z1 x2 y2 z2 : S) : S :=
  phi0XY x1 y1 z1 x2 y2 z2 + (x1 * y2 - y1 * x2) ^ 2 * (φ DiskSpec.invEtaDenZ7 * bilAWNum x1 y1 z1 x2 y2 z2)

noncomputable def phiWYZ_hom {S : Type*} [CommRing S] (φ : ℤ_[7] →+* S) (x1 y1 z1 x2 y2 z2 : S) : S :=
  phi0YZ x1 y1 z1 x2 y2 z2 + (y1 * z2 - z1 * y2) ^ 2 * (φ DiskSpec.invEtaDenZ7 * bilAWNum x1 y1 z1 x2 y2 z2)

noncomputable def phiWZX_hom {S : Type*} [CommRing S] (φ : ℤ_[7] →+* S) (x1 y1 z1 x2 y2 z2 : S) : S :=
  phi0ZX x1 y1 z1 x2 y2 z2 + (z1 * x2 - x1 * z2) ^ 2 * (φ DiskSpec.invEtaDenZ7 * bilAWNum x1 y1 z1 x2 y2 z2)

theorem phiWXY_hom_compat_YZ {S : Type*} [CommRing S] (φ : ℤ_[7] →+* S) {x1 y1 z1 x2 y2 z2 : S}
    (h1 : qfPoly x1 y1 z1 = 0) (h2 : qfPoly x2 y2 z2 = 0) :
    (y1 * z2 - z1 * y2) ^ 2 * phiWXY_hom φ x1 y1 z1 x2 y2 z2 =
      (x1 * y2 - y1 * x2) ^ 2 * phiWYZ_hom φ x1 y1 z1 x2 y2 z2 := by
  unfold phiWXY_hom phiWYZ_hom
  linear_combination phi0_compat_XY_YZ h1 h2

theorem phiWXY_hom_compat_ZX {S : Type*} [CommRing S] (φ : ℤ_[7] →+* S) {x1 y1 z1 x2 y2 z2 : S}
    (h1 : qfPoly x1 y1 z1 = 0) (h2 : qfPoly x2 y2 z2 = 0) :
    (z1 * x2 - x1 * z2) ^ 2 * phiWXY_hom φ x1 y1 z1 x2 y2 z2 =
      (x1 * y2 - y1 * x2) ^ 2 * phiWZX_hom φ x1 y1 z1 x2 y2 z2 := by
  unfold phiWXY_hom phiWZX_hom
  linear_combination phi0_compat_XY_ZX h1 h2

theorem phiWYZ_hom_compat_ZX {S : Type*} [CommRing S] (φ : ℤ_[7] →+* S) {x1 y1 z1 x2 y2 z2 : S}
    (h1 : qfPoly x1 y1 z1 = 0) (h2 : qfPoly x2 y2 z2 = 0) :
    (z1 * x2 - x1 * z2) ^ 2 * phiWYZ_hom φ x1 y1 z1 x2 y2 z2 =
      (y1 * z2 - z1 * y2) ^ 2 * phiWZX_hom φ x1 y1 z1 x2 y2 z2 := by
  unfold phiWYZ_hom phiWZX_hom
  linear_combination phi0_compat_YZ_ZX h1 h2

noncomputable section

/-- Exact adjugate of `x1 - y1 * α` in `AInfZ7` and `AInfQ7`. -/
def adjXY_Z7 (x1 y1 : ℤ_[7]) : AInfZ7 :=
  ⟨-4 * x1 ^ 3 - x1 ^ 2 * y1 + 13 * x1 * y1 ^ 2 + 17 * y1 ^ 3,
   -4 * x1 ^ 2 * y1 - x1 * y1 ^ 2 + 13 * y1 ^ 3,
   -4 * x1 * y1 ^ 2 - y1 ^ 3,
   -4 * y1 ^ 3⟩

def adjXY_Q7 (x1 y1 : ℚ_[7]) : AInfQ7 :=
  ⟨-4 * x1 ^ 3 - x1 ^ 2 * y1 + 13 * x1 * y1 ^ 2 + 17 * y1 ^ 3,
   -4 * x1 ^ 2 * y1 - x1 * y1 ^ 2 + 13 * y1 ^ 3,
   -4 * x1 * y1 ^ 2 - y1 ^ 3,
   -4 * y1 ^ 3⟩

theorem mul_adjXY_Q7 (x1 y1 z1 : ℚ_[7]) :
    (⟨x1, -y1, 0, 0⟩ : AInfQ7) * adjXY_Q7 x1 y1 =
      AInfQ7.ofQ7 ((x1 + y1 + z1) * g3XY x1 y1 z1 + qfPoly x1 y1 z1) := by
  apply AInfQ7.ext <;>
    simp [adjXY_Q7, g3XY, qfPoly, AInfQ7.ofQ7,
      AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3] <;> ring

private def coeZ7Q7 : ℤ_[7] →+* ℚ_[7] where
  toFun x := (x : ℚ_[7])
  map_one' := PadicInt.coe_one
  map_mul' := PadicInt.coe_mul
  map_zero' := PadicInt.coe_zero
  map_add' := PadicInt.coe_add

theorem mul_adjXY_Z7 (x1 y1 z1 : ℤ_[7]) :
    (⟨x1, -y1, 0, 0⟩ : AInfZ7) * adjXY_Z7 x1 y1 =
      AInfZ7.ofZ7 ((x1 + y1 + z1) * g3XY x1 y1 z1 + qfPoly x1 y1 z1) := by
  apply AInfZ7.coeQ7_injective
  rw [AInfZ7.coeQ7_mul]
  have h := mul_adjXY_Q7 (x1 : ℚ_[7]) (y1 : ℚ_[7]) (z1 : ℚ_[7])
  have hl : AInfZ7.coeQ7 (adjXY_Z7 x1 y1) = adjXY_Q7 (x1 : ℚ_[7]) (y1 : ℚ_[7]) := by
    have hcoe : ∀ a : ℤ_[7], (a : ℚ_[7]) = coeZ7Q7 a := fun _ => rfl
    apply AInfQ7.ext <;>
      (simp only [AInfZ7.coeQ7, adjXY_Z7, adjXY_Q7];
       rw [hcoe];
       simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]; rfl)
  have hr : AInfZ7.coeQ7 (AInfZ7.ofZ7 ((x1 + y1 + z1) * g3XY x1 y1 z1 + qfPoly x1 y1 z1)) =
      AInfQ7.ofQ7 (((x1 : ℚ_[7]) + (y1 : ℚ_[7]) + (z1 : ℚ_[7])) * g3XY (x1 : ℚ_[7]) (y1 : ℚ_[7]) (z1 : ℚ_[7]) +
        qfPoly (x1 : ℚ_[7]) (y1 : ℚ_[7]) (z1 : ℚ_[7])) := by
    have hcoe : ∀ a : ℤ_[7], (a : ℚ_[7]) = coeZ7Q7 a := fun _ => rfl
    apply AInfQ7.ext
    · simp only [AInfZ7.coeQ7, AInfZ7.ofZ7, AInfQ7.ofQ7]
      rw [hcoe]
      simp only [g3XY, qfPoly, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]; rfl
    · simp [AInfZ7.coeQ7, AInfZ7.ofZ7, AInfQ7.ofQ7]
    · simp [AInfZ7.coeQ7, AInfZ7.ofZ7, AInfQ7.ofQ7]
    · simp [AInfZ7.coeQ7, AInfZ7.ofZ7, AInfQ7.ofQ7]
  have h1 : AInfZ7.coeQ7 (⟨x1, -y1, 0, 0⟩ : AInfZ7) = (⟨(x1 : ℚ_[7]), -(y1 : ℚ_[7]), 0, 0⟩ : AInfQ7) := by
    apply AInfQ7.ext <;> simp [AInfZ7.coeQ7]
  rw [h1, hl, hr]; exact h

/-- `g3XY ≠ 0 (mod 7)` on ALL 11 residue disks `Q : Disk11`! -/
theorem g3XY_diskF7Pt_ne_zero (Q : Disk11) :
    let P := diskF7Pt Q
    g3XY P.1 P.2.1 P.2.2 ≠ 0 := by
  cases Q <;> decide

theorem g3XY_diskSpec_ne_zero (Q : Disk11) :
    let S := diskSpec Q
    PadicInt.toZMod (g3XY S.x0 S.y0 S.z0) ≠ 0 := by
  dsimp only
  have hproj := diskSpec_toZMod_projEq_diskF7Pt Q
  rcases hproj with ⟨t, ht, hx, hy, hz⟩
  have hhom : ∀ (c a b d : ZMod 7), g3XY (c * a) (c * b) (c * d) = c ^ 3 * g3XY a b d := by
    intro c a b d; unfold g3XY; ring
  have hmap : PadicInt.toZMod (g3XY (diskSpec Q).x0 (diskSpec Q).y0 (diskSpec Q).z0) =
      g3XY (PadicInt.toZMod (diskSpec Q).x0) (PadicInt.toZMod (diskSpec Q).y0) (PadicInt.toZMod (diskSpec Q).z0) := by
    simp only [g3XY, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  rw [hmap, hx, hy, hz, hhom]
  exact mul_ne_zero (pow_ne_zero 3 ht) (g3XY_diskF7Pt_ne_zero Q)

private def infMon3_0_0_3_s0 : AInf := ⟨(-11941 / 330747), (-2795 / 330747), (10370 / 330747), (5992 / 330747)⟩
private def infMon3_0_0_3_s1 : AInf := ⟨(12169417201 / 218787156018), (12950073773 / 218787156018), (951175724 / 109393578009), (-2812714136 / 109393578009)⟩
private def infMon3_0_1_2_s0 : AInf := ⟨(23861 / 330747), (19462 / 330747), (1160 / 330747), (-9536 / 330747)⟩
private def infMon3_0_1_2_s1 : AInf := ⟨(-13428612647 / 218787156018), (-23147390029 / 218787156018), (-1674774421 / 109393578009), (3394671556 / 109393578009)⟩
private def infMon3_0_2_1_s0 : AInf := ⟨(-123197 / 661494), (-86171 / 330747), (-26213 / 661494), (30190 / 330747)⟩
private def infMon3_0_2_1_s1 : AInf := ⟨(-28975515619 / 437574312036), (-22327234903 / 218787156018), (-14938189495 / 437574312036), (4923103213 / 109393578009)⟩
private def infMon3_0_3_0_s0 : AInf := ⟨(216817 / 661494), (273833 / 661494), (-2104 / 330747), (-37448 / 330747)⟩
private def infMon3_0_3_0_s1 : AInf := ⟨(166269530957 / 437574312036), (54336180901 / 109393578009), (6551136947 / 437574312036), (-15872140313 / 109393578009)⟩
private def infMon3_1_0_2_s0 : AInf := ⟨(-11920 / 330747), (-16667 / 330747), (-11530 / 330747), (3544 / 330747)⟩
private def infMon3_1_0_2_s1 : AInf := ⟨(8521551890 / 109393578009), (11535656242 / 109393578009), (1107265217 / 109393578009), (-3735960812 / 109393578009)⟩
private def infMon3_1_1_1_s0 : AInf := ⟨(75475 / 661494), (66709 / 330747), (23893 / 661494), (-20654 / 330747)⟩
private def infMon3_1_1_1_s1 : AInf := ⟨(-25661335405 / 437574312036), (-5763487271 / 109393578009), (4297544957 / 437574312036), (1667477161 / 109393578009)⟩
private def infMon3_1_2_0_s0 : AInf := ⟨(-46810 / 330747), (-101491 / 661494), (30421 / 661494), (7258 / 330747)⟩
private def infMon3_1_2_0_s1 : AInf := ⟨(1532282315 / 109393578009), (2112158176 / 109393578009), (1400871449 / 109393578009), (-1436776556 / 109393578009)⟩
private def infMon3_2_0_1_s0 : AInf := ⟨(-51635 / 661494), (-50042 / 330747), (-833 / 661494), (17110 / 330747)⟩
private def infMon3_2_0_1_s1 : AInf := ⟨(41501387495 / 437574312036), (16291632652 / 109393578009), (7078470317 / 437574312036), (-4762764887 / 109393578009)⟩
private def infMon3_2_1_0_s0 : AInf := ⟨(18145 / 661494), (-31927 / 661494), (-27157 / 330747), (13396 / 330747)⟩
private def infMon3_2_1_0_s1 : AInf := ⟨(-42396862135 / 437574312036), (-26265185587 / 218787156018), (10222278221 / 437574312036), (2169861121 / 109393578009)⟩
private def infMon3_3_0_0_s0 : AInf := ⟨(16745 / 330747), (132011 / 661494), (55147 / 661494), (-30506 / 330747)⟩
private def infMon3_3_0_0_s1 : AInf := ⟨(6449141635 / 218787156018), (-8438919593 / 109393578009), (-26614566827 / 218787156018), (7023590578 / 109393578009)⟩

private def eta2_s0 : Fin 3 → AInf
  | 0 => ⟨(8083222 / 509783), (6578480 / 509783), (-1957634 / 509783), -8⟩
  | 1 => ⟨(15659008 / 1529349), (12599438 / 1529349), (-9231106 / 1529349), -8⟩
  | 2 => ⟨(549152 / 1529349), (-13783850 / 1529349), (-24628166 / 1529349), -8⟩

private def eta2_s1 : Fin 3 → AInf
  | 0 => ⟨(-1718559477731 / 168609197901), (-2005739440363 / 168609197901), (11646338824 / 168609197901), (816798484784 / 168609197901)⟩
  | 1 => ⟨(257653950586 / 168609197901), (1374679826279 / 337218395802), (465754211425 / 112406131934), (164387951974 / 168609197901)⟩
  | 2 => ⟨(-668264179954 / 168609197901), (964121398957 / 337218395802), (1098035178035 / 112406131934), (976741932434 / 168609197901)⟩

private structure Ser2Q where
  s0 : AInf
  s1 : AInf

private theorem Ser2Q.ext {x y : Ser2Q} (h0 : x.s0 = y.s0) (h1 : x.s1 = y.s1) : x = y := by
  cases x; cases y; cases h0; cases h1; rfl

private def ser2Q_mul (a b : Ser2Q) : Ser2Q := ⟨a.s0 * b.s0, a.s0 * b.s1 + a.s1 * b.s0⟩
private def ser2Q_add (a b : Ser2Q) : Ser2Q := ⟨a.s0 + b.s0, a.s1 + b.s1⟩
private def ser2Q_sub (a b : Ser2Q) : Ser2Q := ⟨a.s0 - b.s0, a.s1 - b.s1⟩
private def ser2Q_neg (a : Ser2Q) : Ser2Q := ⟨-a.s0, -a.s1⟩

private instance : Zero Ser2Q := ⟨⟨0, 0⟩⟩
private instance : One Ser2Q := ⟨⟨1, 0⟩⟩
private instance : Add Ser2Q := ⟨ser2Q_add⟩
private instance : Neg Ser2Q := ⟨ser2Q_neg⟩
private instance : Sub Ser2Q := ⟨ser2Q_sub⟩
private instance : Mul Ser2Q := ⟨ser2Q_mul⟩
private instance : NatCast Ser2Q := ⟨fun n => ⟨AInf.ofRat n, 0⟩⟩
private instance : IntCast Ser2Q := ⟨fun z => ⟨AInf.ofRat z, 0⟩⟩

@[simp] private lemma ser2Q_zero_s0 : (0 : Ser2Q).s0 = 0 := rfl
@[simp] private lemma ser2Q_zero_s1 : (0 : Ser2Q).s1 = 0 := rfl
@[simp] private lemma ser2Q_one_s0 : (1 : Ser2Q).s0 = 1 := rfl
@[simp] private lemma ser2Q_one_s1 : (1 : Ser2Q).s1 = 0 := rfl
@[simp] private lemma ser2Q_sum_s0 (a b : Ser2Q) : (a + b).s0 = a.s0 + b.s0 := rfl
@[simp] private lemma ser2Q_sum_s1 (a b : Ser2Q) : (a + b).s1 = a.s1 + b.s1 := rfl
@[simp] private lemma ser2Q_neg_s0 (a : Ser2Q) : (-a).s0 = -a.s0 := rfl
@[simp] private lemma ser2Q_neg_s1 (a : Ser2Q) : (-a).s1 = -a.s1 := rfl
@[simp] private lemma ser2Q_sub_s0 (a b : Ser2Q) : (a - b).s0 = a.s0 - b.s0 := rfl
@[simp] private lemma ser2Q_sub_s1 (a b : Ser2Q) : (a - b).s1 = a.s1 - b.s1 := rfl
@[simp] private lemma ser2Q_mul_s0 (a b : Ser2Q) : (a * b).s0 = a.s0 * b.s0 := rfl
@[simp] private lemma ser2Q_mul_s1 (a b : Ser2Q) : (a * b).s1 = a.s0 * b.s1 + a.s1 * b.s0 := rfl
@[simp] private lemma ser2Q_natCast_s0 (n : ℕ) : (n : Ser2Q).s0 = AInf.ofRat n := rfl
@[simp] private lemma ser2Q_natCast_s1 (n : ℕ) : (n : Ser2Q).s1 = 0 := rfl
@[simp] private lemma ser2Q_intCast_s0 (z : ℤ) : (z : Ser2Q).s0 = AInf.ofRat z := rfl
@[simp] private lemma ser2Q_intCast_s1 (z : ℤ) : (z : Ser2Q).s1 = 0 := rfl

private instance : CommRing Ser2Q :=
  { zero_add := fun a => by apply Ser2Q.ext <;> simp, add_zero := fun a => by apply Ser2Q.ext <;> simp,
    nsmul := nsmulRec, add_assoc := fun a b c => by apply Ser2Q.ext <;> simp <;> ring,
    zsmul := zsmulRec, add_comm := fun a b => by apply Ser2Q.ext <;> simp <;> ring,
    natCast := Nat.cast,
    natCast_zero := by
      apply Ser2Q.ext
      · apply AInf.ext <;> simp [AInf.ofRat]
      · simp
    natCast_succ := fun n => by
      apply Ser2Q.ext
      · apply AInf.ext <;> simp [AInf.ofRat]
      · simp
    intCast := Int.cast, intCast_ofNat := fun n => by apply Ser2Q.ext <;> simp,
    intCast_negSucc := fun n => by
      apply Ser2Q.ext
      · apply AInf.ext <;> simp [AInf.ofRat]
      · simp
    neg_add_cancel := fun a => by apply Ser2Q.ext <;> simp,
    left_distrib := fun a b c => by apply Ser2Q.ext <;> simp <;> ring,
    right_distrib := fun a b c => by apply Ser2Q.ext <;> simp <;> ring,
    zero_mul := fun a => by apply Ser2Q.ext <;> simp, mul_zero := fun a => by apply Ser2Q.ext <;> simp,
    mul_assoc := fun a b c => by apply Ser2Q.ext <;> simp <;> ring,
    one_mul := fun a => by apply Ser2Q.ext <;> simp, mul_one := fun a => by apply Ser2Q.ext <;> simp,
    mul_comm := fun a b => by apply Ser2Q.ext <;> simp <;> ring,
    sub_eq_add_neg := fun a b => by apply Ser2Q.ext <;> simp [sub_eq_add_neg] }

private def toSer2Q : Ser5 →+* Ser2Q where
  toFun f := ⟨f.s0, f.s1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] private lemma toSer2Q_s0 (f : Ser5) : (toSer2Q f).s0 = f.s0 := rfl
@[simp] private lemma toSer2Q_s1 (f : Ser5) : (toSer2Q f).s1 = f.s1 := rfl
private lemma toSer2Q_mul (a b : Ser5) : toSer2Q (a * b) = ser2Q_mul (toSer2Q a) (toSer2Q b) := rfl
private lemma ser2Q_ofNat_s0 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Ser2Q).s0 = AInf.ofRat n := rfl
private lemma ser2Q_ofNat_s1 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Ser2Q).s1 = 0 := rfl

private def ofQ7Hom : ℚ_[7] →+* Ser2Q7 where
  toFun := Ser2Q7.ofQ7
  map_one' := rfl
  map_mul' _ _ := by
    apply Ser2Q7.ext <;> apply AInfQ7.ext <;>
      simp [Ser2Q7.ofQ7, Ser2Q7.ofAInf, AInfQ7.ofQ7, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
  map_zero' := rfl
  map_add' _ _ := by apply Ser2Q7.ext <;> apply AInfQ7.ext <;> simp [Ser2Q7.ofQ7, Ser2Q7.ofAInf, AInfQ7.ofQ7]

@[simp] private lemma ofQ7Hom_apply (q : ℚ_[7]) : ofQ7Hom q = Ser2Q7.ofQ7 q := rfl

private def x2Q : Ser2Q := toSer2Q xSer
private def z2Q : Ser2Q :=
  ⟨⟨-1, -1, 0, 0⟩, ⟨(231877 / 330747), (448825 / 661494), (96191 / 661494), (-34978 / 330747)⟩⟩
private def idQ2Q : Ser2Q := toSer2Q invDQSer

private lemma toSer2Q_zSer : toSer2Q zSer = z2Q := by
  apply Ser2Q.ext <;> apply AInf.ext <;> simp [zSer, uSer, z2Q, Ser5.varS] <;> norm_num

private def m2Q_2_0 : Ser2Q :=
  ⟨⟨0, 0, 1, 0⟩, ⟨(87445 / 330747), (495053 / 330747), (-221468 / 330747), (-113680 / 330747)⟩⟩
private def m2Q_1_1 : Ser2Q :=
  ⟨⟨0, -1, -1, 0⟩, ⟨(-62105 / 110249), (40071 / 220498), (179709 / 220498), (26234 / 110249)⟩⟩
private def m2Q_0_2 : Ser2Q :=
  ⟨⟨1, 2, 1, 0⟩, ⟨(-376309 / 330747), (-615266 / 330747), (-317659 / 330747), (-43724 / 330747)⟩⟩
private def m2Q_3_0 : Ser2Q :=
  ⟨⟨0, 0, 0, 1⟩, ⟨(-71050 / 110249), (-395695 / 220498), (125593 / 220498), (-96524 / 110249)⟩⟩
private def m2Q_2_1 : Ser2Q :=
  ⟨⟨0, 0, -1, -1⟩, ⟨(125705 / 330747), (196979 / 661494), (727651 / 661494), (403252 / 330747)⟩⟩
private def m2Q_1_2 : Ser2Q :=
  ⟨⟨0, 1, 2, 1⟩, ⟨(60610 / 330747), (-489343 / 330747), (-964136 / 330747), (-481954 / 330747)⟩⟩
private def m2Q_0_3 : Ser2Q :=
  ⟨⟨-1, -3, -3, -1⟩, ⟨(215482 / 110249), (588701 / 110249), (537514 / 110249), (175226 / 110249)⟩⟩
private def m2Q_4_0 : Ser2Q :=
  ⟨⟨(5 / 4), (17 / 4), (13 / 4), (-1 / 4)⟩, ⟨(-482620 / 330747), (-1925108 / 330747), (-2046202 / 330747), (347710 / 330747)⟩⟩
private def m2Q_3_1 : Ser2Q :=
  ⟨⟨(-5 / 4), (-17 / 4), (-13 / 4), (-3 / 4)⟩, ⟨(16970 / 8067), (122861 / 16134), (90625 / 16134), (6649 / 8067)⟩⟩
private def m2Q_2_2 : Ser2Q :=
  ⟨⟨(5 / 4), (17 / 4), (17 / 4), (7 / 4)⟩, ⟨(-273825 / 110249), (-872380 / 110249), (-850795 / 110249), (-335536 / 110249)⟩⟩
private def m2Q_1_3 : Ser2Q :=
  ⟨⟨(-5 / 4), (-21 / 4), (-25 / 4), (-11 / 4)⟩, ⟨(760865 / 330747), (3437230 / 330747), (4178015 / 330747), (1819309 / 330747)⟩⟩
private def m2Q_0_4 : Ser2Q :=
  ⟨⟨(9 / 4), (33 / 4), (37 / 4), (15 / 4)⟩, ⟨(-1738058 / 330747), (-6195574 / 330747), (-6782798 / 330747), (-2675734 / 330747)⟩⟩

private lemma eq_m2Q_2_0 : toSer2Q (xSer ^ 2) = m2Q_2_0 := by
  rw [sq, toSer2Q_mul]
  apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, xSer, uSer, m2Q_2_0, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
private lemma eq_m2Q_1_1 : toSer2Q (xSer * zSer) = m2Q_1_1 := by
  rw [toSer2Q_mul, toSer2Q_zSer]
  apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, xSer, uSer, z2Q, m2Q_1_1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
private lemma eq_m2Q_0_2 : toSer2Q (zSer ^ 2) = m2Q_0_2 := by
  rw [sq, toSer2Q_mul, toSer2Q_zSer]
  apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, z2Q, m2Q_0_2, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
private lemma eq_m2Q_3_0 : toSer2Q (xSer ^ 3) = m2Q_3_0 := by
  rw [pow_succ, toSer2Q_mul, eq_m2Q_2_0]
  apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, xSer, uSer, m2Q_2_0, m2Q_3_0, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
private lemma eq_m2Q_2_1 : toSer2Q (xSer ^ 2 * zSer) = m2Q_2_1 := by
  rw [toSer2Q_mul, eq_m2Q_2_0, toSer2Q_zSer]
  apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, m2Q_2_0, z2Q, m2Q_2_1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
private lemma eq_m2Q_1_2 : toSer2Q (xSer * zSer ^ 2) = m2Q_1_2 := by
  rw [toSer2Q_mul, eq_m2Q_0_2]
  apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, xSer, uSer, m2Q_0_2, m2Q_1_2, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
private lemma eq_m2Q_0_3 : toSer2Q (zSer ^ 3) = m2Q_0_3 := by
  rw [pow_succ, toSer2Q_mul, eq_m2Q_0_2, toSer2Q_zSer]
  apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, m2Q_0_2, z2Q, m2Q_0_3, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
private lemma eq_m2Q_4_0 : toSer2Q (xSer ^ 4) = m2Q_4_0 := by
  rw [pow_succ, toSer2Q_mul, eq_m2Q_3_0]
  apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, xSer, uSer, m2Q_3_0, m2Q_4_0, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
private lemma eq_m2Q_3_1 : toSer2Q (xSer ^ 3 * zSer) = m2Q_3_1 := by
  rw [toSer2Q_mul, eq_m2Q_3_0, toSer2Q_zSer]
  apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, m2Q_3_0, z2Q, m2Q_3_1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
private lemma eq_m2Q_2_2 : toSer2Q (xSer ^ 2 * zSer ^ 2) = m2Q_2_2 := by
  rw [toSer2Q_mul, eq_m2Q_2_0, eq_m2Q_0_2]
  apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, m2Q_2_0, m2Q_0_2, m2Q_2_2, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
private lemma eq_m2Q_1_3 : toSer2Q (xSer * zSer ^ 3) = m2Q_1_3 := by
  rw [toSer2Q_mul, eq_m2Q_0_3]
  apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, xSer, uSer, m2Q_0_3, m2Q_1_3, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
private lemma eq_m2Q_0_4 : toSer2Q (zSer ^ 4) = m2Q_0_4 := by
  rw [pow_succ, toSer2Q_mul, eq_m2Q_0_3, toSer2Q_zSer]
  apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, m2Q_0_3, z2Q, m2Q_0_4, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private lemma pEtaNum0_at_one {R : Type*} [CommRing R] (x z : R) :
    pEtaNum0 x 1 z =
      ((2195767 : ℕ) : R) * x ^ 3 - ((319774 : ℕ) : R) * (x ^ 3 * z) + ((6587301 : ℕ) : R) * x ^ 2
      + ((5627979 : ℕ) : R) * (x ^ 2 * z) - ((959322 : ℕ) : R) * (x ^ 2 * z ^ 2) + ((6587301 : ℕ) : R) * x
      + ((12215280 : ℕ) : R) * (x * z) + ((4668657 : ℕ) : R) * (x * z ^ 2) + ((7446210 : ℕ) : R) * (x * z ^ 3)
      + ((2585467 : ℕ) : R) * 1 - ((39942469 : ℕ) : R) * z + ((121830111 : ℕ) : R) * z ^ 2
      - ((177737285 : ℕ) : R) * z ^ 3 + ((35404610 : ℕ) : R) * z ^ 4 := by
  unfold pEtaNum0; push_cast; ring

private lemma pEtaNum1_at_one {R : Type*} [CommRing R] (x z : R) :
    pEtaNum1 x 1 z =
      -(((2195767 : ℕ) : R) * x ^ 4) - ((6587301 : ℕ) : R) * x ^ 3 - ((3915678 : ℕ) : R) * (x ^ 3 * z)
      - ((6587301 : ℕ) : R) * x ^ 2 - ((5159733 : ℕ) : R) * (x ^ 2 * z) + ((1427568 : ℕ) : R) * (x ^ 2 * z ^ 2)
      - ((2195767 : ℕ) : R) * x + ((1427568 : ℕ) : R) * (x * z) + ((9442437 : ℕ) : R) * (x * z ^ 2)
      - ((89898403 : ℕ) : R) * (x * z ^ 3) + ((9861698 : ℕ) : R) * 1 - ((34553249 : ℕ) : R) * z
      + ((69544005 : ℕ) : R) * z ^ 2 - ((64048879 : ℕ) : R) * z ^ 3 + ((48806410 : ℕ) : R) * z ^ 4 := by
  unfold pEtaNum1; push_cast; ring

private lemma pEtaNum2_at_one {R : Type*} [CommRing R] (x z : R) :
    pEtaNum2 x 1 z =
      ((319774 : ℕ) : R) * x ^ 4 - ((1712301 : ℕ) : R) * x ^ 3 + ((959322 : ℕ) : R) * (x ^ 3 * z)
      - ((7055547 : ℕ) : R) * x ^ 2 - ((6096225 : ℕ) : R) * (x ^ 2 * z) + ((959322 : ℕ) : R) * (x ^ 2 * z ^ 2)
      - ((7695095 : ℕ) : R) * x - ((15070416 : ℕ) : R) * (x * z) - ((7055547 : ℕ) : R) * (x * z ^ 2)
      - ((122831687 : ℕ) : R) * (x * z ^ 3) - ((4651337 : ℕ) : R) * 1 + ((3621563 : ℕ) : R) * z
      + ((754815 : ℕ) : R) * z ^ 2 - ((85383605 : ℕ) : R) * z ^ 3 + ((188389619 : ℕ) : R) * z ^ 4 := by
  unfold pEtaNum2; push_cast; ring

private lemma ser2Q_natCast_mul (n : ℕ) (a : Ser2Q) :
    ((n : ℕ) : Ser2Q) * a =
      ⟨⟨(n : ℚ) * a.s0.c0, (n : ℚ) * a.s0.c1, (n : ℚ) * a.s0.c2, (n : ℚ) * a.s0.c3⟩,
       ⟨(n : ℚ) * a.s1.c0, (n : ℚ) * a.s1.c1, (n : ℚ) * a.s1.c2, (n : ℚ) * a.s1.c3⟩⟩ := by
  apply Ser2Q.ext <;> apply AInf.ext <;>
    simp [AInf.ofRat, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3]

private lemma etaSer_s0_s1 (j : Fin 3) :
    (etaSer j).s0 = eta2_s0 j ∧ (etaSer j).s1 = eta2_s1 j := by
  have hmk : ∀ (f : Ser5) (a0 a1 : AInf), toSer2Q f = ⟨a0, a1⟩ → f.s0 = a0 ∧ f.s1 = a1 :=
    fun _ _ _ h => ⟨congrArg Ser2Q.s0 h, congrArg Ser2Q.s1 h⟩
  apply hmk
  fin_cases j
  · have hp : toSer2Q (pEtaNum0 xSer ySer zSer) =
        ⟨⟨411648507, 1066132575, 931039299, 289824957⟩,
         ⟨(-75278457165984 / 110249), (-196797560356236 / 110249), (-178310214666906 / 110249), (-59281243366296 / 110249)⟩⟩ := by
      change toSer2Q (pEtaNum0 xSer 1 zSer) = _
      rw [pEtaNum0_at_one xSer zSer]
      simp only [map_add, map_sub, map_mul, map_one, map_natCast]
      rw [show toSer2Q (xSer ^ 3) * toSer2Q zSer = m2Q_3_1 by rw [← map_mul]; exact eq_m2Q_3_1,
        show toSer2Q (xSer ^ 2) * toSer2Q (zSer ^ 2) = m2Q_2_2 by rw [← map_mul]; exact eq_m2Q_2_2,
        show toSer2Q (xSer ^ 2) * toSer2Q zSer = m2Q_2_1 by rw [← map_mul]; exact eq_m2Q_2_1,
        show toSer2Q xSer * toSer2Q (zSer ^ 3) = m2Q_1_3 by rw [← map_mul]; exact eq_m2Q_1_3,
        show toSer2Q xSer * toSer2Q (zSer ^ 2) = m2Q_1_2 by rw [← map_mul]; exact eq_m2Q_1_2,
        show toSer2Q xSer * toSer2Q zSer = m2Q_1_1 by rw [← map_mul]; exact eq_m2Q_1_1,
        eq_m2Q_3_0, eq_m2Q_2_0, eq_m2Q_0_2, eq_m2Q_0_3, eq_m2Q_0_4, toSer2Q_zSer]
      simp only [ser2Q_natCast_mul]
      apply Ser2Q.ext <;> apply AInf.ext <;>
        simp [xSer, uSer, z2Q, m2Q_3_0, m2Q_3_1, m2Q_2_0, m2Q_2_1, m2Q_2_2,
          m2Q_1_1, m2Q_1_2, m2Q_1_3, m2Q_0_2, m2Q_0_3, m2Q_0_4] <;> norm_num
    change toSer2Q (Ser5.ofRat (1 / (etaDen : ℚ)) * pEtaNum0 xSer ySer zSer * invDQSer) = _
    rw [toSer2Q_mul, toSer2Q_mul, hp]
    apply Ser2Q.ext <;> apply AInf.ext <;>
      simp [ser2Q_mul, Ser5.ofRat, Ser5.ofAInf, AInf.ofRat, etaDen, invDQSer, eta2_s0, eta2_s1,
        AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
  · have hp : toSer2Q (pEtaNum1 xSer ySer zSer) =
        ⟨⟨404129606, 1259603282, 1302701566, 508292338⟩,
         ⟨(-231383915988847 / 330747), (-788317080055808 / 330747), (-850373565617917 / 330747), (-336854711753495 / 330747)⟩⟩ := by
      change toSer2Q (pEtaNum1 xSer 1 zSer) = _
      rw [pEtaNum1_at_one xSer zSer]
      simp only [map_add, map_sub, map_neg, map_mul, map_one, map_natCast]
      rw [show toSer2Q (xSer ^ 3) * toSer2Q zSer = m2Q_3_1 by rw [← map_mul]; exact eq_m2Q_3_1,
        show toSer2Q (xSer ^ 2) * toSer2Q (zSer ^ 2) = m2Q_2_2 by rw [← map_mul]; exact eq_m2Q_2_2,
        show toSer2Q (xSer ^ 2) * toSer2Q zSer = m2Q_2_1 by rw [← map_mul]; exact eq_m2Q_2_1,
        show toSer2Q xSer * toSer2Q (zSer ^ 3) = m2Q_1_3 by rw [← map_mul]; exact eq_m2Q_1_3,
        show toSer2Q xSer * toSer2Q (zSer ^ 2) = m2Q_1_2 by rw [← map_mul]; exact eq_m2Q_1_2,
        show toSer2Q xSer * toSer2Q zSer = m2Q_1_1 by rw [← map_mul]; exact eq_m2Q_1_1,
        eq_m2Q_4_0, eq_m2Q_3_0, eq_m2Q_2_0, eq_m2Q_0_2, eq_m2Q_0_3, eq_m2Q_0_4, toSer2Q_zSer]
      simp only [ser2Q_natCast_mul]
      apply Ser2Q.ext <;> apply AInf.ext <;>
        simp [xSer, uSer, z2Q, m2Q_4_0, m2Q_3_0, m2Q_3_1, m2Q_2_0, m2Q_2_1, m2Q_2_2,
          m2Q_1_1, m2Q_1_2, m2Q_1_3, m2Q_0_2, m2Q_0_3, m2Q_0_4] <;> norm_num
    change toSer2Q (Ser5.ofRat (1 / (etaDen : ℚ)) * pEtaNum1 xSer ySer zSer * invDQSer) = _
    rw [toSer2Q_mul, toSer2Q_mul, hp]
    apply Ser2Q.ext <;> apply AInf.ext <;>
      simp [ser2Q_mul, Ser5.ofRat, Ser5.ofAInf, AInf.ofRat, etaDen, invDQSer, eta2_s0, eta2_s1,
        AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
  · have hp : toSer2Q (pEtaNum2 xSer ySer zSer) =
        ⟨⟨655681489, 2454798409, 2769206237, 1127839571⟩,
         ⟨(-475204440783131 / 330747), (-1739343928785226 / 330747), (-1927940036216621 / 330747), (-772401404221303 / 330747)⟩⟩ := by
      change toSer2Q (pEtaNum2 xSer 1 zSer) = _
      rw [pEtaNum2_at_one xSer zSer]
      simp only [map_add, map_sub, map_mul, map_one, map_natCast]
      rw [show toSer2Q (xSer ^ 3) * toSer2Q zSer = m2Q_3_1 by rw [← map_mul]; exact eq_m2Q_3_1,
        show toSer2Q (xSer ^ 2) * toSer2Q (zSer ^ 2) = m2Q_2_2 by rw [← map_mul]; exact eq_m2Q_2_2,
        show toSer2Q (xSer ^ 2) * toSer2Q zSer = m2Q_2_1 by rw [← map_mul]; exact eq_m2Q_2_1,
        show toSer2Q xSer * toSer2Q (zSer ^ 3) = m2Q_1_3 by rw [← map_mul]; exact eq_m2Q_1_3,
        show toSer2Q xSer * toSer2Q (zSer ^ 2) = m2Q_1_2 by rw [← map_mul]; exact eq_m2Q_1_2,
        show toSer2Q xSer * toSer2Q zSer = m2Q_1_1 by rw [← map_mul]; exact eq_m2Q_1_1,
        eq_m2Q_4_0, eq_m2Q_3_0, eq_m2Q_2_0, eq_m2Q_0_2, eq_m2Q_0_3, eq_m2Q_0_4, toSer2Q_zSer]
      simp only [ser2Q_natCast_mul]
      apply Ser2Q.ext <;> apply AInf.ext <;>
        simp [xSer, uSer, z2Q, m2Q_4_0, m2Q_3_0, m2Q_3_1, m2Q_2_0, m2Q_2_1, m2Q_2_2,
          m2Q_1_1, m2Q_1_2, m2Q_1_3, m2Q_0_2, m2Q_0_3, m2Q_0_4] <;> norm_num
    change toSer2Q (Ser5.ofRat (1 / (etaDen : ℚ)) * pEtaNum2 xSer ySer zSer * invDQSer) = _
    rw [toSer2Q_mul, toSer2Q_mul, hp]
    apply Ser2Q.ext <;> apply AInf.ext <;>
      simp [ser2Q_mul, Ser5.ofRat, Ser5.ofAInf, AInf.ofRat, etaDen, invDQSer, eta2_s0, eta2_s1,
        AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private lemma infMon3_eqs :
    ser2Q_mul m2Q_0_3 idQ2Q = ⟨infMon3_0_0_3_s0, infMon3_0_0_3_s1⟩ ∧
    ser2Q_mul m2Q_0_2 idQ2Q = ⟨infMon3_0_1_2_s0, infMon3_0_1_2_s1⟩ ∧
    ser2Q_mul z2Q idQ2Q = ⟨infMon3_0_2_1_s0, infMon3_0_2_1_s1⟩ ∧
    idQ2Q = ⟨infMon3_0_3_0_s0, infMon3_0_3_0_s1⟩ ∧
    ser2Q_mul m2Q_1_2 idQ2Q = ⟨infMon3_1_0_2_s0, infMon3_1_0_2_s1⟩ ∧
    ser2Q_mul m2Q_1_1 idQ2Q = ⟨infMon3_1_1_1_s0, infMon3_1_1_1_s1⟩ ∧
    ser2Q_mul x2Q idQ2Q = ⟨infMon3_1_2_0_s0, infMon3_1_2_0_s1⟩ ∧
    ser2Q_mul m2Q_2_1 idQ2Q = ⟨infMon3_2_0_1_s0, infMon3_2_0_1_s1⟩ ∧
    ser2Q_mul m2Q_2_0 idQ2Q = ⟨infMon3_2_1_0_s0, infMon3_2_1_0_s1⟩ ∧
    ser2Q_mul m2Q_3_0 idQ2Q = ⟨infMon3_3_0_0_s0, infMon3_3_0_0_s1⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, idQ2Q, invDQSer, m2Q_0_3, infMon3_0_0_3_s0, infMon3_0_0_3_s1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
  · apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, idQ2Q, invDQSer, m2Q_0_2, infMon3_0_1_2_s0, infMon3_0_1_2_s1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
  · apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, idQ2Q, invDQSer, z2Q, infMon3_0_2_1_s0, infMon3_0_2_1_s1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
  · apply Ser2Q.ext <;> apply AInf.ext <;> simp [idQ2Q, invDQSer, infMon3_0_3_0_s0, infMon3_0_3_0_s1]
  · apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, idQ2Q, invDQSer, m2Q_1_2, infMon3_1_0_2_s0, infMon3_1_0_2_s1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
  · apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, idQ2Q, invDQSer, m2Q_1_1, infMon3_1_1_1_s0, infMon3_1_1_1_s1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
  · apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, x2Q, idQ2Q, xSer, uSer, invDQSer, infMon3_1_2_0_s0, infMon3_1_2_0_s1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
  · apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, idQ2Q, invDQSer, m2Q_2_1, infMon3_2_0_1_s0, infMon3_2_0_1_s1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
  · apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, idQ2Q, invDQSer, m2Q_2_0, infMon3_2_1_0_s0, infMon3_2_1_0_s1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num
  · apply Ser2Q.ext <;> apply AInf.ext <;> simp [ser2Q_mul, idQ2Q, invDQSer, m2Q_3_0, infMon3_3_0_0_s0, infMon3_3_0_0_s1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private def stepB_N0_c0 (x1 y1 z1 : ℚ_[7]) : ℚ_[7] :=
    (148457 / 661494) * x1 ^ 3 + (189965 / 661494) * x1 ^ 2 * y1 - (389057 / 661494) * x1 ^ 2 * z1
    - (1548155 / 661494) * x1 * y1 ^ 2 + (543680 / 330747) * x1 * y1 * z1 - x1 * z1 ^ 2
    + (343885 / 661494) * y1 ^ 3 - (1093375 / 661494) * y1 ^ 2 * z1
    + (395480 / 330747) * y1 * z1 ^ 2 - (98870 / 330747) * z1 ^ 3
private def stepB_N1_c0 (x1 y1 z1 : ℚ_[7]) : ℚ_[7] :=
    -(23931832181 / 437574312036) * x1 ^ 3 + (215593573759 / 437574312036) * x1 ^ 2 * y1
    - (79959560989 / 437574312036) * x1 ^ 2 * z1 - (184669084219 / 437574312036) * x1 * y1 ^ 2
    + (212189450107 / 218787156018) * x1 * y1 * z1 - (117199343035 / 437574312036) * y1 ^ 3
    + (332685095605 / 437574312036) * y1 ^ 2 * z1 - (44622573376 / 109393578009) * y1 * z1 ^ 2
    + (11155643344 / 109393578009) * z1 ^ 3
private def stepB_N0_c1 (x1 y1 z1 : ℚ_[7]) : ℚ_[7] :=
    (543403 / 661494) * x1 ^ 3 + (812653 / 661494) * x1 ^ 2 * y1
    - (2163961 / 661494) * x1 ^ 2 * z1 - (1324370 / 330747) * x1 * y1 ^ 2
    + (902260 / 330747) * x1 * y1 * z1 + (535079 / 661494) * y1 ^ 3
    - (902405 / 661494) * y1 ^ 2 * z1 - (566903 / 330747) * y1 * z1 ^ 2
    + (448825 / 661494) * z1 ^ 3
private def stepB_N1_c1 (x1 y1 z1 : ℚ_[7]) : ℚ_[7] :=
    -(16109013919 / 109393578009) * x1 ^ 3 + (153291721765 / 218787156018) * x1 ^ 2 * y1
    - (13143371108 / 109393578009) * x1 ^ 2 * z1 - (81541382963 / 109393578009) * x1 * y1 ^ 2
    + (116566092676 / 109393578009) * x1 * y1 * z1 - (30938276231 / 109393578009) * y1 ^ 3
    + (247360148671 / 218787156018) * y1 ^ 2 * z1 - (52401887642 / 109393578009) * y1 * z1 ^ 2
    + (26200943821 / 218787156018) * z1 ^ 3
private def stepB_N0_c2 (x1 y1 z1 : ℚ_[7]) : ℚ_[7] :=
    (48076 / 330747) * x1 ^ 3 + (328420 / 330747) * x1 ^ 2 * y1 - (134473 / 330747) * x1 ^ 2 * z1
    - (753599 / 661494) * x1 * y1 ^ 2 - (237712 / 330747) * x1 * y1 * z1
    + (32159 / 330747) * y1 ^ 3 + (161134 / 330747) * y1 ^ 2 * z1
    - (192382 / 330747) * y1 * z1 ^ 2 + (96191 / 661494) * z1 ^ 3
private def stepB_N1_c2 (x1 y1 z1 : ℚ_[7]) : ℚ_[7] :=
    -(37538397875 / 437574312036) * x1 ^ 3 + (15290312599 / 437574312036) * x1 ^ 2 * y1
    + (50991497921 / 437574312036) * x1 ^ 2 * z1 - (65998344229 / 437574312036) * x1 * y1 ^ 2
    - (38302750163 / 218787156018) * x1 * y1 * z1 + (2860088207 / 437574312036) * y1 ^ 3
    + (38334904669 / 437574312036) * y1 ^ 2 * z1 + (19588281374 / 109393578009) * y1 * z1 ^ 2
    - (9794140687 / 218787156018) * z1 ^ 3
private def stepB_N0_c3 (x1 y1 z1 : ℚ_[7]) : ℚ_[7] :=
    -(85000 / 330747) * x1 ^ 3 - (236344 / 330747) * x1 ^ 2 * y1 + (311668 / 330747) * x1 ^ 2 * z1
    + (492634 / 330747) * x1 * y1 ^ 2 - (126128 / 330747) * x1 * y1 * z1
    - (72764 / 330747) * y1 ^ 3 + (98720 / 330747) * y1 ^ 2 * z1 + (139912 / 330747) * y1 * z1 ^ 2
    - (34978 / 330747) * z1 ^ 3
private def stepB_N1_c3 (x1 y1 z1 : ℚ_[7]) : ℚ_[7] :=
    (7914149945 / 109393578009) * x1 ^ 3 - (21513107389 / 109393578009) * x1 ^ 2 * y1
    - (678284243 / 109393578009) * x1 ^ 2 * z1 + (26470387567 / 109393578009) * x1 * y1 ^ 2
    - (26178474350 / 109393578009) * x1 * y1 * z1 + (10175168851 / 109393578009) * y1 ^ 3
    - (35414461183 / 109393578009) * y1 ^ 2 * z1 + (3577952056 / 109393578009) * y1 * z1 ^ 2
    - (894488014 / 109393578009) * z1 ^ 3

private def stepB_quo0 (x1 y1 z1 : ℚ_[7]) : ℚ_[7] :=
    -(130436016 / 509783) * x1 ^ 9 - (138211987167512 / 56203065967) * x1 ^ 8 * y1
    - (22930556 / 509783) * x1 ^ 8 * z1 - (734359964528236 / 56203065967) * x1 ^ 7 * y1 ^ 2
    + (130940533289454 / 56203065967) * x1 ^ 7 * y1 * z1 + (57184080 / 509783) * x1 ^ 7 * z1 ^ 2
    - (1860123473280480 / 56203065967) * x1 ^ 6 * y1 ^ 3
    + (336431034270785 / 56203065967) * x1 ^ 6 * y1 ^ 2 * z1
    - (1742259283 / 509783) * x1 ^ 6 * y1 * z1 ^ 2 + (256618028 / 509783) * x1 ^ 6 * z1 ^ 3
    - (3101559861675827 / 56203065967) * x1 ^ 5 * y1 ^ 4
    + (7346683940327 / 56203065967) * x1 ^ 5 * y1 ^ 3 * z1
    + (545060959764425 / 56203065967) * x1 ^ 5 * y1 ^ 2 * z1 ^ 2
    + (74914774132602 / 56203065967) * x1 ^ 5 * y1 * z1 ^ 3
    - (333367800 / 509783) * x1 ^ 5 * z1 ^ 4 - (4993621878444709 / 56203065967) * x1 ^ 4 * y1 ^ 5
    + (1724884437758061 / 56203065967) * x1 ^ 4 * y1 ^ 4 * z1
    + (1431603738389075 / 56203065967) * x1 ^ 4 * y1 ^ 3 * z1 ^ 2
    - (1103491464386097 / 56203065967) * x1 ^ 4 * y1 ^ 2 * z1 ^ 3
    + (1305210893 / 509783) * x1 ^ 4 * y1 * z1 ^ 4 + (33040948 / 509783) * x1 ^ 4 * z1 ^ 5
    - (6738446495287000 / 56203065967) * x1 ^ 3 * y1 ^ 6
    + (7231298236644053 / 56203065967) * x1 ^ 3 * y1 ^ 5 * z1
    - (3278284978408366 / 56203065967) * x1 ^ 3 * y1 ^ 4 * z1 ^ 2
    - (168212728501198 / 56203065967) * x1 ^ 3 * y1 ^ 3 * z1 ^ 3
    + (5913646917 / 509783) * x1 ^ 3 * y1 ^ 2 * z1 ^ 4
    - (1739257158 / 509783) * x1 ^ 3 * y1 * z1 ^ 5 + (141161572 / 509783) * x1 ^ 3 * z1 ^ 6
    - (5899992899308693 / 56203065967) * x1 ^ 2 * y1 ^ 7
    + (9774657172452598 / 56203065967) * x1 ^ 2 * y1 ^ 6 * z1
    - (9348848763863748 / 56203065967) * x1 ^ 2 * y1 ^ 5 * z1 ^ 2
    + (5097839675311994 / 56203065967) * x1 ^ 2 * y1 ^ 4 * z1 ^ 3
    - (13902024971 / 509783) * x1 ^ 2 * y1 ^ 3 * z1 ^ 4
    + (1126367356 / 509783) * x1 ^ 2 * y1 ^ 2 * z1 ^ 5
    + (362531243 / 509783) * x1 ^ 2 * y1 * z1 ^ 6 - (61562740 / 509783) * x1 ^ 2 * z1 ^ 7
    - (2934632594961579 / 56203065967) * x1 * y1 ^ 8
    + (5807896694441924 / 56203065967) * x1 * y1 ^ 7 * z1
    - (7339538965601171 / 56203065967) * x1 * y1 ^ 6 * z1 ^ 2
    + (6120761914649630 / 56203065967) * x1 * y1 ^ 5 * z1 ^ 3
    - (32152787553 / 509783) * x1 * y1 ^ 4 * z1 ^ 4
    + (12284229852 / 509783) * x1 * y1 ^ 3 * z1 ^ 5 - (2766099002 / 509783) * x1 * y1 ^ 2 * z1 ^ 6
    + (298922576 / 509783) * x1 * y1 * z1 ^ 7 - (9347636 / 509783) * x1 * z1 ^ 8
    - (649310143479670 / 56203065967) * y1 ^ 9 + (1339963169924320 / 56203065967) * y1 ^ 8 * z1
    - (1940198110050371 / 56203065967) * y1 ^ 7 * z1 ^ 2
    + (2052041405486979 / 56203065967) * y1 ^ 6 * z1 ^ 3
    - (14530969788 / 509783) * y1 ^ 5 * z1 ^ 4 + (8286644984 / 509783) * y1 ^ 4 * z1 ^ 5
    - (3449872029 / 509783) * y1 ^ 3 * z1 ^ 6 + (983525560 / 509783) * y1 ^ 2 * z1 ^ 7
    - (164760903 / 509783) * y1 * z1 ^ 8 + (11767856 / 509783) * z1 ^ 9
private def stepB_quo1 (x1 y1 z1 : ℚ_[7]) : ℚ_[7] :=
    -(959077960 / 1529349) * x1 ^ 9 - (3133701843790402 / 505827593703) * x1 ^ 8 * y1
    + (1290329314 / 1529349) * x1 ^ 8 * z1 - (3946864207761883 / 168609197901) * x1 ^ 7 * y1 ^ 2
    + (658708919727934 / 505827593703) * x1 ^ 7 * y1 * z1
    - (2864171341 / 1529349) * x1 ^ 7 * z1 ^ 2
    - (8553374554748305 / 168609197901) * x1 ^ 6 * y1 ^ 3
    + (557003555030336 / 168609197901) * x1 ^ 6 * y1 ^ 2 * z1
    + (10006530047 / 1529349) * x1 ^ 6 * y1 * z1 ^ 2 + (1138612997 / 509783) * x1 ^ 6 * z1 ^ 3
    - (11517294987929785 / 168609197901) * x1 ^ 5 * y1 ^ 4
    + (1263718510037574 / 56203065967) * x1 ^ 5 * y1 ^ 3 * z1
    + (9973047225233371 / 505827593703) * x1 ^ 5 * y1 ^ 2 * z1 ^ 2
    - (5597013323446108 / 505827593703) * x1 ^ 5 * y1 * z1 ^ 3
    - (1270553441 / 1529349) * x1 ^ 5 * z1 ^ 4
    - (35652773779401007 / 505827593703) * x1 ^ 4 * y1 ^ 5
    + (32673375995836387 / 505827593703) * x1 ^ 4 * y1 ^ 4 * z1
    - (6553575279700486 / 505827593703) * x1 ^ 4 * y1 ^ 3 * z1 ^ 2
    - (7881700596484292 / 505827593703) * x1 ^ 4 * y1 ^ 2 * z1 ^ 3
    + (4457096559 / 509783) * x1 ^ 4 * y1 * z1 ^ 4 - (1097916616 / 1529349) * x1 ^ 4 * z1 ^ 5
    - (12591967895240569 / 168609197901) * x1 ^ 3 * y1 ^ 6
    + (6216906531920065 / 56203065967) * x1 ^ 3 * y1 ^ 5 * z1
    - (44932288935151249 / 505827593703) * x1 ^ 3 * y1 ^ 4 * z1 ^ 2
    + (18721737009967837 / 505827593703) * x1 ^ 3 * y1 ^ 3 * z1 ^ 3
    - (2188608010 / 509783) * x1 ^ 3 * y1 ^ 2 * z1 ^ 4
    - (1624800965 / 509783) * x1 ^ 3 * y1 * z1 ^ 5 + (1056897845 / 1529349) * x1 ^ 3 * z1 ^ 6
    - (11378034489372844 / 168609197901) * x1 ^ 2 * y1 ^ 7
    + (58342065431103827 / 505827593703) * x1 ^ 2 * y1 ^ 6 * z1
    - (63224243458768295 / 505827593703) * x1 ^ 2 * y1 ^ 5 * z1 ^ 2
    + (45905086434800210 / 505827593703) * x1 ^ 2 * y1 ^ 4 * z1 ^ 3
    - (22359177810 / 509783) * x1 ^ 2 * y1 ^ 3 * z1 ^ 4
    + (6029668395 / 509783) * x1 ^ 2 * y1 ^ 2 * z1 ^ 5
    - (1555280669 / 1529349) * x1 ^ 2 * y1 * z1 ^ 6 - (55860977 / 509783) * x1 ^ 2 * z1 ^ 7
    - (6104878458863096 / 168609197901) * x1 * y1 ^ 8
    + (32687212165798018 / 505827593703) * x1 * y1 ^ 7 * z1
    - (40288481162065730 / 505827593703) * x1 * y1 ^ 6 * z1 ^ 2
    + (36245509729779521 / 505827593703) * x1 * y1 ^ 5 * z1 ^ 3
    - (72562870199 / 1529349) * x1 * y1 ^ 4 * z1 ^ 4
    + (34237075669 / 1529349) * x1 * y1 ^ 3 * z1 ^ 5
    - (3641412991 / 509783) * x1 * y1 ^ 2 * z1 ^ 6 + (1938118571 / 1529349) * x1 * y1 * z1 ^ 7
    - (43357469 / 509783) * x1 * z1 ^ 8 - (4190717084654590 / 505827593703) * y1 ^ 9
    + (7537946241889315 / 505827593703) * y1 ^ 8 * z1
    - (10032255224445937 / 505827593703) * y1 ^ 7 * z1 ^ 2
    + (10274988499771888 / 505827593703) * y1 ^ 6 * z1 ^ 3
    - (24618002845 / 1529349) * y1 ^ 5 * z1 ^ 4 + (15232320883 / 1529349) * y1 ^ 4 * z1 ^ 5
    - (7083781223 / 1529349) * y1 ^ 3 * z1 ^ 6 + (2399846270 / 1529349) * y1 ^ 2 * z1 ^ 7
    - (525793303 / 1529349) * y1 * z1 ^ 8 + (52377706 / 1529349) * z1 ^ 9
private def stepB_quo2 (x1 y1 z1 : ℚ_[7]) : ℚ_[7] :=
    -(2746281848 / 1529349) * x1 ^ 9 - (8178350618163722 / 505827593703) * x1 ^ 8 * y1
    + (1609822874 / 1529349) * x1 ^ 8 * z1 - (9517847418868001 / 168609197901) * x1 ^ 7 * y1 ^ 2
    + (1976806030899233 / 505827593703) * x1 ^ 7 * y1 * z1
    - (4054925288 / 1529349) * x1 ^ 7 * z1 ^ 2
    - (18551522304114710 / 168609197901) * x1 ^ 6 * y1 ^ 3
    + (2218350716101246 / 168609197901) * x1 ^ 6 * y1 ^ 2 * z1
    + (20961736012 / 1529349) * x1 ^ 6 * y1 * z1 ^ 2 + (2698820960 / 509783) * x1 ^ 6 * z1 ^ 3
    - (22002296613592271 / 168609197901) * x1 ^ 5 * y1 ^ 4
    + (3309855626414899 / 56203065967) * x1 ^ 5 * y1 ^ 3 * z1
    + (20203623341574392 / 505827593703) * x1 ^ 5 * y1 ^ 2 * z1 ^ 2
    - (12289789587381506 / 505827593703) * x1 ^ 5 * y1 * z1 ^ 3
    - (5257851796 / 1529349) * x1 ^ 5 * z1 ^ 4
    - (43486270400472476 / 505827593703) * x1 ^ 4 * y1 ^ 5
    + (66386296225199270 / 505827593703) * x1 ^ 4 * y1 ^ 4 * z1
    - (16342125984548432 / 505827593703) * x1 ^ 4 * y1 ^ 3 * z1 ^ 2
    - (19595339932024534 / 505827593703) * x1 ^ 4 * y1 ^ 2 * z1 ^ 3
    + (11223880928 / 509783) * x1 ^ 4 * y1 * z1 ^ 4 - (1555741571 / 1529349) * x1 ^ 4 * z1 ^ 5
    - (3318893957228624 / 168609197901) * x1 ^ 3 * y1 ^ 6
    + (8209403236701510 / 56203065967) * x1 ^ 3 * y1 ^ 5 * z1
    - (83862230515200404 / 505827593703) * x1 ^ 3 * y1 ^ 4 * z1 ^ 2
    + (40557758126660237 / 505827593703) * x1 ^ 3 * y1 ^ 3 * z1 ^ 3
    - (2633954252 / 509783) * x1 ^ 3 * y1 ^ 2 * z1 ^ 4
    - (5495606568 / 509783) * x1 ^ 3 * y1 * z1 ^ 5 + (3055710892 / 1529349) * x1 ^ 3 * z1 ^ 6
    + (1413714293966608 / 168609197901) * x1 ^ 2 * y1 ^ 7
    + (44923818230294692 / 505827593703) * x1 ^ 2 * y1 ^ 6 * z1
    - (89986943856132976 / 505827593703) * x1 ^ 2 * y1 ^ 5 * z1 ^ 2
    + (90995227422023482 / 505827593703) * x1 ^ 2 * y1 ^ 4 * z1 ^ 3
    - (51665070796 / 509783) * x1 ^ 2 * y1 ^ 3 * z1 ^ 4
    + (14128268266 / 509783) * x1 ^ 2 * y1 ^ 2 * z1 ^ 5
    - (2068220542 / 1529349) * x1 ^ 2 * y1 * z1 ^ 6 - (276127140 / 509783) * x1 ^ 2 * z1 ^ 7
    + (850709096583221 / 168609197901) * x1 * y1 ^ 8
    + (15140187065384417 / 505827593703) * x1 * y1 ^ 7 * z1
    - (41827335843113128 / 505827593703) * x1 * y1 ^ 6 * z1 ^ 2
    + (59486688839820799 / 505827593703) * x1 * y1 ^ 5 * z1 ^ 3
    - (153867204046 / 1529349) * x1 * y1 ^ 4 * z1 ^ 4
    + (85670722460 / 1529349) * x1 * y1 ^ 3 * z1 ^ 5
    - (10027884610 / 509783) * x1 * y1 ^ 2 * z1 ^ 6 + (5332124803 / 1529349) * x1 * y1 * z1 ^ 7
    - (102437816 / 509783) * x1 * z1 ^ 8 + (228784103394490 / 505827593703) * y1 ^ 9
    + (2395959555851285 / 505827593703) * y1 ^ 8 * z1
    - (7543424777913668 / 505827593703) * y1 ^ 7 * z1 ^ 2
    + (13401043124972342 / 505827593703) * y1 ^ 6 * z1 ^ 3
    - (44262198386 / 1529349) * y1 ^ 5 * z1 ^ 4 + (34513784225 / 1529349) * y1 ^ 4 * z1 ^ 5
    - (18977458006 / 1529349) * y1 ^ 3 * z1 ^ 6 + (7363465099 / 1529349) * y1 ^ 2 * z1 ^ 7
    - (1789345580 / 1529349) * y1 * z1 ^ 8 + (190394069 / 1529349) * z1 ^ 9

private def adj2_c0 (x y : ℚ_[7]) : ℚ_[7] := 16 * x ^ 6 + 8 * x ^ 5 * y - 103 * x ^ 4 * y ^ 2 - 162 * x ^ 3 * y ^ 3 + 195 * x ^ 2 * y ^ 4 + 452 * x * y ^ 5 + 224 * y ^ 6
private def adj2_c1 (x y : ℚ_[7]) : ℚ_[7] := 32 * x ^ 5 * y + 16 * x ^ 4 * y ^ 2 - 206 * x ^ 3 * y ^ 3 + 16 * x ^ 2 * y ^ 4 + 378 * x * y ^ 5 + 226 * y ^ 6
private def adj2_c2 (x y : ℚ_[7]) : ℚ_[7] := 48 * x ^ 4 * y ^ 2 + 24 * x ^ 3 * y ^ 3 - 49 * x ^ 2 * y ^ 4 - 26 * x * y ^ 5 + 3 * y ^ 6
private def adj2_c3 (x y : ℚ_[7]) : ℚ_[7] := 64 * x ^ 3 * y ^ 3 + 12 * x ^ 2 * y ^ 4 - 104 * x * y ^ 5 - 68 * y ^ 6

private def adj3_c0 (x y : ℚ_[7]) : ℚ_[7] := -64 * x ^ 9 - 48 * x ^ 8 * y + 612 * x ^ 7 * y ^ 2 + 1127 * x ^ 6 * y ^ 3 - 2541 * x ^ 5 * y ^ 4 - 6120 * x ^ 4 * y ^ 5 + 228 * x ^ 3 * y ^ 6 + 9357 * x ^ 2 * y ^ 7 + 8691 * x * y ^ 8 + 2678 * y ^ 9
private def adj3_c1 (x y : ℚ_[7]) : ℚ_[7] := -192 * x ^ 8 * y - 144 * x ^ 7 * y ^ 2 + 1836 * x ^ 6 * y ^ 3 - 699 * x ^ 5 * y ^ 4 - 7335 * x ^ 4 * y ^ 5 - 2762 * x ^ 3 * y ^ 6 + 8238 * x ^ 2 * y ^ 7 + 9009 * x * y ^ 8 + 2897 * y ^ 9
private def adj3_c2 (x y : ℚ_[7]) : ℚ_[7] := -384 * x ^ 7 * y ^ 2 - 288 * x ^ 6 * y ^ 3 + 552 * x ^ 5 * y ^ 4 - 198 * x ^ 4 * y ^ 5 - 1304 * x ^ 3 * y ^ 6 - 696 * x ^ 2 * y ^ 7 + 102 * x * y ^ 8 + 116 * y ^ 9
private def adj3_c3 (x y : ℚ_[7]) : ℚ_[7] := -640 * x ^ 6 * y ^ 3 - 240 * x ^ 5 * y ^ 4 + 1848 * x ^ 4 * y ^ 5 + 960 * x ^ 3 * y ^ 6 - 2304 * x ^ 2 * y ^ 7 - 2712 * x * y ^ 8 - 896 * y ^ 9

private def m1adj3_c0 (x y : ℚ_[7]) : ℚ_[7] := (6327680 / 330747 : ℚ_[7]) * x ^ 9 * y + (4380160 / 110249 : ℚ_[7]) * x ^ 8 * y ^ 2 - (27165200 / 110249 : ℚ_[7]) * x ^ 7 * y ^ 3 - (289382600 / 330747 : ℚ_[7]) * x ^ 6 * y ^ 4 + (194702065 / 220498 : ℚ_[7]) * x ^ 5 * y ^ 5 + (756460985 / 220498 : ℚ_[7]) * x ^ 4 * y ^ 6 + (121398785 / 330747 : ℚ_[7]) * x ^ 3 * y ^ 7 - (537584155 / 110249 : ℚ_[7]) * x ^ 2 * y ^ 8 - (1048762955 / 220498 : ℚ_[7]) * x * y ^ 9 - (982606045 / 661494 : ℚ_[7]) * y ^ 10
private def m1adj3_c1 (x y : ℚ_[7]) : ℚ_[7] := -(14362400 / 330747 : ℚ_[7]) * x ^ 9 * y + (12251096 / 110249 : ℚ_[7]) * x ^ 8 * y ^ 2 + (32336942 / 110249 : ℚ_[7]) * x ^ 7 * y ^ 3 - (1133086253 / 661494 : ℚ_[7]) * x ^ 6 * y ^ 4 - (134501933 / 110249 : ℚ_[7]) * x ^ 5 * y ^ 5 + (861618979 / 220498 : ℚ_[7]) * x ^ 4 * y ^ 6 + (938867023 / 330747 : ℚ_[7]) * x ^ 3 * y ^ 7 - (790573075 / 220498 : ℚ_[7]) * x ^ 2 * y ^ 8 - (521546660 / 110249 : ℚ_[7]) * x * y ^ 9 - (1048762955 / 661494 : ℚ_[7]) * y ^ 10
private def m1adj3_c2 (x y : ℚ_[7]) : ℚ_[7] := -(3078112 / 330747 : ℚ_[7]) * x ^ 9 * y - (7856504 / 110249 : ℚ_[7]) * x ^ 8 * y ^ 2 + (12534202 / 110249 : ℚ_[7]) * x ^ 7 * y ^ 3 - (103591351 / 661494 : ℚ_[7]) * x ^ 6 * y ^ 4 - (238033013 / 220498 : ℚ_[7]) * x ^ 5 * y ^ 5 - (49599773 / 110249 : ℚ_[7]) * x ^ 4 * y ^ 6 + (278093582 / 330747 : ℚ_[7]) * x ^ 3 * y ^ 7 + (151566865 / 220498 : ℚ_[7]) * x ^ 2 * y ^ 8 + (14580265 / 220498 : ℚ_[7]) * x * y ^ 9 - (16037495 / 330747 : ℚ_[7]) * y ^ 10
private def m1adj3_c3 (x y : ℚ_[7]) : ℚ_[7] := (2238592 / 330747 : ℚ_[7]) * x ^ 9 * y - (3078112 / 110249 : ℚ_[7]) * x ^ 8 * y ^ 2 - (22218904 / 110249 : ℚ_[7]) * x ^ 7 * y ^ 3 + (92772722 / 330747 : ℚ_[7]) * x ^ 6 * y ^ 4 + (41097262 / 110249 : ℚ_[7]) * x ^ 5 * y ^ 5 - (127536604 / 110249 : ℚ_[7]) * x ^ 4 * y ^ 6 - (374284760 / 330747 : ℚ_[7]) * x ^ 3 * y ^ 7 + (91353010 / 110249 : ℚ_[7]) * x ^ 2 * y ^ 8 + (151223530 / 110249 : ℚ_[7]) * x * y ^ 9 + (160078220 / 330747 : ℚ_[7]) * y ^ 10

private lemma adjXY_Q7_sq (x y : ℚ_[7]) :
    adjXY_Q7 x y ^ 2 = ⟨adj2_c0 x y, adj2_c1 x y, adj2_c2 x y, adj2_c3 x y⟩ := by
  rw [sq]
  apply AInfQ7.ext <;>
    simp only [adjXY_Q7, adj2_c0, adj2_c1, adj2_c2, adj2_c3,
      AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3] <;> ring

private lemma adjXY_Q7_cube (x y : ℚ_[7]) :
    adjXY_Q7 x y ^ 3 = ⟨adj3_c0 x y, adj3_c1 x y, adj3_c2 x y, adj3_c3 x y⟩ := by
  rw [pow_succ, adjXY_Q7_sq]
  apply AInfQ7.ext <;>
    simp only [adjXY_Q7, adj2_c0, adj2_c1, adj2_c2, adj2_c3,
      adj3_c0, adj3_c1, adj3_c2, adj3_c3,
      AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3] <;> ring

private lemma m1_mul_adjXY_Q7_cube (x y : ℚ_[7]) :
    AInfQ7.scale (-y) (ofAInfQ7 xSer.s1) * adjXY_Q7 x y ^ 3 =
      ⟨m1adj3_c0 x y, m1adj3_c1 x y, m1adj3_c2 x y, m1adj3_c3 x y⟩ := by
  rw [adjXY_Q7_cube]
  apply AInfQ7.ext <;>
    simp only [AInfQ7.scale, ofAInfQ7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      xSer, uSer, adj3_c0, adj3_c1, adj3_c2, adj3_c3,
      m1adj3_c0, m1adj3_c1, m1adj3_c2, m1adj3_c3,
      AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3] <;>
    push_cast <;> ring

private def dualA0_c0 (x y : ℚ_[7]) : ℚ_[7] := (102270216 / 509783 : ℚ_[7]) * x ^ 6 + (624015472 / 509783 : ℚ_[7]) * x ^ 5 * y + (1595927312 / 509783 : ℚ_[7]) * x ^ 4 * y ^ 2 + (1835444768 / 509783 : ℚ_[7]) * x ^ 3 * y ^ 3 + (569307802 / 509783 : ℚ_[7]) * x ^ 2 * y ^ 4 - (468885356 / 509783 : ℚ_[7]) * x * y ^ 5 - (322613542 / 509783 : ℚ_[7]) * y ^ 6
private def dualB0_c0 (x y : ℚ_[7]) : ℚ_[7] := (1787859400 / 509783 : ℚ_[7]) * x ^ 9 * y + (11012630568 / 509783 : ℚ_[7]) * x ^ 8 * y ^ 2 + (34907618616 / 509783 : ℚ_[7]) * x ^ 7 * y ^ 3 + (73934996306 / 509783 : ℚ_[7]) * x ^ 6 * y ^ 4 + (103494346896 / 509783 : ℚ_[7]) * x ^ 5 * y ^ 5 + (88993159026 / 509783 : ℚ_[7]) * x ^ 4 * y ^ 6 + (38214911308 / 509783 : ℚ_[7]) * x ^ 3 * y ^ 7 - (3629766030 / 509783 : ℚ_[7]) * x ^ 2 * y ^ 8 - (12091837020 / 509783 : ℚ_[7]) * x * y ^ 9 - (4183481110 / 509783 : ℚ_[7]) * y ^ 10
private def dualC0_c0 (x y : ℚ_[7]) : ℚ_[7] := -(386433276 / 509783 : ℚ_[7]) * x ^ 6 - (2482771464 / 509783 : ℚ_[7]) * x ^ 5 * y - (5830784880 / 509783 : ℚ_[7]) * x ^ 4 * y ^ 2 - (6190896600 / 509783 : ℚ_[7]) * x ^ 3 * y ^ 3 - (2516754828 / 509783 : ℚ_[7]) * x ^ 2 * y ^ 4 + (464156064 / 509783 : ℚ_[7]) * x * y ^ 5 + (555787248 / 509783 : ℚ_[7]) * y ^ 6
private def dualA0_c1 (x y : ℚ_[7]) : ℚ_[7] := (286440182 / 509783 : ℚ_[7]) * x ^ 6 + (1455121188 / 509783 : ℚ_[7]) * x ^ 5 * y + (2993183546 / 509783 : ℚ_[7]) * x ^ 4 * y ^ 2 + (3259486428 / 509783 : ℚ_[7]) * x ^ 3 * y ^ 3 + (2225101828 / 509783 : ℚ_[7]) * x ^ 2 * y ^ 4 + (987955980 / 509783 : ℚ_[7]) * x * y ^ 5 + (240173980 / 509783 : ℚ_[7]) * y ^ 6
private def dualB0_c1 (x y : ℚ_[7]) : ℚ_[7] := (3223912006 / 509783 : ℚ_[7]) * x ^ 9 * y + (24793045062 / 509783 : ℚ_[7]) * x ^ 8 * y ^ 2 + (84557509944 / 509783 : ℚ_[7]) * x ^ 7 * y ^ 3 + (163896742646 / 509783 : ℚ_[7]) * x ^ 6 * y ^ 4 + (202967891148 / 509783 : ℚ_[7]) * x ^ 5 * y ^ 5 + (172476366234 / 509783 : ℚ_[7]) * x ^ 4 * y ^ 6 + (104221408420 / 509783 : ℚ_[7]) * x ^ 3 * y ^ 7 + (45777433350 / 509783 : ℚ_[7]) * x ^ 2 * y ^ 8 + (14494111050 / 509783 : ℚ_[7]) * x * y ^ 9 + (2651426900 / 509783 : ℚ_[7]) * y ^ 10
private def dualC0_c1 (x y : ℚ_[7]) : ℚ_[7] := -(1144777413 / 509783 : ℚ_[7]) * x ^ 6 - (5354836494 / 509783 : ℚ_[7]) * x ^ 5 * y - (10963499451 / 509783 : ℚ_[7]) * x ^ 4 * y ^ 2 - (12758377440 / 509783 : ℚ_[7]) * x ^ 3 * y ^ 3 - (8912804223 / 509783 : ℚ_[7]) * x ^ 2 * y ^ 4 - (3553775250 / 509783 : ℚ_[7]) * x * y ^ 5 - (686080845 / 509783 : ℚ_[7]) * y ^ 6
private def dualA0_c2 (x y : ℚ_[7]) : ℚ_[7] := (1311901097 / 1019566 : ℚ_[7]) * x ^ 6 + (3115436387 / 509783 : ℚ_[7]) * x ^ 5 * y + (13113788923 / 1019566 : ℚ_[7]) * x ^ 4 * y ^ 2 + (7680384844 / 509783 : ℚ_[7]) * x ^ 3 * y ^ 3 + (9953453567 / 1019566 : ℚ_[7]) * x ^ 2 * y ^ 4 + (1566969005 / 509783 : ℚ_[7]) * x * y ^ 5 + (319594425 / 1019566 : ℚ_[7]) * y ^ 6
private def dualB0_c2 (x y : ℚ_[7]) : ℚ_[7] := (14916740705 / 1019566 : ℚ_[7]) * x ^ 9 * y + (109792390737 / 1019566 : ℚ_[7]) * x ^ 8 * y ^ 2 + (182061861432 / 509783 : ℚ_[7]) * x ^ 7 * y ^ 3 + (360732793577 / 509783 : ℚ_[7]) * x ^ 6 * y ^ 4 + (464986553187 / 509783 : ℚ_[7]) * x ^ 5 * y ^ 5 + (394774198332 / 509783 : ℚ_[7]) * x ^ 4 * y ^ 6 + (215712940666 / 509783 : ℚ_[7]) * x ^ 3 * y ^ 7 + (70808868345 / 509783 : ℚ_[7]) * x ^ 2 * y ^ 8 + (23004424725 / 1019566 : ℚ_[7]) * x * y ^ 9 + (695672875 / 1019566 : ℚ_[7]) * y ^ 10
private def dualC0_c2 (x y : ℚ_[7]) : ℚ_[7] := -(9564895575 / 2039132 : ℚ_[7]) * x ^ 6 - (23646930765 / 1019566 : ℚ_[7]) * x ^ 5 * y - (101177790513 / 2039132 : ℚ_[7]) * x ^ 4 * y ^ 2 - (28723462962 / 509783 : ℚ_[7]) * x ^ 3 * y ^ 3 - (71132236653 / 2039132 : ℚ_[7]) * x ^ 2 * y ^ 4 - (10956030495 / 1019566 : ℚ_[7]) * x * y ^ 5 - (2415207975 / 2039132 : ℚ_[7]) * y ^ 6
private def dualA0_c3 (x y : ℚ_[7]) : ℚ_[7] := (11149844451 / 4078264 : ℚ_[7]) * x ^ 6 + (27816382609 / 2039132 : ℚ_[7]) * x ^ 5 * y + (118691251525 / 4078264 : ℚ_[7]) * x ^ 4 * y ^ 2 + (16699382501 / 509783 : ℚ_[7]) * x ^ 3 * y ^ 3 + (83159330369 / 4078264 : ℚ_[7]) * x ^ 2 * y ^ 4 + (13452085435 / 2039132 : ℚ_[7]) * x * y ^ 5 + (3580502275 / 4078264 : ℚ_[7]) * y ^ 6
private def dualB0_c3 (x y : ℚ_[7]) : ℚ_[7] := (131473113611 / 4078264 : ℚ_[7]) * x ^ 9 * y + (964227694107 / 4078264 : ℚ_[7]) * x ^ 8 * y ^ 2 + (404732756688 / 509783 : ℚ_[7]) * x ^ 7 * y ^ 3 + (3200149786493 / 2039132 : ℚ_[7]) * x ^ 6 * y ^ 4 + (4066801147749 / 2039132 : ℚ_[7]) * x ^ 5 * y ^ 5 + (1721523768681 / 1019566 : ℚ_[7]) * x ^ 4 * y ^ 6 + (970245694025 / 1019566 : ℚ_[7]) * x ^ 3 * y ^ 7 + (699555263925 / 2039132 : ℚ_[7]) * x ^ 2 * y ^ 8 + (293288166375 / 4078264 : ℚ_[7]) * x * y ^ 9 + (27935303125 / 4078264 : ℚ_[7]) * y ^ 10
private def dualC0_c3 (x y : ℚ_[7]) : ℚ_[7] := -(85022827485 / 8156528 : ℚ_[7]) * x ^ 6 - (209917172079 / 4078264 : ℚ_[7]) * x ^ 5 * y - (885299801451 / 8156528 : ℚ_[7]) * x ^ 4 * y ^ 2 - (125842666455 / 1019566 : ℚ_[7]) * x ^ 3 * y ^ 3 - (643980930447 / 8156528 : ℚ_[7]) * x ^ 2 * y ^ 4 - (106966912005 / 4078264 : ℚ_[7]) * x * y ^ 5 - (28619435325 / 8156528 : ℚ_[7]) * y ^ 6
private def dualA1_c0 (x y : ℚ_[7]) : ℚ_[7] := (1035652900 / 1529349 : ℚ_[7]) * x ^ 6 + (4979049416 / 1529349 : ℚ_[7]) * x ^ 5 * y + (10246031990 / 1529349 : ℚ_[7]) * x ^ 4 * y ^ 2 + (3953810650 / 509783 : ℚ_[7]) * x ^ 3 * y ^ 3 + (8062809013 / 1529349 : ℚ_[7]) * x ^ 2 * y ^ 4 + (2948755648 / 1529349 : ℚ_[7]) * x * y ^ 5 + (466025021 / 1529349 : ℚ_[7]) * y ^ 6
private def dualB1_c0 (x y : ℚ_[7]) : ℚ_[7] := (2241674576 / 509783 : ℚ_[7]) * x ^ 9 * y + (16308771408 / 509783 : ℚ_[7]) * x ^ 8 * y ^ 2 + (53146799296 / 509783 : ℚ_[7]) * x ^ 7 * y ^ 3 + (105080416768 / 509783 : ℚ_[7]) * x ^ 6 * y ^ 4 + (139582802890 / 509783 : ℚ_[7]) * x ^ 5 * y ^ 5 + (122443948386 / 509783 : ℚ_[7]) * x ^ 4 * y ^ 6 + (190113604468 / 1529349 : ℚ_[7]) * x ^ 3 * y ^ 7 + (12142408100 / 509783 : ℚ_[7]) * x ^ 2 * y ^ 8 - (4552949510 / 509783 : ℚ_[7]) * x * y ^ 9 - (6942538690 / 1529349 : ℚ_[7]) * y ^ 10
private def dualC1_c0 (x y : ℚ_[7]) : ℚ_[7] := -(2033169352 / 1529349 : ℚ_[7]) * x ^ 6 - (10421612528 / 1529349 : ℚ_[7]) * x ^ 5 * y - (23025741344 / 1529349 : ℚ_[7]) * x ^ 4 * y ^ 2 - (26267219752 / 1529349 : ℚ_[7]) * x ^ 3 * y ^ 3 - (4869285948 / 509783 : ℚ_[7]) * x ^ 2 * y ^ 4 - (839881968 / 509783 : ℚ_[7]) * x * y ^ 5 + (190728964 / 509783 : ℚ_[7]) * y ^ 6
private def dualA1_c1 (x y : ℚ_[7]) : ℚ_[7] := (743537161 / 509783 : ℚ_[7]) * x ^ 6 + (10903596442 / 1529349 : ℚ_[7]) * x ^ 5 * y + (23328575714 / 1529349 : ℚ_[7]) * x ^ 4 * y ^ 2 + (8863717304 / 509783 : ℚ_[7]) * x ^ 3 * y ^ 3 + (16563376352 / 1529349 : ℚ_[7]) * x ^ 2 * y ^ 4 + (5214815740 / 1529349 : ℚ_[7]) * x * y ^ 5 + (209939495 / 509783 : ℚ_[7]) * y ^ 6
private def dualB1_c1 (x y : ℚ_[7]) : ℚ_[7] := (4875838492 / 509783 : ℚ_[7]) * x ^ 9 * y + (35462966780 / 509783 : ℚ_[7]) * x ^ 8 * y ^ 2 + (119262194280 / 509783 : ℚ_[7]) * x ^ 7 * y ^ 3 + (711444343082 / 1529349 : ℚ_[7]) * x ^ 6 * y ^ 4 + (300443992538 / 509783 : ℚ_[7]) * x ^ 5 * y ^ 5 + (251261507200 / 509783 : ℚ_[7]) * x ^ 4 * y ^ 6 + (424646924608 / 1529349 : ℚ_[7]) * x ^ 3 * y ^ 7 + (54158550370 / 509783 : ℚ_[7]) * x ^ 2 * y ^ 8 + (13915856450 / 509783 : ℚ_[7]) * x * y ^ 9 + (2044940700 / 509783 : ℚ_[7]) * y ^ 10
private def dualC1_c1 (x y : ℚ_[7]) : ℚ_[7] := -(1567504642 / 509783 : ℚ_[7]) * x ^ 6 - (7764142348 / 509783 : ℚ_[7]) * x ^ 5 * y - (16322396050 / 509783 : ℚ_[7]) * x ^ 4 * y ^ 2 - (55265959216 / 1529349 : ℚ_[7]) * x ^ 3 * y ^ 3 - (35700094406 / 1529349 : ℚ_[7]) * x ^ 2 * y ^ 4 - (12596032820 / 1529349 : ℚ_[7]) * x * y ^ 5 - (2020648030 / 1529349 : ℚ_[7]) * y ^ 6
private def dualA1_c2 (x y : ℚ_[7]) : ℚ_[7] := (19576581401 / 6117396 : ℚ_[7]) * x ^ 6 + (48619467731 / 3058698 : ℚ_[7]) * x ^ 5 * y + (205074735619 / 6117396 : ℚ_[7]) * x ^ 4 * y ^ 2 + (19380208452 / 509783 : ℚ_[7]) * x ^ 3 * y ^ 3 + (148339067111 / 6117396 : ℚ_[7]) * x ^ 2 * y ^ 4 + (24526898065 / 3058698 : ℚ_[7]) * x * y ^ 5 + (6472830625 / 6117396 : ℚ_[7]) * y ^ 6
private def dualB1_c2 (x y : ℚ_[7]) : ℚ_[7] := (31806087911 / 1529349 : ℚ_[7]) * x ^ 9 * y + (78967938941 / 509783 : ℚ_[7]) * x ^ 8 * y ^ 2 + (264258211312 / 509783 : ℚ_[7]) * x ^ 7 * y ^ 3 + (1557645243838 / 1529349 : ℚ_[7]) * x ^ 6 * y ^ 4 + (661955241760 / 509783 : ℚ_[7]) * x ^ 5 * y ^ 5 + (565230084442 / 509783 : ℚ_[7]) * x ^ 4 * y ^ 6 + (955595968336 / 1529349 : ℚ_[7]) * x ^ 3 * y ^ 7 + (111683584990 / 509783 : ℚ_[7]) * x ^ 2 * y ^ 8 + (21260374475 / 509783 : ℚ_[7]) * x * y ^ 9 + (4448691875 / 1529349 : ℚ_[7]) * y ^ 10
private def dualC1_c2 (x y : ℚ_[7]) : ℚ_[7] := -(6980390027 / 1019566 : ℚ_[7]) * x ^ 6 - (51081316859 / 1529349 : ℚ_[7]) * x ^ 5 * y - (215992007231 / 3058698 : ℚ_[7]) * x ^ 4 * y ^ 2 - (123776115412 / 1529349 : ℚ_[7]) * x ^ 3 * y ^ 3 - (52671916625 / 1019566 : ℚ_[7]) * x ^ 2 * y ^ 4 - (25643720425 / 1529349 : ℚ_[7]) * x * y ^ 5 - (6353654225 / 3058698 : ℚ_[7]) * y ^ 6
private def dualA1_c3 (x y : ℚ_[7]) : ℚ_[7] := (58300429841 / 8156528 : ℚ_[7]) * x ^ 6 + (426890197057 / 12234792 : ℚ_[7]) * x ^ 5 * y + (1807394080645 / 24469584 : ℚ_[7]) * x ^ 4 * y ^ 2 + (86120818571 / 1019566 : ℚ_[7]) * x ^ 3 * y ^ 3 + (1316979484657 / 24469584 : ℚ_[7]) * x ^ 2 * y ^ 4 + (215493298555 / 12234792 : ℚ_[7]) * x * y ^ 5 + (18588429025 / 8156528 : ℚ_[7]) * y ^ 6
private def dualB1_c3 (x y : ℚ_[7]) : ℚ_[7] := (94688555951 / 2039132 : ℚ_[7]) * x ^ 9 * y + (695772024575 / 2039132 : ℚ_[7]) * x ^ 8 * y ^ 2 + (581209642600 / 509783 : ℚ_[7]) * x ^ 7 * y ^ 3 + (6902244172223 / 3058698 : ℚ_[7]) * x ^ 6 * y ^ 4 + (2939189976557 / 1019566 : ℚ_[7]) * x ^ 5 * y ^ 5 + (1243767411305 / 509783 : ℚ_[7]) * x ^ 4 * y ^ 6 + (2078007207431 / 1529349 : ℚ_[7]) * x ^ 3 * y ^ 7 + (487270477605 / 1019566 : ℚ_[7]) * x ^ 2 * y ^ 8 + (196428210275 / 2039132 : ℚ_[7]) * x * y ^ 9 + (17513082625 / 2039132 : ℚ_[7]) * y ^ 10
private def dualC1_c3 (x y : ℚ_[7]) : ℚ_[7] := -(183384097355 / 12234792 : ℚ_[7]) * x ^ 6 - (452452378057 / 6117396 : ℚ_[7]) * x ^ 5 * y - (639395500943 / 4078264 : ℚ_[7]) * x ^ 4 * y ^ 2 - (272387593057 / 1529349 : ℚ_[7]) * x ^ 3 * y ^ 3 - (1379311010057 / 12234792 : ℚ_[7]) * x ^ 2 * y ^ 4 - (225271458755 / 6117396 : ℚ_[7]) * x * y ^ 5 - (19593808025 / 4078264 : ℚ_[7]) * y ^ 6
private def dualA2_c0 (x y : ℚ_[7]) : ℚ_[7] := (2622804956 / 1529349 : ℚ_[7]) * x ^ 6 + (13633686424 / 1529349 : ℚ_[7]) * x ^ 5 * y + (29346637990 / 1529349 : ℚ_[7]) * x ^ 4 * y ^ 2 + (10960175966 / 509783 : ℚ_[7]) * x ^ 3 * y ^ 3 + (19483154927 / 1529349 : ℚ_[7]) * x ^ 2 * y ^ 4 + (5016619568 / 1529349 : ℚ_[7]) * x * y ^ 5 + (103143571 / 1529349 : ℚ_[7]) * y ^ 6
private def dualB2_c0 (x y : ℚ_[7]) : ℚ_[7] := (4609378616 / 509783 : ℚ_[7]) * x ^ 9 * y + (34173088824 / 509783 : ℚ_[7]) * x ^ 8 * y ^ 2 + (114456924128 / 509783 : ℚ_[7]) * x ^ 7 * y ^ 3 + (224839926600 / 509783 : ℚ_[7]) * x ^ 6 * y ^ 4 + (286845719582 / 509783 : ℚ_[7]) * x ^ 5 * y ^ 5 + (245800867158 / 509783 : ℚ_[7]) * x ^ 4 * y ^ 6 + (415218816236 / 1529349 : ℚ_[7]) * x ^ 3 * y ^ 7 + (46959787060 / 509783 : ℚ_[7]) * x ^ 2 * y ^ 8 + (7545780110 / 509783 : ℚ_[7]) * x * y ^ 9 + (255552490 / 1529349 : ℚ_[7]) * y ^ 10
private def dualC2_c0 (x y : ℚ_[7]) : ℚ_[7] := -(4511358284 / 1529349 : ℚ_[7]) * x ^ 6 - (22153649896 / 1529349 : ℚ_[7]) * x ^ 5 * y - (46888701568 / 1529349 : ℚ_[7]) * x ^ 4 * y ^ 2 - (53747046056 / 1529349 : ℚ_[7]) * x ^ 3 * y ^ 3 - (11349588248 / 509783 : ℚ_[7]) * x ^ 2 * y ^ 4 - (3548114552 / 509783 : ℚ_[7]) * x * y ^ 5 - (375802244 / 509783 : ℚ_[7]) * y ^ 6
private def dualA2_c1 (x y : ℚ_[7]) : ℚ_[7] := (2053713991 / 509783 : ℚ_[7]) * x ^ 6 + (29793772934 / 1529349 : ℚ_[7]) * x ^ 5 * y + (62738921662 / 1529349 : ℚ_[7]) * x ^ 4 * y ^ 2 + (23994076552 / 509783 : ℚ_[7]) * x ^ 3 * y ^ 3 + (46634691844 / 1529349 : ℚ_[7]) * x ^ 2 * y ^ 4 + (15931925900 / 1529349 : ℚ_[7]) * x * y ^ 5 + (770864645 / 509783 : ℚ_[7]) * y ^ 6
private def dualB2_c1 (x y : ℚ_[7]) : ℚ_[7] := (10238684954 / 509783 : ℚ_[7]) * x ^ 9 * y + (75427546714 / 509783 : ℚ_[7]) * x ^ 8 * y ^ 2 + (251768581848 / 509783 : ℚ_[7]) * x ^ 7 * y ^ 3 + (1494549390178 / 1529349 : ℚ_[7]) * x ^ 6 * y ^ 4 + (636853243174 / 509783 : ℚ_[7]) * x ^ 5 * y ^ 5 + (538846290188 / 509783 : ℚ_[7]) * x ^ 4 * y ^ 6 + (899233975088 / 1529349 : ℚ_[7]) * x ^ 3 * y ^ 7 + (105765582170 / 509783 : ℚ_[7]) * x ^ 2 * y ^ 8 + (21818934400 / 509783 : ℚ_[7]) * x * y ^ 9 + (2114057050 / 509783 : ℚ_[7]) * y ^ 10
private def dualC2_c1 (x y : ℚ_[7]) : ℚ_[7] := -(3316328459 / 509783 : ℚ_[7]) * x ^ 6 - (16320738706 / 509783 : ℚ_[7]) * x ^ 5 * y - (34614158493 / 509783 : ℚ_[7]) * x ^ 4 * y ^ 2 - (118021166456 / 1529349 : ℚ_[7]) * x ^ 3 * y ^ 3 - (74745807151 / 1529349 : ℚ_[7]) * x ^ 2 * y ^ 4 - (24547984090 / 1529349 : ℚ_[7]) * x * y ^ 5 - (3278407445 / 1529349 : ℚ_[7]) * y ^ 6
private def dualA2_c2 (x y : ℚ_[7]) : ℚ_[7] := (53426403895 / 6117396 : ℚ_[7]) * x ^ 6 + (132082830493 / 3058698 : ℚ_[7]) * x ^ 5 * y + (560216835245 / 6117396 : ℚ_[7]) * x ^ 4 * y ^ 2 + (53022832644 / 509783 : ℚ_[7]) * x ^ 3 * y ^ 3 + (401781652057 / 6117396 : ℚ_[7]) * x ^ 2 * y ^ 4 + (64984981055 / 3058698 : ℚ_[7]) * x * y ^ 5 + (16392530975 / 6117396 : ℚ_[7]) * y ^ 6
private def dualB2_c2 (x y : ℚ_[7]) : ℚ_[7] := (135497065997 / 3058698 : ℚ_[7]) * x ^ 9 * y + (332738873471 / 1019566 : ℚ_[7]) * x ^ 8 * y ^ 2 + (557431897376 / 509783 : ℚ_[7]) * x ^ 7 * y ^ 3 + (3301270790675 / 1529349 : ℚ_[7]) * x ^ 6 * y ^ 4 + (1401656494799 / 509783 : ℚ_[7]) * x ^ 5 * y ^ 5 + (1189565143496 / 509783 : ℚ_[7]) * x ^ 4 * y ^ 6 + (2004868953002 / 1529349 : ℚ_[7]) * x ^ 3 * y ^ 7 + (237171819605 / 509783 : ℚ_[7]) * x ^ 2 * y ^ 8 + (95269078775 / 1019566 : ℚ_[7]) * x * y ^ 9 + (24289628375 / 3058698 : ℚ_[7]) * y ^ 10
private def dualC2_c2 (x y : ℚ_[7]) : ℚ_[7] := -(29325148953 / 2039132 : ℚ_[7]) * x ^ 6 - (216520804553 / 3058698 : ℚ_[7]) * x ^ 5 * y - (915119031917 / 6117396 : ℚ_[7]) * x ^ 4 * y ^ 2 - (260653944314 / 1529349 : ℚ_[7]) * x ^ 3 * y ^ 3 - (221479675347 / 2039132 : ℚ_[7]) * x ^ 2 * y ^ 4 - (108979993315 / 3058698 : ℚ_[7]) * x * y ^ 5 - (28195989275 / 6117396 : ℚ_[7]) * y ^ 6
private def dualA2_c3 (x y : ℚ_[7]) : ℚ_[7] := (158301639359 / 8156528 : ℚ_[7]) * x ^ 6 + (1165957003919 / 12234792 : ℚ_[7]) * x ^ 5 * y + (4929345351755 / 24469584 : ℚ_[7]) * x ^ 4 * y ^ 2 + (234206488933 / 1019566 : ℚ_[7]) * x ^ 3 * y ^ 3 + (3584276680607 / 24469584 : ℚ_[7]) * x ^ 2 * y ^ 4 + (589267191605 / 12234792 : ℚ_[7]) * x * y ^ 5 + (51342849775 / 8156528 : ℚ_[7]) * y ^ 6
private def dualB2_c3 (x y : ℚ_[7]) : ℚ_[7] := (398486142629 / 4078264 : ℚ_[7]) * x ^ 9 * y + (2944089081749 / 4078264 : ℚ_[7]) * x ^ 8 * y ^ 2 + (1230310437776 / 509783 : ℚ_[7]) * x ^ 7 * y ^ 3 + (29142283963289 / 6117396 : ℚ_[7]) * x ^ 6 * y ^ 4 + (12398879531987 / 2039132 : ℚ_[7]) * x ^ 5 * y ^ 5 + (5262219863627 / 1019566 : ℚ_[7]) * x ^ 4 * y ^ 6 + (8832521223197 / 3058698 : ℚ_[7]) * x ^ 3 * y ^ 7 + (2075983316235 / 2039132 : ℚ_[7]) * x ^ 2 * y ^ 8 + (831778230425 / 4078264 : ℚ_[7]) * x * y ^ 9 + (72021540875 / 4078264 : ℚ_[7]) * y ^ 10
private def dualC2_c3 (x y : ℚ_[7]) : ℚ_[7] := -(778107771353 / 24469584 : ℚ_[7]) * x ^ 6 - (1910438980483 / 12234792 : ℚ_[7]) * x ^ 5 * y - (2696715638149 / 8156528 : ℚ_[7]) * x ^ 4 * y ^ 2 - (1152588268219 / 3058698 : ℚ_[7]) * x ^ 3 * y ^ 3 - (5859850246883 / 24469584 : ℚ_[7]) * x ^ 2 * y ^ 4 - (958447714145 / 12234792 : ℚ_[7]) * x * y ^ 5 - (82908211475 / 8156528 : ℚ_[7]) * y ^ 6

private lemma trace_dualA0 (N : AInfQ7) (x y : ℚ_[7]) :
    (N * (⟨adj2_c0 x y, adj2_c1 x y, adj2_c2 x y, adj2_c3 x y⟩ : AInfQ7) * ofAInfQ7 (eta2_s1 0)).trace =
      N.c0 * dualA0_c0 x y + N.c1 * dualA0_c1 x y + N.c2 * dualA0_c2 x y + N.c3 * dualA0_c3 x y := by
  simp only [AInfQ7.trace, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3,
    ofAInfQ7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, eta2_s1,
    adj2_c0, adj2_c1, adj2_c2, adj2_c3, dualA0_c0, dualA0_c1, dualA0_c2, dualA0_c3]
  push_cast; ring

private lemma trace_dualB0 (N : AInfQ7) (x y : ℚ_[7]) :
    (N * (⟨m1adj3_c0 x y, m1adj3_c1 x y, m1adj3_c2 x y, m1adj3_c3 x y⟩ : AInfQ7) * ofAInfQ7 (eta2_s0 0)).trace =
      N.c0 * dualB0_c0 x y + N.c1 * dualB0_c1 x y + N.c2 * dualB0_c2 x y + N.c3 * dualB0_c3 x y := by
  simp only [AInfQ7.trace, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3,
    ofAInfQ7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, eta2_s0,
    m1adj3_c0, m1adj3_c1, m1adj3_c2, m1adj3_c3, dualB0_c0, dualB0_c1, dualB0_c2, dualB0_c3]
  push_cast; ring

private lemma trace_dualC0 (N : AInfQ7) (x y : ℚ_[7]) :
    (N * (⟨adj2_c0 x y, adj2_c1 x y, adj2_c2 x y, adj2_c3 x y⟩ : AInfQ7) * ofAInfQ7 (eta2_s0 0)).trace =
      N.c0 * dualC0_c0 x y + N.c1 * dualC0_c1 x y + N.c2 * dualC0_c2 x y + N.c3 * dualC0_c3 x y := by
  simp only [AInfQ7.trace, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3,
    ofAInfQ7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, eta2_s0,
    adj2_c0, adj2_c1, adj2_c2, adj2_c3, dualC0_c0, dualC0_c1, dualC0_c2, dualC0_c3]
  push_cast; ring

private lemma trace_dualA1 (N : AInfQ7) (x y : ℚ_[7]) :
    (N * (⟨adj2_c0 x y, adj2_c1 x y, adj2_c2 x y, adj2_c3 x y⟩ : AInfQ7) * ofAInfQ7 (eta2_s1 1)).trace =
      N.c0 * dualA1_c0 x y + N.c1 * dualA1_c1 x y + N.c2 * dualA1_c2 x y + N.c3 * dualA1_c3 x y := by
  simp only [AInfQ7.trace, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3,
    ofAInfQ7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, eta2_s1,
    adj2_c0, adj2_c1, adj2_c2, adj2_c3, dualA1_c0, dualA1_c1, dualA1_c2, dualA1_c3]
  push_cast; ring

private lemma trace_dualB1 (N : AInfQ7) (x y : ℚ_[7]) :
    (N * (⟨m1adj3_c0 x y, m1adj3_c1 x y, m1adj3_c2 x y, m1adj3_c3 x y⟩ : AInfQ7) * ofAInfQ7 (eta2_s0 1)).trace =
      N.c0 * dualB1_c0 x y + N.c1 * dualB1_c1 x y + N.c2 * dualB1_c2 x y + N.c3 * dualB1_c3 x y := by
  simp only [AInfQ7.trace, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3,
    ofAInfQ7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, eta2_s0,
    m1adj3_c0, m1adj3_c1, m1adj3_c2, m1adj3_c3, dualB1_c0, dualB1_c1, dualB1_c2, dualB1_c3]
  push_cast; ring

private lemma trace_dualC1 (N : AInfQ7) (x y : ℚ_[7]) :
    (N * (⟨adj2_c0 x y, adj2_c1 x y, adj2_c2 x y, adj2_c3 x y⟩ : AInfQ7) * ofAInfQ7 (eta2_s0 1)).trace =
      N.c0 * dualC1_c0 x y + N.c1 * dualC1_c1 x y + N.c2 * dualC1_c2 x y + N.c3 * dualC1_c3 x y := by
  simp only [AInfQ7.trace, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3,
    ofAInfQ7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, eta2_s0,
    adj2_c0, adj2_c1, adj2_c2, adj2_c3, dualC1_c0, dualC1_c1, dualC1_c2, dualC1_c3]
  push_cast; ring

private lemma trace_dualA2 (N : AInfQ7) (x y : ℚ_[7]) :
    (N * (⟨adj2_c0 x y, adj2_c1 x y, adj2_c2 x y, adj2_c3 x y⟩ : AInfQ7) * ofAInfQ7 (eta2_s1 2)).trace =
      N.c0 * dualA2_c0 x y + N.c1 * dualA2_c1 x y + N.c2 * dualA2_c2 x y + N.c3 * dualA2_c3 x y := by
  simp only [AInfQ7.trace, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3,
    ofAInfQ7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, eta2_s1,
    adj2_c0, adj2_c1, adj2_c2, adj2_c3, dualA2_c0, dualA2_c1, dualA2_c2, dualA2_c3]
  push_cast; ring

private lemma trace_dualB2 (N : AInfQ7) (x y : ℚ_[7]) :
    (N * (⟨m1adj3_c0 x y, m1adj3_c1 x y, m1adj3_c2 x y, m1adj3_c3 x y⟩ : AInfQ7) * ofAInfQ7 (eta2_s0 2)).trace =
      N.c0 * dualB2_c0 x y + N.c1 * dualB2_c1 x y + N.c2 * dualB2_c2 x y + N.c3 * dualB2_c3 x y := by
  simp only [AInfQ7.trace, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3,
    ofAInfQ7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, eta2_s0,
    m1adj3_c0, m1adj3_c1, m1adj3_c2, m1adj3_c3, dualB2_c0, dualB2_c1, dualB2_c2, dualB2_c3]
  push_cast; ring

private lemma trace_dualC2 (N : AInfQ7) (x y : ℚ_[7]) :
    (N * (⟨adj2_c0 x y, adj2_c1 x y, adj2_c2 x y, adj2_c3 x y⟩ : AInfQ7) * ofAInfQ7 (eta2_s0 2)).trace =
      N.c0 * dualC2_c0 x y + N.c1 * dualC2_c1 x y + N.c2 * dualC2_c2 x y + N.c3 * dualC2_c3 x y := by
  simp only [AInfQ7.trace, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3,
    ofAInfQ7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, eta2_s0,
    adj2_c0, adj2_c1, adj2_c2, adj2_c3, dualC2_c0, dualC2_c1, dualC2_c2, dualC2_c3]
  push_cast; ring

private lemma phi0XY_inf_Q7 (x1 y1 z1 : ℚ_[7]) :
    phi0XY (Ser2Q7.ofQ7 x1) (Ser2Q7.ofQ7 y1) (Ser2Q7.ofQ7 z1)
        (Ser2Z7.coeQ7 xSer2Z7) (Ser2Z7.coeQ7 ySer2Z7) (Ser2Z7.coeQ7 zSer2Z7) *
      (Ser2Z7.coeQ7 invDQSer2Z7) =
    ⟨⟨stepB_N0_c0 x1 y1 z1, stepB_N0_c1 x1 y1 z1, stepB_N0_c2 x1 y1 z1, stepB_N0_c3 x1 y1 z1⟩,
     ⟨stepB_N1_c0 x1 y1 z1, stepB_N1_c1 x1 y1 z1, stepB_N1_c2 x1 y1 z1, stepB_N1_c3 x1 y1 z1⟩⟩ := by
  let xQ : Ser2Q7 := Ser2Z7.coeQ7 xSer2Z7
  let zQ : Ser2Q7 := Ser2Z7.coeQ7 zSer2Z7
  let idQ : Ser2Q7 := Ser2Z7.coeQ7 invDQSer2Z7
  have hyQ : Ser2Z7.coeQ7 ySer2Z7 = 1 := by
    apply Ser2Q7.ext <;> apply AInfQ7.ext <;>
      simp [Ser2Z7.coeQ7, ySer2Z7, ySerZ7, ofSer5Z7, Ser5Z7.toSer2, ySer, AInfZ7.coeQ7, ofAInfZ7, coe_ratToZ7]
  have hlift : ∀ (a : Ser2Q) (b : Ser2Q7),
      b = ⟨ofAInfQ7 a.s0, ofAInfQ7 a.s1⟩ →
      ∀ (c : Ser2Q) (d : Ser2Q7), d = ⟨ofAInfQ7 c.s0, ofAInfQ7 c.s1⟩ →
      b * d = ⟨ofAInfQ7 (ser2Q_mul a c).s0, ofAInfQ7 (ser2Q_mul a c).s1⟩ := by
    intro a b hb c d hd
    rw [hb, hd]
    apply Ser2Q7.ext <;> simp [ser2Q_mul, map_mul, map_add]
  have hxQ : xQ = ⟨ofAInfQ7 x2Q.s0, ofAInfQ7 x2Q.s1⟩ := rfl
  have hzQ : zQ = ⟨ofAInfQ7 z2Q.s0, ofAInfQ7 z2Q.s1⟩ := by
    have h0 := congrArg Ser2Q.s0 toSer2Q_zSer
    have h1 := congrArg Ser2Q.s1 toSer2Q_zSer
    change (⟨ofAInfQ7 zSer.s0, ofAInfQ7 zSer.s1⟩ : Ser2Q7) = _
    rw [show zSer.s0 = z2Q.s0 from h0, show zSer.s1 = z2Q.s1 from h1]
  have hidQ : idQ = ⟨ofAInfQ7 idQ2Q.s0, ofAInfQ7 idQ2Q.s1⟩ := rfl
  rcases infMon3_eqs with ⟨e003, e012, e021, e030, e102, e111, e120, e201, e210, e300⟩
  have h_x2 : xQ ^ 2 = ⟨ofAInfQ7 m2Q_2_0.s0, ofAInfQ7 m2Q_2_0.s1⟩ := by
    rw [sq, hlift _ _ hxQ _ _ hxQ]; dsimp only [x2Q]; rw [← toSer2Q_mul, ← sq, eq_m2Q_2_0]
  have h_xz : xQ * zQ = ⟨ofAInfQ7 m2Q_1_1.s0, ofAInfQ7 m2Q_1_1.s1⟩ := by
    rw [hlift _ _ hxQ _ _ hzQ]; dsimp only [x2Q]; rw [← toSer2Q_zSer, ← toSer2Q_mul, eq_m2Q_1_1]
  have h_z2 : zQ ^ 2 = ⟨ofAInfQ7 m2Q_0_2.s0, ofAInfQ7 m2Q_0_2.s1⟩ := by
    rw [sq, hlift _ _ hzQ _ _ hzQ, ← toSer2Q_zSer, ← toSer2Q_mul, ← sq, eq_m2Q_0_2]
  have h_x3 : xQ ^ 3 = ⟨ofAInfQ7 m2Q_3_0.s0, ofAInfQ7 m2Q_3_0.s1⟩ := by
    rw [pow_succ, hlift _ _ h_x2 _ _ hxQ]; dsimp only [x2Q]; rw [← eq_m2Q_2_0, ← toSer2Q_mul, ← pow_succ, eq_m2Q_3_0]
  have h_x2z : xQ ^ 2 * zQ = ⟨ofAInfQ7 m2Q_2_1.s0, ofAInfQ7 m2Q_2_1.s1⟩ := by
    rw [hlift _ _ h_x2 _ _ hzQ, ← eq_m2Q_2_0, ← toSer2Q_zSer, ← toSer2Q_mul, eq_m2Q_2_1]
  have h_xz2 : xQ * zQ ^ 2 = ⟨ofAInfQ7 m2Q_1_2.s0, ofAInfQ7 m2Q_1_2.s1⟩ := by
    rw [hlift _ _ hxQ _ _ h_z2]; dsimp only [x2Q]; rw [← eq_m2Q_0_2, ← toSer2Q_mul, eq_m2Q_1_2]
  have h_z3 : zQ ^ 3 = ⟨ofAInfQ7 m2Q_0_3.s0, ofAInfQ7 m2Q_0_3.s1⟩ := by
    rw [pow_succ, hlift _ _ h_z2 _ _ hzQ, ← eq_m2Q_0_2, ← toSer2Q_zSer, ← toSer2Q_mul, ← pow_succ, eq_m2Q_0_3]
  have m003 : zQ ^ 3 * idQ = ⟨ofAInfQ7 infMon3_0_0_3_s0, ofAInfQ7 infMon3_0_0_3_s1⟩ := by
    rw [hlift _ _ h_z3 _ _ hidQ, e003]
  have m012 : zQ ^ 2 * idQ = ⟨ofAInfQ7 infMon3_0_1_2_s0, ofAInfQ7 infMon3_0_1_2_s1⟩ := by
    rw [hlift _ _ h_z2 _ _ hidQ, e012]
  have m021 : zQ * idQ = ⟨ofAInfQ7 infMon3_0_2_1_s0, ofAInfQ7 infMon3_0_2_1_s1⟩ := by
    rw [hlift _ _ hzQ _ _ hidQ, e021]
  have m030 : idQ = ⟨ofAInfQ7 infMon3_0_3_0_s0, ofAInfQ7 infMon3_0_3_0_s1⟩ := by
    rw [hidQ, e030]
  have m102 : xQ * zQ ^ 2 * idQ = ⟨ofAInfQ7 infMon3_1_0_2_s0, ofAInfQ7 infMon3_1_0_2_s1⟩ := by
    rw [hlift _ _ h_xz2 _ _ hidQ, e102]
  have m111 : xQ * zQ * idQ = ⟨ofAInfQ7 infMon3_1_1_1_s0, ofAInfQ7 infMon3_1_1_1_s1⟩ := by
    rw [hlift _ _ h_xz _ _ hidQ, e111]
  have m120 : xQ * idQ = ⟨ofAInfQ7 infMon3_1_2_0_s0, ofAInfQ7 infMon3_1_2_0_s1⟩ := by
    rw [hlift _ _ hxQ _ _ hidQ, e120]
  have m201 : xQ ^ 2 * zQ * idQ = ⟨ofAInfQ7 infMon3_2_0_1_s0, ofAInfQ7 infMon3_2_0_1_s1⟩ := by
    rw [hlift _ _ h_x2z _ _ hidQ, e201]
  have m210 : xQ ^ 2 * idQ = ⟨ofAInfQ7 infMon3_2_1_0_s0, ofAInfQ7 infMon3_2_1_0_s1⟩ := by
    rw [hlift _ _ h_x2 _ _ hidQ, e210]
  have m300 : xQ ^ 3 * idQ = ⟨ofAInfQ7 infMon3_3_0_0_s0, ofAInfQ7 infMon3_3_0_0_s1⟩ := by
    rw [hlift _ _ h_x3 _ _ hidQ, e300]
  have hcol : phi0XY (ofQ7Hom x1) (ofQ7Hom y1) (ofQ7Hom z1) xQ 1 zQ * idQ =
      ofQ7Hom (x1 ^ 3 - 6 * x1 ^ 2 * z1 + 4 * x1 * y1 * z1 + 3 * x1 * z1 ^ 2 + 2 * y1 ^ 2 * z1 - 9 * y1 * z1 ^ 2 + 4 * z1 ^ 3) * (zQ ^ 3 * idQ)
      + ofQ7Hom (-3 * x1 ^ 3 + 2 * x1 ^ 2 * y1 + 18 * x1 ^ 2 * z1 - 3 * x1 * y1 ^ 2 - 12 * x1 * y1 * z1 - 11 * x1 * z1 ^ 2 - 6 * y1 ^ 2 * z1 + 25 * y1 * z1 ^ 2 - 9 * z1 ^ 3) * (zQ ^ 2 * idQ)
      + ofQ7Hom (-3 * x1 ^ 2 * y1 + 6 * x1 * y1 ^ 2 + 2 * x1 * y1 * z1 + 2 * x1 * z1 ^ 2 + 2 * y1 ^ 2 * z1 - 6 * y1 * z1 ^ 2 + 2 * z1 ^ 3) * (zQ * idQ)
      + ofQ7Hom (-x1 * y1 ^ 2 + 3 * x1 * y1 * z1 - x1 * z1 ^ 2) * idQ
      + ofQ7Hom (x1 ^ 3 - 9 * x1 ^ 2 * z1 + 2 * x1 * y1 ^ 2 + 4 * x1 * y1 * z1 + 9 * x1 * z1 ^ 2 - y1 ^ 3 + 2 * y1 ^ 2 * z1 - 11 * y1 * z1 ^ 2 + 3 * z1 ^ 3) * (xQ * zQ ^ 2 * idQ)
      + ofQ7Hom (2 * x1 ^ 3 + 4 * x1 ^ 2 * y1 - 9 * x1 ^ 2 * z1 - 9 * x1 * y1 ^ 2 + 4 * x1 * z1 ^ 2 + 3 * y1 ^ 3 + 2 * y1 ^ 2 * z1 - 12 * y1 * z1 ^ 2 + 4 * z1 ^ 3) * (xQ * zQ * idQ)
      + ofQ7Hom (5 * x1 ^ 2 * y1 - 2 * x1 * y1 ^ 2 - 9 * x1 * y1 * z1 + 2 * x1 * z1 ^ 2 - y1 ^ 3 + 6 * y1 ^ 2 * z1 - 3 * y1 * z1 ^ 2) * (xQ * idQ)
      + ofQ7Hom (-3 * x1 ^ 3 + 16 * x1 ^ 2 * z1 - 9 * x1 * y1 * z1 - 9 * x1 * z1 ^ 2 + 18 * y1 * z1 ^ 2 - 6 * z1 ^ 3) * (xQ ^ 2 * zQ * idQ)
      + ofQ7Hom (-6 * x1 ^ 2 * y1 + 5 * x1 * y1 ^ 2 + 4 * x1 * y1 * z1 - 3 * y1 ^ 2 * z1 + 2 * y1 * z1 ^ 2) * (xQ ^ 2 * idQ)
      + ofQ7Hom (x1 ^ 3 - 3 * x1 ^ 2 * z1 + 2 * x1 * y1 * z1 + x1 * z1 ^ 2 - 3 * y1 * z1 ^ 2 + z1 ^ 3) * (xQ ^ 3 * idQ) := by
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    unfold phi0XY
    ring
  have hof_mul_mk : ∀ (q : ℚ_[7]) (a b : AInf),
      ofQ7Hom q * (⟨ofAInfQ7 a, ofAInfQ7 b⟩ : Ser2Q7) =
        ⟨⟨q * a.c0, q * a.c1, q * a.c2, q * a.c3⟩,
         ⟨q * b.c0, q * b.c1, q * b.c2, q * b.c3⟩⟩ := fun q a b => by
    apply Ser2Q7.ext <;> apply AInfQ7.ext <;>
      simp [Ser2Q7.ofQ7, Ser2Q7.ofAInf, AInfQ7.ofQ7, ofAInfQ7,
        AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
  change phi0XY (ofQ7Hom x1) (ofQ7Hom y1) (ofQ7Hom z1) xQ (Ser2Z7.coeQ7 ySer2Z7) zQ * idQ = _
  rw [hyQ, hcol, m003, m012, m021, m102, m111, m120, m201, m210, m300, m030]
  simp only [hof_mul_mk]
  apply Ser2Q7.ext
  · apply AInfQ7.ext
    · simp only [Ser2Q7.sum_s0, AInfQ7.sum_c0, infMon3_0_0_3_s0, infMon3_0_1_2_s0, infMon3_0_2_1_s0,
        infMon3_0_3_0_s0, infMon3_1_0_2_s0, infMon3_1_1_1_s0, infMon3_1_2_0_s0, infMon3_2_0_1_s0,
        infMon3_2_1_0_s0, infMon3_3_0_0_s0, stepB_N0_c0]; push_cast; ring
    · simp only [Ser2Q7.sum_s0, AInfQ7.sum_c1, infMon3_0_0_3_s0, infMon3_0_1_2_s0, infMon3_0_2_1_s0,
        infMon3_0_3_0_s0, infMon3_1_0_2_s0, infMon3_1_1_1_s0, infMon3_1_2_0_s0, infMon3_2_0_1_s0,
        infMon3_2_1_0_s0, infMon3_3_0_0_s0, stepB_N0_c1]; push_cast; ring
    · simp only [Ser2Q7.sum_s0, AInfQ7.sum_c2, infMon3_0_0_3_s0, infMon3_0_1_2_s0, infMon3_0_2_1_s0,
        infMon3_0_3_0_s0, infMon3_1_0_2_s0, infMon3_1_1_1_s0, infMon3_1_2_0_s0, infMon3_2_0_1_s0,
        infMon3_2_1_0_s0, infMon3_3_0_0_s0, stepB_N0_c2]; push_cast; ring
    · simp only [Ser2Q7.sum_s0, AInfQ7.sum_c3, infMon3_0_0_3_s0, infMon3_0_1_2_s0, infMon3_0_2_1_s0,
        infMon3_0_3_0_s0, infMon3_1_0_2_s0, infMon3_1_1_1_s0, infMon3_1_2_0_s0, infMon3_2_0_1_s0,
        infMon3_2_1_0_s0, infMon3_3_0_0_s0, stepB_N0_c3]; push_cast; ring
  · apply AInfQ7.ext
    · simp only [Ser2Q7.sum_s1, AInfQ7.sum_c0, infMon3_0_0_3_s1, infMon3_0_1_2_s1, infMon3_0_2_1_s1,
        infMon3_0_3_0_s1, infMon3_1_0_2_s1, infMon3_1_1_1_s1, infMon3_1_2_0_s1, infMon3_2_0_1_s1,
        infMon3_2_1_0_s1, infMon3_3_0_0_s1, stepB_N1_c0]; push_cast; ring
    · simp only [Ser2Q7.sum_s1, AInfQ7.sum_c1, infMon3_0_0_3_s1, infMon3_0_1_2_s1, infMon3_0_2_1_s1,
        infMon3_0_3_0_s1, infMon3_1_0_2_s1, infMon3_1_1_1_s1, infMon3_1_2_0_s1, infMon3_2_0_1_s1,
        infMon3_2_1_0_s1, infMon3_3_0_0_s1, stepB_N1_c1]; push_cast; ring
    · simp only [Ser2Q7.sum_s1, AInfQ7.sum_c2, infMon3_0_0_3_s1, infMon3_0_1_2_s1, infMon3_0_2_1_s1,
        infMon3_0_3_0_s1, infMon3_1_0_2_s1, infMon3_1_1_1_s1, infMon3_1_2_0_s1, infMon3_2_0_1_s1,
        infMon3_2_1_0_s1, infMon3_3_0_0_s1, stepB_N1_c2]; push_cast; ring
    · simp only [Ser2Q7.sum_s1, AInfQ7.sum_c3, infMon3_0_0_3_s1, infMon3_0_1_2_s1, infMon3_0_2_1_s1,
        infMon3_0_3_0_s1, infMon3_1_0_2_s1, infMon3_1_1_1_s1, infMon3_1_2_0_s1, infMon3_2_0_1_s1,
        infMon3_2_1_0_s1, infMon3_3_0_0_s1, stepB_N1_c3]; push_cast; ring

/-- **Step B Exact Algebraic Infinity Pairing Theorem**:
  for ANY `R = (x1, y1, z1) ∈ Q_f(ℤ_[7])` with `L_1(R) ≢ 0 (mod 7)` and `g3XY(R) ≢ 0 (mod 7)`,
  the infinity pairing `⟨B^{(W)}(R, ·), η_j⟩_∞` equals `P_{η_j}(R) / (etaDen * L_1(R)^3)`. -/
theorem stepB_cupInf2Z7 {x1 y1 z1 : ℤ_[7]} (hQ : qfPoly x1 y1 z1 = 0)
    (hL1 : PadicInt.toZMod (x1 + y1 + z1) ≠ 0)
    (hG3 : PadicInt.toZMod (g3XY x1 y1 z1) ≠ 0) (j : Fin 3) :
    let mSer : Ser2Z7 := (Ser2Z7.ofZ7 x1 * ySer2Z7 - Ser2Z7.ofZ7 y1 * xSer2Z7) ^ 2
    let hm : toAInfF7 mSer.s0 ≠ ⟨0, 0, 0, 0⟩ := by
      intro h0
      have hmul := mul_adjXY_Z7 x1 y1 z1
      rw [hQ, add_zero] at hmul
      have hs0 : mSer.s0 = ((⟨x1, -y1, 0, 0⟩ : AInfZ7)) ^ 2 := by
        dsimp only [mSer]
        apply AInfZ7.coeQ7_injective
        rw [sq, sq, Ser2Z7.mul_s0, AInfZ7.coeQ7_mul, AInfZ7.coeQ7_mul]
        congr 1 <;>
          (rw [Ser2Z7.sub_s0, Ser2Z7.mul_s0, Ser2Z7.mul_s0, Ser2Z7.ofZ7_s0, Ser2Z7.ofZ7_s0,
            AInfZ7.coeQ7_sub, AInfZ7.coeQ7_mul, AInfZ7.coeQ7_mul]
           have hx0 : AInfZ7.coeQ7 xSer2Z7.s0 = AInfQ7.alpha := by
             change AInfZ7.coeQ7 (ofAInfZ7 xSer.s0 isZ7Integral_xSer.1) = _; rw [coeQ7_ofAInfZ7]
             apply AInfQ7.ext <;> simp [ofAInfQ7, xSer, uSer, AInfQ7.alpha]
           have hy0 : AInfZ7.coeQ7 ySer2Z7.s0 = 1 := by
             change AInfZ7.coeQ7 (ofAInfZ7 ySer.s0 isZ7Integral_ySer.1) = _; rw [coeQ7_ofAInfZ7]
             apply AInfQ7.ext <;> simp [ofAInfQ7, ySer]
           rw [hx0, hy0]
           apply AInfQ7.ext <;>
             simp [AInfZ7.coeQ7, AInfZ7.ofZ7, AInfQ7.alpha,
               AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3])
      have hsq : ((⟨x1, -y1, 0, 0⟩ : AInfZ7) * adjXY_Z7 x1 y1) ^ 2 =
          mSer.s0 * (adjXY_Z7 x1 y1) ^ 2 := by rw [hs0]; ring
      rw [hmul] at hsq
      have hf := congrArg toAInfF7 hsq
      rw [toAInfF7_mul, h0] at hf
      have hf0 : (toAInfF7 (AInfZ7.ofZ7 ((x1 + y1 + z1) * g3XY x1 y1 z1) ^ 2)).c0 = 0 := by
        rw [hf]; simp [AInfF7.mul]
      have hsqZ : (AInfZ7.ofZ7 ((x1 + y1 + z1) * g3XY x1 y1 z1) ^ 2).c0 =
          ((x1 + y1 + z1) * g3XY x1 y1 z1) ^ 2 := by
        apply PadicInt.coe_inj.mp
        have hc := congrArg AInfQ7.c0 (AInfZ7.coeQ7_mul (AInfZ7.ofZ7 ((x1 + y1 + z1) * g3XY x1 y1 z1))
          (AInfZ7.ofZ7 ((x1 + y1 + z1) * g3XY x1 y1 z1)))
        simpa [sq, AInfZ7.coeQ7, AInfZ7.ofZ7, AInfQ7.mul_c0] using hc
      change PadicInt.toZMod (AInfZ7.ofZ7 ((x1 + y1 + z1) * g3XY x1 y1 z1) ^ 2).c0 = 0 at hf0
      rw [hsqZ, map_pow, map_mul] at hf0
      exact pow_ne_zero 2 (mul_ne_zero hL1 hG3) hf0
    let bwSer : Ser2Z7 :=
      phiWXY_hom Ser2Z7.ofZ7Hom (Ser2Z7.ofZ7 x1) (Ser2Z7.ofZ7 y1) (Ser2Z7.ofZ7 z1) xSer2Z7 ySer2Z7 zSer2Z7 *
        Ser2Z7.inv mSer hm * invDQSer2Z7
    cupInf2Z7 bwSer j =
      pEtaNum j x1 y1 z1 * DiskSpec.invEtaDenZ7 * (invOfToZModNeZero (x1 + y1 + z1) hL1) ^ 3 := by
  intro mSer hm bwSer
  apply PadicInt.coe_inj.mp
  rw [coe_cupInf2Z7]
  set X1q : ℚ_[7] := (x1 : ℚ_[7])
  set Y1q : ℚ_[7] := (y1 : ℚ_[7])
  set Z1q : ℚ_[7] := (z1 : ℚ_[7])
  have hQq : qfPoly X1q Y1q Z1q = 0 := by
    have h0 := congrArg coeZ7Q7 hQ
    rw [Stage2.map_qfPoly, map_zero] at h0
    exact h0
  have hL1q : X1q + Y1q + Z1q ≠ 0 := by
    intro h0
    have hz : x1 + y1 + z1 = 0 := PadicInt.coe_inj.mp (by simpa [X1q, Y1q, Z1q] using h0)
    rw [hz, map_zero] at hL1; exact hL1 rfl
  have hG3q : g3XY X1q Y1q Z1q ≠ 0 := by
    intro h0
    have h1 : coeZ7Q7 (g3XY x1 y1 z1) = 0 := by
      simp only [g3XY, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
      exact h0
    have hz : g3XY x1 y1 z1 = 0 := PadicInt.coe_inj.mp h1
    rw [hz, map_zero] at hG3; exact hG3 rfl
  have hLGq : (X1q + Y1q + Z1q) * g3XY X1q Y1q Z1q ≠ 0 := mul_ne_zero hL1q hG3q
  have hinvL1 : (invOfToZModNeZero (x1 + y1 + z1) hL1 : ℚ_[7]) = (X1q + Y1q + Z1q)⁻¹ := by
    have hm1 := congrArg (fun a : ℤ_[7] => (a : ℚ_[7])) (mul_invOfToZModNeZero (x1 + y1 + z1) hL1)
    simp only [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_one] at hm1
    exact eq_inv_of_mul_eq_one_right hm1
  have hinvEta : (DiskSpec.invEtaDenZ7 : ℚ_[7]) = (etaDen : ℚ_[7])⁻¹ := by
    have hm1 := congrArg (fun a : ℤ_[7] => (a : ℚ_[7]))
      (mul_invOfToZModNeZero (etaDen : ℤ_[7]) (by rw [map_natCast]; decide))
    simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_one] at hm1
    exact eq_inv_of_mul_eq_one_right hm1
  have hbw_split :
      Ser2Z7.coeQ7 bwSer =
      (phi0XY (Ser2Q7.ofQ7 X1q) (Ser2Q7.ofQ7 Y1q) (Ser2Q7.ofQ7 Z1q)
          (Ser2Z7.coeQ7 xSer2Z7) (Ser2Z7.coeQ7 ySer2Z7) (Ser2Z7.coeQ7 zSer2Z7) *
        Ser2Z7.coeQ7 invDQSer2Z7) * Ser2Z7.coeQ7 (Ser2Z7.inv mSer hm) +
      (Ser2Q7.ofQ7 (DiskSpec.invEtaDenZ7 * (-117576 * X1q - 1489814 * Y1q + 101042 * Z1q)) * Ser2Z7.coeQ7 (omegaSer2Z7 0)
       + Ser2Q7.ofQ7 (DiskSpec.invEtaDenZ7 * (-1489814 * X1q + 1058958 * Y1q - 3571296 * Z1q)) * Ser2Z7.coeQ7 (omegaSer2Z7 1)
       + Ser2Q7.ofQ7 (DiskSpec.invEtaDenZ7 * (101042 * X1q - 3571296 * Y1q - 2004450 * Z1q)) * Ser2Z7.coeQ7 (omegaSer2Z7 2)) := by
    have hmul1 : Ser2Z7.coeQ7 mSer * Ser2Z7.coeQ7 (Ser2Z7.inv mSer hm) = 1 := by
      change Ser2Z7.coeHom mSer * Ser2Z7.coeHom (Ser2Z7.inv mSer hm) = 1
      rw [← map_mul, Ser2Z7.mul_inv, map_one]
    have hphi : Ser2Z7.coeQ7 (phiWXY_hom Ser2Z7.ofZ7Hom (Ser2Z7.ofZ7 x1) (Ser2Z7.ofZ7 y1) (Ser2Z7.ofZ7 z1) xSer2Z7 ySer2Z7 zSer2Z7) =
        phi0XY (Ser2Q7.ofQ7 X1q) (Ser2Q7.ofQ7 Y1q) (Ser2Q7.ofQ7 Z1q)
          (Ser2Z7.coeQ7 xSer2Z7) (Ser2Z7.coeQ7 ySer2Z7) (Ser2Z7.coeQ7 zSer2Z7) +
        Ser2Z7.coeQ7 mSer *
          (Ser2Q7.ofQ7 (DiskSpec.invEtaDenZ7 * (-117576 * X1q - 1489814 * Y1q + 101042 * Z1q)) * Ser2Z7.coeQ7 xSer2Z7
           + Ser2Q7.ofQ7 (DiskSpec.invEtaDenZ7 * (-1489814 * X1q + 1058958 * Y1q - 3571296 * Z1q)) * Ser2Z7.coeQ7 ySer2Z7
           + Ser2Q7.ofQ7 (DiskSpec.invEtaDenZ7 * (101042 * X1q - 3571296 * Y1q - 2004450 * Z1q)) * Ser2Z7.coeQ7 zSer2Z7) := by
      unfold phiWXY_hom
      have hmap_ofZ7 : ∀ c : ℤ_[7], Ser2Z7.coeHom (Ser2Z7.ofZ7 c) = ofQ7Hom (c : ℚ_[7]) := fun _ => rfl
      have hmap_ofZ7Hom : ∀ c : ℤ_[7], Ser2Z7.coeHom (Ser2Z7.ofZ7Hom c) = ofQ7Hom (c : ℚ_[7]) := fun _ => rfl
      have hmap_phi0 : Ser2Z7.coeHom (phi0XY (Ser2Z7.ofZ7 x1) (Ser2Z7.ofZ7 y1) (Ser2Z7.ofZ7 z1) xSer2Z7 ySer2Z7 zSer2Z7) =
          phi0XY (Ser2Q7.ofQ7 X1q) (Ser2Q7.ofQ7 Y1q) (Ser2Q7.ofQ7 Z1q)
            (Ser2Z7.coeQ7 xSer2Z7) (Ser2Z7.coeQ7 ySer2Z7) (Ser2Z7.coeQ7 zSer2Z7) := by
        simp only [phi0XY, map_add, map_sub, map_mul, map_pow, map_ofNat, hmap_ofZ7]; rfl
      have hbil : Ser2Z7.coeHom (bilAWNum (Ser2Z7.ofZ7 x1) (Ser2Z7.ofZ7 y1) (Ser2Z7.ofZ7 z1) xSer2Z7 ySer2Z7 zSer2Z7) =
          ofQ7Hom (-117576 * X1q - 1489814 * Y1q + 101042 * Z1q) * Ser2Z7.coeQ7 xSer2Z7
          + ofQ7Hom (-1489814 * X1q + 1058958 * Y1q - 3571296 * Z1q) * Ser2Z7.coeQ7 ySer2Z7
          + ofQ7Hom (101042 * X1q - 3571296 * Y1q - 2004450 * Z1q) * Ser2Z7.coeQ7 zSer2Z7 := by
        have hx : Ser2Z7.coeHom xSer2Z7 = Ser2Z7.coeQ7 xSer2Z7 := rfl
        have hy : Ser2Z7.coeHom ySer2Z7 = Ser2Z7.coeQ7 ySer2Z7 := rfl
        have hz : Ser2Z7.coeHom zSer2Z7 = Ser2Z7.coeQ7 zSer2Z7 := rfl
        unfold bilAWNum
        simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, hmap_ofZ7, hx, hy, hz]
        ring
      have hsc_rew : ∀ a : ℚ_[7], Ser2Q7.ofQ7 ((DiskSpec.invEtaDenZ7 : ℚ_[7]) * a) =
          ofQ7Hom (DiskSpec.invEtaDenZ7 : ℚ_[7]) * ofQ7Hom a := fun a => map_mul ofQ7Hom _ a
      change Ser2Z7.coeHom _ = _
      rw [map_add, hmap_phi0, map_mul, map_mul, hmap_ofZ7Hom, hbil, hsc_rew, hsc_rew, hsc_rew]
      change _ + Ser2Z7.coeHom mSer * _ = _ + Ser2Z7.coeHom mSer * _
      ring
    have hom0 : Ser2Z7.coeQ7 (omegaSer2Z7 0) = Ser2Z7.coeQ7 xSer2Z7 * Ser2Z7.coeQ7 invDQSer2Z7 := by
      apply Ser2Q7.ext <;>
        simp [Ser2Z7.coeQ7, omegaSer2Z7, omegaSerZ7, xSer2Z7, xSerZ7, invDQSer2Z7, invDQSerZ7,
          ofSer5Z7, Ser5Z7.toSer2, omegaSer, coeQ7_ofAInfZ7]
    have hom1 : Ser2Z7.coeQ7 (omegaSer2Z7 1) = Ser2Z7.coeQ7 ySer2Z7 * Ser2Z7.coeQ7 invDQSer2Z7 := by
      apply Ser2Q7.ext <;>
        simp [Ser2Z7.coeQ7, omegaSer2Z7, omegaSerZ7, ySer2Z7, ySerZ7, invDQSer2Z7, invDQSerZ7,
          ofSer5Z7, Ser5Z7.toSer2, omegaSer, coeQ7_ofAInfZ7]
    have hom2 : Ser2Z7.coeQ7 (omegaSer2Z7 2) = Ser2Z7.coeQ7 zSer2Z7 * Ser2Z7.coeQ7 invDQSer2Z7 := by
      apply Ser2Q7.ext <;>
        simp [Ser2Z7.coeQ7, omegaSer2Z7, omegaSerZ7, zSer2Z7, zSerZ7, invDQSer2Z7, invDQSerZ7,
          ofSer5Z7, Ser5Z7.toSer2, omegaSer, coeQ7_ofAInfZ7]
    change Ser2Z7.coeHom bwSer = _
    dsimp only [bwSer]
    rw [map_mul, map_mul]
    change Ser2Z7.coeQ7 (phiWXY_hom Ser2Z7.ofZ7Hom (Ser2Z7.ofZ7 x1) (Ser2Z7.ofZ7 y1) (Ser2Z7.ofZ7 z1) xSer2Z7 ySer2Z7 zSer2Z7) *
      Ser2Z7.coeQ7 (Ser2Z7.inv mSer hm) * Ser2Z7.coeQ7 invDQSer2Z7 = _
    rw [hphi, hom0, hom1, hom2]
    set P0 := phi0XY (Ser2Q7.ofQ7 X1q) (Ser2Q7.ofQ7 Y1q) (Ser2Q7.ofQ7 Z1q)
      (Ser2Z7.coeQ7 xSer2Z7) (Ser2Z7.coeQ7 ySer2Z7) (Ser2Z7.coeQ7 zSer2Z7)
    set c0 := Ser2Q7.ofQ7 (DiskSpec.invEtaDenZ7 * (-117576 * X1q - 1489814 * Y1q + 101042 * Z1q))
    set c1 := Ser2Q7.ofQ7 (DiskSpec.invEtaDenZ7 * (-1489814 * X1q + 1058958 * Y1q - 3571296 * Z1q))
    set c2 := Ser2Q7.ofQ7 (DiskSpec.invEtaDenZ7 * (101042 * X1q - 3571296 * Y1q - 2004450 * Z1q))
    calc (P0 + Ser2Z7.coeQ7 mSer * (c0 * Ser2Z7.coeQ7 xSer2Z7 + c1 * Ser2Z7.coeQ7 ySer2Z7 + c2 * Ser2Z7.coeQ7 zSer2Z7)) *
            Ser2Z7.coeQ7 (Ser2Z7.inv mSer hm) * Ser2Z7.coeQ7 invDQSer2Z7
        = (P0 * Ser2Z7.coeQ7 invDQSer2Z7) * Ser2Z7.coeQ7 (Ser2Z7.inv mSer hm) +
          (Ser2Z7.coeQ7 mSer * Ser2Z7.coeQ7 (Ser2Z7.inv mSer hm)) *
            (c0 * (Ser2Z7.coeQ7 xSer2Z7 * Ser2Z7.coeQ7 invDQSer2Z7)
             + c1 * (Ser2Z7.coeQ7 ySer2Z7 * Ser2Z7.coeQ7 invDQSer2Z7)
             + c2 * (Ser2Z7.coeQ7 zSer2Z7 * Ser2Z7.coeQ7 invDQSer2Z7)) := by ring
      _ = _ := by rw [hmul1, one_mul]
  let LGq : ℚ_[7] := (X1q + Y1q + Z1q) * g3XY X1q Y1q Z1q
  let m1q : AInfQ7 := AInfQ7.scale (-Y1q) (ofAInfQ7 xSer.s1)
  have hinv_mSer :
      Ser2Q7.ofQ7 (LGq ^ 3) * Ser2Z7.coeQ7 (Ser2Z7.inv mSer hm) =
      ⟨AInfQ7.scale LGq (adjXY_Q7 X1q Y1q ^ 2),
       AInfQ7.scale (-2) (m1q * adjXY_Q7 X1q Y1q ^ 3)⟩ := by
    have hm_val : Ser2Z7.coeQ7 mSer =
        ⟨(⟨X1q, -Y1q, 0, 0⟩ : AInfQ7) ^ 2,
         AInfQ7.scale 2 ((⟨X1q, -Y1q, 0, 0⟩ : AInfQ7) * m1q)⟩ := by
      have hlin : Ser2Z7.coeQ7 (Ser2Z7.ofZ7 x1 * ySer2Z7 - Ser2Z7.ofZ7 y1 * xSer2Z7) =
          ⟨(⟨X1q, -Y1q, 0, 0⟩ : AInfQ7), m1q⟩ := by
        change Ser2Z7.coeHom (Ser2Z7.ofZ7 x1 * ySer2Z7 - Ser2Z7.ofZ7 y1 * xSer2Z7) = _
        rw [map_sub, map_mul, map_mul]
        have hx0 : (Ser2Z7.coeHom xSer2Z7).s0 = AInfQ7.alpha := by
          change AInfZ7.coeQ7 (ofAInfZ7 xSer.s0 isZ7Integral_xSer.1) = _; rw [coeQ7_ofAInfZ7]
          apply AInfQ7.ext <;> simp [ofAInfQ7, xSer, uSer, AInfQ7.alpha]
        have hx1 : (Ser2Z7.coeHom xSer2Z7).s1 = ofAInfQ7 xSer.s1 := by
          change AInfZ7.coeQ7 (ofAInfZ7 xSer.s1 isZ7Integral_xSer.2.1) = _; rw [coeQ7_ofAInfZ7]
        have hy0 : (Ser2Z7.coeHom ySer2Z7).s0 = 1 := by
          change AInfZ7.coeQ7 (ofAInfZ7 ySer.s0 isZ7Integral_ySer.1) = _; rw [coeQ7_ofAInfZ7]
          apply AInfQ7.ext <;> simp [ofAInfQ7, ySer]
        have hy1 : (Ser2Z7.coeHom ySer2Z7).s1 = 0 := by
          change AInfZ7.coeQ7 (ofAInfZ7 ySer.s1 isZ7Integral_ySer.2.1) = _; rw [coeQ7_ofAInfZ7]
          apply AInfQ7.ext <;> simp [ofAInfQ7, ySer]
        apply Ser2Q7.ext
        · simp only [Ser2Q7.sub_s0, Ser2Q7.mul_s0, hx0, hy0]
          apply AInfQ7.ext <;>
            simp [Ser2Z7.coeHom, Ser2Z7.coeQ7, AInfZ7.coeQ7, AInfZ7.ofZ7, AInfQ7.alpha, X1q, Y1q,
              AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
        · simp only [Ser2Q7.sub_s1, Ser2Q7.mul_s1, hx0, hx1, hy0, hy1]
          apply AInfQ7.ext <;>
            simp [Ser2Z7.coeHom, Ser2Z7.coeQ7, AInfZ7.coeQ7, AInfZ7.ofZ7, m1q, AInfQ7.scale, Y1q,
              AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
      change Ser2Z7.coeHom ((Ser2Z7.ofZ7 x1 * ySer2Z7 - Ser2Z7.ofZ7 y1 * xSer2Z7) ^ 2) = _
      rw [map_pow]
      change (Ser2Z7.coeQ7 (Ser2Z7.ofZ7 x1 * ySer2Z7 - Ser2Z7.ofZ7 y1 * xSer2Z7)) ^ 2 = _
      rw [hlin, sq]
      apply Ser2Q7.ext
      · exact (sq _).symm
      · apply AInfQ7.ext <;> simp [AInfQ7.scale, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3] <;> ring
    have hprod : Ser2Z7.coeQ7 mSer *
        ⟨AInfQ7.scale LGq (adjXY_Q7 X1q Y1q ^ 2), AInfQ7.scale (-2) (m1q * adjXY_Q7 X1q Y1q ^ 3)⟩ =
        Ser2Q7.ofQ7 (LGq ^ 3) := by
      have hadj : (⟨X1q, -Y1q, 0, 0⟩ : AInfQ7) * adjXY_Q7 X1q Y1q = AInfQ7.ofQ7 LGq := by
        simpa [LGq, hQq, add_zero] using mul_adjXY_Q7 X1q Y1q Z1q
      have hsc_eq : ∀ (q : ℚ_[7]) (a : AInfQ7), AInfQ7.scale q a = AInfQ7.ofQ7 q * a := fun _ _ => by
        apply AInfQ7.ext <;> simp [AInfQ7.scale, AInfQ7.ofQ7, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
      have hof_pow : ∀ (q : ℚ_[7]) (n : ℕ), AInfQ7.ofQ7 (q ^ n) = (AInfQ7.ofQ7 q) ^ n := fun q n => by
        induction n with
        | zero => apply AInfQ7.ext <;> simp [AInfQ7.ofQ7]
        | succ k ih =>
          rw [pow_succ, pow_succ, ← ih]
          apply AInfQ7.ext <;> simp [AInfQ7.ofQ7, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
      rw [hm_val]
      apply Ser2Q7.ext
      · simp only [Ser2Q7.mul_s0, Ser2Q7.ofQ7_s0, hsc_eq, hof_pow]
        calc (⟨X1q, -Y1q, 0, 0⟩ : AInfQ7) ^ 2 * (AInfQ7.ofQ7 LGq * adjXY_Q7 X1q Y1q ^ 2)
            = AInfQ7.ofQ7 LGq * ((⟨X1q, -Y1q, 0, 0⟩ : AInfQ7) * adjXY_Q7 X1q Y1q) ^ 2 := by ring
          _ = AInfQ7.ofQ7 LGq ^ 3 := by rw [hadj]; ring
      · simp only [Ser2Q7.mul_s1, Ser2Q7.ofQ7_s1, hsc_eq]
        have h2neg : AInfQ7.ofQ7 (-2 : ℚ_[7]) = -(AInfQ7.ofQ7 2) := by
          apply AInfQ7.ext <;> simp [AInfQ7.ofQ7]
        rw [h2neg]
        calc (⟨X1q, -Y1q, 0, 0⟩ : AInfQ7) ^ 2 * (-AInfQ7.ofQ7 2 * (m1q * adjXY_Q7 X1q Y1q ^ 3)) +
              AInfQ7.ofQ7 2 * ((⟨X1q, -Y1q, 0, 0⟩ : AInfQ7) * m1q) * (AInfQ7.ofQ7 LGq * adjXY_Q7 X1q Y1q ^ 2)
            = AInfQ7.ofQ7 2 * m1q * ((⟨X1q, -Y1q, 0, 0⟩ : AInfQ7) * adjXY_Q7 X1q Y1q) *
                (AInfQ7.ofQ7 LGq * adjXY_Q7 X1q Y1q - ((⟨X1q, -Y1q, 0, 0⟩ : AInfQ7) * adjXY_Q7 X1q Y1q) * adjXY_Q7 X1q Y1q) := by ring
          _ = 0 := by rw [hadj]; ring
    have hmul1 : Ser2Z7.coeQ7 (Ser2Z7.inv mSer hm) * Ser2Z7.coeQ7 mSer = 1 := by
      change Ser2Z7.coeHom (Ser2Z7.inv mSer hm) * Ser2Z7.coeHom mSer = 1
      rw [← map_mul, Ser2Z7.inv_mul, map_one]
    calc Ser2Q7.ofQ7 (LGq ^ 3) * Ser2Z7.coeQ7 (Ser2Z7.inv mSer hm)
        = (Ser2Z7.coeQ7 (Ser2Z7.inv mSer hm) * Ser2Z7.coeQ7 mSer) *
            ⟨AInfQ7.scale LGq (adjXY_Q7 X1q Y1q ^ 2), AInfQ7.scale (-2) (m1q * adjXY_Q7 X1q Y1q ^ 3)⟩ := by
            rw [← hprod]; ring
      _ = _ := by rw [hmul1, one_mul]
  have hcup_add : ∀ u v : Ser2Q7, cupInf2Q7 (u + v) j = cupInf2Q7 u j + cupInf2Q7 v j := fun u v => by
    simp only [cupInf2Q7, Ser2Q7.sum_s0, Ser2Q7.sum_s1, add_mul]
    have hsc : ∀ a b : AInfQ7, AInfQ7.scale (1 / 2) (a + b) = AInfQ7.scale (1 / 2) a + AInfQ7.scale (1 / 2) b := fun _ _ => by
      apply AInfQ7.ext <;> simp [AInfQ7.scale] <;> ring
    rw [hsc, ← AInfQ7.trace_add]
    congr 1; ring
  have hcup_ofQ7 : ∀ (c : ℚ_[7]) (u : Ser2Q7), cupInf2Q7 (Ser2Q7.ofQ7 c * u) j = c * cupInf2Q7 u j := fun c u => by
    unfold cupInf2Q7
    rw [← AInfQ7.trace_scale, Ser2Q7.mul_s0, Ser2Q7.mul_s1, Ser2Q7.ofQ7_s0, Ser2Q7.ofQ7_s1, zero_mul, add_zero]
    congr 1
    apply AInfQ7.ext <;>
      simp [AInfQ7.scale, AInfQ7.ofQ7, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3] <;> ring
  have hcup_om : ∀ i : Fin 3, cupInf2Q7 (Ser2Z7.coeQ7 (omegaSer2Z7 i)) j = if i = j then 1 else 0 := fun i => by
    rw [← coe_cupInf2Z7, cupInf2Z7_omega_eta]; split_ifs <;> simp
  have hLG3_ne : LGq ^ 3 ≠ 0 := pow_ne_zero 3 hLGq
  apply mul_left_cancel₀ hLG3_ne
  rw [← hcup_ofQ7, hbw_split, mul_add, mul_add, mul_add, hcup_add, hcup_add, hcup_add]
  have hrew1 : Ser2Q7.ofQ7 (LGq ^ 3) *
      ((phi0XY (Ser2Q7.ofQ7 X1q) (Ser2Q7.ofQ7 Y1q) (Ser2Q7.ofQ7 Z1q)
          (Ser2Z7.coeQ7 xSer2Z7) (Ser2Z7.coeQ7 ySer2Z7) (Ser2Z7.coeQ7 zSer2Z7) *
        Ser2Z7.coeQ7 invDQSer2Z7) * Ser2Z7.coeQ7 (Ser2Z7.inv mSer hm)) =
      (phi0XY (Ser2Q7.ofQ7 X1q) (Ser2Q7.ofQ7 Y1q) (Ser2Q7.ofQ7 Z1q)
          (Ser2Z7.coeQ7 xSer2Z7) (Ser2Z7.coeQ7 ySer2Z7) (Ser2Z7.coeQ7 zSer2Z7) *
        Ser2Z7.coeQ7 invDQSer2Z7) * (Ser2Q7.ofQ7 (LGq ^ 3) * Ser2Z7.coeQ7 (Ser2Z7.inv mSer hm)) := by ring
  rw [hrew1, phi0XY_inf_Q7, hinv_mSer]
  simp only [hcup_ofQ7, hcup_om]
  have hrhs : LGq ^ 3 * ((pEtaNum j x1 y1 z1 * DiskSpec.invEtaDenZ7 * (invOfToZModNeZero (x1 + y1 + z1) hL1) ^ 3 : ℤ_[7]) : ℚ_[7]) =
      g3XY X1q Y1q Z1q ^ 3 * (pEtaNum j X1q Y1q Z1q * (etaDen : ℚ_[7])⁻¹) := by
    have hmap_pEta : ((pEtaNum j x1 y1 z1 : ℤ_[7]) : ℚ_[7]) = pEtaNum j X1q Y1q Z1q := by
      change coeZ7Q7 (pEtaNum j x1 y1 z1) = _
      fin_cases j <;>
        (simp only [pEtaNum, pEtaNum0, pEtaNum1, pEtaNum2, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]; rfl)
    rw [PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow, hmap_pEta, hinvEta, hinvL1]
    have hL13 : (X1q + Y1q + Z1q) ^ 3 * ((X1q + Y1q + Z1q)⁻¹) ^ 3 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hL1q, one_pow]
    dsimp only [LGq]
    rw [mul_pow]
    calc (X1q + Y1q + Z1q) ^ 3 * g3XY X1q Y1q Z1q ^ 3 * (pEtaNum j X1q Y1q Z1q * (etaDen : ℚ_[7])⁻¹ * ((X1q + Y1q + Z1q)⁻¹) ^ 3)
        = ((X1q + Y1q + Z1q) ^ 3 * ((X1q + Y1q + Z1q)⁻¹) ^ 3) * (g3XY X1q Y1q Z1q ^ 3 * (pEtaNum j X1q Y1q Z1q * (etaDen : ℚ_[7])⁻¹)) := by ring
      _ = g3XY X1q Y1q Z1q ^ 3 * (pEtaNum j X1q Y1q Z1q * (etaDen : ℚ_[7])⁻¹) := by rw [hL13, one_mul]
  rw [hrhs]
  let N0 : AInfQ7 := ⟨stepB_N0_c0 X1q Y1q Z1q, stepB_N0_c1 X1q Y1q Z1q, stepB_N0_c2 X1q Y1q Z1q, stepB_N0_c3 X1q Y1q Z1q⟩
  let N1 : AInfQ7 := ⟨stepB_N1_c0 X1q Y1q Z1q, stepB_N1_c1 X1q Y1q Z1q, stepB_N1_c2 X1q Y1q Z1q, stepB_N1_c3 X1q Y1q Z1q⟩
  let A2 : AInfQ7 := ⟨adj2_c0 X1q Y1q, adj2_c1 X1q Y1q, adj2_c2 X1q Y1q, adj2_c3 X1q Y1q⟩
  let M3 : AInfQ7 := ⟨m1adj3_c0 X1q Y1q, m1adj3_c1 X1q Y1q, m1adj3_c2 X1q Y1q, m1adj3_c3 X1q Y1q⟩
  have htr_split : ∀ (e0 e1 : AInf),
      (etaSer j).s0 = e0 → (etaSer j).s1 = e1 →
      cupInf2Q7 (⟨N0, N1⟩ * ⟨AInfQ7.scale LGq (adjXY_Q7 X1q Y1q ^ 2), AInfQ7.scale (-2) (m1q * adjXY_Q7 X1q Y1q ^ 3)⟩) j =
      LGq * (N0 * A2 * ofAInfQ7 e1).trace - (N0 * M3 * ofAInfQ7 e0).trace + (1 / 2) * LGq * (N1 * A2 * ofAInfQ7 e0).trace := by
    intro e0 e1 he0 he1
    unfold cupInf2Q7
    rw [he0, he1, adjXY_Q7_sq, m1_mul_adjXY_Q7_cube]
    have hsc : ∀ (c : ℚ_[7]) (a : AInfQ7), AInfQ7.scale c a = AInfQ7.ofQ7 c * a := fun _ _ => by
      apply AInfQ7.ext <;> simp [AInfQ7.scale, AInfQ7.ofQ7, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
    have h1 : (N0 * AInfQ7.scale LGq A2) * ofAInfQ7 e1 = AInfQ7.scale LGq (N0 * A2 * ofAInfQ7 e1) := by
      simp only [hsc]; ring
    have h2 : AInfQ7.scale (1 / 2) ((N0 * AInfQ7.scale (-2) M3 + N1 * AInfQ7.scale LGq A2) * ofAInfQ7 e0) =
        AInfQ7.scale (-1) (N0 * M3 * ofAInfQ7 e0) + AInfQ7.scale ((1 / 2) * LGq) (N1 * A2 * ofAInfQ7 e0) := by
      have hmul_of : ∀ a b : ℚ_[7], AInfQ7.ofQ7 (a * b) = AInfQ7.ofQ7 a * AInfQ7.ofQ7 b := fun _ _ => by
        apply AInfQ7.ext <;> simp [AInfQ7.ofQ7, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
      have hhalf2 : AInfQ7.ofQ7 (1 / 2 : ℚ_[7]) * AInfQ7.ofQ7 (-2 : ℚ_[7]) = AInfQ7.ofQ7 (-1 : ℚ_[7]) := by
        rw [← hmul_of]; norm_num
      simp only [hsc, hmul_of]
      calc AInfQ7.ofQ7 (1 / 2) * ((N0 * (AInfQ7.ofQ7 (-2) * M3) + N1 * (AInfQ7.ofQ7 LGq * A2)) * ofAInfQ7 e0)
          = (AInfQ7.ofQ7 (1 / 2) * AInfQ7.ofQ7 (-2)) * (N0 * M3 * ofAInfQ7 e0) +
            (AInfQ7.ofQ7 (1 / 2) * AInfQ7.ofQ7 LGq) * (N1 * A2 * ofAInfQ7 e0) := by ring
        _ = AInfQ7.ofQ7 (-1) * (N0 * M3 * ofAInfQ7 e0) +
            (AInfQ7.ofQ7 (1 / 2) * AInfQ7.ofQ7 LGq) * (N1 * A2 * ofAInfQ7 e0) := by rw [hhalf2]
    change ((N0 * AInfQ7.scale LGq A2) * ofAInfQ7 e1 +
      AInfQ7.scale (1 / 2) ((N0 * AInfQ7.scale (-2) M3 + N1 * AInfQ7.scale LGq A2) * ofAInfQ7 e0)).trace = _
    rw [h1, h2, AInfQ7.trace_add, AInfQ7.trace_add, AInfQ7.trace_scale, AInfQ7.trace_scale, AInfQ7.trace_scale]
    ring
  rcases etaSer_s0_s1 j with ⟨he0, he1⟩
  have htr_j := htr_split (eta2_s0 j) (eta2_s1 j) he0 he1
  change cupInf2Q7 (⟨N0, N1⟩ * ⟨AInfQ7.scale LGq (adjXY_Q7 X1q Y1q ^ 2), AInfQ7.scale (-2) (m1q * adjXY_Q7 X1q Y1q ^ 3)⟩) j + _ = _
  rw [htr_j, hinvEta]
  fin_cases j
  · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, A2, M3]
    rw [trace_dualA0, trace_dualB0, trace_dualC0]
    have hid :
        LGq * (N0.c0 * dualA0_c0 X1q Y1q + N0.c1 * dualA0_c1 X1q Y1q + N0.c2 * dualA0_c2 X1q Y1q + N0.c3 * dualA0_c3 X1q Y1q)
        - (N0.c0 * dualB0_c0 X1q Y1q + N0.c1 * dualB0_c1 X1q Y1q + N0.c2 * dualB0_c2 X1q Y1q + N0.c3 * dualB0_c3 X1q Y1q)
        + (1 / 2) * LGq * (N1.c0 * dualC0_c0 X1q Y1q + N1.c1 * dualC0_c1 X1q Y1q + N1.c2 * dualC0_c2 X1q Y1q + N1.c3 * dualC0_c3 X1q Y1q)
        + LGq ^ 3 * ((etaDen : ℚ_[7])⁻¹ * (-117576 * X1q - 1489814 * Y1q + 101042 * Z1q))
        - g3XY X1q Y1q Z1q ^ 3 * (pEtaNum 0 X1q Y1q Z1q * (etaDen : ℚ_[7])⁻¹) =
        stepB_quo0 X1q Y1q Z1q * qfPoly X1q Y1q Z1q := by
      simp only [LGq, etaDen, g3XY, pEtaNum, pEtaNum0, qfPoly, N0, N1,
        stepB_N0_c0, stepB_N0_c1, stepB_N0_c2, stepB_N0_c3,
        stepB_N1_c0, stepB_N1_c1, stepB_N1_c2, stepB_N1_c3,
        dualA0_c0, dualA0_c1, dualA0_c2, dualA0_c3,
        dualB0_c0, dualB0_c1, dualB0_c2, dualB0_c3,
        dualC0_c0, dualC0_c1, dualC0_c2, dualC0_c3, stepB_quo0]
      push_cast; ring
    rw [hQq, mul_zero] at hid
    simpa [mul_one, mul_zero, add_zero] using sub_eq_zero.mp hid
  · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, A2, M3]
    rw [trace_dualA1, trace_dualB1, trace_dualC1]
    have hid :
        LGq * (N0.c0 * dualA1_c0 X1q Y1q + N0.c1 * dualA1_c1 X1q Y1q + N0.c2 * dualA1_c2 X1q Y1q + N0.c3 * dualA1_c3 X1q Y1q)
        - (N0.c0 * dualB1_c0 X1q Y1q + N0.c1 * dualB1_c1 X1q Y1q + N0.c2 * dualB1_c2 X1q Y1q + N0.c3 * dualB1_c3 X1q Y1q)
        + (1 / 2) * LGq * (N1.c0 * dualC1_c0 X1q Y1q + N1.c1 * dualC1_c1 X1q Y1q + N1.c2 * dualC1_c2 X1q Y1q + N1.c3 * dualC1_c3 X1q Y1q)
        + LGq ^ 3 * ((etaDen : ℚ_[7])⁻¹ * (-1489814 * X1q + 1058958 * Y1q - 3571296 * Z1q))
        - g3XY X1q Y1q Z1q ^ 3 * (pEtaNum 1 X1q Y1q Z1q * (etaDen : ℚ_[7])⁻¹) =
        stepB_quo1 X1q Y1q Z1q * qfPoly X1q Y1q Z1q := by
      simp only [LGq, etaDen, g3XY, pEtaNum, pEtaNum1, qfPoly, N0, N1,
        stepB_N0_c0, stepB_N0_c1, stepB_N0_c2, stepB_N0_c3,
        stepB_N1_c0, stepB_N1_c1, stepB_N1_c2, stepB_N1_c3,
        dualA1_c0, dualA1_c1, dualA1_c2, dualA1_c3,
        dualB1_c0, dualB1_c1, dualB1_c2, dualB1_c3,
        dualC1_c0, dualC1_c1, dualC1_c2, dualC1_c3, stepB_quo1]
      push_cast; ring
    rw [hQq, mul_zero] at hid
    simpa [mul_one, mul_zero, add_zero, zero_add] using sub_eq_zero.mp hid
  · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, A2, M3]
    rw [trace_dualA2, trace_dualB2, trace_dualC2]
    have hid :
        LGq * (N0.c0 * dualA2_c0 X1q Y1q + N0.c1 * dualA2_c1 X1q Y1q + N0.c2 * dualA2_c2 X1q Y1q + N0.c3 * dualA2_c3 X1q Y1q)
        - (N0.c0 * dualB2_c0 X1q Y1q + N0.c1 * dualB2_c1 X1q Y1q + N0.c2 * dualB2_c2 X1q Y1q + N0.c3 * dualB2_c3 X1q Y1q)
        + (1 / 2) * LGq * (N1.c0 * dualC2_c0 X1q Y1q + N1.c1 * dualC2_c1 X1q Y1q + N1.c2 * dualC2_c2 X1q Y1q + N1.c3 * dualC2_c3 X1q Y1q)
        + LGq ^ 3 * ((etaDen : ℚ_[7])⁻¹ * (101042 * X1q - 3571296 * Y1q - 2004450 * Z1q))
        - g3XY X1q Y1q Z1q ^ 3 * (pEtaNum 2 X1q Y1q Z1q * (etaDen : ℚ_[7])⁻¹) =
        stepB_quo2 X1q Y1q Z1q * qfPoly X1q Y1q Z1q := by
      simp only [LGq, etaDen, g3XY, pEtaNum, pEtaNum2, qfPoly, N0, N1,
        stepB_N0_c0, stepB_N0_c1, stepB_N0_c2, stepB_N0_c3,
        stepB_N1_c0, stepB_N1_c1, stepB_N1_c2, stepB_N1_c3,
        dualA2_c0, dualA2_c1, dualA2_c2, dualA2_c3,
        dualB2_c0, dualB2_c1, dualB2_c2, dualB2_c3,
        dualC2_c0, dualC2_c1, dualC2_c2, dualC2_c3, stepB_quo2]
      push_cast; ring
    rw [hQq, mul_zero] at hid
    simpa [mul_one, mul_zero, add_zero, zero_add] using sub_eq_zero.mp hid

end
end BdmtvSplitCartan13.Stage4
