# Liouville square-divisor identity over binary polynomials

本题沿用 Char2Chowla 的三个模块中的证明，下列文件与本仓库先前收录的版本相符。

[`L-goldbach-port-binary-poly-liouville-square-divisor`](PortBinaryPolyLiouvilleSquareDivisor.lean)
uses Lean code by `nap` and `CappuChira` from
[CappuChira/fq-char2-full-chowla-collapse at `765ef4ebd7a438c2b149939b82ec99f6fffbb600`](https://github.com/CappuChira/fq-char2-full-chowla-collapse/tree/765ef4ebd7a438c2b149939b82ec99f6fffbb600).
The same code appears in [`Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ea1d9bd9fbf9b11db26693a9c9bed5d872fcf2cc/lean/Conjectures/Goldbach/F2tPart26LiouvilleCrownJewels.lean),
contributed by `@chenran818` in [Verify commit `ea1d9bd9fbf9b11db26693a9c9bed5d872fcf2cc`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ea1d9bd9fbf9b11db26693a9c9bed5d872fcf2cc).

## Matching files and changes

| Upstream file | Earlier GoldBach helper | Lines in [the task file](PortBinaryPolyLiouvilleSquareDivisor.lean) |
| --- | --- | --- |
| [`lean/Char2Chowla/Part5Char2PolyBridge.lean`](https://github.com/CappuChira/fq-char2-full-chowla-collapse/blob/765ef4ebd7a438c2b149939b82ec99f6fffbb600/lean/Char2Chowla/Part5Char2PolyBridge.lean#L50-L325) | [`Part45Bridge.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ea1d9bd9fbf9b11db26693a9c9bed5d872fcf2cc/lean/Conjectures/Goldbach/F2tPart26LiouvilleCrownJewels/Part45Bridge.lean#L470-L711) | 3–299, polynomial Möbius function, enumeration and Frobenius splitting |
| [`lean/Char2Chowla/Part4FullSpaceL1.lean`](https://github.com/CappuChira/fq-char2-full-chowla-collapse/blob/765ef4ebd7a438c2b149939b82ec99f6fffbb600/lean/Char2Chowla/Part4FullSpaceL1.lean#L572-L598) | [`Part45Bridge.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ea1d9bd9fbf9b11db26693a9c9bed5d872fcf2cc/lean/Conjectures/Goldbach/F2tPart26LiouvilleCrownJewels/Part45Bridge.lean#L434-L460) | 304–330, squarefreeness criterion |
| [`lean/Char2Chowla/Part26aLiouvilleSquareDivisors.lean`](https://github.com/CappuChira/fq-char2-full-chowla-collapse/blob/765ef4ebd7a438c2b149939b82ec99f6fffbb600/lean/Char2Chowla/Part26aLiouvilleSquareDivisors.lean#L14-L201) | [`Part26abc.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ea1d9bd9fbf9b11db26693a9c9bed5d872fcf2cc/lean/Conjectures/Goldbach/F2tPart26LiouvilleCrownJewels/Part26abc.lean#L19-L200) | 347–539, Liouville sign and square-divisor sum with a degree cutoff |

The port combines these excerpts in one file, imports Mathlib, omits comments
and unused declarations, and expands the local notation `A₂` to `(ZMod 2)[X]`.
The final proof identifies the finite set of monic divisors in the task,
bounds the degree of the Frobenius square root and applies
`sum_mu_squareDivisors_cutoff`. It translates the factor count to
`normalizedFactors`.

## Original notices

[`Part26aLiouvilleSquareDivisors.lean`](https://github.com/CappuChira/fq-char2-full-chowla-collapse/blob/765ef4ebd7a438c2b149939b82ec99f6fffbb600/lean/Char2Chowla/Part26aLiouvilleSquareDivisors.lean#L1)
carries the following notice. The [Apache License 2.0](../../../LICENSE)
is included at the root of this repository.

```text
/- Copyright (c) 2026 nap. Released under the Apache 2.0 license. -/
```

The earlier GoldBach helpers `Part45Bridge.lean` and `Part26abc.lean` carry
these notices, respectively.

```text
-- Copyright (c) 2026 CappuChira. MIT License.
-- Adapted from Char2Chowla (Part4FullSpaceL1 + Part5Char2PolyBridge) for the Goldbach proof bundle.

-- Copyright (c) 2026 CappuChira. MIT License.
-- Adapted from Char2Chowla (Part26aLiouvilleSquareDivisors + Part26bLiouvilleTransport + Part26cLiouvilleWeightedIdentity) for the Goldbach proof bundle.
```

The [upstream repository license](https://github.com/CappuChira/fq-char2-full-chowla-collapse/blob/765ef4ebd7a438c2b149939b82ec99f6fffbb600/LICENSE)
is reproduced below.

```text
MIT License

Copyright (c) 2026 CappuChira

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
