# HLS 带符号配对输入 / Signed HLS pairing input

[Lean 源码 / Lean source](../../../../lean/ResearchSupport/Tfc/HlsClosure.lean) has been built on Lean 4.36.0 with the pinned Mathlib. Its public entry points cover absolute product-measure integrability, a nonsharp bilinear bound and an Lᵗ pairing. The Riesz normalization and diagonal convention are checked at each consumer. Sharp equality classification is a separate input.

This single-file port preserves the upstream Apache-2.0 notices. The assembly retains the mathematical argument, adjusts module visibility for a standalone file and adapts one ancillary smooth-evaluation step to the locked Mathlib.

[Pinned upstream sources](sources.json) · [PaperLib license](PaperLib-LICENSE.txt) · [TauCeti license](TauCeti-LICENSE.txt)
