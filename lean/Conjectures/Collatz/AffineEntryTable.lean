import Conjectures.Collatz.AffineEntryTable.ScaleMatch
import Conjectures.Collatz.AffineEntryTable.LogSeparation

/- A signed test function controls the entire table at once. The proof
allows a uniform clock shift for every starting scale. It compares
two enlarged intervals after matching their lengths with a rotation.
A mixed block is charged to the preceding block of starting points.

The 78 supporting real logarithm modules are a port of Rohit Kumar
Jha, Rational approximation to log base 2 of 3, LogarithmExtension,
LogRatioMain.logRatio_eventual_lower_bound, release v1.
https://github.com/rohitkrjha/log23-measure
https://doi.org/10.5281/zenodo.23256301
Copyright 2026 Rohit Kumar Jha. Apache License 2.0 as in the repository LICENSE.
Source archive SHA-256
ed546226de97df5333e72e3c4035852465c865643d57f7b0da683f821d534856

Modified for 4.36 and Goldbach by Astra. The spectrum corollaries are
omitted. The final rational approximation inequality is written out
directly. The changes include imports, diagnostics, attributes, and
proofs needed to accommodate the new toolchain. The common mathematical
library is imported from the verified OpenAIPiExponent port.

LOG23-MEASURE: SOURCE ATTRIBUTION

Original LogarithmExtension contributions and the accompanying
publication-specific scripts:
  Copyright 2026 Rohit Kumar Jha
  Licensed under the Apache License, Version 2.0.

The two-base development adapts the separated-weight interpolation and
Taylor-determinant framework of OpenAI's “The irrationality exponent of
pi is 2” and relies on substantial OpenAI formal infrastructure.
The new ratio-specific modules retain their existing source comments.
The dependency-closure verifier adapts the earlier VerifyGeneralLog
verifier, as stated in its source.

Bundled third-party formal library:
  OpenAI math, revision adc7f1241b42e322a6451854ab7e4b4c146bf78a
  https://github.com/openai/math
  Retained licenses:
    vendor/openai-math/LICENSE
    vendor/openai-math/lean/LICENSE

The vendored sources are copied byte-for-byte from the verified local
snapshot. SOURCE-INVENTORY.json records their original paths and hashes.
The publication package does not alter upstream proof modules.

External dependency:
  mathlib4 and its transitive dependencies, at the revisions recorded in
  lake-manifest.json. They are not redistributed in this archive and
  retain their respective licenses.

The manuscript and manuscript sources are separately licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0).
That license does not replace any software license.
-/

theorem Conjectures.Collatz.AffineEntryTable : (by
  classical
  exact (let T : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2; let R : Finset ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun S x v u w => v ∈ S ∧ T^[u] x = v ∧ (∀ j : ℕ, j < u → T^[j] x ∉ S) ∧ w = (Finset.range u).sum (fun i => T^[i] x % 2); let cnt : ℕ → (ℕ → Prop) → ℝ := fun n p => ((@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card : ℝ); ∃ C : ℝ, 0 < C ∧ ∀ (X t m l a k : ℕ) (S : Finset ℕ), 0 < t → 2 * t ≤ X → 0 < m → 0 < l → a + k * l ≤ 2 * X → S ⊆ Finset.Icc 1 t → let z := Real.log ((X : ℝ) / (t : ℝ)); let F : ℕ → ℝ := fun v => cnt (2 * X) (fun i => ∃ u w : ℕ, R S (i + 1) v u w); let G : ℕ → ℕ → ℕ → ℝ := fun v r s => cnt k (fun j => ∃ u w : ℕ, u % m = r ∧ w % m = s ∧ ∀ i : ℕ, i < l → R S (a + j * l + i + 1) v u w); S.sum (fun v => (Finset.range m).sum (fun r => (Finset.range m).sum (fun s => |(l : ℝ) * G v r s - (k : ℝ) * l * F v / (2 * (X : ℝ) * (m : ℝ) ^ 2)|))) ≤ C * X * (Real.rpow ((m : ℝ) ^ 11 / z) (1 / 9) + (1 + Real.log (l : ℝ)) ^ 3 / Real.sqrt z))) := by
  classical
  intro T R cnt
  exact EntryTable.result EntryTable.separate
