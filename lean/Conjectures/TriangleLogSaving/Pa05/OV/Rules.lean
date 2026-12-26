import Conjectures.TriangleLogSaving.Pa05.OV.Catalog

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

namespace XFour
open Finset

def recovers (T : Finset ℕ) : Prop := tag T < 682 ∧ S (tag T) = T
instance (T : Finset ℕ) : Decidable (recovers T) := by unfold recovers; infer_instance

def u (i : ℕ) : ℤ := ↑((0x1295838f5ffc04485c71aaf45f390535441eeea35c0f67a77e6282bb10df5e9911f307ae0d37388a97fa4e5b03801d8d19e5229db313b8c7f22ec46b01de6d0d7b627da29c09b6dc28910fca27b26b35b86da2598dd1fc607ebb659a585188e48547a993aec989f7ae8ebe0760d873a92ce63e17192e87a0974a23ca0e81b007a472b77bf16661046d0d9eea7b7b4cfeaa1e504795d04fe0ea700e149acea7db76786cc1c95e22ae339089881c353c06210631376ab5da52cc86562254f2bce19838946b3af6e7e4edccc6cfc24b73a5c1e24f6faa814ddc61ddaac724ceadc90224a526767af34ebf9969a6d3dc7f1f6044c06a48d7e03417563ec1f05b4f5666f2ecd5e696a4d190c6d4e138ea91f0eaf27837824f0374c09b0d32ecc8c8e552469f7db76fb3f12b7e316310dfe3ce3283a9f979242ff5d2a0a87134dda55125424f6514cb36103aae6846d18d8fe6cd02b5b20123b6dd2532eeed13eb4232b5cb927eccafee1a7434b4e6f22bf81ecc8b5898abc78b0e5f7dd3175986b5d41e379773aede20d8caca2ffeddec6fd1bafdb33e238c2f26b5254935675ec3426cf223b66fe88a89ce3458905dc1552cfc36e041b181ae0389d214377fa04c04d41d9ba0f03956258139148d27218b68ae6c440527139f6d2cbeff9 >>> (21*i)) % 2097152) - 1048576
def v (i : ℕ) : ℤ := ↑((0x106c4e86e2eead6b5ad6b084210c6318c35b06c21084217bdef78421084210842108421084210739d0842108421084210442108420d8420d84210842108420d4422d84210822108221084210842108360d84210842106c2116a2114421084210845ce7452e346ce739ae3b9d775dce73b2e >>> (5*i)) % 32) - 16
def w (i : ℕ) : ℤ := ↑((0x107498d7d2719ce739ce7084210a5294a39d074210842139ce7384210842108421084210842108c6308421084210842106c2108420f8420f84210842108420f6c24f842108361083610842108421083e0f84210842107c2127b6126c21084210849ce73d6e5422e7398e5b9d2749ce73a2e >>> (5*i)) % 32) - 16

def minor (i j : ℕ) : ℤ := u i * v j - u j * v i
def test3 (i j k : ℕ) : Prop :=
    w i * minor j k - w j * minor i k + w k * minor i j ≠ 0 ∨
    (minor i j = 0 ∧ minor i k ≠ 0) ∨ (minor i k = 0 ∧ minor i j ≠ 0) ∨
    (minor j k = 0 ∧ minor i j ≠ 0) ∨ recovers {i,j,k}
instance (i j k : ℕ) : Decidable (test3 i j k) := by unfold test3; infer_instance

def root (i : ℕ) : Prop :=
  u i ≠ 0 ∧ ∀ j ∈ nbr i, (minor i j ≠ 0 ∨ recovers {i,j}) ∧ ∀ k ∈ nbr i ∩ nbr j, test3 i j k
instance (i : ℕ) : Decidable (root i) := by unfold root; infer_instance
end XFour
