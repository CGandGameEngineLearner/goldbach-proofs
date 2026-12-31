import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part017
-- SPDX-License-Identifier: Apache-2.0

-- Verified
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/HeckeWeil/Money. Only elementary facts on inequalities
and real functions are included. https://www.apache.org/licenses/LICENSE-2.0
-/
namespace NFCertBc
structure Verified (p : Prop) : Prop where
  useProof : p
theorem finish (h : Verified False) : False := h.useProof
open DB NormLemma Translate Bridge
theorem yf0 (m k : ℕ) (x : ℝ) : Verified (Pay k (scale m x) (scale (Nat.add m k) x) x) :=
  ⟨@NFCertBc.payLeaf m k x⟩
theorem yf1 (k : ℕ) (a : ℝ) : Verified (Pay k a a 0) :=
  ⟨@NFCertBc.payZero k a⟩
theorem yf2 (k : ℕ) (a b c x : ℝ) (h : Verified (Pay k a b x)) : Verified (Pay k (a + c) (b + c) x) :=
  ⟨@NFCertBc.payLeft k a b c x h.useProof⟩
theorem yf3 (k : ℕ) (a b c x : ℝ) (h : Verified (Pay k a b x)) : Verified (Pay k (c + a) (c + b) x) :=
  ⟨@NFCertBc.payRight k a b c x h.useProof⟩
theorem yf4 (k : ℕ) (a b c x y : ℝ) (h : Verified (Pay k a b x)) (g : Verified (Pay k b c y)) : Verified (Pay k a c (x + y)) :=
  ⟨@NFCertBc.payPlus k a b c x y h.useProof g.useProof⟩
theorem yf5 (k : ℕ) (a b x : ℝ) (h : Verified (Pay k b a x)) : Verified (Pay k a b (-x)) :=
  ⟨@NFCertBc.payNeg k a b x h.useProof⟩
theorem yf6 (k l : ℕ) (a b x : ℝ) (h : Verified (Pay (Nat.mul k l) a b x)) : Verified (Pay k a b (scale l x)) :=
  ⟨@NFCertBc.payScale k l a b x h.useProof⟩
theorem yf7 (k : ℕ) (a b c x y : ℝ) (h : Verified (Pay k b a x)) (g : Verified (Pay k b c y)) (p : Verified (x ≤ y)) : Verified (a ≤ c) :=
  ⟨@NFCertBc.payLe k a b c x y h.useProof g.useProof p.useProof⟩
theorem yf8 (k : ℕ) (a b c x y : ℝ) (h : Verified (Pay k.succ b a x)) (g : Verified (Pay k.succ b c y)) (p : Verified (x < y)) : Verified (a < c) :=
  ⟨@NFCertBc.payLt k a b c x y h.useProof g.useProof p.useProof⟩
theorem yf9 (a b c : ℝ) (a0 : Verified (a ≤ b)) (a1 : Verified (b ≤ c)) : Verified (a ≤ c) :=
  ⟨@NFCertBc.stepLL a b c a0.useProof a1.useProof⟩
theorem yf10 (a b c : ℝ) (a0 : Verified (a ≤ b)) (a1 : Verified (b < c)) : Verified (a < c) :=
  ⟨@NFCertBc.stepLT a b c a0.useProof a1.useProof⟩
theorem yf11 (a b c : ℝ) (a0 : Verified (a < b)) (a1 : Verified (b ≤ c)) : Verified (a < c) :=
  ⟨@NFCertBc.stepTL a b c a0.useProof a1.useProof⟩
theorem yf12 (a b c : ℝ) (a0 : Verified (a < b)) (a1 : Verified (b < c)) : Verified (a < c) :=
  ⟨@NFCertBc.stepTT a b c a0.useProof a1.useProof⟩
theorem yf13 (x y : ℝ) (a0 : Verified (x = y)) : Verified (x ≤ y) :=
  ⟨@NFCertBc.weakenEq x y a0.useProof⟩
theorem yf14 (x y : ℝ) (a0 : Verified (x = y)) : Verified (y ≤ x) :=
  ⟨@NFCertBc.flipEq x y a0.useProof⟩
theorem yf15 (x : ℝ) (a0 : Verified (x < x)) : Verified (False) :=
  ⟨@NFCertBc.crash x a0.useProof⟩
theorem yf16 (a b : ℝ) (a0 : Verified (a < b)) : Verified (a ≤ b) :=
  ⟨@NFCertBc.relax a b a0.useProof⟩
theorem yf17 (a b : ℝ) (a0 : Verified (a ≤ b) → Verified False) : Verified (b < a) :=
  ⟨@NFCertBc.refuteLe a b (fun qqq => (a0 ⟨qqq⟩).useProof)⟩
theorem yf18 (a b : ℝ) (a0 : Verified (a < b) → Verified False) : Verified (b ≤ a) :=
  ⟨@NFCertBc.refuteLt a b (fun qqq => (a0 ⟨qqq⟩).useProof)⟩
theorem yf19 (x y : ℝ) (a0 : Verified (x < y)) (a1 : Verified (y ≤ x)) : Verified (False) :=
  ⟨@NFCertBc.badPair x y a0.useProof a1.useProof⟩
theorem yf20 (a b : ℕ) : Verified (qp a b = (a.succ : ℝ) / b.succ) :=
  ⟨@NFCertBc.NormLemma.qp_def a b⟩
theorem yf21 (a b : ℕ) : Verified (0 < qp a b) :=
  ⟨@NFCertBc.NormLemma.qp_pos a b⟩
theorem yf22 (a : ℕ) : Verified ((a.succ : ℝ) = qp a 0) :=
  ⟨@NFCertBc.NormLemma.qp_nat a⟩
theorem yf23 (a b c d p q : ℕ) (ok : Verified ((((a.succ.mul d.succ).add (c.succ.mul b.succ)).mul q.succ).beq ((b.succ.mul d.succ).mul p.succ) = true)) : Verified (qp a b + qp c d = qp p q) :=
  ⟨@NFCertBc.NormLemma.qp_add a b c d p q ok.useProof⟩
theorem yf24 (a b c d p q : ℕ) (ok : Verified (((a.succ.mul c.succ).mul q.succ).beq ((b.succ.mul d.succ).mul p.succ) = true)) : Verified (qp a b * qp c d = qp p q) :=
  ⟨@NFCertBc.NormLemma.qp_mul a b c d p q ok.useProof⟩
theorem yf25 (a b : ℕ) : Verified ((qp a b)⁻¹ = qp b a) :=
  ⟨@NFCertBc.NormLemma.qp_inv a b⟩
theorem yf26 (a b n p q : ℕ) (ok : Verified (((cPow a.succ n).beq p.succ && (cPow b.succ n).beq q.succ) = true)) : Verified (qp a b ^ n = qp p q) :=
  ⟨@NFCertBc.NormLemma.qp_pow a b n p q ok.useProof⟩
theorem yf27 (x : ℝ) : Verified (x = x) :=
  ⟨@NFCertBc.NormLemma.rr x⟩
theorem yf28 (x y z : ℝ) (a0 : Verified (x = y)) (a1 : Verified (y = z)) : Verified (x = z) :=
  ⟨@NFCertBc.NormLemma.tr x y z a0.useProof a1.useProof⟩
theorem yf29 (f : ℝ → ℝ) (x y : ℝ) (a0 : Verified (x = y)) : Verified (f x = f y) :=
  ⟨@NFCertBc.NormLemma.co f x y a0.useProof⟩
theorem yf30 (f : ℝ → ℝ → ℝ) (x y a b : ℝ) (a0 : Verified (x = y)) (a1 : Verified (a = b)) : Verified (f x a = f y b) :=
  ⟨@NFCertBc.NormLemma.co₂ f x y a b a0.useProof a1.useProof⟩
theorem yf31  : Verified (-(0 : ℝ) = 0) :=
  ⟨@NFCertBc.NormLemma.ne0 ⟩
theorem yf32 (x : ℝ) : Verified (- -x = x) :=
  ⟨@NFCertBc.NormLemma.nene x⟩
theorem yf33 (x : ℝ) : Verified (x + 0 = x) :=
  ⟨@NFCertBc.NormLemma.pl0 x⟩
theorem yf34 (x : ℝ) : Verified (0 + x = x) :=
  ⟨@NFCertBc.NormLemma.pl0' x⟩
theorem yf35 (x y : ℝ) : Verified (x + y = y + x) :=
  ⟨@NFCertBc.NormLemma.plcomm x y⟩
theorem yf36 (x y z : ℝ) (a0 : Verified (x + y = z)) : Verified (-x + -y = -z) :=
  ⟨@NFCertBc.NormLemma.plboth x y z a0.useProof⟩
theorem yf37 (x y z : ℝ) (a0 : Verified (z + y = x)) : Verified (x + -y = z) :=
  ⟨@NFCertBc.NormLemma.plsub x y z a0.useProof⟩
theorem yf38 (x y z : ℝ) (a0 : Verified (x + z = y)) : Verified (x + -y = -z) :=
  ⟨@NFCertBc.NormLemma.plsub' x y z a0.useProof⟩
theorem yf39 (x : ℝ) : Verified (x + -x = 0) :=
  ⟨@NFCertBc.NormLemma.plcancel x⟩
theorem yf40 (x : ℝ) : Verified (x * 0 = 0) :=
  ⟨@NFCertBc.NormLemma.ti0 x⟩
theorem yf41 (x : ℝ) : Verified (0 * x = 0) :=
  ⟨@NFCertBc.NormLemma.ti0' x⟩
theorem yf42 (x : ℝ) : Verified (x * 1 = x) :=
  ⟨@NFCertBc.NormLemma.ti1 x⟩
theorem yf43 (x : ℝ) : Verified (1 * x = x) :=
  ⟨@NFCertBc.NormLemma.ti1' x⟩
theorem yf44 (x y : ℝ) : Verified (x * y = y * x) :=
  ⟨@NFCertBc.NormLemma.ticomm x y⟩
theorem yf45 (x y : ℝ) : Verified (-x * y = -(x * y)) :=
  ⟨@NFCertBc.NormLemma.tineg x y⟩
theorem yf46 (x y : ℝ) : Verified (x * (-y) = -(x * y)) :=
  ⟨@NFCertBc.NormLemma.tineg' x y⟩
theorem yf47 (x y z : ℝ) : Verified (x * y * z = x * (y * z)) :=
  ⟨@NFCertBc.NormLemma.tiass x y z⟩
theorem yf48 (x y z : ℝ) : Verified (x * (y * z) = x * y * z) :=
  ⟨@NFCertBc.NormLemma.tiass' x y z⟩
theorem yf49  : Verified ((0 : ℝ)⁻¹ = 0) :=
  ⟨@NFCertBc.NormLemma.iv0 ⟩
theorem yf50 (x : ℝ) : Verified (x⁻¹⁻¹ = x) :=
  ⟨@NFCertBc.NormLemma.iviv x⟩
theorem yf51 (x : ℝ) : Verified ((-x)⁻¹ = -x⁻¹) :=
  ⟨@NFCertBc.NormLemma.ivneg x⟩
theorem yf52 (x : ℝ) (n : ℕ) : Verified (x ^ qp n 0 = x ^ n.succ) :=
  ⟨@NFCertBc.NormLemma.rpnat x n⟩
theorem yf53 (x : ℝ) (n : ℕ) : Verified (x ^ (-qp n 0) = (x ^ n.succ)⁻¹) :=
  ⟨@NFCertBc.NormLemma.rpnat' x n⟩
theorem yf54 (n : ℕ) : Verified ((1 : ℝ) ^ n = 1) :=
  ⟨@NFCertBc.NormLemma.poone n⟩
theorem yf55 (x : ℝ) : Verified (x ^ (1 : ℕ) = x) :=
  ⟨@NFCertBc.NormLemma.po1 x⟩
theorem yf56 (n : ℕ) : Verified ((0 : ℝ) ^ n.succ = 0) :=
  ⟨@NFCertBc.NormLemma.po0 n⟩
theorem yf57 (x : ℝ) (k : ℕ) : Verified ((-x) ^ (k.add k) = x ^ (k.add k)) :=
  ⟨@NFCertBc.NormLemma.ponegeven x k⟩
theorem yf58 (x : ℝ) (k : ℕ) : Verified ((-x) ^ ((k.add k).succ) = -(x ^ ((k.add k).succ))) :=
  ⟨@NFCertBc.NormLemma.ponegodd x k⟩
theorem yf59 (a b : ℝ) : Verified (a - b = a + -b) :=
  ⟨@NFCertBc.Translate.rsub a b⟩
theorem yf60 (a b : ℝ) : Verified (a / b = a * b⁻¹) :=
  ⟨@NFCertBc.Translate.rdiv a b⟩
theorem yf61 (a : ℝ) (b : ℕ) : Verified (a ^ b = a ^ (b : ℝ)) :=
  ⟨@NFCertBc.Translate.rpowN a b⟩
theorem yf62 (a : ℝ) (b : ℤ) : Verified (a ^ b = a ^ (b : ℝ)) :=
  ⟨@NFCertBc.Translate.rpowZ a b⟩
theorem yf63 (a b : ℝ) : Verified (min a b = -max (-a) (-b)) :=
  ⟨@NFCertBc.Translate.rmin a b⟩
theorem yf64 (a : ℝ) : Verified (‖a‖ = |a|) :=
  ⟨@NFCertBc.Translate.rnorm a⟩
theorem yf65 (a b : ℝ) : Verified (dist a b = |a - b|) :=
  ⟨@NFCertBc.Translate.rdist a b⟩
theorem yf66 (a b : ℝ) : Verified (a • b = a * b) :=
  ⟨@NFCertBc.Translate.rsmul a b⟩
theorem yf67 (a : ℕ) (b : ℝ) : Verified (a • b = a * b) :=
  ⟨@NFCertBc.Translate.nsmul a b⟩
theorem yf68 (a : ℤ) (b : ℝ) : Verified (a • b = a * b) :=
  ⟨@NFCertBc.Translate.zsmul a b⟩
theorem yf69 (a : ℕ) : Verified ((a.succ : ℝ) = a + 1) :=
  ⟨@NFCertBc.Translate.nsucc a⟩
theorem yf70 (a b : ℕ) : Verified (((a + b : ℕ) : ℝ) = a + (b : ℝ)) :=
  ⟨@NFCertBc.Translate.nadd a b⟩
theorem yf71 (a b : ℕ) : Verified (((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0) :=
  ⟨@NFCertBc.Translate.nsub a b⟩
theorem yf72 (a b : ℕ) : Verified (((a * b : ℕ) : ℝ) = a * (b : ℝ)) :=
  ⟨@NFCertBc.Translate.nmul a b⟩
theorem yf73 (a b : ℕ) : Verified (((a ^ b : ℕ) : ℝ) = (a : ℝ) ^ b) :=
  ⟨@NFCertBc.Translate.npow a b⟩
theorem yf74 (a b : ℕ) : Verified (((a / b : ℕ) : ℝ) = (⌊(a : ℝ) / b⌋ : ℝ)) :=
  ⟨@NFCertBc.Translate.ndiv a b⟩
theorem yf75 (a b : ℕ) : Verified (((a % b : ℕ) : ℝ) = (a : ℝ) - b * ((a / b : ℕ) : ℝ)) :=
  ⟨@NFCertBc.Translate.nmod a b⟩
theorem yf76 (a b : ℕ) : Verified (((min a b : ℕ) : ℝ) = min (a : ℝ) b) :=
  ⟨@NFCertBc.Translate.nmin a b⟩
theorem yf77 (a b : ℕ) : Verified (((max a b : ℕ) : ℝ) = max (a : ℝ) b) :=
  ⟨@NFCertBc.Translate.nmax a b⟩
theorem yf78 (a : ℤ) : Verified ((a.toNat : ℝ) = max (a : ℝ) 0) :=
  ⟨@NFCertBc.Translate.toN a⟩
theorem yf79 (a : ℤ) : Verified ((a.natAbs : ℝ) = |(a : ℝ)|) :=
  ⟨@NFCertBc.Translate.nabs a⟩
theorem yf80 (a b : ℤ) : Verified (((a + b : ℤ) : ℝ) = a + (b : ℝ)) :=
  ⟨@NFCertBc.Translate.zadd a b⟩
theorem yf81 (a b : ℤ) : Verified (((a - b : ℤ) : ℝ) = a - (b : ℝ)) :=
  ⟨@NFCertBc.Translate.zsub a b⟩
theorem yf82 (a : ℤ) : Verified (((-a : ℤ) : ℝ) = -(a : ℝ)) :=
  ⟨@NFCertBc.Translate.zneg a⟩
theorem yf83 (a b : ℤ) : Verified (((a * b : ℤ) : ℝ) = a * (b : ℝ)) :=
  ⟨@NFCertBc.Translate.zmul a b⟩
theorem yf84 (a : ℤ) (b : ℕ) : Verified (((a ^ b : ℤ) : ℝ) = (a : ℝ) ^ b) :=
  ⟨@NFCertBc.Translate.zpow a b⟩
theorem yf85 (a b : ℤ) : Verified (((min a b : ℤ) : ℝ) = min (a : ℝ) b) :=
  ⟨@NFCertBc.Translate.zmin a b⟩
theorem yf86 (a b : ℤ) : Verified (((max a b : ℤ) : ℝ) = max (a : ℝ) b) :=
  ⟨@NFCertBc.Translate.zmax a b⟩
theorem yf87 (a : ℤ) : Verified (((|a| : ℤ) : ℝ) = |(a : ℝ)|) :=
  ⟨@NFCertBc.Translate.zabs a⟩
theorem yf88 (a : ℕ) : Verified (((a : ℤ) : ℝ) = (a : ℝ)) :=
  ⟨@NFCertBc.Translate.znat a⟩
theorem yf89 (a : ℝ) : Verified ((⌈a⌉ : ℝ) = -(⌊-a⌋ : ℝ)) :=
  ⟨@NFCertBc.Translate.zceil a⟩
theorem yf90 (a : ℝ) : Verified ((⌊a⌋₊ : ℝ) = max (⌊a⌋ : ℝ) 0) :=
  ⟨@NFCertBc.Translate.nfloor a⟩
theorem yf91 (a : ℝ) : Verified ((⌈a⌉₊ : ℝ) = max (⌈a⌉ : ℝ) 0) :=
  ⟨@NFCertBc.Translate.nceil a⟩
theorem yf92 (a b : ℕ) : Verified ((OfScientific.ofScientific a true b : ℝ) = (a : ℝ) / 10 ^ b) :=
  ⟨@NFCertBc.Translate.sciT a b⟩
theorem yf93 (a b : ℕ) : Verified ((OfScientific.ofScientific a false b : ℝ) = (a : ℝ) * 10 ^ b) :=
  ⟨@NFCertBc.Translate.sciF a b⟩
theorem yf94  : Verified (((0 : ℕ) : ℝ) = 0) :=
  ⟨@NFCertBc.Translate.nzero ⟩
theorem yf95 (a : ℕ) (x : ℝ) (hx : Verified ((a : ℝ) = x)) : Verified (0 ≤ x) :=
  ⟨@NFCertBc.Translate.nn a x hx.useProof⟩
theorem yf96 (a b : ℝ) (x y : ℝ) (hx : Verified ((a : ℝ) = x)) (hy : Verified ((b : ℝ) = y)) : Verified (a ≤ b ↔ x ≤ y) :=
  ⟨@NFCertBc.Translate.r_le a b x y hx.useProof hy.useProof⟩
theorem yf97 (a b : ℝ) (x y : ℝ) (hx : Verified ((a : ℝ) = x)) (hy : Verified ((b : ℝ) = y)) : Verified (a < b ↔ x < y) :=
  ⟨@NFCertBc.Translate.r_lt a b x y hx.useProof hy.useProof⟩
theorem yf98 (a b : ℝ) (x y : ℝ) (hx : Verified ((a : ℝ) = x)) (hy : Verified ((b : ℝ) = y)) : Verified (a = b ↔ x = y) :=
  ⟨@NFCertBc.Translate.r_eq a b x y hx.useProof hy.useProof⟩
theorem yf99 (a b : ℕ) (x y : ℝ) (hx : Verified ((a : ℝ) = x)) (hy : Verified ((b : ℝ) = y)) : Verified (a ≤ b ↔ x ≤ y) :=
  ⟨@NFCertBc.Translate.n_le a b x y hx.useProof hy.useProof⟩
theorem yf100 (a b : ℕ) (x y : ℝ) (hx : Verified ((a : ℝ) = x)) (hy : Verified ((b : ℝ) = y)) : Verified (a < b ↔ x < y) :=
  ⟨@NFCertBc.Translate.n_lt a b x y hx.useProof hy.useProof⟩
theorem yf101 (a b : ℕ) (x y : ℝ) (hx : Verified ((a : ℝ) = x)) (hy : Verified ((b : ℝ) = y)) : Verified (a = b ↔ x = y) :=
  ⟨@NFCertBc.Translate.n_eq a b x y hx.useProof hy.useProof⟩
theorem yf102 (a b : ℕ) (x y : ℝ) (hx : Verified ((a : ℝ) = x)) (hy : Verified ((b : ℝ) = y)) (h : Verified (x < y)) : Verified (x + 1 ≤ y) :=
  ⟨@NFCertBc.Translate.n_gap a b x y hx.useProof hy.useProof h.useProof⟩
theorem yf103 (a b : ℤ) (x y : ℝ) (hx : Verified ((a : ℝ) = x)) (hy : Verified ((b : ℝ) = y)) : Verified (a ≤ b ↔ x ≤ y) :=
  ⟨@NFCertBc.Translate.z_le a b x y hx.useProof hy.useProof⟩
theorem yf104 (a b : ℤ) (x y : ℝ) (hx : Verified ((a : ℝ) = x)) (hy : Verified ((b : ℝ) = y)) : Verified (a < b ↔ x < y) :=
  ⟨@NFCertBc.Translate.z_lt a b x y hx.useProof hy.useProof⟩
theorem yf105 (a b : ℤ) (x y : ℝ) (hx : Verified ((a : ℝ) = x)) (hy : Verified ((b : ℝ) = y)) : Verified (a = b ↔ x = y) :=
  ⟨@NFCertBc.Translate.z_eq a b x y hx.useProof hy.useProof⟩
theorem yf106 (a b : ℤ) (x y : ℝ) (hx : Verified ((a : ℝ) = x)) (hy : Verified ((b : ℝ) = y)) (h : Verified (x < y)) : Verified (x + 1 ≤ y) :=
  ⟨@NFCertBc.Translate.z_gap a b x y hx.useProof hy.useProof h.useProof⟩
theorem yf107 (p q : Prop) (e : Verified (p ↔ q)) (h : Verified (p)) : Verified (q) :=
  ⟨@NFCertBc.Translate.yes p q e.useProof h.useProof⟩
theorem yf108 (p q : Prop) (e : Verified (p ↔ q)) (h : Verified (¬p)) : Verified (¬q) :=
  ⟨@NFCertBc.Translate.no p q e.useProof h.useProof⟩
theorem yf109 (p : Prop) (h : Verified (¬¬p)) : Verified (p) :=
  ⟨@NFCertBc.Translate.nnpos p h.useProof⟩
theorem yf110 (x y : ℝ) (h : Verified (¬ x = y)) (p : Verified (x ≤ y)) : Verified (x < y) :=
  ⟨@NFCertBc.Translate.ne_lt x y h.useProof p.useProof⟩
theorem yf111 (x y : ℝ) (h : Verified (¬ x = y)) (p : Verified (y ≤ x)) : Verified (y < x) :=
  ⟨@NFCertBc.Translate.ne_gt x y h.useProof p.useProof⟩
theorem yf112 (a : ℕ) (x : ℝ) (e : Verified ((a : ℝ) = x)) : Verified (Whole x) :=
  ⟨@NFCertBc.Translate.nWhole a x e.useProof⟩
theorem yf113 (a : ℤ) (x : ℝ) (e : Verified ((a : ℝ) = x)) : Verified (Whole x) :=
  ⟨@NFCertBc.Translate.zWhole a x e.useProof⟩
theorem yf114 (x : ℝ) (w : Verified (Whole x)) (h : Verified (0 < x)) : Verified (1 ≤ x) :=
  ⟨@NFCertBc.Translate.unitP x w.useProof h.useProof⟩
theorem yf115 (x : ℝ) (w : Verified (Whole x)) (h : Verified (x < 0)) : Verified (x ≤ -1) :=
  ⟨@NFCertBc.Translate.unitN x w.useProof h.useProof⟩
theorem yf116 (x : ℝ) (w : Verified (Whole x)) (h : Verified (1 < x)) : Verified (1 + 1 ≤ x) :=
  ⟨@NFCertBc.Translate.twoP x w.useProof h.useProof⟩
theorem yf117 (x : ℝ) (w : Verified (Whole x)) (h : Verified (x < -1)) : Verified (x ≤ -(1 + 1)) :=
  ⟨@NFCertBc.Translate.twoN x w.useProof h.useProof⟩
theorem yf118 (a b : ℝ) (a0 : Verified (a ≤ b)) (a1 : Verified (b < a)) : Verified (False) :=
  ⟨@NFCertBc.absurdLe a b a0.useProof a1.useProof⟩
theorem yf119 (a b : ℝ) (a0 : Verified (a < b)) (a1 : Verified (b ≤ a)) : Verified (False) :=
  ⟨@NFCertBc.absurdLt a b a0.useProof a1.useProof⟩
theorem yf120 (a b : ℕ) : Verified (scale b.succ (qp a b) = scale a.succ 1) :=
  ⟨@NFCertBc.DB.qVal a b⟩
theorem yf121  : Verified ((0 : ℝ) < 1) :=
  ⟨@NFCertBc.DB.onePos ⟩
theorem yf122  : Verified ((0 : ℝ) ≤ 0) :=
  ⟨@NFCertBc.DB.zeroNN ⟩
theorem yf123 (x : ℝ) (a0 : Verified (x ≤ 0)) : Verified (0 ≤ -x) :=
  ⟨@NFCertBc.DB.negLe x a0.useProof⟩
theorem yf124 (x : ℝ) (a0 : Verified (x < 0)) : Verified (0 < -x) :=
  ⟨@NFCertBc.DB.negLt x a0.useProof⟩
theorem yf125 (x : ℝ) (a0 : Verified (0 ≤ x)) : Verified (-x ≤ 0) :=
  ⟨@NFCertBc.DB.negGe x a0.useProof⟩
theorem yf126 (x : ℝ) (a0 : Verified (0 < x)) : Verified (-x < 0) :=
  ⟨@NFCertBc.DB.negGt x a0.useProof⟩
theorem yf127 (x y : ℝ) (a0 : Verified (0 ≤ x)) (a1 : Verified (0 ≤ y)) : Verified (0 ≤ x + y) :=
  ⟨@NFCertBc.DB.addNN x y a0.useProof a1.useProof⟩
theorem yf128 (x y : ℝ) (a0 : Verified (0 < x)) (a1 : Verified (0 ≤ y)) : Verified (0 < x + y) :=
  ⟨@NFCertBc.DB.addPN x y a0.useProof a1.useProof⟩
theorem yf129 (x y : ℝ) (a0 : Verified (0 ≤ x)) (a1 : Verified (0 < y)) : Verified (0 < x + y) :=
  ⟨@NFCertBc.DB.addNP x y a0.useProof a1.useProof⟩
theorem yf130 (x : ℝ) : Verified (x ≤ |x|) :=
  ⟨@NFCertBc.DB.absA x⟩
theorem yf131 (x : ℝ) : Verified (-x ≤ |x|) :=
  ⟨@NFCertBc.DB.absB x⟩
theorem yf132 (x : ℝ) : Verified (0 ≤ |x|) :=
  ⟨@NFCertBc.DB.absC x⟩
theorem yf133 (x : ℝ) (a0 : Verified (0 ≤ x)) : Verified (|x| = x) :=
  ⟨@NFCertBc.DB.absPos x a0.useProof⟩
theorem yf134 (x : ℝ) (a0 : Verified (x ≤ 0)) : Verified (|x| = -x) :=
  ⟨@NFCertBc.DB.absNeg x a0.useProof⟩
theorem yf135 (x y : ℝ) : Verified (x ≤ max x y) :=
  ⟨@NFCertBc.DB.maxA x y⟩
theorem yf136 (x y : ℝ) : Verified (y ≤ max x y) :=
  ⟨@NFCertBc.DB.maxB x y⟩
theorem yf137 (x y : ℝ) (a0 : Verified (y ≤ x)) : Verified (max x y = x) :=
  ⟨@NFCertBc.DB.maxL x y a0.useProof⟩
theorem yf138 (x y : ℝ) (a0 : Verified (x ≤ y)) : Verified (max x y = y) :=
  ⟨@NFCertBc.DB.maxR x y a0.useProof⟩
theorem yf139 (x : ℝ) : Verified ((⌊x⌋ : ℝ) ≤ x) :=
  ⟨@NFCertBc.DB.floorA x⟩
theorem yf140 (x : ℝ) : Verified (x < (⌊x⌋ : ℝ) + 1) :=
  ⟨@NFCertBc.DB.floorB x⟩
theorem yf141 (x : ℝ) (a0 : Verified (0 ≤ x)) : Verified (0 ≤ (⌊x⌋ : ℝ)) :=
  ⟨@NFCertBc.DB.floorNN x a0.useProof⟩
theorem yf142 (x y : ℝ) (a0 : Verified (0 < x)) (a1 : Verified (x ≤ y)) : Verified (Real.log x ≤ Real.log y) :=
  ⟨@NFCertBc.DB.logPosLe x y a0.useProof a1.useProof⟩
theorem yf143 (x y : ℝ) (a0 : Verified (0 < x)) (a1 : Verified (x < y)) : Verified (Real.log x < Real.log y) :=
  ⟨@NFCertBc.DB.logPosLt x y a0.useProof a1.useProof⟩
theorem yf144 (x y : ℝ) (a0 : Verified (0 ≤ x)) (a1 : Verified (0 ≤ y)) : Verified (0 ≤ x * y) :=
  ⟨@NFCertBc.DB.mulNN x y a0.useProof a1.useProof⟩
theorem yf145 (x y : ℝ) (a0 : Verified (x ≤ 0)) (a1 : Verified (y ≤ 0)) : Verified (0 ≤ x * y) :=
  ⟨@NFCertBc.DB.mulBB x y a0.useProof a1.useProof⟩
theorem yf146 (x y : ℝ) (a0 : Verified (0 ≤ x)) (a1 : Verified (y ≤ 0)) : Verified (x * y ≤ 0) :=
  ⟨@NFCertBc.DB.mulNB x y a0.useProof a1.useProof⟩
theorem yf147 (x y : ℝ) (a0 : Verified (x ≤ 0)) (a1 : Verified (0 ≤ y)) : Verified (x * y ≤ 0) :=
  ⟨@NFCertBc.DB.mulBN x y a0.useProof a1.useProof⟩
theorem yf148 (x y : ℝ) (a0 : Verified (0 < x)) (a1 : Verified (0 < y)) : Verified (0 < x * y) :=
  ⟨@NFCertBc.DB.mulPP x y a0.useProof a1.useProof⟩
theorem yf149 (x y : ℝ) (a0 : Verified (x < 0)) (a1 : Verified (y < 0)) : Verified (0 < x * y) :=
  ⟨@NFCertBc.DB.mulMM x y a0.useProof a1.useProof⟩
theorem yf150 (x y : ℝ) (a0 : Verified (0 < x)) (a1 : Verified (y < 0)) : Verified (x * y < 0) :=
  ⟨@NFCertBc.DB.mulPM x y a0.useProof a1.useProof⟩
theorem yf151 (x y : ℝ) (a0 : Verified (x < 0)) (a1 : Verified (0 < y)) : Verified (x * y < 0) :=
  ⟨@NFCertBc.DB.mulMP x y a0.useProof a1.useProof⟩
theorem yf152 (x y : ℝ) (p : Verified (0 < x * y)) : Verified (Real.log (x * y) = Real.log x + Real.log y) :=
  ⟨@NFCertBc.DB.mulLogP x y p.useProof⟩
theorem yf153 (x y : ℝ) (p : Verified (x * y < 0)) : Verified (Real.log (x * y) = Real.log x + Real.log y) :=
  ⟨@NFCertBc.DB.mulLogM x y p.useProof⟩
theorem yf154 (x : ℝ) : Verified (0 ≤ x * x) :=
  ⟨@NFCertBc.DB.square x⟩
theorem yf155 (a b : ℕ) (x : ℝ) : Verified (Same x (qp a b * x)) :=
  ⟨@NFCertBc.DB.scaleSame a b x⟩
theorem yf156 (a b : ℕ) (x : ℝ) : Verified (scale b.succ (qp a b * x) = scale a.succ x) :=
  ⟨@NFCertBc.DB.mulScale a b x⟩
theorem yf157 (x : ℝ) : Verified (Same x x⁻¹) :=
  ⟨@NFCertBc.DB.invSame x⟩
theorem yf158 (x : ℝ) (k : ℕ) : Verified (Same x (x ^ (k.add k).succ)) :=
  ⟨@NFCertBc.DB.oddSame x k⟩
theorem yf159 (x : ℝ) (k : ℕ) : Verified (0 ≤ x ^ (k.add k)) :=
  ⟨@NFCertBc.DB.evenNN x k⟩
theorem yf160 (x : ℝ) (n : ℕ) (h : Verified (0 < x)) : Verified (0 < x ^ n) :=
  ⟨@NFCertBc.DB.evenPos x n h.useProof⟩
theorem yf161 (x : ℝ) (k : ℕ) (h : Verified (x < 0)) : Verified (0 < x ^ (k.add k)) :=
  ⟨@NFCertBc.DB.evenNeg x k h.useProof⟩
theorem yf162 (x : ℝ) (k : ℕ) (h : Verified (0 ≤ x)) (g : Verified (x ≤ 0)) : Verified (x ^ k.succ ≤ 0) :=
  ⟨@NFCertBc.DB.powZero x k h.useProof g.useProof⟩
theorem yf163 (x : ℝ) (n : ℕ) : Verified (Real.log (x ^ n) = scale n (Real.log x)) :=
  ⟨@NFCertBc.DB.powLog x n⟩
theorem yf164 (x y : ℝ) (h : Verified (0 ≤ x)) : Verified (0 ≤ x ^ y) :=
  ⟨@NFCertBc.DB.rpNN x y h.useProof⟩
theorem yf165 (x y : ℝ) (h : Verified (0 < x)) : Verified (0 < x ^ y) :=
  ⟨@NFCertBc.DB.rpPos x y h.useProof⟩
theorem yf166 (x y : ℝ) (h : Verified (0 ≤ y)) (g : Verified (y ≤ 0)) : Verified (x ^ y = 1) :=
  ⟨@NFCertBc.DB.rpZero x y h.useProof g.useProof⟩
theorem yf167 (x y : ℝ) (p : Verified (0 < y)) (h : Verified (0 ≤ x)) (g : Verified (x ≤ 0)) : Verified (x ^ y ≤ 0) :=
  ⟨@NFCertBc.DB.rpZeroPos x y p.useProof h.useProof g.useProof⟩
theorem yf168 (x y : ℝ) (p : Verified (y < 0)) (h : Verified (0 ≤ x)) (g : Verified (x ≤ 0)) : Verified (x ^ y ≤ 0) :=
  ⟨@NFCertBc.DB.rpZeroNeg x y p.useProof h.useProof g.useProof⟩
theorem yf169 (x y z : ℝ) (e : Verified (y * Real.log x = z)) (h : Verified (0 ≤ x)) : Verified (Real.log (x ^ y) = z) :=
  ⟨@NFCertBc.DB.rpLog x y z e.useProof h.useProof⟩
theorem yf170 (x : ℝ) (a b : ℕ) (h : Verified (0 ≤ x)) : Verified (scale b.succ (Real.log (x ^ qp a b)) = scale a.succ (Real.log x)) :=
  ⟨@NFCertBc.DB.rpQ x a b h.useProof⟩
theorem yf171 (x : ℝ) (a b : ℕ) (h : Verified (0 ≤ x)) : Verified (scale b.succ (Real.log (x ^ (-qp a b))) = scale a.succ (-Real.log x)) :=
  ⟨@NFCertBc.DB.rpM x a b h.useProof⟩
theorem yf172 (x : ℝ) (a0 : Verified (0 < x)) : Verified (0 < √x) :=
  ⟨@NFCertBc.DB.sqrtP x a0.useProof⟩
theorem yf173 (x : ℝ) (h : Verified (x ≤ 0)) : Verified (√x ≤ 0) :=
  ⟨@NFCertBc.DB.sqrtB x h.useProof⟩
theorem yf174 (x : ℝ) (h : Verified (0 ≤ x)) : Verified (scale 2 (Real.log (√x)) = Real.log x) :=
  ⟨@NFCertBc.DB.sqrtLog x h.useProof⟩
theorem yf175 (x : ℝ) (h : Verified (0 ≤ x)) (g : Verified (x ≤ 0)) : Verified (Real.log x = 0) :=
  ⟨@NFCertBc.DB.logZero x h.useProof g.useProof⟩
theorem yf176  : Verified (qp 1 0 = 2) :=
  ⟨@NFCertBc.two_eq ⟩
theorem yf177  : Verified (scale 6931 1 < scale 10000 (Real.log (qp 1 0))) :=
  ⟨@NFCertBc.LogConst.lower ⟩
theorem yf178  : Verified (scale 10000 (Real.log (qp 1 0)) < scale 6932 1) :=
  ⟨@NFCertBc.LogConst.upper ⟩
theorem yf179 (a b : ℕ) : Verified (Real.log (qp a b) = Real.log (qp a 0) + -Real.log (qp b 0)) :=
  ⟨@NFCertBc.LogConst.ratLog a b⟩
theorem yf180 (n d k r : ℕ) (ok : Verified ((((cPow d.succ k).mul r.succ).beq n.succ) = true)) : Verified (Real.log (qp n 0) = scale k (Real.log (qp d 0)) + Real.log (qp r 0)) :=
  ⟨@NFCertBc.LogConst.splitLog n d k r ok.useProof⟩
theorem yf181 (a b i j : ℕ) (ok : Verified (((cPow a.succ i).ble (cPow b.succ j)) = true)) : Verified (scale i (Real.log (qp a 0)) ≤ scale j (Real.log (qp b 0))) :=
  ⟨@NFCertBc.LogConst.powBound a b i j ok.useProof⟩
theorem yf182 (x : ℝ) : Verified (Rate (0 < x) x (Real.log x)) :=
  ⟨@NFCertBc.Bridge.right x⟩
theorem yf183 (x : ℝ) : Verified (Rate (x < 0) (-x) (Real.log x)) :=
  ⟨@NFCertBc.Bridge.left x⟩
theorem yf184 (k : ℕ) : Verified (Real.log (2 ^ k) = scale k (Real.log (qp 1 0))) :=
  ⟨@NFCertBc.Bridge.dyadic_log k⟩
theorem yf185 (k : ℕ) (x : ℝ) : Verified (scale (cPow 2 k) x = 2 ^ k * x) :=
  ⟨@NFCertBc.Bridge.dyadic_scale k x⟩
theorem yf186 (p : Prop) (x l : ℝ) (h : Verified (Rate p x l)) (k : ℕ) : Verified (Rate p (scale (cPow 2 k) x) (scale k (Real.log (qp 1 0)) + l)) :=
  ⟨@NFCertBc.Bridge.dyadic p x l h.useProof k⟩
theorem yf187 (p : Prop) (x l : ℝ) (h : Verified (Rate p x l)) (q : Prop) (y m : ℝ) (g : Verified (Rate q y m)) (hp : Verified (p)) (e : Verified (x ≤ y)) : Verified (l ≤ m) :=
  ⟨@NFCertBc.Bridge.cmpLe p x l h.useProof q y m g.useProof hp.useProof e.useProof⟩
theorem yf188 (p : Prop) (x l : ℝ) (h : Verified (Rate p x l)) (q : Prop) (y m : ℝ) (g : Verified (Rate q y m)) (hp : Verified (p)) (e : Verified (x < y)) : Verified (l < m) :=
  ⟨@NFCertBc.Bridge.cmpLt p x l h.useProof q y m g.useProof hp.useProof e.useProof⟩
theorem yf189 (p : Prop) (x l : ℝ) (h : Verified (Rate p x l)) (q : Prop) (y m : ℝ) (g : Verified (Rate q y m)) (hp : Verified (p)) (e : Verified (x ≤ y)) : Verified (q) :=
  ⟨@NFCertBc.Bridge.pay p x l h.useProof q y m g.useProof hp.useProof e.useProof⟩
theorem yf190 (p : Prop) (x l : ℝ) (h : Verified (Rate p x l)) (k : ℕ) (hp : Verified (p)) : Verified (scale (cPow 2 k) (l + 1 + -scale k (Real.log (qp 1 0))) ≤ x) :=
  ⟨@NFCertBc.Bridge.tangent p x l h.useProof k hp.useProof⟩
theorem yf191 (m a b x y : ℝ) (p : Verified (m * a = x)) (q : Verified (m * b = y)) : Verified (m * (a + b) = x + y) :=
  ⟨@NFCertBc.Lift.plus m a b x y p.useProof q.useProof⟩
theorem yf192 (m a x : ℝ) (p : Verified (m * a = x)) : Verified (m * (-a) = -x) :=
  ⟨@NFCertBc.Lift.neg m a x p.useProof⟩
theorem yf193 (m : ℝ) (k : ℕ) (a x : ℝ) (p : Verified (m * a = x)) : Verified (m * (scale k a) = scale k x) :=
  ⟨@NFCertBc.Lift.times m k a x p.useProof⟩
theorem yf194 (m a b x y : ℝ) (p : Verified (m * a = x)) (q : Verified (m * b = y)) (a0 : Verified (a = b)) : Verified (x = y) :=
  ⟨@NFCertBc.Lift.equal m a b x y p.useProof q.useProof a0.useProof⟩
theorem yf195 (m a b x y : ℝ) (p : Verified (m * a = x)) (q : Verified (m * b = y)) (a0 : Verified (a ≤ b)) (a1 : Verified (0 ≤ m)) : Verified (x ≤ y) :=
  ⟨@NFCertBc.Lift.le m a b x y p.useProof q.useProof a0.useProof a1.useProof⟩
theorem yf196 (m a b x y : ℝ) (p : Verified (m * a = x)) (q : Verified (m * b = y)) (a0 : Verified (a ≤ b)) (a1 : Verified (m ≤ 0)) : Verified (y ≤ x) :=
  ⟨@NFCertBc.Lift.le' m a b x y p.useProof q.useProof a0.useProof a1.useProof⟩
theorem yf197 (m a b x y : ℝ) (p : Verified (m * a = x)) (q : Verified (m * b = y)) (a0 : Verified (a < b)) (a1 : Verified (0 < m)) : Verified (x < y) :=
  ⟨@NFCertBc.Lift.lt m a b x y p.useProof q.useProof a0.useProof a1.useProof⟩
theorem yf198 (m a b x y : ℝ) (p : Verified (m * a = x)) (q : Verified (m * b = y)) (a0 : Verified (a < b)) (a1 : Verified (m < 0)) : Verified (y < x) :=
  ⟨@NFCertBc.Lift.lt' m a b x y p.useProof q.useProof a0.useProof a1.useProof⟩
theorem yf199 (x y : ℝ) (p : Verified (x * x⁻¹ = y)) (h : Verified (0 < x)) : Verified (y = 1) :=
  ⟨@NFCertBc.Expand.cancelP x y p.useProof h.useProof⟩
theorem yf200 (x y : ℝ) (p : Verified (x * x⁻¹ = y)) (h : Verified (x < 0)) : Verified (y = 1) :=
  ⟨@NFCertBc.Expand.cancelN x y p.useProof h.useProof⟩
theorem yf201 (x y z : ℝ) (p : Verified (x⁻¹ * y⁻¹ = z)) : Verified ((x * y)⁻¹ = z) :=
  ⟨@NFCertBc.Expand.imul x y z p.useProof⟩
theorem yf202 (x : ℝ) (n : ℕ) (z : ℝ) (p : Verified ((x⁻¹) ^ n = z)) : Verified ((x ^ n)⁻¹ = z) :=
  ⟨@NFCertBc.Expand.ipow x n z p.useProof⟩
theorem yf203 (x : ℝ) (n : ℕ) (z : ℝ) (p : Verified (x ^ n * x = z)) : Verified (x ^ n.succ = z) :=
  ⟨@NFCertBc.Expand.pp x n z p.useProof⟩
theorem yf204 (x y : ℝ) (h : Verified (DB.Same x y)) (a : Verified (0 ≤ x)) : Verified (0 ≤ y) :=
  ⟨h.useProof.nn a.useProof⟩
theorem yf205 (x y : ℝ) (h : Verified (DB.Same x y)) (a : Verified (x ≤ 0)) : Verified (y ≤ 0) :=
  ⟨h.useProof.np a.useProof⟩
theorem yf206 (x y : ℝ) (h : Verified (DB.Same x y)) (a : Verified (0 < x)) : Verified (0 < y) :=
  ⟨h.useProof.pos a.useProof⟩
theorem yf207 (x y : ℝ) (h : Verified (DB.Same x y)) (a : Verified (x < 0)) : Verified (y < 0) :=
  ⟨h.useProof.neg a.useProof⟩
theorem denied {p : Prop} (h : Verified (¬p)) (a : Verified p) : Verified False := ⟨h.useProof a.useProof⟩
end NFCertBc
end
