import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.QExpansion
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M07

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M01.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.CuspFormCoeff
section
section
namespace RamanujanPeterssonGeneral
open ModularForm UpperHalfPlane CongruenceSubgroup
noncomputable def coeff {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n
def IsHeckeEigenformAt {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (p : ℕ) (c : ℂ) : Prop :=
  ∀ n : ℕ, coeff f (p * n) + (if p ∣ n then (p : ℂ) ^ (k - 1) * coeff f (n / p) else 0) =
    c * coeff f n
end RamanujanPeterssonGeneral
namespace RamanujanPeterssonNebentypus
open ModularForm UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
noncomputable def coeff {N : ℕ} {k : ℤ} (f : CuspForm (Gamma1 N) k) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n
def HasNebentypus {N : ℕ} {k : ℤ} (χ : DirichletCharacter ℂ N)
    (f : CuspForm (Gamma1 N) k) : Prop :=
  ∀ σ : SL(2, ℤ), σ ∈ Gamma0 N →
    (⇑f ∣[k] σ) = (χ ((σ 1 1 : ℤ) : ZMod N)) • (⇑f : UpperHalfPlane → ℂ)
def IsHeckeEigenformAt {N : ℕ} {k : ℤ} (χ : DirichletCharacter ℂ N)
    (f : CuspForm (Gamma1 N) k) (p : ℕ) (c : ℂ) : Prop :=
  ∀ n : ℕ, coeff f (p*n) + (if p ∣ n then χ p * (p : ℂ) ^ (k-1) * coeff f (n/p) else 0) = c * coeff f n
structure HolomorphicNewform (N : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ N) where
  toCuspForm : CuspForm (Gamma1 N) k
  nebentypus : HasNebentypus χ toCuspForm
  normalized : coeff toCuspForm 1 = 1
  heckeEigen : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∃ c : ℂ, IsHeckeEigenformAt χ toCuspForm p c
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Defs
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
def levelPointCount {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F) (N : ℕ) : ℕ :=
  Nat.card {P : W.toAffine.Point // addOrderOf P = N}
def ellSumLevel (F : Type*) [Field F] [Fintype F] [DecidableEq F] (N : ℕ) (g : ℤ → ℤ) : ℤ :=
  ellSum F (fun W => g (traceFrob W) * (levelPointCount W N : ℤ))
def ramanujanRadius (p : ℕ) (k : ℤ) : ℝ := (p : ℝ) ^ (((k : ℝ) - 1) / 2)
def heckeSeq {V : Type*} [AddCommGroup V] [Module ℂ V] (Tp D : V →ₗ[ℂ] V) (p : ℕ) (k : ℤ) :
    ℕ → (V →ₗ[ℂ] V)
  | 0 => (2 : ℂ) • LinearMap.id
  | 1 => Tp
  | (n + 2) => Tp ∘ₗ heckeSeq Tp D p k (n + 1) - ((p : ℂ) ^ (k - 1)) • (D ∘ₗ heckeSeq Tp D p k n)
def bigMain (p : ℕ) (k : ℤ) : Multiset ℂ := if k = 2 then {(p : ℂ)} else 0
def symTr (k : ℤ) (q : ℕ) (t : ℤ) : ℤ := symTrace (k - 2).toNat t q
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Defs
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
def polyActW (w : ℕ) (M : Mat2) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun P := ∑ i ∈ Finset.range (w + 1), C (P.coeff i) *
    (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i * (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (w - i)
  map_add' P Q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, C_mul,
      RingHom.id_apply, Finset.smul_sum, smul_eq_C_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, C_mul]; ring
abbrev PVec (N : ℕ) := Fin 2 → ZMod N
def matN (N : ℕ) (M : Mat2) : Matrix (Fin 2) (Fin 2) (ZMod N) := M.map (Int.cast)
def rowAct (N : ℕ) (x : PVec N) (M : Mat2) : PVec N := Matrix.vecMul x (matN N M)
abbrev FunN (N : ℕ) := PVec N → ℂ[X]
def actN (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) : FunN N →ₗ[ℂ] FunN N where
  toFun Φ y := ∑ x with rowAct N x M = y, polyActW w M (Φ x)
  map_add' Φ Ψ := by ext1 y; simp [Finset.sum_add_distrib]
  map_smul' c Φ := by ext1 y; simp [Finset.smul_sum]
def algActN (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) : FunN N →ₗ[ℂ] FunN N :=
  ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) • actN N w M
def VN (N : ℕ) [NeZero N] (w : ℕ) : Submodule ℂ (FunN N) :=
  { carrier := {Φ | ∀ v, Φ v ∈ degreeLT ℂ (w + 1) ∧ (addOrderOf v ≠ N → Φ v = 0) ∧ Φ (-v) = Φ v}, add_mem' {Φ Ψ} hΦ hΨ v :=
      ⟨add_mem (hΦ v).1 (hΨ v).1, fun h => by simp [(hΦ v).2.1 h, (hΨ v).2.1 h],
        by simp [(hΦ v).2.2, (hΨ v).2.2]⟩
    zero_mem' v := ⟨zero_mem _, fun _ => rfl, rfl⟩
    smul_mem' c {Φ} hΦ v :=
      ⟨Submodule.smul_mem _ c (hΦ v).1, fun h => by simp [(hΦ v).2.1 h], by simp [(hΦ v).2.2]⟩ }
def WN (N : ℕ) [NeZero N] (w : ℕ) : Submodule ℂ (FunN N) :=
  VN N w ⊓ LinearMap.ker (algActN N w (1 + hk matS)) ⊓
    LinearMap.ker (algActN N w (1 + hk matU + hk (matU * matU)))
def IndT (N : ℕ) [NeZero N] (w : ℕ) : Submodule ℂ (FunN N) :=
  VN N w ⊓ LinearMap.ker (actN N w matT - LinearMap.id)
def CN (N : ℕ) [NeZero N] (w : ℕ) : Submodule ℂ (FunN N) :=
  (IndT N w).map (algActN N w (hk matS - 1))
def CNW (N : ℕ) [NeZero N] (w : ℕ) : Submodule ℂ (WN N w) :=
  (CN N w).comap (WN N w).subtype
abbrev VMod (N : ℕ) [NeZero N] (w : ℕ) := WN N w ⧸ CNW N w
open Classical in
def restrictOp {N : ℕ} (W : Submodule ℂ (FunN N)) (f : FunN N →ₗ[ℂ] FunN N) : W →ₗ[ℂ] W :=
  if h : ∀ x ∈ W, f x ∈ W then f.restrict h else 0
open Classical in
def opV (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) : VMod N w →ₗ[ℂ] VMod N w :=
  if h : CNW N w ≤ (CNW N w).comap (restrictOp (WN N w) (algActN N w ξ)) then
    (CNW N w).mapQ (CNW N w) (restrictOp (WN N w) (algActN N w ξ)) h
  else 0
def pScal (s : ℕ) : Mat2 := !![(s : ℤ), 0; 0, (s : ℤ)]
def Dalg (p w : ℕ) : HeckeAlg := ((p : ℚ) ^ w)⁻¹ • hk (pScal p)
def pzT (n : ℕ) : HeckeAlg := if h : 1 ≤ n then pzElem n h else 0
def fixN (N : ℕ) [NeZero N] (M : Mat2) : ℕ :=
  #{v : PVec N | addOrderOf v = N ∧ (rowAct N v M = v ∨ rowAct N v M = -v)} / 2
def formMat (t a b c : ℤ) : Mat2 := !![(t - b) / 2, -c; a, (t + b) / 2]
def HNs (N : ℕ) [NeZero N] (s : ℕ) (t : ℤ) (n : ℕ) : ℚ :=
  let D : ℤ := 4 * n - t ^ 2
  ∑ x ∈ Finset.Icc (1 : ℤ) D ×ˢ Finset.Icc (-D) D ×ˢ Finset.Icc (1 : ℤ) D with
      IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = D,
    hurwitzWeight x.1 x.2.1 x.2.2 * (fixN N ((s : ℤ) • formMat t x.1 x.2.1 x.2.2) : ℚ)
def ellN (N : ℕ) [NeZero N] (p n : ℕ) (t : ℤ) : ℚ :=
  HNs N 1 t (p ^ n) -
    if (p : ℤ) ∣ t ∧ 2 ≤ n then (p : ℚ) * HNs N p (t / p) (p ^ (n - 2)) else 0
def hypN (N : ℕ) [NeZero N] (w s m : ℕ) : ℂ :=
  ∑ d ∈ m.divisors with d * d < m, (symTrace w ((m / d + d : ℕ) : ℤ) m : ℂ) *
    ∑ b ∈ Finset.range (m / d - d),
      (fixN N ((s : ℤ) • !![((m / d : ℕ) : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℂ)
def scalN (N : ℕ) [NeZero N] (w s m : ℕ) : ℂ :=
  if IsSquare m then
    (symTrace w (2 * Nat.sqrt m : ℕ) m : ℂ) / 6 * (fixN N (((s * Nat.sqrt m : ℕ) : ℤ) • 1) : ℂ)
  else 0
def epsN (m : ℕ) : ℚ := -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m), hurwitzExt (4 * m - t ^ 2)
def bdryTr (N : ℕ) [NeZero N] (w s m : ℕ) : ℂ :=
  LinearMap.trace ℂ (IndT N w) (restrictOp (IndT N w) (algActN N w (hk (pScal s) * heckeInfty m)))
def nonEll (N : ℕ) [NeZero N] (w s m : ℕ) : ℂ :=
  (s : ℂ) ^ w * (hypN N w s m + scalN N w s m) - bdryTr N w s m +
    if w = 0 then (ArithmeticFunction.sigma 1 m : ℂ) - (epsN m : ℂ) else 0
def bdryCombo (N : ℕ) [NeZero N] (w p n : ℕ) : ℂ :=
  nonEll N w 1 (p ^ n) - if 2 ≤ n then (p : ℂ) * nonEll N w p (p ^ (n - 2)) else 0
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.Defs
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset MeasureTheory
open scoped MatrixGroups ModularForm
def liftSL (N : ℕ) (x : PVec N) : SL(2, ℤ) :=
  Classical.epsilon fun γ : SL(2, ℤ) => (fun i => ((γ 1 i : ℤ) : ZMod N)) = x
def famF (N : ℕ) (k : ℤ) (f : CuspForm (CongruenceSubgroup.Gamma0 N) k)
    (x : PVec N) (z : ℂ) : ℂ :=
  if h : 0 < z.im then (⇑f ∣[k] liftSL N x) (UpperHalfPlane.mk z h) else 0
def eich (w : ℕ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), g (z + Complex.I * t) * (Complex.I * t) ^ w * Complex.I
def eichFam (N w : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 N) ((w : ℤ) + 2))
    (x : PVec N) : ℂ → ℂ :=
  eich w (famF N ((w : ℤ) + 2) f x)
def actF (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (Ψ : PVec N → ℂ → ℂ) : PVec N → ℂ → ℂ :=
  fun y z => ∑ x with rowAct N x M = y, jj M z ^ w * Ψ x (mob M z)
def algActF (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) (Ψ : PVec N → ℂ → ℂ) :
    PVec N → ℂ → ℂ :=
  fun y z => ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) * actF N w M Ψ y z
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.Lift
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson CongruenceSubgroup
open scoped MatrixGroups ModularForm
theorem exists_coprime_lift_an3 (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    ∃ c d : ℤ, IsCoprime c d ∧ (c : ZMod N) = x 0 ∧ (d : ZMod N) = x 1 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set a' : ℕ := (x 0).val + N with ha'
  set b' : ℕ := (x 1).val with hb'
  have ha'c : ((a' : ℕ) : ZMod N) = x 0 := by simp [ha']
  have hb'c : ((b' : ℕ) : ZMod N) = x 1 := by simp [hb']
  have ha0 : a' ≠ 0 := by omega
  have hprim : ∀ q : ℕ, q.Prime → q ∣ a' → q ∣ b' → q ∣ N → False := by
    intro q hq hqa hqb hqN
    obtain ⟨m, hm⟩ := hqN
    have hq2 := hq.two_le
    have hmN : m < N := by
      rcases Nat.eq_zero_or_pos m with h | h
      · omega
      · nlinarith
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; omega
      · exact h
    have : m • x = 0 := by
      funext i
      obtain ⟨k0, hk0⟩ := hqa
      obtain ⟨k1, hk1⟩ := hqb
      fin_cases i
      · simp only [Fin.zero_eta, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
        rw [← ha'c, hk0]
        push_cast
        have : ((q * m : ℕ) : ZMod N) = 0 := by rw [← hm]; exact ZMod.natCast_self N
        push_cast at this
        calc (m : ZMod N) * (q * k0) = (q * m) * k0 := by ring
          _ = 0 := by simp [this]
      · simp only [Fin.mk_one, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
        rw [← hb'c, hk1]
        push_cast
        have : ((q * m : ℕ) : ZMod N) = 0 := by rw [← hm]; exact ZMod.natCast_self N
        push_cast at this
        calc (m : ZMod N) * (q * k1) = (q * m) * k1 := by ring
          _ = 0 := by simp [this]
    have h1 : addOrderOf x ∣ m := addOrderOf_dvd_of_nsmul_eq_zero this
    rw [hx] at h1
    exact absurd (Nat.le_of_dvd hm0 h1) (by omega)
  classical
  set S : Finset ℕ := a'.primeFactors.filter (fun q => ¬ q ∣ b') with hS
  set t : ℕ := ∏ q ∈ S, q with ht
  have hcop : Nat.Coprime a' (b' + t * N) := by
    apply Nat.coprime_of_dvd
    intro q hq hqa hqd
    by_cases hqb : q ∣ b'
    · have hqtN : q ∣ t * N := (Nat.dvd_add_right hqb).mp hqd
      rcases (Nat.Prime.dvd_mul hq).mp hqtN with h | h
      · obtain ⟨s, hs, hqs⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
        have hsp : s.Prime := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hs).1)
        have := (Nat.prime_dvd_prime_iff_eq hq hsp).mp hqs
        subst this
        exact (Finset.mem_filter.mp hs).2 hqb
      · exact hprim q hq hqa hqb h
    · have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqa, ha0⟩, hqb⟩
      have hqt : q ∣ t := Finset.dvd_prod_of_mem _ hqS
      exact hqb ((Nat.dvd_add_left (Dvd.dvd.mul_right hqt N)).mp hqd)
  refine ⟨(a' : ℤ), ((b' + t * N : ℕ) : ℤ), Nat.isCoprime_iff_coprime.mpr hcop, ?_, ?_⟩
  · simpa using ha'c
  · push_cast
    simp [hb'c.symm, ZMod.natCast_self]
theorem liftSL_spec_an3 (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) (i : Fin 2) :
    (((liftSL N x) 1 i : ℤ) : ZMod N) = x i := by
  obtain ⟨c, d, hcd, hc, hd⟩ := exists_coprime_lift_an3 N x hx
  obtain ⟨γ, h0, h1⟩ := hcd.exists_SL2_row 1
  have : ∃ γ : SL(2, ℤ), (fun i => ((γ 1 i : ℤ) : ZMod N)) = x := by
    refine ⟨γ, ?_⟩
    funext j
    fin_cases j
    · simpa [h0] using hc
    · simpa [h1] using hd
  have := Classical.epsilon_spec this
  exact congrFun this i
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeCoset
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
open scoped MatrixGroups
open CongruenceSubgroup
def upM_an2 (a b d : ℕ) : Mat2 := !![(a : ℤ), (b : ℤ); 0, (d : ℤ)]
theorem matN_mul_an2 (N : ℕ) (A B : Mat2) : matN N (A * B) = matN N A * matN N B := by
  simp only [matN]
  exact (Int.castRingHom (ZMod N)).mapMatrix.map_mul A B
theorem rowAct_mul_an2 (N : ℕ) (x : PVec N) (A B : Mat2) :
    rowAct N (rowAct N x A) B = rowAct N x (A * B) := by
  simp only [rowAct, matN_mul_an2, Matrix.vecMul_vecMul]
theorem matN_one_an2 (N : ℕ) : matN N (1 : Mat2) = 1 := by
  simp [matN]
def e1_an2 (N : ℕ) : PVec N := ![0, 1]
theorem rowAct_e1_liftSL_an2 (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    rowAct N (e1_an2 N) ((liftSL N x : SL(2, ℤ)) : Mat2) = x := by
  funext i
  rw [← liftSL_spec_an3 N x hx i]
  simp [rowAct, e1_an2, matN, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
theorem exists_coset_an2 (N : ℕ) [NeZero N] (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    (y x : PVec N) (hy : addOrderOf y = N) (hx : addOrderOf x = N) (a b : ℕ) (ha : a ∣ p)
    (hb : b < p / a) (hxM : rowAct N x (upM_an2 a b (p / a)) = y) :
    ∃ (σ : SL(2, ℤ)) (a' b' : ℕ), σ ∈ Gamma0 N ∧ a' ∣ p ∧ b' < p / a' ∧
      ((liftSL N x : SL(2, ℤ)) : Mat2) * upM_an2 a b (p / a) =
        (σ : Mat2) * upM_an2 a' b' (p / a') * ((liftSL N y : SL(2, ℤ)) : Mat2) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have inv_l : ∀ g : SL(2, ℤ), ((g⁻¹ : SL(2, ℤ)) : Mat2) * (g : Mat2) = 1 := fun g => by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  have inv_r : ∀ g : SL(2, ℤ), (g : Mat2) * ((g⁻¹ : SL(2, ℤ)) : Mat2) = 1 := fun g => by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
  set γx := liftSL N x
  set γy := liftSL N y
  set M := upM_an2 a b (p / a) with hM
  set ε : Mat2 := (γx : Mat2) * M * ((γy⁻¹ : SL(2, ℤ)) : Mat2) with hε
  have hMdet : M.det = p := by
    rw [hM, upM_an2, Matrix.det_fin_two_of]
    have : a * (p / a) = p := Nat.mul_div_cancel' ha
    simp only [mul_zero, sub_zero]
    exact_mod_cast this
  have hεdet : ε.det = p := by
    rw [hε, Matrix.det_mul, Matrix.det_mul, hMdet, γx.det_coe, (γy⁻¹).det_coe]
    simp
  obtain ⟨ε'', a', b', ha', hb', hε''⟩ := exists_hnf p hp (ε 0 0) (ε 0 1) (ε 1 0) (ε 1 1)
    (by rw [← hεdet, Matrix.det_fin_two])
  rw [← Matrix.eta_fin_two ε] at hε''
  have hεσ : ε = ((ε''⁻¹ : SL(2, ℤ)) : Mat2) * upM_an2 a' b' (p / a') := by
    rw [upM_an2, ← hε'', ← Matrix.mul_assoc, inv_l, Matrix.one_mul]
  have hrow : rowAct N (e1_an2 N) ε = e1_an2 N := by
    rw [hε, ← rowAct_mul_an2, ← rowAct_mul_an2, rowAct_e1_liftSL_an2 N x hx, hxM,
      ← rowAct_e1_liftSL_an2 N y hy, rowAct_mul_an2, inv_r]
    funext i
    simp [rowAct, matN_one_an2]
  have hε10 : ((ε 1 0 : ℤ) : ZMod N) = 0 := by
    have := congrFun hrow 0
    simpa [rowAct, e1_an2, matN, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using this
  have hσ10 : ((((ε''⁻¹ : SL(2, ℤ)) : Mat2) 1 0 : ℤ) : ZMod N) = 0 := by
    have h10 : ε 1 0 = ((ε''⁻¹ : SL(2, ℤ)) : Mat2) 1 0 * (a' : ℤ) := by
      have := congrFun (congrFun hεσ 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, upM_an2] using this
    rw [h10] at hε10
    push_cast at hε10
    have hcop : Nat.Coprime p N := (Nat.Prime.coprime_iff_not_dvd (Fact.out)).2 hpN
    have hu : IsUnit (a' : ZMod N) := by
      rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd a' ha' with h | h
      · simp [h]
      · rw [h]; exact (ZMod.isUnit_iff_coprime p N).2 hcop
    exact (hu.mul_left_eq_zero).1 hε10
  refine ⟨ε''⁻¹, a', b', ?_, ha', hb', ?_⟩
  · rw [Gamma0_mem]; exact hσ10
  · rw [← hεσ, hε, Matrix.mul_assoc _ _ (γy : Mat2), inv_l γy, Matrix.mul_one]
theorem coset_inj_an2 (N : ℕ) [NeZero N] (p : ℕ) (x₁ x₂ y : PVec N) (a₁ b₁ a₂ b₂ a' b' : ℕ)
    (ha₁ : a₁ ∣ p) (hb₁ : b₁ < p / a₁) (ha₂ : a₂ ∣ p) (hb₂ : b₂ < p / a₂) (hp : 0 < p)
    (σ₁ σ₂ : SL(2, ℤ))
    (h₁ : ((liftSL N x₁ : SL(2, ℤ)) : Mat2) * upM_an2 a₁ b₁ (p / a₁) =
        (σ₁ : Mat2) * upM_an2 a' b' (p / a') * ((liftSL N y : SL(2, ℤ)) : Mat2))
    (h₂ : ((liftSL N x₂ : SL(2, ℤ)) : Mat2) * upM_an2 a₂ b₂ (p / a₂) =
        (σ₂ : Mat2) * upM_an2 a' b' (p / a') * ((liftSL N y : SL(2, ℤ)) : Mat2)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have inv_l : ∀ g : SL(2, ℤ), ((g⁻¹ : SL(2, ℤ)) : Mat2) * (g : Mat2) = 1 := fun g => by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  set γ₁ := liftSL N x₁
  set γ₂ := liftSL N x₂
  set γy := liftSL N y
  set M' := upM_an2 a' b' (p / a')
  set ε : SL(2, ℤ) := γ₂⁻¹ * σ₂ * σ₁⁻¹ * γ₁ with hε
  have key : (ε : Mat2) * upM_an2 a₁ b₁ (p / a₁) = upM_an2 a₂ b₂ (p / a₂) := by
    have e1 : (ε : Mat2) * upM_an2 a₁ b₁ (p / a₁) =
        (γ₂⁻¹ : SL(2, ℤ)) * (σ₂ : Mat2) * ((σ₁⁻¹ : SL(2, ℤ)) : Mat2) *
          ((γ₁ : Mat2) * upM_an2 a₁ b₁ (p / a₁)) := by
      rw [hε]; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    rw [e1, h₁]
    calc (γ₂⁻¹ : SL(2, ℤ)) * (σ₂ : Mat2) * ((σ₁⁻¹ : SL(2, ℤ)) : Mat2) *
            ((σ₁ : Mat2) * M' * (γy : Mat2))
        = (γ₂⁻¹ : SL(2, ℤ)) * ((σ₂ : Mat2) * M' * (γy : Mat2)) := by
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc _ ((σ₁⁻¹ : SL(2, ℤ)) : Mat2), inv_l, Matrix.mul_one]
      _ = upM_an2 a₂ b₂ (p / a₂) := by
          rw [← h₂, ← Matrix.mul_assoc, inv_l, Matrix.one_mul]
  have hpos : ∀ a, a ∣ p → 0 < a := fun a h => Nat.pos_of_dvd_of_pos h hp
  have hdpos : ∀ a, a ∣ p → 0 < p / a := fun a h => Nat.div_pos (Nat.le_of_dvd hp h) (hpos a h)
  have := hnf_unique (a₁ : ℤ) (b₁ : ℤ) ((p / a₁ : ℕ) : ℤ) (a₂ : ℤ) (b₂ : ℤ) ((p / a₂ : ℕ) : ℤ)
    (by exact_mod_cast hpos a₁ ha₁) (by exact_mod_cast hpos a₂ ha₂)
    (by exact_mod_cast hdpos a₁ ha₁) (by exact_mod_cast hdpos a₂ ha₂)
    (by positivity) (by exact_mod_cast hb₁) (by positivity) (by exact_mod_cast hb₂) ε key
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2.1⟩
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.EichlerGamma1HeckeCoset
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson RamanujanPeterssonGeneral
open CongruenceSubgroup
open scoped MatrixGroups
private theorem rowAct_e1_mul_liftSL_inv (N : ℕ) [NeZero N]
    (y : PVec N) (hy : addOrderOf y = N) :
    rowAct N y (((liftSL N y)⁻¹ : SL(2, ℤ)) : Mat2) = e1_an2 N := by
  have hrow := rowAct_e1_liftSL_an2 N y hy
  have hmul := rowAct_mul_an2 N (e1_an2 N)
    ((liftSL N y : SL(2, ℤ)) : Mat2)
    (((liftSL N y)⁻¹ : SL(2, ℤ)) : Mat2)
  rw [hrow] at hmul
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one] at hmul
  calc
    rowAct N y (((liftSL N y)⁻¹ : SL(2, ℤ)) : Mat2) =
        rowAct N (e1_an2 N) 1 := hmul
    _ = e1_an2 N := by
      simp [rowAct, matN_one_an2, Matrix.vecMul_one]
theorem exists_coset_an2_with_lowerRight (N : ℕ) [NeZero N]
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    (y x : PVec N) (hy : addOrderOf y = N) (hx : addOrderOf x = N)
    (a b : ℕ) (ha : a ∣ p) (hb : b < p / a)
    (hxM : rowAct N x (upM_an2 a b (p / a)) = y) :
    ∃ (σ : SL(2, ℤ)) (a' b' : ℕ),
      σ ∈ Gamma0 N ∧ a' ∣ p ∧ b' < p / a' ∧
      ((liftSL N x : SL(2, ℤ)) : Mat2) * upM_an2 a b (p / a) =
        (σ : Mat2) * upM_an2 a' b' (p / a') *
          ((liftSL N y : SL(2, ℤ)) : Mat2) ∧
      (((σ 1 1 : ℤ) : ZMod N) * ((p / a' : ℕ) : ZMod N) = 1) := by
  obtain ⟨σ, a', b', hσ, ha', hb', heq⟩ :=
    exists_coset_an2 N p hpN y x hy hx a b ha hb hxM
  refine ⟨σ, a', b', hσ, ha', hb', heq, ?_⟩
  have heq' :
      (((liftSL N x : SL(2, ℤ)) : Mat2) * upM_an2 a b (p / a)) *
          (((liftSL N y)⁻¹ : SL(2, ℤ)) : Mat2) =
        (σ : Mat2) * upM_an2 a' b' (p / a') := by
    calc
      (((liftSL N x : SL(2, ℤ)) : Mat2) * upM_an2 a b (p / a)) *
          (((liftSL N y)⁻¹ : SL(2, ℤ)) : Mat2)
          = ((σ : Mat2) * upM_an2 a' b' (p / a') *
              ((liftSL N y : SL(2, ℤ)) : Mat2)) *
              (((liftSL N y)⁻¹ : SL(2, ℤ)) : Mat2) := by rw [heq]
      _ = (σ : Mat2) * upM_an2 a' b' (p / a') := by
        rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
          mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  have hrow : rowAct N (e1_an2 N)
      ((σ : Mat2) * upM_an2 a' b' (p / a')) = e1_an2 N := by
    rw [← heq', ← rowAct_mul_an2, ← rowAct_mul_an2,
      rowAct_e1_liftSL_an2 N x hx, hxM,
      rowAct_e1_mul_liftSL_inv N y hy]
  have h1 := congrFun hrow 1
  have hσ10 : ((σ 1 0 : ℤ) : ZMod N) = 0 := Gamma0_mem.mp hσ
  have h1' :
      ((σ 1 1 : ℤ) : ZMod N) *
          (((p : ℤ) / (a' : ℤ) : ℤ) : ZMod N) = 1 := by
    simpa [rowAct, e1_an2, matN, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.mul_apply, upM_an2, hσ10] using h1
  rw [← Int.natCast_div p a'] at h1'
  simp only [Int.cast_natCast] at h1'
  simpa using h1'
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Nebentypus.BranchBasic
section
section
namespace RamanujanPeterssonNebentypus
open ModularForm UpperHalfPlane CongruenceSubgroup
structure NebentypusCuspForm (N : ℕ) (k : ℤ)
    (χ : DirichletCharacter ℂ N) where
  toCuspForm : CuspForm (Gamma1 N) k
  nebentypus : HasNebentypus χ toCuspForm
noncomputable def coeffχ {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N k χ) (n : ℕ) : ℂ :=
  coeff f.toCuspForm n
def IsHeckeEigenformAtχ {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N k χ) (p : ℕ) (c : ℂ) : Prop :=
  ∀ n : ℕ,
    coeffχ f (p * n) +
      (if p ∣ n then χ p * (p : ℂ) ^ (k - 1) * coeffχ f (n / p) else 0) =
        c * coeffχ f n
def HolomorphicNewform.toNebentypusCuspForm {N : ℕ} {k : ℤ}
    {χ : DirichletCharacter ℂ N} (f : HolomorphicNewform N k χ) :
    NebentypusCuspForm N k χ :=
  ⟨f.toCuspForm, f.nebentypus⟩
@[simp] theorem coeffχ_toNebentypusCuspForm {N : ℕ} {k : ℤ}
    {χ : DirichletCharacter ℂ N} (f : HolomorphicNewform N k χ) (n : ℕ) :
    coeffχ f.toNebentypusCuspForm n = coeff f.toCuspForm n := rfl
lemma eigenvalue_eq_coeffχ {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N}
    {f : NebentypusCuspForm N k χ} (h1 : coeffχ f 1 = 1)
    {p : ℕ} (hp : p.Prime) {c : ℂ} (he : IsHeckeEigenformAtχ f p c) :
    c = coeffχ f p := by
  have h := he 1
  simp [hp.not_dvd_one, h1] at h
  simpa [mul_comm] using h.symm
theorem HolomorphicNewform.to_branch_data {N : ℕ} {k : ℤ}
    {χ : DirichletCharacter ℂ N} (f : HolomorphicNewform N k χ) :
    coeffχ f.toNebentypusCuspForm 1 = 1 ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ∃ c : ℂ, IsHeckeEigenformAtχ f.toNebentypusCuspForm p c := by
  refine ⟨f.normalized, ?_⟩
  intro p hp hpN
  obtain ⟨c, hc⟩ := f.heckeEigen p hp hpN
  exact ⟨c, hc⟩
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.LiftAn1
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson CongruenceSubgroup
open scoped MatrixGroups ModularForm
private lemma isCoprime_emod_an1 {d : ℕ} {a₁ c₁ : ℤ}
    (hac : IsCoprime (a₁ : ZMod d) (c₁ : ZMod d)) :
    IsCoprime (c₁ : ZMod d) ((a₁ % c₁ : ℤ) : ZMod d) := by
  have h : (a₁ % c₁ : ℤ) = a₁ + c₁ * (-(a₁ / c₁)) := by rw [Int.emod_def]; ring
  rw [h]
  push_cast
  exact hac.symm.add_mul_left_right _
theorem isCoprime_exists_int_lifts_an1 {d : ℕ} {a c : ZMod d} (hac : IsCoprime a c) :
    ∃ a₀ c₀ : ℤ, (a₀ : ZMod d) = a ∧ (c₀ : ZMod d) = c ∧ IsCoprime a₀ c₀ := by
  obtain ⟨a₁, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨c₁, rfl⟩ := ZMod.intCast_surjective c
  suffices h : ∀ n, ∀ a₁ c₁ : ℤ, c₁.natAbs ≤ n →
      IsCoprime (a₁ : ZMod d) (c₁ : ZMod d) →
      ∃ a₀ c₀ : ℤ, (a₀ : ZMod d) = a₁ ∧ (c₀ : ZMod d) = c₁ ∧ IsCoprime a₀ c₀ from
    h c₁.natAbs a₁ c₁ le_rfl hac
  have zero_case : ∀ a₁ : ℤ, IsCoprime (a₁ : ZMod d) 0 →
      ∃ a₀ c₀ : ℤ,
        (a₀ : ZMod d) = a₁ ∧ (c₀ : ZMod d) = 0 ∧ IsCoprime a₀ c₀ := by
    intro a₁ hac
    have hunit : IsUnit (a₁ : ZMod d) := by rwa [isCoprime_zero_right] at hac
    exact ⟨a₁, d, rfl, by simp, ((ZMod.coe_int_isUnit_iff_isCoprime a₁ d).mp hunit).symm⟩
  intro n
  induction n with
  | zero =>
    intro a₁ c₁ hle hac
    have hc₁ : c₁ = 0 := by omega
    subst hc₁
    simpa using zero_case a₁ (by simpa using hac)
  | succ n ih =>
    intro a₁ c₁ hle hac
    by_cases hc₁ : c₁ = 0
    · subst hc₁; simpa using zero_case a₁ (by simpa using hac)
    obtain ⟨c₀, r₀, hc₀, hr₀, hcop⟩ := ih c₁ (a₁ % c₁)
      (Nat.lt_succ_iff.mp ((EuclideanDomain.remainder_lt a₁ hc₁).trans_le hle))
      (isCoprime_emod_an1 hac)
    refine ⟨r₀ + a₁ / c₁ * c₀, c₀, ?_, hc₀, hcop.symm.add_mul_right_left _⟩
    conv_rhs => rw [← Int.emod_add_ediv_mul a₁ c₁]
    push_cast
    rw [hr₀, hc₀]
theorem isCoprime_of_addOrderOf_an1 {N : ℕ} [NeZero N] {x : PVec N} (hx : addOrderOf x = N) :
    IsCoprime (x 0) (x 1) := by
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (x 0)
  obtain ⟨c, hc⟩ := ZMod.intCast_surjective (x 1)
  set m := Int.gcd a c with hm
  set d := Nat.gcd m N with hd
  have hdN : d ∣ N := Nat.gcd_dvd_right _ _
  have hdm : d ∣ m := Nat.gcd_dvd_left _ _
  have hda : (d : ℤ) ∣ a := (Int.natCast_dvd_natCast.mpr hdm).trans (Int.gcd_dvd_left a c)
  have hdc : (d : ℤ) ∣ c := (Int.natCast_dvd_natCast.mpr hdm).trans (Int.gcd_dvd_right a c)
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdN hNpos
  have hsmul : (N / d) • x = 0 := by
    have key : ∀ b : ℤ, (d : ℤ) ∣ b → ((N / d : ℕ) • ((b : ℤ) : ZMod N)) = 0 := by
      intro b hb
      obtain ⟨b', rfl⟩ := hb
      obtain ⟨N', hN'⟩ := hdN
      have : N / d = N' := by rw [hN']; exact Nat.mul_div_cancel_left _ hdpos
      rw [this, nsmul_eq_mul]
      have : ((N' : ℕ) : ZMod N) * (((d * b' : ℤ)) : ZMod N) = ((N : ℤ) * b' : ℤ) := by
        push_cast; rw [hN']; push_cast; ring
      rw [this]
      have : ((N : ℤ) : ZMod N) = 0 := by simp
      push_cast at this ⊢
      simp
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, Pi.zero_apply]
      rw [← ha]; exact key a hda
    · simp only [Fin.mk_one, Pi.smul_apply, Pi.zero_apply]
      rw [← hc]; exact key c hdc
  have hdiv : N ∣ N / d := by
    have := addOrderOf_dvd_of_nsmul_eq_zero hsmul
    rwa [hx] at this
  have hd1 : d = 1 := by
    have hle : N / d ≤ N := Nat.div_le_self _ _
    have hpos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hNpos hdN) hdpos
    have heq : N / d = N := le_antisymm hle (Nat.le_of_dvd hpos hdiv)
    have := Nat.div_mul_cancel hdN
    rw [heq] at this
    nlinarith
  have hcop : IsCoprime (m : ℤ) (N : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]; exact hd1
  obtain ⟨s, t, hst⟩ := hcop
  have hbez : (m : ℤ) = a * Int.gcdA a c + c * Int.gcdB a c := Int.gcd_eq_gcd_ab a c
  refine ⟨(s * Int.gcdA a c : ℤ), (s * Int.gcdB a c : ℤ), ?_⟩
  have h1 : (s * Int.gcdA a c) * a + (s * Int.gcdB a c) * c + t * N = 1 := by
    rw [← hst, hbez]; ring
  have h2 := congrArg (fun z : ℤ => (z : ZMod N)) h1
  simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_natCast, ZMod.natCast_self,
    mul_zero, add_zero] at h2
  rw [← ha, ← hc]
  push_cast
  linear_combination h2
theorem exists_lift_an1 {N : ℕ} [NeZero N] {x : PVec N} (hx : addOrderOf x = N) :
    ∃ γ : SL(2, ℤ), (fun i => ((γ 1 i : ℤ) : ZMod N)) = x := by
  obtain ⟨a₀, c₀, ha, hc, hcop⟩ := isCoprime_exists_int_lifts_an1 (isCoprime_of_addOrderOf_an1 hx)
  obtain ⟨τ, h0, h1⟩ := (hcop.symm.neg_right).exists_SL2_col (0 : Fin 2)
  refine ⟨τ⁻¹, ?_⟩
  funext i
  fin_cases i
  · simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, h1, ← ha]
  · simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, h0, ← hc]
theorem liftSL_row_an1 {N : ℕ} [NeZero N] {x : PVec N} (hx : addOrderOf x = N) :
    (fun i => ((liftSL N x 1 i : ℤ) : ZMod N)) = x :=
  Classical.epsilon_spec (p := fun γ : SL(2, ℤ) => (fun i => ((γ 1 i : ℤ) : ZMod N)) = x)
    (exists_lift_an1 hx)
theorem slash_eq_of_row_an1 {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (A B : SL(2, ℤ))
    (h : ∀ i, ((A 1 i : ℤ) : ZMod N) = ((B 1 i : ℤ) : ZMod N)) :
    (⇑f ∣[k] A) = ⇑f ∣[k] B := by
  have hmem : A * B⁻¹ ∈ Gamma0 N := by
    rw [Gamma0_mem]
    have h0 := h 0
    have h1 := h 1
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    push_cast
    rw [h0, h1]
    ring
  have hA : A = (A * B⁻¹) * B := by group
  conv_lhs => rw [hA]
  rw [SlashAction.slash_mul]
  congr 1
  rw [ModularForm.SL_slash]
  exact SlashInvariantFormClass.slash_action_eq f _
    (Subgroup.mem_map_of_mem (Matrix.SpecialLinearGroup.mapGL ℝ) hmem)
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.Diamond
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset CongruenceSubgroup
open scoped MatrixGroups ModularForm
theorem slash_eq_of_mem_Gamma0_an3 {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N) k)
    (σ : SL(2, ℤ)) (hσ : σ ∈ Gamma0 N) : (⇑f ∣[k] σ) = ⇑f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantFormClass.slash_action_eq f _ ⟨σ, hσ, rfl⟩
theorem addOrderOf_unit_smul_an3 {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (y : PVec N) :
    addOrderOf (fun i => (u : ZMod N) * y i) = addOrderOf y := by
  have : (fun i => (u : ZMod N) * y i) = DistribSMul.toAddMonoidHom (PVec N) u y := by
    funext i; simp [Units.smul_def]
  rw [this]
  exact addOrderOf_injective _ (MulAction.injective u) y
theorem famF_unit_smul_an3 {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N) k)
    (u : (ZMod N)ˣ) (y : PVec N) (hy : addOrderOf y = N) :
    famF N k f (fun i => (u : ZMod N) * y i) = famF N k f y := by
  have hy' : addOrderOf (fun i => (u : ZMod N) * y i) = N := by
    rw [addOrderOf_unit_smul_an3]; exact hy
  set γ' := liftSL N (fun i => (u : ZMod N) * y i) with hγ'
  set γ := liftSL N y with hγ
  have hσ : γ' * γ⁻¹ ∈ Gamma0 N := by
    rw [Gamma0_mem]
    have e1 := liftSL_spec_an3 N _ hy' 0
    have e2 := liftSL_spec_an3 N _ hy' 1
    have e3 := liftSL_spec_an3 N y hy 0
    have e4 := liftSL_spec_an3 N y hy 1
    rw [← hγ'] at e1 e2
    rw [← hγ] at e3 e4
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Int.cast_add, Int.cast_mul, Int.cast_neg]
    rw [e1, e2, e3, e4]
    ring
  have key : γ' = (γ' * γ⁻¹) * γ := by group
  have h2 : (⇑f ∣[k] γ') = ⇑f ∣[k] γ := by
    conv_lhs => rw [key]
    rw [SlashAction.slash_mul, slash_eq_of_mem_Gamma0_an3 f _ hσ]
  funext z
  unfold famF
  split_ifs with h
  · rw [← hγ', ← hγ, h2]
  · rfl
theorem eichFam_unit_smul_an3 {N : ℕ} [NeZero N] {w : ℕ} (f : CuspForm (Gamma0 N) ((w : ℤ) + 2))
    (u : (ZMod N)ˣ) (y : PVec N) (hy : addOrderOf y = N) :
    eichFam N w f (fun i => (u : ZMod N) * y i) = eichFam N w f y := by
  unfold eichFam
  rw [famF_unit_smul_an3 f u y hy]
theorem actF_pScal_eichFam (N : ℕ) [NeZero N] (w : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (y : PVec N) (hy : addOrderOf y = N) (z : ℂ)
    (hz : 0 < z.im) :
    actF N w (pScal p) (eichFam N w f) y z = (p : ℂ) ^ w * eichFam N w f y z := by
  have hcop : Nat.Coprime p N := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpN
  set u : (ZMod N)ˣ := (ZMod.unitOfCoprime p hcop)⁻¹ with hu
  have hup : (u : ZMod N) * p = 1 := by
    have h1 := (ZMod.unitOfCoprime p hcop).inv_mul
    simpa [hu, ZMod.coe_unitOfCoprime] using h1
  have hrow : ∀ x : PVec N, rowAct N x (pScal p) = y ↔ x = fun i => (u : ZMod N) * y i := by
    intro x
    have hx : rowAct N x (pScal p) = fun i => (p : ZMod N) * x i := by
      funext i
      fin_cases i <;> simp [rowAct, matN, pScal, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
        ring
    rw [hx]
    constructor
    · intro h
      funext i
      have h' := congrFun h i
      linear_combination (u : ZMod N) * h' + (-(x i)) * hup
    · intro h
      subst h
      funext i
      linear_combination (y i) * hup
  have hfib : (Finset.univ.filter fun x : PVec N => rowAct N x (pScal p) = y) =
      {fun i => (u : ZMod N) * y i} := by
    ext x; simp [hrow]
  have hjj : jj (pScal p) z = p := by simp [jj, pScal]
  have hmob : mob (pScal p) z = z := by
    have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    unfold mob
    rw [hjj]
    simp [pScal]
    field_simp
  unfold actF
  rw [hfib, Finset.sum_singleton, hjj, hmob, eichFam_unit_smul_an3 f u y hy]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.EigenFun
section
noncomputable section
namespace RamanujanPeterssonGeneral.An4
open RamanujanPeterssonGeneral RamanujanPetersson Polynomial Finset
def linA (a : Mat2 → ℂ) (ξ : HeckeAlg) : ℂ := ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) * a M
theorem linA_eq_sum_of_subset (a : Mat2 → ℂ) (ξ : HeckeAlg) (s : Finset Mat2)
    (hs : ξ.coeff.support ⊆ s) : linA a ξ = ∑ M ∈ s, (ξ.coeff M : ℂ) * a M := by
  unfold linA
  refine Finset.sum_subset hs fun M _ hM => ?_
  rw [Finsupp.notMem_support_iff.mp hM]
  simp
theorem linA_add (a : Mat2 → ℂ) (ξ η : HeckeAlg) :
    linA a (ξ + η) = linA a ξ + linA a η := by
  classical
  have hs : (ξ + η).coeff.support ⊆ ξ.coeff.support ∪ η.coeff.support := by
    rw [MonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [linA_eq_sum_of_subset _ _ _ hs,
    linA_eq_sum_of_subset a ξ (ξ.coeff.support ∪ η.coeff.support) Finset.subset_union_left,
    linA_eq_sum_of_subset a η (ξ.coeff.support ∪ η.coeff.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_add]
  simp [add_mul]
theorem linA_smul (a : Mat2 → ℂ) (c : ℚ) (ξ : HeckeAlg) :
    linA a (c • ξ) = (c : ℂ) * linA a ξ := by
  have hs : (c • ξ).coeff.support ⊆ ξ.coeff.support := by
    rw [MonoidAlgebra.coeff_smul]; exact Finsupp.support_smul
  rw [linA_eq_sum_of_subset _ _ _ hs, linA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_smul]
  simp [mul_assoc]
theorem linA_zero (a : Mat2 → ℂ) : linA a 0 = 0 := by simp [linA]
theorem linA_neg (a : Mat2 → ℂ) (ξ : HeckeAlg) : linA a (-ξ) = - linA a ξ := by
  have := linA_smul a (-1) ξ
  simpa using this
theorem linA_sub (a : Mat2 → ℂ) (ξ η : HeckeAlg) :
    linA a (ξ - η) = linA a ξ - linA a η := by
  rw [sub_eq_add_neg, linA_add, linA_neg, sub_eq_add_neg]
theorem linA_sum {ι : Type*} (a : Mat2 → ℂ) (s : Finset ι) (g : ι → HeckeAlg) :
    linA a (∑ i ∈ s, g i) = ∑ i ∈ s, linA a (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linA_zero]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, linA_add, ih]
theorem linA_single (a : Mat2 → ℂ) (M : Mat2) (c : ℚ) :
    linA a (MonoidAlgebra.single M c) = (c : ℂ) * a M := by
  unfold linA
  rw [MonoidAlgebra.coeff_single]
  by_cases hc : c = 0
  · simp [hc]
  · rw [Finsupp.support_single_ne_zero _ hc]; simp
theorem linA_hk (a : Mat2 → ℂ) (M : Mat2) : linA a (hk M) = a M := by
  have := linA_single a M 1
  simpa [hk, MonoidAlgebra.of_apply] using this
theorem linA_one (a : Mat2 → ℂ) : linA a 1 = a 1 := by
  have : (1 : HeckeAlg) = hk 1 := rfl
  rw [this, linA_hk]
theorem linA_pmEq (a : Mat2 → ℂ) (ha : ∀ M, a (-M) = a M) {ξ η : HeckeAlg} (h : PMEq ξ η) :
    linA a ξ = linA a η := by
  have key : ∀ x ∈ pmSpan, linA a x = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨M, rfl⟩
      rw [linA_sub, linA_hk, linA_hk, ha, sub_self]
    · exact linA_zero a
    · intro x y _ _ hx hy
      rw [linA_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [linA_smul, hx, mul_zero]
  have := key _ h
  rw [linA_sub] at this
  exact sub_eq_zero.mp this
theorem linA_mul (a : Mat2 → ℂ) (ξ η : HeckeAlg) :
    linA a (ξ * η) = ∑ M ∈ ξ.coeff.support, ∑ N ∈ η.coeff.support,
      (ξ.coeff M : ℂ) * (η.coeff N : ℂ) * a (M * N) := by
  have hx : ξ * η = ∑ M ∈ ξ.coeff.support, ∑ N ∈ η.coeff.support,
      MonoidAlgebra.single (M * N) (ξ.coeff M * η.coeff N) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single ξ, ← MonoidAlgebra.sum_coeff_single η]
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single]
    exact Finset.sum_comm
  rw [hx, linA_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [linA_sum]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [linA_single]
  push_cast
  ring
theorem linA_hk_mul (a : Mat2 → ℂ) (M : Mat2) (η : HeckeAlg) :
    linA a (hk M * η) = ∑ N ∈ η.coeff.support, (η.coeff N : ℂ) * a (M * N) := by
  have hx : hk M * η = ∑ N ∈ η.coeff.support, MonoidAlgebra.single (M * N) (η.coeff N) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single η]
    simp only [Finsupp.sum, Finset.mul_sum, hk, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single, one_mul]
  rw [hx, linA_sum]
  simp only [linA_single]
theorem matN_mul (L : ℕ) (M N : Mat2) : matN L (M * N) = matN L M * matN L N := by
  unfold matN
  exact (Int.castRingHom (ZMod L)).mapMatrix.map_mul M N
theorem matN_one (L : ℕ) : matN L 1 = 1 := by
  unfold matN
  exact (Int.castRingHom (ZMod L)).mapMatrix.map_one
theorem matN_neg (L : ℕ) (M : Mat2) : matN L (-M) = - matN L M := by
  unfold matN
  exact (Int.castRingHom (ZMod L)).mapMatrix.map_neg M
theorem rowAct_mul (L : ℕ) (x : PVec L) (M N : Mat2) :
    rowAct L x (M * N) = rowAct L (rowAct L x M) N := by
  unfold rowAct
  rw [matN_mul, Matrix.vecMul_vecMul]
theorem rowAct_one (L : ℕ) (x : PVec L) : rowAct L x 1 = x := by
  unfold rowAct
  rw [matN_one, Matrix.vecMul_one]
theorem rowAct_neg (L : ℕ) (x : PVec L) (M : Mat2) : rowAct L x (-M) = - rowAct L x M := by
  unfold rowAct
  rw [matN_neg, Matrix.vecMul_neg]
theorem rowAct_neg_left (L : ℕ) (x : PVec L) (M : Mat2) : rowAct L (-x) M = - rowAct L x M := by
  unfold rowAct
  rw [Matrix.neg_vecMul]
theorem actF_def (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2) (Ψ : PVec L → ℂ → ℂ) (y : PVec L) (z : ℂ) :
    actF L w M Ψ y z = ∑ x with rowAct L x M = y, jj M z ^ w * Ψ x (mob M z) := rfl
theorem algActF_def (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (Ψ : PVec L → ℂ → ℂ) (y : PVec L)
    (z : ℂ) : algActF L w ξ Ψ y z = linA (fun M => actF L w M Ψ y z) ξ := rfl
theorem algActF_hk (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2) (Ψ : PVec L → ℂ → ℂ) (y : PVec L)
    (z : ℂ) : algActF L w (hk M) Ψ y z = actF L w M Ψ y z := by
  rw [algActF_def, linA_hk]
theorem jj_one (z : ℂ) : jj 1 z = 1 := by simp [jj]
theorem mob_one (z : ℂ) : mob 1 z = z := by simp [mob, jj_one]
theorem actF_one (L : ℕ) [NeZero L] (w : ℕ) (Ψ : PVec L → ℂ → ℂ) (y : PVec L) (z : ℂ) :
    actF L w 1 Ψ y z = Ψ y z := by
  rw [actF_def]
  simp [rowAct_one, jj_one, mob_one, Finset.filter_eq']
theorem algActF_one (L : ℕ) [NeZero L] (w : ℕ) (Ψ : PVec L → ℂ → ℂ) (y : PVec L) (z : ℂ) :
    algActF L w 1 Ψ y z = Ψ y z := by
  rw [algActF_def, linA_one]; exact actF_one L w Ψ y z
theorem algActF_sub (L : ℕ) [NeZero L] (w : ℕ) (ξ η : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) :
    algActF L w (ξ - η) Ψ y z = algActF L w ξ Ψ y z - algActF L w η Ψ y z := by
  simp only [algActF_def, linA_sub]
theorem algActF_add (L : ℕ) [NeZero L] (w : ℕ) (ξ η : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) :
    algActF L w (ξ + η) Ψ y z = algActF L w ξ Ψ y z + algActF L w η Ψ y z := by
  simp only [algActF_def, linA_add]
theorem algActF_smul (L : ℕ) [NeZero L] (w : ℕ) (c : ℚ) (ξ : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) :
    algActF L w (c • ξ) Ψ y z = (c : ℂ) * algActF L w ξ Ψ y z := by
  simp only [algActF_def, linA_smul]
theorem jj_neg (M : Mat2) (z : ℂ) : jj (-M) z = - jj M z := by
  simp only [jj, Matrix.neg_apply, Int.cast_neg]; ring
theorem mob_neg (M : Mat2) (z : ℂ) : mob (-M) z = mob M z := by
  simp only [mob, jj_neg, Matrix.neg_apply, Int.cast_neg]
  have h1 : (-(M 0 0 : ℂ)) * z + -(M 0 1 : ℂ) = -((M 0 0 : ℂ) * z + M 0 1) := by ring
  rw [h1, neg_div_neg_eq]
theorem actF_neg (L : ℕ) [NeZero L] (w : ℕ) (hw : Even w) (M : Mat2) (Ψ : PVec L → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = Ψ x z) (y : PVec L) (z : ℂ) :
    actF L w (-M) Ψ y z = actF L w M Ψ y z := by
  rw [actF_def, actF_def, mob_neg, jj_neg, hw.neg_pow]
  refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ (by simp) (by simp) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg, rowAct_neg_left] at hx ⊢
    rw [← neg_eq_iff_eq_neg.mpr hx.symm]
    simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg, rowAct_neg_left] at hx ⊢
    rw [hx]; simp
  · intro x _
    rw [hΨ]
theorem algActF_pmEq (L : ℕ) [NeZero L] (w : ℕ) (hw : Even w) {ξ η : HeckeAlg} (h : PMEq ξ η)
    (Ψ : PVec L → ℂ → ℂ) (hΨ : ∀ x z, Ψ (-x) z = Ψ x z) (y : PVec L) (z : ℂ) :
    algActF L w ξ Ψ y z = algActF L w η Ψ y z := by
  rw [algActF_def, algActF_def]
  exact linA_pmEq _ (fun M => actF_neg L w hw M Ψ hΨ y z) h
theorem actF_even (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2) (Ψ : PVec L → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = Ψ x z) (y : PVec L) (z : ℂ) :
    actF L w M Ψ (-y) z = actF L w M Ψ y z := by
  rw [actF_def, actF_def]
  refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ (by simp) (by simp) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg_left] at hx ⊢
    rw [hx]; simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg_left] at hx ⊢
    rw [hx]
  · intro x _
    rw [hΨ]
theorem algActF_even (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = Ψ x z) (y : PVec L) (z : ℂ) :
    algActF L w ξ Ψ (-y) z = algActF L w ξ Ψ y z := by
  simp only [algActF_def, actF_even L w _ Ψ hΨ y z]
theorem mob_mul (M N : Mat2) (z : ℂ) (hN : jj N z ≠ 0) : mob (M * N) z = mob M (mob N z) := by
  set v := mob N z with hv
  have hj : jj (M * N) z = jj M v * jj N z := jj_mul M N z hN
  by_cases hM : jj M v = 0
  · have h0 : jj (M * N) z = 0 := by rw [hj, hM, zero_mul]
    simp [mob, h0, hM]
  · have : ((M * N) 0 0 : ℂ) * z + ((M * N) 0 1 : ℂ) = ((M 0 0 : ℂ) * v + M 0 1) * jj N z := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hv, mob]
      unfold jj at hN ⊢
      field_simp
      ring
    unfold mob
    rw [this, hj]
    exact mul_div_mul_right _ _ hN
theorem actF_mul (L : ℕ) [NeZero L] (w : ℕ) (M N : Mat2) (Ψ : PVec L → ℂ → ℂ) (y : PVec L)
    (z : ℂ) (hN : jj N z ≠ 0) :
    actF L w (M * N) Ψ y z = actF L w N (actF L w M Ψ) y z := by
  classical
  have hrhs : actF L w N (actF L w M Ψ) y z =
      ∑ u ∈ Finset.univ.filter (fun u => rowAct L u N = y),
        ∑ x ∈ Finset.univ.filter (fun x => rowAct L x M = u),
          jj N z ^ w * (jj M (mob N z) ^ w * Ψ x (mob M (mob N z))) := by
    rw [actF_def]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [actF_def, Finset.mul_sum]
  rw [hrhs, actF_def,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun x => rowAct L x (M * N) = y)
      (t := Finset.univ.filter fun u => rowAct L u N = y) (g := fun x => rowAct L x M)
      (by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rwa [rowAct_mul] at hx)]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  refine Finset.sum_congr ?_ fun x _ => ?_
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [rowAct_mul, h, hu], h⟩
  · have hj : jj (M * N) z = jj M (mob N z) * jj N z := jj_mul M N z hN
    rw [hj, mob_mul M N z hN, mul_pow]
    ring
theorem actF_algActF (L : ℕ) [NeZero L] (w : ℕ) (N : Mat2) (ξ : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) :
    actF L w N (algActF L w ξ Ψ) y z =
      ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) * actF L w N (actF L w M Ψ) y z := by
  rw [actF_def]
  simp only [algActF_def, linA, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [actF_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring
theorem algActF_mul (L : ℕ) [NeZero L] (w : ℕ) (ξ η : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) (h : ∀ N ∈ η.coeff.support, jj N z ≠ 0) :
    algActF L w (ξ * η) Ψ y z = algActF L w η (algActF L w ξ Ψ) y z := by
  rw [algActF_def, linA_mul]
  simp only [algActF_def, linA, actF_algActF, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun N hN => Finset.sum_congr rfl fun M _ => ?_
  rw [actF_mul L w M N Ψ y z (h N hN)]
  ring
theorem algActF_congr (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (Ψ Ψ' : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) (h : ∀ M ∈ ξ.coeff.support, ∀ x, Ψ x (mob M z) = Ψ' x (mob M z)) :
    algActF L w ξ Ψ y z = algActF L w ξ Ψ' y z := by
  simp only [algActF_def, linA]
  refine Finset.sum_congr rfl fun M hM => ?_
  simp only [actF_def]
  rw [Finset.sum_congr rfl fun x _ => by rw [h M hM x]]
theorem algActF_const_smul (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (c : ℂ)
    (Ψ : PVec L → ℂ → ℂ) (y : PVec L) (z : ℂ) :
    algActF L w ξ (fun x t => c * Ψ x t) y z = c * algActF L w ξ Ψ y z := by
  simp only [algActF_def, linA, Finset.mul_sum, actF_def]
  refine Finset.sum_congr rfl fun M _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  ring
theorem jj_T_mul (N : Mat2) (z : ℂ) : jj (matT * N) z = jj N z := by
  simp [jj, matT, Matrix.mul_apply, Fin.sum_univ_two]
theorem actF_T_mul (L : ℕ) [NeZero L] (w : ℕ) (Ψ : PVec L → ℂ → ℂ)
    (hT : ∀ y z, actF L w matT Ψ y z = Ψ y z) (h0 : ∀ x, Ψ x 0 = 0) (N : Mat2) (y : PVec L)
    (z : ℂ) : actF L w (matT * N) Ψ y z = actF L w N Ψ y z := by
  by_cases hN : jj N z = 0
  · have h1 : jj (matT * N) z = 0 := by rw [jj_T_mul, hN]
    simp only [actF_def, mob, h1, hN, div_zero, h0, mul_zero, Finset.sum_const_zero]
  · rw [actF_mul L w matT N Ψ y z hN]
    have : actF L w matT Ψ = Ψ := funext fun y => funext fun z => hT y z
    rw [this]
theorem algActF_one_sub_T_mul (L : ℕ) [NeZero L] (w : ℕ) (η : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (hT : ∀ y z, actF L w matT Ψ y z = Ψ y z) (h0 : ∀ x, Ψ x 0 = 0) (y : PVec L) (z : ℂ) :
    algActF L w ((1 - hk matT) * η) Ψ y z = 0 := by
  rw [sub_mul, one_mul, algActF_sub, algActF_def, algActF_def, linA_hk_mul, sub_eq_zero]
  unfold linA
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [actF_T_mul L w Ψ hT h0 N y z]
end RamanujanPeterssonGeneral.An4
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.EigenMask
section
noncomputable section
namespace RamanujanPeterssonGeneral.An4
open RamanujanPeterssonGeneral RamanujanPetersson Polynomial Finset
def GoodMat (L : ℕ) (M : Mat2) : Prop := 0 < M.det ∧ IsUnit ((M.det : ℤ) : ZMod L)
def GoodAlg (L : ℕ) (ξ : HeckeAlg) : Prop := ∀ M ∈ ξ.coeff.support, GoodMat L M
theorem GoodAlg.posDet {L : ℕ} {ξ : HeckeAlg} (h : GoodAlg L ξ) : PosDet ξ := fun M hM => (h M hM).1
theorem GoodAlg.add {L : ℕ} {ξ η : HeckeAlg} (hξ : GoodAlg L ξ) (hη : GoodAlg L η) :
    GoodAlg L (ξ + η) := by
  intro N hN
  rw [MonoidAlgebra.coeff_add] at hN
  rcases Finset.mem_union.mp (Finsupp.support_add hN) with h | h
  · exact hξ N h
  · exact hη N h
theorem GoodAlg.sub {L : ℕ} {ξ η : HeckeAlg} (hξ : GoodAlg L ξ) (hη : GoodAlg L η) :
    GoodAlg L (ξ - η) := by
  intro N hN
  rw [MonoidAlgebra.coeff_sub] at hN
  rcases Finset.mem_union.mp (Finsupp.support_sub hN) with h | h
  · exact hξ N h
  · exact hη N h
theorem GoodAlg.hk {L : ℕ} {M : Mat2} (hM : GoodMat L M) : GoodAlg L (hk M) := by
  intro N hN
  have : N = M := by
    simpa [RamanujanPetersson.hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
      Finsupp.support_single_ne_zero] using hN
  rw [this]; exact hM
theorem GoodAlg.one {L : ℕ} : GoodAlg L 1 := by
  have : (1 : HeckeAlg) = RamanujanPetersson.hk 1 := rfl
  rw [this]
  exact GoodAlg.hk ⟨by simp, by simp⟩
theorem GoodAlg.sum {L : ℕ} {ι : Type*} (s : Finset ι) {g : ι → HeckeAlg}
    (h : ∀ i ∈ s, GoodAlg L (g i)) : GoodAlg L (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro N hN; simp at hN
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem GoodAlg.of_supportedDet {L : ℕ} {n : ℕ} (hn : 1 ≤ n) (hu : IsUnit ((n : ℤ) : ZMod L))
    {ξ : HeckeAlg} (h : SupportedDet n ξ) : GoodAlg L ξ := by
  intro N hN
  refine ⟨?_, ?_⟩
  · rw [h N hN]; exact_mod_cast hn
  · rw [h N hN]; exact hu
theorem SupportedDet_heckeInfty (n : ℕ) : SupportedDet n (heckeInfty n) := by
  intro N hN
  unfold heckeInfty at hN
  have key : ∀ (s : Finset ℕ) (g : ℕ → HeckeAlg), (∀ a ∈ s, SupportedDet n (g a)) →
      SupportedDet n (∑ a ∈ s, g a) := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => intro N hN; simp at hN
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      intro N hN
      rw [MonoidAlgebra.coeff_add] at hN
      rcases Finset.mem_union.mp (Finsupp.support_add hN) with h | h
      · exact hg a (Finset.mem_insert_self _ _) N h
      · exact ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) N h
  refine key _ _ (fun a ha => key _ _ (fun b _ N' hN' => ?_)) N hN
  have : N' = !![(a : ℤ), b; 0, (n / a : ℕ)] := by
    simpa [RamanujanPetersson.hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
      Finsupp.support_single_ne_zero] using hN'
  rw [this, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
  have hd : a ∣ n := Nat.dvd_of_mem_divisors ha
  simp
  exact_mod_cast Nat.mul_div_cancel' hd
theorem det_pScal (s : ℕ) : (pScal s).det = (s : ℤ) ^ 2 := by
  simp [pScal, Matrix.det_fin_two, sq]
theorem unit_natCast_of_not_dvd (L p : ℕ) [Fact p.Prime] (h : ¬ p ∣ L) :
    IsUnit ((p : ℤ) : ZMod L) := by
  have : IsUnit (p : ZMod L) := (ZMod.isUnit_iff_coprime p L).mpr
    ((Nat.Prime.coprime_iff_not_dvd (Fact.out)).mpr h)
  simpa using this
theorem mob_im_eq (M : Mat2) (z : ℂ) :
    (mob M z).im = (M.det : ℝ) * z.im / Complex.normSq (jj M z) := by
  by_cases hj : jj M z = 0
  · simp [mob, hj]
  · unfold mob
    rw [Complex.div_im]
    simp only [jj, Matrix.det_fin_two, Complex.add_im, Complex.add_re, Complex.mul_im,
      Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero,
      Complex.normSq_apply]
    have hns0 : Complex.normSq (jj M z) ≠ 0 := (Complex.normSq_pos.mpr hj).ne'
    have hns : ((M 1 0 : ℝ) * z.re + M 1 1) * ((M 1 0 : ℝ) * z.re + M 1 1) +
        (M 1 0 : ℝ) * z.im * ((M 1 0 : ℝ) * z.im) ≠ 0 := by
      simpa [Complex.normSq_apply, jj] using hns0
    push_cast
    field_simp
    ring
theorem mob_im_pos_iff {M : Mat2} (hM : 0 < M.det) (z : ℂ) : 0 < (mob M z).im ↔ 0 < z.im := by
  constructor
  · intro h
    by_contra hz
    push Not at hz
    rw [mob_im_eq] at h
    have h1 : (M.det : ℝ) * z.im ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hM.le) hz
    exact absurd h (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg h1 (Complex.normSq_nonneg _)))
  · exact fun hz => mob_im hM hz
theorem addOrderOf_rowAct (L : ℕ) [NeZero L] (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod L))
    (x : PVec L) : addOrderOf (rowAct L x M) = addOrderOf x := by
  have hdet : (matN L M).det = ((M.det : ℤ) : ZMod L) := by
    unfold matN
    have := (Int.castRingHom (ZMod L)).map_det M
    simpa [RingHom.mapMatrix_apply] using this.symm
  have hu : IsUnit (matN L M).det := hdet ▸ hM
  let f : PVec L →+ PVec L :=
    { toFun := fun x => Matrix.vecMul x (matN L M)
      map_zero' := Matrix.zero_vecMul _
      map_add' := fun a b => Matrix.add_vecMul _ _ _ }
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : Matrix.vecMul (Matrix.vecMul a (matN L M)) (matN L M)⁻¹ =
        Matrix.vecMul (Matrix.vecMul b (matN L M)) (matN L M)⁻¹ := by
      show Matrix.vecMul (f a) _ = Matrix.vecMul (f b) _
      rw [hab]
    rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu,
      Matrix.vecMul_one, Matrix.vecMul_one] at h1
  exact addOrderOf_injective f hinj x
def msk (L : ℕ) (Ψ : PVec L → ℂ → ℂ) : PVec L → ℂ → ℂ :=
  fun x z => if addOrderOf x = L ∧ 0 < z.im then Ψ x z else 0
theorem actF_msk (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2) (hM : GoodMat L M) (Ψ : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) : actF L w M (msk L Ψ) y z = msk L (actF L w M Ψ) y z := by
  by_cases h : addOrderOf y = L ∧ 0 < z.im
  · rw [msk, ite_eq_left h, actF_def, actF_def]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx' : addOrderOf x = L := by rw [← addOrderOf_rowAct L M hM.2 x, hx]; exact h.1
    simp [msk, hx', (mob_im_pos_iff hM.1 z).mpr h.2]
  · rw [msk, ite_eq_right h, actF_def]
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have : ¬ (addOrderOf x = L ∧ 0 < (mob M z).im) := by
      rintro ⟨h1, h2⟩
      exact h ⟨by rw [← hx, addOrderOf_rowAct L M hM.2 x]; exact h1,
        (mob_im_pos_iff hM.1 z).mp h2⟩
    simp [msk, this]
theorem algActF_msk (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (hξ : GoodAlg L ξ)
    (Ψ : PVec L → ℂ → ℂ) (y : PVec L) (z : ℂ) :
    algActF L w ξ (msk L Ψ) y z = msk L (algActF L w ξ Ψ) y z := by
  simp only [algActF_def, linA]
  rw [Finset.sum_congr rfl fun M hM => by rw [actF_msk L w M (hξ M hM)]]
  unfold msk
  by_cases h : addOrderOf y = L ∧ 0 < z.im
  · simp [h, algActF_def, linA]
  · simp [h]
end RamanujanPeterssonGeneral.An4
end
end
