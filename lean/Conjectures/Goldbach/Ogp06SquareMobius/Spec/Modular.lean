import Conjectures.Goldbach.Ogp06SquareMobius.Spec.Geometric
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M18

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Spec.Modular.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
open RamanujanPetersson
namespace OgpMobiusProof

/-! Pass from the modular parity trace comparison to power sums with a prescribed pair of roots. -/
noncomputable section
namespace OGP.Spec
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus

theorem ram_radius (p w : ℕ) : ramanujanRadius p (w+2) = radius p w := by
  unfold radius ramanujanRadius
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
  congr 1
  push_cast
  ring

theorem main_term (p w : ℕ) :
    ∃ c : ℂ, ∀ n, 2 * ((bigMain p (w+2)).map (· ^ n)).sum = c * pole p w ^ (n:ℕ) := by
  by_cases e : w = 0
  · subst w
    have t : pole p 0 = (p:ℂ) := by
      change (Real.sqrt p:ℂ)^2 = _
      rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
    exact ⟨2,fun n => by simp [t,bigMain]⟩
  exact ⟨0,fun n => by simp [bigMain,e]⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
theorem power_trace (T D : V →ₗ[ℂ] V) (h : Commute T D) (p : ℕ) (k : ℤ) :
    ∃ A : Multiset ℂ, ∀ n, LinearMap.trace ℂ V (heckeSeq T D p k n) = ps A n := by
  obtain ⟨P,e⟩ := exists_multiset_trace_aux p k _ (V:=V) rfl T D h
  let q := (p:ℂ)^(k-1)
  choose r a b using fun t : ℂ × ℂ => exists_roots q t.1 t.2
  refine ⟨P.bind (fun t => ({(r t).1,(r t).2} : Multiset ℂ)),fun n => ?_⟩
  rw [e,ps]
  have y : (P.map (fun t => hsScalar q t.1 t.2 n)).sum =
      (P.map fun t => (r t).1 ^ n + (r t).2 ^ n).sum :=
    congrArg Multiset.sum (Multiset.map_congr rfl fun t _ =>
      hsScalar_eq_pow_add_pow _ _ _ _ _ (a t) (b t) n)
  rw [y]
  simp

variable {M p w : ℕ} [hp : Fact p.Prime] {A : Multiset ℂ}

theorem moment_eq (m : 0 < M) (e : M < p) (w n : ℕ) (d : 0 < n) :
    ((ellSumLevel (GaloisField p n) (5*M) (symTr (w+2) (p^n)):ℂ) /
      (variableChangeCard (p^n):ℂ)) = moment p M 0 w n := by
  rw [Geo.quotient _ m e d]
  simp [moment,Geo.integral,symTr]

theorem modular_fits (m : 0 < M) (e : M < p) (T D : V →ₗ[ℂ] V)
    (ha : ∀ n, LinearMap.trace ℂ V (heckeSeq T D p (w+2) n) = ps A n)
    (hb : ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        ‖LinearMap.trace ℂ V (heckeSeq T D p (w+2) n) +
            2 * ((ellSumLevel (GaloisField p n) (5*M)
              (symTr (w+2) (p ^ n)) : ℂ) / (variableChangeCard (p ^ n) : ℂ)) -
            2 * ((bigMain p (w+2)).map (· ^ n)).sum‖ ≤
          C * (n + 1) ^ d * ramanujanRadius p (w+2) ^ n) :
    Fits p w (moment p M 0 w) A := by
  obtain ⟨C,d,z,h⟩ := hb
  obtain ⟨c,t⟩ := main_term p w
  refine ⟨c,Small.poly (rad_pos w).le C z d (fun n hn => ?_)⟩
  have a := h n hn
  rwa [ha,moment_eq m e w n hn,t,ram_radius] at a

theorem nodiv (m : 0 < M) (e : 5*M < p) : ¬p ∣ 5*M :=
  fun h => e.not_ge (Nat.le_of_dvd (by omega) h)

theorem rows (m : 0 < M) (e : 5*M < p) : Rows p M := by
  haveI : NeZero (5*M) := ⟨by omega⟩
  intro w
  obtain ⟨V,i1,i2,i3,T,D,k,_,b⟩ :=
    modular_side_parity (5*M) (by omega) (Or.inl (dvd_mul_right _ _)) w p (nodiv m e)
  obtain ⟨A,t⟩ := power_trace T D k p (w+2)
  exact ⟨A,modular_fits m (by omega) T D t b⟩

theorem distinguished (m : 0 < M) (e : 5*M < p)
    {χ : DirichletCharacter ℂ (5*M)}
    (f : NebentypusCuspForm (5*M) (w+2) χ) (a : f.toCuspForm ≠ 0)
    (c : ℂ) (hc : IsHeckeEigenformAtχ f p c) :
    ∃ (A : Multiset ℂ) (x y : ℂ), Fits p w (raw p M w) A ∧ x ∈ A ∧ y ∈ A ∧
      x+y = (χ p)⁻¹*c ∧ x*y = (p:ℂ)^(w+1:ℕ)*(χ p)⁻¹ := by
  haveI : NeZero (5*M) := ⟨by omega⟩
  obtain ⟨V,i1,i2,i3,T,D,k,t,b⟩ :=
    modular_side_parity (5*M) (by omega) (Or.inl (dvd_mul_right _ _)) w p (nodiv m e)
  obtain ⟨v,n,h₁,h₂⟩ := t χ (character_neg_one_eq_centralScalar w f a) f c a hc
  obtain ⟨A,hA,x,y,j,l,q⟩ := RamanujanPeterssonNebentypus.exists_multiset_trace_heckeSeq
    T D k p (w+2) _ _ v n h₁ h₂
  have h := modular_fits (w:=w) (A:=A) m (by omega : M < p) T D hA b
  obtain ⟨B,u,r⟩ := (rows m e).raw_sum h
  refine ⟨B,x,y,r,Multiset.mem_of_le (q.trans u) (by simp),
    Multiset.mem_of_le (q.trans u) (by simp),j,?_⟩
  rw [show (w:ℤ)+2-1 = (↑(w+1:ℕ):ℤ) by omega,zpow_natCast] at l
  exact l
end OGP.Spec
