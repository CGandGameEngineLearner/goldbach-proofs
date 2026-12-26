import Conjectures.ArxivProblems.HoweRigidTwo.Exceptions
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.GroupTheory.Exponent
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Group.Pi.Units

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section NeighbourClass. -/
section
open scoped BigOperators Classical
namespace RigidTwo.NeighbourClass

open OldPowerImage OldProjection OldQuotient

abbrev Char (n : ℕ) := AddChar (Additive (ZMod n)ˣ) ℂ

variable {d Q R : ℕ}

def labels (K : Subgroup (ZMod Q)ˣ) (E : ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (i : ℕ) : oldGroup (ZMod d)ˣ K E :=
  (u i, QuotientGroup.mk' (powerImage K E) (v i))

def pure (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (K : Subgroup (ZMod Q)ˣ) (e : ℝ) : Prop :=
  ∀ (ψ : Char d) (ν : Char Q),
    (∑ i ∈ B, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (v i))‖ ^ 2) ≤ e →
    ∀ z ∈ K, ν (Additive.ofMul z) = 1

def mixed (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (r : ℕ → (ZMod R)ˣ) (e : ℝ) (M : ℕ) : Prop :=
  ∃ (ψ : Char d) (ν : Char Q) (χ : Char R),
    (∑ i ∈ B, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (v i)) *
      χ (Additive.ofMul (r i))‖ ^ 2) < e ∧ M < orderOf χ

end RigidTwo.NeighbourClass
end

/- Upstream section LocalPrescription. -/
section
open scoped BigOperators Classical
namespace RigidTwo.LocalPrescription

open NeighbourClass LocalImage LocalPure OldQuotient LocalJoin OldPowerImage

variable {ι : Type} {G : ι → Type} [∀ i, CommGroup (G i)] {d Q : ℕ}

set_option maxHeartbeats 260000 in
noncomputable def axis (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (i : ι) : G i →* (ZMod Q)ˣ :=
  ρ.toMonoidHom.comp (MonoidHom.mulSingle G i)

set_option maxHeartbeats 260000 in
noncomputable def localChar (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (i : ι) :
    NeighbourClass.Char Q →* AddChar (Additive (G i)) ℂ where
  toFun ν := pull (axis ρ i) ν
  map_one' := by apply DFunLike.ext; intro z; rfl
  map_mul' _ _ := by apply DFunLike.ext; intro z; rfl

set_option maxHeartbeats 260000 in
noncomputable def readPair (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (j : ℕ) : NeighbourClass.Char d × NeighbourClass.Char Q →* ℂ where
  toFun z := z.1 (Additive.ofMul (u j)) * z.2 (Additive.ofMul (v j))
  map_one' := by change (1 : ℂ) * 1 = 1; simp
  map_mul' x y := by
    exact mul_mul_mul_comm _ _ _ _

variable [Fintype ι]

set_option maxHeartbeats 260000 in
theorem trivial_on_powers (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (m : ι → ℕ)
    (ν : NeighbourClass.Char Q) (hν : ∀ i, orderOf (localChar ρ i ν) ∣ m i)
    (x : ∀ i, G i) : ν (Additive.ofMul (ρ (fun i => (x i)^m i))) = 1 := by
  let g : (ZMod Q)ˣ →* ℂ := ν.toMonoidHom
  change g (ρ (fun i => (x i)^m i)) = 1
  rw [← Finset.univ_prod_mulSingle (fun i => (x i)^m i), map_prod, map_prod]
  apply Finset.prod_eq_one
  intro i _
  change g (axis ρ i ((x i)^m i)) = 1
  rw [map_pow, map_pow]
  have hh := DFunLike.congr_fun (orderOf_dvd_iff_pow_eq_one.mp (hν i)) (Additive.ofMul (x i))
  rw [AddChar.pow_apply, AddChar.one_apply] at hh
  exact hh

set_option maxHeartbeats 260000 in
private theorem find_orders {P : Type} [CommGroup P] [Fintype P]
    {C : ι → Type} [∀ i, CommGroup (C i)] [∀ i, Finite (C i)]
    (π : ∀ i, P →* C i) (B : Finset ℕ) (f : ℕ → P →* ℂ)
    (hf : ∀ i ∈ B, ∀ z, ‖f i z‖ = 1) (e : ℝ) (he : 0 ≤ e)
    (N W : ℕ) (hN : (∏ i, Nat.card (C i)) ≤ 2 ^ N)
    (hW : ∀ z, err B f z ≤ (N : ℝ)^2 * e → (∏ i, orderOf (π i z)) ≤ W) :
    ∃ m : ι → ℕ, (∀ i, 0 < m i) ∧ (∏ i, m i) ≤ W^2 ∧
      ∀ z, err B f z ≤ e → ∀ i, orderOf (π i z) ∣ m i := by
  let S := Finset.univ.filter fun z => err B f z ≤ e
  let m := fun i => S.lcm fun z => orderOf (π i z)
  have hm (i : ι) : 0 < m i :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ _ => (orderOf_pos _).ne')
  have hbound : (∏ i, m i) ≤ W^2 :=
    capacity_le Finset.univ π B f hf S he (fun _ hz => (Finset.mem_filter.mp hz).2)
      N W hN hW
  refine ⟨m, hm, hbound, ?_⟩
  intro z hz i
  exact Finset.dvd_lcm (f := fun z => orderOf (π i z)) (show z ∈ S from
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)

variable [∀ i, Fintype (G i)] [∀ i, IsCyclic (G i)]

set_option maxHeartbeats 260000 in
theorem prescribe (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (e : ℝ) (he : 0 ≤ e) (N W E : ℕ)
    (hN : (∏ i, Nat.card (AddChar (Additive (G i)) ℂ)) ≤ 2 ^ N)
    (hsmall : ∀ (ψ : NeighbourClass.Char d) (ν : NeighbourClass.Char Q),
      (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j))‖ ^ 2)
        ≤ (N : ℝ)^2 * e → (∏ i, orderOf (localChar ρ i ν)) ≤ W) :
    ∃ m : ι → ℕ, (∀ i, 0 < m i) ∧ (∏ i, m i) ≤ W^2 ∧
      NeighbourClass.pure B u v (localImage ρ m) e ∧
      (powerImage (localImage ρ m) E).index ≤ W^2 * Nat.card {z : (ZMod Q)ˣ // z ^ E = 1} := by
  let f := readPair u v
  let π := fun i => (localChar ρ i).comp (MonoidHom.snd (NeighbourClass.Char d) (NeighbourClass.Char Q))
  have hf : ∀ j ∈ B, ∀ z, ‖f j z‖ = 1 := by
    intro j _ z
    change ‖z.1 (Additive.ofMul (u j)) * z.2 (Additive.ofMul (v j))‖ = 1
    rw [norm_mul, z.1.norm_apply, z.2.norm_apply, one_mul]
  obtain ⟨m, hm, hbound, hdiv⟩ :=
    find_orders (C := fun i => AddChar (Additive (G i)) ℂ)
      (P := NeighbourClass.Char d × NeighbourClass.Char Q) π B f hf e he N W hN
        (by
          intro z hz
          simp only [π, MonoidHom.comp_apply]
          exact hsmall z.1 z.2 hz)
  refine ⟨m, hm, hbound, ?_, ?_⟩
  · intro ψ ν hψ z hz
    obtain ⟨x, rfl⟩ := (mem_localImage_iff ρ m z).mp hz
    have hh := hdiv (ψ, ν) hψ
    simp only [π, MonoidHom.comp_apply] at hh
    exact trivial_on_powers ρ m ν hh x
  · exact (index_powerImage_le (localImage ρ m) E).trans (Nat.mul_le_mul_right _
      ((index_le ρ m hm).trans hbound))

end RigidTwo.LocalPrescription
end

/- Upstream section MasterCrt. -/
section
open scoped BigOperators Classical
namespace RigidTwo.MasterCrt

open LocalPrescription

abbrev modulus (S : Finset ℕ) := ∏ p ∈ S, p
abbrev Factors (S : Finset ℕ) := ∀ p : ↥S, (ZMod p.val)ˣ
abbrev Primes (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p
variable {S : Finset ℕ}

private noncomputable def ringSplit (h : Primes S) :
    ZMod (modulus S) ≃+* ∀ p : ↥S, ZMod p.val := by
  let f := fun p : ↥S => p.val
  have he : modulus S = ∏ p : ↥S, f p := (Finset.prod_attach S id).symm
  have hc : Pairwise fun i j => (f i).Coprime (f j) := by
    intro i j hij
    exact (Nat.coprime_primes (h _ i.property) (h _ j.property)).mpr
      (fun heq => hij (Subtype.ext heq))
  exact (ZMod.ringEquivCongr he).trans (ZMod.prodEquivPi f hc)

noncomputable def split (h : Primes S) :
    (ZMod (modulus S))ˣ ≃* Factors S :=
  (Units.mapEquiv (ringSplit h).toMulEquiv).trans MulEquiv.piUnits

theorem split_nat (h : Primes S) (x : (ZMod (modulus S))ˣ) (n : ℕ)
    (hx : (x : ZMod (modulus S)) = n) (p : ↥S) :
    (split h x p : ZMod p.val) = n := by
  change ringSplit h (x : ZMod (modulus S)) p = _
  rw [hx, map_natCast]
  rfl

noncomputable def includeAt (h : Primes S) (p : ℕ) :
    (ZMod p)ˣ →* (ZMod (modulus S))ˣ :=
  if hp : p ∈ S then axis (split h).symm ⟨p, hp⟩ else 1

theorem same (h : Primes S) (p : ↥S) (x : (ZMod p.val)ˣ) :
    split h (includeAt h p.val x) p = x := by
  simp [includeAt, p.property, axis]

theorem other (h : Primes S) (p : ℕ) (x : (ZMod p)ˣ) (q : ↥S)
    (hne : q.val ≠ p) :
    split h (includeAt h p x) q = 1 := by
  by_cases hp : p ∈ S
  · have hh : q ≠ (⟨p, hp⟩ : ↥S) := fun he => hne (congrArg Subtype.val he)
    simp [includeAt, hp, axis, hh]
  · simp [includeAt, hp]

end RigidTwo.MasterCrt
end
