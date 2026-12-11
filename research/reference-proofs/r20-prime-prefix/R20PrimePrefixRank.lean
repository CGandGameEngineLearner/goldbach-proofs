import Mathlib
import Conjectures.Goldbach.CentralGoldbachDyadic
import Conjectures.Goldbach.R20RingAffineAllOddPrimes

/-!
# Integral relations between odd primes in a finite prefix

`R20Prefix.frozen_rank_iff_descent` reduces the rank task, at its original lower
endpoint, to strict descent at every odd prime from 7 on. `R20Global.eventual_frozen_rank`
proves the same rank formula on a tail. `R20Global.eventual_neutral_iff` recovers
the entire integral lattice there. The analytic part counts smaller prime witnesses.
-/

section

/- The relation lattice of odd primes in a finite prefix. The two conservation
laws are total coefficient and the coefficient-weighted sum of the primes. -/

open scoped BigOperators Classical
noncomputable section

namespace R20Prefix

abbrev Vector := ℕ → ℤ

def unitVector (i : ℕ) : Vector := Pi.single i 1

def row (a b c d : ℕ) : Vector :=
  unitVector a + unitVector b - unitVector c - unitVector d

def rows (S : Finset ℕ) : Set Vector :=
  {v | ∃ a b c d, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ a + b = c + d ∧ v = row a b c d}

def lattice (S : Finset ℕ) : Submodule ℤ Vector := Submodule.span ℤ (rows S)

def primesTo (m : ℕ) : Finset ℕ :=
  (Finset.Icc 3 m).filter fun p => p.Prime ∧ Odd p

def other (S : Finset ℕ) : Finset ℕ := (S.erase 3).erase 5

def moment (S : Finset ℕ) (w : ℕ → ℤ) : Vector →ₗ[ℤ] ℤ :=
  ∑ i ∈ S, w i • LinearMap.proj (R := ℤ) (φ := fun _ : ℕ => ℤ) i

@[simp] theorem moment_unit (S : Finset ℕ) (w : ℕ → ℤ) {i : ℕ} (hi : i ∈ S) :
    moment S w (unitVector i) = w i := by
  classical
  simp [moment, unitVector, LinearMap.sum_apply, Pi.single_apply, mul_ite, hi, eq_comm]

theorem conservation {S : Finset ℕ} {v : Vector} (hv : v ∈ lattice S) :
    (∀ i, i ∉ S → v i = 0) ∧ moment S (fun _ => 1) v = 0 ∧ moment S (↑·) v = 0 := by
  refine Submodule.span_induction (p := fun z _ =>
    (∀ i, i ∉ S → z i = 0) ∧ moment S (fun _ => 1) z = 0 ∧ moment S (↑·) z = 0)
    ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨a,b,c,d,ha,hb,hc,hd,hs,rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hne {x} (hx : x ∈ S) : i ≠ x := fun e => hi (e ▸ hx)
      simp [row, unitVector, hne ha, hne hb, hne hc, hne hd]
    · simp [row, ha, hb, hc, hd]
    · simp only [row, map_sub, map_add, moment_unit _ _ ha, moment_unit _ _ hb,
        moment_unit _ _ hc, moment_unit _ _ hd]
      exact_mod_cast (show (a : ℤ) + b - c - d = 0 by omega)
  · simp
  · rintro x y _ _ ⟨hx, hx₀, hx₁⟩ ⟨hy, hy₀, hy₁⟩
    exact ⟨fun i hi => by simp [hx i hi, hy i hi], by simp [hx₀, hy₀], by simp [hx₁, hy₁]⟩
  · rintro c x _ ⟨hx, hx₀, hx₁⟩
    exact ⟨fun i hi => by simp [hx i hi], by rw [map_smul, hx₀, smul_zero], by rw [map_smul, hx₁, smul_zero]⟩

def restrictOther (S : Finset ℕ) : lattice S →ₗ[ℤ] (other S → ℤ) where
  toFun v i := v.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem zero_of_two_moments {S : Finset ℕ} (h3 : 3 ∈ S) (h5 : 5 ∈ S)
    (v : Vector) (hz : ∀ {i}, i ≠ 3 → i ≠ 5 → v i = 0)
    (h₀ : moment S (fun _ => 1) v = 0) (h₁ : moment S (↑·) v = 0) : v = 0 := by
  have he : v = (v 3) • unitVector 3 + (v 5) • unitVector 5 := by
    ext i
    by_cases h : i = 3
    · subst i; simp [unitVector]
    by_cases j : i = 5
    · subst i; simp [unitVector]
    simp [hz h j, unitVector, h, j]
  rw [he] at h₀ h₁
  simp only [map_add, map_smul, moment_unit _ _ h3, moment_unit _ _ h5] at h₀ h₁
  simp only [zsmul_eq_mul, mul_one, Nat.cast_ofNat] at h₀ h₁
  norm_cast at h₀ h₁
  have h₃ : v 3 = 0 := by linarith only [h₀,h₁]
  have h₅ : v 5 = 0 := by linarith only [h₀,h₁]
  simpa [h₃,h₅] using he

theorem restrict_injective {S : Finset ℕ} (h3 : 3 ∈ S) (h5 : 5 ∈ S) :
    Function.Injective (restrictOther S) := by
  apply (LinearMap.ker_eq_bot.mp ?_)
  apply LinearMap.ker_eq_bot'.2
  intro v hzero
  have hv := conservation v.property
  have hz {i : ℕ} (hi : i ≠ 3) (hj : i ≠ 5) : (v : Vector) i = 0 := by
    by_cases his : i ∈ S
    · have hm : i ∈ other S := by simp [other, hi, hj, his]
      exact congrFun hzero ⟨i,hm⟩
    · exact hv.1 _ his
  exact Subtype.ext (zero_of_two_moments h3 h5 v.val hz hv.2.1 hv.2.2)

theorem other_card {S : Finset ℕ} (h3 : 3 ∈ S) (h5 : 5 ∈ S) :
    (other S).card = S.card - 2 := by
  have h₅ : 5 ∈ S.erase 3 := by simp [h5]
  simp [other, Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h₅, Nat.sub_sub]

theorem rank_le {S : Finset ℕ} (h3 : 3 ∈ S) (h5 : 5 ∈ S) :
    Module.rank ℤ (lattice S) ≤ ((S.card - 2 : ℕ) : Cardinal) := by
  have h := (restrictOther S).rank_le_of_injective (restrict_injective h3 h5)
  simpa [rank_pi, other_card h3 h5] using h

/-- The deviation of one generator from the affine interpolation through 3 and 5. -/
def affineRow (p : ℕ) : Vector :=
  unitVector p - (unitVector 3 + ((p - 3) / 2) • (unitVector 5 - unitVector 3))

theorem affine_at_other {S : Finset ℕ} (i j : other S) :
    affineRow i.val j.val = (Pi.single i (1 : ℤ) : other S → ℤ) j := by
  have h3 : j.val ≠ 3 := (Finset.mem_erase.mp (Finset.mem_erase.mp j.property).2).1
  have h5 : j.val ≠ 5 := (Finset.mem_erase.mp j.property).1
  by_cases hij : i = j
  · subst j
    simp [affineRow, unitVector, h3, h5]
  · have hval : j.val ≠ i.val := fun e => hij (Subtype.ext e.symm)
    simp [affineRow, unitVector, h3, h5, hval, Pi.single_eq_of_ne (Ne.symm hij)]

theorem restrict_surjective_of_affine {S : Finset ℕ}
    (h : ∀ p ∈ other S, affineRow p ∈ lattice S) : Function.Surjective (restrictOther S) := by
  intro f
  let v (i : other S) : lattice S := ⟨affineRow i.val, h _ i.property⟩
  refine ⟨∑ i, f i • v i, ?_⟩
  ext j
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  change ∑ i, f i • affineRow i.val j.val = f j
  simp [affine_at_other, Pi.single_apply, mul_ite]

theorem rank_eq_of_affine {S : Finset ℕ} (h3 : 3 ∈ S) (h5 : 5 ∈ S)
    (h : ∀ p ∈ other S, affineRow p ∈ lattice S) :
    Module.rank ℤ (lattice S) = ((S.card - 2 : ℕ) : Cardinal) := by
  have honto := restrict_surjective_of_affine h
  have he := LinearEquiv.ofBijective (restrictOther S) ⟨restrict_injective h3 h5, honto⟩
  simpa [rank_pi, other_card h3 h5] using he.rank_eq

/-- Over the integers the relation lattice contains every vector on the prefix
with zero mass and first moment, once the elementary affine relations are present. -/
theorem mem_lattice_iff {S : Finset ℕ} (h3 : 3 ∈ S) (h5 : 5 ∈ S)
    (h : ∀ p ∈ other S, affineRow p ∈ lattice S) (v : Vector) :
    v ∈ lattice S ↔ (∀ i, i ∉ S → v i = 0) ∧
      moment S (fun _ => 1) v = 0 ∧ moment S (↑·) v = 0 := by
  refine ⟨conservation, ?_⟩
  rintro ⟨hs,h₀,h₁⟩
  obtain ⟨w,hw⟩ := restrict_surjective_of_affine h (fun i : other S => v i.val)
  obtain ⟨hs',h₀',h₁'⟩ := conservation w.property
  have hz : ∀ {i}, i ≠ 3 → i ≠ 5 → (v - w.val) i = 0 := by
    intro i hi hj
    by_cases his : i ∈ S
    · have hm : i ∈ other S := by simp [other, hi, hj, his]
      exact sub_eq_zero.mpr (congrFun hw ⟨i,hm⟩).symm
    · simp [hs i his, hs' i his]
  have he := zero_of_two_moments h3 h5 (v - w.val) hz
    (by rw [map_sub, h₀, h₀', sub_self]) (by rw [map_sub, h₁, h₁', sub_self])
  exact sub_eq_zero.mp he ▸ w.property

end R20Prefix

end

end

section

/- A global binary relation is a finite integer linear combination of rows.
The directed union of the finite relation lattices therefore contains exactly
the global relations.  Interpolating the unit vectors in the quotient gives
simultaneous finite certificates for every prime in any prescribed prefix. -/

open scoped Classical
open R20Prefix

noncomputable section
namespace R20Global

/-- The statement of the project's verified all-odd-primes interpolation theorem. -/
def GlobalInterpolation : Prop :=
  ∀ (A : Type) [AddCommGroup A] (g : ℕ → A),
    (∀ p q r s : ℕ, p.Prime → Odd p → q.Prime → Odd q →
      r.Prime → Odd r → s.Prime → Odd s → p + q = r + s →
      g p + g q = g r + g s) →
    ∀ p : ℕ, p.Prime → Odd p →
      g p = g 3 + ((p - 3) / 2 : ℕ) • (g 5 - g 3)

private theorem prime_mem_iff {p m : ℕ} :
    p ∈ primesTo m ↔ p.Prime ∧ Odd p ∧ p ≤ m := by
  constructor
  · intro h
    obtain ⟨hr, hp, ho⟩ := Finset.mem_filter.mp h
    exact ⟨hp, ho, (Finset.mem_Icc.mp hr).2⟩
  · rintro ⟨hp, ho, hle⟩
    have h2 := hp.two_le
    obtain ⟨k, hk⟩ := ho
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hp, ⟨k, hk⟩⟩

private theorem prime_lattice_mono : Monotone (fun m => lattice (primesTo m)) := by
  intro m n hmn
  apply Submodule.span_mono
  rintro v ⟨a, b, c, d, ha, hb, hc, hd, hsum, hv⟩
  have up {i : ℕ} (hi : i ∈ primesTo m) : i ∈ primesTo n := by
    obtain ⟨hp, ho, h⟩ := prime_mem_iff.mp hi
    exact prime_mem_iff.mpr ⟨hp, ho, h.trans hmn⟩
  exact ⟨a, b, c, d, up ha, up hb, up hc, up hd, hsum, hv⟩

private def allRelations : Submodule ℤ Vector := ⨆ m : ℕ, lattice (primesTo m)

/-- All binary odd-prime relations, with no bound on the four primes. -/
def globalRows : Set Vector :=
  {v | ∃ a b c d : ℕ, (a.Prime ∧ Odd a) ∧ (b.Prime ∧ Odd b) ∧
    (c.Prime ∧ Odd c) ∧ (d.Prime ∧ Odd d) ∧ a + b = c + d ∧ v = row a b c d}

private theorem full_row_mem {a b c d : ℕ}
    (ha : a.Prime ∧ Odd a) (hb : b.Prime ∧ Odd b)
    (hc : c.Prime ∧ Odd c) (hd : d.Prime ∧ Odd d) (hs : a + b = c + d) :
    row a b c d ∈ allRelations := by
  let n := a + b + c + d
  apply (le_iSup (fun m : ℕ => lattice (primesTo m)) n)
  apply Submodule.subset_span
  exact ⟨a, b, c, d, prime_mem_iff.mpr ⟨ha.1, ha.2, by dsimp [n]; omega⟩,
    prime_mem_iff.mpr ⟨hb.1, hb.2, by dsimp [n]; omega⟩,
    prime_mem_iff.mpr ⟨hc.1, hc.2, by dsimp [n]; omega⟩,
    prime_mem_iff.mpr ⟨hd.1, hd.2, by dsimp [n]; omega⟩, hs, rfl⟩

/-- Membership in the unrestricted integer span is witnessed in a finite prefix. -/
theorem mem_global_iff {v : Vector} :
    v ∈ Submodule.span ℤ globalRows ↔ ∃ m : ℕ, v ∈ lattice (primesTo m) := by
  have eq : Submodule.span ℤ globalRows = allRelations := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro w ⟨a, b, c, d, ha, hb, hc, hd, hs, rfl⟩
      exact full_row_mem ha hb hc hd hs
    · apply iSup_le
      intro m
      apply Submodule.span_mono
      rintro w ⟨a, b, c, d, ha, hb, hc, hd, hs, hw⟩
      have oddPrime {x : ℕ} (hx : x ∈ primesTo m) : x.Prime ∧ Odd x :=
        (Finset.mem_filter.mp hx).2
      exact ⟨a, b, c, d, oddPrime ha, oddPrime hb, oddPrime hc, oddPrime hd, hs, hw⟩
  rw [eq]
  exact Submodule.mem_iSup_of_directed _ prime_lattice_mono.directed_le

private theorem affine_mem_all (hglobal : GlobalInterpolation) {p : ℕ}
    (hp : p.Prime) (ho : Odd p) : affineRow p ∈ allRelations := by
  let π := allRelations.mkQ
  let g := fun x : ℕ => π (unitVector x)
  have hrel (a b c d : ℕ) (ha : a.Prime) (oa : Odd a)
      (hb : b.Prime) (ob : Odd b) (hc : c.Prime) (oc : Odd c)
      (hd : d.Prime) (od : Odd d) (hs : a + b = c + d) :
      g a + g b = g c + g d := by
    have hmem := full_row_mem ⟨ha, oa⟩ ⟨hb, ob⟩ ⟨hc, oc⟩ ⟨hd, od⟩ hs
    have hz : π (row a b c d) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hmem
    simpa only [g, row, map_sub, map_add, sub_sub, sub_eq_zero] using hz
  have he := hglobal _ g hrel p hp ho
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change π (affineRow p) = 0
  simpa only [g, affineRow, map_sub, map_add, map_nsmul, sub_eq_zero] using he

/-- Every fixed prefix has a common finite cutoff for all its affine relations. -/
theorem prefix_captured (hglobal : GlobalInterpolation) (B : ℕ) :
    ∃ M ≥ B, ∀ m ≥ M, ∀ p ∈ primesTo B, affineRow p ∈ lattice (primesTo m) := by
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      ∀ p ∈ primesTo B, affineRow p ∈ lattice (primesTo m) := by
    apply (Filter.eventually_all_finset (primesTo B)).mpr
    intro p hp
    obtain ⟨hprime, hodd, _⟩ := prime_mem_iff.mp hp
    obtain ⟨k, hk⟩ :=
      (Submodule.mem_iSup_of_directed _ prime_lattice_mono.directed_le).mp
        (affine_mem_all hglobal hprime hodd)
    exact Filter.eventually_atTop.mpr ⟨k, fun m hm => prime_lattice_mono hm hk⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max B M, le_max_left _ _, fun m hm => hM m ((le_max_right ..).trans hm)⟩

/-- The integer span of all affine deviations in one prefix has a single
certificate cutoff, valid at every larger cutoff. -/
theorem prefix_span_captured (hglobal : GlobalInterpolation) (B : ℕ) :
    ∃ M ≥ B, ∀ m ≥ M,
      Submodule.span ℤ {v : Vector | ∃ p ∈ primesTo B, v = affineRow p} ≤
        lattice (primesTo m) := by
  obtain ⟨M, hMB, h⟩ := prefix_captured hglobal B
  refine ⟨M, hMB, fun m hm => Submodule.span_le.mpr ?_⟩
  rintro v ⟨p, hp, rfl⟩
  exact h m hm p hp

/-- The affine correction respects every binary odd-prime sum. -/
theorem affine_decomposition {p a b c m : ℕ}
    (hp : p ∈ primesTo m) (ha : a ∈ primesTo m)
    (hb : b ∈ primesTo m) (hc : c ∈ primesTo m)
    (hs : p + a = b + c) :
    affineRow p = row p a b c - affineRow a + affineRow b + affineRow c := by
  have bounds {x n : ℕ} (hx : x ∈ primesTo n) : 3 ≤ x ∧ Odd x :=
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1, (prime_mem_iff.mp hx).2.1⟩
  obtain ⟨hp3, ⟨i, hi⟩⟩ := bounds hp
  obtain ⟨ha3, ⟨j, hj⟩⟩ := bounds ha
  obtain ⟨hb3, ⟨k, hk⟩⟩ := bounds hb
  obtain ⟨hc3, ⟨l, hl⟩⟩ := bounds hc
  have hcoef : (p - 3)/2 + (a - 3)/2 = (b - 3)/2 + (c - 3)/2 := by omega
  have hsm := congrArg (fun n : ℕ => n • (unitVector 5 - unitVector 3)) hcoef
  simp only [add_nsmul] at hsm
  have hsolve := eq_sub_of_add_eq hsm
  simp only [affineRow, row]
  rw [hsolve]
  abel

/-- A certified base and strict descent above it suffice in a fixed interval. -/
theorem affine_of_base_and_descent (B m : ℕ)
    (hbase : ∀ p ∈ primesTo m, p ≤ B → affineRow p ∈ lattice (primesTo m))
    (hstep : ∀ p ∈ primesTo m, B < p →
      ∃ a b c : ℕ, a ∈ primesTo (p-1) ∧ b ∈ primesTo (p-1) ∧ c ∈ primesTo (p-1) ∧
        p + a = b + c) :
    ∀ p ∈ primesTo m, affineRow p ∈ lattice (primesTo m) := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp
    have hpm := (prime_mem_iff.mp hp).2.2
    by_cases hsmall : p ≤ B
    · exact hbase p hp hsmall
    obtain ⟨a, b, c, ha, hb, hc, hs⟩ := hstep p hp (by omega)
    have earlier {x : ℕ} (hx : x ∈ primesTo (p-1)) :
        x ∈ primesTo m ∧ affineRow x ∈ lattice (primesTo m) := by
      obtain ⟨hxprime, hxodd, hxle⟩ := prime_mem_iff.mp hx
      have hlt : x < p := by omega
      have hxm := prime_mem_iff.mpr ⟨hxprime, hxodd, hlt.le.trans hpm⟩
      exact ⟨hxm, ih x hlt hxm⟩
    obtain ⟨ham, harel⟩ := earlier ha
    obtain ⟨hbm, hbrel⟩ := earlier hb
    obtain ⟨hcm, hcrel⟩ := earlier hc
    have hr : row p a b c ∈ lattice (primesTo m) :=
      Submodule.subset_span ⟨p, a, b, c, hp, ham, hbm, hcm, hs, rfl⟩
    rw [affine_decomposition hp ham hbm hcm hs]
    exact (lattice _).add_mem ((lattice _).add_mem ((lattice _).sub_mem hr harel) hbrel) hcrel

/-- Earlier three-prime relations propagate the finitely certified prefix. -/
theorem eventual_all_affine (hglobal : GlobalInterpolation)
    (hearlier : ∃ P : ℕ, ∀ p ≥ P, p.Prime → Odd p →
      ∃ a b c : ℕ, a ∈ primesTo (p-1) ∧ b ∈ primesTo (p-1) ∧ c ∈ primesTo (p-1) ∧
        p + a = b + c) :
    ∃ M ≥ 5, ∀ m ≥ M, ∀ p ∈ primesTo m, affineRow p ∈ lattice (primesTo m) := by
  obtain ⟨P, hP⟩ := hearlier
  obtain ⟨M, hM, hcap⟩ := prefix_captured hglobal (max P 5)
  refine ⟨M, (le_max_right ..).trans hM, ?_⟩
  intro m hm
  apply affine_of_base_and_descent (max P 5) m
  · intro p hp hsmall
    obtain ⟨hprime, hodd, _⟩ := prime_mem_iff.mp hp
    exact hcap m hm p (prime_mem_iff.mpr ⟨hprime, hodd, hsmall⟩)
  · intro p hp hlarge
    obtain ⟨hprime, hodd, _⟩ := prime_mem_iff.mp hp
    exact hP p ((le_max_left P 5).trans hlarge.le) hprime hodd

/-- At every cutoff in the affine-membership tail, restriction to coordinates
other than 3 and 5 gives the full rank claimed for that cutoff. -/
theorem eventual_rank_of_membership
    (h : ∃ M ≥ 5, ∀ m ≥ M, ∀ p ∈ primesTo m, affineRow p ∈ lattice (primesTo m)) :
    ∃ M ≥ 5, ∀ m ≥ M, Module.rank ℤ (lattice (primesTo m)) =
      (((primesTo m).card - 2 : ℕ) : Cardinal) := by
  obtain ⟨M, hM, hmem⟩ := h
  refine ⟨M, hM, ?_⟩
  intro m hm
  have h3 : 3 ∈ primesTo m := prime_mem_iff.mpr ⟨by decide, by decide, by omega⟩
  have h5 : 5 ∈ primesTo m := prime_mem_iff.mpr ⟨by decide, by decide, hM.trans hm⟩
  apply rank_eq_of_affine h3 h5
  intro p hp
  exact hmem m hm p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2

end R20Global

end

end

section

open scoped Classical BigOperators
noncomputable section

namespace R20Prefix

def Descends (p : ℕ) : Prop :=
  ∃ a b c, a ∈ primesTo (p - 1) ∧ b ∈ primesTo (p - 1) ∧
    c ∈ primesTo (p - 1) ∧ p + a = b + c

private theorem mem_primes {p m : ℕ} :
    p ∈ primesTo m ↔ 3 ≤ p ∧ p ≤ m ∧ p.Prime ∧ Odd p := by
  simp [primesTo, and_assoc]

theorem lattice_mono {S T : Finset ℕ} (h : S ⊆ T) : lattice S ≤ lattice T :=
  Submodule.span_mono (by
    rintro _ ⟨a,b,c,d,ha,hb,hc,hd,e,rfl⟩
    exact ⟨a,b,c,d,h ha,h hb,h hc,h hd,e,rfl⟩)

private theorem end_mem {p x : ℕ} (hx : x ∈ primesTo p) (hxp : x ≠ p) :
    x ∈ primesTo (p - 1) := by
  obtain ⟨h₃,hx',hq,ho⟩ := mem_primes.mp hx
  exact mem_primes.mpr ⟨h₃, by omega,hq,ho⟩

private theorem repeated_row {p t b c : ℕ} (ht : t ∈ primesTo p) (hb : b ∈ primesTo p)
    (hc : c ∈ primesTo p) (hs : p + t = b + c) (hn : ¬ Descends p) :
    row p t b c = 0 := by
  by_cases h : b = p
  · subst b
    have e : t = c := by omega
    subst c
    unfold row
    abel
  by_cases j : c = p
  · subst c
    have e : t = b := by omega
    subst b
    unfold row
    abel
  have hb' := (mem_primes.mp hb).2.1
  have hc' := (mem_primes.mp hc).2.1
  exact (hn ⟨t,b,c,end_mem ht (by omega),end_mem hb h,end_mem hc j,hs⟩).elim

theorem step_eq_of_no_descent {p : ℕ} (hn : ¬ Descends p) :
    lattice (primesTo p) = lattice (primesTo (p-1)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,b,c,d,ha,hb,hc,hd,hs,rfl⟩
    by_cases h₁ : a = p
    · subst a
      rw [repeated_row hb hc hd hs hn]
      exact Submodule.zero_mem _
    by_cases h₂ : b = p
    · subst b
      have he := repeated_row ha hc hd (by omega) hn
      have hz : row a p c d = 0 := by simpa [row, add_comm] using he
      rw [hz]
      exact Submodule.zero_mem _
    by_cases h₃ : c = p
    · subst c
      have he := repeated_row hd ha hb (by omega) hn
      have hz : row a b p d = -(row p d a b) := by unfold row; abel
      rw [hz, he, neg_zero]
      exact Submodule.zero_mem _
    by_cases h₄ : d = p
    · subst d
      have he := repeated_row hc ha hb (by omega) hn
      have hz : row a b c p = -(row p c a b) := by unfold row; abel
      rw [hz, he, neg_zero]
      exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨a,b,c,d,end_mem ha h₁,end_mem hb h₂,
      end_mem hc h₃,end_mem hd h₄,hs,rfl⟩
  · apply lattice_mono
    intro x hx
    obtain ⟨h₃,hx',hq,ho⟩ := mem_primes.mp hx
    exact mem_primes.mpr ⟨h₃,by omega,hq,ho⟩

private theorem three_mem {m : ℕ} (h : 3 ≤ m) : 3 ∈ primesTo m :=
  mem_primes.mpr ⟨by decide,h,by decide,by decide⟩

private theorem five_mem {m : ℕ} (h : 5 ≤ m) : 5 ∈ primesTo m :=
  mem_primes.mpr ⟨by decide,h,by decide,by decide⟩

theorem descent_of_rank {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (h : Module.rank ℤ (lattice (primesTo p)) = (((primesTo p).card - 2 : ℕ) : Cardinal)) :
    Descends p := by
  by_contra hn
  have hold := rank_le (three_mem (by omega : 3 ≤ p-1)) (five_mem (by omega : 5 ≤ p-1))
  rw [← step_eq_of_no_descent hn, h] at hold
  have hcard : (primesTo p).card - 2 ≤ (primesTo (p-1)).card - 2 := by exact_mod_cast hold
  have hnew : p ∈ primesTo p := mem_primes.mpr ⟨by omega,le_rfl,hp,hp.odd_of_ne_two (by omega)⟩
  have he : primesTo (p-1) = (primesTo p).erase p := by
    ext i
    constructor
    · intro hi
      obtain ⟨h₃,hle,hq,ho⟩ := mem_primes.mp hi
      exact Finset.mem_erase.mpr ⟨by omega,mem_primes.mpr ⟨h₃,by omega,hq,ho⟩⟩
    · intro hi
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
      exact end_mem hm hne
  have ht : 2 ≤ (primesTo (p-1)).card := by
    have hsub : ({3,5} : Finset ℕ) ⊆ primesTo (p-1) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact three_mem (by omega)
      · exact five_mem (by omega)
    simpa using Finset.card_le_card hsub
  rw [he, Finset.card_erase_of_mem hnew] at hcard ht
  omega

theorem affine_of_descent {m : ℕ}
    (hs : ∀ p ∈ primesTo m, 7 ≤ p → Descends p) :
    ∀ p ∈ primesTo m, affineRow p ∈ lattice (primesTo m) := by
  apply R20Global.affine_of_base_and_descent 6 m
  · intro p hp low
    obtain ⟨hp3,_,_,⟨j,hj⟩⟩ := mem_primes.mp hp
    have h : p = 3 ∨ p = 5 := by omega
    rcases h with rfl | rfl <;> simp [affineRow]
  · exact hs

def RankAt (m : ℕ) : Prop :=
  Module.rank ℤ (lattice (primesTo m)) = (((primesTo m).card - 2 : ℕ) : Cardinal)

/-- This finite equivalence translates a certificate of smaller-prime decompositions
into rank equalities for every truncation up to the same maximum. -/
theorem through_iff (M : ℕ) :
    (∀ m, 5 ≤ m → m ≤ M → RankAt m) ↔
      ∀ p, p.Prime → 7 ≤ p → p ≤ M → Descends p := by
  constructor
  · intro h p hp hp7 hpM
    exact descent_of_rank hp hp7 (h p (by omega) hpM)
  · intro h m hm hmM
    have hA := affine_of_descent (m := m) (fun p hp hp7 =>
      h p (mem_primes.mp hp).2.2.1 hp7 ((mem_primes.mp hp).2.1.trans hmM))
    exact rank_eq_of_affine (three_mem (by omega)) (five_mem hm)
      (fun p hp => hA p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))

def AllDescent : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → Descends p

/-- The left side is the frozen finite-truncation rank assertion, copied verbatim. -/
theorem frozen_rank_iff_descent : (by
    classical
    exact ∀ (m : ℕ), 5 ≤ m →
      Module.rank ℤ
        (Submodule.span ℤ
          {v : ℕ → ℤ | ∃ p q p' q' : ℕ,
            p ∈ (Finset.Icc 3 m).filter (fun r => r.Prime ∧ Odd r) ∧
            q ∈ (Finset.Icc 3 m).filter (fun r => r.Prime ∧ Odd r) ∧
            p' ∈ (Finset.Icc 3 m).filter (fun r => r.Prime ∧ Odd r) ∧
            q' ∈ (Finset.Icc 3 m).filter (fun r => r.Prime ∧ Odd r) ∧
            p + q = p' + q' ∧
            v = Pi.single p 1 + Pi.single q 1 - Pi.single p' 1 - Pi.single q' 1}) =
        (((Finset.Icc 3 m).filter (fun r => r.Prime ∧ Odd r)).card - 2 : ℕ)) ↔ AllDescent := by
  change (∀ m : ℕ, 5 ≤ m → Module.rank ℤ (lattice (primesTo m)) =
    (((primesTo m).card - 2 : ℕ) : Cardinal)) ↔ _
  constructor
  · intro h p hp hp7
    exact descent_of_rank hp hp7 (h p (by omega))
  · intro h m hm
    exact ((through_iff m).mpr (fun p hp hp7 _ => h p hp hp7)) m hm le_rfl

/-- The anchor-three desk assertion supplies a specific downward relation at every prime. -/
theorem descent_of_anchor (h : (by
    classical
    exact ∀ p : ℕ, Prime p → Odd p → 7 ≤ p →
      ∃ q r : ℕ, Prime q ∧ Prime r ∧ 3 < q ∧ 3 < r ∧ q + r = p + 3 ∧ q < p ∧ r < p)) : AllDescent := by
  intro p hp hp7
  obtain ⟨q,r,hq,hr,hq3,hr3,hs,hqp,hrp⟩ :=
    h p (Nat.prime_iff.mp hp) (hp.odd_of_ne_two (by omega)) hp7
  have hq' := Nat.prime_iff.mpr hq
  have hr' := Nat.prime_iff.mpr hr
  refine ⟨3,q,r,three_mem (by omega),?_,?_,hs.symm⟩
  · exact mem_primes.mpr ⟨by omega,by omega,hq',hq'.odd_of_ne_two (by omega)⟩
  · exact mem_primes.mpr ⟨by omega,by omega,hr',hr'.odd_of_ne_two (by omega)⟩

end R20Prefix

end

end

section

/- At each cutoff on the affine-membership tail, the complete integral
relation lattice equals the integral span of the affine deviations. -/

open R20Prefix
open scoped Classical

noncomputable section
namespace R20Global

def affineLattice (m : ℕ) : Submodule ℤ Vector :=
  Submodule.span ℤ {v : Vector | ∃ p ∈ primesTo m, v = affineRow p}

theorem lattice_le_affineLattice (m : ℕ) : lattice (primesTo m) ≤ affineLattice m := by
  apply Submodule.span_le.mpr
  rintro v ⟨p, a, b, c, hp, ha, hb, hc, hs, rfl⟩
  have mem {x : ℕ} (hx : x ∈ primesTo m) : affineRow x ∈ affineLattice m :=
    Submodule.subset_span ⟨x, hx, rfl⟩
  have he : row p a b c = affineRow p + affineRow a - affineRow b - affineRow c := by
    rw [affine_decomposition hp ha hb hc hs]
    abel
  rw [he]
  exact (affineLattice m).sub_mem
    ((affineLattice m).sub_mem ((affineLattice m).add_mem (mem hp) (mem ha)) (mem hb)) (mem hc)

/-- This equality is over the integers and controls the index within the
full affine-relation lattice at each cutoff. -/
theorem lattice_eq_affine_iff (m : ℕ) :
    lattice (primesTo m) = affineLattice m ↔
      ∀ p ∈ primesTo m, affineRow p ∈ lattice (primesTo m) := by
  constructor
  · intro he p hp
    rw [he]
    exact Submodule.subset_span ⟨p, hp, rfl⟩
  · intro h
    apply le_antisymm (lattice_le_affineLattice m)
    apply Submodule.span_le.mpr
    rintro v ⟨p, hp, rfl⟩
    exact h p hp

theorem eventual_lattice_eq_of_membership
    (h : ∃ M ≥ 5, ∀ m ≥ M, ∀ p ∈ primesTo m, affineRow p ∈ lattice (primesTo m)) :
    ∃ M ≥ 5, ∀ m ≥ M, lattice (primesTo m) = affineLattice m := by
  obtain ⟨M, hM, hmem⟩ := h
  exact ⟨M, hM, fun m hm => (lattice_eq_affine_iff m).mpr (hmem m hm)⟩

end R20Global

end

end

section

/- Counting smaller odd-prime witnesses for a binary relation at a prescribed odd target.
The combinatorial transfer and its use of the prime number theorem are independent of
the particular source of the central Goldbach exceptional-set bound. -/

namespace PrimeRelationDescent

open Filter
open scoped Topology

def CentralPair (n : ℕ) : Prop :=
  ∃ b c : ℕ, b.Prime ∧ c.Prime ∧ n ≤ 3*b ∧ 3*b ≤ 2*n ∧ n ≤ 3*c ∧ 3*c ≤ 2*n ∧ b+c = n

noncomputable def centralHoles (p : ℕ) : Finset ℕ := by
  classical exact (Finset.Ico p (2*p)).filter (fun n => Even n ∧ ¬ CentralPair n)

def earlierPrime (p b : ℕ) : Prop := 3 ≤ b ∧ b < p ∧ b.Prime ∧ Odd b

def smallerPair (p a : ℕ) : Prop := ∃ b c : ℕ,
  earlierPrime p b ∧ earlierPrime p c ∧ p+a = b+c

def shifts (p : ℕ) : Finset ℕ := (Nat.primesLE (p/3)).erase 2

noncomputable def goodShifts (p : ℕ) : Finset ℕ := by
  classical exact (shifts p).filter (smallerPair p)

theorem earlier_of_mem_shift {p a : ℕ} (hp : 12 ≤ p) (ha : a ∈ shifts p) :
    earlierPrime p a ∧ 3*a ≤ p := by
  have hs := Finset.mem_erase.mp ha
  have h := Nat.mem_primesLE.mp hs.2
  have h₂ := h.2.two_le
  exact ⟨⟨by omega,by omega,h.2,h.2.odd_of_ne_two hs.1⟩,by omega⟩

theorem earlier_of_central {p a : ℕ} (hp : 12 ≤ p) (ha : 3*a ≤ p)
    (hn : CentralPair (p+a)) : smallerPair p a := by
  obtain ⟨b,c,hb,hc,hb₁,hb₂,hc₁,hc₂,he⟩ := hn
  exact ⟨b,c,⟨by omega,by omega,hb,hb.odd_of_ne_two (by omega)⟩,
    ⟨by omega,by omega,hc,hc.odd_of_ne_two (by omega)⟩,he.symm⟩

theorem shift_count (p : ℕ) (hp : 12 ≤ p) (hodd : Odd p) :
    (shifts p).card ≤ (goodShifts p).card + (centralHoles p).card := by
  classical
  let bad := (shifts p).filter fun a => ¬ smallerPair p a
  have hsub : bad.image (p+·) ⊆ centralHoles p := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨ha,hn⟩ := Finset.mem_filter.mp ha
    obtain ⟨he,hsmall⟩ := earlier_of_mem_shift hp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,
      hodd.add_odd he.2.2.2, fun h => hn (earlier_of_central hp hsmall h)⟩
  have hcard : bad.card ≤ (centralHoles p).card := by
    have H := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ (add_right_injective p)] at H
  have hsum := (shifts p).card_filter_add_card_filter_not (smallerPair p)
  change (goodShifts p).card + bad.card = _ at hsum
  omega

def CentralEstimate : Prop := ∃ C : ℝ, 0 < C ∧ ∃ P : ℕ, ∀ p : ℕ, P ≤ p →
  ((centralHoles p).card : ℝ) ≤ C * (p : ℝ) / (Real.log (p : ℝ))^21

private theorem prime_ratio : Tendsto
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
  have h := Nat.isEquivalent_primeCounting
  rw [Asymptotics.isEquivalent_iff_tendsto_one] at h
  · exact h
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'

private theorem large_prime_count : ∀ᶠ p : ℕ in atTop,
    (p : ℝ) / (6 * Real.log p) ≤ (Nat.primeCounting (p/3) : ℝ) := by
  have hrat : ∀ᶠ x : ℝ in atTop, (1/2 : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) /
      (x / Real.log x) := prime_ratio.eventually (lt_mem_nhds (by norm_num))
  have he := (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ) < 3)).eventually hrat
  filter_upwards [he,eventually_ge_atTop (12 : ℕ)] with p h hp
  rw [Nat.floor_div_ofNat,Nat.floor_natCast] at h
  have hp' : (12 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < Real.log ((p:ℝ)/3) := Real.log_pos (by linarith)
  have hpos' : 0 < Real.log (p:ℝ) := Real.log_pos (by linarith)
  have hg : Real.log ((p:ℝ)/3) ≤ Real.log (p:ℝ) := Real.log_le_log (by linarith) (by linarith)
  have hc := (lt_div_iff₀ (div_pos (by linarith) hpos)).mp h
  calc
    _ ≤ (p:ℝ) / (6 * Real.log ((p:ℝ)/3)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = 1/2 * ((p:ℝ)/3/Real.log ((p:ℝ)/3)) := by ring
    _ ≤ _ := hc.le

/-- There are at least p/(8 log p) distinct shifts giving strictly earlier odd-prime
witnesses, uniformly for every sufficiently large odd integer p. -/
theorem eventual_good_count (hcen : CentralEstimate) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Odd p →
      (p : ℝ) / (8*Real.log p) ≤ ((goodShifts p).card : ℝ) := by
  obtain ⟨C,hC,P,hP⟩ := hcen
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (max 1 (48*C)))
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/48))
  apply eventually_atTop.mp
  filter_upwards [large_prime_count,hlog,hsmall,eventually_ge_atTop (max P 12)] with p hπ hlog hsmall hp
  intro hodd
  have hp₁ : 12 ≤ p := (le_max_right _ _).trans hp
  have hL₁ : 1 ≤ Real.log (p:ℝ) := (le_max_left _ _).trans hlog
  have hL : 0 < Real.log (p:ℝ) := by linarith
  have hcp : 48*C ≤ (Real.log (p:ℝ))^20 :=
    ((le_max_right _ _).trans hlog).trans (le_self_pow₀ hL₁ (by decide))
  have hfrac : C / (Real.log (p:ℝ))^20 ≤ 1/48 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hE : ((centralHoles p).card : ℝ) ≤ (p:ℝ)/(48*Real.log p) := by
    calc
      _ ≤ _ := hP p ((le_max_left _ _).trans hp)
      _ = ((p:ℝ)/Real.log p)*(C/(Real.log p)^20) := by field_simp
      _ ≤ ((p:ℝ)/Real.log p)*(1/48) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = _ := by ring
  have hone : (1 : ℝ) ≤ (p:ℝ)/(48*Real.log p) := by
    rw [le_div_iff₀ (by positivity)]
    have hnn : 0 ≤ (p : ℝ) := by positivity
    simp only [Real.norm_eq_abs,abs_of_nonneg hL.le,id_eq,abs_of_nonneg hnn] at hsmall
    linarith
  have htwo : 2 ∈ Nat.primesLE (p/3) := Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩
  have hshift : ((shifts p).card : ℝ) + 1 = (Nat.primeCounting (p/3) : ℝ) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast Finset.card_erase_add_one htwo
  have hcount : ((shifts p).card : ℝ) ≤ ((goodShifts p).card : ℝ) + ((centralHoles p).card : ℝ) := by
    exact_mod_cast shift_count p hp₁ hodd
  rw [show (p:ℝ)/(8*Real.log p) =
    (p:ℝ)/(6*Real.log p) - 2*((p:ℝ)/(48*Real.log p)) by ring]
  linarith

theorem eventual_earlier_prime_relation (hcen : CentralEstimate) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Odd p →
      ∃ a b c : ℕ, earlierPrime p a ∧ earlierPrime p b ∧ earlierPrime p c ∧ p+a = b+c := by
  obtain ⟨N,hN⟩ := eventual_good_count hcen
  refine ⟨max N 12,?_⟩
  intro p hp hodd
  have hlarge : 12 ≤ p := (le_max_right _ _).trans hp
  have hlog : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hpos := (show (0:ℝ) < (p:ℝ)/(8*Real.log p) by positivity).trans_le
    (hN p ((le_max_left _ _).trans hp) hodd)
  have hc : 0 < (goodShifts p).card := by exact_mod_cast hpos
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hc
  classical
  obtain ⟨ha,⟨b,c,hb,hc,he⟩⟩ := Finset.mem_filter.mp ha
  exact ⟨a,b,c,(earlier_of_mem_shift hlarge ha).1,hb,hc,he⟩

end PrimeRelationDescent

end

section

/- The dyadic central Goldbach bound of the project supplies the exceptional-set
input to strict descent in the binary prime-relation lattice. -/

namespace PrimeRelationDescent

theorem central_estimate : CentralEstimate := by
  exact Conjectures.Goldbach.BulkQuantitative.central_goldbach_dyadic

/-- Among all odd primes at most p/3, only this many shifts can fail to produce
an earlier pair at a prescribed sufficiently large odd p. -/
theorem rare_failed_shifts :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Odd p →
      ((shifts p).card : ℝ) - ((goodShifts p).card : ℝ) ≤ C*(p : ℝ)/(Real.log p)^21 := by
  obtain ⟨C,hC,P,hP⟩ := central_estimate
  refine ⟨C,hC,max P 12,?_⟩
  intro p hp ho
  have hc : ((shifts p).card : ℝ) ≤ ((goodShifts p).card : ℝ) + ((centralHoles p).card : ℝ) := by
    exact_mod_cast shift_count p ((le_max_right _ _).trans hp) ho
  linarith [hP p ((le_max_left _ _).trans hp)]

/-- An explicit constant in the number of distinct admissible shifts. -/
theorem many_earlier_shifts : ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Odd p →
    (p : ℝ) / (8*Real.log p) ≤ ((goodShifts p).card : ℝ) :=
  eventual_good_count central_estimate

theorem earlier_relation : ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Odd p →
    ∃ a b c : ℕ, earlierPrime p a ∧ earlierPrime p b ∧ earlierPrime p c ∧ p+a = b+c :=
  eventual_earlier_prime_relation central_estimate

theorem earlier_relation_in_prefix :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → Odd p →
      ∃ a b c : ℕ, a ∈ (Finset.Icc 3 (p-1)).filter (fun q => q.Prime ∧ Odd q) ∧
        b ∈ (Finset.Icc 3 (p-1)).filter (fun q => q.Prime ∧ Odd q) ∧
        c ∈ (Finset.Icc 3 (p-1)).filter (fun q => q.Prime ∧ Odd q) ∧ p+a = b+c := by
  obtain ⟨P,hP⟩ := earlier_relation
  refine ⟨P,?_⟩
  intro p hp _ hodd
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := hP p hp hodd
  have hmem (q : ℕ) (hq : earlierPrime p q) :
      q ∈ (Finset.Icc 3 (p-1)).filter (fun q => q.Prime ∧ Odd q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.1,by have := hq.2.1; omega⟩,hq.2.2⟩
  exact ⟨a,b,c,hmem _ ha,hmem _ hb,hmem _ hc,he⟩

end PrimeRelationDescent

end

section

/- Removing diagonal pairs by counting the primes in (p/2,2p/3]. -/

namespace PrimeRelationDescent

open Filter
open scoped Topology

def isDiagonal (p a : ℕ) : Prop := ∃ b : ℕ, b.Prime ∧ p+a = b+b

noncomputable def nonDiagonalShifts (p : ℕ) : Finset ℕ := by
  classical exact (goodShifts p).filter (fun a => ¬ isDiagonal p a)

private def diagonalPrimes (p : ℕ) := (Finset.Ioc (p/2) (2*p/3)).filter Nat.Prime

theorem count_without_diagonal (p : ℕ) (hp : 12 ≤ p) (ho : Odd p) :
    Nat.primeCounting (p/3) + Nat.primeCounting (p/2) ≤
      (nonDiagonalShifts p).card + (centralHoles p).card + Nat.primeCounting (2*p/3) + 1 := by
  classical
  let D := (goodShifts p).filter (isDiagonal p)
  have hd : D.card ≤ (diagonalPrimes p).card := by
    apply Finset.card_le_card_of_injOn (fun a => (p+a)/2)
    · intro a ha
      obtain ⟨hg,⟨b,hb,he⟩⟩ := Finset.mem_filter.mp ha
      have hs : a ∈ shifts p := (Finset.mem_filter.mp hg).1
      obtain ⟨hearly,hsmall⟩ := earlier_of_mem_shift hp hs
      have hab := hearly.1
      have hr : (p+a)/2 = b := by omega
      change (p+a)/2 ∈ diagonalPrimes p
      rw [hr]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,hb⟩
    · intro a ha b hb he
      obtain ⟨_,⟨A,_,hA⟩⟩ := Finset.mem_filter.mp ha
      obtain ⟨_,⟨B,_,hB⟩⟩ := Finset.mem_filter.mp hb
      dsimp at he
      omega
  have hsum := (goodShifts p).card_filter_add_card_filter_not (isDiagonal p)
  change D.card + (nonDiagonalShifts p).card = _ at hsum
  have hpi : (diagonalPrimes p).card + Nat.primeCounting (p/2) = Nat.primeCounting (2*p/3) := by
    unfold diagonalPrimes
    rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_eq_filter_Ioc_zero,Nat.primesLE_eq_filter_Ioc_zero,
      ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le (p/2)) (show p/2 ≤ 2*p/3 by omega),
      Finset.filter_union,Finset.card_union_of_disjoint,add_comm]
    exact Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)
  have he : (shifts p).card + 1 = Nat.primeCounting (p/3) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_erase_add_one (Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩)
  have h := shift_count p hp ho
  omega

private theorem scaledPrime (c : ℝ) (hc : 0 < c) :
    Tendsto (fun p : ℕ => (Nat.primeCounting ⌊c*(p:ℝ)⌋₊ : ℝ)*Real.log p/(p:ℝ)) atTop (𝓝 c) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := Real.tendsto_log_atTop.comp hn
  have hscale := hn.const_mul_atTop hc
  have hlogRatio : Tendsto (fun p : ℕ => Real.log (c*(p:ℝ))/Real.log p) atTop (𝓝 1) := by
    have hc0 : Tendsto (fun p : ℕ => Real.log c / Real.log p) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hl
    have hsum : Tendsto (fun p : ℕ => Real.log c / Real.log p + 1) atTop (𝓝 1) := by
      simpa using hc0.add_const 1
    apply hsum.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with p hp
    have hpos : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    rw [Real.log_mul hc.ne' (by linarith),add_div,div_self (Real.log_pos hpos).ne']
  have hπ := Nat.isEquivalent_primeCounting
  have hnonzero : ∀ᶠ t : ℝ in atTop, t/Real.log t ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    exact div_ne_zero (by linarith) (Real.log_pos ht).ne'
  have hfrac := (Asymptotics.isEquivalent_iff_tendsto_one hnonzero).mp hπ
  have hlim := ((hfrac.comp hscale).mul (hlogRatio.inv₀ (by norm_num))).mul_const c
  have hlim' : Tendsto (fun p : ℕ =>
      ((Nat.primeCounting ⌊c*(p:ℝ)⌋₊ : ℝ)/(c*(p:ℝ)/Real.log (c*p))) *
        (Real.log (c*(p:ℝ))/Real.log p)⁻¹ * c) atTop (𝓝 c) := by
    simpa [Function.comp_def] using hlim
  apply hlim'.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ), hscale.eventually (eventually_gt_atTop (1:ℝ))] with p hp hcP
  have hpos : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hlogc : Real.log (c*(p:ℝ)) ≠ 0 := (Real.log_pos hcP).ne'
  have hpz : (p:ℝ) ≠ 0 := by linarith
  field_simp [hpz,hc.ne',hlogc,(Real.log_pos hpos).ne']

private theorem floorThird (p : ℕ) : ⌊(1/3:ℝ)*p⌋₊ = p/3 := by
  rw [show (1/3:ℝ)*p = (p:ℝ)/3 by ring,Nat.floor_div_ofNat,Nat.floor_natCast]

private theorem floorHalf (p : ℕ) : ⌊(1/2:ℝ)*p⌋₊ = p/2 := by
  rw [show (1/2:ℝ)*p = (p:ℝ)/2 by ring,Nat.floor_div_ofNat,Nat.floor_natCast]

private theorem floorTwoThirds (p : ℕ) : ⌊(2/3:ℝ)*p⌋₊ = 2*p/3 := by
  rw [show (2/3:ℝ)*p = ((2*p:ℕ):ℝ)/3 by push_cast; ring,Nat.floor_div_ofNat,Nat.floor_natCast]

/-- Uniformly in sufficiently large odd p, at least p/(12 log p) shifts have an
earlier representation in which a,b,c,p are pairwise distinct. -/
theorem many_nondiagonal_shifts :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Odd p →
      (p : ℝ)/(12*Real.log p) ≤ ((nonDiagonalShifts p).card : ℝ) := by
  obtain ⟨C,hC,P,hP⟩ := central_estimate
  have h₁ := (scaledPrime (1/3) (by norm_num)).eventually
    (lt_mem_nhds (show (15/48:ℝ) < 1/3 by norm_num))
  have h₂ := (scaledPrime (1/2) (by norm_num)).eventually
    (lt_mem_nhds (show (23/48:ℝ) < 1/2 by norm_num))
  have h₃ := (scaledPrime (2/3) (by norm_num)).eventually
    (gt_mem_nhds (show (2/3:ℝ) < 33/48 by norm_num))
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (max 1 (96*C)))
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/96))
  apply eventually_atTop.mp
  filter_upwards [h₁,h₂,h₃,hlog,hsmall,eventually_ge_atTop (max P 12)] with p h₁ h₂ h₃ hlog hsmall hp
  intro ho
  have hp₁ : 12 ≤ p := (le_max_right _ _).trans hp
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hL₁ : 1 ≤ Real.log (p:ℝ) := (le_max_left _ _).trans hlog
  have hL : 0 < Real.log (p:ℝ) := by linarith
  let w := Real.log (p:ℝ)/(p:ℝ)
  have hw : 0 < w := div_pos hL hp₀
  have hcut : 96*C ≤ (Real.log (p:ℝ))^20 :=
    ((le_max_right _ _).trans hlog).trans (le_self_pow₀ hL₁ (by decide))
  have hH : ((centralHoles p).card : ℝ)*w ≤ 1/96 := by
    calc
      _ ≤ (C*(p:ℝ)/(Real.log p)^21)*w :=
        mul_le_mul_of_nonneg_right (hP p ((le_max_left _ _).trans hp)) hw.le
      _ = C/(Real.log p)^20 := by dsimp [w]; field_simp
      _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith
  have hone : w ≤ 1/96 := by
    apply (div_le_iff₀ hp₀).mpr
    simp only [Real.norm_eq_abs,abs_of_nonneg hL.le,id_eq,abs_of_nonneg hp₀.le] at hsmall
    linarith
  have hπ₁ : (15/48:ℝ) < (Nat.primeCounting (p/3):ℝ)*w := by
    simpa only [floorThird,mul_div_assoc,w] using h₁
  have hπ₂ : (23/48:ℝ) < (Nat.primeCounting (p/2):ℝ)*w := by
    simpa only [floorHalf,mul_div_assoc,w] using h₂
  have hπ₃ : (Nat.primeCounting (2*p/3):ℝ)*w < 33/48 := by
    simpa only [floorTwoThirds,mul_div_assoc,w] using h₃
  have hc : (Nat.primeCounting (p/3):ℝ) + Nat.primeCounting (p/2) ≤
      ((nonDiagonalShifts p).card : ℝ) + (centralHoles p).card + Nat.primeCounting (2*p/3) + 1 := by
    exact_mod_cast count_without_diagonal p hp₁ ho
  have hcw := mul_le_mul_of_nonneg_right hc hw.le
  simp only [add_mul,one_mul] at hcw
  have hlower : 1/12 ≤ ((nonDiagonalShifts p).card : ℝ)*w := by linarith
  have hr : (1/12:ℝ)*(p:ℝ) ≤ ((nonDiagonalShifts p).card : ℝ)*Real.log p :=
    (le_div_iff₀ hp₀).mp (by simpa [mul_div_assoc,w] using hlower)
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hr]

theorem eventually_strictly_ordered_relation :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Odd p →
      ∃ a b c : ℕ, earlierPrime p a ∧ earlierPrime p b ∧ earlierPrime p c ∧
        a < b ∧ b < c ∧ p+a = b+c := by
  classical
  obtain ⟨N,hN⟩ := many_nondiagonal_shifts
  refine ⟨max N 12,?_⟩
  intro p hp ho
  have hp₁ : 12 ≤ p := (le_max_right _ _).trans hp
  have hP : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hL : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hpos := (show (0:ℝ) < (p:ℝ)/(12*Real.log p) by positivity).trans_le
    (hN p ((le_max_left _ _).trans hp) ho)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (nonDiagonalShifts p).card by exact_mod_cast hpos)
  obtain ⟨hg,hn⟩ := Finset.mem_filter.mp ha
  obtain ⟨hs,⟨b,c,hb,hc,he⟩⟩ := Finset.mem_filter.mp hg
  have ha' := (earlier_of_mem_shift hp₁ hs).1
  have hne : b ≠ c := by rintro rfl; exact hn ⟨b,hb.2.2.1,he⟩
  have hb' := hb.2.1
  have hc' := hc.2.1
  by_cases h : b < c
  · exact ⟨a,b,c,ha',hb,hc,by omega,h,he⟩
  · exact ⟨a,c,b,ha',hc,hb,by omega,by omega,by omega⟩

end PrimeRelationDescent

end

section

/- The finite-prefix relation lattice has the predicted rank at every
sufficiently large cutoff. The first cutoff is existential. -/

open R20Prefix
open scoped Classical

namespace R20Global

theorem odd_prime_affine : GlobalInterpolation :=
  Conjectures.Goldbach.R20RingAffineAllOddPrimes

theorem eventual_affine_membership :
    ∃ M ≥ 5, ∀ m ≥ M, ∀ p ∈ primesTo m, affineRow p ∈ lattice (primesTo m) :=
  eventual_all_affine odd_prime_affine PrimeRelationDescent.earlier_relation_in_prefix

theorem eventual_rank :
    ∃ M ≥ 5, ∀ m ≥ M, Module.rank ℤ (lattice (primesTo m)) =
      (((primesTo m).card - 2 : ℕ) : Cardinal) :=
  eventual_rank_of_membership eventual_affine_membership

/-- The frozen rank formula with a common existential starting point. -/
theorem eventual_frozen_rank : (by
    classical
    exact ∃ M ≥ 5, ∀ (m : ℕ), M ≤ m →
      Module.rank ℤ
        (Submodule.span ℤ
          {v : ℕ → ℤ | ∃ p q p' q' : ℕ,
            p ∈ (Finset.Icc 3 m).filter (fun r => r.Prime ∧ Odd r) ∧
            q ∈ (Finset.Icc 3 m).filter (fun r => r.Prime ∧ Odd r) ∧
            p' ∈ (Finset.Icc 3 m).filter (fun r => r.Prime ∧ Odd r) ∧
            q' ∈ (Finset.Icc 3 m).filter (fun r => r.Prime ∧ Odd r) ∧
            p + q = p' + q' ∧
            v = Pi.single p 1 + Pi.single q 1 - Pi.single p' 1 - Pi.single q' 1}) =
        (((Finset.Icc 3 m).filter (fun r => r.Prime ∧ Odd r)).card - 2 : ℕ)) :=
  eventual_rank

theorem eventual_lattice_eq :
    ∃ M ≥ 5, ∀ m ≥ M, lattice (primesTo m) = affineLattice m :=
  eventual_lattice_eq_of_membership eventual_affine_membership

end R20Global

end

namespace R20Global

open R20Prefix
open scoped Classical

/-- The integral lattice on each sufficiently large prefix is precisely the kernel
of the two moment equations among vectors supported on that prefix. -/
theorem eventual_neutral_iff : ∃ M ≥ 5, ∀ m ≥ M, ∀ v : Vector,
    v ∈ lattice (primesTo m) ↔ (∀ i, i ∉ primesTo m → v i = 0) ∧
      moment (primesTo m) (fun _ => 1) v = 0 ∧ moment (primesTo m) (↑·) v = 0 := by
  obtain ⟨M,hM,h⟩ := eventual_affine_membership
  refine ⟨M,hM,?_⟩
  intro m hm v
  have h3 : 3 ∈ primesTo m := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
  have h5 : 5 ∈ primesTo m := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
  exact mem_lattice_iff h3 h5 (fun p hp => h m hm p
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))) v

end R20Global
