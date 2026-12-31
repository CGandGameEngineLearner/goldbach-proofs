
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.WeightsChebotarev.ArtinFactorization
import Mathlib.Data.ZMod.Basic



/-! The constant quotient is cyclic and the fibres are cosets of the
geometric subgroup. Polar traces come from the average on one coset. -/
noncomputable section
namespace LanglandsGaloisGeo.WeightsChebotarev.Artin
open scoped ComplexConjugate
open Finset
variable {G I : Type*} [Group G] [Fintype G] [DecidableEq I]
variable {P : Type*} {d : ℕ} 

structure Constants (G : Type*) [Group G] (d : ℕ) where
  res : G →* Multiplicative (ZMod d)
  onto : Function.Surjective res

namespace Constants
variable (D : Constants G d) (T : Table G I)

def tag (n : ℕ) : Multiplicative (ZMod d) := Multiplicative.ofAdd (n : ZMod d)
def geom := Nat.card D.res.ker
def fibre (n : ℕ) : Finset G := {g : G | D.res g = tag n}

theorem geom_pos : 0 < D.geom := Nat.card_pos
theorem geom_le : D.geom ≤ Fintype.card G := by
  rw [← Nat.card_eq_fintype_card]
  exact D.res.ker.card_le_card_group

theorem fibre_size (n : ℕ) : (D.fibre n).card = D.geom := by
  obtain ⟨a,ha⟩ := D.onto (tag n)
  let e : D.res.ker ≃ {g : G // D.res g = tag n} :=
    { toFun := fun h => ⟨h.val*a, by rw [map_mul, MonoidHom.mem_ker.mp h.property, one_mul,ha]⟩
      invFun := fun g => ⟨g.val*a⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, g.property, map_inv, ha, mul_inv_cancel]⟩
      left_inv := fun h => Subtype.ext (by simp)
      right_inv := fun g => Subtype.ext (by simp) }
  rw [geom, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem same (g h : G) (e : T.cl g = T.cl h) : D.res g = D.res h := by
  obtain ⟨a,rfl⟩ := isConj_iff.mp ((T.classes g h).mp e)
  rw [map_mul, map_mul, map_inv, mul_comm (D.res a), mul_assoc, mul_inv_cancel, mul_one]

def compatible (c : I) (n : ℕ) : Prop := D.res (T.rep c) = tag n

def rate (c : I) (n : ℕ) : ℝ :=
  if D.res (T.rep c) = tag n then T.size c / (D.geom : ℝ) else 0

theorem fibre_class (c : I) (n : ℕ) :
    #{g ∈ D.fibre n | T.cl g = c} =
      if D.res (T.rep c) = tag n then T.size c else 0 := by
  have e (g : G) (h : T.cl g = c) := D.same T g (T.rep c) (h.trans (T.sectionRep c).symm)
  split
  next he =>
    unfold Table.size
    congr 1
    ext g
    simp only [mem_filter, fibre, mem_univ, true_and]
    exact ⟨And.right,fun h => ⟨(e g h).trans he,h⟩⟩
  next he =>
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro g h
    obtain ⟨hg,hc⟩ := mem_filter.mp h
    exact he ((e g hc).symm.trans (mem_filter.mp hg).2)

theorem rate_bounds (c : I) (n : ℕ) : 0 ≤ D.rate T c n ∧ D.rate T c n ≤ 1 := by
  unfold rate
  split
  next h =>
    have he := card_filter_le (D.fibre n) (fun g => T.cl g = c)
    rw [D.fibre_class T, ite_eq_left h, D.fibre_size] at he
    exact ⟨by positivity, (div_le_one (by exact_mod_cast D.geom_pos : (0:ℝ) < D.geom)).mpr
      (by exact_mod_cast he)⟩
  simp

theorem geometric (h : d = 1) (c : I) (n : ℕ) :
    D.rate T c n = (T.size c : ℝ) / Fintype.card G := by
  subst d
  have he : D.fibre n = univ := by ext g; simp [fibre, Subsingleton.elim (D.res g) (tag n)]
  have hh := D.fibre_size n
  rw [he,card_univ] at hh
  rw [rate, ite_eq_left (Subsingleton.elim _ _), ← hh]

def polar (n : ℕ) (i : I) : ℂ := (D.geom : ℂ)⁻¹ * ∑ g ∈ D.fibre n, T.χ i g

theorem polar_trivial (n : ℕ) : D.polar T n T.trivialRow = 1 := by
  have h : (D.geom : ℂ) ≠ 0 := by exact_mod_cast D.geom_pos.ne'
  simp [polar,T.trivialChar,D.fibre_size,h]

theorem polar_class [Fintype I] (c : I) (n : ℕ) : T.project c (D.polar T n) = D.rate T c n := by
  unfold polar
  rw [T.project_mul, T.project_sum]
  simp only [Table.project, T.indicator, sum_boole, D.fibre_class T, rate]
  split <;> simp [div_eq_mul_inv,mul_comm]

def respects (X : Places G P) := ∀ m, ∀ v ∈ X.U m, D.res (X.fr v) = tag m

theorem incompatible {X : Places G P} (h : D.respects X) {c : I} {n : ℕ}
    (hc : ¬D.compatible T c n) : X.piC T c n = 0 := by
  rw [Places.piC, Places.count, card_eq_zero, eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨hu,he⟩ := mem_filter.mp hv
  rw [pow_one] at he
  exact hc ((D.same T _ _ ((T.sectionRep c).trans he.symm)).trans (h n v hu))

theorem progress [NeZero d] (c : I) (b : ℕ) :
    ∃ n : ℕ, b ≤ n ∧ D.compatible T c n := by
  let z := (D.res (T.rep c)).toAdd
  refine ⟨z.val + d*b, ?_, ?_⟩
  · have he := Nat.le_mul_of_pos_left b (NeZero.pos d)
    omega
  unfold compatible tag
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  rfl
end Constants
end LanglandsGaloisGeo.WeightsChebotarev.Artin
