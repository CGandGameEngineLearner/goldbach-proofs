import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.WeilDeligne
import Mathlib.RingTheory.RootsOfUnity.Basic

namespace LanglandsBCKit.LocalInterfaces

/-! A group-level regression test. Two independent signs give a finite
noncyclic inertia image in dimension two. No realization as a local
field's Weil group is used. -/

noncomputable section
namespace LanglandsBCLocal.Examples.TwoSigns

abbrev Signs := (rootsOfUnity 2 ℂ) × (rootsOfUnity 2 ℂ)
abbrev W := Multiplicative ℤ × Signs

def degree : W →* Multiplicative ℤ := MonoidHom.fst _ _
def phi : W := (Multiplicative.ofAdd 1, 1)
def minus : rootsOfUnity 2 ℂ :=
  ⟨-1, (mem_rootsOfUnity _ _).mpr (by simp)⟩

def a : degree.ker := ⟨(1, minus, 1), rfl⟩
def b : degree.ker := ⟨(1, 1, minus), rfl⟩

theorem compact : IsCompact (degree.ker : Set W) := by
  apply Set.Finite.isCompact
  apply (Set.finite_range (fun t : Signs => ((1, t) : W))).subset
  rintro ⟨n, t⟩ hn
  exact ⟨t, Prod.ext (MonoidHom.mem_ker.mp hn).symm rfl⟩

def line (p : Signs →* rootsOfUnity 2 ℂ) : Representation ℂ W ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp ((Units.coeHom _).comp
    ((rootsOfUnity 2 ℂ).subtype.comp (p.comp (MonoidHom.snd _ _))))

def rho : Representation ℂ W (ℂ × ℂ) :=
  (line (MonoidHom.fst _ _)).prod (line (MonoidHom.snd _ _))

theorem atPhi : rho phi = 1 := by
  apply LinearMap.ext
  intro x
  change ((1 : ℂ) * x.1, (1 : ℂ) * x.2) = x
  simp

def datum : Weil.Parameter degree phi 2 (ℂ × ℂ) :=
  ⟨(rho, 0), by decide, rfl,
    ⟨⟨⊥, isOpen_discrete _⟩, fun g hg => by
      rw [show g = 1 from Subgroup.mem_bot.mp hg]
      exact map_one rho⟩, by
        change Module.End.IsSemisimple (rho phi)
        rw [atPhi]
        exact Module.End.isSemisimple_id, IsNilpotent.zero, by
          intro w v
          change rho w 0 = _ • (0 : ℂ × ℂ)
          rw [map_zero, smul_zero]⟩

theorem square (i : degree.ker) : rho i ^ 2 = 1 := by
  rw [← map_pow]
  have hi : i.val ^ 2 = 1 := by
    apply Prod.ext
    · change degree (i.val ^ 2) = 1
      rw [map_pow, MonoidHom.mem_ker.mp i.property, one_pow]
    · exact Prod.ext (Subtype.ext i.val.2.1.property) (Subtype.ext i.val.2.2.property)
  rw [hi, map_one]

theorem first : rho a ≠ 1 := by
  intro h
  have e := congrArg Prod.fst (LinearMap.congr_fun h (1,1))
  change (-1 : ℂ) * 1 = 1 at e
  norm_num at e

theorem second : rho b ≠ 1 := by
  intro h
  have e := congrArg Prod.snd (LinearMap.congr_fun h (1,1))
  change (-1 : ℂ) * 1 = 1 at e
  norm_num at e

theorem distinct : rho a ≠ rho b := by
  intro h
  have e := congrArg Prod.fst (LinearMap.congr_fun h (1,1))
  change (-1 : ℂ) * 1 = 1 * 1 at e
  norm_num at e

theorem wild : ¬ Weil.Tame (Quotient.mk (Weil.simultaneous degree phi 2 (ℂ × ℂ)) datum) := by
  intro h
  have ha : Nat.Coprime 2 (orderOf (rho a)) := h a
  rw [orderOf_eq_prime (square a) first] at ha
  exact (by decide : ¬ Nat.Coprime 2 2) ha

theorem noGenerator : ¬ ∃ i : degree.ker, ∀ j : degree.ker, ∃ n : ℕ, rho j = rho i ^ n := by
  rintro ⟨i, hi⟩
  have ne : rho i ≠ 1 := by
    obtain ⟨n, hn⟩ := hi a
    intro h
    rw [h, one_pow] at hn
    exact first hn
  have eq (j : degree.ker) (hj : rho j ≠ 1) : rho j = rho i := by
    obtain ⟨n, hn⟩ := hi j
    rw [← pow_mod_orderOf, orderOf_eq_prime (square i) ne] at hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [h, pow_zero] at hn
      exact (hj hn).elim
    · rwa [h, pow_one] at hn
  exact distinct ((eq a first).trans (eq b second).symm)

end LanglandsBCLocal.Examples.TwoSigns
end

end LanglandsBCKit.LocalInterfaces
