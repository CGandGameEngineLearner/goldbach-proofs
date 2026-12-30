import ExponentialFactor
import Conjectures.GeneralizedRamanujan.KummerInertiaNonzero
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration Field Conjectures.GeneralizedRamanujan
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} {s : GlobalLabel F ℓ ι B} {p : PlaceLift v}
  {t : TameSystem p ℓ} {Q : LocalWD p.frame (localDual B p)}


theorem exp_flags (X : Module.End ℂ V) (h : IsNilpotent X)
    (z : ℂ) (hz : z ≠ 0) (n : ℕ) (hn : 2 ≤ n) (j : ℕ) :
    LinearMap.ker ((truncated n X z - 1)^j) = LinearMap.ker (X^j) ∧
    LinearMap.range ((truncated n X z - 1)^j) = LinearMap.range (X^j) := by
  obtain ⟨U,hu,hc,he⟩ := exp_unit_factor X h z hz n hn
  have hb := (Module.End.isUnit_iff _).mp (hu.pow j)
  rw [he]
  constructor
  · rw [hc.eq,hc.symm.mul_pow]
    exact LinearMap.ker_comp_of_ker_eq_bot (X^j) (LinearMap.ker_eq_bot.mpr hb.1)
  · rw [hc.mul_pow]
    exact LinearMap.range_comp_of_range_eq_top (X^j) (LinearMap.range_eq_top.mpr hb.2)

def sameFlags (X Y : Module.End ℂ V) : Prop :=
  ∀ j : ℕ, LinearMap.ker (X^j) = LinearMap.ker (Y^j) ∧
    LinearMap.range (X^j) = LinearMap.range (Y^j)

theorem inertia_flags (h : WDRestriction s p t Q) (a : p.frame.degree.ker)
    (ha : tameValue t ι a ≠ 0) (he : Q.r a.val = 1) :
    sameFlags ((s.inertiaRep p a).val.val - 1) Q.N := by
  obtain ⟨_,n,hn,_,hr⟩ := h
  have e := hr a
  rw [he] at e
  change (s.inertiaRep p a).val.val = 1 * _ at e
  rw [one_mul] at e
  rw [e]
  exact exp_flags _ Q.nilpotent _ ha n hn

theorem power_flags (h : WDRestriction s p t Q) (a : p.frame.degree.ker)
    (ha : tameValue t ι a ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m →
      sameFlags (((s.inertiaRep p a)^(k*m)).val.val - 1) Q.N := by
  let R := Q.r.comp p.frame.degree.ker.subtype
  let y := R.rangeRestrict a
  have : Finite R.range := Q.inertiaFinite
  have ho : 0 < orderOf y := orderOf_pos _
  have he : (R a) ^ orderOf y = 1 := congrArg Subtype.val (pow_orderOf_eq_one y)
  refine ⟨orderOf y,ho,fun m hm => ?_⟩
  rw [← map_pow]
  apply inertia_flags h _ (tame_pow_nonzero p t a ha _ (Nat.mul_pos ho hm).ne')
  change R (a ^ (orderOf y * m)) = 1
  rw [map_pow,pow_mul,he,one_pow]
