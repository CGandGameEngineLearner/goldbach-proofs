import Conjectures.GeneralizedRamanujan.FullMatchCriterion
import Conjectures.GeneralizedRamanujan.KummerInertiaNonzero
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Conjectures.GeneralizedRamanujan
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} {s : GlobalLabel F ℓ ι B} {p : PlaceLift v}
  {t : TameSystem p ℓ} {Q : LocalWD p.frame (localDual B p)}

theorem inertial_order (h : WDRestriction s p t Q) (a : p.frame.degree.ker) :
    IsOfFinOrder (s.inertiaRep p a) ↔ tameValue t ι a = 0 ∨ Q.N = 0 := by
  let R := Q.r.comp p.frame.degree.ker.subtype
  let y := R.rangeRestrict a
  have : Finite R.range := Q.inertiaFinite
  have ho : 0 < orderOf y := orderOf_pos _
  have he : (R a) ^ orderOf y = 1 := congrArg Subtype.val (pow_orderOf_eq_one y)
  constructor
  · intro hx
    by_cases ha : tameValue t ι a = 0
    · exact Or.inl ha
    obtain ⟨m,hm,hx'⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
    refine Or.inr (inertia_detects_monodromy s p t Q h _ (tame_pow_nonzero p t a ha
      (m * orderOf y) (Nat.mul_pos hm ho).ne') ?_)
    change s.inertiaRep p (a ^ (m * orderOf y)) = R (a ^ (m * orderOf y))
    rw [map_pow,map_pow,pow_mul,hx',one_pow,mul_comm m,pow_mul,he,one_pow]
    rfl
  · intro hc
    have eq : s.inertiaRep p a = R a := by
      rcases hc with ha | hn
      · exact inertia_read_zero_time s p t Q h a ha
      exact DFunLike.congr_fun (inertia_read_zero_monodromy s p t Q h hn) a
    rw [eq]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨_,ho,he⟩

theorem inertia_finite_exact (h : WDRestriction s p t Q) :
    Finite (s.inertiaRep p).range ↔ Q.N = 0 :=
  finite_inertia_monodromy s p t Q h (KummerInertiaNonzero F v p ℓ t ι)

theorem inertial_order_intrinsic (h : WDRestriction s p t Q) (a : p.frame.degree.ker) :
    s.inertiaRep p a = Q.r a.val ↔ IsOfFinOrder (s.inertiaRep p a) := by
  rw [inertial_order h]
  constructor
  · intro he
    by_cases ha : tameValue t ι a = 0
    · exact Or.inl ha
    exact Or.inr (inertia_detects_monodromy s p t Q h a ha he)
  · rintro (ha|hn)
    · exact inertia_read_zero_time s p t Q h a ha
    exact DFunLike.congr_fun (inertia_read_zero_monodromy s p t Q h hn) a

theorem inertia_kernel_independent (h : WDRestriction s p t Q)
    (hn : Q.N ≠ 0) {t' : TameSystem p ℓ} {Q' : LocalWD p.frame (localDual B p)}
    (h' : WDRestriction s p t' Q') : t.tame.ker = t'.tame.ker := by
  have hn' : Q'.N ≠ 0 := fun hz => hn ((inertia_finite_exact h).mp ((inertia_finite_exact h').mpr hz))
  ext a
  have e := (inertial_order h a).symm.trans (inertial_order h' a)
  simpa [hn,hn',tameValue,MonoidHom.mem_ker] using e
