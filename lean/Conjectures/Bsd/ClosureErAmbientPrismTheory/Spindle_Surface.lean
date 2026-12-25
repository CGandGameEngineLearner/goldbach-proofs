import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaB
import Conjectures.Bsd.ClosureErAmbientPrismTheory.Spindle_Base
import Conjectures.Bsd.ClosureErAmbientPrismTheory.Place_Uniformizer




noncomputable section

namespace Conjectures.Bsd.ErUpperMegaB.Spindle

open IsLocalRing Polynomial

private def center (p : Nat.Primes) (f : ℕ+) : Ideal (Base p f)[X] :=
  (maximalIdeal _).comap constantCoeff

private instance (p : Nat.Primes) (f : ℕ+) : (center p f).IsPrime :=
  inferInstanceAs (((maximalIdeal _).comap constantCoeff).IsPrime)

def Surface (p : Nat.Primes) (f : ℕ+) := Localization.AtPrime (center p f)

namespace Surface

variable {p : Nat.Primes} {f : ℕ+}


instance : CommRing (Surface p f) := inferInstanceAs (CommRing (Localization (Ideal.primeCompl (center p f))))
instance : IsDomain (Surface p f) := inferInstanceAs (IsDomain (Localization (Ideal.primeCompl (center p f))))
instance : IsLocalRing (Surface p f) := inferInstanceAs (IsLocalRing (Localization (Ideal.primeCompl (center p f))))
instance : IsNoetherianRing (Surface p f) := inferInstanceAs (IsNoetherianRing (Localization (Ideal.primeCompl (center p f))))


private local instance : Algebra (Base p f)[X] (Surface p f) := inferInstanceAs (Algebra (Base p f)[X] (Localization (Ideal.primeCompl (center p f))))
private local instance : IsLocalization (Ideal.primeCompl (center p f)) (Surface p f) := inferInstanceAs (IsLocalization (Ideal.primeCompl (center p f)) (Localization (Ideal.primeCompl (center p f))))

def inB : (Base p f) →+* (Surface p f) := (algebraMap (Base p f)[X] (Surface p f)).comp C
def u : (Surface p f) := algebraMap (Base p f)[X] (Surface p f) X

private lemma coeff_unit (y : (Ideal.primeCompl (center p f))) : IsUnit (constantCoeff y.val) :=
  notMem_maximalIdeal.mp y.prop

def con : (Surface p f) →+* (Base p f) := IsLocalization.lift coeff_unit

private lemma con_map (x : (Base p f)[X]) : con (algebraMap (Base p f)[X] (Surface p f) x) = constantCoeff x :=
  IsLocalization.lift_eq ..

@[simp] lemma con_inB (x : (Base p f)) : con (inB x) = x := by simp [inB,con_map]
@[simp] lemma con_u : con (u : (Surface p f)) = 0 := by simp [u,con_map]


lemma u_dvd (x : (Surface p f)) : u ∣ x ↔ con x = 0 := by
  constructor
  · rintro ⟨_,rfl⟩; simp
  intro h
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj (Ideal.primeCompl (center p f)) x
  apply (IsLocalization.map_units (Surface p f) b).dvd_mul_right.mp
  rw [e]
  obtain ⟨c, hc⟩ := X_dvd_iff.mpr (show constantCoeff a = 0 by rw [← con_map, ← e, map_mul, h, zero_mul])
  exact ⟨algebraMap (Polynomial (Base p f)) (Surface p f) c, by rw [hc, map_mul]; rfl⟩

lemma u_prime : Prime (u : (Surface p f)) := by
  have inj := IsLocalization.injective (Surface p f) (center p f).primeCompl_le_nonZeroDivisors
  refine ⟨(map_ne_zero_iff _ inj).mpr X_ne_zero, fun h => (h.map con).ne_zero con_u, ?_⟩
  intro a b; simp [u_dvd]

lemma p_prime : Prime (p.val : (Surface p f)) := by
  apply (Ideal.span_singleton_prime ?_).mp
  · have hp : Prime (p.val : (Base p f)[X]) := by simpa using prime_C_iff.mpr (Base.p_prime (p:=p) (f:=f))
    have h := IsLocalization.isPrime_of_isPrime_disjoint (Ideal.primeCompl (center p f)) (Surface p f) _
      ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
    rw [Ideal.map_span,Set.image_singleton,map_natCast] at h
    apply h
    rw [Set.disjoint_left]
    intro x hx hm
    apply hx
    have : (p.val : (Base p f)[X]) ∈ center p f := by
      apply Ideal.mem_comap.mpr
      rw [map_natCast]
      exact Base.p_not_unit
    exact (Ideal.span_singleton_le_iff_mem _).mpr this hm
  · intro h; apply (Base.p_prime (p:=p) (f:=f)).ne_zero; rw [← map_natCast con,h,map_zero]


lemma u_ndvd : ¬ u ∣ (p.val : (Surface p f)) := by
  rw [u_dvd,map_natCast]; exact Base.p_prime.ne_zero

lemma p_ndvd : ¬ (p.val : (Surface p f)) ∣ u :=
  mt (p_prime.irreducible.dvd_symm u_prime.irreducible) u_ndvd

lemma unit (x : (Surface p f)) : IsUnit x ↔ IsUnit (con x) := by
  refine ⟨fun h => h.map _, fun h => notMem_maximalIdeal.mp (fun hm => ?_)⟩
  apply notMem_maximalIdeal.mpr (h.map inB)
  obtain ⟨b,e⟩ := (u_dvd (inB (con x) - x)).mpr (by simp)
  rw [sub_eq_iff_eq_add.mp e]
  exact add_mem (Ideal.mul_mem_right _ _ u_prime.not_isUnit) hm

lemma maximal : maximalIdeal (Surface p f) = Ideal.span {(p.val : (Surface p f)), u} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro x hx
    obtain ⟨a,e⟩ := (Base.p_dvd (con x)).mpr (mt (unit x).mpr hx)
    obtain ⟨b,h⟩ := (u_dvd (x - (p.val : (Surface p f)) * inB a)).mpr (by simp [e])
    exact Ideal.mem_span_pair.mpr ⟨inB a,b,by rw [mul_comm b,← h]; ring⟩
  · rintro _ (rfl|h)
    · exact p_prime.not_isUnit
    rw [Set.mem_singleton_iff.mp h]
    exact u_prime.not_isUnit


lemma residue_card : 1 < Nat.card ((Surface p f) ⧸ maximalIdeal (Surface p f)) := by
  let : Field ((Surface p f) ⧸ maximalIdeal (Surface p f)) := Ideal.Quotient.field _
  have h (x : (Surface p f) ⧸ maximalIdeal (Surface p f)) : x ^ p.val ^ f.val = x := by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow,Ideal.Quotient.eq]
    apply mt (unit _).mp
    rw [map_sub,map_pow, ← Base.p_dvd]
    exact Base.mod_p _
  have := (powFixed_bound _ (one_lt_pow₀ p.prop.one_lt f.pos.ne') h).1
  exact Finite.one_lt_card

lemma exists_map (t : Ainf p) (ht : ‖W.ghost 0 t‖ < 1) :
    ∃ F : (Surface p f) →+* Ainf p, F u = t ∧ ∀ a, F (inB a) = Base.inc a := by
  let g := eval₂RingHom (Base.inc (f:=f)) t
  have h (y : (Ideal.primeCompl (center p f))) : IsUnit (g y.val) := by
    let a := constantCoeff y.val
    have hC : g (C a) = Base.inc a := by simp [g]
    have hX : g X = t := by simp [g]
    have d : X ∣ (y.val - C a) :=
      X_dvd_iff.mpr (by change constantCoeff (y.val - C a) = _; simp [a])
    have d' : g X ∣ g (y.val - C a) := by
      obtain ⟨c, hc⟩ := d
      exact ⟨g c, by rw [hc, map_mul]⟩
    rw [hX,map_sub,hC] at d'
    obtain ⟨b,e⟩ := d'
    rw [W.unit_ghost _ 0]
    have ha : ‖W.ghost 0 (Base.inc a)‖ = 1 :=
      (W.unit_ghost _ _).mp ((coeff_unit y).map _)


    rw [← ha]
    apply cp_norm_eq_of_sub_lt
    rw [ha,← map_sub,e,map_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (W.norm_ghost_le ..)).trans_lt ht
  refine ⟨IsLocalization.lift h, ?_, ?_⟩
  · rw [u,IsLocalization.lift_eq]; simp [g]
  · intro a; rw [inB,RingHom.comp_apply,IsLocalization.lift_eq]; simp [g]

end Surface

end Conjectures.Bsd.ErUpperMegaB.Spindle
