import Mathlib

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
open Filter Topology PowerSeries
noncomputable section

variable {k K : Type} [Field k] [NormedField K]

abbrev inc (k : Type) [Field k] := algebraMap (PowerSeries k) (LaurentSeries k)
abbrev coord (k : Type) [Field k] : LaurentSeries k := inc k X
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
open PowerSeries
noncomputable section
variable {k R : Type} [Field k] [CommRing R]

variable (φ : Polynomial k →+* R) {n : ℕ} (hn : φ Polynomial.X ^ n = 0)

include hn in
theorem truncated (p : Polynomial k) : φ ((p : PowerSeries k).trunc n) = φ p := by
  have h : Polynomial.X^n ∣ (p : PowerSeries k).trunc n - p := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro d hd
    rw [Polynomial.coeff_sub,coeff_trunc,ite_eq_left hd,Polynomial.coeff_coe,sub_self]
  obtain ⟨q,hq⟩ := h
  rw [← sub_eq_zero,← map_sub,hq,map_mul,map_pow,hn,zero_mul]

def nilEval (hn : φ Polynomial.X ^ n = 0) : PowerSeries k →+* R where
  toFun x := φ (x.trunc n)
  map_zero' := by simp
  map_one' := by simpa using truncated φ hn 1
  map_add' x y := by rw [map_add,map_add]
  map_mul' x y := by
    have h := truncated φ hn (x.trunc n * y.trunc n)
    rw [Polynomial.coe_mul,trunc_trunc_mul_trunc,map_mul φ] at h
    exact h
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
open PowerSeries
noncomputable section
variable {k R : Type} [Field k] [CommRing R]

variable (I : Ideal R) (φ : Polynomial k →+* R) (h : φ Polynomial.X ∈ I)
def reduce (n : ℕ) := (Ideal.Quotient.mk (I^n)).comp φ

include h in
theorem nilpotent_mod (n : ℕ) : reduce I φ n Polynomial.X ^ n = 0 := by
  rw [reduce,RingHom.comp_apply,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow h _

def residueEval (h : φ Polynomial.X ∈ I) (n : ℕ) :=
  nilEval (reduce I φ n) (nilpotent_mod I φ h n)

include h in
theorem compatibility {m n : ℕ} (hm : m ≤ n) :
    (Ideal.Quotient.factorPow I hm).comp (residueEval I φ h n) = residueEval I φ h m := by
  apply RingHom.ext
  intro x
  change reduce I φ m (x.trunc n) = reduce I φ m (x.trunc m)
  rw [← truncated _ (nilpotent_mod I φ h m) (x.trunc n),trunc_trunc_of_le x hm]

def adicEval [IsAdicComplete I R] (h : φ Polynomial.X ∈ I) :=
  IsAdicComplete.liftRingHom I (residueEval I φ h) (fun e => compatibility I φ h e)
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
open PowerSeries
noncomputable section
variable {k R : Type} [Field k] [CommRing R]

theorem extend_poly (I : Ideal R) [IsAdicComplete I R] (φ : Polynomial k →+* R)
    (h : φ Polynomial.X ∈ I) (p : Polynomial k) :
    adicEval I φ h p = φ p := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  rw [SModEq.sub_mem,Ideal.smul_top_eq_map]
  simp only [Algebra.algebraMap_self,Ideal.map_id]
  apply (Ideal.Quotient.eq (I := I^n)).mp
  rw [adicEval,IsAdicComplete.mk_liftRingHom]
  exact truncated _ (nilpotent_mod I φ h n) p

variable (I : Ideal R) [IsAdicComplete I R] (j : k →+* R) (u : R) (hu : u ∈ I)
def develop (hu : u ∈ I) : PowerSeries k →+* R :=
  adicEval I (Polynomial.eval₂RingHom j u) (by simpa using hu)

theorem develop_X : develop I j u hu X = u := by
  rw [← Polynomial.coe_X,develop,extend_poly]
  simp

theorem develop_C (a : k) : develop I j u hu (C a) = j a := by
  rw [← Polynomial.coe_C,develop,extend_poly]
  simp
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
open PowerSeries
noncomputable section
variable {k R : Type} [Field k] [CommRing R]

variable [IsDomain R]
theorem series_injective (f : PowerSeries k →+* R) (hx : f X ≠ 0) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro p hp
  by_contra hn
  have h : IsUnit p.divXPowOrder := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    exact constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hn
  apply (mul_ne_zero (pow_ne_zero p.order.toNat hx) (h.map f).ne_zero)
  rw [← map_pow,← map_mul,X_pow_order_mul_divXPowOrder,hp]

variable (I : Ideal R) [IsAdicComplete I R] (j : k →+* R) (u : R)
  (hu : u ∈ I) (hn : u ≠ 0) (hg : Ideal.span {u} = I)
  (hs : Function.Surjective ((Ideal.Quotient.mk I).comp j))

omit [IsDomain R] in
include hg hs in
theorem series_surjective : Function.Surjective (develop I j u hu) := by
  let J : Ideal (PowerSeries k) := Ideal.span {X}
  have h : J.map (develop I j u hu) = I := by
    unfold J
    rw [Ideal.map_span,Set.image_singleton,develop_X,hg]
  have hh : IsHausdorff (J.map (develop I j u hu)) R := by rw [h]; infer_instance
  apply surjective_of_mk_map_comp_surjective (I := J)
  rw [h]
  intro y
  obtain ⟨x,rfl⟩ := hs y
  exact ⟨C x,by rw [RingHom.comp_apply,develop_C]; rfl⟩

def coordinate (hn : u ≠ 0) (hg : Ideal.span {u} = I)
    (hs : Function.Surjective ((Ideal.Quotient.mk I).comp j)) :
    PowerSeries k ≃+* R :=
  RingEquiv.ofBijective (develop I j u hu)
    ⟨series_injective _ (by rw [develop_X]; exact hn),series_surjective I j u hu hg hs⟩
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
noncomputable section
open Polynomial IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Finite (ResidueField R)]
  [IsAdicComplete (maximalIdeal R) R] (p : ℕ) [Fact p.Prime] [CharP R p]


omit [IsAdicComplete (maximalIdeal R) R] in
theorem residue_power (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [Finite (ResidueField R)]
    [CharP R p] : ∃ n : ℕ, Nat.card (ResidueField R) = p^n := by
  let _ := Fintype.ofFinite (ResidueField R)
  let _ : CharP (ResidueField R) p :=
    CharP.of_ringHom_of_ne_zero (residue R) p (Fact.out : p.Prime).ne_zero
  obtain ⟨n,_,hn⟩ := FiniteField.card (ResidueField R) p
  exact ⟨n,Nat.card_eq_fintype_card.trans hn⟩

include p in
theorem unique_digit (x : ResidueField R) :
    ∃! a : R, a ^ (Nat.card (ResidueField R)) = a ∧ residue R a = x := by
  let _ := Fintype.ofFinite (ResidueField R)
  have hq : 1 < (Nat.card (ResidueField R)) := Finite.one_lt_card
  obtain ⟨n,hn⟩ := residue_power p R
  have hp : ((Nat.card (ResidueField R)) : R) = 0 := by
    have hn' : n ≠ 0 := by intro h; rw [hn,h,pow_zero] at hq; exact lt_irrefl _ hq
    rw [hn,Nat.cast_pow,CharP.cast_eq_zero R p,zero_pow hn']
  let f : Polynomial R := X^(Nat.card (ResidueField R))-X
  have hm : f.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
  have hd (a : R) : IsUnit (f.derivative.eval a) := by
    rw [show f = X^(Nat.card (ResidueField R))-X from rfl,Polynomial.derivative_sub,derivative_X_pow,hp]
    simp
  have he (a : R) : f.eval a = a^(Nat.card (ResidueField R)) - a := by simp [f]
  obtain ⟨b,rfl⟩ := residue_surjective x
  have hb : f.eval b ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff,he,map_sub,map_pow,Nat.card_eq_fintype_card,FiniteField.pow_card,sub_self]
  obtain ⟨a,ha,hab⟩ := HenselianRing.is_henselian f hm b hb ((hd b).map (Ideal.Quotient.mk (maximalIdeal R)))
  have hh : residue R a = residue R b := by rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff]; exact hab
  change f.eval a = 0 at ha
  refine ⟨a,⟨sub_eq_zero.mp ((he a).symm.trans ha),hh⟩,?_⟩
  rintro z ⟨hz,hzb⟩
  apply eq_of_eval_eq_zero_of_not_isUnit_sub _ ha _ (hd z)
  · rw [he,hz,sub_self]
  change z - a ∈ maximalIdeal R
  rw [← residue_eq_zero_iff,map_sub,hzb,hh,sub_self]
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
noncomputable section
open Polynomial IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Finite (ResidueField R)]
  [IsAdicComplete (maximalIdeal R) R] (p : ℕ) [Fact p.Prime] [CharP R p]


def digit (x : ResidueField R) : R := (unique_digit p x).choose

theorem digit_spec (x : ResidueField R) : digit p x ^ (Nat.card (ResidueField R)) = digit p x ∧ residue R (digit p x) = x :=
  (unique_digit p x).choose_spec.1

theorem digit_eq (x : ResidueField R) (a : R) (ha : a ^ (Nat.card (ResidueField R)) = a) (hr : residue R a = x) :
    digit p x = a := ((unique_digit p x).choose_spec.2 a ⟨ha,hr⟩).symm

def coefficientField (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [Finite (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R] [CharP R p] : ResidueField R →+* R where
  toFun := digit p
  map_zero' := digit_eq p 0 0 (zero_pow (ne_of_gt (Nat.card_pos))) (map_zero _)
  map_one' := digit_eq p 1 1 (one_pow _) (map_one _)
  map_add' x y := by
    apply digit_eq
    · obtain ⟨n,hn⟩ := residue_power p R
      rw [hn,add_pow_expChar_pow,← hn,(digit_spec p x).1,(digit_spec p y).1]
    rw [map_add,(digit_spec p x).2,(digit_spec p y).2]
  map_mul' x y := by
    apply digit_eq
    · rw [mul_pow,(digit_spec p x).1,(digit_spec p y).1]
    rw [map_mul,(digit_spec p x).2,(digit_spec p y).2]

theorem coefficient_surjective :
    Function.Surjective ((Ideal.Quotient.mk (maximalIdeal R)).comp (coefficientField p R)) :=
  fun x => ⟨x,(digit_spec p x).2⟩
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
