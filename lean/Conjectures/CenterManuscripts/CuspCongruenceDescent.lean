import Mathlib

open Polynomial
namespace CuspReduction
noncomputable section
variable (F : Polynomial ℤ) (p : ℕ) [Fact p.Prime]

theorem killed (h : ℤ[X]) (e : h.map (algebraMap ℤ (ZMod p)) = 0) :
    C (p:ℤ) ∣ h := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have q := congrArg (fun f : (ZMod p)[X] => f.coeff i) e
  simpa [coeff_map] using q

theorem nonzero (prim : F.IsPrimitive) :
    IsUnit (((algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))).comp
      (mapRingHom (algebraMap ℤ (ZMod p)))) F) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  have e := RatFunc.algebraMap_injective (ZMod p) (h.trans (map_zero _).symm)
  have z := Int.isUnit_iff.mp (prim _ (killed p F e))
  have hp := (Fact.out (p:=p.Prime)).two_le
  omega

def reduce (prim : F.IsPrimitive) : Localization.Away F →+* RatFunc (ZMod p) :=
  IsLocalization.Away.lift F (nonzero F p prim)

theorem ker (prim : F.IsPrimitive) (u : Localization.Away F) (h : reduce F p prim u = 0) :
    (p : Localization.Away F) ∣ u := by
  obtain ⟨n,a,eq⟩ := IsLocalization.Away.surj F u
  have eq' := congrArg (reduce F p prim) eq
  rw [map_mul,h,zero_mul] at eq'
  unfold reduce at eq'
  rw [IsLocalization.Away.lift_eq] at eq'
  have e := RatFunc.algebraMap_injective (ZMod p) (eq'.symm.trans (map_zero _).symm)
  obtain ⟨b,hb⟩ := killed p a e
  rw [← ((IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away F) F).pow n).dvd_mul_right,eq,hb]
  rw [map_mul]
  exact ⟨algebraMap ℤ[X] (Localization.Away F) b,by simp⟩

theorem modroot (prim : F.IsPrimitive) (u : Localization.Away F) (h : ℤ[X])
    (q : (p:Localization.Away F) ∣ aeval u h) :
    aeval (reduce F p prim u) (h.map (algebraMap ℤ (ZMod p))) = 0 := by
  obtain ⟨b,hb⟩ := q
  have r := congrArg (reduce F p prim) hb
  rw [aeval_def,hom_eval₂,map_mul,map_natCast] at r
  have z : (p : RatFunc (ZMod p)) = 0 := by
    simpa using congrArg (RatFunc.C (K:=ZMod p)) (ZMod.natCast_self p)
  rw [z,zero_mul,RingHom.ext_int ((reduce F p prim).comp (algebraMap ℤ (Localization.Away F))) (algebraMap ℤ (RatFunc (ZMod p)))] at r
  rw [aeval_map_algebraMap,aeval_def]
  exact r

theorem substitution (prim : F.IsPrimitive) (u : Localization.Away F) :
    ∃ (q : ℤ[X]) (v : Localization.Away F), aeval v q = u ∧
      ∀ h : ℤ[X], (p : Localization.Away F) ∣ aeval u h → C (p:ℤ) ∣ h.comp q := by
  by_cases h : ∃ c, reduce F p prim u = RatFunc.C c
  · obtain ⟨c,hc⟩ := h
    have hzero : reduce F p prim (u-(c.val:Localization.Away F)) = 0 := by
      rw [map_sub,hc,map_natCast,sub_eq_zero]
      simpa only [map_natCast] using congrArg (RatFunc.C (K:=ZMod p)) (ZMod.natCast_zmod_val c).symm
    obtain ⟨v,hv⟩ := ker F p prim _ hzero
    refine ⟨C (c.val:ℤ)+C (p:ℤ)*X,v,?_,?_⟩
    · simp only [map_add, map_mul, aeval_C, aeval_X,map_natCast]
      exact (add_comm _ _).trans (eq_sub_iff_add_eq.mp hv.symm)
    intro f hf
    apply killed p
    have e := modroot F p prim u f hf
    rw [hc,← RatFunc.algebraMap_eq_C,aeval_def,eval₂_at_apply] at e
    have g := RatFunc.C_injective (show RatFunc.C (eval c (f.map (algebraMap ℤ (ZMod p)))) =
        RatFunc.C (0:ZMod p) from e.trans (map_zero _).symm)
    rw [map_comp]
    rw [Polynomial.map_add, Polynomial.map_mul, map_C, map_C, map_natCast (algebraMap ℤ (ZMod p)), map_natCast (algebraMap ℤ (ZMod p)),
      ZMod.natCast_self, ZMod.natCast_zmod_val, map_zero, zero_mul, add_zero, comp_C,g,map_zero]
  · refine ⟨X,u,aeval_X _,?_⟩
    intro f hf
    rw [comp_X]
    apply killed p
    by_contra n
    exact RatFunc.transcendental_of_ne_C _ h ⟨_,n,modroot F p prim u f hf⟩

theorem choose (prim : F.IsPrimitive) (nz : F ≠ 0) (M : ℕ) (hm : 0 < M)
    (u : Localization.Away F) :
    ∃ a : ℤ, ∀ f : ℤ[X], (M:Localization.Away F) ∣ aeval u f → (M:ℤ) ∣ f.eval a := by
  letI := IsLocalization.Away.isDomain (Localization.Away F) nz
  induction M using Nat.strong_induction_on generalizing u with
  | ind M ih =>
    by_cases one : M = 1
    · exact ⟨0,fun f _ => by simp [one]⟩
    obtain ⟨l,hl,k,hk⟩ := Nat.exists_prime_and_dvd one
    have lt : k < M := by
      have := hl.two_le
      have : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
      nlinarith
    have pos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
    haveI : Fact l.Prime := ⟨hl⟩
    obtain ⟨q,v,hq,hv⟩ := substitution F l prim u
    obtain ⟨a,ha⟩ := ih k lt pos v
    refine ⟨q.eval a,?_⟩
    intro f hf
    rw [hk,Nat.cast_mul] at hf
    obtain ⟨g,hg⟩ := hv f (dvd_trans (dvd_mul_right _ _) hf)
    have lne : (l : Localization.Away F) ≠ 0 := by
      have hle : Submonoid.powers F ≤ nonZeroDivisors ℤ[X] := by
        rintro x ⟨n,rfl⟩
        exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n nz)
      have he := IsLocalization.injective (Localization.Away F) hle
      intro z
      have z' : (l:ℤ[X]) = 0 := he (by simpa using z)
      exact (Nat.cast_ne_zero.mpr hl.ne_zero) z'
    have hgg := congrArg (aeval v) hg
    rw [aeval_comp,hq,map_mul,aeval_C,map_natCast] at hgg
    rw [hgg] at hf
    obtain ⟨w,hw⟩ := hf
    rw [mul_assoc] at hw
    obtain ⟨b,hb⟩ := ha g ⟨w,mul_left_cancel₀ lne hw⟩
    rw [hk,Nat.cast_mul,← eval_comp,hg,eval_mul,eval_C,hb]
    exact ⟨b,(mul_assoc _ _ _).symm⟩

end
end CuspReduction

theorem Conjectures.CenterManuscripts.CuspCongruenceDescent : (
by
  classical
  exact ∀ (F : Polynomial ℤ), F.IsPrimitive → F ≠ 0 → ∀ (M : ℕ), 0 < M → ∀ (H : Finset (Polynomial ℤ)) (u : Localization.Away F), (∀ h ∈ H, (M : Localization.Away F) ∣ Polynomial.eval₂ (algebraMap ℤ (Localization.Away F)) u h) → ∃ a : ℤ, ∀ h ∈ H, (M : ℤ) ∣ Polynomial.eval a h
) := by
  intro F prim nz M hm H u hu
  obtain ⟨a,ha⟩ := CuspReduction.choose F prim nz M hm u
  exact ⟨a,fun f hf => ha f (hu f hf)⟩
