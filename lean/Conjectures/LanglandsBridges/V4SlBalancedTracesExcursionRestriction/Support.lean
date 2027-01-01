import Mathlib
namespace AR
open Ideal.Quotient

variable {k A V Y : Type} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [FiniteDimensional k A] [AddCommGroup V] [Module k V]

theorem residue (k : Type) [Field k] [IsAlgClosed k] [Algebra k A] [FiniteDimensional k A]
    (m : Ideal A) [m.IsMaximal] : ∃ χ : A →ₐ[k] k, ∀ a, χ a = 0 ↔ a ∈ m := by
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let φ : (A ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨φ.comp (Ideal.Quotient.mkₐ k m),fun a => ?_⟩
  change φ (Ideal.Quotient.mk m a) = 0 ↔ _
  rw [map_eq_zero_iff φ φ.injective,Ideal.Quotient.eq_zero_iff_mem]

theorem vanish (k : Type) [Field k] [IsAlgClosed k] [Algebra k A] [FiniteDimensional k A]
    (x : A) (hx : ∀ η : A →ₐ[k] k, η x = 0) : IsNilpotent x := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  rw [← mem_nilradical,IsArtinianRing.nilradical_eq_iInf,Submodule.mem_iInf]
  intro m
  obtain ⟨χ,hχ⟩ := residue k m.asIdeal
  exact (hχ _).mp (hx χ)

theorem idemZero (k : Type) [Field k] [IsAlgClosed k] [Algebra k A] [FiniteDimensional k A]
    (x : A) (he : IsIdempotentElem x) (hx : ∀ η : A →ₐ[k] k, η x = 0) : x = 0 := by
  obtain ⟨n,hn⟩ := vanish k x hx
  rw [← he.pow_succ_eq n,pow_succ,hn,zero_mul]

def Tag (χ : A →ₐ[k] k) (e : A) := IsIdempotentElem e ∧ ∀ η : A →ₐ[k] k, η e ≠ 0 ↔ η = χ

theorem idem (χ : A →ₐ[k] k) : ∃ e, Tag χ e := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  let p := fun η : A →ₐ[k] k => (⟨RingHom.ker η,RingHom.ker_isPrime η⟩ : PrimeSpectrum A)
  obtain ⟨e,he,hs⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
    (show IsClopen {p χ} from ⟨isClosed_discrete _,isOpen_discrete _⟩)
  refine ⟨e,he,fun η => ?_⟩
  have h : p η = p χ ↔ η e ≠ 0 := Set.ext_iff.mp hs (p η)
  rw [← h]
  refine ⟨fun hh => ?_,fun hh => by rw [hh]⟩
  apply AlgHom.ext
  intro a
  have hχ : a - algebraMap k A (χ a) ∈ (p χ).asIdeal := by
    change χ _ = 0
    simp
  rw [← hh] at hχ
  change η (a - algebraMap k A (χ a)) = 0 at hχ
  simpa [sub_eq_zero] using hχ

theorem primary {χ : A →ₐ[k] k} {e : A} (h : Tag χ e) : (by
    classical
    exact e*e=e ∧ (∀ η : A →ₐ[k] k, η e = if η = χ then 1 else 0) ∧
      ∀ a : A, (a - algebraMap k A (χ a)) ^ Module.finrank k A * e = 0) := by
  classical
  refine ⟨h.1,fun η => ?_,fun a => ?_⟩
  · split_ifs with he
    · exact (IsIdempotentElem.iff_eq_one_of_isUnit (isUnit_iff_ne_zero.mpr ((h.2 η).mpr he))).mp
        (h.1.map η)
    · exact not_ne_iff.mp (mt (h.2 η).mp he)
  · let b := a - algebraMap k A (χ a)
    obtain ⟨m,hm⟩ := vanish k (b*e) (by
      intro η
      rw [map_mul]
      by_cases hh : η e = 0
      · rw [hh,mul_zero]
      · rw [(h.2 η).mp hh]; simp [b])
    have hm' : b^(m+1)*e=0 := by
      simpa only [mul_pow,h.1.pow_succ_eq] using
        (show (b*e)^(m+1)=0 by rw [pow_succ,hm,zero_mul])
    let f := Algebra.lmul k A b
    have hz : e ∈ LinearMap.ker (f^(m+1)) := by
      rw [LinearMap.mem_ker]
      unfold f
      rw [← map_pow]
      exact hm'
    have he := Module.End.ker_pow_le_ker_pow_finrank f (m+1) hz
    rw [LinearMap.mem_ker] at he
    unfold f at he
    rw [← map_pow] at he
    exact he

theorem twist (τ : A ≃ₐ[k] A) (ht : Function.Involutive τ)
    (χ : A →ₐ[k] k) (e : A) (h : Tag χ e) : Tag (χ.comp τ.toAlgHom) (τ e) := by
  refine ⟨h.1.map τ,fun η => ?_⟩
  change (η.comp τ.toAlgHom) e ≠ 0 ↔ _
  rw [h.2]
  constructor
  · rintro rfl
    exact AlgHom.ext fun x => (congrArg η (ht x)).symm
  · rintro rfl
    exact AlgHom.ext fun x => congrArg χ (ht x)

theorem splitTag (χ ξ : A →ₐ[k] k) (e d : A) (he : Tag χ e) (hd : Tag ξ d) :
    (d=e ∧ ξ=χ) ∨ (e*d=0 ∧ ξ≠χ) := by
  classical
  have hi := (primary he).2.1
  have hj := (primary hd).2.1
  by_cases h : ξ=χ
  · subst ξ
    have hh : d*(1-e)=0 := idemZero k _ (hd.1.mul he.1.one_sub) (by
      intro η; rw [map_mul,map_sub,map_one,hi,hj]; split <;> simp)
    have hk : e*(1-d)=0 := idemZero k _ (he.1.mul hd.1.one_sub) (by
      intro η; rw [map_mul,map_sub,map_one,hi,hj]; split <;> simp)
    exact Or.inl ⟨by linear_combination hh - hk,rfl⟩
  · refine Or.inr ⟨idemZero k _ (he.1.mul hd.1) ?_,h⟩
    intro η
    rw [map_mul,hi,hj]
    split_ifs with h₁ h₂
    · exact (h (h₂.symm.trans h₁)).elim
    all_goals simp
end AR


namespace AR

variable {k A V Y : Type} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [FiniteDimensional k A] [AddCommGroup V] [Module k V]

theorem support (test : Y → A) (c : Y → k) (R : A →ₐ[k] Module.End k V) (f : V)
    (hn : ∀ y, ∃ m : ℕ, 0 < m ∧ ((R (test y) - c y • (1 : Module.End k V)) ^ m) f = 0)
    (t : A) (ht : R t f ≠ 0) :
    ∃ χ : A →ₐ[k] k, (∀ y, χ (test y) = c y) ∧ (∀ b, b*t=0 → χ b = 0) := by
  let v := R t f
  let I : Ideal A :=
    { toAddSubmonoid := (LinearMap.ker ((LinearMap.applyₗ (R := k) (M₂ := V) v).comp R.toLinearMap)).toAddSubmonoid
      smul_mem' := by
        intro x y hy
        change R (x*y) v = 0
        rw [map_mul,mul_apply_eq_comp,show R y v = 0 from hy,map_zero] }
  have hnI : I ≠ ⊤ := by
    intro h
    have h1 : (1:A) ∈ I := by rw [h]; exact Submodule.mem_top
    change R 1 v = 0 at h1
    rw [map_one] at h1
    exact ht h1
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal I hnI
  obtain ⟨χ,hχ⟩ := residue k m
  have hv (b : A) (hb : R b v = 0) : χ b = 0 := (hχ b).mpr (hle hb)
  refine ⟨χ,fun y => ?_,fun b hb => hv b ?_⟩
  · obtain ⟨n,_,hn'⟩ := hn y
    let a := test y - algebraMap k A (c y)
    have ha : R (a^n) f = 0 := by
      unfold a
      rw [map_pow,map_sub,R.commutes,Algebra.algebraMap_eq_smul_one]
      exact hn'
    have h := hv (a^n) (by
      unfold v
      rw [← mul_apply_eq_comp,← map_mul,mul_comm, map_mul,mul_apply_eq_comp,ha,map_zero])
    rw [map_pow] at h
    have hz := eq_zero_of_pow_eq_zero h
    unfold a at hz
    rw [map_sub,χ.commutes,Algebra.algebraMap_self_apply] at hz
    exact sub_eq_zero.mp hz
  · unfold v
    rw [← mul_apply_eq_comp,← map_mul,hb,map_zero]
    rfl

theorem restore (test : Y → A) (c : Y → k) (R : A →ₐ[k] Module.End k V) (f : V)
    (hn : ∀ y, ∃ m : ℕ, 0 < m ∧ ((R (test y) - c y • (1 : Module.End k V)) ^ m) f = 0)
    (q : A) (hq : q*q=q) (hq' : ∀ χ : A →ₐ[k] k, (∀ y, χ (test y) = c y) → χ q = 1) :
    R q f = f := by
  have h : R (1-q) f = 0 := by
    by_contra hne
    obtain ⟨χ,he,hχ⟩ := support test c R f hn _ hne
    have hh := hχ q (by rw [mul_sub,mul_one,hq,sub_self])
    exact one_ne_zero ((hq' χ he).symm.trans hh)
  rw [map_sub,map_one,LinearMap.sub_apply,sub_eq_zero] at h
  exact h.symm

theorem act (R : A →ₐ[k] Module.End k V) (χ : A →ₐ[k] k) (e : A) (he : Tag χ e) (x : V) :
    R e (R e x) = R e x ∧
      ∀ a : A, ((R a - χ a • (1 : Module.End k V)) ^ Module.finrank k A) (R e x) = 0 := by
  refine ⟨by rw [← mul_apply_eq_comp,← map_mul,he.1.eq],fun a => ?_⟩
  have hh := congrArg R ((primary he).2.2 a)
  rw [map_mul,map_pow,map_sub,R.commutes,Algebra.algebraMap_eq_smul_one,map_zero] at hh
  rw [← mul_apply_eq_comp,hh]
  rfl

end AR
