import Mathlib

section
namespace HypFib

theorem connected_domain (A : Type) [CommRing A] [Nontrivial A] [IsNoetherianRing A]
    (hc : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hl : ∀ (m : Ideal A), m.IsMaximal → ∀ a b : A, a * b = 0 →
      (∀ n : ℕ, a ∈ m ^ n) ∨ (∀ n : ℕ, b ∈ m ^ n)) : IsDomain A := by
  suffices h : NoZeroDivisors A from @NoZeroDivisors.to_isDomain A _ _ h
  constructor
  intro a b hab
  let I : Ideal A := (Submodule.span A ({a} : Set A)).annihilator
  have hI (x : A) : x ∈ I ↔ x * a = 0 := Submodule.mem_annihilator_span_singleton a x
  have hsup : I ⊔ I.annihilator = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨hi, hj⟩ := sup_le_iff.mp hle
    have hu (x : A) (hx : ∀ n : ℕ, x ∈ m ^ n) : ∃ r : m, (r : A) * x = x := by
      apply (Ideal.mem_iInf_smul_pow_eq_bot_iff m x).mp
      rw [Submodule.mem_iInf]
      intro i
      rw [smul_eq_mul, Ideal.mul_top]
      exact hx i
    have hsmall : I ≤ m • I := by
      intro x hx
      rcases hl m hm x a ((hI x).mp hx) with h | h
      · obtain ⟨r, hr⟩ := hu x h
        exact hr ▸ (show (r : A) * x ∈ m • I from Ideal.mul_mem_mul r.property hx)
      · obtain ⟨r, hr⟩ := hu a h
        have hr' : 1 - (r : A) ∈ I := (hI _).mpr (by rw [sub_mul, one_mul, hr, sub_self])
        exact False.elim (hm.ne_top (m.eq_top_iff_one.mpr
          (by simpa using m.add_mem (hi hr') r.property)))
    obtain ⟨r, hr, hh⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
      m I (IsNoetherian.noetherian I) hsmall
    have hJ : 1 - r ∈ I.annihilator := by
      apply Submodule.mem_annihilator.mpr
      intro x hx
      rw [sub_smul, one_smul, hh x hx, sub_self]
    exact hm.ne_top (m.eq_top_iff_one.mpr (by simpa using m.add_mem (hj hJ) hr))
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
    (show (1 : A) ∈ I ⊔ I.annihilator by rw [hsup]; exact Submodule.mem_top)
  have he : u * u = u := by
    have hz : v * u = 0 := Submodule.mem_annihilator.mp hv u hu
    simpa only [add_mul, hz, add_zero, one_mul] using congrArg (· * u) huv
  rcases hc u he with h | h
  · subst u
    rw [zero_add] at huv
    subst v
    right
    simpa using Submodule.mem_annihilator.mp hv b ((hI b).mpr (by rw [mul_comm, hab]))
  · subst u
    left
    simpa using (hI 1).mp hu

end HypFib
end

section
namespace HypFib

theorem lift_zero_product {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FormallySmooth k A]
    (f : B →ₐ[k] A) (hf : Function.Surjective f) (a b : A) (hab : a * b = 0)
    (n : ℕ) (hn : n ≠ 0) :
    ∃ p q : B, f p = a ∧ f q = b ∧ p * q ∈ (RingHom.ker f) ^ n := by
  let I := RingHom.ker f
  let π := Ideal.Quotient.mk (I ^ n)
  let g : (B ⧸ I ^ n) →ₐ[k] A := Ideal.Quotient.liftₐ (I ^ n) f
    (fun _ hx => RingHom.mem_ker.mp (Ideal.pow_le_self hn hx))
  have hπ (x : B) : g (π x) = f x := rfl
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨y, rfl⟩ := hf x
    exact ⟨π y, hπ y⟩
  have hk : IsNilpotent (RingHom.ker g) := by
    have hle : RingHom.ker g ≤ I.map π := by
      intro x hx
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.mem_map_of_mem π (show y ∈ I from hx)
    refine ⟨n, le_bot_iff.mp ?_⟩
    refine (Ideal.pow_right_mono hle n).trans ?_
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k A) g hg hk
  have hs (x : A) : g (s x) = x := Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ x
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (s a)
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (s b)
  refine ⟨p, q, (congrArg g hp).trans (hs a), (congrArg g hq).trans (hs b), ?_⟩
  change p * q ∈ I ^ n
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, hp, hq, ← map_mul, hab, map_zero]

end HypFib
end

section
namespace HypFib
open MvPolynomial

theorem centred_presentation (k A : Type) [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) (hm : m.IsMaximal) :
    ∃ f : MvPolynomial m k →ₐ[k] A, Function.Surjective f ∧
      RingHom.ker f ≤ idealOfVars m k ∧ (idealOfVars m k).map f ≤ m := by
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  let ι : (A ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  let φ : A →ₐ[k] k := ι.comp (Ideal.Quotient.mkₐ k m)
  have hφ (x : A) : φ x = 0 ↔ x ∈ m := by
    change ι (Ideal.Quotient.mk m x) = 0 ↔ _
    have hi : Function.Injective ι := ι.injective
    rw [← map_zero ι, hi.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  let f : MvPolynomial m k →ₐ[k] A := aeval (fun i : m => (i : A))
  have hf (i : m) : f (X i) = i.val := aeval_X _ _
  have hfC (a : k) : f (C a) = algebraMap k A a := aeval_C _ _
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x
    have hx : x - algebraMap k A (φ x) ∈ m := by
      rw [← hφ, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
    exact ⟨X (⟨_, hx⟩ : m) + C (φ x), by rw [map_add, hf, hfC]; exact sub_add_cancel _ _⟩
  · let J := idealOfVars m k
    have hh (p : MvPolynomial m k) : p - C (φ (f p)) ∈ J := by
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [hfC, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
        exact J.zero_mem
      | add p q hp hq =>
        rw [map_add, map_add, map_add, add_sub_add_comm]
        exact J.add_mem hp hq
      | mul_X p i _ =>
        rw [map_mul, map_mul, hf, (hφ _).mpr i.property, mul_zero, map_zero, sub_zero]
        exact J.mul_mem_left p (Ideal.subset_span (Set.mem_range_self i))
    intro p hp
    have he : f p = 0 := RingHom.mem_ker.mp hp
    simpa only [he, map_zero, sub_zero] using hh p
  · rw [Ideal.map_le_iff_le_comap]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (Ideal.mem_comap.mpr (show f (X i) ∈ m by rw [hf]; exact i.property))

end HypFib
end

section
namespace HypFib
open MvPolynomial
variable {σ k : Type} [Field k]

theorem order_iff (p : MvPolynomial σ k) (n : ℕ) :
    p ∈ idealOfVars σ k ^ n ↔ n ≤ (p : MvPowerSeries σ k).order := by
  rw [mem_pow_idealOfVars_iff']
  constructor
  · intro h
    exact MvPowerSeries.nat_le_order (fun d hd => by rw [coeff_coe, h d hd])
  · intro h d hd
    rw [← coeff_coe]
    exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) h)

theorem vars_product (p q : MvPolynomial σ k) (i j : ℕ)
    (h : p * q ∈ idealOfVars σ k ^ (i + j)) :
    p ∈ idealOfVars σ k ^ i ∨ q ∈ idealOfVars σ k ^ j := by
  rw [order_iff, coe_mul, MvPowerSeries.order_mul, Nat.cast_add] at h
  rw [order_iff, order_iff]
  by_contra! h'
  exact (ENat.add_lt_add h'.1 h'.2).not_ge h

end HypFib
end

section
namespace HypFib
open MvPolynomial

theorem geometricDomain (k A : Type) [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.Smooth k A] [Nontrivial A]
    (hc : ∀ e : A, e * e = e → e = 0 ∨ e = 1) : IsDomain A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  apply connected_domain A hc
  intro m hm a b hab
  obtain ⟨f, hf, hker, hmap⟩ := centred_presentation k A m hm
  have descend (x : MvPolynomial m k) (n : ℕ) (hx : x ∈ idealOfVars m k ^ n) :
      f x ∈ m ^ n := by
    have h := Ideal.mem_map_of_mem f hx
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono hmap n h
  by_contra! h
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  obtain ⟨p, q, hp, hq, hpq⟩ := lift_zero_product f hf a b hab (i + (j+1)) (Nat.succ_ne_zero _)
  rcases vars_product p q i (j+1) (Ideal.pow_right_mono hker _ hpq) with h | h
  · exact hi (hp ▸ descend p i h)
  · exact hj (hq ▸ descend q j (Ideal.pow_le_pow_right (Nat.le_succ j) h))

end HypFib
end

theorem Conjectures.LanglandsBridges.V4ConnectedHopfDomain : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [HopfAlgebra k A],
    Algebra.Smooth k A → (∀ e : A, e * e = e → e = 0 ∨ e = 1) → IsDomain A) := by
  intro k hk hkc A hA hHopf hs hc
  have : Nontrivial A := domain_nontrivial (Bialgebra.counitAlgHom k A)
    (map_zero _) (map_one _)
  exact HypFib.geometricDomain k A hc
