import Mathlib

section
/- Affine points and first-order tangents for the complementary pair stabilizer.
   The parameter index type is arbitrary finite, and the field characteristic
   is unrestricted. -/

noncomputable section
namespace CPMS
open MvPolynomial

variable {k σ : Type} [Field k]

def affinePoint (A : Ideal (MvPolynomial σ k)) (p : σ → k) : Prop :=
  ∀ f ∈ A, eval p f = 0

def affineTangent [Fintype σ] (A : Ideal (MvPolynomial σ k)) (p : σ → k) :
    Submodule k (σ → k) :=
  Submodule.span k {Y : σ → k | ∀ f ∈ A,
    (∑ i, eval p (pderiv i f) * Y i) = 0}

end CPMS
end
end

section
/- Two homomorphisms inverse to first order at a pair of primes give
   equality of heights. Indeed the closed fibers have height zero by
   Nakayama's lemma. If one of the rings is reduced, the other has no
   nilpotents surviving at the given prime, by Krull intersection. -/

noncomputable section
namespace CPMS.AffineProof

variable {B S : Type} [CommRing B] [CommRing S]

def FirstInverse (m : Ideal B) (n : Ideal S) : Prop :=
  ∃ (q : B →+* S) (u : S →+* B), m = n.comap q ∧ n = m.comap u ∧
    (∀ x, x - u (q x) ∈ m ^ 2) ∧ (∀ y, y - q (u y) ∈ n ^ 2)

theorem minimal_of_generating_mod_sq [IsNoetherianRing B]
    (m J : Ideal B) [m.IsPrime] (hJ : J ≤ m) (h : m ≤ J ⊔ m ^ 2) :
    m ∈ J.minimalPrimes := by
  rw [pow_two] at h
  obtain ⟨r, hr, hrm⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := m) (P := m) (N := J) m.fg_of_isNoetherianRing le_rfl h
  refine ⟨⟨inferInstance, hJ⟩, ?_⟩
  intro P hP hPm x hx
  have hnr : r ∉ P := by
    intro hrP
    apply Ideal.one_notMem m
    simpa only [sub_sub_cancel] using m.sub_mem (hPm hrP) hr
  have hprod : r * x ∈ P := hP.2 (hrm (Submodule.smul_mem_pointwise_smul x r m hx))
  exact (hP.1.mem_or_mem hprod).resolve_left hnr

theorem quotient_height_zero {m J : Ideal B} (h : m ∈ J.minimalPrimes) :
    (m.map (Ideal.Quotient.mk J)).height = 0 := by
  rw [Ideal.minimalPrimes_eq_comap] at h
  obtain ⟨P, hP, rfl⟩ := h
  rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  let : P.IsPrime := hP.1.1
  exact Ideal.height_eq_zero_iff.mpr hP

theorem comparison [IsNoetherianRing B] [IsNoetherianRing S]
    {m : Ideal B} {n : Ideal S} [m.IsPrime] [n.IsPrime]
    (q : B →+* S) (u : S →+* B) (hm : m = n.comap q) (hn : n = m.comap u)
    (h : ∀ x, x - u (q x) ∈ m ^ 2) : m.height ≤ n.height := by
  have hmin : m ∈ (n.map u).minimalPrimes := by
    apply minimal_of_generating_mod_sq _ _ (Ideal.map_le_iff_le_comap.mpr hn.le)
    intro x hx
    have hq : q x ∈ n := Ideal.mem_comap.mp (hm.le hx)
    exact Submodule.mem_sup.mpr
      ⟨u (q x), Ideal.mem_map_of_mem u hq, x - u (q x), h x, add_sub_cancel _ _⟩
  let : Algebra S B := u.toAlgebra
  let : m.LiesOver n := ⟨hn⟩
  have hz : (m.map (Ideal.Quotient.mk (n.map (algebraMap S B)))).height = 0 :=
    quotient_height_zero hmin
  simpa only [hz, add_zero] using Ideal.height_le_height_add_of_liesOver n m

theorem FirstInverse.height_eq [IsNoetherianRing B] [IsNoetherianRing S]
    {m : Ideal B} {n : Ideal S} [m.IsPrime] [n.IsPrime]
    (h : FirstInverse m n) : m.height = n.height := by
  obtain ⟨q, u, hm, hn, h₁, h₂⟩ := h
  exact le_antisymm (comparison q u hm hn h₁) (comparison u q hn hm h₂)

theorem raises_order (m : Ideal B) (e : B →+* B) (h : ∀ x, x - e x ∈ m ^ 2)
    (d : ℕ) {x : B} (hx : x ∈ m ^ d) : x - e x ∈ m ^ (d + 1) := by
  induction d generalizing x with
  | zero =>
    rw [zero_add, pow_one]
    exact Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0) (h x)
  | succ d ih =>
    rw [pow_succ] at hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [smul_eq_mul, map_mul]
      have he : e a ∈ m ^ d := by
        have hle : m ^ (d + 1) ≤ m ^ d := Ideal.pow_le_pow_right (Nat.le_succ d)
        simpa only [sub_sub_cancel] using (m ^ d).sub_mem ha (hle (ih ha))
      have h₁ : (a - e a) * b ∈ m ^ (d + 1 + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih ha) hb
      have h₂ : e a * (b - e b) ∈ m ^ (d + 1 + 1) := by
        rw [show d + 1 + 1 = d + 2 from rfl, pow_add]
        exact Ideal.mul_mem_mul he (h b)
      rw [show a * b - e a * e b = (a - e a) * b + e a * (b - e b) by ring]
      exact (m ^ (d + 1 + 1)).add_mem h₁ h₂
    · intro a b ha hb
      rw [map_add, add_sub_add_comm]
      exact (m ^ (d + 1 + 1)).add_mem ha hb

theorem FirstInverse.nilpotent [IsNoetherianRing B] [IsReduced S]
    {m : Ideal B} {n : Ideal S} (h : FirstInverse m n)
    {x : B} (hx : IsNilpotent x) : ∃ r : m, (r : B) * x = x := by
  obtain ⟨q, u, _, _, h₁, _⟩ := h
  let e := u.comp q
  have he : e x = 0 := by
    have hz : q x = 0 := IsReduced.eq_zero _ (hx.map q)
    rw [RingHom.comp_apply, hz, map_zero]
  have hall : ∀ d : ℕ, x ∈ m ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hg := raises_order m e h₁ d ih
      rwa [he, sub_zero] at hg
  apply (m.mem_iInf_smul_pow_eq_bot_iff x).mp
  rw [Submodule.mem_iInf]
  intro i
  exact (by simpa using! hall i)

theorem reduced_of_inverses [IsNoetherianRing B] [IsReduced S]
    (n : Ideal S) (h : ∀ (m : Ideal B), m.IsMaximal → FirstInverse m n) :
    IsReduced B := by
  constructor
  intro x hx
  by_contra hne
  let J : Ideal B := LinearMap.ker (LinearMap.mulRight B x)
  have hj : J ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one]
    change ¬ (1 : B) * x = 0
    rwa [one_mul]
  obtain ⟨m, hm, hJ⟩ := J.exists_le_maximal hj
  obtain ⟨r, hr⟩ := (h m hm).nilpotent hx
  have hmem : 1 - (r : B) ∈ J := by
    change (1 - (r : B)) * x = 0
    rw [sub_mul, one_mul, hr, sub_self]
  apply (m.ne_top_iff_one.mp hm.ne_top)
  simpa only [sub_add_cancel] using m.add_mem (hJ hmem) r.property

theorem dimension_of_inverses [IsNoetherianRing B] [IsNoetherianRing S] [Nontrivial B]
    (n : Ideal S) [n.IsPrime] (h : ∀ (m : Ideal B), m.IsMaximal → FirstInverse m n) :
    ringKrullDim B = ↑n.height := by
  apply le_antisymm
  · rw [ringKrullDim_le_iff_isMaximal_height_le]
    intro m hm
    have : m.IsPrime := hm.isPrime
    exact WithBot.coe_le_coe.mpr (h m hm).height_eq.le
  · obtain ⟨m, hm, _⟩ := (⊥ : Ideal B).exists_le_maximal bot_ne_top
    have : m.IsPrime := hm.isPrime
    rw [← (h m hm).height_eq]
    exact Ideal.height_le_ringKrullDim_of_isPrime

end CPMS.AffineProof
end
end

section
/- The differential of a polynomial family of points lands in the tangent
   space. We work in arbitrary characteristic, with ordinary first derivatives. -/

noncomputable section
namespace CPMS
open MvPolynomial

variable {k σ τ : Type} [Field k]

theorem affine_eval_comp (x : τ → k) (F : σ → MvPolynomial τ k)
    (f : MvPolynomial σ k) :
    eval x (aeval F f) = eval (fun i => eval x (F i)) f := by
  rw [aeval_eq_bind₁]
  exact aeval_bind₁ x F f

theorem affine_family_vanish [Infinite k] {A : Ideal (MvPolynomial σ k)}
    {F : σ → MvPolynomial τ k}
    (hpt : ∀ x : τ → k, affinePoint A (fun i => eval x (F i)))
    {f : MvPolynomial σ k} (hf : f ∈ A) : aeval F f = 0 := by
  apply MvPolynomial.funext
  intro x
  rw [affine_eval_comp, hpt x f hf, map_zero]

variable [Fintype σ]

def affineDir (p y : σ → k) (f : MvPolynomial σ k) : k :=
  ∑ i, eval p (pderiv i f) * y i

theorem affineDir_C (p y : σ → k) (a : k) :
    affineDir p y (C a) = 0 := by
  simp [affineDir]

theorem affineDir_X (p y : σ → k) (i : σ) :
    affineDir p y (MvPolynomial.X i) = y i := by
  classical
  unfold affineDir
  rw [Finset.sum_eq_single i]
  · rw [pderiv_X_self, map_one, one_mul]
  · intro j _ h
    rw [pderiv_X_of_ne (Ne.symm h), map_zero, zero_mul]
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem affineDir_add (p y : σ → k) (f g : MvPolynomial σ k) :
    affineDir p y (f + g) = affineDir p y f + affineDir p y g := by
  simp only [affineDir, map_add, add_mul, Finset.sum_add_distrib]

theorem affineDir_mul (p y : σ → k) (f g : MvPolynomial σ k) :
    affineDir p y (f * g) =
      eval p g * affineDir p y f + eval p f * affineDir p y g := by
  simp only [affineDir, pderiv_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem affine_chain_rule {p : σ → k} (F : σ → MvPolynomial τ k)
    (h0 : ∀ i, eval 0 (F i) = p i) (j : τ) (f : MvPolynomial σ k) :
    eval 0 (pderiv j (aeval F f)) =
      affineDir p (fun i => eval 0 (pderiv j (F i))) f := by
  have hc : ∀ g : MvPolynomial σ k, eval 0 (aeval F g) = eval p g := by
    intro g
    rw [affine_eval_comp, show (fun i => eval 0 (F i)) = p by funext i; exact h0 i]
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, MvPolynomial.algebraMap_eq, pderiv_C, map_zero, affineDir_C]
  | add f g hf hg =>
    rw [map_add, map_add, map_add, hf, hg, affineDir_add]
  | mul_X f i hf =>
    rw [map_mul, aeval_X, pderiv_mul, map_add, map_mul, map_mul, hf, hc, h0,
      affineDir_mul, affineDir_X, eval_X]
    rw [mul_comm _ (p i)]

theorem affine_columns_le [Infinite k] {A : Ideal (MvPolynomial σ k)} {p : σ → k}
    (F : σ → MvPolynomial τ k) (h0 : ∀ i, eval 0 (F i) = p i)
    (hpt : ∀ x : τ → k, affinePoint A (fun i => eval x (F i))) :
    Submodule.span k (Set.range (fun j : τ => fun i : σ => eval 0 (pderiv j (F i)))) ≤
      affineTangent A p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  apply Submodule.subset_span
  intro f hf
  exact (affine_chain_rule F h0 j f).symm.trans (by
    rw [affine_family_vanish hpt hf, map_zero, map_zero])

theorem affineTangent_lower [Fintype τ] [Infinite k] {A : Ideal (MvPolynomial σ k)}
    {p : σ → k} (F : σ → MvPolynomial τ k)
    (h0 : ∀ i, eval 0 (F i) = p i)
    (hpt : ∀ x : τ → k, affinePoint A (fun i => eval x (F i)))
    (hli : LinearIndependent k (fun j : τ => fun i : σ => eval 0 (pderiv j (F i)))) :
    Fintype.card τ ≤ Module.finrank k ↥(affineTangent A p) := by
  rw [← finrank_span_eq_card hli]
  exact Submodule.finrank_mono (affine_columns_le F h0 hpt)

end CPMS
end
end

section
/- Linear functionals that kill the square of the point ideal see only
   first derivatives. This is useful on polynomial rings and on their
   quotients, with no assumptions on smoothness or reducedness. -/

noncomputable section
namespace CPMS
open MvPolynomial
namespace AffineProof

variable {k σ B : Type} [Field k] [CommRing B] [Algebra k B]

theorem mem_of_functionals {V : Type} [AddCommGroup V] [Module k V]
    (N : Submodule k V) (x : V)
    (h : ∀ L : V →ₗ[k] k, (∀ z ∈ N, L z = 0) → L x = 0) : x ∈ N := by
  by_contra hx
  obtain ⟨L, hL, he⟩ := Submodule.exists_le_ker_of_notMem hx
  exact hL (h L fun _ hz => he hz)

theorem centered_mul (m : Ideal B) (L : B →ₗ[k] k)
    (hL : ∀ x ∈ m ^ 2, L x = 0) {a b : B} {c d : k}
    (ha : a - algebraMap k B c ∈ m) (hb : b - algebraMap k B d ∈ m) :
    L (a * b - algebraMap k B (c * d)) =
      d * L (a - algebraMap k B c) + c * L (b - algebraMap k B d) := by
  have hz : L ((a - algebraMap k B c) * (b - algebraMap k B d)) = 0 := by
    apply hL
    rw [pow_two]
    exact Ideal.mul_mem_mul ha hb
  have he : a * b - algebraMap k B (c * d) =
      (a - algebraMap k B c) * (b - algebraMap k B d) +
        d • (a - algebraMap k B c) + c • (b - algebraMap k B d) := by
    rw [map_mul, Algebra.smul_def, Algebra.smul_def]
    ring
  rw [he, map_add, map_add, hz, zero_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem centered_dir [Fintype σ] (π : MvPolynomial σ k →ₐ[k] B) (p : σ → k)
    (m : Ideal B) (hm : ∀ f, π f - algebraMap k B (eval p f) ∈ m)
    (L : B →ₗ[k] k) (hL : ∀ x ∈ m ^ 2, L x = 0) (f : MvPolynomial σ k) :
    L (π f - algebraMap k B (eval p f)) =
      affineDir p (fun i => L (π (MvPolynomial.X i) - algebraMap k B (p i))) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [eval_C, ← MvPolynomial.algebraMap_eq, π.commutes, sub_self, map_zero,
      MvPolynomial.algebraMap_eq, affineDir_C]
  | add f g hf hg =>
    rw [map_add, map_add, map_add, add_sub_add_comm, map_add, hf, hg, affineDir_add]
  | mul_X f i hf =>
    rw [map_mul, map_mul, centered_mul m L hL (hm f) (hm (MvPolynomial.X i)), hf,
      affineDir_mul, affineDir_X, eval_X]

theorem origin_centered_dir [Fintype σ] (L : MvPolynomial σ k →ₗ[k] k)
    (hL : ∀ x ∈ RingHom.ker (eval (0 : σ → k)) ^ 2, L x = 0)
    (f : MvPolynomial σ k) :
    L (f - C (eval 0 f)) = affineDir 0 (fun i => L (MvPolynomial.X i)) f := by
  have h := centered_dir (AlgHom.id k (MvPolynomial σ k)) 0
    (RingHom.ker (eval (0 : σ → k))) (by
      intro g
      simp [RingHom.mem_ker, MvPolynomial.algebraMap_eq]) L hL f
  simpa only [AlgHom.id_apply, MvPolynomial.algebraMap_eq, Pi.zero_apply, map_zero, sub_zero]
    using h

theorem pderiv_of_mem_sq (j : σ) {f : MvPolynomial σ k}
    (hf : f ∈ RingHom.ker (eval (0 : σ → k)) ^ 2) : eval 0 (pderiv j f) = 0 := by
  rw [pow_two] at hf
  refine Submodule.smul_induction_on hf ?_ ?_
  · intro a ha b hb
    rw [RingHom.mem_ker] at ha hb
    rw [smul_eq_mul, pderiv_mul, map_add, map_mul, map_mul, ha, hb, mul_zero, zero_mul, zero_add]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, zero_add]

theorem affineDir_span_zero [Fintype σ] {τ : Type} {p : σ → k} {f : MvPolynomial σ k}
    {J : τ → σ → k} (hJ : ∀ j, affineDir p (J j) f = 0)
    {v : σ → k} (hv : v ∈ Submodule.span k (Set.range J)) : affineDir p v f = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hJ j
  | zero => simp [affineDir]
  | add x y _ _ hx hy =>
    simp only [affineDir, Pi.add_apply, mul_add, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy, zero_add]
  | smul a x _ hx =>
    suffices affineDir p (a • x) f = a * affineDir p x f by rw [this, hx, mul_zero]
    simp only [affineDir, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

end AffineProof
end CPMS
end
end

section
/- Let q be the homomorphism to a polynomial parameter ring induced by F.
   The dimension bound implies that q reflects second-order vanishing.
   Linear independence gives lifts of the parameter coordinates modulo
   the square of the origin ideal. Together these statements provide a
   two-sided inverse on the cotangent spaces. -/

noncomputable section
namespace CPMS.AffineProof
open MvPolynomial

variable {k σ τ B : Type} [Field k] [CommRing B] [Algebra k B]

abbrev origin (τ k : Type) [Field k] : Ideal (MvPolynomial τ k) :=
  RingHom.ker (eval (0 : τ → k))

theorem center_mem (π : MvPolynomial σ k →ₐ[k] B) (p : σ → k)
    (m : Ideal B) (hm : ∀ f, π f ∈ m ↔ eval p f = 0) (f : MvPolynomial σ k) :
    π f - algebraMap k B (eval p f) ∈ m := by
  rw [← π.commutes, ← map_sub, hm, MvPolynomial.algebraMap_eq, map_sub, eval_C, sub_self]

theorem reflects_square [Fintype σ] [Fintype τ] [Infinite k]
    {A : Ideal (MvPolynomial σ k)} {p : σ → k}
    (π : MvPolynomial σ k →ₐ[k] B) (hs : Function.Surjective π)
    (hA : ∀ f ∈ A, π f = 0) (hp : affinePoint A p)
    (m : Ideal B) (hm : ∀ f, π f ∈ m ↔ eval p f = 0)
    (q : B →ₐ[k] MvPolynomial τ k) (F : σ → MvPolynomial τ k)
    (hq : ∀ f, q (π f) = aeval F f)
    (h0 : ∀ i, eval 0 (F i) = p i)
    (hpt : ∀ x : τ → k, affinePoint A (fun i => eval x (F i)))
    (hli : LinearIndependent k (fun j : τ => fun i : σ => eval 0 (pderiv j (F i))))
    (ht : Module.finrank k ↥(affineTangent A p) ≤ Fintype.card τ)
    {x : B} (hx : x ∈ m) (hx' : q x ∈ origin τ k ^ 2) : x ∈ m ^ 2 := by
  obtain ⟨f, rfl⟩ := hs x
  have hspan := Submodule.eq_of_le_of_finrank_le (affine_columns_le F h0 hpt)
    (ht.trans (finrank_span_eq_card hli).ge)
  change π f ∈ Submodule.restrictScalars k (m ^ 2)
  apply mem_of_functionals
  intro L hL
  have hdir := centered_dir π p m (center_mem π p m hm) L hL
  let v : σ → k := fun i => L (π (MvPolynomial.X i) - algebraMap k B (p i))
  have hv : v ∈ affineTangent A p := by
    apply Submodule.subset_span
    intro g hg
    change affineDir p v g = 0
    dsimp only [v]
    rw [← hdir, hA g hg, hp g hg, map_zero, sub_zero, map_zero]
  rw [← hspan] at hv
  have hdf : affineDir p v f = 0 := by
    refine affineDir_span_zero ?_ hv
    intro j
    rw [← affine_chain_rule F h0 j, ← hq]
    exact pderiv_of_mem_sq j hx'
  have he := hdir f
  rw [(hm f).mp hx, map_zero, sub_zero] at he
  exact he.trans hdf

theorem lift_coordinate [Fintype τ]
    {p : σ → k} (π : MvPolynomial σ k →ₐ[k] B)
    (m : Ideal B) (hm : ∀ f, π f ∈ m ↔ eval p f = 0)
    (q : B →ₐ[k] MvPolynomial τ k) (F : σ → MvPolynomial τ k)
    (hq : ∀ f, q (π f) = aeval F f)
    (h0 : ∀ i, eval 0 (F i) = p i)
    (hli : LinearIndependent k (fun j : τ => fun i : σ => eval 0 (pderiv j (F i))))
    (j : τ) : ∃ b ∈ m, MvPolynomial.X j - q b ∈ origin τ k ^ 2 := by
  let U := Submodule.map q.toLinearMap (Submodule.restrictScalars k m)
  let V := Submodule.restrictScalars k (origin τ k ^ 2)
  have hX : MvPolynomial.X j ∈ U ⊔ V := by
    apply mem_of_functionals
    intro L hL
    have hv : ∀ x ∈ origin τ k ^ 2, L x = 0 :=
      fun _ hx => hL _ ((show V ≤ U ⊔ V from le_sup_right) hx)
    apply Fintype.linearIndependent_iff.mp hli (fun a => L (MvPolynomial.X a)) _ j
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hu : F i - C (eval 0 (F i)) ∈ U := by
      refine Submodule.mem_map.mpr ⟨π (MvPolynomial.X i) - algebraMap k B (p i), ?_, ?_⟩
      · change π (MvPolynomial.X i) - algebraMap k B (p i) ∈ m
        simpa only [eval_X] using center_mem π p m hm (MvPolynomial.X i)
      · change q (π (MvPolynomial.X i) - algebraMap k B (p i)) = _
        rw [map_sub, hq, aeval_X, q.commutes, MvPolynomial.algebraMap_eq, h0]
    have hz := hL _ ((show U ≤ U ⊔ V from le_sup_left) hu)
    rw [origin_centered_dir L hv] at hz
    simpa only [affineDir, mul_comm] using hz
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp hX
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hu
  refine ⟨b, hb, ?_⟩
  change q b + v = MvPolynomial.X j at he
  rw [← he, add_sub_cancel_left]
  exact hv

end CPMS.AffineProof
end
end

section
/- A polynomial ring map from the parameter ring is determined freely by
   the lifts of the parameter coordinates. Inverse identities modulo the
   squares suffice, so no actual inverse function theorem is required. -/

noncomputable section
namespace CPMS.AffineProof
open MvPolynomial

variable {k σ τ B : Type} [Field k] [CommRing B] [Algebra k B]

theorem substitution_inverse (q : B →ₐ[k] MvPolynomial τ k) (b : τ → B)
    (hb : ∀ j, MvPolynomial.X j - q (b j) ∈ origin τ k ^ 2) (y : MvPolynomial τ k) :
    y - q (aeval b y) ∈ origin τ k ^ 2 := by
  let π := Ideal.Quotient.mkₐ k (origin τ k ^ 2)
  have he : π = π.comp (q.comp (aeval b)) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X]
    exact Ideal.Quotient.eq.mpr (hb j)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he y)

theorem first_inverse_of_family [Fintype σ] [Fintype τ] [Infinite k]
    {A : Ideal (MvPolynomial σ k)} {p : σ → k}
    (π : MvPolynomial σ k →ₐ[k] B) (hs : Function.Surjective π)
    (hA : ∀ f ∈ A, π f = 0) (hp : affinePoint A p)
    (m : Ideal B) (hm : ∀ f, π f ∈ m ↔ eval p f = 0)
    (q : B →ₐ[k] MvPolynomial τ k) (F : σ → MvPolynomial τ k)
    (hq : ∀ f, q (π f) = aeval F f)
    (h0 : ∀ i, eval 0 (F i) = p i)
    (hpt : ∀ x : τ → k, affinePoint A (fun i => eval x (F i)))
    (hli : LinearIndependent k (fun j : τ => fun i : σ => eval 0 (pderiv j (F i))))
    (ht : Module.finrank k ↥(affineTangent A p) ≤ Fintype.card τ) :
    FirstInverse m (origin τ k) := by
  choose b _ hb using lift_coordinate π m hm q F hq h0 hli
  let u : MvPolynomial τ k →ₐ[k] B := aeval b
  have hright : ∀ y, y - q (u y) ∈ origin τ k ^ 2 := substitution_inverse q b hb
  have hbase : ∀ x, x ∈ m ↔ q x ∈ origin τ k := by
    intro x
    obtain ⟨f, rfl⟩ := hs x
    rw [hm, hq, RingHom.mem_ker, affine_eval_comp,
      show (fun i => eval 0 (F i)) = p by funext i; exact h0 i]
  have hleft : ∀ x, x - u (q x) ∈ m ^ 2 := by
    intro x
    have hz : q (x - u (q x)) ∈ origin τ k ^ 2 := by
      rw [map_sub]
      exact hright (q x)
    have hx := (hbase _).mpr (Ideal.pow_le_self two_ne_zero hz)
    exact reflects_square π hs hA hp m hm q F hq h0 hpt hli ht hx hz
  refine ⟨q.toRingHom, u.toRingHom, ?_, ?_, hleft, hright⟩
  · exact Ideal.ext hbase
  · apply Ideal.ext
    intro y
    change y ∈ origin τ k ↔ u y ∈ m
    rw [hbase]
    have he : y - q (u y) ∈ origin τ k := Ideal.pow_le_self two_ne_zero (hright y)
    constructor
    · intro hy
      simpa only [sub_sub_cancel] using (origin τ k).sub_mem hy he
    · intro hy
      simpa only [sub_add_cancel] using (origin τ k).add_mem he hy

theorem quotient_first_inverse [Fintype σ] [Fintype τ] [Infinite k]
    {A : Ideal (MvPolynomial σ k)} {p : σ → k} (hp : affinePoint A p)
    (m : Ideal (MvPolynomial σ k ⧸ A))
    (hm : ∀ f, Ideal.Quotient.mkₐ k A f ∈ m ↔ eval p f = 0)
    (F : σ → MvPolynomial τ k)
    (h0 : ∀ i, eval 0 (F i) = p i)
    (hpt : ∀ x : τ → k, affinePoint A (fun i => eval x (F i)))
    (hli : LinearIndependent k (fun j : τ => fun i : σ => eval 0 (pderiv j (F i))))
    (ht : Module.finrank k ↥(affineTangent A p) ≤ Fintype.card τ) :
    FirstInverse m (origin τ k) := by
  let q := Ideal.Quotient.liftₐ A (aeval F) (fun _ hf => affine_family_vanish hpt hf)
  refine first_inverse_of_family (Ideal.Quotient.mkₐ k A) ?_ ?_ hp m hm q F ?_ h0 hpt hli ht
  · exact Ideal.Quotient.mk_surjective
  · exact fun _ hf => Ideal.Quotient.eq_zero_iff_mem.mpr hf
  · intro f
    rfl

end CPMS.AffineProof
end
end

section
/- Coordinate prime ideals give a chain of length equal to the number
   of variables at the parameter origin. On the target side, the weak
   Nullstellensatz identifies every closed point with a rational point. -/

noncomputable section
namespace CPMS.AffineProof
open MvPolynomial

variable {k σ τ : Type} [Field k]

def coordinateIdeal (k : Type) [Field k] (s : Finset τ) : Ideal (MvPolynomial τ k) :=
  Ideal.span (MvPolynomial.X '' (s : Set τ))

theorem coordinate_height (k : Type) [Field k] (s : Finset τ) :
    (s.card : ENat) ≤ (coordinateIdeal k s).height := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hlt : coordinateIdeal k s < coordinateIdeal k (insert j s) := by
      refine lt_of_le_not_ge (Ideal.span_mono (Set.image_mono ?_)) ?_
      · exact fun i hi => Finset.mem_insert_of_mem hi
      · intro h
        let y : τ → k := fun i => if i ∈ s then 0 else 1
        have he : coordinateIdeal k s ≤ RingHom.ker (eval y) := by
          apply Ideal.span_le.mpr
          rintro _ ⟨i, hi, rfl⟩
          apply RingHom.mem_ker.mpr
          rw [eval_X]
          simp [y, show i ∈ s from hi]
        have hx : MvPolynomial.X j ∈ coordinateIdeal k (insert j s) :=
          Ideal.subset_span ⟨j, Finset.mem_insert_self j s, rfl⟩
        have hz : eval y (MvPolynomial.X j) = 0 := RingHom.mem_ker.mp (he (h hx))
        simp [y, hj] at hz
    have : (coordinateIdeal k s).IsPrime := span_X_image_isPrime (s : Set τ)
    have : (coordinateIdeal k (insert j s)).IsPrime := span_X_image_isPrime (↑(insert j s : Finset τ) : Set τ)
    rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left ih 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

theorem height_origin (τ k : Type) [Fintype τ] [Field k] :
    (origin τ k).height = (Fintype.card τ : ENat) := by
  apply le_antisymm
  · have : (origin τ k).IsPrime := RingHom.ker_isPrime _
    have he := Ideal.height_le_ringKrullDim_of_isPrime (I := origin τ k)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card] at he
    exact WithBot.coe_le_coe.mp he
  · have hle : coordinateIdeal k (Finset.univ : Finset τ) ≤ origin τ k := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, _, rfl⟩
      apply RingHom.mem_ker.mpr
      rw [eval_X, Pi.zero_apply]
    exact (coordinate_height k Finset.univ).trans (Ideal.height_mono hle)

theorem point_of_maximal [Finite σ] [IsAlgClosed k]
    (A : Ideal (MvPolynomial σ k)) (m : Ideal (MvPolynomial σ k ⧸ A)) [m.IsMaximal] :
    ∃ p : σ → k, affinePoint A p ∧
      ∀ f, Ideal.Quotient.mkₐ k A f ∈ m ↔ eval p f = 0 := by
  have hM := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk A)
    Ideal.Quotient.mk_surjective (K := m)
  obtain ⟨p, hp⟩ := eq_vanishingIdeal_singleton_of_isMaximal k hM
  have he : ∀ f, Ideal.Quotient.mkₐ k A f ∈ m ↔ eval p f = 0 := by
    intro f
    rw [Ideal.Quotient.mkₐ_eq_mk, ← Ideal.mem_comap, hp, mem_vanishingIdeal_singleton_iff]
    rfl
  refine ⟨p, ?_, he⟩
  intro f hf
  apply (he f).mp
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hf]
  exact m.zero_mem

end CPMS.AffineProof
end
end

section
/- Polynomial families of full tangent rank through each closed point
   force reducedness and determine the dimension of a nonempty affine
   scheme of finite type over an algebraically closed field. -/

noncomputable section
namespace CPMS
open MvPolynomial AffineProof

theorem smooth_param {σ τ k : Type} [Fintype σ] [Fintype τ] [Field k] [IsAlgClosed k]
    (A : Ideal (MvPolynomial σ k)) (hp : ∃ p, affinePoint A p)
    (ht : ∀ p, affinePoint A p → Module.finrank k ↥(affineTangent A p) ≤ Fintype.card τ)
    (hf : ∀ p, affinePoint A p → ∃ F : σ → MvPolynomial τ k,
      (∀ i, eval 0 (F i) = p i) ∧
      (∀ x : τ → k, affinePoint A (fun i => eval x (F i))) ∧
      LinearIndependent k (fun j : τ => fun i : σ => eval 0 (pderiv j (F i)))) :
    A.IsRadical ∧ ringKrullDim (MvPolynomial σ k ⧸ A) =
      (↑(Fintype.card τ : ENat) : WithBot ENat) := by
  have hinv : ∀ m : Ideal (MvPolynomial σ k ⧸ A), m.IsMaximal → FirstInverse m (origin τ k) := by
    intro m hm
    obtain ⟨p, hpt, he⟩ := point_of_maximal A m
    obtain ⟨F, h0, hval, hli⟩ := hf p hpt
    exact quotient_first_inverse hpt m he F h0 hval hli (ht p hpt)
  have hne : Nontrivial (MvPolynomial σ k ⧸ A) := by
    obtain ⟨p, hpt⟩ := hp
    rw [Ideal.Quotient.nontrivial_iff, Ideal.ne_top_iff_one]
    intro h1
    exact one_ne_zero ((map_one (eval p)).symm.trans (hpt 1 h1))
  have : (origin τ k).IsPrime := RingHom.ker_isPrime _
  rw [Ideal.isRadical_iff_quotient_reduced, dimension_of_inverses (origin τ k) hinv,
    height_origin]
  exact ⟨reduced_of_inverses (origin τ k) hinv, rfl⟩

end CPMS
end
end
