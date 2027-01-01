import Mathlib

namespace KatoWeak

variable {X Y : Type}

private noncomputable def pairing (m : X → ℕ) (g b : X → ℂ) : ℂ :=
  ∑ᶠ x, b x * g x / (m x : ℂ)

private noncomputable def op (K : X → X → ℂ) (c : ℂ) (g : X → ℂ) (x : X) : ℂ :=
  (∑ᶠ z, K x z * g z) - c * g x

private theorem adjoint (m : X → ℕ) (K : X → X → ℂ) (c : ℂ)
    (hm : ∀ x, (m x : ℂ) ≠ 0)
    (hf : ∀ x, (Function.support (K x)).Finite)
    (hs : ∀ x z, (m z : ℂ) * K x z = (m x : ℂ) * K z x)
    (g b : X → ℂ) (hb : (Function.support b).Finite) :
    (Function.support (op K c b)).Finite ∧
      pairing m g (op K c b) = pairing m (op K c g) b := by
  classical
  let A := hb.toFinset
  let B := A ∪ A.biUnion (fun x => (hf x).toFinset)
  have hb0 (x : X) (hx : x ∉ B) : b x = 0 := by
    by_contra he
    exact hx (Finset.mem_union.mpr (.inl (hb.mem_toFinset.mpr he)))
  have hr (z : X) (hz : b z ≠ 0) (x : X) (hx : x ∉ B) : K z x = 0 := by
    by_contra he
    exact hx (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨z, hb.mem_toFinset.mpr hz, (hf z).mem_toFinset.mpr he⟩)))
  have hsumb (x : X) : (∑ᶠ z, K x z * b z) = ∑ z ∈ B, K x z * b z := by
    apply finsum_eq_sum_of_support_subset
    intro z hz
    by_contra h
    exact hz (mul_eq_zero_of_right (K x z) (hb0 z h))
  have hop (x : X) (hx : x ∉ B) : op K c b x = 0 := by
    unfold op
    rw [hsumb, hb0 x hx, mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : b z = 0
    · exact mul_eq_zero_of_right _ hz
    · have he := hs x z
      rw [hr z hz x hx, mul_zero] at he
      exact mul_eq_zero_of_left ((mul_eq_zero.mp he).resolve_left (hm z)) _
  have localPair (a : X → ℂ) (ha : ∀ x, x ∉ B → a x = 0) (h : X → ℂ) :
      pairing m h a = ∑ x ∈ B, a x * h x / (m x : ℂ) := by
    apply finsum_eq_sum_of_support_subset
    intro x hx
    by_contra he
    exact hx (show a x * h x / (m x : ℂ) = 0 by rw [ha x he, zero_mul, zero_div])
  constructor
  · apply B.finite_toSet.subset
    intro x hx
    by_contra he
    exact hx (hop x he)
  rw [localPair _ hop, localPair _ hb0]
  simp only [op, hsumb, sub_mul, mul_sub, sub_div, Finset.sum_sub_distrib]
  apply congrArg₂ (· - ·)
  · simp only [Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : b z = 0
    · simp [hz]
    have hg : Function.support (fun x => K z x * g x) ⊆ (B : Set X) := by
      intro x hx
      by_contra he
      exact hx (mul_eq_zero_of_left (hr z hz x he) (g x))
    rw [finsum_eq_sum_of_support_subset _ hg, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    apply (div_eq_div_iff (hm x) (hm z)).mpr
    calc
      K x z * b z * g x * (m z : ℂ) = ((m z : ℂ) * K x z) * (b z * g x) := by ring
      _ = b z * (K z x * g x) * (m x : ℂ) := by rw [hs]; ring
  · exact Finset.sum_congr rfl fun x _ => by ring

private theorem weakOne (m : X → ℕ) (K : X → X → ℂ) (c : ℂ)
    (hm : ∀ x, (m x : ℂ) ≠ 0)
    (hf : ∀ x, (Function.support (K x)).Finite)
    (hs : ∀ x z, (m z : ℂ) * K x z = (m x : ℂ) * K z x)
    (g : X → ℂ) (n : ℕ)
    (hw : ∀ b : X → ℂ, (Function.support b).Finite →
      pairing m g ((op K c)^[n] b) = 0) : (op K c)^[n] g = 0 := by
  classical
  have hiter (k : ℕ) (b : X → ℂ) (hb : (Function.support b).Finite) :
      pairing m g ((op K c)^[k] b) = pairing m ((op K c)^[k] g) b := by
    induction k generalizing b with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply _ k b, Function.iterate_succ_apply' _ k g]
      obtain ⟨hb', he⟩ := adjoint m K c hm hf hs ((op K c)^[k] g) b hb
      exact (ih _ hb').trans he
  funext x
  let b : X → ℂ := fun z => if z = x then 1 else 0
  have hb : (Function.support b).Finite := by
    apply (Set.finite_singleton x).subset
    intro z hz
    by_contra he
    exact hz (ite_eq_right (show z ≠ x from he))
  have he := (hiter n b hb).symm.trans (hw b hb)
  unfold pairing at he
  rw [finsum_eq_single _ x (by intro z hz; simp [b, hz])] at he
  simpa [b, div_eq_zero_iff, hm x] using he

theorem fromWeak (mass : X → ℕ) (K : Y → ℕ → X → X → ℂ) (coeff : Y → ℕ → ℂ)
    (f : X → ℂ) (N : Y → ℕ → ℕ) (d : ℕ)
    (hmass : ∀ x, 0 < mass x)
    (hfin : ∀ y j x, (Function.support (K y j x)).Finite)
    (hsym : ∀ y j x z, (mass z : ℂ) * K y j x z = (mass x : ℂ) * K y j z x)
    (hweak : ∀ y j, j ≤ d → 0 < N y j ∧ ∀ b : X → ℂ, (Function.support b).Finite →
      pairing mass f ((op (K y j) (coeff y j))^[N y j] b) = 0) :
    ∀ y j, j ≤ d → ((op (K y j) (coeff y j))^[N y j]) f = 0 := by
  have hm (x : X) : (mass x : ℂ) ≠ 0 := by exact_mod_cast (hmass x).ne'
  exact fun y j hj => weakOne mass (K y j) (coeff y j) hm (hfin y j) (hsym y j)
    f (N y j) (hweak y j hj).2

end KatoWeak

noncomputable section
namespace LeviTwist
open scoped BigOperators
open Ideal.Quotient
variable {k : Type} [Field k]

private theorem certificate [IsAlgClosed k] {A I : Type} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (g : I → A)
    (h : ∀ χ : A →ₐ[k] k, ∃ i, χ (g i) ≠ 0) :
    ∃ (B : Finset I) (b : I → A), ∑ i ∈ B, b i * g i = 1 := by
  classical
  have ht : Ideal.span (Set.range g) = ⊤ := by
    by_contra hn
    obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal _ hn
    let : Field (A ⧸ m) := Ideal.Quotient.field m
    have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
    let φ : (A ⧸ m) →ₐ[k] k := IsAlgClosed.lift
    obtain ⟨i, hi⟩ := h (φ.comp (Ideal.Quotient.mkₐ k m))
    apply hi
    change φ (Ideal.Quotient.mk m (g i)) = 0
    have hi' : g i ∈ m := hm' (Ideal.subset_span ⟨i, rfl⟩)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hi', map_zero]
  have h1 : (1 : A) ∈ Ideal.span (Set.range g) := by rw [ht]; trivial
  obtain ⟨b, hb⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp h1
  exact ⟨b.support, b, hb⟩

private theorem kill {A I V : Type} [CommRing A] [Algebra k A] [AddCommGroup V]
    [Module k V] (ρ : A →ₐ[k] Module.End k V) (g : I → A) (v : V)
    (cert : ∃ (B : Finset I) (b : I → A), ∑ i ∈ B, b i * g i = 1)
    (hv : ∀ i, ρ (g i) v = 0) : v = 0 := by
  obtain ⟨B, b, hb⟩ := cert
  let ev : A →+ V :=
    { toFun := fun r => ρ r v
      map_zero' := by simp
      map_add' := by intro a c; rw [map_add, LinearMap.add_apply] }
  have h : ev 1 = 0 := by
    rw [← hb, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    change ρ (b i * g i) v = 0
    rw [map_mul, mul_apply_eq_comp, hv, map_zero]
  change ρ 1 v = 0 at h
  rw [map_one] at h
  exact h

theorem finish [IsAlgClosed k] {Y X P Z : Type} [PartialOrder P] [WellFoundedLT P]
    (d : ℕ) (coeff : Y → ℕ → k) (T : Y → ℕ → (X → k) → X → k)
    (f : X → k) (N : Y → ℕ → ℕ)
    (len : P → Z → ℕ) (arg : ∀ p z, Fin (len p z) → X)
    (wt : ∀ p z, Fin (len p z) → k)
    (R : P → Type) [∀ p, CommRing (R p)] [∀ p, Algebra k (R p)]
    [∀ p, Algebra.FiniteType k (R p)] (a : ∀ p, Y → ℕ → R p)
    (act : ∀ p, R p →ₐ[k] Module.End k (Z → k)) :
    let diff := fun y j (h : X → k) => T y j h - coeff y j • h
    let gap := fun p y j => a p y j - algebraMap k (R p) (coeff y j)
    let ct := fun p (h : X → k) z => ∑ i, wt p z i * h (arg p z i)
    let lower := fun p h => ∀ q, q < p → ct q h = 0
    (∀ p y j h, j ≤ d → lower p h →
      lower p (T y j h) ∧ ct p (T y j h) = act p (a p y j) (ct p h)) →
    (∀ y j, j ≤ d → ((diff y j)^[N y j]) f = 0) →
    (∀ p (χ : R p →ₐ[k] k), ∃ y j, j ≤ d ∧ χ (a p y j) ≠ coeff y j) →
    (∀ p, ∃ (B : Finset (Y × Fin (d+1))) (b : Y × Fin (d+1) → R p),
      ∑ i ∈ B, b i * gap p i.1 i.2.val ^ N i.1 i.2.val = 1) ∧
    ∀ p, ct p f = 0 := by
  classical
  intro diff gap ct lower htr hfirst hsep
  let g (p : P) (i : Y × Fin (d+1)) := gap p i.1 i.2.val ^ N i.1 i.2.val
  have cert (p : P) : ∃ (B : Finset (Y × Fin (d+1))) (b : Y × Fin (d+1) → R p),
      ∑ i ∈ B, b i * g p i = 1 := by
    apply certificate (k := k)
    intro χ
    obtain ⟨y, j, hj, hne⟩ := hsep p χ
    refine ⟨(y, ⟨j, Nat.lt_succ_of_le hj⟩), ?_⟩
    change χ ((a p y j - algebraMap k (R p) (coeff y j)) ^ N y j) ≠ 0
    rw [map_pow, map_sub, χ.commutes, Algebra.algebraMap_self_apply]
    exact pow_ne_zero _ (sub_ne_zero.mpr hne)
  refine ⟨cert, ?_⟩
  have zero (p : P) : ct p 0 = 0 := by
    funext z
    simp [ct]
  have lin (p : P) (h b : X → k) (c : k) :
      ct p (h - c • b) = ct p h - c • ct p b := by
    funext z
    simp only [ct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  intro p
  apply WellFoundedLT.induction p
  intro p ih
  apply kill (act p) (g p) (ct p f) (cert p)
  rintro ⟨y, j⟩
  have hj : j.val ≤ d := Nat.le_of_lt_succ j.isLt
  have iterate (n : ℕ) : lower p (((diff y j.val)^[n]) f) ∧
      ct p (((diff y j.val)^[n]) f) = (act p (gap p y j.val) ^ n) (ct p f) := by
    induction n with
    | zero =>
      rw [Function.iterate_zero_apply, pow_zero]
      exact ⟨ih, rfl⟩
    | succ n ind =>
      rw [Function.iterate_succ_apply', pow_succ', mul_apply_eq_comp, ← ind.2]
      obtain ⟨hl, he⟩ := htr p y j.val _ hj ind.1
      constructor
      · intro q hq
        unfold diff
        rw [lin, hl q hq, ind.1 q hq, smul_zero, sub_zero]
      · unfold diff gap
        rw [lin, he, map_sub, LinearMap.sub_apply, (act p).commutes,
          Algebra.algebraMap_eq_smul_one]
        rfl
  change act p (gap p y j.val ^ N y j.val) (ct p f) = 0
  rw [map_pow, ← (iterate (N y j.val)).2, hfirst y j.val hj, zero]

end LeviTwist
end

namespace LeviTwist

variable {k Γ Y : Type} [NontriviallyNormedField k] [Group Γ] [TopologicalSpace Γ] {d : ℕ}

private theorem poly_eq (B C : Matrix (Fin d) (Fin d) k)
    (h : ∀ j, j ≤ d → B.charpoly.coeff j = C.charpoly.coeff j) :
    B.charpoly = C.charpoly := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  by_cases hj : j ≤ d
  · exact h j hj
  have hb : B.charpoly.natDegree < j := by simpa using (lt_of_not_ge hj)
  have hc : C.charpoly.natDegree < j := by simpa using (lt_of_not_ge hj)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hb, Polynomial.coeff_eq_zero_of_natDegree_lt hc]

theorem unit_norm (B C : Matrix (Fin d) (Fin d) k) (u : Fin d → kˣ) (n : ℕ)
    (hn : 0 < n) (hroot : ∀ t, B.charpoly.IsRoot t → ‖t‖ = 1)
    (htri : C.IsUpperTriangular) (hdiag : ∀ i, ‖C i i‖ = 1)
    (heq : B.charpoly = ((Matrix.diagonal fun i => (u i : k) ^ n) * C).charpoly) :
    ∀ i, ‖(u i : k)‖ = 1 := by
  let M := (Matrix.diagonal fun i => (u i : k) ^ n) * C
  have hm : M.IsUpperTriangular := by
    intro i j hij
    unfold M
    rw [Matrix.diagonal_mul, htri hij, mul_zero]
  intro i
  have hi : ‖M i i‖ = 1 := by
    apply hroot
    rw [heq, Matrix.charpoly_of_isUpperTriangular M hm, Polynomial.isRoot_prod]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simp [Polynomial.IsRoot]
  unfold M at hi
  rw [Matrix.diagonal_mul, norm_mul, hdiag i, mul_one, norm_pow] at hi
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp hi

theorem build (U : Γ →* Matrix (Fin d) (Fin d) k) (F : Y → Γ) (deg : Y → ℕ)
    (A : Γ →* Matrix (Fin d) (Fin d) k) (u : Fin d → kˣ) (S : Set Y)
    (y₀ : Y) (v : Fin d → k)
    (hdeg : ∀ y, 0 < deg y)
    (hroot : ∀ y t, (U (F y)).charpoly.IsRoot t → ‖t‖ = 1)
    (hlift : ∀ z : kˣ, ‖(z : k)‖ = 1 → ∃ ψ : Γ →* kˣ,
      Continuous (fun g => (ψ g : k)) ∧ ∀ y, ψ (F y) = z ^ deg y)
    (hA : Continuous A) (hy₀ : y₀ ∈ S)
    (htri : (A (F y₀)).IsUpperTriangular) (hdiag : ∀ i, ‖A (F y₀) i i‖ = 1)
    (hblock : ∀ g i j, A g i j ≠ 0 → u i = u j)
    (hfix : ∀ g, (A g).mulVec v = v) (hsupp : ∀ i, v i ≠ 0 → u i = 1)
    (heq : ∀ y ∈ S, ∀ j, j ≤ d → (U (F y)).charpoly.coeff j =
      ((Matrix.diagonal fun i => (u i : k) ^ deg y) * A (F y)).charpoly.coeff j) :
    ∃ A' : Γ →* Matrix (Fin d) (Fin d) k, Continuous A' ∧
      (∀ g, (A' g).mulVec v = v) ∧ ∀ y ∈ S, (U (F y)).charpoly = (A' (F y)).charpoly := by
  classical
  have he (y : Y) (hy : y ∈ S) : (U (F y)).charpoly =
      ((Matrix.diagonal fun i => (u i : k) ^ deg y) * A (F y)).charpoly :=
    poly_eq _ _ (heq y hy)
  have hn := unit_norm _ _ u (deg y₀) (hdeg y₀) (hroot y₀) htri hdiag (he y₀ hy₀)
  -- The same character is used on every coordinate of a block.  On the
  -- support of the invariant vector the character must be identically one.
  have choose_lift (z : kˣ) : ∃ ψ : Γ →* kˣ,
      Continuous (fun g => (ψ g : k)) ∧
      (‖(z : k)‖ = 1 → ∀ y, ψ (F y) = z ^ deg y) ∧
      (z = 1 → ∀ g, ψ g = 1) := by
    by_cases hz : z = 1
    · subst z
      exact ⟨1, continuous_const, fun _ y => by simp, fun _ _ => rfl⟩
    by_cases hu : ‖(z : k)‖ = 1
    · obtain ⟨φ, hφ, hp⟩ := hlift z hu
      exact ⟨φ, hφ, fun _ => hp, fun h => (hz h).elim⟩
    exact ⟨1, continuous_const, fun h => (hu h).elim, fun _ _ => rfl⟩
  choose ψ hψ hp ho using choose_lift
  let D := fun g : Γ => Matrix.diagonal fun i => (ψ (u i) g : k)
  have hcomm (g h : Γ) : Commute (D h) (A g) := by
    show D h * A g = A g * D h
    apply Matrix.ext
    intro i j
    unfold D
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hzero : A g i j = 0
    · rw [hzero, mul_zero, zero_mul]
    rw [hblock g i j hzero, mul_comm]
  have hmul (g h : Γ) : D (g * h) = D g * D h := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    rw [map_mul, Units.val_mul]
  let A' : Γ →* Matrix (Fin d) (Fin d) k := {
    toFun := fun g => D g * A g
    map_one' := by simp [D]
    map_mul' := by
      intro g h
      change D (g * h) * A (g * h) = D g * A g * (D h * A h)
      rw [hmul, map_mul]
      exact (hcomm g h).mul_mul_mul_comm _ _
  }
  refine ⟨A', ?_, ?_, ?_⟩
  · have hc : Continuous (fun g : Γ => fun i => (ψ (u i) g : k)) :=
      continuous_pi fun i => hψ (u i)
    exact hc.matrix_diagonal.matrix_mul hA
  · intro g
    change (D g * A g).mulVec v = v
    rw [← Matrix.mulVec_mulVec, hfix]
    funext i
    unfold D
    rw [Matrix.mulVec_diagonal]
    by_cases hi : v i = 0
    · rw [hi, mul_zero]
    rw [ho (u i) (hsupp i hi) g, Units.val_one, one_mul]
  · intro y hy
    have hd : D (F y) = Matrix.diagonal (fun i => (u i : k) ^ deg y) := by
      unfold D
      apply congrArg Matrix.diagonal
      funext i
      rw [hp _ (hn i) y, Units.val_pow_eq_pow_val]
    change (U (F y)).charpoly = (D (F y) * A (F y)).charpoly
    rw [hd]
    exact he y hy

end LeviTwist

namespace LeviTwist
theorem pair {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]
    (ρ τ : Representation k Γ V) (v : V) (hv : ∀ g, τ g v = v)
    (ht : ∀ g, LinearMap.trace k V (ρ g) = LinearMap.trace k V (τ g))
    (hsep : (1 : Module.End k V) ∈ Submodule.span k (Set.range fun g => ρ g - 1)) :
    ∃ B : Module.End k V, B v = v ∧ ∀ n : ℕ, LinearMap.trace k V (B ^ (n+1)) = 0 := by
  let tr := LinearMap.trace k V
  let P (Z : Module.End k V) := ∀ g, tr (τ g * Z) = 0
  have aux : ∀ A ∈ Submodule.span k (Set.range fun g => ρ g - 1),
      ∃ C : Module.End k V, C v = 0 ∧
      (∀ g, tr (ρ g * A) = tr (τ g * C)) ∧ (∀ Z, P Z → P (C * Z)) := by
    intro A hA
    induction hA using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      refine ⟨τ a - 1, by simp [hv], ?_, ?_⟩
      · intro g
        rw [mul_sub, mul_sub, mul_one, mul_one, ← map_mul, ← map_mul, map_sub, map_sub,
          show tr (ρ (g*a)) = tr (τ (g*a)) from ht _, show tr (ρ g) = tr (τ g) from ht _]
      · intro Z hz g
        rw [sub_mul, one_mul, mul_sub, ← mul_assoc, ← map_mul, map_sub, hz, hz, sub_zero]
    | zero => exact ⟨0, by simp, by simp, fun Z _ g => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨C, c, hc, ac⟩ := hx
      obtain ⟨D, d, hd, ad⟩ := hy
      refine ⟨C+D, by simp [c,d], ?_, ?_⟩
      · intro g
        rw [mul_add, mul_add, map_add, map_add, hc, hd]
      · intro Z hz g
        rw [add_mul, mul_add, map_add, ac _ hz, ad _ hz, add_zero]
    | smul a x _ hx =>
      obtain ⟨C, c, hc, ac⟩ := hx
      refine ⟨a • C, by simp [c], ?_, ?_⟩
      · intro g
        rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, hc]
      · intro Z hz g
        rw [smul_mul_assoc, mul_smul_comm, map_smul, ac _ hz, smul_zero]
  obtain ⟨C,hc,htr,hP⟩ := aux 1 hsep
  have hp : ∀ n : ℕ, P ((1-C) ^ (n+1)) := by
    intro n
    induction n with
    | zero =>
      intro g
      rw [zero_add, pow_one, mul_sub, map_sub, ← htr, mul_one, mul_one, sub_eq_zero]
      exact (ht g).symm
    | succ n ih =>
      intro g
      rw [pow_succ' _ (n+1), sub_mul, one_mul, mul_sub, map_sub, ih, hP _ ih, sub_zero]
  refine ⟨1-C, by simp [hc], fun n => ?_⟩
  simpa only [map_one, one_mul] using hp n 1

theorem denseTrace {k Γ Y : Type} [NontriviallyNormedField k] [Group Γ] [TopologicalSpace Γ]
    {d : ℕ} (U A : Γ →* Matrix (Fin d) (Fin d) k) (F : Y → Γ) (S : Set Y)
    (hU : Continuous U) (hA : Continuous A)
    (hd : Dense {g : Γ | ∃ y ∈ S, ∃ h : Γ, g = h * F y * h⁻¹})
    (hc : ∀ y ∈ S, (U (F y)).charpoly = (A (F y)).charpoly) :
    ∀ g, (U g).trace = (A g).trace := by
  have eq (B : Γ →* Matrix (Fin d) (Fin d) k) (h g : Γ) :
      (B (h * g * h⁻¹)).trace = (B g).trace := by
    rw [map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]
  intro g
  refine closure_minimal (s := {g : Γ | ∃ y ∈ S, ∃ h : Γ, g = h * F y * h⁻¹})
      (t := {g : Γ | (U g).trace = (A g).trace}) ?_
      (isClosed_eq hU.matrix_trace hA.matrix_trace) (hd g)
  rintro _ ⟨y,hy,h,rfl⟩
  change (U (h * F y * h⁻¹)).trace = (A (h * F y * h⁻¹)).trace
  rw [eq, eq, Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff, hc y hy]
end LeviTwist

namespace LeviTwist

/-- Field-independent variant of the argument of `ed_one` in the accepted
`Conjectures.LanglandsBridges.BridgeV2ExcursionDeterminantSeparator`.
Use the image of the augmentation span on a basis as the submodule to split. -/
theorem splitOne {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (_ι : k ≃+* ℂ) (ρ : Representation k Γ V)
    (hss : ∀ U : Submodule k V, (∀ w x, x ∈ U → ρ w x ∈ U) →
      ∃ U' : Submodule k V, (∀ w x, x ∈ U' → ρ w x ∈ U') ∧ IsCompl U U')
    (hinv : ∀ x, (∀ w, ρ w x = x) → x = 0) :
    (1 : Module.End k V) ∈ Submodule.span k (Set.range fun w => ρ w - 1) := by
  let S := Algebra.adjoin k (Set.range ρ)
  have hρ (g : Γ) : ρ g ∈ S := Algebra.subset_adjoin ⟨g, rfl⟩
  have hsemi : IsSemisimpleModule S V := by
    refine (isSemisimpleModule_iff S V).mpr ⟨fun U => ?_⟩
    obtain ⟨L, hL, hcompl⟩ := hss (U.restrictScalars k)
      (fun g x hx => U.smul_mem ⟨ρ g, hρ g⟩ hx)
    have hstable : ∀ A ∈ S, ∀ x ∈ L, A x ∈ L := by
      intro A hA
      induction hA using Algebra.adjoin_induction with
      | mem A hA =>
        obtain ⟨g, rfl⟩ := hA
        exact hL g
      | algebraMap a => exact fun x hx => L.smul_mem a hx
      | add A B _ _ hA hB => exact fun x hx => L.add_mem (hA x hx) (hB x hx)
      | mul A B _ _ hA hB => exact fun x hx => hA _ (hB x hx)
    let M : Submodule S V :=
      { L.toAddSubmonoid with smul_mem' := fun A x hx => hstable A.val A.property x hx }
    refine ⟨M, Submodule.disjoint_def.mpr (fun x hx hy =>
      Submodule.disjoint_def.mp hcompl.disjoint x hx hy), ?_⟩
    rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    have hx : x ∈ U.restrictScalars k ⊔ L := by
      rw [hcompl.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨a, ha, b, hb, he⟩
  let J := Submodule.span k (Set.range fun g => ρ g - 1)
  have gen (g : Γ) : ρ g - 1 ∈ J := Submodule.subset_span ⟨g, rfl⟩
  have mulJ : ∀ A ∈ S, ∀ B ∈ J, A * B ∈ J := by
    intro A hA
    induction hA using Algebra.adjoin_induction with
    | mem A hA =>
      obtain ⟨g, rfl⟩ := hA
      intro B hB
      induction hB using Submodule.span_induction with
      | mem B hB =>
        obtain ⟨w, rfl⟩ := hB
        have he : ρ g * (ρ w - 1) = (ρ (g*w) - 1) - (ρ g - 1) := by
          rw [map_mul, mul_sub, mul_one]
          abel
        rw [he]
        exact J.sub_mem (gen _) (gen _)
      | zero => rw [mul_zero]; exact J.zero_mem
      | add A B _ _ hA hB => rw [mul_add]; exact J.add_mem hA hB
      | smul a B _ hB => rw [mul_smul_comm]; exact J.smul_mem a hB
    | algebraMap a =>
      intro B hB
      rw [← Algebra.smul_def]
      exact J.smul_mem a hB
    | add A B _ _ hA hB =>
      intro C hC
      rw [add_mul]
      exact J.add_mem (hA C hC) (hB C hC)
    | mul A B _ _ hA hB =>
      intro C hC
      rw [mul_assoc]
      exact hA _ (hB C hC)
  let e := Module.finBasis k V
  let β : Fin (Module.finrank k V) → V := fun i => e i
  let N : Submodule S (Fin (Module.finrank k V) → V) :=
    Submodule.ofLinearComb {f | ∃ B ∈ J, ∀ i, f i = B (e i)}
      ⟨0, 0, J.zero_mem, fun _ => rfl⟩ (by
        rintro f ⟨A,hA,ha⟩ g ⟨B,hB,hb⟩ x y
        refine ⟨x.val * A + y.val * B, J.add_mem (mulJ _ x.property _ hA)
          (mulJ _ y.property _ hB), fun i => ?_⟩
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, ha, hb, LinearMap.add_apply]
        rfl)
  obtain ⟨M, hM⟩ := exists_isCompl N
  have hβ : β ∈ N ⊔ M := by rw [hM.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨f, hf, g, hg, he⟩ := Submodule.mem_sup.mp hβ
  have hg0 : g = 0 := by
    funext i
    apply hinv
    intro w
    let A : S := ⟨ρ w - 1, S.sub_mem (hρ w) S.one_mem⟩
    have ha : A • β ∈ N := ⟨ρ w - 1, gen w, fun _ => rfl⟩
    have hzero : A • g = 0 := by
      refine Submodule.disjoint_def.mp hM.disjoint _ ?_ (M.smul_mem A hg)
      rw [← he, smul_add] at ha
      simpa only [add_sub_cancel_left] using N.sub_mem ha (N.smul_mem A hf)
    exact sub_eq_zero.mp (show ρ w (g i) - g i = 0 from congrFun hzero i)
  rw [hg0, add_zero] at he
  obtain ⟨B, hB, hBe⟩ := hf
  have h1 : B = 1 := e.ext fun i => (hBe i).symm.trans (congrFun he i)
  rwa [h1] at hB

end LeviTwist

namespace LeviTwist

theorem noFixed {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (B : Module.End k V) (v : V) (hn : v ≠ 0) (hv : B v = v)
    (ht : ∀ n : ℕ, LinearMap.trace k V (B ^ (n+1)) = 0) : False := by
  let U := Submodule.span k (Set.range (fun n : ℕ => B ^ n))
  have mem (n : ℕ) : B ^ n ∈ U := Submodule.subset_span ⟨n, rfl⟩
  have aux (C : Module.End k V) (hC : C ∈ U) : B * C ∈ U ∧ Commute B C ∧
      ∀ m : ℕ, LinearMap.trace k V (B ^ (m+1) * C) = 0 := by
    unfold U at hC
    induction hC using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      refine ⟨by rw [← pow_succ']; exact mem _, Commute.self_pow _ _, ?_⟩
      intro m
      rw [← pow_add, Nat.add_right_comm m 1 n]
      exact ht _
    | zero => simp [Commute, SemiconjBy]
    | add x y _ _ hx hy =>
      refine ⟨by rw [mul_add]; exact U.add_mem hx.1 hy.1, hx.2.1.add_right hy.2.1, ?_⟩
      intro m
      rw [mul_add, map_add, hx.2.2 m, hy.2.2 m, add_zero]
    | smul c x _ hx =>
      refine ⟨by rw [mul_smul_comm]; exact U.smul_mem c hx.1, ?_, ?_⟩
      · show B * (c • x) = (c • x) * B
        rw [mul_smul_comm, smul_mul_assoc, hx.2.1.eq]
      · intro m
        rw [mul_smul_comm, map_smul, hx.2.2 m, smul_zero]
  -- Stabilize multiplication by B inside the span of its powers.
  let T : Module.End k U := (LinearMap.mulLeft k B).restrict (fun C hC => (aux C hC).1)
  have ap (m : ℕ) (x : U) : ((T ^ m) x).val = B ^ m * x.val := by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_mul]; rfl
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change B * ((T ^ m) x).val = B ^ (m+1) * x.val
      rw [ih, pow_succ', mul_assoc]
  obtain ⟨n, he⟩ := Filter.eventually_atTop.mp (LinearMap.eventually_iInf_range_pow_eq T)
  let i := n + 1
  have hi : n ≤ i := Nat.le_succ _
  have hr : LinearMap.range (T ^ i) = LinearMap.range (T ^ (i + i)) :=
    (he i hi).symm.trans (he (i + i) (hi.trans (Nat.le_add_right _ _)))
  let z : U := ⟨1, by simpa using mem 0⟩
  have hz : (T ^ i) z ∈ LinearMap.range (T ^ (i + i)) := by
    rw [← hr]
    exact LinearMap.mem_range_self _ _
  obtain ⟨d, hd⟩ := hz
  have hb : B ^ (i + i) * d.val = B ^ i := by
    have h : ((T ^ (i + i)) d).val = ((T ^ i) z).val := congrArg Subtype.val hd
    rw [ap, ap, show z.val = 1 from rfl, mul_one] at h
    exact h
  -- This polynomial in B is a projection fixing the image of B^i.
  let e := B ^ i * d.val
  have ha := aux d.val d.property
  have eq : e * B ^ i = B ^ i := by
    unfold e
    rw [mul_assoc, ← (ha.2.1.pow_left i).eq, ← mul_assoc, ← pow_add, hb]
  have eid : IsIdempotentElem e := by
    show e * (B ^ i * d.val) = e
    rw [← mul_assoc, eq]
  have ez : e = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero eid (ha.2.2 n)
  rw [ez, zero_mul] at eq
  have fixed (m : ℕ) : (B ^ m) v = v := by
    induction m with
    | zero => rw [pow_zero]; rfl
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, hv]
  apply hn
  calc
    v = (B ^ i) v := (fixed i).symm
    _ = 0 := by rw [← eq]; rfl

end LeviTwist

theorem Conjectures.LanglandsBridges.V3OccurLeviTwistCuspCertificate : (by
  classical
  exact
    ∀ (k Γ Y X P Z : Type) [NontriviallyNormedField k] [IsAlgClosed k] [CharZero k]
      [Group Γ] [TopologicalSpace Γ] [PartialOrder P] [WellFoundedLT P]
      (ι : k ≃+* ℂ) (d : ℕ) (U : Γ →* Matrix (Fin d) (Fin d) k)
      (F : Y → Γ) (deg : Y → ℕ) (mass : X → ℕ)
      (K : Y → ℕ → X → X → ℂ) (f : X → ℂ) (N : Y → ℕ → ℕ)
      (len : P → Z → ℕ) (arg : ∀ p z, Fin (len p z) → X)
      (wt : ∀ p z, Fin (len p z) → ℂ)
      (R : P → Type) [∀ p, CommRing (R p)] [∀ p, Algebra ℂ (R p)]
      [∀ p, Algebra.FiniteType ℂ (R p)] (a : ∀ p, Y → ℕ → R p)
      (act : ∀ p, R p →ₐ[ℂ] Module.End ℂ (Z → ℂ)),
    let coeff := fun y j => ι ((U (F y)).charpoly.coeff j)
    let T := fun y j (h : X → ℂ) (x : X) => ∑ᶠ z, K y j x z * h z
    let L := fun h b : X → ℂ => ∑ᶠ x, b x * h x / (mass x : ℂ)
    let diff := fun y j (h : X → ℂ) => T y j h - coeff y j • h
    let gap := fun p y j => a p y j - algebraMap ℂ (R p) (coeff y j)
    let ct := fun p (h : X → ℂ) z => ∑ i, wt p z i * h (arg p z i)
    let lower := fun p h => ∀ q, q < p → ct q h = 0
    Continuous U →
    (∀ W : Submodule k (Fin d → k), (∀ g x, x ∈ W → (U g).mulVec x ∈ W) →
      ∃ W' : Submodule k (Fin d → k), (∀ g x, x ∈ W' → (U g).mulVec x ∈ W') ∧ IsCompl W W') →
    (∀ x, (∀ g, (U g).mulVec x = x) → x = 0) →
    (∀ y, 0 < deg y) →
    (∀ y t, (U (F y)).charpoly.IsRoot t → ‖t‖ = 1) →
    (∀ z : kˣ, ‖(z : k)‖ = 1 → ∃ ψ : Γ →* kˣ,
      Continuous (fun g => (ψ g : k)) ∧ ∀ y, ψ (F y) = z ^ deg y) →
    (∀ x, 0 < mass x) →
    (∀ y j x, (Function.support (K y j x)).Finite) →
    (∀ y j x z, (mass z : ℂ) * K y j x z = (mass x : ℂ) * K y j z x) →
    (∀ y j, j ≤ d → 0 < N y j ∧ ∀ b : X → ℂ, (Function.support b).Finite →
      L f (((diff y j)^[N y j]) b) = 0) →
    (∀ p z, ∑ i, wt p z i = 1) →
    (∀ p y j h, j ≤ d → lower p h →
      lower p (T y j h) ∧ ct p (T y j h) = act p (a p y j) (ct p h)) →
    (∀ p (χ : R p →ₐ[ℂ] ℂ), ∃ (A : Γ →* Matrix (Fin d) (Fin d) k) (u : Fin d → kˣ)
      (S : Set Y) (y₀ : Y) (v : Fin d → k),
      Continuous A ∧ Dense {g : Γ | ∃ y ∈ S, ∃ h : Γ, g = h * F y * h⁻¹} ∧ y₀ ∈ S ∧
      (A (F y₀)).IsUpperTriangular ∧ (∀ i, ‖A (F y₀) i i‖ = 1) ∧
      (∀ g i j, A g i j ≠ 0 → u i = u j) ∧
      v ≠ 0 ∧ (∀ g, (A g).mulVec v = v) ∧ (∀ i, v i ≠ 0 → u i = 1) ∧
      ∀ y ∈ S, ∀ j, j ≤ d → χ (a p y j) =
        ι (((Matrix.diagonal fun i => (u i : k) ^ deg y) * A (F y)).charpoly.coeff j)) →
    (∀ y j, j ≤ d → ((diff y j)^[N y j]) f = 0) ∧
    (∀ p, ∃ (B : Finset (Y × Fin (d+1))) (b : Y × Fin (d+1) → R p),
      ∑ i ∈ B, b i * gap p i.1 i.2.val ^ N i.1 i.2.val = 1) ∧
    ∀ p, ct p f = 0) := by
  classical
  intro k Γ Y X P Z _ _ _ _ _ _ _ ι d U F deg mass K f N len arg wt R _ _ _ a act
    coeff T L diff gap ct lower hU hss hinv hdeg hroot hlift hmass hfin hsym hweak _ htr hbound
  have hfirst : ∀ y j, j ≤ d → ((diff y j)^[N y j]) f = 0 :=
    KatoWeak.fromWeak mass K coeff f N d hmass hfin hsym hweak
  refine ⟨hfirst, LeviTwist.finish d coeff T f N len arg wt R a act htr hfirst ?_⟩
  intro p χ
  by_contra h
  push Not at h
  obtain ⟨A,u,S,y₀,v,hA,hd,hy₀,htri,hdiag,hblock,hv,hfix,hsupp,heq⟩ := hbound p χ
  obtain ⟨B,hB,hBv,hBS⟩ := LeviTwist.build U F deg A u S y₀ v
    hdeg hroot hlift hA hy₀ htri hdiag hblock hfix hsupp
    (fun y hy j hj => ι.injective ((h y j hj).symm.trans (heq y hy j hj)))
  let mat : Matrix (Fin d) (Fin d) k →* Module.End k (Fin d → k) :=
    Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom
  let ρ : Representation k Γ (Fin d → k) := mat.comp U
  let τ : Representation k Γ (Fin d → k) := mat.comp B
  have htrace : ∀ g, LinearMap.trace k (Fin d → k) (ρ g) =
      LinearMap.trace k (Fin d → k) (τ g) := by
    intro g
    change LinearMap.trace k _ (U g).toLin' = LinearMap.trace k _ (B g).toLin'
    rw [Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq]
    exact LeviTwist.denseTrace U B F S hU hB hd hBS g
  have hsep := LeviTwist.splitOne ι ρ hss hinv
  obtain ⟨C, hCv, hCt⟩ := LeviTwist.pair ρ τ v hBv htrace hsep
  exact LeviTwist.noFixed C v hv hCv hCt
