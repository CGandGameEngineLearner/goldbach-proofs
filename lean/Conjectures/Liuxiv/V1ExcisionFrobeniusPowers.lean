import Mathlib

namespace L425

variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

lemma transport {a : Module.End K X} {b : Module.End K Y} {u : X →ₗ[K] Y}
    (h : b.comp u = u.comp a) (r : ℕ) : (b ^ r).comp u = u.comp (a ^ r) := by
  induction r with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    ext x
    change b (((b ^ n).comp u) x) = u (a ((a ^ n) x))
    rw [ih]
    exact DFunLike.congr_fun h _

lemma stable {a : Module.End K X} {b : Module.End K Y} {u : X →ₗ[K] Y}
    (h : b.comp u = u.comp a) : ∀ y ∈ LinearMap.range u, b y ∈ LinearMap.range u := by
  rintro _ ⟨x,rfl⟩
  exact ⟨a x,(DFunLike.congr_fun h x).symm⟩

lemma van [FiniteDimensional K Y] (f : X →ₗ[K] Y) (a : Module.End K (LinearMap.range f))
    (h : f = 0) : a.charpoly = 1 ∧ LinearMap.trace K _ a = 0 := by
  subst f
  have hs : Subsingleton (LinearMap.range (0 : X →ₗ[K] Y)) := by
    rw [LinearMap.range_zero]
    infer_instance
  rw [show a = 0 from Subsingleton.elim _ _]
  simp [LinearMap.charpoly_zero,Module.finrank_zero_of_subsingleton]

end L425

namespace L425

open Module.Basis

lemma step {K U V W : Type} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (b : Module.End K V) (c : Module.End K W)
    (h : Function.Exact f g) (hcg : c.comp g = g.comp b)
    (hf : ∀ x ∈ f.range, b x ∈ f.range) (hg : ∀ x ∈ g.range, c x ∈ g.range) :
    b.charpoly = (b.restrict hf).charpoly * (c.restrict hg).charpoly ∧
    LinearMap.trace K V b =
      LinearMap.trace K f.range (b.restrict hf) + LinearMap.trace K g.range (c.restrict hg) := by
  classical
  let e : (V ⧸ f.range) ≃ₗ[K] g.range :=
    (Submodule.quotEquivOfEq _ _ h.linearMap_ker_eq.symm).trans g.quotKerEquivRange
  have he (x : V) : e (f.range.mkQ x) = g.rangeRestrict x := rfl
  let m := Module.finrank K f.range
  let n := Module.finrank K g.range
  let A : Module.Basis (Fin m) K f.range := Module.finBasis K _
  let C : Module.Basis (Fin n) K g.range := Module.finBasis K _
  let Q := C.map e.symm
  let B := sumQuot A Q
  let T : Matrix (Fin m) (Fin n) K := Matrix.of fun i j =>
    (B.repr (b (B (Sum.inr j)))) (Sum.inl i)
  have hb : LinearMap.toMatrix B B b =
      Matrix.fromBlocks (LinearMap.toMatrix A A (b.restrict hf)) T 0
        (LinearMap.toMatrix C C (c.restrict hg)) := by
    ext (i | i) (j | j)
    · simp only [B, sumQuot_inl, Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply]
      apply sumQuot_repr_inl_of_mem
    · simp [LinearMap.toMatrix_apply, T]
    · simp only [B, sumQuot_inl, Matrix.fromBlocks_apply₂₁, LinearMap.toMatrix_apply,
        Matrix.zero_apply]
      exact sumQuot_repr_inr_of_mem A Q _ (hf _ (A j).property) i
    · simp only [B, Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply, sumQuot_repr_inr]
      have hq : f.range.mkQ (B (Sum.inr j)) = Q j := sumQuot_inr A Q j
      have hq' : g.rangeRestrict (B (Sum.inr j)) = C j := by
        rw [← he, hq]
        simp [Q]
      have hq'' : e (f.range.mkQ (b (B (Sum.inr j)))) = c.restrict hg (C j) := by
        rw [he, ← hq']
        exact Subtype.ext (LinearMap.congr_fun hcg _).symm
      change C.repr (e (f.range.mkQ (b (B (Sum.inr j))))) i = _
      rw [hq'']
  constructor
  · rw [← LinearMap.charpoly_toMatrix b B, hb, Matrix.charpoly_fromBlocks_zero₂₁,
      LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]
  · rw [LinearMap.trace_eq_matrix_trace K B, hb, LinearMap.trace_eq_matrix_trace K A,
      LinearMap.trace_eq_matrix_trace K C, Matrix.trace, Fintype.sum_sum_type]
    rfl

end L425


namespace L425

lemma sum {K : Type} [Field K] (A B C U V D : ℤ → K) (l h : ℤ)
    (ha : ∀ i, A (i+1) = D i + U (i+1))
    (hb : ∀ i, B i = U i + V i) (hc : ∀ i, C i = V i + D i)
    (hd : ∀ i, i < l ∨ h ≤ i → D i = 0) :
    let P := Finset.Icc l h
    (∑ i ∈ P, (-1 : K) ^ i.natAbs * B i) =
      ∑ i ∈ P, (-1 : K) ^ i.natAbs * (A i + C i) := by
  intro P
  let f (i : ℤ) := (-1 : K) ^ i.natAbs * D i
  have hf (i : ℤ) (hi : i < l ∨ h ≤ i) : f i = 0 := by simp [f,hd i hi]
  have eq : (∑ i ∈ P, f (i-1)) = ∑ i ∈ P, f i := by
    rw [← Finset.sum_subset (show Finset.Ioc l h ⊆ P from Finset.Ioc_subset_Icc_self)
          (f := fun i => f (i-1)) (by
            intro i hi hi'
            simp only [P, Finset.mem_Icc, Finset.mem_Ioc] at *
            exact hf _ (by omega)),
        ← Finset.sum_subset (show Finset.Ico l h ⊆ P from Finset.Ico_subset_Icc_self)
          (f := f) (by
            intro i hi hi'
            simp only [P, Finset.mem_Icc, Finset.mem_Ico] at *
            exact hf _ (by omega))]
    refine Finset.sum_bij' (fun i _ => i-1) (fun j _ => j+1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Ioc] at hi; rw [Finset.mem_Ico]; omega
    · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_Ioc]; omega
    · intro i _; exact sub_add_cancel _ _
    · intro i _; exact add_sub_cancel_right _ _
    · intro i _; rfl
  have sg (i : ℤ) : (-1 : K)^i.natAbs = -((-1:K)^(i-1).natAbs) := by
    rcases (show i.natAbs = (i-1).natAbs + 1 ∨ (i-1).natAbs = i.natAbs + 1 by omega) with h|h
    · rw [h,pow_succ]; ring
    · rw [h,pow_succ]; ring
  have hy (i : ℤ) : (-1:K)^i.natAbs * (A i + C i) =
      (-1:K)^i.natAbs * B i + (f i - f (i-1)) := by
    have hh := ha (i-1)
    rw [sub_add_cancel] at hh
    unfold f
    rw [hh,hb,hc,sg]
    ring
  simp_rw [hy]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,eq,sub_self,add_zero]

end L425


namespace L425

open Finset

lemma prod {K : Type} [Field K] (A B C U V D : ℤ → Polynomial K) (l h : ℤ)
    (ha : ∀ i, A (i+1) = D i * U (i+1)) (hb : ∀ i, B i = U i * V i)
    (hc : ∀ i, C i = V i * D i) (hd : ∀ i, i < l ∨ h ≤ i → D i = 1) :
    let P := Finset.Icc l h
    let E := P.filter fun i => Even i
    let O := P.filter fun i => ¬ Even i
    (∏ i ∈ E, B i) * (∏ i ∈ O, A i * C i) =
      (∏ i ∈ O, B i) * (∏ i ∈ E, A i * C i) := by
  intro P E O
  have swap (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q]
      (he : ∀ i, p i ↔ q (i+1)) :
      (∏ i ∈ P.filter p, D i) = ∏ i ∈ P.filter q, D (i-1) := by
    refine prod_bij_ne_one (fun i _ _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi hn
      have hh := mt (hd i) hn
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), (he i).mp (mem_filter.mp hi).2⟩
    · intro i _ _ j _ _ hij
      exact add_right_cancel hij
    · intro i hi hn
      have hh := mt (hd (i-1)) hn
      refine ⟨i-1,mem_filter.mpr ⟨mem_Icc.mpr (by omega),(he (i-1)).mpr ?_⟩,hn,by omega⟩
      simpa only [sub_add_cancel] using (mem_filter.mp hi).2
    · intro i _ _
      rw [add_sub_cancel_right]
  have he : (∏ i ∈ E, D i) = ∏ i ∈ O, D (i-1) :=
    swap Even (fun i => ¬ Even i) (by intro i; simp)
  have ho : (∏ i ∈ O, D i) = ∏ i ∈ E, D (i-1) :=
    swap (fun i => ¬ Even i) Even (by intro i; simp)
  have fac (i : ℤ) : A i * C i = B i * (D (i-1) * D i) := by
    have e : A i = D (i-1) * U i := by simpa using ha (i-1)
    rw [e,hb,hc]
    ac_rfl
  simp_rw [fac, prod_mul_distrib]
  rw [← he,← ho]
  ac_rfl

end L425


theorem Conjectures.Liuxiv.V1ExcisionFrobeniusPowers : (∀ (K : Type) [Field K] (A B C : ℤ → Type)
  [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]
  [∀ i, Module K (A i)] [∀ i, Module K (B i)] [∀ i, Module K (C i)]
  [∀ i, FiniteDimensional K (A i)] [∀ i, FiniteDimensional K (B i)]
  [∀ i, FiniteDimensional K (C i)]
  (u : ∀ i, A i →ₗ[K] B i) (v : ∀ i, B i →ₗ[K] C i) (δ : ∀ i, C i →ₗ[K] A (i+1))
  (a : ∀ i, Module.End K (A i)) (b : ∀ i, Module.End K (B i))
  (c : ∀ i, Module.End K (C i)) (l h : ℤ),
  (∀ i, Function.Exact (u i) (v i) ∧ Function.Exact (v i) (δ i) ∧
    Function.Exact (δ i) (u (i+1))) →
  (∀ i, (b i).comp (u i) = (u i).comp (a i) ∧ (c i).comp (v i) = (v i).comp (b i) ∧
    (a (i+1)).comp (δ i) = (δ i).comp (c i)) →
  (∀ i, i < l ∨ h < i → Subsingleton (A i) ∧ Subsingleton (B i) ∧ Subsingleton (C i)) →
  ∀ r : ℕ, let D := Finset.Icc l h
  let E := D.filter fun i => Even i
  let O := D.filter fun i => ¬ Even i
  (∏ i ∈ E, (b i ^ r).charpoly) * (∏ i ∈ O, (a i ^ r).charpoly * (c i ^ r).charpoly) =
    (∏ i ∈ O, (b i ^ r).charpoly) * (∏ i ∈ E, (a i ^ r).charpoly * (c i ^ r).charpoly) ∧
  (∑ i ∈ D, (-1 : K) ^ i.natAbs * LinearMap.trace K (B i) (b i ^ r)) =
    ∑ i ∈ D, (-1 : K) ^ i.natAbs *
      (LinearMap.trace K (A i) (a i ^ r) + LinearMap.trace K (C i) (c i ^ r))) := by

  intro K _ A B C _ _ _ _ _ _ _ _ _ u v δ a b c l h hex com supp r D E O
  have hu (i) := L425.transport (com i).1 r
  have hv (i) := L425.transport (com i).2.1 r
  have hd (i) := L425.transport (com i).2.2 r
  let U (i) := (b i ^ r).restrict (L425.stable (hu i))
  let V (i) := (c i ^ r).restrict (L425.stable (hv i))
  let W (i) := (a (i+1) ^ r).restrict (L425.stable (hd i))
  have h₁ (i) := L425.step (δ i) (u (i+1)) (a (i+1)^r) (b (i+1)^r)
    (hex i).2.2 (hu _) (L425.stable (hd i)) (L425.stable (hu _))
  have h₂ (i) := L425.step (u i) (v i) (b i^r) (c i^r)
    (hex i).1 (hv i) (L425.stable (hu i)) (L425.stable (hv i))
  have h₃ (i) := L425.step (v i) (δ i) (c i^r) (a (i+1)^r)
    (hex i).2.1 (hd i) (L425.stable (hv i)) (L425.stable (hd i))
  have h₀ (i) (o : i < l ∨ h ≤ i) : δ i = 0 := by
    rcases o with o|o
    · have := (supp i (.inl o)).2.2
      exact Subsingleton.elim _ _
    · have := (supp (i+1) (.inr (by omega))).1
      exact Subsingleton.elim _ _
  refine ⟨L425.prod (fun i => (a i^r).charpoly) (fun i => (b i^r).charpoly)
    (fun i => (c i^r).charpoly) (fun i => (U i).charpoly) (fun i => (V i).charpoly)
    (fun i => (W i).charpoly) l h (fun i => (h₁ i).1) (fun i => (h₂ i).1)
    (fun i => (h₃ i).1) (fun i o => (L425.van (δ i) (W i) (h₀ i o)).1), ?_⟩
  exact L425.sum (fun i => LinearMap.trace K _ (a i^r))
    (fun i => LinearMap.trace K _ (b i^r)) (fun i => LinearMap.trace K _ (c i^r))
    (fun i => LinearMap.trace K _ (U i)) (fun i => LinearMap.trace K _ (V i))
    (fun i => LinearMap.trace K _ (W i)) l h (fun i => (h₁ i).2)
    (fun i => (h₂ i).2) (fun i => (h₃ i).2) (fun i o => (L425.van (δ i) (W i) (h₀ i o)).2)
