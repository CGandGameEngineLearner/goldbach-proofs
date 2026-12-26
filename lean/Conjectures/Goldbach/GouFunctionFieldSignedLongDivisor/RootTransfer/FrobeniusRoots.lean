import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.SignLimit
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Compat.TraceMass

/-!
# Permuting a list of all geometric roots

The root list has exactly the given length and includes multiplicity.
A power of Frobenius fixes the polynomial, so it reorders this list.
In the separable case fixed indices count roots over extensions.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Finset Filter TgfqtShortProof Dwork Polynomial

namespace RootTransfer

variable {n p d s : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Field K] in
theorem listing (m : Multiset K) (h : m.card = n) :
    ∃ v : Fin n → K, univ.val.map v = m := by
  subst n
  have he : m.card = m.toList.length := by simp
  suffices ∃ v : Fin m.toList.length → K, univ.val.map v = m by rwa [he]
  exact ⟨m.toList.get,by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]⟩

theorem split_list {f : K[X]} (hf : f.IsMonicOfDegree n) (hs : f.Splits) :
    ∃ v : Fin n → K, f = rootPoly v := by
  obtain ⟨v,hv⟩ := listing f.roots (hs.natDegree_eq_card_roots.symm.trans hf.natDegree_eq)
  refine ⟨v,?_⟩
  conv_lhs => rw [hs.eq_prod_roots_of_monic hf.monic,hv.symm,Multiset.map_map]
  rfl

theorem reorder {v w : Fin n → K} (h : rootPoly v = rootPoly w) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, v (τ i) = w i := by
  have he : occupy v = occupy w := by
    apply Subtype.ext
    funext a
    apply Fin.ext
    change Fintype.card {i // v i = a} = Fintype.card {i // w i = a}
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have hh := congrArg (rootMultiplicity a) h
    rw [rootPoly_mult,rootPoly_mult] at hh
    simpa only [eq_comm] using hh
  obtain ⟨τ,hτ⟩ := occupy_same he
  exact ⟨τ,fun i => congrFun hτ i⟩

abbrev Geom (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

def embed (p d s : ℕ) [Fact p.Prime] : FExt p d s →+* Geom p := (FqSubfield p d s).subtype

theorem fixed_coeff (hd : 1 ≤ d) (hs : 1 ≤ s) :
    (iterateFrobenius (Geom p) p (d*s)).comp (embed p d s) = embed p d s := by
  ext x
  rw [RingHom.comp_apply,iterateFrobenius_def]
  exact (mem_fqSubfield_of_pos hd hs).mp x.property

theorem frob_roots (hd : 1 ≤ d) (hs : 1 ≤ s) {f : (FExt p d s)[X]}
    (hf : f.IsMonicOfDegree n) :
    ∃ (v : Fin n → Geom p) (τ : Equiv.Perm (Fin n)),
      f.map (embed p d s) = rootPoly v ∧ ∀ i, v (τ i) = v i ^ (p^(d*s)) := by
  have hdeg : (f.map (embed p d s)).IsMonicOfDegree n :=
    ⟨(natDegree_map _).trans hf.natDegree_eq,hf.monic.map _⟩
  obtain ⟨v,hv⟩ := split_list hdeg (IsAlgClosed.splits _)
  have he : rootPoly v = rootPoly (raised v (p^(d*s))) := by
    have h : (rootPoly v).map (iterateFrobenius _ p (d*s)) = rootPoly v := by
      rw [← hv,Polynomial.map_map,fixed_coeff hd hs]
    rw [← h]
    simp only [rootPoly,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,
      iterateFrobenius_def,raised]
  obtain ⟨τ,hτ⟩ := reorder he
  exact ⟨v,τ,hv,hτ⟩

theorem sf_iff {f : (FExt p d s)[X]} {v : Fin n → Geom p}
    (hv : f.map (embed p d s) = rootPoly v) : Squarefree f ↔ Function.Injective v := by
  rw [← PerfectField.separable_iff_squarefree,← Polynomial.separable_map (embed p d s),hv,
    rootPoly,separable_prod_X_sub_C_iff]

theorem perm_power (τ : Equiv.Perm (Fin n)) (k : ℕ) : (perm K τ)^k = perm K (τ^k) := by
  induction k with
  | zero =>
    ext i j
    simp [perm,Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ,pow_succ' τ,ih]
    ext i j
    rw [perm_mul]
    simp [perm,Equiv.Perm.mul_apply]
    rfl

theorem frob_iter {v : Fin n → K} {τ : Equiv.Perm (Fin n)} {q : ℕ}
    (hτ : ∀ i, v (τ i) = v i ^ q) (k : ℕ) (i : Fin n) :
    v ((τ^k) i) = v i ^ (q^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' τ,Equiv.Perm.mul_apply,hτ,ih,pow_succ,pow_mul]

theorem extension_eval (hd : 1 ≤ d) (hs : 1 ≤ s) {k : ℕ} (hk : 1 ≤ k)
    {f : (FExt p d s)[X]} {v : Fin n → Geom p} (hv : f.map (embed p d s) = rootPoly v)
    (x : FExt p d (s*k)) :
    (f.map (relIncl p hd hs hk)).eval x = 0 ↔ ∃ i, v i = x.val := by
  have he : (embed p d (s*k)).comp (relIncl p hd hs hk) = embed p d s := rfl
  rw [← (embed p d (s*k)).injective.eq_iff,← eval_map_apply,Polynomial.map_map,he,hv,
    map_zero,rootPoly,eval_prod,prod_eq_zero_iff]
  simp [embed,eq_comm,sub_eq_zero]

theorem fixed_card (hd : 1 ≤ d) (hs : 1 ≤ s) {k : ℕ} (hk : 1 ≤ k)
    {f : (FExt p d s)[X]} {v : Fin n → Geom p} (hv : f.map (embed p d s) = rootPoly v)
    (hin : Function.Injective v) {τ : Equiv.Perm (Fin n)}
    (hτ : ∀ i, v (τ i) = v i ^ (p^(d*s))) (hf : f.Monic) :
    (univ.filter fun i => (τ^k) i = i).card = factorCount f k := by
  have he (i : Fin n) : v i ∈ FqSubfield p d (s*k) ↔ (τ^k) i = i := by
    rw [mem_fqSubfield_of_pos hd (Nat.mul_pos hs hk),← Nat.mul_assoc,pow_mul,← frob_iter hτ,
      hin.eq_iff]
  rw [rel_root_eq hd hs hk hf]
  refine card_bij (fun i hi => ⟨v i,(he i).mpr (mem_filter.mp hi).2⟩) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(extension_eval hd hs hk hv _).mpr ⟨i,rfl⟩⟩
  · intro i hi j hj hij
    exact hin (congrArg Subtype.val hij)
  · intro x hx
    obtain ⟨i,hi⟩ := (extension_eval hd hs hk hv x).mp (mem_filter.mp hx).2
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,(he i).mp (hi.symm ▸ x.property)⟩,Subtype.ext hi⟩

theorem perm_zeta (hd : 1 ≤ d) (hs : 1 ≤ s)
    {f : (FExt p d s)[X]} {v : Fin n → Geom p} (hv : f.map (embed p d s) = rootPoly v)
    (hin : Function.Injective v) {τ : Equiv.Perm (Fin n)}
    (hτ : ∀ i, v (τ i) = v i ^ (p^(d*s))) (hf : f.Monic) :
    IsZeta (fun i => -(factorCount f i : ℂ_[p])) (finiteZeta (perm ℂ_[p] τ)) := by
  refine (matrixZeta (perm ℂ_[p] τ)).alter fun k hk => ?_
  rw [perm_power,← fixed_card hd hs hk hv hin hτ hf]
  simp only [Matrix.trace,Matrix.diag_apply,perm,Matrix.of_apply,Finset.sum_boole]

theorem zeta_unique {F G : PS ℂ_[p]} {T : ℕ → ℂ_[p]} (h : IsZeta T F) (g : IsZeta T G) :
    F = G := by
  ext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k = 0
    · rw [hk,PowerSeries.coeff_zero_eq_constantCoeff,h.1,g.1]
    rw [h.recursion (by omega),g.recursion (by omega)]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [ih (k-j) (by have := (mem_Icc.mp hj).1; omega)]

theorem finiteZeta_top (M : Matrix (Fin n) (Fin n) ℂ_[p]) :
    PowerSeries.coeff n (finiteZeta M) = (-1:ℂ_[p])^n * M.det := by
  rw [finiteZeta_coeff,sum_eq_single_of_mem univ (mem_univ _),card_univ,Fintype.card_fin,
    ite_eq_left rfl,minorValue]
  · have he : (M.submatrix (Subtype.val : ↥(univ : Finset (Fin n)) → Fin n) Subtype.val).det =
        M.det := by
      let e : ↥(univ : Finset (Fin n)) ≃ Fin n :=
        ⟨Subtype.val,fun i => ⟨i,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
      exact Matrix.det_submatrix_equiv_self e M
    rw [he]
  · intro s _ hs
    apply ite_eq_right
    intro h
    exact hs (eq_univ_of_card s (h.trans (Fintype.card_fin n).symm))

end RootTransfer
