import Lib.GroupScheme.Raynaud.ChartCharacterQuotient
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Algebra.Polynomial.Taylor

/-! # One determinant for the full prime-ideal relation module

A prime of the CM order may be nonprincipal. Lifting a simple residue root modulo the
square of the prime and avoiding all other primes above p supplies one
order element whose shifted tangent matrices present every character row.
-/

noncomputable section

namespace New.Raynaud

open Submodule Matrix
open scoped nonZeroDivisors

variable {O R κ : Type} [CommRing O] [CommRing R] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
private theorem row_mul_mem (A B : Matrix κ κ R) (i : κ) :
    (A * B) i ∈ span R (Set.range B) := by
  have eq : (A * B) i = ∑ k, A i k • B k := by
    ext l
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [eq]
  exact sum_mem fun k _ ↦ smul_mem _ _ (subset_span ⟨k,rfl⟩)

/-- If an auxiliary factor is prime to the residue characteristic, its
rows contribute no index in any matrix representation over the local ring. -/
theorem chartIdealRelations_of_coprime_factor [IsLocalRing R]
    (I J : Ideal O) (π : O) (fac : J * I = Ideal.span {π})
    (p : ℕ) (cop : IsCoprime J (Ideal.span {(p : O)}))
    (hpR : (p : IsLocalRing.ResidueField R) = 0) (ρ : O →+* Matrix κ κ R) :
    chartIdealRelations I ρ = span R (Set.range (ρ π)) := by
  have mem : π ∈ I :=
    (Ideal.mul_le_right (I := J) (J := I)) (fac.symm ▸ Ideal.mem_span_singleton_self π)
  have one : (1 : O) ∈ J ⊔ Ideal.span {(p : O)} := Ideal.isCoprime_iff_sup_eq.mp cop ▸ Submodule.mem_top
  obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp one
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hv
  let red := (IsLocalRing.residue R).mapMatrix (m := κ)
  have zero : (p : Matrix κ κ (IsLocalRing.ResidueField R)) = 0 := by
    ext i j
    simp [Matrix.natCast_apply, hpR]
  have eq' := congrArg (red.comp ρ) eq
  rw [hy] at eq'
  simp only [map_add, map_mul, map_natCast, zero, zero_mul, add_zero, map_one] at eq'
  have inv : IsUnit (ρ u) := by
    apply (ρ u).isUnit_iff_isUnit_det.mpr
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [RingHom.map_det]
    change (red (ρ u)).det ≠ 0
    rw [show red (ρ u) = 1 from eq', det_one]
    exact one_ne_zero
  obtain ⟨U, hU⟩ := inv
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨⟨a,k⟩,rfl⟩
    have memb : u * a.val ∈ Ideal.span {π} := fac ▸ (Ideal.mul_mem_mul hu a.property)
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton'.mp memb
    have e := congrArg ρ ht
    rw [map_mul, map_mul, ← hU] at e
    have factor : ρ a.val = ((↑U⁻¹ : Matrix κ κ R) * ρ t) * ρ π := by
      rw [mul_assoc, e, ← mul_assoc, Units.inv_mul, one_mul]
    change ρ a.val k ∈ span R (Set.range (ρ π))
    rw [factor]
    exact row_mul_mem _ _ k
  · apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact subset_span ⟨(⟨π,mem⟩,k),rfl⟩

omit [DecidableEq κ] in
/-- After any coefficient extension, killing the rows of a local generator
kills every ideal row in the same Lie chart. -/
theorem mulVec_eq_zero_of_chartIdealRelations {C : Type} [CommRing C] [Algebra R C]
    {I : Ideal O} {m : O → Matrix κ κ R} {π : O}
    (rows : chartIdealRelations I m = span R (Set.range (m π))) (v : κ → C)
    (kill : (m π).map (algebraMap R C) *ᵥ v = 0) {a : O} (ha : a ∈ I) :
    (m a).map (algebraMap R C) *ᵥ v = 0 := by
  let read := Fintype.linearCombination R v
  have all : chartIdealRelations I m ≤ read.ker := by
    rw [rows]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change Fintype.linearCombination R v (m π i) = 0
    simpa only [Fintype.linearCombination_apply,Algebra.smul_def,Matrix.mulVec,dotProduct,Matrix.map_apply,Pi.zero_apply] using congrFun kill i
  funext i
  have mem : m a i ∈ chartIdealRelations I m := subset_span ⟨(⟨a,ha⟩,i),rfl⟩
  have h : Fintype.linearCombination R v (m a i) = 0 := all mem
  simpa only [Fintype.linearCombination_apply,Algebra.smul_def,Matrix.mulVec,dotProduct,Matrix.map_apply,Pi.zero_apply] using h

/-- Finite successive readings separate the fixed summand when their degree
zero rows separate the kernel of the local uniformizer and its supported
action is nilpotent. The bound is independent of the tangent vector. -/
theorem separates_uniformizer_iterates {C α β : Type} [CommRing C] [Fintype α] [DecidableEq α]
    (M J : Matrix α α C) (G : Matrix β α C) (comm : Commute M J)
    (nil : IsNilpotent (M * J)) (separate : ∀ v, M *ᵥ v = 0 → G *ᵥ v = 0 → v = 0) :
    ∃ n : ℕ, ∀ v, J *ᵥ v = v → (∀ k < n, G *ᵥ ((M ^ k) *ᵥ v) = 0) → v = 0 := by
  obtain ⟨n,hn⟩ := nil
  refine ⟨n,?_⟩
  intro v fixed
  have idemp (k : ℕ) : (J ^ k) *ᵥ v = v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,← mulVec_mulVec,fixed,ih]
  have killed : (M ^ n) *ᵥ v = 0 := by
    have h := congrArg (· *ᵥ v) hn
    rwa [comm.mul_pow,← mulVec_mulVec,idemp,zero_mulVec] at h
  clear hn
  induction n with
  | zero => intro _; simpa using killed
  | succ k ih =>
    intro null
    apply ih
    · apply separate ((M ^ k) *ᵥ v)
      · rwa [mulVec_mulVec,← pow_succ']
      · exact null k (Nat.lt_succ_self _)
    · exact fun i hi ↦ null i (Nat.lt_succ_of_lt hi)

open Module Module.End in
/-- On a residue-character eigenspace, the first d translates of that
character's own row are a basis of its dual. Here d is the dimension of
the actual eigenspace, including the case d = 0. -/
theorem character_iterates_equiv {C α β : Type} [Field C] [Fintype α] [DecidableEq α]
    (M E : Matrix α α C) (G : Matrix β α C) (μ : β → C)
    (comm : Commute M E) (nil : IsNilpotent (M * E))
    (rows : ∀ k, (G k) ᵥ* E = μ k • G k) (distinct : Function.Injective μ)
    (separate : ∀ v, M *ᵥ v = 0 → G *ᵥ v = 0 → v = 0) (s : β) (unit : μ s ≠ 0) :
    let S := eigenspace E.mulVecLin (μ s)
    ∃ b : S ≃ₗ[C] (Fin (finrank C S) → C),
      ∀ v k, b v k = G s ⬝ᵥ ((M ^ k.val) *ᵥ (v : α → C)) := by
  let S := eigenspace E.mulVecLin (μ s)
  have stable (v : α → C) (hv : v ∈ S) : M *ᵥ v ∈ S := by
    have ev := mem_eigenspace_iff.mp hv
    change E *ᵥ v = μ s • v at ev
    apply mem_eigenspace_iff.mpr
    change E *ᵥ (M *ᵥ v) = _
    rw [mulVec_mulVec,← comm.eq,← mulVec_mulVec,ev,mulVec_smul]
  let T : Module.End C S := M.mulVecLin.restrict stable
  have iter (v : S) (n : ℕ) : ((T ^ n) v : α → C) = (M ^ n) *ᵥ v.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' T,mul_apply_eq_comp]
      change M *ᵥ (((T ^ n) v).val) = _
      rw [ih,mulVec_mulVec,← pow_succ']
  let row : S →ₗ[C] C := (Fintype.linearCombination C (G s)).comp S.subtype
  have evaluate (v : S) : row v = G s ⬝ᵥ v.val := by
    change Fintype.linearCombination C (G s) v.val = _
    simp [Fintype.linearCombination_apply,dotProduct,mul_comm]
  have detects (v : S) (hv : T v = 0) (hr : row v = 0) : v = 0 := by
    apply Subtype.ext
    apply separate v.val (congrArg Subtype.val hv)
    funext k
    by_cases ks : k = s
    · simpa only [ks,Matrix.mulVec,Pi.zero_apply,← evaluate] using hr
    have ev := mem_eigenspace_iff.mp v.property
    change E *ᵥ v.val = μ s • v.val at ev
    have eq := congrArg (G k ⬝ᵥ ·) ev
    rw [dotProduct_mulVec,rows,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at eq
    by_contra h
    exact distinct.ne ks (mul_right_cancel₀ h eq)
  obtain ⟨n,hn⟩ := nil
  have killed (v : S) : (T ^ n) v = 0 := by
    apply Subtype.ext
    rw [iter]
    have powEigen (k : ℕ) : (E ^ k) *ᵥ v.val = (μ s) ^ k • v.val := by
      induction k with
      | zero => simp
      | succ k ih =>
        have ev : E *ᵥ v.val = μ s • v.val := mem_eigenspace_iff.mp v.property
        rw [pow_succ' E,← mulVec_mulVec,ih,mulVec_smul,ev,smul_smul,pow_succ]
    have h := congrArg (· *ᵥ v.val) hn
    rw [comm.mul_pow,← mulVec_mulVec,powEigen,mulVec_smul,zero_mulVec] at h
    exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ unit)
  let d := finrank C S
  have cutoff (v : S) : (T ^ d) v = 0 :=
    ker_pow_le_ker_pow_finrank T n (show v ∈ LinearMap.ker (T ^ n) from killed v)
  let b : S →ₗ[C] (Fin d → C) := LinearMap.pi fun k ↦ row.comp (T ^ k.val)
  have inj : Function.Injective b := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have recover (k : ℕ) (endpt : (T ^ k) v = 0)
        (all : ∀ i < k, row ((T ^ i) v) = 0) : v = 0 := by
      induction k with
      | zero => simpa using endpt
      | succ k ih =>
        apply ih (detects _ ?_ (all k (Nat.lt_succ_self _))) (fun i hi ↦ all i (by omega))
        rwa [← mul_apply_eq_comp,← pow_succ']
    exact recover d (cutoff v) fun i hi ↦ congrFun hv ⟨i,hi⟩
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := b)
    (by simp [d])).mp inj
  exact ⟨LinearEquiv.ofBijective b ⟨inj,surj⟩,fun v k ↦ (evaluate _).trans (congrArg (G s ⬝ᵥ ·) (iter v k.val))⟩

/-- On the fixed summand of E^n, the tame average produces an E-eigenvector
preserving the given eigenrow and all its uniformizer translates. -/
theorem exists_eigenvector_preserving_row {C α : Type} [Field C] [Fintype α] [DecidableEq α]
    (M E : Matrix α α C) (comm : Commute M E) (n : ℕ) (hn : (n : C) ≠ 0)
    (μ : C) (root : μ ^ n = 1) (unit : μ ≠ 0) (g : α → C) (eigen : g ᵥ* E = μ • g)
    (v : α → C) (fixed : (E ^ n) *ᵥ v = v) :
    ∃ w : α → C, E *ᵥ w = μ • w ∧ ∀ k, g ⬝ᵥ ((M ^ k) *ᵥ w) = g ⬝ᵥ ((M ^ k) *ᵥ v) := by
  let Z := μ⁻¹ • E
  let S := ∑ i ∈ Finset.range n, Z ^ i
  have power : (Z ^ n) *ᵥ v = v := by
    simp [Z,smul_pow,inv_pow,root,fixed]
  have cycle := congrArg (· *ᵥ v) (mul_geom_sum Z n)
  change ((Z - 1) * S) *ᵥ v = (Z ^ n - 1) *ᵥ v at cycle
  rw [← mulVec_mulVec,sub_mulVec,one_mulVec,sub_mulVec,power,one_mulVec,sub_self,sub_eq_zero] at cycle
  have eig : E *ᵥ (S *ᵥ v) = μ • (S *ᵥ v) := by
    have h := congrArg (μ • ·) cycle
    simpa [Z,smul_mulVec,smul_smul,unit] using h
  refine ⟨(n : C)⁻¹ • (S *ᵥ v),by rw [mulVec_smul,eig,smul_comm],fun k ↦ ?_⟩
  let row := g ᵥ* (M ^ k)
  have rowZ : row ᵥ* Z = row := by
    change (g ᵥ* (M ^ k)) ᵥ* (μ⁻¹ • E) = _
    rw [vecMul_smul,vecMul_vecMul,(comm.pow_left k).eq,← vecMul_vecMul,eigen,smul_vecMul,
      smul_smul,inv_mul_cancel₀ unit,one_smul]
  have powerRow (i : ℕ) : row ᵥ* (Z ^ i) = row := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,← vecMul_vecMul,ih,rowZ]
  have sumRow : row ᵥ* S = (n : C) • row := by
    funext j
    simp only [S,vecMul,dotProduct,Matrix.sum_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    change ∑ i ∈ Finset.range n, (row ᵥ* Z ^ i) j = _
    simp [powerRow, nsmul_eq_mul]
  rw [dotProduct_mulVec,dotProduct_mulVec]
  change row ⬝ᵥ ((n : C)⁻¹ • (S *ᵥ v)) = row ⬝ᵥ v
  rw [dotProduct_smul,dotProduct_mulVec,sumRow,smul_dotProduct,smul_smul,inv_mul_cancel₀ hn,one_smul]

open Module Module.End in
open scoped Classical in
/-- Assemble the prescribed rows of every tame eigenspace into a single
inverse on the supported residue tangent. The complement is killed by U. -/
theorem exists_inverse_of_character_iterates {C α β : Type} [Field C] [Fintype α] [DecidableEq α] [Fintype β]
    (M E P : Matrix α α C) (G : Matrix β α C) (μ : β → C) (n : ℕ)
    (hn : (n : C) ≠ 0) (ep : E ^ n = P) (comm : Commute M E)
    (eigen : ∀ k, G k ᵥ* E = μ k • G k)
    (root : ∀ k, μ k ^ n = 1) (unit : ∀ k, μ k ≠ 0) (distinct : Function.Injective μ)
    (all : ∃ N : ℕ, ∀ v, P *ᵥ v = v → (∀ i < N, G *ᵥ ((M ^ i) *ᵥ v) = 0) → v = 0)
    (coords : ∀ k, let S := eigenspace E.mulVecLin (μ k)
      ∃ b : S ≃ₗ[C] (Fin (finrank C S) → C), ∀ v i, b v i = G k ⬝ᵥ ((M ^ i.val) *ᵥ v.val))
    (idem : P * P = P) :
    let d (k : β) := finrank C (eigenspace E.mulVecLin (μ k))
    let U : Matrix (Σ k, Fin (d k)) α C := fun t ↦ G t.1 ᵥ* (M ^ t.2.val)
    ∃ V : Matrix α (Σ k, Fin (d k)) C, U * V = 1 ∧ V * U = P := by
  classical
  let S (k : β) := eigenspace E.mulVecLin (μ k)
  let d (k : β) := finrank C (S k)
  let U : Matrix (Σ k, Fin (d k)) α C := fun t ↦ G t.1 ᵥ* (M ^ t.2.val)
  choose b coord using coords
  have evalU (v : α → C) (t : Σ k, Fin (d k)) :
      (U *ᵥ v) t = G t.1 ⬝ᵥ ((M ^ t.2.val) *ᵥ v) := (dotProduct_mulVec ..).symm
  have sep (v : α → C) (hv : P *ᵥ v = v) (zero : U *ᵥ v = 0) : v = 0 := by
    obtain ⟨N,hN⟩ := all
    apply hN v hv
    intro i _
    funext k
    obtain ⟨w,hew,reads⟩ := exists_eigenvector_preserving_row M E comm n hn (μ k) (root k)
      (unit k) (G k) (eigen k) v (ep ▸ hv)
    let y : S k := ⟨w,mem_eigenspace_iff.mpr hew⟩
    have yz : b k y = 0 := by
      funext j
      rw [coord,show y.val = w from rfl,reads,← evalU v ⟨k,j⟩,zero]
      rfl
    have wz : w = 0 := congrArg Subtype.val ((b k).map_eq_zero_iff.mp yz)
    change G k ⬝ᵥ ((M ^ i) *ᵥ v) = 0
    rw [← reads,wz,mulVec_zero,dotProduct_zero]
  have read_eig (l : β) (y : S l) (k : β) (j : ℕ) :
      k ≠ l → G k ⬝ᵥ ((M ^ j) *ᵥ y.val) = 0 := by
    intro ne
    have ev : E *ᵥ y.val = μ l • y.val := mem_eigenspace_iff.mp y.property
    have eq := congrArg (fun v ↦ G k ⬝ᵥ ((M ^ j) *ᵥ v)) ev
    rw [mulVec_mulVec,(comm.pow_left j).eq,← mulVec_mulVec,dotProduct_mulVec,eigen,
      smul_dotProduct,mulVec_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at eq
    by_contra h
    exact distinct.ne ne (mul_right_cancel₀ h eq)
  let col (t : Σ k, Fin (d k)) : S t.1 := (b t.1).symm (Pi.single t.2 1)
  let V : Matrix α (Σ k, Fin (d k)) C := fun i t ↦ (col t).val i
  have uv : U * V = 1 := by
    ext t h
    change (G t.1 ᵥ* M ^ t.2.val) ⬝ᵥ (col h).val = _
    rw [← dotProduct_mulVec]
    obtain ⟨k,j⟩ := t
    obtain ⟨l,i⟩ := h
    by_cases same : k = l
    · subst l
      rw [← coord k (col ⟨k,i⟩) j]
      simp [col,Matrix.one_apply,Pi.single_apply]
    · rw [read_eig _ _ _ _ same]
      simp [same]
  have pv : P * V = V := by
    ext i t
    have ev : E *ᵥ (col t).val = μ t.1 • (col t).val := mem_eigenspace_iff.mp (col t).property
    have pw (k : ℕ) : (E ^ k) *ᵥ (col t).val = (μ t.1) ^ k • (col t).val := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ' E,← mulVec_mulVec,ih,mulVec_smul,ev,smul_smul,pow_succ]
    change (P *ᵥ (col t).val) i = (col t).val i
    simpa only [ep,root,one_smul] using congrFun (pw n) i
  have up : U * P = U := by
    ext t j
    have action : U t ᵥ* E = μ t.1 • U t := by
      change (G t.1 ᵥ* M ^ t.2.val) ᵥ* E = _
      rw [vecMul_vecMul,(comm.pow_left _).eq,← vecMul_vecMul,eigen,smul_vecMul]
    have pw (k : ℕ) : U t ᵥ* E ^ k = (μ t.1) ^ k • U t := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,← vecMul_vecMul,ih,smul_vecMul,action,smul_smul,pow_succ]
    change (U t ᵥ* P) j = U t j
    simpa only [ep,root,one_smul] using congrFun (pw n) j
  refine ⟨V,uv,?_⟩
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  let diff := (V * U - P) *ᵥ v
  have h := sep diff (by
    simp only [diff,mulVec_mulVec,Matrix.mul_sub,← Matrix.mul_assoc,pv,idem]) (by
    simp only [diff,mulVec_mulVec,Matrix.mul_sub,← Matrix.mul_assoc,uv,Matrix.one_mul,up,sub_self,zero_mulVec])
  exact sub_eq_zero.mp (by simpa only [diff,sub_mulVec] using h)

/-- If the gradients and the rows of the uniformizer separate all residue
tangents, each integral cotangent vector is their integral linear combination.
This statement allows a nonsquare family of generators. -/
theorem row_presentation_of_residue_separation {R α β : Type} [CommRing R] [IsLocalRing R]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (G : Matrix β α R) (M : Matrix α α R)
    (sep : ∀ v, M.map (IsLocalRing.residue R) *ᵥ v = 0 →
      G.map (IsLocalRing.residue R) *ᵥ v = 0 → v = 0) (ℓ : α → R) :
    ∃ (c : β → R) (t : α → R), ℓ = (∑ k, c k • G k) + t ᵥ* M := by
  classical
  let A := Matrix.fromRows G M
  let ρ := IsLocalRing.residue R
  let B := A.map ρ
  have inj : Function.Injective B.toLin' := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply sep v
    · exact funext fun i ↦ congrFun hv (Sum.inr i)
    · exact funext fun k ↦ congrFun hv (Sum.inl k)
  obtain ⟨g,hg⟩ := B.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have inv : g.toMatrix' * B = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',hg,Matrix.toLin'_one]
  choose f hf using fun i j ↦ IsLocalRing.residue_surjective (g.toMatrix' i j)
  let W : Matrix α (β ⊕ α) R := f
  have reduced : W.map ρ = g.toMatrix' := Matrix.ext hf
  let Z := W * A
  have identity : Z.map ρ = 1 := by rw [show Z = W * A from rfl,Matrix.map_mul,reduced]; exact inv
  have invert : IsUnit Z := by
    apply Z.isUnit_iff_isUnit_det.mpr
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [show IsLocalRing.residue R Z.det = (Z.map ρ).det from ρ.map_det Z,identity,det_one]
    exact one_ne_zero
  obtain ⟨b,hb⟩ := invert
  let c := (ℓ ᵥ* (↑b⁻¹ : Matrix α α R)) ᵥ* W
  have read : c ᵥ* A = ℓ := by
    change ((ℓ ᵥ* (↑b⁻¹ : Matrix α α R)) ᵥ* W) ᵥ* A = _
    rw [vecMul_vecMul]
    change (ℓ ᵥ* (↑b⁻¹ : Matrix α α R)) ᵥ* Z = _
    rw [← hb,vecMul_vecMul,Units.inv_mul,vecMul_one]
  refine ⟨c ∘ Sum.inl,c ∘ Sum.inr,?_⟩
  rw [← read]
  ext j
  simp [A,vecMul,dotProduct,Fintype.sum_sum_type,Finset.sum_apply,Function.comp_def,smul_eq_mul]

/-- A two-sided inverse on the residue of an integral direct summand lifts
to a two-sided inverse on the summand itself, with the prescribed rows U.
This uses locality only and also covers rank zero. -/
theorem lift_inverse_on_projector {R α β : Type} [CommRing R] [IsLocalRing R]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : Matrix α α R) (U : Matrix β α R) (idem : P * P = P) (supported : U * P = U)
    (v : Matrix α β (IsLocalRing.ResidueField R))
    (left : U.map (IsLocalRing.residue R) * v = 1)
    (right : v * U.map (IsLocalRing.residue R) = P.map (IsLocalRing.residue R)) :
    ∃ V : Matrix α β R, U * V = 1 ∧ V * U = P := by
  classical
  let ρ := IsLocalRing.residue R
  choose liftEntry hW using fun i j ↦ IsLocalRing.residue_surjective (v i j)
  let W : Matrix α β R := liftEntry
  have lift : W.map ρ = v := Matrix.ext hW
  have invert {γ : Type} [Fintype γ] [DecidableEq γ] {A : Matrix γ γ R}
      (hA : A.map ρ = 1) : IsUnit A := by
    apply A.isUnit_iff_isUnit_det.mpr
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [show IsLocalRing.residue R A.det = (A.map ρ).det from ρ.map_det A,hA,det_one]
    exact one_ne_zero
  let B := U * W
  have bmap : B.map ρ = 1 := by rw [show B = U * W from rfl,Matrix.map_mul,lift,left]
  obtain ⟨b,hb⟩ := invert bmap
  let V := (P * W) * (↑b⁻¹ : Matrix β β R)
  have uv : U * V = 1 := by
    rw [show V = _ from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,supported]
    change B * (↑b⁻¹ : Matrix β β R) = 1
    rw [← hb,Units.mul_inv]
  have pv : P * V = V := by
    rw [show V = _ from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,idem]
  have invmap : (↑b⁻¹ : Matrix β β R).map ρ = 1 := by
    have h := congrArg (fun A : Matrix β β R ↦ A.map ρ) b.mul_inv
    rw [Matrix.map_mul,hb,bmap,one_mul] at h
    exact h.trans ((ρ.mapMatrix (m := β)).map_one)
  have vu : (V * U).map ρ = P.map ρ := by
    rw [Matrix.map_mul,show V = _ from rfl,Matrix.map_mul,Matrix.map_mul,lift,invmap,Matrix.mul_one,
      Matrix.mul_assoc,right,← Matrix.map_mul,idem]
  let T := P - V * U
  have proj : T * T = T := by
    rw [show T = P - V * U from rfl,sub_mul,mul_sub,mul_sub,idem,← Matrix.mul_assoc P,pv,
      Matrix.mul_assoc V U P,supported,Matrix.mul_assoc V U (V * U),← Matrix.mul_assoc U V U,uv,Matrix.one_mul,sub_self,sub_zero]
  have triv : (1 - T).map ρ = 1 := by simp [T,Matrix.map_sub,vu,Matrix.map_one]
  have zero : T * (1 - T) = 0 := by rw [mul_sub,mul_one,proj,sub_self]
  have tz : T = 0 := (invert triv).mul_right_cancel (by simpa using zero : T * (1-T) = 0 * (1-T))
  exact ⟨V,uv,(sub_eq_zero.mp tz).symm⟩

open Polynomial UniqueFactorizationMonoid in
/-- A simple residue root of Xⁿ−1 lifts to an element a for which aⁿ−1
generates the prime locally over p. At the other primes over p the lift is
zero. This construction includes n = 1. -/
theorem exists_tame_chart_lift [IsDedekindDomain O]
    (I : Ideal O) [I.IsMaximal] (p : ℕ) (hp : (p : O) ≠ 0) (pI : (p : O) ∈ I)
    (u : (O ⧸ I)ˣ) (n : ℕ) (hn : (n : O ⧸ I) ≠ 0) (hu : (u : O ⧸ I) ^ n = 1) :
    ∃ (a : O) (J : Ideal O), Ideal.Quotient.mk I a = u ∧
      J * I = Ideal.span {a ^ n - 1} ∧ IsCoprime J (Ideal.span {(p : O)}) ∧
      a ^ n - 1 ∈ I ∧ a ^ n - 1 ∉ I ^ 2 ∧
      ∀ Q : Ideal O, Q.IsMaximal → (p : O) ∈ Q → Q ≠ I → a ∈ Q := by
  classical
  have I0 : I ≠ ⊥ := fun h ↦ hp (by simpa [h] using pI)
  have n0 : n ≠ 0 := fun h ↦ hn (by simp [h])
  let f : O[X] := X ^ n - 1
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (u : O ⧸ I)
  have chooseLift : ∃ x, Ideal.Quotient.mk I x = u ∧ x ^ n - 1 ∉ I ^ 2 := by
    by_cases h : b ^ n - 1 ∈ I ^ 2
    · obtain ⟨t,ht,ht2⟩ := I.exists_mem_pow_notMem_pow_succ I0 (Ideal.IsMaximal.ne_top inferInstance) 1
      rw [pow_one] at ht
      have nz : f.derivative.eval b ∉ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simp [f, derivative_X_pow, hb, hn, u.ne_zero]
      refine ⟨b + t, by rw [map_add, hb, Ideal.Quotient.eq_zero_iff_mem.mpr ht, add_zero], ?_⟩
      intro bad
      obtain ⟨c,hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add b t
      have hb' : f.eval b ∈ I ^ 2 := by simpa [f] using h
      have bad' : f.eval (b + t) ∈ I ^ 2 := by simpa [f] using bad
      have lin : f.derivative.eval b * t ∈ I ^ 2 := by
        have q : c * t ^ 2 ∈ I ^ 2 := Ideal.mul_mem_left _ c (Ideal.pow_mem_pow ht _)
        rw [← hc] at bad'
        exact ((I ^ 2).add_mem_iff_right q).mp (((I ^ 2).add_mem_iff_left hb').mp bad')
      exact ht2 ((Ideal.IsMaximal.mul_mem_pow I lin).resolve_left nz)
    · exact ⟨b,hb,h⟩
  obtain ⟨x,hx,hx2⟩ := chooseLift
  let P := Ideal.span {(p : O)}
  have P0 : P ≠ ⊥ := by simpa [P] using hp
  let S := (normalizedFactors P).toFinset
  have memS (Q : Ideal O) [Q.IsMaximal] (h : (p : O) ∈ Q) : Q ∈ S :=
    Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff P0).mpr
      ⟨inferInstance, (Ideal.span_singleton_le_iff_mem _).mpr h⟩)
  obtain ⟨a,ha⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id (fun _ ↦ 2)
    (fun Q hQ ↦ prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hQ))
    (fun _ _ _ _ h ↦ h) (fun Q ↦ if Q.val = I then x else 0)
  have hx' : a - x ∈ I ^ 2 := by simpa using ha I (memS I pI)
  have le : I ^ 2 ≤ I := by rw [pow_two]; exact Ideal.mul_le_right
  have hau : Ideal.Quotient.mk I a = u := (Ideal.Quotient.eq.mpr (le hx')).trans hx
  have no : a ^ n - 1 ∉ I ^ 2 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Ideal.Quotient.eq.mpr hx',
      ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hx2
  have member : a ^ n - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, hau, hu, sub_self]
  obtain ⟨J,fac⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr member)
  have away (Q : Ideal O) [Q.IsMaximal] (hQ : (p : O) ∈ Q) (qi : Q ≠ I) : a ∈ Q := by
    have t : a ∈ Q ^ 2 := by simpa [qi] using ha Q (memS Q hQ)
    exact (show Q ^ 2 ≤ Q by rw [pow_two]; exact Ideal.mul_le_right) t
  refine ⟨a, J, hau, by rw [fac,mul_comm], ?_, member, no, fun Q _ hQ qi ↦ away Q hQ qi⟩
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra proper
  obtain ⟨Q,maxQ,hQ⟩ := Ideal.exists_le_maximal _ proper
  obtain ⟨hJ,hP⟩ := sup_le_iff.mp hQ
  by_cases qi : Q = I
  · subst Q
    apply no
    apply (Ideal.span_singleton_le_iff_mem _).mp
    rw [fac,pow_two]
    exact Ideal.mul_mono le_rfl hJ
  · have zero := away Q ((Ideal.span_singleton_le_iff_mem _).mp hP) qi
    have rel : a ^ n - 1 ∈ Q :=
      (Ideal.span_singleton_le_iff_mem _).mp (fac ▸ Ideal.mul_le_right.trans hJ)
    have impossible := Ideal.Quotient.eq_zero_iff_mem.mpr rel
    rw [map_sub, map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr zero, zero_pow n0, map_one] at impossible
    simp at impossible

open Polynomial in
/-- For a lift with aⁿ−1 generating the prime locally, every n-th
root character has a square presentation on the original chart. -/
theorem character_relations_of_tame_lift [IsLocalRing R]
    (I J : Ideal O) (a : O) (n p : ℕ) (fac : J * I = Ideal.span {a ^ n - 1})
    (cop : IsCoprime J (Ideal.span {(p : O)})) (hpR : (p : IsLocalRing.ResidueField R) = 0)
    (ρ : O →+* Matrix κ κ R) (c : R) (root : c ^ n = 1) :
    chartCharacterRelations (chartIdealRelations I ρ) (ρ a) c =
      span R (Set.range (ρ a - algebraMap R (Matrix κ κ R) c)) := by
  let D := ρ a - algebraMap R (Matrix κ κ R) c
  have row (k : κ) : ρ a k - c • Pi.single k 1 = D k := by
    ext l
    simp [D, Matrix.algebraMap_eq_diagonal, diagonal_apply, Pi.single_apply, eq_comm]
  rw [chartCharacterRelations_eq_sup_rows, chartIdealRelations_of_coprime_factor I J _ fac p cop hpR ρ]
  simp_rw [row]
  apply sup_eq_right.mpr
  have div : X - C c ∣ (X ^ n - 1 : R[X]) := dvd_iff_isRoot.mpr (by simp [IsRoot,root])
  obtain ⟨g,hg⟩ := div
  rw [mul_comm] at hg
  have eq := congrArg (aeval (ρ a)) hg
  simp only [map_sub,map_pow,aeval_X,map_one,map_mul,aeval_C] at eq
  apply span_le.mpr
  rintro _ ⟨k,rfl⟩
  change (ρ (a ^ n - 1)) k ∈ span R (Set.range D)
  rw [map_sub,map_pow,map_one,eq]
  exact row_mul_mem _ _ k

end New.Raynaud
