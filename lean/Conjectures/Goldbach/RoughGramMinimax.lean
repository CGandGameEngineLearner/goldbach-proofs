import Mathlib

noncomputable def gramSet (m : ℕ) : Set (Fin m → Fin m → ℝ) :=
  {A | ∃ v : Fin m → ℝ, (∑ i, v i ^ 2) = 1 ∧ A = fun i j => v i * v j}

noncomputable def gramPair {m : ℕ} (A C : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * C i j

lemma gramHullCompact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T : Set E} (ht : IsCompact T) : IsCompact (convexHull ℝ T) := by
  classical
  let S (n : ℕ) := (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
    (stdSimplex ℝ (Fin n) ×ˢ {z : Fin n → E | ∀ i, z i ∈ T})
  have he : convexHull ℝ T = ⋃ n : Fin (Module.finrank ℝ E + 2), S n.val := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨ι, fi, z, w, hz, hi, hw, h1, h2⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hle := hi.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
      let e := (Fintype.equivFin ι).symm
      refine ⟨⟨Fintype.card ι, Nat.lt_succ_of_le hle⟩,
        (fun i => w (e i), fun i => z (e i)), ⟨⟨fun i => (hw _).le, ?_⟩, ?_⟩, ?_⟩
      · exact (Equiv.sum_comp e w).trans h1
      · exact fun i => hz ⟨_, rfl⟩
      · exact (Equiv.sum_comp e (fun i => w i • z i)).trans h2
    · rintro ⟨n, ⟨w, z⟩, ⟨⟨hw, h1⟩, hz⟩, rfl⟩
      exact (convex_convexHull ℝ T).sum_mem (fun i _ => hw i) h1
        (fun i _ => subset_convexHull ℝ T (hz i))
  rw [he]
  apply isCompact_iUnion
  intro n
  exact ((isCompact_stdSimplex ℝ (Fin n.val)).prod
    (isCompact_pi_infinite (fun _ : Fin n.val => ht))).image (by fun_prop)

lemma gramSetCompact (m : ℕ) : IsCompact (gramSet m) := by
  let V := {v : Fin m → ℝ | (∑ i, v i ^ 2) = 1}
  have hv : IsCompact V := by
    apply IsCompact.of_isClosed_subset (isCompact_pi_infinite
      (fun _ : Fin m => isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
    · exact isClosed_eq (by fun_prop) continuous_const
    intro v h i
    change (∑ i, v i ^ 2) = 1 at h
    have hh := Finset.single_le_sum (f := fun j => v j ^ 2)
      (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    constructor <;> nlinarith
  have he : gramSet m = (fun v : Fin m → ℝ => fun i j => v i * v j) '' V := by
    ext A
    simp only [gramSet, V, Set.mem_setOf_eq, Set.mem_image, eq_comm (a := A)]
  rw [he]
  exact hv.image (by fun_prop)


lemma gramSion {m : ℕ} (hm : 0 < m) (T : Set (Fin m → Fin m → ℝ))
    (ht : T.Nonempty) (hct : IsCompact T) :
    ∃ A ∈ convexHull ℝ T, ∃ C ∈ convexHull ℝ (gramSet m),
      (∀ P ∈ T, gramPair P C ≤ gramPair A C) ∧
      (∀ Q ∈ gramSet m, gramPair A C ≤ gramPair A Q) := by
  classical
  letI : NeZero m := ⟨hm.ne'⟩
  have hg : (gramSet m).Nonempty := by
    let v : Fin m → ℝ := fun i => if i = 0 then 1 else 0
    exact ⟨_, v, by simp [v], rfl⟩
  have cx := convex_convexHull ℝ (gramSet m)
  have cy := convex_convexHull ℝ T
  have h1 : ∀ A ∈ convexHull ℝ T, QuasiconvexOn ℝ (convexHull ℝ (gramSet m))
      (fun C => gramPair A C) := by
    intro A _
    apply ConvexOn.quasiconvexOn
    refine ⟨cx, ?_⟩
    intro x _ y _ a b _ _ _
    apply le_of_eq
    simp only [gramPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : ∀ C ∈ convexHull ℝ (gramSet m), QuasiconcaveOn ℝ (convexHull ℝ T)
      (fun A => gramPair A C) := by
    intro C _
    apply ConcaveOn.quasiconcaveOn
    refine ⟨cy, ?_⟩
    intro x _ y _ a b _ _ _
    apply le_of_eq
    simp only [gramPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨C, hc, A, ha, hs⟩ := Sion.exists_isSaddlePointOn
    (f := fun C A => gramPair A C)
    (hg.mono (subset_convexHull ℝ _)) cx (gramHullCompact (gramSetCompact m))
    (fun A _ => ContinuousOn.lowerSemicontinuousOn (by unfold gramPair; fun_prop)) h1
    cy (ht.mono (subset_convexHull ℝ _)) (gramHullCompact hct)
    (fun C _ => ContinuousOn.upperSemicontinuousOn (by unfold gramPair; fun_prop)) h2
  exact ⟨A, ha, C, hc, fun P hp => hs C hc P (subset_convexHull ℝ _ hp),
    fun Q hq => hs Q (subset_convexHull ℝ _ hq) A ha⟩



lemma gramCar {m : ℕ} (K : Set (Fin 4 → ℝ)) (hk : K.Nonempty)
    (B : (Fin 4 → ℝ) → Fin m → Fin m → ℝ)
    (hs : ∀ x ∈ K, ∀ i j, B x i j = B x j i)
    (A : Fin m → Fin m → ℝ) (ha : A ∈ convexHull ℝ (B '' K)) :
    ∃ (x : Fin (m*(m+1)/2+1) → Fin 4 → ℝ) (w : Fin (m*(m+1)/2+1) → ℝ),
      (∀ a, x a ∈ K ∧ 0 ≤ w a) ∧ (∑ a, w a) = 1 ∧
      ∀ i j, A i j = ∑ a, w a * B (x a) i j := by
  classical
  let F : (Sym2 (Fin m) → ℝ) →ₗ[ℝ] (Fin m → Fin m → ℝ) :=
    { toFun := fun f i j => f (Sym2.mk i j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let S := F ⁻¹' (B '' K)
  have hsub : B '' K ⊆ F '' S := by
    rintro _ ⟨x, hx, rfl⟩
    let f := Sym2.lift ⟨B x, hs x hx⟩
    have hf : F f = B x := by
      funext i j
      exact Sym2.lift_mk ⟨B x, hs x hx⟩ i j
    exact ⟨f, show F f ∈ B '' K from ⟨x, hx, hf.symm⟩, hf⟩
  have h := convexHull_mono (𝕜 := ℝ) hsub ha
  rw [← F.image_convexHull] at h
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨ι, inst, z, w, hz, hi, hw, hsum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hp
  have hsize : Fintype.card ι ≤ Fintype.card (Fin (m*(m+1)/2+1)) := by
    refine hi.card_le_finrank_succ.trans ((Nat.add_le_add_right
      (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1).trans ?_)
    rw [Module.finrank_pi, Sym2.card, Fintype.card_fin, Nat.choose_two_right,
      Nat.add_sub_cancel, Nat.mul_comm (m+1) m, Fintype.card_fin]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsize
  have hrep : ∀ a, ∃ x ∈ K, B x = F (z a) := fun a => hz ⟨a, rfl⟩
  choose x hx hB using hrep
  obtain ⟨x₀, hx₀⟩ := hk
  let X := Function.extend e x (fun _ => x₀)
  let W := Function.extend e w (fun _ => (0 : ℝ))
  have hW : ∀ a ∉ Set.range e, W a = 0 := fun a h => Function.extend_apply' _ _ _ h
  refine ⟨X, W, ?_, ?_, ?_⟩
  · intro a
    by_cases h : a ∈ Set.range e
    · obtain ⟨b, rfl⟩ := h
      simpa only [X, W, e.injective.extend_apply] using And.intro (hx b) (hw b).le
    · rw [hW a h, show X a = x₀ from Function.extend_apply' _ _ _ h]
      exact ⟨hx₀, le_rfl⟩
  · exact (Fintype.sum_of_injective e e.injective w W hW
      (fun a => (e.injective.extend_apply _ _ _).symm)).symm.trans hsum
  · intro i j
    have heval := congrFun hcomb (Sym2.mk i j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
    refine heval.symm.trans (Fintype.sum_of_injective e e.injective _
      (fun a => W a * B (X a) i j) ?_ ?_)
    · intro a h
      rw [hW a h, zero_mul]
    · intro a
      simp only [W, X, e.injective.extend_apply, hB]
      rfl

open scoped MatrixOrder in
lemma gramPSD {m : ℕ} (C : Fin m → Fin m → ℝ)
    (hc : C ∈ convexHull ℝ (gramSet m)) :
    ∃ u : Fin m → Fin m → ℝ, (∑ a, ∑ i, (u a i)^2) = 1 ∧
      ∀ i j, C i j = ∑ a, u a i * u a j := by
  classical
  let S : Set (Fin m → Fin m → ℝ) :=
    {X | (Matrix.of X).PosSemidef ∧ (∑ i, X i i) = 1}
  have hsub : gramSet m ⊆ S := by
    rintro X ⟨v, hv, rfl⟩
    refine ⟨?_, by simpa only [sq] using hv⟩
    have h := Matrix.posSemidef_vecMulVec_self_star v
    rw [star_trivial] at h
    exact h
  have hconv : Convex ℝ S := by
    rintro X ⟨hX, tX⟩ Y ⟨hY, tY⟩ a b ha hb hab
    refine ⟨(hX.smul ha).add (hY.smul hb), ?_⟩
    change (∑ i, (a * X i i + b * Y i i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, tX, tY,
      mul_one, mul_one, hab]
  obtain ⟨hp, ht⟩ := convexHull_min hsub hconv hc
  let R := CFC.sqrt (Matrix.of C)
  have hr : star R * R = Matrix.of C := by
    have hs : IsSelfAdjoint R := (CFC.sqrt_nonneg _).isSelfAdjoint
    rw [hs.star_eq]
    exact CFC.sqrt_mul_sqrt_self _ hp.nonneg
  have he : ∀ i j, C i j = ∑ a, R a i * R a j := by
    intro i j
    simpa only [Matrix.of_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, star_trivial] using congrArg (fun M => M i j) hr.symm
  refine ⟨fun a i => R a i, ?_, he⟩
  rw [Finset.sum_comm]
  simp_rw [sq, ← he]
  exact ht


noncomputable def gramQ {m : ℕ} (A : Fin m → Fin m → ℝ) (v : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * A i j * v j

lemma gram_ineq {m : ℕ} (A : Fin m → Fin m → ℝ) (c : ℝ)
    (hq : ∀ Q ∈ gramSet m, c ≤ gramPair A Q) (v : Fin m → ℝ) :
    c * (∑ i, v i ^ 2) ≤ gramQ A v := by
  by_cases hv : v = 0
  · simp [hv, gramQ]
  let r := Real.sqrt (∑ i, v i ^ 2)
  have hp : 0 < ∑ i, v i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have hr : r ^ 2 = ∑ i, v i ^ 2 := Real.sq_sqrt hp.le
  have h1 : (∑ i, (v i / r) ^ 2) = 1 := by
    simp only [div_pow, ← Finset.sum_div, hr, div_self hp.ne']
  have h := hq _ ⟨fun i => v i / r, h1, rfl⟩
  have h2 : gramPair A (fun i j => v i / r * (v j / r)) =
      gramQ A v / (∑ i, v i ^ 2) := by
    unfold gramPair gramQ
    rw [← hr]
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  exact (le_div_iff₀ hp).mp (h2 ▸ h)

lemma gram_eig {m : ℕ} (A : Fin m → Fin m → ℝ) (c : ℝ)
    (ha : ∀ i j, A i j = A j i) (hq : ∀ v : Fin m → ℝ, c * (∑ i, v i ^ 2) ≤ gramQ A v)
    (u : Fin m → ℝ) (he : c * (∑ i, u i ^ 2) = gramQ A u) (i : Fin m) :
    (∑ j, A i j * u j) = c * u i := by
  let P := Matrix.of A - c • (1 : Matrix (Fin m) (Fin m) ℝ)
  have eq : ∀ v, dotProduct (star v) (P.mulVec v) = gramQ A v - c * (∑ i, v i ^ 2) := by
    intro v
    simp only [P, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, star_trivial, smul_eq_mul]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, gramQ, Finset.mul_sum, pow_two, mul_assoc]
  have hP : P.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · change P.conjTranspose = P
      ext a b
      simp [P, Matrix.one_apply, ha b a, eq_comm]
    · intro v
      rw [eq]
      exact sub_nonneg.mpr (hq v)
  have hu := hP.dotProduct_mulVec_zero_iff.mp ((eq u).trans (sub_eq_zero.mpr he.symm))
  rw [show P = Matrix.of A - c • (1 : Matrix (Fin m) (Fin m) ℝ) from rfl, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hu
  simpa only [Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero, Matrix.mulVec, dotProduct,
    Matrix.of_apply] using congrFun hu i
lemma gram_u {m : ℕ} (C u : Fin m → Fin m → ℝ) (hu : ∀ i j, C i j = ∑ a, u a i * u a j)
    (P : Fin m → Fin m → ℝ) : (∑ a, gramQ P (u a)) = gramPair P C := by
  simp only [gramQ, gramPair, hu, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  ring

lemma gram_x {m d : ℕ} (A : Fin m → Fin m → ℝ) (w : Fin d → ℝ)
    (P : Fin d → Fin m → Fin m → ℝ) (ha : ∀ i j, A i j = ∑ a, w a * P a i j)
    (v : Fin m → ℝ) : (∑ a, w a * gramQ (P a) v) = gramQ A v := by
  simp only [gramQ, ha, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  ring

lemma gram_compact : IsCompact {x : Fin 4 → ℝ | (∑ i, x i) = 1 ∧
    ∀ i, x i = 0 ∨ (1/5 ≤ x i ∧ x i ≤ 4/5)} := by
  have ht : IsCompact (Set.pi (Set.univ : Set (Fin 4))
      (fun _ => ({0} : Set ℝ) ∪ Set.Icc (1/5) (4/5))) :=
    isCompact_univ_pi fun _ => isCompact_singleton.union isCompact_Icc
  have hc : IsClosed {x : Fin 4 → ℝ | (∑ i, x i) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  simpa [Set.setOf_and, Set.pi, Set.mem_Icc, Set.union_def] using ht.inter_left hc


theorem Conjectures.Goldbach.RoughGramMinimax : (by
  classical
  exact ∀ (m : ℕ), 0 < m →
    let K : Set (Fin 4 → ℝ) := {x | (∑ i, x i) = 1 ∧ ∀ i, x i = 0 ∨ (1/5 ≤ x i ∧ x i ≤ 4/5)}
    let D := m*(m+1)/2+1
    ∀ B : (Fin 4 → ℝ) → Fin m → Fin m → ℝ, ContinuousOn B K →
    (∀ x ∈ K, ∀ i j, B x i j = B x j i) →
    let q := fun x (v : Fin m → ℝ) => ∑ i, ∑ j, v i * B x i j * v j
    ∃ (c : ℝ) (x : Fin D → Fin 4 → ℝ) (w : Fin D → ℝ) (u : Fin m → Fin m → ℝ),
      (∀ a, x a ∈ K ∧ 0 ≤ w a) ∧ (∑ a, w a) = 1 ∧ (∑ a, ∑ i, (u a i)^2) = 1 ∧
      (∀ v : Fin m → ℝ, c * (∑ i, (v i)^2) ≤ ∑ a, w a * q (x a) v) ∧
      (∀ y ∈ K, (∑ a, q y (u a)) ≤ c) ∧
      (∀ a, 0 < w a → (∑ b, q (x a) (u b)) = c) ∧
      (∀ b, ∀ i, (∑ a, w a * ∑ j, B (x a) i j * u b j) = c * u b i)) := by
  classical
  intro m hm K D B hc hs q
  have hk : K.Nonempty := by
    refine ⟨fun _ => 1/4, ?_, fun i => Or.inr ?_⟩ <;> norm_num
  obtain ⟨A, hA, C, hC, hleft, hright⟩ :=
    gramSion hm (B '' K) (hk.image B) (gram_compact.image_of_continuousOn hc)
  obtain ⟨u, hunit, hu⟩ := gramPSD C hC
  obtain ⟨x, w, hx, hw, ha⟩ := gramCar K hk B hs A hA
  let c := gramPair A C
  have hlow : ∀ v, c * (∑ i, v i ^ 2) ≤ gramQ A v := gram_ineq A c hright
  have heq : ∀ b, c * (∑ i, u b i ^ 2) = gramQ A (u b) := by
    intro b
    refine (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun b _ => hlow (u b))).mp ?_ b
      (Finset.mem_univ _)
    rw [← Finset.mul_sum, hunit, mul_one, gram_u C u hu]
  have hup : ∀ y ∈ K, (∑ b, q y (u b)) ≤ c := by
    intro y hy
    exact (gram_u C u hu (B y)).le.trans (hleft _ ⟨y, hy, rfl⟩)
  have hmix : ∀ v, (∑ a, w a * q (x a) v) = gramQ A v :=
    gram_x A w (fun a => B (x a)) ha
  refine ⟨c, x, w, u, hx, hw, hunit, fun v => (hlow v).trans (hmix v).ge, hup, ?_, ?_⟩
  · intro a hpos
    have hle : ∀ i ∈ Finset.univ, w i * (∑ b, q (x i) (u b)) ≤ w i * c :=
      fun i _ => mul_le_mul_of_nonneg_left (hup (x i) (hx i).1) (hx i).2
    apply mul_left_cancel₀ hpos.ne'
    refine (Finset.sum_eq_sum_iff_of_le hle).mp ?_ a (Finset.mem_univ _)
    rw [← Finset.sum_mul, hw, one_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hmix]
    exact gram_u C u hu A
  · intro b i
    have has : ∀ j k, A j k = A k j := by
      intro j k
      rw [ha j k, ha k j]
      exact Finset.sum_congr rfl fun a _ => by rw [hs _ (hx a).1 j k]
    rw [← gram_eig A c has hlow _ (heq b) i]
    simp only [ha, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
