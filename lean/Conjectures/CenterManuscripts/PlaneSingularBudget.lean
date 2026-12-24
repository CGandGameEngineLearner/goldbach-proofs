import Mathlib

noncomputable section
namespace CMSingularBudget
open MvPolynomial Module
variable {K : Type} [Field K]
abbrev Pt (K : Type) := Fin 2 → K
abbrev R (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev V (K : Type) [Field K] (n : ℕ) := restrictTotalDegree (Fin 2) K n

lemma dimV (K : Type) [Field K] (n : ℕ) :
    2 * finrank K (V K n) = (n + 2) * (n + 1) := by
  let I := {m : Fin 2 →₀ ℕ | (m.sum fun _ e => e) ≤ n}
  have hi (m : Fin 2 →₀ ℕ) : m ∈ I ↔ m 0 + m 1 ≤ n := by
    simp [I, Finsupp.sum_fintype, Fin.sum_univ_two]
  let f : I → Σ i : Fin (n+2), Fin i.val := fun m =>
    ⟨⟨m.val 0 + m.val 1 + 1, by have := (hi _).mp m.property; omega⟩,
     ⟨m.val 0, by dsimp; omega⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have h1 := congrArg (fun x => x.1.val) h
      have h2 := congrArg (fun x => x.2.val) h
      dsimp [f] at h1 h2
      apply Subtype.ext
      ext i
      fin_cases i <;> simp <;> omega
    · rintro ⟨⟨i,hi'⟩,⟨j,hj⟩⟩
      change j < i at hj
      let m := Finsupp.equivFunOnFinite.symm (![j,i-j-1] : Fin 2 → ℕ)
      have m0 : m 0 = j := by simp [m]
      have m1 : m 1 = i-j-1 := by simp [m]
      refine ⟨⟨m, (hi _).mpr (by omega)⟩, ?_⟩
      apply Sigma.ext
      · apply Fin.ext; dsimp [f]; omega
      · apply (Fin.heq_ext_iff (by dsimp [f]; omega)).mpr; exact m0
  change 2 * finrank K (restrictSupport K I) = _
  rw [finrank_eq_nat_card_basis (basisRestrictSupport K I),
    Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), mul_comm, Finset.sum_range_id_mul_two]
  rfl

lemma auxCurve [Infinite K] {F : R K} (hf : F ≠ 0) (T : Finset (Pt K))
    (ht : T.card + 1 < finrank K (V K F.totalDegree)) :
    ∃ G : R K, G.totalDegree ≤ F.totalDegree ∧ ¬ F ∣ G ∧ ∀ x ∈ T, aeval x G = 0 := by
  classical
  obtain ⟨y,hy⟩ : ∃ y : Pt K, aeval y F ≠ 0 := by
    by_contra! h
    exact hf (MvPolynomial.funext fun z => by rw [map_zero]; exact h z)
  let E : V K F.totalDegree →ₗ[K] (↥T → K) × K :=
    ((LinearMap.pi fun x : ↥T => (aeval (R := K) x.val).toLinearMap).prod
      (aeval (R := K) y).toLinearMap).comp (V K F.totalDegree).subtype
  have lt : finrank K ((↥T → K) × K) < finrank K (V K F.totalDegree) := by
    simpa only [finrank_prod, finrank_pi, Fintype.card_coe, finrank_self] using ht
  obtain ⟨g,hg,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := E) lt)
  have he := LinearMap.mem_ker.mp hg
  change ((fun x : ↥T => aeval x.val g.val), aeval y g.val) = (0,0) at he
  have dg := (mem_restrictTotalDegree _ _ _).mp g.property
  refine ⟨g.val,dg,?_,fun x hx => congrFun (congrArg Prod.fst he) ⟨x,hx⟩⟩
  rintro ⟨q,hq⟩
  have hn : g.val ≠ 0 := fun h => hne (Subtype.ext h)
  have hq0 : q ≠ 0 := by intro h; apply hn; rw [hq,h,mul_zero]
  rw [hq, totalDegree_mul_of_isDomain hf hq0] at dg
  have hc := totalDegree_eq_zero_iff_eq_C.mp (show q.totalDegree = 0 by omega)
  have hy' : aeval y g.val = 0 := congrArg Prod.snd he
  rw [hq,map_mul,hc,aeval_C] at hy'
  have hz : q.coeff 0 = 0 := (mul_eq_zero.mp hy').resolve_left hy
  exact hq0 (by rw [hc,hz,map_zero])

lemma extend [IsAlgClosed K] [Infinite K] {F : R K} (hf : Prime F)
    (S : Finset (Pt K)) (hs : ∀ x ∈ S, aeval x F = 0)
    (n : ℕ) (hn : S.card ≤ n) (hd : n + 1 < finrank K (V K F.totalDegree)) :
    ∃ T : Finset (Pt K), S ⊆ T ∧ T.card = n ∧ ∀ x ∈ T, aeval x F = 0 := by
  classical
  induction n, hn using Nat.le_induction with
  | base => exact ⟨S,Finset.Subset.refl _,rfl,hs⟩
  | succ n hn ih =>
    obtain ⟨T,hst,ht,hT⟩ := ih (by omega)
    obtain ⟨G,_,hg,hgT⟩ := auxCurve hf.ne_zero T (by omega)
    have hex : ∃ x : Pt K, aeval x F = 0 ∧ aeval x G ≠ 0 := by
      by_contra! h
      apply hg
      let I : Ideal (R K) := Ideal.span {F}
      have : I.IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
      change F ∣ G
      apply Ideal.mem_span_singleton.mp
      change G ∈ I
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) I]
      exact mem_vanishingIdeal_iff.mpr fun x hx =>
        h x ((mem_zeroLocus_iff.mp hx) F (Ideal.subset_span (Set.mem_singleton _)))
    obtain ⟨x,hx,hy⟩ := hex
    have hnot : x ∉ T := fun hm => hy (hgT x hm)
    refine ⟨insert x T, hst.trans (Finset.subset_insert _ _),
      by rw [Finset.card_insert_of_notMem hnot, ht], ?_⟩
    intro y hym
    rcases Finset.mem_insert.mp hym with rfl|hm
    · exact hx
    · exact hT _ hm

set_option maxHeartbeats 1200000 in
lemma bound {F G : R K} (hf : Prime F) (hg : ¬ F ∣ G)
    {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (E : R K →ₗ[K] W) (hs : Function.Surjective E)
    (he : ∀ a b, E (F * a - G * b) = 0) :
    finrank K W ≤ F.totalDegree * G.totalDegree := by
  classical
  let d := F.totalDegree
  let e := G.totalDegree
  let B := Module.finBasis K W
  choose p hp using fun i => hs (B i)
  let n := Finset.univ.sup fun i => (p i).totalDegree
  let N := n + d + e
  let L := E.comp (V K N).subtype
  have ht : LinearMap.range L = ⊤ := by
    apply top_unique
    rw [← B.span_eq, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    have hni : (p i).totalDegree ≤ n := Finset.le_sup
      (f := fun j => (p j).totalDegree) (Finset.mem_univ i)
    exact ⟨⟨p i,(mem_restrictTotalDegree _ _ _).mpr (by dsimp [N]; omega)⟩,hp i⟩
  let D := ↥(V K (n+e)) × ↥(V K (n+d))
  let M : D →ₗ[K] V K N :=
    LinearMap.codRestrict (V K N)
      (((LinearMap.mulLeft K F).comp (V K (n+e)).subtype).coprod
        ((-LinearMap.mulLeft K G).comp (V K (n+d)).subtype)) (by
      intro u
      change F * u.1.val + -(G * u.2.val) ∈ V K N
      apply Submodule.add_mem
      · apply (mem_restrictTotalDegree _ _ _).mpr
        have h := (mem_restrictTotalDegree _ _ _).mp u.1.property
        apply (totalDegree_mul _ _).trans
        change d + _ ≤ n + d + e
        omega
      · apply Submodule.neg_mem
        apply (mem_restrictTotalDegree _ _ _).mpr
        have h := (mem_restrictTotalDegree _ _ _).mp u.2.property
        apply (totalDegree_mul _ _).trans
        change e + _ ≤ n + d + e
        omega)
  let mulV (A : R K) : V K n →ₗ[K] V K (n+A.totalDegree) :=
    LinearMap.codRestrict _ ((LinearMap.mulLeft K A).comp (V K n).subtype) (by
      intro t
      apply (mem_restrictTotalDegree _ _ _).mpr
      have h := (mem_restrictTotalDegree _ _ _).mp t.property
      exact (totalDegree_mul A t.val).trans (by omega))
  let J : V K n →ₗ[K] D := (mulV G).prod (mulV F)
  have hker : LinearMap.ker M ≤ LinearMap.range J := by
    intro u hu
    have h : F * u.1.val + -(G * u.2.val) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hu)
    rw [← sub_eq_add_neg, sub_eq_zero] at h
    obtain ⟨t,ht'⟩ := (hf.dvd_or_dvd (show F ∣ G * u.2.val from ⟨_,h.symm⟩)).resolve_left hg
    have hd : t.totalDegree ≤ n := by
      by_cases h0 : t = 0
      · simp [h0]
      have hd := (mem_restrictTotalDegree _ _ _).mp u.2.property
      rw [ht',totalDegree_mul_of_isDomain hf.ne_zero h0] at hd
      dsimp [d] at hd
      omega
    refine ⟨⟨t,(mem_restrictTotalDegree _ _ _).mpr hd⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ht'.symm)⟩
    change G * t = u.1.val
    apply mul_left_cancel₀ hf.ne_zero
    rw [h,ht',mul_left_comm]
  have hr : LinearMap.range M ≤ LinearMap.ker L := by
    rintro _ ⟨u,rfl⟩
    apply LinearMap.mem_ker.mpr
    change E (F * u.1.val + -(G * u.2.val)) = 0
    rw [← sub_eq_add_neg]
    exact he _ _
  have h₁ := (Submodule.finrank_mono hker).trans J.finrank_range_le
  have h₂ := Submodule.finrank_mono hr
  have h₃ := M.finrank_range_add_finrank_ker
  have h₄ := L.finrank_range_add_finrank_ker
  rw [ht,finrank_top] at h₄
  change _ = finrank K (↥(V K (n+e)) × ↥(V K (n+d))) at h₃
  rw [finrank_prod] at h₃
  have h₅ : finrank K W + finrank K (V K (n+e)) + finrank K (V K (n+d)) ≤
      finrank K (V K N) + finrank K (V K n) := by omega
  change finrank K W ≤ d * e
  unfold N at h₅
  nlinarith only [h₅, dimV K (n+e), dimV K (n+d), dimV K (n+d+e), dimV K n]

lemma separator (T : Finset (Pt K)) (x : Pt K) :
    ∃ p : R K, aeval x p = 1 ∧ ∀ y ∈ T, y ≠ x → aeval y p = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, map_one _, by simp⟩
  | @insert y T _ ih =>
    obtain ⟨p,hx,hp⟩ := ih
    by_cases h : y = x
    · subst y
      exact ⟨p,hx,by simpa using hp⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm h)
    refine ⟨p * ((X i - C (y i)) * C (x i - y i)⁻¹), ?_, ?_⟩
    · rw [map_mul,hx]; simp [mul_inv_cancel₀ (sub_ne_zero.mpr hi)]
    · intro z hz hne
      rcases Finset.mem_insert.mp hz with rfl|hm
      · simp
      · rw [map_mul,hp z hm hne,zero_mul]

def diff (x : Pt K) (i : Fin 2) : R K →ₗ[K] K :=
  (aeval (R := K) x).toLinearMap.comp (pderiv i).toLinearMap

lemma diff_mul (x : Pt K) (i : Fin 2) (a b : R K) :
    diff x i (a*b) = diff x i a * aeval x b + aeval x a * diff x i b := by
  change aeval x (pderiv i (a*b)) = _
  rw [pderiv_mul,map_add,map_mul,map_mul]
  rfl

lemma direction (x : Pt K) (F G : R K) (hf : ∀ i, aeval x (pderiv i F) = 0) :
    ∃ (D : R K →ₗ[K] K) (q : R K), D F = 0 ∧ D G = 0 ∧ aeval x q = 0 ∧ D q = 1 ∧
      ∀ a b, D (a*b) = D a * aeval x b + aeval x a * D b := by
  classical
  have h (i) : diff x i F = 0 := hf i
  by_cases hz : diff x 1 G = 0
  · refine ⟨diff x 1, X 1 - C (x 1), h _, hz, by simp, ?_, diff_mul _ _⟩
    change aeval x (pderiv 1 (X 1 - C (x 1) : R K)) = 1
    simp
  · let c := diff x 0 G / diff x 1 G
    refine ⟨diff x 0 - c • diff x 1, X 0 - C (x 0), ?_, ?_, by simp, ?_, ?_⟩
    · simp [h]
    · simp [c,div_mul_cancel₀ _ hz]
    · change aeval x (pderiv 0 (X 0 - C (x 0) : R K)) -
        c * aeval x (pderiv 1 (X 0 - C (x 0) : R K)) = 1
      simp
    · intro a b
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,diff_mul]
      ring

lemma jets (S T : Finset (Pt K)) (hst : S ⊆ T)
    (D : ↥S → R K →ₗ[K] K) (q : ↥S → R K)
    (hq : ∀ x, aeval x.val (q x) = 0) (hd : ∀ x, D x (q x) = 1)
    (hm : ∀ x a b, D x (a*b) = D x a * aeval x.val b + aeval x.val a * D x b) :
    Function.Surjective (fun p : R K =>
      ((fun t : ↥T => aeval t.val p), (fun s : ↥S => D s p))) := by
  classical
  choose L hl hl' using separator T
  rintro ⟨u,v⟩
  let P := ∑ t : ↥T, u t • L t.val
  have hP (t : ↥T) : aeval t.val P = u t := by
    unfold P
    rw [map_sum,Finset.sum_eq_single t]
    · simp [hl]
    · intro y _ hne
      rw [map_smul,hl' _ _ t.property (fun e => hne (Subtype.ext e.symm)),smul_zero]
    · simp
  let M := fun s : ↥S => (L s.val * L s.val) * q s
  have hM (t : ↥T) (s : ↥S) : aeval t.val (M s) = 0 := by
    by_cases h : t.val = s.val
    · simp only [M,h,map_mul,hq,mul_zero]
    · simp only [M,map_mul,hl' _ _ t.property h,zero_mul]
  have hD (s : ↥S) : D s (M s) = 1 := by
    unfold M
    rw [hm,hq,hd,mul_zero,zero_add,map_mul,hl]
    ring
  have hD' (s r : ↥S) (hne : r ≠ s) : D s (M r) = 0 := by
    unfold M
    rw [hm,hm,map_mul,hl' _ _ (hst s.property) (fun e => hne (Subtype.ext e.symm))]
    ring
  refine ⟨P + ∑ s : ↥S, (v s - D s P) • M s,Prod.ext ?_ ?_⟩
  · funext t
    change aeval t.val (P + _) = u t
    simp only [map_add,hP,map_sum,map_smul,hM,smul_zero,Finset.sum_const_zero,add_zero]
  · funext s
    change D s (P + _) = v s
    rw [map_add,map_sum (D s) _ (Finset.univ : Finset ↥S),Finset.sum_eq_single s]
    · simp [hD]
    · intro r _ hne
      rw [map_smul,hD' s r hne,smul_zero]
    · simp

lemma bezout {F G : R K} (hf : Prime F) (hg : ¬ F ∣ G)
    (S T : Finset (Pt K)) (hst : S ⊆ T)
    (hF : ∀ x ∈ T, aeval x F = 0) (hG : ∀ x ∈ T, aeval x G = 0)
    (hd : ∀ x ∈ S, ∀ i, aeval x (pderiv i F) = 0) :
    T.card + S.card ≤ F.totalDegree * G.totalDegree := by
  classical
  choose D q hdf hdg hq hdq hm using
    fun x : ↥S => direction x.val F G (hd _ x.property)
  let E : R K →ₗ[K] (↥T → K) × (↥S → K) :=
    (LinearMap.pi fun t : ↥T => (aeval (R := K) t.val).toLinearMap).prod (LinearMap.pi D)
  have hs : Function.Surjective E := jets S T hst D q hq hdq hm
  have he (a b : R K) : E (F*a-G*b) = 0 := by
    apply Prod.ext
    · funext t
      change aeval t.val (F*a-G*b) = 0
      rw [map_sub,map_mul,map_mul,hF _ t.property,hG _ t.property]
      ring
    · funext s
      change D s (F*a-G*b) = 0
      rw [map_sub,hm,hm,hdf,hdg,hF _ (hst s.property),hG _ (hst s.property)]
      ring
  simpa only [finrank_prod, finrank_pi, Fintype.card_coe] using bound hf hg E hs he

lemma counting (K : Type) [Field K] (d : ℕ) (hd : 0 < d) :
    let g := (d-1).choose 2
    g + 1 ≤ d*d-g ∧ (d*d-g) + 1 < finrank K (V K d) := by
  dsimp
  have h : 2 * (d-1).choose 2 + 3*d = d*d + 2 := by
    cases d with
    | zero => omega
    | succ m =>
      simp only [Nat.succ_sub_one]
      rw [Nat.choose_two_right, ← Finset.sum_range_id, mul_comm 2, Finset.sum_range_id_mul_two]
      cases m <;> simp only [Nat.succ_sub_one, Nat.zero_mul]; ring
  have h1 := dimV K d
  have h2 : (d+2)*(d+1) = d*d + 3*d + 2 := by ring
  omega

lemma budget [IsAlgClosed K] [Infinite K] {F : R K} (hf : Prime F)
    (S : Finset (Pt K)) (hs : ∀ x ∈ S, aeval x F = 0)
    (hd : ∀ x ∈ S, ∀ i, aeval x (pderiv i F) = 0)
    (hc : S.card = (F.totalDegree - 1).choose 2 + 1) : False := by
  classical
  have hp : 0 < F.totalDegree := by
    by_contra! h
    have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hh := hs x hx
    rw [hC,aeval_C] at hh
    exact hf.ne_zero (by rw [hC, show F.coeff 0 = 0 from hh, map_zero])
  obtain ⟨hn,hm⟩ := counting K _ hp
  obtain ⟨T,hst,ht,hT⟩ := extend hf S hs _ (hc.le.trans hn) hm
  obtain ⟨G,hdeg,hg,hG⟩ := auxCurve hf.ne_zero T (ht ▸ hm)
  have h := (bezout hf hg S T hst hT hG hd).trans (Nat.mul_le_mul_left _ hdeg)
  omega

end CMSingularBudget
end

open CMSingularBudget MvPolynomial in
theorem Conjectures.CenterManuscripts.PlaneSingularBudget : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; ∀ l, absq l → {u | bad l u}.ncard ≤ ((poly l).totalDegree - 1).choose 2) := by
  classical
  intro poly Z absq bad l ha
  let K := AlgebraicClosure ℚ
  let F := MvPolynomial.map (Int.castRingHom K) (poly l)
  have hf : Prime F := Irreducible.prime ha
  have hle : F.totalDegree ≤ (poly l).totalDegree :=
    Finset.sup_mono (support_map_subset _ _)
  apply le_trans _ (Nat.choose_le_choose 2 (Nat.sub_le_sub_right hle 1))
  by_contra! h
  obtain ⟨s,hsub,hfin,hcard⟩ := Set.exists_subset_ncard_eq h
  let f : ℚ × ℚ → Pt K := fun u => (algebraMap ℚ K) ∘ ![u.1,u.2]
  have hinj : Function.Injective f := by
    intro a b e
    exact Prod.ext ((algebraMap ℚ K).injective (congrFun e 0))
      ((algebraMap ℚ K).injective (congrFun e 1))
  have lift0 (u : ℚ × ℚ) (p : MvPolynomial (Fin 2) ℤ)
      (hp : aeval ![u.1,u.2] p = 0) :
      aeval (f u) (MvPolynomial.map (Int.castRingHom K) p) = 0 := by
    rw [aeval_eq_eval,eval_map]
    change aeval ((algebraMap ℚ K) ∘ ![u.1,u.2]) p = 0
    rw [aeval_algebraMap_apply,hp,map_zero]
  apply budget hf (hfin.toFinset.image f)
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    exact lift0 u _ (hsub (hfin.mem_toFinset.mp hu)).1
  · intro x hx i
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    unfold F
    rw [pderiv_map]
    exact lift0 u _ ((hsub (hfin.mem_toFinset.mp hu)).2 i)
  · rw [Finset.card_image_of_injective _ hinj, ← Set.ncard_eq_toFinset_card s hfin]
    exact hcard
