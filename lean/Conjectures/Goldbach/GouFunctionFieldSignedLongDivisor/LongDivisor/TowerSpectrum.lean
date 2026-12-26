import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.LongDivisor.PadicPoleBound

/-!
# Restricting pole counts to algebraic orbits visible on a tower

All reciprocal roots are taken in one algebraic closure of ℚ. A root is kept only
when *every* complex embedding respects the archimedean radius. All remaining
fibres of the b-th power map cancel on the tower. A Gauss norm bound can then
be applied solely to an integral polynomial divisor containing the kept roots.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Polynomial Finset Filter Dwork TgfqtShortProof

namespace LongDivisor.TowerSpectrum

abbrev K := AlgebraicClosure ℚ

def keep (A : ℝ) (z : K) : Prop := ∀ ι : K →+* ℂ, ‖ι z‖ ≤ A

private lemma unit_const {U V : ℤ[X]} (h : (U * V).coeff 0 = 1) :
    U.coeff 0 * V.coeff 0 = 1 := by
  simpa [Polynomial.coeff_mul] using h

private lemma nonunit_pos {U : ℤ[X]} (h : IsUnit (U.coeff 0)) (hn : ¬IsUnit U) :
    0 < U.natDegree := by
  by_contra! he
  exact hn ((eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero he)).symm ▸
    isUnit_C.mpr h : IsUnit U)

def root (P : ℤ[X]) (z : K) : Prop := (P.map (Int.castRingHom K)).eval z = 0

private lemma transport_root {P : ℤ[X]} (hP : P.coeff 0 = 1) (hI : Irreducible P)
    {x y : K} (hx : root P x) (hy : root P y) {A : ℝ} (h : keep A y⁻¹) :
    keep A x⁻¹ := by
  have hp : P.IsPrimitive := by
    intro a ha
    obtain ⟨V, rfl⟩ := ha
    rw [coeff_C_mul] at hP
    exact IsUnit.of_mul_eq_one _ hP
  have hir := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mp hI
  have he : ∀ z, root P z → aeval z (P.map (Int.castRingHom ℚ)) = 0 := by
    intro z hz
    rw [← eval_map_algebraMap, Polynomial.map_map,
      show (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K by ext; simp]
    exact hz
  have hc : IsConjRoot ℚ x y := isConjRoot_def.mpr
    ((minpoly.eq_of_irreducible hir (he x hx)).symm.trans
      (minpoly.eq_of_irreducible hir (he y hy)))
  obtain ⟨σ,hσ⟩ := hc.exists_algEquiv
  intro ι
  have ht := h (ι.comp σ.toRingHom)
  change ‖ι (σ y⁻¹)‖ ≤ A at ht
  rwa [map_inv₀, hσ] at ht

private lemma root_mul {U V : ℤ[X]} {x : K} : root (U * V) x ↔ root U x ∨ root V x := by
  simp only [root, Polynomial.map_mul, eval_mul, mul_eq_zero]

private lemma root_one {x : K} : ¬root 1 x := by simp [root]

/-- Separate whole irreducible factors over the integers according to the
archimedean size of the reciprocal roots in *all* embeddings. -/
theorem split_integral (A : ℝ) (P : ℤ[X]) (hP : P.coeff 0 = 1) :
    ∃ G H : ℤ[X], P = G * H ∧ G.coeff 0 = 1 ∧ H.coeff 0 = 1 ∧
      (∀ x, root G x → keep A x⁻¹) ∧ (∀ x, root H x → ¬keep A x⁻¹) := by
  induction P using (measure (fun p : ℤ[X] => p.natDegree)).wf.induction with
  | h P ih =>
    by_cases hz : P.natDegree = 0
    · have h1 := eq_C_of_natDegree_eq_zero hz
      rw [hP, map_one] at h1
      subst P
      exact ⟨1,1,(mul_one _).symm,by simp,by simp,fun _ h => (root_one h).elim,
        fun _ h => (root_one h).elim⟩
    by_cases hi : Irreducible P
    · by_cases h : ∃ y, root P y ∧ keep A y⁻¹
      · obtain ⟨y,hy,hy'⟩ := h
        exact ⟨P,1,(mul_one _).symm,hP,by simp,
          fun _ hx => transport_root hP hi hx hy hy',fun _ h => (root_one h).elim⟩
      · exact ⟨1,P,(one_mul _).symm,by simp,hP,fun _ h => (root_one h).elim,
          fun x hx hx' => h ⟨x,hx,hx'⟩⟩
    have hnu : ¬IsUnit P := fun hu => hz (natDegree_eq_zero_of_isUnit hu)
    rw [irreducible_iff, and_iff_right hnu] at hi
    push Not at hi
    obtain ⟨U,V,rfl,hu,hv⟩ := hi
    have h := unit_const hP
    have hu' := IsUnit.of_mul_eq_one _ h
    have hv' := IsUnit.of_mul_eq_one_right _ h
    have hn : U ≠ 0 ∧ V ≠ 0 := by
      constructor
      · intro he
        simp [he] at h
      · intro he
        simp [he] at h
    have hdeg := natDegree_mul hn.1 hn.2
    let U' := C (V.coeff 0) * U
    let V' := C (U.coeff 0) * V
    have hU : U'.coeff 0 = 1 := by unfold U'; rw [coeff_C_mul, mul_comm, h]
    have hV : V'.coeff 0 = 1 := by unfold V'; rw [coeff_C_mul, h]
    have hdU : U'.natDegree < (U * V).natDegree := by
      rw [hdeg, show U'.natDegree = U.natDegree from natDegree_C_mul hv'.ne_zero]
      exact Nat.lt_add_of_pos_right (nonunit_pos hv' hv)
    have hdV : V'.natDegree < (U * V).natDegree := by
      rw [hdeg, show V'.natDegree = V.natDegree from natDegree_C_mul hu'.ne_zero]
      exact Nat.lt_add_of_pos_left (nonunit_pos hu' hu)
    obtain ⟨G,H,hg,hg0,hh0,hgood,hbad⟩ := ih U' hdU hU
    obtain ⟨J,W,hj,hj0,hw0,hgood',hbad'⟩ := ih V' hdV hV
    refine ⟨G * J,H * W,?_,?_,?_,?_,?_⟩
    · have he : U' * V' = U * V := by
        unfold U' V'
        rw [mul_mul_mul_comm, ← Polynomial.C_mul, mul_comm (V.coeff 0), h, map_one, one_mul]
      rw [← he,hg,hj,mul_mul_mul_comm]
    · simp [Polynomial.coeff_mul,hg0,hj0]
    · simp [Polynomial.coeff_mul,hh0,hw0]
    · exact fun x hx => (root_mul.mp hx).elim (hgood x) (hgood' x)
    · exact fun x hx => (root_mul.mp hx).elim (hbad x) (hbad' x)

private theorem index_roots {M : Type} [CommMonoid M] (w : Multiset K) (f : K → M) :
    ∃ r : ℕ, r = w.card ∧ ∃ β : Fin r → K,
      (w.map f).prod = ∏ i, f (β i) ∧ ∀ i, β i ∈ w := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep w
  change ∃ r : ℕ, r = (l:Multiset K).card ∧ ∃ β : Fin r → K, _
  refine ⟨l.length, rfl, l.get, ?_, fun i => List.get_mem l i⟩
  change (Multiset.map f (l : Multiset K)).prod = _
  rw [Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
  have h : List.ofFn (fun i => f (l.get i)) = l.map f := by
    have hm := congrArg (List.map f) (List.ofFn_get l)
    rw [List.map_ofFn] at hm
    exact hm
  rw [h]

/-- One list in the algebraic closure works simultaneously for all embeddings. -/
private theorem factor_all {P : ℤ[X]} (hP : P.coeff 0 = 1) :
    ∃ r : ℕ, r = P.natDegree ∧ ∃ α : Fin r → K, (∀ i, root P (α i)⁻¹) ∧
      ∀ ι : K →+* ℂ, P.map (Int.castRingHom ℂ) = ∏ i, eulerFactor (ι (α i)) := by
  let U := P.map (Int.castRingHom K)
  have hU0 : U.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero]; simp [U,hP]
  have hu : U ≠ 0 := by intro h; simp [h] at hU0
  have hs := IsAlgClosed.splits U
  obtain ⟨r, hr, β, hb, hm⟩ := index_roots U.roots (fun x => X - C x)
  have hd : U.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  refine ⟨r, (hr.trans hs.natDegree_eq_card_roots.symm).trans hd, fun i => (β i)⁻¹, ?_, ?_⟩
  · intro i
    rw [inv_inv]
    exact (Polynomial.mem_roots hu).mp (hm i)
  let f : K → K[X] := fun z => 1 - C z * X
  have hfactor (i : Fin r) : X - C (β i) = C (-(β i)) * f (β i)⁻¹ := by
    have hne : β i ≠ 0 := by
      intro h
      have hroot := (Polynomial.mem_roots hu).mp (hm i)
      rw [Polynomial.IsRoot, h, hU0] at hroot
      exact one_ne_zero hroot
    rw [show f (β i)⁻¹ = 1 - C ((β i)⁻¹) * X from rfl, mul_sub, mul_one, ← mul_assoc, ← C_mul]
    simp [hne]
    ring
  have he := hs.eq_prod_roots
  rw [hb] at he
  simp_rw [hfactor] at he
  rw [Finset.prod_mul_distrib, ← mul_assoc, ← map_prod, ← map_mul] at he
  have hc := congrArg (fun F : K[X] => F.eval 0) he
  simp [hU0, eval_prod, f] at hc
  rw [← hc, C_1, one_mul] at he
  intro ι
  have h := congrArg (Polynomial.map ι) he
  rw [show U = P.map (Int.castRingHom K) from rfl, Polynomial.map_map, Polynomial.map_prod,
    show ι.comp (Int.castRingHom K) = Int.castRingHom ℂ by ext; simp] at h
  simpa only [f, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X,
    eulerFactor] using h

private lemma lead_of_kept {A : ℝ} (hA : 1 ≤ A) {G : ℤ[X]} {r : ℕ}
    (hr : r = G.natDegree) (α : Fin r → K) (hα : ∀ i, keep A (α i))
    (hf : ∀ ι : K →+* ℂ, G.map (Int.castRingHom ℂ) = ∏ i, eulerFactor (ι (α i))) :
    |(G.leadingCoeff : ℝ)| ≤ A ^ G.natDegree := by
  let ι := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  have hl : (G.map (Int.castRingHom ℂ)).leadingCoeff = (G.leadingCoeff : ℂ) :=
    Polynomial.leadingCoeff_map_of_injective Int.cast_injective G
  rw [← Complex.norm_intCast, ← hl, hf ι, Polynomial.leadingCoeff_prod, norm_prod, ← hr]
  calc
    _ ≤ ∏ _i : Fin r, A := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
      intro i _
      by_cases hz : ι (α i) = 0
      · simpa [eulerFactor,hz] using hA
      have hd : (1 : ℂ[X]).degree < (C (ι (α i)) * X).degree := by
        rw [degree_mul,degree_C hz,degree_one,degree_X,zero_add]
        exact zero_lt_one
      rw [eulerFactor, leadingCoeff_sub_of_degree_lt' hd, leadingCoeff_mul,leadingCoeff_C,
        leadingCoeff_X, mul_one, norm_neg]
      exact hα i ι
    _ = A ^ r := by simp

private lemma zeta_factors {P : ℤ[X]} (hP : P.coeff 0 = 1) {r : ℕ} (α : Fin r → ℂ)
    (hf : P.map (Int.castRingHom ℂ) = ∏ i, eulerFactor (α i)) :
    IsZeta (powers α) ((P.map (Int.castRingHom ℂ)) : PS ℂ) := by
  refine IsZeta.of_coeff (by simp [hP]) ?_
  rintro (_ | k)
  · simp
  · simp only [Polynomial.coeff_coe]
    exact (newton_identity hf k).symm

/-- The full expansion is retained as an identity. Its charged mass is just
the degree of a divisor satisfying a leading coefficient bound. -/
theorem integral_frame {A : ℝ} (hA : 1 ≤ A) {P : ℤ[X]} (hP : P.coeff 0 = 1) :
    ∃ G : ℤ[X], G ∣ P ∧ G.coeff 0 = 1 ∧ |(G.leadingCoeff : ℝ)| ≤ A ^ G.natDegree ∧
      ∃ (I : Type) (s : Finset I) (α : I → K),
        (∑ i ∈ s, if keep A (α i) then (1 : ℝ) else 0) = G.natDegree ∧
        ∀ ι : K →+* ℂ, IsZeta (fun k => ∑ i ∈ s, -(ι (α i)) ^ k)
          ((P.map (Int.castRingHom ℂ)) : PS ℂ) := by
  obtain ⟨G,H,h,hG,hH,hg,hh⟩ := split_integral A P hP
  obtain ⟨r,hr,β,hβ,hβ'⟩ := factor_all hG
  obtain ⟨m,_,γ,hγ,hγ'⟩ := factor_all hH
  have hb (i : Fin r) : keep A (β i) := by simpa using hg _ (hβ i)
  have hc (i : Fin m) : ¬keep A (γ i) := by simpa using hh _ (hγ i)
  refine ⟨G,⟨H,h⟩,hG,lead_of_kept hA hr β hb hβ',Fin r ⊕ Fin m,univ,
    Sum.elim β γ,?_,?_⟩
  · rw [Fintype.sum_sum_type]
    simp [hb,hc,hr]
  · intro ι
    have hu := (zeta_factors hG (fun i => ι (β i)) (hβ' ι)).mul
      (zeta_factors hH (fun i => ι (γ i)) (hγ' ι))
    rw [h,Polynomial.map_mul, Polynomial.coe_mul]
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    exact hu

def weight (A : ℝ) (z : K) (w : ℤ) : ℝ := if keep A z then |(w : ℝ)| else 0

lemma weight_nonneg (A : ℝ) (z : K) (w : ℤ) : 0 ≤ weight A z w := by
  unfold weight
  split <;> positivity

/-- An integral power sum on the progression 1 modulo b. A single set of
weights and algebraic numbers works over all complex embeddings. -/
def OrbitTower (b : ℕ) (U : ℕ → ℝ) (A M : ℝ) : Prop :=
  ∃ (I : Type) (s : Finset I) (α : I → K) (w : I → ℤ),
    (∑ i ∈ s, weight A (α i) (w i)) ≤ M ∧
    ∀ (ι : K →+* ℂ) (r : ℕ), (U (b*r+1) : ℂ) =
      ∑ i ∈ s, (w i : ℂ) * ι (α i) ^ (b*r+1)

namespace OrbitTower

variable {b : ℕ} {U V : ℕ → ℝ} {A M M' C : ℝ}

theorem cong (h : OrbitTower b U A M) (he : ∀ r, V (b*r+1) = U (b*r+1)) :
    OrbitTower b V A M := by
  obtain ⟨I,s,α,w,hw,hU⟩ := h
  exact ⟨I,s,α,w,hw,fun ι r => by rw [he,hU ι]⟩

theorem neg (h : OrbitTower b U A M) : OrbitTower b (fun r => -U r) A M := by
  obtain ⟨I,s,α,w,hw,hU⟩ := h
  refine ⟨I,s,α,fun i => -w i,?_,?_⟩
  · simpa only [weight,Int.cast_neg,abs_neg] using hw
  intro ι r
  simp only [Complex.ofReal_neg,hU ι,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]

theorem mono (h : OrbitTower b U A M) (hm : M ≤ M') : OrbitTower b U A M' := by
  obtain ⟨I,s,α,w,hw,hU⟩ := h
  exact ⟨I,s,α,w,hw.trans hm,hU⟩

theorem empty (b : ℕ) (hM : 0 ≤ M) : OrbitTower b (fun _ => 0) A M :=
  ⟨Unit,∅,0,0,by simpa,by simp⟩

theorem collection {I : Type} (b : ℕ) {W : I → ℕ → ℝ} (t : Finset I) {B : I → ℝ}
    (h : ∀ i ∈ t, OrbitTower b (W i) A (B i)) :
    OrbitTower b (fun r => ∑ i ∈ t, W i r) A (∑ i ∈ t, B i) := by
  have h' (i : ↥t) := h i.val i.property
  unfold OrbitTower at h'
  choose J s α w hm he using h'
  refine ⟨(i : ↥t) × J i,univ.sigma s,fun x => α x.1 x.2,fun x => w x.1 x.2,?_,?_⟩
  · rw [sum_sigma]
    apply (sum_le_sum (fun i _ => hm i)).trans_eq
    exact sum_attach t B
  intro ι r
  dsimp only
  rw [sum_sigma,← sum_attach t (fun i => W i (b*r+1)),Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => he i ι r

/-- A nonzero fibre coefficient in K stays nonzero under every embedding.
Consequently a fibre with even one large conjugate contributes exactly zero. -/
theorem base (h : OrbitTower b U A M) (hb : 0 < b) (hC : 0 ≤ C) (hA : 0 < A)
    (hh : ∀ r : ℕ, 1 ≤ r → |U (b*r+1)| ≤ C * A^(b*r+1)) :
    |U 1| ≤ M * A := by
  obtain ⟨I,s,α,w,hw,hU⟩ := h
  let β := fun i => α i ^ b
  let v := fun i => (w i : K) * α i
  let t := s.image β
  have hmem : ∀ i ∈ s, β i ∈ t := fun i hi => mem_image_of_mem β hi
  have hvisible (z : K) (hz : z ∈ t) (hn : (∑ i ∈ s with β i = z, v i) ≠ 0) :
      keep (A^b) z := by
    intro ι
    have hc : TgfqtShortProof.coeff s (fun i => ι (β i)) (fun i => ι (v i)) (ι z) ≠ 0 := by
      have he : ι (∑ i ∈ s with β i = z, v i) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hn
      rw [map_sum, sum_filter] at he
      simpa only [TgfqtShortProof.coeff, ι.injective.eq_iff] using he
    apply GFGStep.visible_pole _ _ _ (mul_nonneg hC hA.le) (pow_pos hA b) _ _ hc
    · intro r hr
      have he : (∑ i ∈ s, ι (v i) * (ι (β i))^r) = (U (b*r+1) : ℂ) := by
        rw [hU ι]
        refine sum_congr rfl fun i _ => ?_
        simp only [v,β,map_mul,map_intCast,map_pow,pow_succ',pow_mul,mul_assoc]
      rw [he,Complex.norm_real,Real.norm_eq_abs,mul_assoc,← pow_mul,← pow_succ']
      exact hh r hr
    · obtain ⟨i,hi,he⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨i,hi,congrArg ι he⟩
  let ι := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  have h₀ : (U 1 : ℂ) = ∑ i ∈ s, ι (v i) := by
    simpa only [mul_zero,zero_add,pow_one,v,map_mul,map_intCast] using hU ι 0
  rw [← Real.norm_eq_abs,← Complex.norm_real,h₀]
  apply le_trans _ (mul_le_mul_of_nonneg_right hw hA.le)
  rw [← sum_fiberwise_of_maps_to (g := β) hmem,← sum_fiberwise_of_maps_to
    (g := β) hmem (fun i => weight A (α i) (w i)),Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun z hz => ?_
  by_cases hn : (∑ i ∈ s with β i = z, v i) = 0
  · rw [← map_sum,hn,map_zero,norm_zero]
    exact mul_nonneg (sum_nonneg fun i _ => weight_nonneg _ _ _) hA.le
  have hkeep := hvisible z hz hn
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i hi => ?_
  have hβ : α i ^ b = z := (mem_filter.mp hi).2
  have hi' : keep A (α i) := by
    intro σ
    have hl := hkeep σ
    rw [← hβ,map_pow,norm_pow] at hl
    exact le_of_pow_le_pow_left₀ hb.ne' hA.le hl
  simp only [v,map_mul,map_intCast,norm_mul,Complex.norm_intCast,weight,ite_eq_left hi']
  exact mul_le_mul_of_nonneg_left (hi' ι) (abs_nonneg _)

end OrbitTower

/-- No individual archimedean estimate is needed. Only reciprocal roots
with every conjugate inside radius A enter the bound. -/
theorem orbit_expansion_of_cap {p : ℕ} [Fact p.Prime] (b : ℕ) {T : ℕ → ℤ}
    (hrat : ∃ (P₀ Q₀ : ℚ[X]), Q₀.coeff 0 = 1 ∧
      ∃ a : ℕ → ℤ, IsZeta (fun k => (T k : ℚ)) (PowerSeries.mk (fun k => (a k : ℚ))) ∧
        (Q₀ : PS ℚ) * PowerSeries.mk (fun k => (a k : ℚ)) = (P₀ : PS ℚ))
    {A R_p B : ℝ} (hA : 1 ≤ A) (hAR : A < R_p) (hB : 1 ≤ B)
    (hcap : capped (fun s => (T s : ℂ_[p])) R_p B) :
    OrbitTower b (fun s => (T s : ℝ)) A (2 * (Real.log B / Real.log (R_p / A))) := by
  obtain ⟨P,Q,a,a',hP0,hQ0,hcop,hZ,hQF,hZ',hPF⟩ := reduced_zeta_pair hrat
  obtain ⟨G,hG,hG0,hG_lead,I,s,α,hα,hZα⟩ := integral_frame hA hP0
  obtain ⟨H,hH,hH0,hH_lead,J,t,β,hβ,hZβ⟩ := integral_frame hA hQ0
  have hcap_neg : capped (fun k => ((-T k : ℤ) : ℂ_[p])) R_p B := by
    simpa only [Int.cast_neg] using hcap.neg
  have hdegG := degree_le_log hA hAR (degree_pow_le_cap_factor
    hZ hP0 hQ0 hcop hQF hA hAR hB hG hG0 hG_lead hcap)
  have hdegH := degree_le_log hA hAR (degree_pow_le_cap_factor
    hZ' hQ0 hP0 hcop.symm hPF hA hAR hB hH hH0 hH_lead hcap_neg)
  refine ⟨I ⊕ J, s.disjSum t, Sum.elim α β,
    Sum.elim (fun _ => -1) (fun _ => 1), ?_, ?_⟩
  · rw [Finset.sum_disjSum]
    simp only [Sum.elim_inl,Sum.elim_inr,weight,Int.cast_neg,Int.cast_one,abs_neg,abs_one,hα,hβ]
    linarith
  let iQ : ℚ →+* ℂ := algebraMap ℚ ℂ
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  let Qc : ℂ[X] := Q.map (Int.castRingHom ℂ)
  have hPc_eq : Pc = (P.map (Int.castRingHom ℚ)).map iQ := by
    unfold Pc; rw [Polynomial.map_map]; congr 1
  have hQc_eq : Qc = (Q.map (Int.castRingHom ℚ)).map iQ := by
    unfold Qc; rw [Polynomial.map_map]; congr 1
  have hZ_C : IsZeta (fun k => ((T k : ℝ) : ℂ))
      (PowerSeries.map iQ (PowerSeries.mk (fun k => (a k : ℚ)))) := by
    have hh := hZ.map iQ
    have ht : (fun k => iQ (T k : ℚ)) = (fun k => ((T k : ℝ) : ℂ)) := by
      ext k; simp [iQ]
    rwa [ht] at hh
  have hQF_C : (Qc : PS ℂ) * PowerSeries.map iQ (PowerSeries.mk (fun k => (a k : ℚ))) = (Pc : PS ℂ) := by
    have hmap := congrArg (PowerSeries.map iQ) hQF
    rw [map_mul] at hmap
    have hcoe (R : ℚ[X]) : PowerSeries.map iQ (R : PS ℚ) = (R.map iQ : PS ℂ) := by
      ext k; rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
    rw [hcoe, hcoe, ← hPc_eq, ← hQc_eq] at hmap
    exact hmap
  intro ι r
  have hx := (hZβ ι).mul hZ_C
  rw [hQF_C] at hx
  have he := hx.same (hZα ι) (k := b*r+1) (Nat.succ_pos _)
  simp only [Finset.sum_neg_distrib] at he
  rw [Finset.sum_disjSum]
  simp only [Sum.elim_inl,Sum.elim_inr,Int.cast_neg,Int.cast_one,neg_mul,one_mul,
    Finset.sum_neg_distrib]
  linear_combination he

end LongDivisor.TowerSpectrum
