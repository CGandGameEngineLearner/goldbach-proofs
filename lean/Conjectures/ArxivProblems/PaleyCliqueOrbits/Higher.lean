import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap

/-!
# Equality in degrees at least four

The early rank estimates for the first ternary powers complement the
uniform degree and incidence estimates for signed components.
-/

/-! The four upper coefficients at the second-to-last digit for q=243. -/

noncomputable section

namespace PaleyShift.Boundary

open Polynomial Finset Module

variable {K : Type*} [Field K] {F : K[X]}

def high : Finset ℕ := {9,10,12,13}

/-- Any multiple of a polynomial of degree at least seven with degree
at most six vanishes. -/
lemma short_zero (hu : 7 ≤ F.natDegree) {P : K[X]} (hd : F ∣ P)
    (hp : P.natDegree ≤ 6) : P = 0 := by
  by_contra h
  have := natDegree_le_of_dvd hd h
  omega

lemma lift_high {V : Submodule K K[X]} (hr : finrank K V = 4)
    (hu : 7 ≤ F.natDegree)
    (hd : ∀ P ∈ V, F ∣ P)
    (hs : ∀ P ∈ V, ∀ i : ℕ, (4 < i ∨ i = 2) → i ∉ high → P.coeff i = 0)
    {j : ℕ} (hj : j ∈ high) :
    ∃ A : K[X], F ∣ X^j + A ∧ A.natDegree ≤ 4 ∧ A.coeff 2 = 0 := by
  let g : V →ₗ[K] (high → K) := {
    toFun := fun P i => (P : K[X]).coeff i.val
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨P,hP⟩ h
    apply Subtype.ext
    apply short_zero hu (hd P hP)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases htop : i ∈ high
    · exact congrFun h ⟨i,htop⟩
    exact hs P hP i (.inl (by omega)) htop
  let : Module.Finite K V := Module.finite_of_finrank_pos (hr.symm ▸ (by decide : 0 < 4))
  have he : finrank K V = finrank K (high → K) := by
    rw [hr,Module.finrank_pi]
    decide
  obtain ⟨⟨P,hP⟩,hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
    (fun i : high => (X^j : K[X]).coeff i.val)
  have hzero (i : ℕ) (h : 4 < i ∨ i = 2) : (P-X^j).coeff i = 0 := by
    rw [coeff_sub,sub_eq_zero]
    by_cases htop : i ∈ high
    · exact congrFun hp ⟨i,htop⟩
    rw [hs P hP i h htop, coeff_X_pow, ite_eq_right (by rintro rfl; contradiction)]
  exact ⟨P-X^j,by rw [add_sub_cancel]; exact hd P hP,
    natDegree_le_iff_coeff_eq_zero.mpr (fun i h => hzero i (.inl h)),hzero 2 (.inr rfl)⟩

lemma difference_multiple {A B : K[X]} {j : ℕ} (ha : F ∣ X^9 + A)
    (hb : F ∣ X^(j+9) + B) : F ∣ X^j*A-B := by
  have h := dvd_sub (dvd_mul_of_dvd_right ha (X^j)) hb
  rw [mul_add,← pow_add,add_sub_add_left_eq_sub] at h
  exact h

lemma identify_remainder {A B D : K[X]} (hu : 7 ≤ F.natDegree)
    (ha : F ∣ X^9 + A) (ha' : A.natDegree ≤ 4)
    (hb : F ∣ X^(1+9) + B) (hb' : B.natDegree ≤ 4) (hb'' : B.coeff 2 = 0)
    (hd : F ∣ X^(3+9) + D) (hd' : D.natDegree ≤ 4) : A.natDegree = 0 := by
  have hrem {P Q : K[X]} (h : F ∣ P-Q) (hp : P.natDegree ≤ 6) (hq : Q.natDegree ≤ 4) :
      P = Q := sub_eq_zero.mp (short_zero hu h ((natDegree_sub_le _ _).trans
        (max_le hp (hq.trans (by decide)))))
  by_cases h : A = 0
  · simp [h]
  have h1 := hrem (difference_multiple (j:=1) ha hb)
    (by rw [natDegree_X_pow_mul _ h]; omega) hb'
  have hA := congrArg natDegree h1
  rw [natDegree_X_pow_mul _ h] at hA
  have h3 := hrem (difference_multiple (j:=3) ha hd)
    (by rw [natDegree_X_pow_mul _ h]; omega) hd'
  have hA' := congrArg natDegree h3
  rw [natDegree_X_pow_mul _ h] at hA'
  rw [pow_one] at h1
  by_contra hne
  apply leadingCoeff_ne_zero.mpr h
  rw [leadingCoeff,show A.natDegree = 1 by omega,← coeff_X_mul,h1]
  exact hb''

lemma ninth_multiple {V : Submodule K K[X]} (hr : finrank K V = 4)
    (hu : 7 ≤ F.natDegree)
    (hd : ∀ P ∈ V, F ∣ P)
    (hs : ∀ P ∈ V, ∀ i : ℕ, (4 < i ∨ i = 2) → i ∉ high → P.coeff i = 0) :
    ∃ c : K, F ∣ X^9 + C c := by
  obtain ⟨A,ha,ha',_⟩ := lift_high hr hu hd hs (show 9 ∈ high by decide)
  obtain ⟨B,hb,hb',hb''⟩ := lift_high hr hu hd hs (show 1+9 ∈ high by decide)
  obtain ⟨D,hd,hd',_⟩ := lift_high hr hu hd hs (show 3+9 ∈ high by decide)
  have hl := identify_remainder hu ha ha' hb hb' hb'' hd hd'
  have hs' : ∀ D : K[X], A = D → F ∣ X^9 + D := by
    intro D he
    exact he ▸ ha
  exact ⟨A.coeff 0, hs' _ (eq_C_of_natDegree_eq_zero hl)⟩


variable [CharP K 3]

lemma degree_ninth (hF : Irreducible F) (hu : 7 ≤ F.natDegree) {c : K}
    (hd : F ∣ X^9+C c) : F.natDegree = 9 ∧ ∀ i, i ≠ 0 → i ≠ 9 → F.coeff i = 0 := by
  obtain ⟨Q,hQ⟩ := hd
  have hdeg : (X^9 + C c).natDegree = 9 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C,natDegree_X_pow]; decide),
      natDegree_X_pow]
  rw [hQ] at hdeg
  have hn : Q ≠ 0 := by
    intro hz
    rw [hz,mul_zero,natDegree_zero] at hdeg
    contradiction
  rw [natDegree_mul hF.ne_zero hn] at hdeg
  have hder : derivative F = 0 := by
    have hzero : derivative (X^9+C c) = 0 := by
      rw [map_add,derivative_X_pow,derivative_C,add_zero,
        (CharP.cast_eq_zero_iff K 3 (9:ℕ)).mpr (by decide), map_zero,zero_mul]
    rw [hQ,derivative_mul] at hzero
    have hdiv : F ∣ derivative F * Q := by
      rw [eq_neg_of_add_eq_zero_left hzero]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    have hh := (hF.prime.dvd_or_dvd hdiv).resolve_right fun h => by
      have := natDegree_le_of_dvd h hn
      omega
    by_contra hz
    exact (natDegree_derivative_lt (by omega : F.natDegree ≠ 0)).not_ge
      (natDegree_le_of_dvd hh hz)
  have ht : 3 ∣ F.natDegree := by
    have hz := congrArg (fun P : K[X] => P.coeff (F.natDegree-1)) hder
    rw [coeff_derivative,coeff_zero,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)] at hz
    exact (CharP.cast_eq_zero_iff K 3 _).mp
      ((mul_eq_zero.mp hz).resolve_left (leadingCoeff_ne_zero.mpr hF.ne_zero))
  refine ⟨by omega,?_⟩
  intro i hi hi'
  have he : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  have hne : Q.coeff 0 ≠ 0 := fun h => hn (he.trans (by rw [h,map_zero]))
  have h := congrArg (fun P : K[X] => P.coeff i) hQ
  rw [coeff_add, coeff_X_pow, ite_eq_right hi', coeff_C, ite_eq_right hi,
    zero_add, he, coeff_mul_C] at h
  exact (mul_eq_zero.mp h.symm).resolve_right hne

end PaleyShift.Boundary

/-! A common factor of high outer degree at the third digit of 243
must itself involve only the zeroth and ninth powers of that digit. -/

noncomputable section
namespace PaleyShift.Boundary

open Polynomial Polynomial.Bivariate Finset Module PaleyRows PaleyDigits

variable {K : Type*} [Field K] {F : K[X][Y]} {W : Submodule K K[X]} {d : ℕ}

lemma slot_gap (hd : 2*d = 3^5+1) {i : ℕ}
    (hi : i ∈ J 3 d ∨ ∃ k ∈ J 3 d, i = k + 3^5) :
    i / 27 ≤ 4 ∧ i / 27 ≠ 2 ∨ i / 27 ∈ high := by
  have hbase {u : ℕ} (hu : u ∈ J 3 d) : u/27 ≤ 4 ∧ u/27 ≠ 2 := by
    have h : u / 27 ∈ J 3 4 := J_high (by decide) hd hu (by decide : 1 ≤ 3) (by decide)
    have h' := (J_split.mp h).1
    exact ⟨J_le h,by omega⟩
  rcases hi with hi | ⟨k,hk,rfl⟩
  · exact .inl (hbase hi)
  · right
    simp only [high,mem_insert,mem_singleton]
    have := hbase hk
    norm_num
    omega

lemma stage_gap (hd : 2*d = 3^5+1) (hw : Supported W 3 5 d) {P : K[X][Y]}
    (hp : P ∈ rowModule (stage W 3 3)) (i : ℕ) (hi : 4 < i ∨ i = 2)
    (hn : i ∉ high) : P.coeff i = 0 := by
  rw [stage, window, rowModule_shifts] at hp
  induction hp using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨Q,hQ,rfl⟩ := hP
    rw [blocks_eq_sum,finsetSum_coeff]
    apply sum_eq_zero
    intro k hk
    have h : i ≠ k/3^3 := by
      rintro rfl
      rcases slot_gap hd (hw _ hQ k hk) with h|h
      · change k/27 ≤ 4 ∧ k/27 ≠ 2 at h
        norm_num at hi
        omega
      · exact hn h
    rw [AddMonoidAlgebra.coeff_smul_apply,coeff_C_mul,coeff_X_pow,
      ite_eq_right h,mul_zero,smul_zero]
  | zero => simp
  | add _ _ _ _ hP hQ => rw [coeff_add,hP,hQ,add_zero]
  | smul _ _ _ h => rw [AddMonoidAlgebra.coeff_smul_apply,h,smul_zero]

lemma sparse_factor [CharP K 3] (hd : 2*d = 3^5+1) (hw : Supported W 3 5 d)
    (hr : rowRank (stage W 3 3) = 4)
    (hF : Irreducible F) (hu : 7 ≤ F.natDegree)
    (hdiv : ∀ P ∈ rowModule (stage W 3 3), F ∣ P) :
    ∀ i, i ≠ 0 → i ≠ 9 → F.coeff i = 0 := by
  let V := stage W 3 3
  let U := Submodule.span (RatFunc K) (ratRow '' (V : Set K[X][Y]))
  let f := algebraMap K[X] (RatFunc K)
  have hi : Function.Injective f := IsFractionRing.injective K[X] (RatFunc K)
  have hdv (P : (RatFunc K)[X]) (hp : P ∈ U) : ratRow F ∣ P := by
    induction hp using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨Q,hQ,rfl⟩ := h
      exact Polynomial.map_dvd f (hdiv _ (Submodule.subset_span hQ))
    | zero => exact dvd_zero _
    | add _ _ _ _ hp hq => exact dvd_add hp hq
    | smul c _ _ hp => rw [smul_eq_C_mul]; exact dvd_mul_of_dvd_right hp _
  have hgap (P : (RatFunc K)[X]) (hp : P ∈ U) (i : ℕ)
      (hi : 4 < i ∨ i=2) (hn : i ∉ high) : P.coeff i = 0 := by
    induction hp using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨Q,hQ,rfl⟩ := h
      rw [ratRow,coeff_map,stage_gap hd hw (Submodule.subset_span hQ) _ hi hn,map_zero]
    | zero => simp
    | add _ _ _ _ hp hq => rw [coeff_add,hp,hq,add_zero]
    | smul c _ _ hp => rw [AddMonoidAlgebra.coeff_smul_apply,hp,smul_zero]
  have hpr : F.IsPrimitive := hF.isPrimitive (by omega)
  have hrf : Irreducible (ratRow F) := hpr.irreducible_iff_irreducible_map_fraction_map.mp hF
  have hur : 7 ≤ (ratRow F).natDegree :=
    hu.trans_eq (natDegree_map_eq_of_injective hi F).symm
  obtain ⟨c,hc⟩ := ninth_multiple (V:=U) hr hur hdv hgap
  intro i h0 h9
  have h := (degree_ninth hrf hur hc).2 i h0 h9
  rw [ratRow,coeff_map] at h
  exact hi (h.trans (map_zero _).symm)

lemma contract_ninth {n : ℕ} (hf : 0 < xdeg F) (hf' : xdeg F ≤ n)
    (hs : ∀ i, i ≠ 0 → i ≠ 9 → F.coeff i = 0) :
    ∃ G : K[X][Y], 0 < xdeg G ∧ xdeg G ≤ n ∧ G.natDegree ≤ 1 ∧
      ∀ t : K, eval (C (t^243)) G = eval (C (t^27)) F := by
  let G := C (F.coeff 9)*Y + C (F.coeff 0)
  have he : F = C (F.coeff 9)*Y^9 + C (F.coeff 0) := by
    ext i : 2
    rw [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
    by_cases h0 : i = 0
    · simp [h0]
    by_cases h9 : i = 9
    · simp [h9]
    simp [h0,h9,hs i h0 h9]
  have h0 : G.coeff 0 = F.coeff 0 := by simp [G]
  have h1 : G.coeff 1 = F.coeff 9 := by simp [G]
  have hy : G.natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by simp)) (by simp)
  refine ⟨G,?_,?_,hy,?_⟩
  · by_contra! hz
    apply hf.not_ge
    apply xdeg_le_iff.mpr
    intro i
    by_cases hi : i = 0
    · rw [hi,← h0]
      exact xdeg_le_iff.mp hz _
    by_cases hi' : i = 9
    · rw [hi',← h1]
      exact xdeg_le_iff.mp hz _
    simp [hs i hi hi']
  · apply xdeg_le_iff.mpr
    intro i
    by_cases hi : i = 0
    · rw [hi,h0]
      exact xdeg_le_iff.mp hf' _
    by_cases hi' : i = 1
    · rw [hi',h1]
      exact xdeg_le_iff.mp hf' _
    rw [coeff_eq_zero_of_natDegree_lt (hy.trans_lt (by omega)),natDegree_zero]
    omega
  · intro t
    conv_rhs => rw [he]
    unfold G
    rw [eval_add,eval_mul,eval_C,eval_X,eval_C,
      eval_add,eval_mul,eval_C,eval_X_pow,eval_C,← map_pow,← pow_mul]

end PaleyShift.Boundary

/-! The fifth ternary power gains a fifth row at its third digit.
This saves nine dimensions at the final digit, avoiding equality in
the pencil estimate for 124 signed marks. -/

noncomputable section
namespace PaleyShift.Boundary

open Polynomial Polynomial.Bivariate Finset Module PaleyRows PaleyDigits PaleyMixed

variable {K ι : Type*} [Field K] [CharP K 3] [Fintype ι] {x : ι → K}
    {W : Submodule K K[X]} [Module.Finite K W] {d b m : ℕ}

lemma no_mixed_243 (hd : 2*d = 3^5+1) (hx : Function.Injective x)
    (hfix : ∀ i, x i^(3^(5+5)) = x i) (hN : 124 ≤ Fintype.card ι)
    (hw : Supported W 3 5 d)
    (hpt : HasPointed (stage W 3 3) x (3^3) b m)
    (hr : rowRank (stage W 3 3) = 4)
    (hnm : ∀ T : Finset ι, Fintype.card ι ≤ T.card+6 →
      ¬ HasMobius (fun i : T => x i.val) (3^5)) :
    ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      (∀ P ∈ rowModule (stage W 3 3), F ∣ P) → False := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro F hF hf _ hdiv
  have hs := fiber_of_pointed hpt hF hf hdiv
  have hM := stage_xdeg (by decide) hd hw (by decide : 1 ≤ 3) (by decide)
  obtain ⟨P,hP,hli⟩ := independent_rows (stage W 3 3)
  let i : Fin (rowRank (stage W 3 3)) := ⟨0,by omega⟩
  have hlow : xdeg F ≤ 17 :=
    (xdeg_dvd (hdiv _ (Submodule.subset_span (hP i))) (hli.ne_zero i)).trans (hM _ (hP i))
  by_cases hu : F.natDegree ≤ 6
  · obtain ⟨T,ht,hmob⟩ := pure_forces_mobius (by decide : 3 ≤ 5) hx hfix hf
      (by omega) hu hs (by decide) (by omega) (by omega)
    exact hnm T ht hmob
  have hg := sparse_factor hd hw hr hF (by omega) hdiv
  obtain ⟨G,hpos,hlow',hdeg,he⟩ := contract_ninth hf hlow hg
  have hsg : ∀ i, eval (C (x i^(3^5))) G ∣ (X-C (x i))^b := by
    intro i
    rw [show 3^5 = 243 by decide, he]
    exact hs i
  obtain ⟨T,ht,hmob⟩ := pure_forces_mobius (by decide : 5 ≤ 5) hx hfix hpos
    (by omega) hdeg hsg (by decide) (by omega) (by omega)
  exact hnm T (by omega) hmob

lemma ternary_low {D R : ℕ → ℕ} (L : Ladder 3 5 D R) (h1 : 40 ≤ D 1) :
    64 ≤ D 3 ∧ 4 ≤ R 3 := by
  have h2 := L.grow 1 le_rfl (by decide)
  have hr := L.rank 2 (by decide) (by decide)
  have h3 := L.grow 2 (by decide) (by decide)
  have hr' := L.rank 3 (by decide) (by decide)
  norm_num [bound,budget,spare] at h2 hr h3 hr'
  omega

lemma rank_243 (hd : 2*d = 3^5+1) (hx : Function.Injective x)
    (hfix : ∀ i, x i^(3^(5+5)) = x i) (hN : 124 ≤ Fintype.card ι)
    (hw : Supported W 3 5 d) (hv : ∀ P ∈ W, ∀ i, P.eval (x i) = 0)
    (hpt : HasPointed (stage W 3 3) x (3^3) b m)
    (L : Ladder 3 5 (fun j => finrank K (stage W 3 j)) (fun j => rowRank (stage W 3 j)))
    (h1 : 40 ≤ finrank K (stage W 3 1))
    (hnm : ∀ T : Finset ι, Fintype.card ι ≤ T.card+6 →
      ¬ HasMobius (fun i : T => x i.val) (3^5)) :
    5 ≤ rowRank (stage W 3 3) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hl,hr⟩ := ternary_low L h1
  by_contra! hn
  have hr' : rowRank (stage W 3 3) = 4 := by omega
  have h0 := no_mixed_243 hd hx hfix hN hw hpt hr' hnm
  have hM : ∀ P ∈ stage W 3 3, xdeg P ≤ 17 :=
    stage_xdeg (by decide) hd hw (by decide) (by decide)
  have hD (P) (hP : P ∈ stage W 3 3) := stage_row (by decide) hd hw hv
    (by decide : 1 ≤ 3) (by decide) (P:=P) (Submodule.subset_span hP)
  let S := univ.image x
  have hc : S.card = Fintype.card ι := (card_image_of_injective _ hx).trans card_univ
  have hg : Function.Injective (fun z : K => z^(3^3)) := (iterateFrobenius K 3 3).injective
  have hz : ∀ z ∈ S, ∀ P ∈ stage W 3 3, P.evalEval z (z^(3^3)) = 0 := by
    rintro _ hz P hP
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    rw [eval_diagonal]
    exact (hD P hP).2 i
  have hh := mixed_height_bound (stage W 3 3) S (by omega : 13 < S.card) _ hg
    (by omega) hM (fun P hP => (hD P hP).1) hz h0
  omega

end PaleyShift.Boundary

end

end

end

/-! The height budget at the extremal cardinality, with a stronger
third-stage estimate at 243. -/

noncomputable section

namespace PaleyShift.Boundary

open Polynomial PaleyRows PaleyMixed Module

variable {K ι : Type*} [Field K] [Fintype ι]
    {p e d : ℕ} {x : ι → K} {V : Submodule K K[X]} [Module.Finite K V]

theorem height_budget [Fact p.Prime] [CharP K p] (M : Marks V x p e d)
    (he : 3 ≤ e) (hq : 81 ≤ p^e) (h125 : p^e ≠ 125)
    (hN : 2*Fintype.card ι = p^e+p^e % 4+2)
    (hfix : ∀ i, x i^(p^(e+e)) = x i)
    (hct : ∀ j, 1 ≤ j → j ≤ e →
      HasContact (stage V p j) x (fun i => x i^(p^j)) ((p^j+1)/2) ((p^(e-j)-1)/2))
    (hpt : ∀ j, 1 ≤ j → j ≤ e →
      HasPointed (stage V p j) x (p^j) ((p^j+1)/2) ((p^(e-j)-1)/2))
    (hnm : ¬ HasMobius x (p^e))
    (hnear : 243 ≤ p^e → ∀ T : Finset ι, Fintype.card ι ≤ T.card+30 →
      ¬ HasMobius (fun i : T => x i.val) (p^e)) :
    ∃ H₀, GoodBound ((p+1)/2) (p^(e-1)) (Fintype.card ι)
      (dims V p (e-1)) (bound p (e-1)+1) H₀ ∧
      (p^e=81 → H₀≤1) ∧ (p^e=343 → H₀≤14) := by
  have hp := M.hp
  have L := M.ladder
  have hlo : p^e < 2*Fintype.card ι := by omega
  have hcases : p = 3 ∨ p = 5 ∨ p = 7 ∨ 11 ≤ p := by
    by_cases h : 11 ≤ p
    · exact Or.inr (Or.inr (Or.inr h))
    have hh : p.Prime := Fact.out
    interval_cases p <;> first | decide | norm_num at hh
  rcases hcases with rfl|rfl|rfl|hlarge
  · have h4 : 4 ≤ e := by
      by_contra! h
      rw [show e=3 by omega] at hq
      contradiction
    have h2 := L.grow 1 le_rfl (by omega)
    have h1 := M.ternary
    norm_num [bound,budget,spare] at h2
    by_cases he4 : e=4
    · subst e
      norm_num at hN h1
      have hr2 := L.rank 2 (by decide) (by decide)
      norm_num [bound,budget] at hr2
      have hr : 5 ≤ ranks V 3 2 := by
        have h : 4 ≤ ranks V 3 2 := by omega
        have h' : 20 ≤ dims V 3 2 := by omega
        apply graph_rank_gain (E:=1) (u:=10) hp M.hd (by decide) (by decide)
          M.hx hfix M.support M.vanish (hct 2 (by decide) (by decide)) (by decide) hnm h h'
        all_goals norm_num [bound,budget,cap]
        all_goals omega
      refine ⟨1,?_,by decide,by decide⟩
      have h3 := L.grow 2 (by decide) (by decide)
      norm_num [bound,budget,spare] at h3 ⊢
      constructor <;> omega
    by_cases he5 : e=5
    · subst e
      norm_num at hN h1
      have hh := ternary_low L h1
      have hr : 5 ≤ ranks V 3 3 := rank_243 M.hd M.hx hfix (by omega) M.support
        M.vanish (hpt 3 (by decide) (by decide)) L h1
          (fun T hT => hnear (by decide) T (by omega))
      refine ⟨0,?_,by decide,by decide⟩
      have h4 := L.grow 3 (by decide) (by decide)
      norm_num [bound,budget,spare] at h4 ⊢
      constructor <;> omega
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 6 ≤ e by omega)
    rw [Nat.add_comm] at hn
    subst e
    have hbig : 343 < 3^(n+6) := (show 343 < 3^6 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨16*3^n,L.good_3_6 hlo h1,by omega,by omega⟩
  · have h4 : 4 ≤ e := by
      by_contra! h
      rw [show e=3 by omega] at h125
      contradiction
    have hbig : 343 < 5^e := (show 343 < 5^4 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) h4)
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h4
    rw [Nat.add_comm] at hn
    subst e
    have h9 : 9 ≤ ranks V 5 (n+2) := by
      cases n with
      | zero =>
        have h2 : 108 ≤ dims V 5 2 := L.second hp (by decide)
        have hr2 := L.rank 2 (by decide) (by decide)
        norm_num [bound,budget] at hr2 hN
        have hr : 8 ≤ ranks V 5 2 := by omega
        apply graph_rank_gain (E:=5) (u:=30) hp M.hd (by decide) (by decide)
          M.hx hfix M.support M.vanish (hct 2 (by decide) (by decide)) (by decide) hnm hr h2
        all_goals norm_num [bound,budget,cap]
        all_goals omega
      | succ n =>
        exact five_rank_gain (n:=n) M.hd M.hx hfix M.support M.vanish
          (hpt (n+3) (by omega) (by omega)) L hlo (hnear (by omega))
    exact ⟨27*5^n,L.good_5_4 hlo h9,by omega,by omega⟩
  · by_cases h3 : e=3
    · subst e
      norm_num at hN
      have h1 : 64 ≤ dims V 7 1 := L.first
      have hr1 := L.rank 1 le_rfl (by decide)
      norm_num [bound,budget] at hr1
      have hr : 17 ≤ ranks V 7 1 := by
        have h : 16 ≤ ranks V 7 1 := by omega
        apply graph_rank_gain (E:=1) (u:=58) hp M.hd (by decide) (by decide)
          M.hx hfix M.support M.vanish (hct 1 le_rfl (by decide)) (by decide) hnm h h1
        all_goals norm_num [bound,budget,cap]
        all_goals omega
      refine ⟨14,?_,by decide,by decide⟩
      have h2 := L.grow 1 le_rfl (by decide)
      norm_num [bound,budget,spare] at h2 ⊢
      constructor <;> omega
    have h4 : 4 ≤ e := by omega
    have hbig : 343 < 7^e := (show 343 < 7^4 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) h4)
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h4
    rw [Nat.add_comm] at hn
    subst e
    exact ⟨102*7^n,L.good_7_4 hlo,by omega,by omega⟩
  · have hbig : 343 < p^e := (show 343 < 11^3 by decide).trans_le
      ((Nat.pow_le_pow_left hlarge _).trans (Nat.pow_le_pow_right (by omega) he))
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le he
    rw [Nat.add_comm] at hn
    subst e
    exact ⟨((p+1)/2)^2 * p^n,L.large hlarge hlo,by omega,by omega⟩

end PaleyShift.Boundary

end

/-! The last row budget at the clique endpoint. Here q ≥ 81, q ≠ 125. In the
exceptional case 343, equality in the coarse budget is allowed only because
the determinant has the strict saving proved separately. -/

namespace PaleyShift.Boundary

open PaleyNeighbors

variable {p e t N H₀ c : ℕ}

structure Rate (p e t N H₀ c : ℕ) : Prop where
  pos : 1 ≤ c
  total : H₀ + c*t ≤ N
  room : c*t < N
  tight : H₀ + c*t = N → p = 7 ∧ e = 3 ∧ t = 4 ∧ c = 40
  line : ∀ m, Cap (p^e) m → m ≤ c+1
  low : (p^(e-1)+1)/2 ≤ c
  mixed : t*t+p*p+t < N
  kernel : ∀ u v k H : ℕ, k ≤ 1 → 0 < v → v ≤ t-k →
    H ≤ H₀ + (bound p (e-1)+1)*k → H < p^(e-1) →
    u*N ≤ N+p*H*v+(3*v+p*(t-1)+(t-1))*u → CurveSizes p e t c u v

lemma Rate.of_charge (C : Charge p e t N H₀ c) : Rate p e t N H₀ c :=
  ⟨C.pos, C.total.le, (Nat.le_add_left _ _).trans_lt C.total, fun h =>
    (C.total.ne h).elim, C.line, C.low, C.mixed, C.kernel⟩

lemma rate343 (hN : 174 ≤ N) (hH : H₀ ≤ 14) : Rate 7 3 4 N H₀ 40 := by
  refine ⟨by decide,by omega,by omega,fun _ => ⟨rfl,rfl,rfl,rfl⟩,fun _ h => h.at343 rfl,by decide,by omega,?_⟩
  intro u v k H hk hv hv' hH' _ h
  right
  left
  norm_num [bound,budget] at hH' h
  have hc : (u-1)*174 ≤ 7*H*v+(3*v+21+3)*u := by
    apply (Nat.mul_le_mul_left _ hN).trans
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  have hv4 : v ≤ 4 := by omega
  refine ⟨?_,hv4,rfl,rfl⟩
  interval_cases v <;> omega

lemma pay81 (hN : 42 ≤ N) (hH : H₀ ≤ 1) : Charge 3 4 2 N H₀ 19 := by
  refine ⟨by decide,by omega,fun _ h => h.at81 rfl,by decide,by omega,?_⟩
  intro u v k H hk hv hv' hH' _ h
  right
  right
  norm_num [bound,budget] at hH' h
  have hc : (u-1)*42 ≤ 3*H*v+(3*v+3+1)*u := by
    apply (Nat.mul_le_mul_left _ hN).trans
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  have : v ≤ 2 := by omega
  interval_cases v
  · have : u ≤ 4 := by omega
    constructor
    · nlinarith
    · omega
  · have : u ≤ 1 := by omega
    constructor
    · nlinarith
    · omega

theorem choose_rate (hp : 3 ≤ p) (hp' : p.Prime) (he : 3 ≤ e)
    (ht : 2*t=p+1) (hq : 81 ≤ p^e) (h125 : p^e ≠ 125)
    (hN : 2*N=p^e+p^e % 4+2)
    (hH : 3*H₀ ≤ p^(e-1))
    (hH81 : p^e=81 → H₀≤1) (hH343 : p^e=343 → H₀≤14) :
    ∃ c, Rate p e t N H₀ c := by
  by_cases h81 : p^e = 81
  · obtain ⟨rfl,rfl⟩ := prime_exponent hp' (by omega) (show Nat.Prime 3 by decide)
      (show p^e=3^4 from h81)
    rw [show t=2 by omega]
    exact ⟨_,Rate.of_charge (pay81 (by omega) (hH81 h81))⟩
  by_cases h343 : p^e = 343
  · obtain ⟨rfl,rfl⟩ := prime_exponent hp' (by omega) (show Nat.Prime 7 by decide)
      (show p^e=7^3 from h343)
    rw [show t=4 by omega]
    norm_num at hN
    exact ⟨_,rate343 (by omega) (hH343 h343)⟩
  exact ⟨_, Rate.of_charge (ordinary (scale_of_power hp hp' ht he hq h81 h125 h343)
    hp he ht (by omega) (power_large hp hp' he hq h81 h125) hH)⟩

end PaleyShift.Boundary

/-! An endpoint variant of the determinant bound. A strict saving on every
mixed component suffices even when the nominal cost equals the number of
marks. The saving is charged only once and never to vertical fibers. -/

noncomputable section

namespace PaleyShift.Boundary

open Polynomial Polynomial.Bivariate Finset PaleyRows PaleyClass.Pencil

section

variable {K ι : Type*} [Field K]

lemma card_discount {S : Finset ι} {x y : ι → K} {A : K[X][Y]} {L : ℕ} (hL : 1 ≤ L)
    (hne : A ≠ 0)
    (hcomp : ∀ F : K[X][Y], Irreducible F → F ∣ A →
      (rowZeros S x y F).card + min 1 F.natDegree ≤ xdeg F + L * F.natDegree) :
    (rowZeros S x y A).card + min 1 A.natDegree ≤ xdeg A + L * A.natDegree := by
  classical
  induction A using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hne rfl).elim
  | unit U hu =>
    have he : rowZeros S x y U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (hu.map (evalEvalRingHom (x i) (y i))).ne_zero (mem_rowZeros.mp hi).2
    rw [he, card_empty]
    have := Nat.le_mul_of_pos_left U.natDegree hL
    omega
  | mul A F ha hf ih =>
    have hs : rowZeros S x y (F * A) ⊆ rowZeros S x y F ∪ rowZeros S x y A := by
      intro i hi
      obtain ⟨hiS, hi⟩ := mem_rowZeros.mp hi
      rw [evalEval_mul, mul_eq_zero] at hi
      exact mem_union.mpr (hi.imp (fun h => mem_rowZeros.mpr ⟨hiS,h⟩)
        (fun h => mem_rowZeros.mpr ⟨hiS,h⟩))
    have h1 := hcomp F hf (dvd_mul_right F A)
    have h2 := ih ha (fun G hg hd => hcomp G hg (dvd_mul_of_dvd_right hd _))
    have h := (card_le_card hs).trans (card_union_le _ _)
    rw [xdeg_mul hf.ne_zero ha, natDegree_mul hf.ne_zero ha, Nat.mul_add]
    omega

variable {I : Type*} [Fintype ι] [DecidableEq K]
    {t H c : ℕ} {x y : ι → K}

lemma factor_discount [Fintype I] (hc : 1 < c)
    (hx : Function.Injective x) (hy : Function.Injective y)
    {A B : I → Fin t → K[X]} {e : I → ℕ}
    (hsum : ∑ i, e i ≤ H) (hAdeg : ∀ i j, (A i j).natDegree ≤ e i)
    (hBdeg : ∀ i j, (B i j).natDegree ≤ e i)
    {d : ℕ}
    (hfactor : ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      F.natDegree ≤ d → shortKernel A B H F →
      (univ.filter (fun i => F.evalEval (x i) (y i) = 0)).card < xdeg F + c * F.natDegree)
    {G : K[X][Y]} (hG : G ≠ 0) (hgy : G.natDegree ≤ d)
    (hm : ∀ u : Fin t → I, G ∣ ((pencil A B).submatrix u id).det) :
    (PaleyRows.rowZeros univ x y G).card + min 1 G.natDegree ≤ xdeg G + c * G.natDegree := by
  apply card_discount (by omega) hG
  intro F hF hd
  by_cases hv : F.natDegree = 0
  · have h := PaleyRows.card_rowZeros_x (y := y) (S := univ) hx.injOn hF.ne_zero hv
    rw [hv, mul_zero]
    omega
  by_cases hu : xdeg F = 0
  · have h := PaleyRows.card_rowZeros_y (x := x) (S := univ) hy.injOn hF.ne_zero hu
    have hh := Nat.mul_lt_mul_of_pos_right hc (Nat.pos_of_ne_zero hv)
    rw [one_mul] at hh
    omega
  have hs := shortKernel_of_minors hsum hAdeg hBdeg (mt isUnit_iff_dvd_one.mpr hF.not_isUnit)
    (fun u => dvd_trans hd (hm u))
  have he := hfactor F hF (Nat.pos_of_ne_zero hu) (Nat.pos_of_ne_zero hv)
    ((natDegree_le_of_dvd hd hG).trans hgy) hs
  have he' : PaleyRows.rowZeros univ x y F =
      (univ.filter (fun i => F.evalEval (x i) (y i) = 0)) := by
    ext
    rw [PaleyRows.mem_rowZeros, mem_filter]
  rw [he']
  omega

end

theorem strict_pencil {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι]
    {x y : ι → K} {t H c : ℕ}
    (hc : 1 < c) (ht : 0 < t) (hx : Function.Injective x) (hy : Function.Injective y)
    {A B : Fin t → Fin t → K[X]} {e : Fin t → ℕ}
    (hsum : ∑ i, e i ≤ H) (hAdeg : ∀ i j, (A i j).natDegree ≤ e i)
    (hBdeg : ∀ i j, (B i j).natDegree ≤ e i)
    (hA : LinearIndependent K[X] (fun j i => A i j))
    (_hAB : LinearIndependent K[X] (fun i => (A i, B i)))
    (hmarks : ∀ z, ∃ w : Fin t → K, w ≠ 0 ∧ ∀ i, ∑ j,
        ((B i j).eval (x z) - y z * (A i j).eval (x z)) * w j = 0)
    (hfactor : ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      F.natDegree ≤ t → shortKernel A B H F →
      (univ.filter (fun i => F.evalEval (x i) (y i) = 0)).card < xdeg F + c * F.natDegree) :
    Fintype.card ι < H + c*t := by
  obtain ⟨u, hu⟩ := pencil_minor hAdeg hBdeg hA
  have hn : (pencil A B).det ≠ 0 := by
    intro h
    exact hu (zero_dvd_iff.mp (h ▸ permRows (pencil A B) u))
  have hx' : xdeg (pencil A B).det ≤ H := (det_xdeg _ e (pencil_x hAdeg hBdeg)).trans hsum
  have hy' : (pencil A B).det.natDegree ≤ t := minor_y A B id id
  have hcard := factor_discount hc hx hy hsum hAdeg hBdeg hfactor hn hy' (permRows (pencil A B))
  have hall : PaleyRows.rowZeros univ x y (pencil A B).det = univ := by
    apply eq_univ_of_forall
    intro z
    exact PaleyRows.mem_rowZeros.mpr ⟨mem_univ _, minor_mark (hmarks z) id⟩
  rw [hall, card_univ] at hcard
  by_cases hv : (pencil A B).det.natDegree = 0
  · rw [hv,mul_zero] at hcard
    have := Nat.mul_pos (Nat.zero_lt_of_lt hc) ht
    omega
  have := Nat.mul_le_mul_left c hy'
  omega

end PaleyShift.Boundary

end

/-! A tight-case intersection estimate. For the cubic of characteristic
seven we only need to test the integer thresholds 41v, including equality. -/

noncomputable section
namespace PaleyShift.Boundary

open Polynomial Polynomial.Bivariate Finset PaleyCurve.Signed PaleyRows

section

variable {K : Type*} [Field K]
  {ι : Type*} {p m d u v : ℕ} [CharP K p] [Fact p.Prime]
  {x ε : ι → K} {s : Finset ι}

theorem curve_limit {L : ℕ} [IsAlgClosed K] {F : K[X][Y]}
    (hF : Irreducible F) (hFx : xdeg F = u) (hFy : F.natDegree = v)
    (hv : 0 < v) (hvp : v < p) (hvq : v < p^m)
    (hx : Function.Injective x) (hperiod : ∀ i, x i ^ (p^(m+m)) = x i)
    (hd : 2*d = p^m+1) (hε : ∀ i, ε i * ε i = 1)
    (hxy : ∀ i j, (x i-x j)^d = ε i * ε j * (x i^(p^m) - x j^(p^m))^d)
    (hmark : ∀ i ∈ s, F.evalEval (x i) (x i ^ (p^m)) = 0)
    (hnon : u^2+v^2 ≤ L)
    (hline : u = 1 → v = 1 → s.card ≤ L)
    (hwidth : ∀ M : ℕ, u = v → 2 ≤ v → L < M → Width v M ((p^m-1)/2)) :
    s.card ≤ L := by
  by_contra! hmany
  have huv := equal_degree hF hFx hFy hv hx hperiod hmark (hnon.trans_lt hmany)
  have hv' : 2 ≤ v := by
    by_contra! ho
    exact hmany.not_ge (hline (by omega) (by omega))
  obtain ⟨k,l,hcount,hdense⟩ := hwidth _ huv hv' hmany
  let z : s → K := fun i => x i
  let y : s → K := fun i => z i ^ (p^m)
  let σ : s → K := fun i => ε i
  have hz : Function.Injective z := fun _ _ h => Subtype.ext (hx h)
  have hC (i : s) : F.evalEval (z i) (y i) = 0 := hmark i i.property
  have hs (i : s) : σ i ^ 2 = 1 := (pow_two (σ i)).trans (hε i)
  have hy (i : s) : y i ^ (p^m) = z i := by
    dsimp only [z,y]
    rw [← pow_mul, ← pow_add, hperiod]
  have hh : 2*((p^m-1)/2)+1 = p^m := by omega
  rw [← Fintype.card_coe] at hcount hdense
  have hf := hFx.trans huv
  have hrig := PaleyClass.rigidQ (p := p) (m := m) (x := z) (y := y) (u := z) (v := y)
    (δ := σ) (ε := σ) hF hF hf hFy hf hFy hv hv hvq hvq hvp hz hz hC hC rfl hh
    (fun _ => rfl) (fun _ => rfl) hy hs (fun i j => signs hd hperiod hε hxy i j)
    hcount hdense
  have := hrig.2.2
  omega

theorem strict_curve [IsAlgClosed K] {F : K[X][Y]} (hq : p^m = 343)
    (hF : Irreducible F) (hFx : PaleyRows.xdeg F = u) (hFy : F.natDegree = v)
    (hu : 0 < u) (hv : 0 < v) (hvu : u ≤ 3*v) (hv4 : v ≤ 4) (hvp : v < p)
    (hx : Function.Injective x) (hperiod : ∀ i, x i ^ (p^(m+m)) = x i)
    (hd : 2*d = p^m+1) (hε : ∀ i, ε i * ε i = 1)
    (hxy : ∀ i j, (x i-x j)^d = ε i * ε j * (x i^(p^m) - x j^(p^m))^d)
    (hmark : ∀ i ∈ s, F.evalEval (x i) (x i ^ (p^m)) = 0)
    (hline : u = 1 → v = 1 → s.card ≤ 40) :
    s.card < u+40*v := by
  suffices h : s.card ≤ u+40*v-1 by omega
  refine curve_limit hF hFx hFy hv hvp (by omega) hx hperiod hd hε hxy hmark ?_ ?_ ?_
  · have hm : u^2+v^2 ≤ 40*v := by
      nlinarith only [Nat.pow_le_pow_left hvu 2, Nat.mul_le_mul_left v hv4]
    omega
  · intro he hf
    have := hline he hf
    omega
  · intro M he h2 hlarge
    rw [hq]
    interval_cases v
    · exact width343_two (by omega)
    · exact width343_three (by omega)
    · exact width343_four (by omega)

end

lemma kernel343 {u v k H N H₀ : ℕ} (hN : 174 ≤ N) (hH : H₀ ≤ 14)
    (hk : k ≤ 1) (hv : 0 < v) (hv' : v ≤ 4-k)
    (hH' : H ≤ H₀+(bound 7 (3-1) + 1)*k)
    (h : u*N ≤ N+7*H*v+(3*v+7*(4-1)+(4-1))*u) : u ≤ 3*v := by
  norm_num [bound,budget] at hH' h
  have hc : (u-1)*174 ≤ 7*H*v+(3*v+21+3)*u := by
    apply (Nat.mul_le_mul_left _ hN).trans
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  have hv4 : v ≤ 4 := by omega
  interval_cases v <;> omega

end PaleyShift.Boundary

end

/-! Signed point sets at the endpoint for odd prime powers of exponent at
least three. The cap on 343 is the sharpened second moment. -/

noncomputable section

namespace PaleyShift.Boundary

open Polynomial Polynomial.Bivariate PaleyRows PaleyDigits PaleyNeighbors
  PaleyMixed PaleyClass.Pencil Finset

variable {K ι : Type*} [Field K] [Fintype ι]
    {p e d t H₀ H k c : ℕ} {x ε : ι → K}

structure EndData (p e d : ℕ) (x ε : ι → K) : Prop where
  hp : 3 ≤ p
  he : 3 ≤ e
  hq : 81 ≤ p^e
  cube : p^e ≠ 125
  hd : 2*d=p^e+1
  exactSize : 2*Fintype.card ι = p^e+p^e % 4+2
  hx : Function.Injective x
  fixed : ∀ i, x i^(p^(e+e)) = x i
  signs : ∀ i, ε i*ε i=1
  identity : ∀ i j, (x i-x j)^d = ε i*ε j*(x i^(p^e)-x j^(p^e))^d
  lines : ∀ T : Finset ι, HasMobius (fun i : T => x i.val) (p^e) → Cap (p^e) T.card
  sharp : p^e = 343 → ∀ T : Finset ι, HasMobius (fun i : T => x i.val) (p^e) → T.card ≤ 40

namespace EndData

variable (S : EndData p e d x ε)

include S

lemma lower : p^e+2 ≤ 2*Fintype.card ι := by
  have := S.exactSize
  omega

lemma upper : 2*Fintype.card ι ≤ p^e+7 := by
  have := S.exactSize
  omega

lemma size : d < Fintype.card ι := by
  have := S.lower
  have := S.hd
  omega

lemma width : Fintype.card ι ≤ (p+1)/2 * p^(e-1) := by
  have he := S.he
  have hp := S.hp
  have hd := S.hd
  have hi := S.upper
  have hq : p*p ≤ p^(e-1) := by
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hq' : p * p^(e-1) = p^e := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have ht : 2*((p+1)/2) = p+1 := by
    by_contra hh
    have h : 2*(p/2)=p := by omega
    have h' : p^e = 2*(p/2*p^(e-1)) := by rw [← Nat.mul_assoc,h,hq']
    omega
  nlinarith only [congrArg (· * p^(e-1)) ht, hq', hq, hi, hp]

lemma no_agreement (ht : 2*t=p+1) (T : Finset ι) (hT : Fintype.card ι ≤ T.card+t) :
    ¬ HasMobius (fun i : T => x i.val) (p^e) := by
  intro hm
  exact hT.not_gt (line_small S.hp S.he ht S.hq
    (show p^e < 2*Fintype.card ι by have := S.lower; omega) (S.lines T hm))

lemma near (_hq : 243 ≤ p^e) (T : Finset ι) (hT : Fintype.card ι ≤ T.card+30) :
    ¬ HasMobius (fun i : T => x i.val) (p^e) := by
  intro hm
  have h := (S.lines T hm).first
  have hs : 8*Nat.sqrt (p^e) ≤ p^e :=
    (Nat.mul_le_mul_right _ (Nat.le_sqrt.mpr (show 8*8 ≤ p^e by omega))).trans
      (Nat.sqrt_le _)
  have := S.lower
  omega

lemma no_global (ht : 2*t=p+1) : ¬ HasMobius x (p^e) := by
  rintro ⟨a,b,c,d,h₁,h₂,h₃⟩
  exact S.no_agreement ht univ (by simp)
    ⟨a,b,c,d,h₁,fun i => h₂ i.val,fun i => h₃ i.val⟩

variable [Fact p.Prime] [CharP K p]

omit [CharP K p] in
lemma theta : 2*((p+1)/2) = p+1 := by
  have hh := twice_half S.hp 1
  rw [pow_one] at hh
  omega

lemma hy : Function.Injective (fun i => x i^(p^e)) :=
  (iterateFrobenius_inj K p e).comp S.hx

lemma represent : ∃ A B : I p d → K[X], Representation p e d x ε A B := by
  obtain ⟨A,B,hA,hB,hl,_,ha,_,hab⟩ := exists_pairs S.hy S.size S.signs S.identity
  exact ⟨A,B,hA,hB,hl,ha,hab⟩

variable {A B : I p d → K[X]} (P : Representation p e d x ε A B)

omit [Fact p.Prime] [CharP K p] in
include P in
lemma marks : Marks (pairs (p^e) A B) x p e d :=
  marks_pairs S.hp (Nat.le_trans (by decide) S.he) S.hd S.hx S.size
    P.supA P.supB P.indep P.slope

include P in
lemma last_budget :
    ∃ H₀, GoodBound ((p+1)/2) (p^(e-1)) (Fintype.card ι)
      (dims (pairs (p^e) A B) p (e-1)) (bound p (e-1)+1) H₀ ∧
      (p^e = 81 → H₀ ≤ 1) ∧ (p^e = 343 → H₀ ≤ 14) := by
  refine height_budget (S.marks P) S.he S.hq S.cube S.exactSize S.fixed ?_ ?_ (S.no_global S.theta) S.near
  · intro j hj hje
    exact contact_stage S.hp S.hd hj hje S.hx S.size S.identity P.supA P.supB P.left P.slope
  · intro j hj hje
    exact pointed_shifts S.hp S.hd hj hje S.hx S.size S.identity P.supA P.supB P.left P.slope
      (budget p j)

lemma line_component {F : K[X][Y]} {s : Finset ι}
    (Cst : Rate p e t (Fintype.card ι) H₀ c) (hF : Irreducible F)
    (hm : ∀ i ∈ s, F.evalEval (x i) (x i^(p^e)) = 0)
    (h1 : xdeg F=1) (h2 : F.natDegree=1) :
    s.card ≤ xdeg F+c*F.natDegree := by
  rw [h1,h2,mul_one,add_comm]
  by_cases hs : 1 < s.card
  · exact Cst.line _ (S.lines s (line_mobius hF h1 h2 S.hy hs hm))
  · omega

variable [IsAlgClosed K]

lemma component {F : K[X][Y]} {s : Finset ι}
    (ht : 2*t=p+1) (Cst : Rate p e t (Fintype.card ι) H₀ c)
    (hF : Irreducible F) (hv : 0 < F.natDegree) (hv' : F.natDegree ≤ t)
    (hm : ∀ i ∈ s, F.evalEval (x i) (x i^(p^e)) = 0)
    (hnum : CurveSizes p e t c (xdeg F) F.natDegree) :
    s.card ≤ xdeg F+c*F.natDegree := by
  have hp := S.hp
  have he := S.he
  have hlt : F.natDegree < p := by omega
  have hlt' := hlt.trans_le (Nat.le_self_pow (show e≠0 by omega) p)
  refine PaleyCurve.Signed.component_bound (u := xdeg F) hF rfl rfl hv hlt hlt'
    S.hx S.fixed S.hd S.signs S.identity hm ?_ (S.line_component Cst hF hm) ?_
  · rcases hnum with ⟨hu,hc,_⟩ | ⟨hu,hv,rfl,_⟩ | ⟨h,_⟩
    · exact PaleyCurve.Signed.noninvariant_generic hu hv' hc
    · exact PaleyCurve.Signed.noninvariant343 hu hv
    · exact h
  · rcases hnum with ⟨_,hc,hs⟩ | ⟨_,hv,rfl,hq⟩ | ⟨_,h⟩
    · exact PaleyCurve.Signed.width_generic hv' hc hs S.hd
    · rw [hq]
      exact PaleyCurve.Signed.width343 hv
    · intro M heq hge
      exact (h heq).not_ge hge |>.elim

end EndData
end PaleyShift.Boundary

end

/-! Closing the signed endpoint in every characteristic at exponent at least
three, q ≥ 81 and q ≠ 125. The strict saving in the last determinant is only needed
at q = 343. -/

noncomputable section

namespace PaleyShift.Boundary

open Polynomial Polynomial.Bivariate PaleyRows PaleyDigits PaleyNeighbors
  PaleyMixed PaleyClass.Pencil Finset

variable {K ι : Type*} [Field K] [Fintype ι]
    {p e d t H₀ H k c : ℕ} {x ε : ι → K}

namespace EndData

variable (S : EndData p e d x ε) [Fact p.Prime] [CharP K p] [IsAlgClosed K]
  {A B : I p d → K[X]} (P : Representation p e d x ε A B)

include S P

lemma factor [DecidableEq K] {r : ℕ} {R : Fin r → K[X][Y]}
    (ht : 2*t=p+1) (Cst : Rate p e t (Fintype.card ι) H₀ c)
    (hspan : Submodule.span K[X] (Set.range R) = rowModule (stage (pairs (p^e) A B) p (e-1)))
    (hk : k ≤ 1) (hh : H ≤ H₀+(bound p (e-1)+1)*k) (hH : H < p^(e-1))
    (F : K[X][Y]) (hF : Irreducible F) (hu : 0 < xdeg F) (hv : 0 < F.natDegree)
    (hv' : F.natDegree ≤ t-k)
    (hker : shortKernel (fun i => (pack p t (R i)).1) (fun i => (pack p t (R i)).2) H F) :
    (univ.filter (fun i => F.evalEval (x i) (x i^(p^e)) = 0)).card ≤
      xdeg F + c*F.natDegree ∧
      (H₀+c*t=Fintype.card ι →
       (univ.filter (fun i => F.evalEval (x i) (x i^(p^e)) = 0)).card <
         xdeg F + c*F.natDegree) := by
  let s := univ.filter (fun i => F.evalEval (x i) (x i^(p^e)) = 0)
  have hmark : ∀ i ∈ s, F.evalEval (x i) (x i^(p^e)) = 0 :=
    fun _ hi => (mem_filter.mp hi).2
  have he := S.he
  have hs := S.lower
  have hq := S.hq
  have htop := S.upper
  by_cases hder : derivative (swap F) = 0
  · have hcost := last_inseparable S.hp (by omega) ht S.hd S.hx S.size (by omega) S.fixed
      S.identity P.supA P.supB P.left P.slope (Nat.le_refl ((p^(e-1)+1)/2)) Cst.mixed
      (second_size S.hp S.he ht (by omega)) (S.no_agreement ht)
      hF hu hv (by omega) hder hmark
    change s.card ≤ _ ∧ (_ → s.card < _)
    refine ⟨hcost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ Cst.low) _),?_⟩
    intro hpay
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Cst.tight hpay
    exact hcost.trans_lt (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right
      (by decide : (7^(3-1)+1)/2 < 40) hv) _)
  obtain ⟨h,hnz,hx,hy,hdv⟩ := hker
  let u := fun i => x i^(p^(e-1))
  have huinj : Function.Injective u := (iterateFrobenius_inj K p (e-1)).comp S.hx
  have hloc : xdeg F*Fintype.card ι ≤ Fintype.card ι+p*H*F.natDegree+
      (3*F.natDegree+p*(t-1)+(t-1))*xdeg F := by
    refine PaleyCurve.Fibre.kernelEstimate K ι p S.hp ht S.hx huinj hF hu hv hder
      hnz hx (fun j => Nat.le_sub_one_of_lt (hy j)) ?_
    exact last_off_center (h := h) (R := R) S.hp (by omega) ht S.hd S.hx S.size
      S.identity P.supA P.supB P.left P.slope hspan hdv
  refine ⟨S.component ht Cst hF hv (by omega) hmark
    (Cst.kernel _ _ _ _ hk hv hv' hh hH hloc),?_⟩
  intro hpay
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Cst.tight hpay
  have hN := S.exactSize
  norm_num at hN
  have h0 : H₀ ≤ 14 := by omega
  have hu' := kernel343 (by omega : 174 ≤ Fintype.card ι) h0 hk hv hv' hh hloc
  apply strict_curve (p := 7) (m := 3) (by decide : 7^3 = 343) hF rfl rfl hu hv hu' (by omega) (by omega)
    S.hx S.fixed S.hd S.signs S.identity hmark
  intro h1 h2
  by_cases hc : 1 < s.card
  · exact S.sharp rfl s (line_mobius hF h1 h2 S.hy hc hmark)
  · omega

lemma contradiction
    (G : GoodBound ((p+1)/2) (p^(e-1)) (Fintype.card ι)
      (dims (pairs (p^e) A B) p (e-1)) (bound p (e-1)+1) H₀)
    (Cst : Rate p e ((p+1)/2) (Fintype.card ι) H₀ c) : False := by
  classical
  have M := S.marks P
  have hw := S.width
  have hθ := S.theta
  have ht : 0 < (p+1)/2 := by have := G.theta; omega
  obtain ⟨hr,hr'⟩ := M.rank_range hw G
  rcases hr.eq_or_lt with h|h
  · obtain ⟨R,hspan,hh,L⟩ := M.last_rows hw G h.symm
    have h0 := G.zero_height hh
    have hstrict : (∑ i, xdeg (R i)) < p^(e-1) :=
      h0.trans_lt ((Nat.le_add_right _ _).trans_lt G.strict)
    have hf := S.factor P (k := 0) hθ Cst hspan (by decide) (by simpa using h0) hstrict
    rcases Cst.total.eq_or_lt with hpay|hpay
    · have hcost : 1 < c := by have := Cst.tight hpay; omega
      have hcard := strict_pencil hcost ht S.hx S.hy L.total L.left L.right
        L.columns L.rows L.marked (fun F hF hu hv hdeg hker =>
          (hf F hF hu hv (by simpa using hdeg) hker).2 hpay)
      exact hcard.not_ge ((Nat.add_le_add_right h0 _).trans_eq hpay)
    · have hcard := PaleyClass.pencil₀ Cst.pos ht S.hx S.hy L.total L.left L.right
        L.columns L.rows L.marked (fun F hF hu hv hdeg hker =>
          (hf F hF hu hv (by simpa using hdeg) hker).1)
      exact hpay.not_ge (hcard.trans (Nat.add_le_add_right h0 _))
  · have hr1 := Nat.le_antisymm hr' h
    obtain ⟨R,hspan,hh,L⟩ := M.last_rows hw G hr1
    obtain ⟨hsmall,hstrict⟩ := G.one_height hh
    have h1 : (∑ i, xdeg (R i)) ≤ H₀+(bound p (e-1)+1)*1 := by
      have := G.count
      rw [Nat.mul_add,Nat.mul_one] at hh
      omega
    have hcard := PaleyClass.pencil₁ Cst.pos ht S.hx S.hy L.total L.left L.right
      L.columns L.rows L.marked
      (fun F hF hu hv hdeg hker =>
        (S.factor P (k := 1) hθ Cst hspan le_rfl h1 hstrict F hF hu hv hdeg hker).1)
    exact (max_lt hsmall Cst.room).not_ge hcard

end EndData

theorem higher [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (hp : 3 ≤ p) (he : 3 ≤ e) (hq : 81 ≤ p^e) (h125 : p^e ≠ 125)
    (hd : 2*d=p^e+1) (hN : 2*Fintype.card ι = p^e+p^e % 4+2)
    (hx : Function.Injective x)
    (hfix : ∀ i, x i^(p^(e+e)) = x i)
    (hε : ∀ i, ε i*ε i=1)
    (hxy : ∀ i j, (x i-x j)^d = ε i*ε j*(x i^(p^e)-x j^(p^e))^d)
    (hcap : ∀ T : Finset ι, HasMobius (fun i : T => x i.val) (p^e) → Cap (p^e) T.card)
    (h343 : p^e = 343 → ∀ T : Finset ι, HasMobius (fun i : T => x i.val) (p^e) → T.card ≤ 40) :
    False := by
  have S : EndData p e d x ε := ⟨hp,he,hq,h125,hd,hN,hx,hfix,hε,hxy,hcap,h343⟩
  obtain ⟨A,B,P⟩ := S.represent
  obtain ⟨H₀,G,hh81,hh⟩ := S.last_budget P
  obtain ⟨c,Cst⟩ := choose_rate hp (Fact.out : p.Prime) he S.theta hq h125 hN G.small hh81 hh
  exact S.contradiction P G Cst

end PaleyShift.Boundary

end
