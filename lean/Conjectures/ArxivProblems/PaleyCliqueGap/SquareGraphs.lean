import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.SquareRank
import Conjectures.ArxivProblems.PaleyCliqueGap.ComponentRates

/-! Clearing the denominator on an irreducible component linear in X. -/

noncomputable section
namespace PaleySquare

open Polynomial Polynomial.Bivariate Finset PaleyRows Module

variable {K : Type*} [Field K] {F P : K[X][Y]} {b : ℕ}

def den (F : K[X][Y]) := (swap F).coeff 1
def num (F : K[X][Y]) := -(swap F).coeff 0

def rho (F : K[X][Y]) (b : ℕ) : K[X][Y] →ₗ[K] K[X] where
  toFun P := ∑ i ∈ range (b+1),
    (swap P).coeff i * (num F)^i * (den F)^(b-i)
  map_add' P Q := by simp only [map_add,coeff_add,add_mul,sum_add_distrib]
  map_smul' c P := by
    simp only [map_smul,AddMonoidAlgebra.coeff_smul_apply,smul_mul_assoc,
      Finset.smul_sum,RingHom.id_apply]

lemma rho_Y (F : K[X][Y]) (b j : ℕ) (P : K[X][Y]) :
    rho F b (Y^j * P) = X^j * rho F b P := by
  change (∑ i ∈ range (b+1),
      (swap (Y^j * P)).coeff i * (num F)^i * (den F)^(b-i)) =
    X^j * ∑ i ∈ range (b+1), (swap P).coeff i * (num F)^i * (den F)^(b-i)
  rw [map_mul,map_pow,swap_Y,← map_pow C,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [coeff_C_mul,mul_assoc]

lemma coeff_swap_bound (P : K[X][Y]) (i : ℕ) :
    ((swap P).coeff i).natDegree ≤ P.natDegree := by
  apply (xdeg_le_iff (P := swap P)).mp _ i
  rw [xdeg,swap_swap_apply]

lemma rho_degree (F : K[X][Y]) (b : ℕ) (P : K[X][Y]) :
    (rho F b P).natDegree ≤ P.natDegree + b * F.natDegree := by
  change (∑ i ∈ range (b+1),
    (swap P).coeff i * (num F)^i * (den F)^(b-i)).natDegree ≤ _
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
  rw [natDegree_pow,natDegree_pow, num,den,natDegree_neg,Nat.add_assoc]
  refine Nat.add_le_add (coeff_swap_bound P i) ?_
  refine (Nat.add_le_add (Nat.mul_le_mul_left i (coeff_swap_bound F 0))
    (Nat.mul_le_mul_left (b-i) (coeff_swap_bound F 1))).trans ?_
  rw [← Nat.add_mul,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma expand_X (hP : xdeg P ≤ b) :
    P = ∑ i ∈ range (b+1), ((swap P).coeff i).map C * (C X)^i := by
  have h := congrArg (fun Q : K[X][Y] => swap Q)
    ((swap P).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hP))
  simpa only [swap_swap_apply,map_sum,map_mul,map_pow,swap_C,swap_Y] using h

lemma graph_form (hF : xdeg F = 1) :
    F = (den F).map C * C X - (num F).map C := by
  have h := expand_X hF.le
  rw [sum_range_succ,sum_range_one,pow_zero,mul_one,pow_one,add_comm] at h
  rw [den,num,Polynomial.map_neg,sub_neg_eq_add]
  exact h

lemma rho_congr (hF : xdeg F = 1) (hP : xdeg P ≤ b) :
    F ∣ (den F).map C ^ b * P - (rho F b P).map C := by
  let f := (den F).map C
  let g := (num F).map C
  have hP' := expand_X hP
  change F ∣ f ^ b * P - (∑ i ∈ range (b+1),
    (swap P).coeff i * (num F)^i * (den F)^(b-i)).map C
  conv_rhs => lhs; rhs; rw [hP']
  rw [mul_sum,Polynomial.map_sum,← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  have hle := Nat.le_of_lt_succ (mem_range.mp hi)
  have h : F ∣ (f * C X)^i - g^i := by
    conv_lhs => rw [graph_form hF]
    exact sub_dvd_pow_sub_pow _ _ _
  rw [Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow]
  let A := ((swap P).coeff i).map C
  change F ∣ f^b * (A * C X ^ i) - A * g^i * f^(b-i)
  have he : f^b * (A * C X ^ i) - A * g^i * f^(b-i) =
      ((f * C X)^i - g^i) * (A * f^(b-i)) := by
    rw [sub_mul,mul_pow]
    have ha : f^b = f^i * f^(b-i) := by rw [← pow_add,Nat.add_sub_of_le hle]
    conv_lhs => lhs; lhs; rw [ha]
    ring
  rw [he]
  exact dvd_mul_of_dvd_left h _

lemma no_pure_multiple (hF : xdeg F = 1) {Q : K[X]} (hd : F ∣ Q.map C) :
    Q = 0 := by
  by_contra hQ
  have hne : Q.map (C : K →+* K[X]) ≠ 0 :=
    fun h => hQ (Polynomial.map_injective _ C_injective (h.trans (by simp)))
  have h := xdeg_dvd hd hne
  rw [hF,xdeg,swap_map_C,natDegree_C] at h
  omega

lemma rho_eq_zero_iff (hirr : Irreducible F) (hF : xdeg F = 1)
    (hP : xdeg P ≤ b) : rho F b P = 0 ↔ F ∣ P := by
  have h := rho_congr hF hP
  constructor
  · intro he
    rw [he,Polynomial.map_zero,sub_zero] at h
    apply (hirr.prime.dvd_or_dvd h).resolve_left
    intro hf
    have hz := no_pure_multiple hF (hirr.prime.dvd_of_dvd_pow hf)
    have he' := leadingCoeff_ne_zero.mpr
      (show swap F ≠ 0 from fun h => hirr.ne_zero (swap.injective (h.trans (map_zero _).symm)))
    rw [leadingCoeff,show (swap F).natDegree = 1 from hF] at he'
    exact he' hz
  · intro hd
    apply no_pure_multiple hF
    simpa only [sub_sub_cancel] using dvd_sub (dvd_mul_of_dvd_right hd ((den F).map C ^ b)) h

lemma rho_at {z t : K} (hF : xdeg F = 1) (hP : xdeg P ≤ b)
    (hf : F.evalEval z t = 0) (hp : P.evalEval z t = 0) :
    (rho F b P).eval t = 0 := by
  have h := evalEval_dvd z t (rho_congr hF hP)
  rwa [hf,zero_dvd_iff,evalEval_sub,evalEval_mul,hp,mul_zero,zero_sub,
    neg_eq_zero,evalEval_map_C] at h

end PaleySquare

/-! Excluding a small linear graph containing many marks. -/

noncomputable section
namespace PaleySquare

open Polynomial Polynomial.Bivariate Finset PaleyRows Module

variable {K ι : Type*} [Field K] {V : Submodule K K[X][Y]}
  {p a : ℕ} {F P : K[X][Y]} {x : ι → K}

def clearData (V : Submodule K K[X][Y]) (p a : ℕ) (F : K[X][Y]) :
    V →ₗ[K] ((Fin (a*F.natDegree-a+1) ⊕
      (Fin (a-F.natDegree) × Fin (a+1))) → K) where
  toFun P := Sum.elim
    (fun i => (rho F a (piece p a P)).coeff i.val)
    (fun i => ((piece p a P).coeff (F.natDegree+i.1.val)).coeff i.2.val)
  map_add' P Q := by funext i; cases i <;> simp
  map_smul' c P := by funext i; cases i <;> simp

lemma reduced_degree (ha : 0 < a) (hp : 2*a = p+1)
    (hirr : Irreducible F) (hF : xdeg F = 1)
    (hdeg : xdeg P ≤ a) (hb : Band p a P) (hd : F ∣ P) :
    (rho F a (piece p a P)).natDegree ≤ a*F.natDegree-a := by
  by_cases h0 : rho F a (piece p a P) = 0
  · rw [h0,natDegree_zero]
    exact Nat.zero_le _
  have h := (rho_eq_zero_iff hirr hF hdeg).mpr hd
  rw [hb.split (by omega),map_add,rho_Y] at h
  have he := eq_neg_of_add_eq_zero_left h
  have he' := congrArg Polynomial.natDegree he
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h0,natDegree_X_pow,natDegree_neg] at he'
  have hB := rho_degree F a (piece 0 a P)
  have := piece_degree 0 ha P
  omega

lemma clearData_determines (ha : 0 < a) (hp : 2*a = p+1)
    (hirr : Irreducible F) (hF : xdeg F = 1)
    (hdeg : xdeg P ≤ a) (hb : Band p a P) (hd : F ∣ P)
    (hP : P ∈ V) (hz : clearData V p a F ⟨P,hP⟩ = 0) :
    piece p a P = 0 := by
  let A := piece p a P
  have hA : xdeg A ≤ a := (piece_xdeg _ _ P).trans hdeg
  have hr : rho F a A = 0 := by
    ext i
    rw [coeff_zero]
    by_cases hi : i < a*F.natDegree-a+1
    · exact congrFun hz (.inl ⟨i,hi⟩)
    exact coeff_eq_zero_of_natDegree_lt
      ((reduced_degree ha hp hirr hF hdeg hb hd).trans_lt (by omega))
  have hdiv := (rho_eq_zero_iff hirr hF hA).mp hr
  change A = 0
  by_contra hne
  have hlo := natDegree_le_of_dvd hdiv hne
  have hhi : A.natDegree < a := piece_degree p ha P
  apply leadingCoeff_ne_zero.mpr hne
  rw [leadingCoeff]
  ext k
  rw [coeff_zero]
  by_cases hk : k < a+1
  · have he := congrFun hz (.inr (⟨A.natDegree-F.natDegree,by omega⟩,⟨k,hk⟩))
    change (A.coeff (F.natDegree+(A.natDegree-F.natDegree))).coeff k = 0 at he
    rwa [Nat.add_sub_of_le hlo] at he
  exact coeff_eq_zero_of_natDegree_lt ((xdeg_le_iff.mp hA _).trans_lt (by omega))

variable [Fintype ι]

theorem not_small_common (ha : 6 ≤ a) (hp : 2*a=p+1)
    (hN : p*(a-1)+a+2 = Fintype.card ι) (hx : Function.Injective x)
    (hD : a*a ≤ finrank K V) (hdeg : ∀ P ∈ V, xdeg P ≤ a)
    (hb : ∀ P ∈ V, Band p a P)
    (hv : ∀ P ∈ V, ∀ i, P.evalEval (x i) (x i ^ p) = 0)
    (hirr : Irreducible F) (hF : xdeg F = 1) (hu : 1 < F.natDegree)
    (hle : F.natDegree ≤ a) (hd : ∀ P ∈ V, F ∣ P) :
    False := by
  have ha0 : 0 < a := by omega
  have hinj : Function.Injective (clearData V p a F) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨P,hP⟩ hz
    have hA := clearData_determines ha0 hp hirr hF (hdeg _ hP) (hb _ hP) (hd _ hP) hP hz
    have he := (hb _ hP).split (by omega)
    rw [hA,mul_zero,zero_add] at he
    apply Subtype.ext
    change P = 0
    have ht : P.natDegree < a := (congrArg Polynomial.natDegree he).trans_lt (piece_degree _ ha0 _)
    have hmul := Nat.mul_le_mul_left p (Nat.le_sub_one_of_lt ht)
    have := hdeg P hP
    exact vanish_small hx (by omega : xdeg P < p) (by omega) (hv _ hP)
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin] at h
  have hmul := congrArg (fun n => n*(a+1)) (Nat.sub_add_cancel hle)
  rw [Nat.add_mul,Nat.mul_add F.natDegree,Nat.mul_add a,Nat.mul_one,Nat.mul_one,
    Nat.mul_comm F.natDegree] at hmul
  have := Nat.le_mul_of_pos_right a (show 0 < F.natDegree by omega)
  omega

theorem large_factor (ha : 6 ≤ a) (hp : 2*a=p+1)
    (hN : p*(a-1)+a+2 = Fintype.card ι) (hx : Function.Injective x)
    (hD : a*a ≤ finrank K V) (hdeg : ∀ P ∈ V, xdeg P ≤ a)
    (hb : ∀ P ∈ V, Band p a P)
    (hv : ∀ P ∈ V, ∀ i, P.evalEval (x i) (x i ^ p) = 0)
    (hirr : Irreducible F) (hF : xdeg F = 1)
    (hM : Fintype.card ι + F.natDegree ≤
      (rowZeros univ x (fun i => x i ^ p) F).card + (p+a-1)) :
    a < F.natDegree := by
  classical
  let S := rowZeros univ x (fun i => x i ^ p) F
  change Fintype.card ι + F.natDegree ≤ S.card + (p+a-1) at hM
  have hN' : Fintype.card ι + 2*a = 2*a*a+3 := by
    have he : p*(a-1) + p = p*a := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    have ht := congrArg (· * a) hp
    rw [Nat.add_mul,Nat.one_mul] at ht
    omega
  have hM' : Fintype.card ι + F.natDegree + 1 ≤ S.card + p + a := by omega
  have hu : 1 < F.natDegree := by
    by_contra! h
    apply hirr.ne_zero
    refine vanish_small (hx.comp (f := fun i : S => i.val) Subtype.val_injective)
      (show xdeg F < p by omega) ?_ (fun i => (mem_rowZeros.mp i.property).2)
    rw [Fintype.card_coe,hF]
    have hm := Nat.mul_le_mul_left p h
    have hm' := Nat.mul_le_mul_right a ha
    rw [Nat.mul_one] at hm
    rw [Nat.mul_assoc] at hN'
    omega
  by_contra! hle
  refine not_small_common ha hp hN hx hD hdeg hb hv hirr hF hu hle ?_
  intro P hP
  refine PaleyCurve.divides_of_many (s := S) (x := x) (y := fun i => x i^p) hirr
    (by omega) hx.injOn (fun _ hi => (mem_rowZeros.mp hi).2) (fun i _ => hv _ hP i) ?_
  change F.natDegree * xdeg P + P.natDegree * xdeg F < S.card
  rw [hF,mul_one]
  have hy := (hb _ hP).degree
  have hm := Nat.mul_le_mul_left F.natDegree (hdeg _ hP)
  have hm' := Nat.mul_le_mul_right (a-1) hle
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_one] at hm'
  have hna : 7*a < a*a + 7 := by
    by_cases he : a = 6
    · subst a
      decide
    have ht := Nat.mul_le_mul_right a (show 7 ≤ a by omega)
    omega
  have := Nat.le_mul_of_pos_right F.natDegree (show 0 < a by omega)
  rw [Nat.mul_assoc] at hN'
  omega

end PaleySquare

/-! Spaces of linear multiples and the cost of missed marks. -/

noncomputable section
namespace PaleySquare

open Polynomial Polynomial.Bivariate Finset PaleyRows Module

variable {K ι κ : Type*} [Field K] {V : Submodule K K[X]}
  {p a n : ℕ} {F : K[X][Y]} {b : κ → K[X][Y]} {x y : ι → K}

lemma divisor_rank (s : Finset κ) (hs : s.Nonempty)
    (hli : LinearIndependent K[X] b) (hd : ∀ i ∈ s, (b i).natDegree < n)
    (hf : F ≠ 0) (hdiv : ∀ i ∈ s, F ∣ b i) :
    F.natDegree + s.card ≤ n := by
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have hpos := card_pos.mpr hs
  let g : Fin s.card → κ := fun i => (e i).val
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  have h := factor_rank_bound hpos (hli.comp g hg) (D := n-1)
    (fun i => Nat.le_sub_one_of_lt (hd _ (e i).property)) hf
    (fun i => hdiv _ (e i).property)
  obtain ⟨i,hi⟩ := hs
  have := hd i hi
  omega

lemma independent_K (hli : LinearIndependent K[X] b) :
    LinearIndependent K b := by
  apply hli.restrict_scalars
  intro c d he
  simpa only [smul_eq_C_mul,mul_one,C_inj] using he

lemma band_span (hp : 0 < p) (hb : ∀ i, Band p a (b i)) (hd : ∀ i, xdeg (b i) ≤ n)
    (hv : ∀ i j, (b i).evalEval (x j) (y j) = 0)
    {P : K[X][Y]} (hP : P ∈ Submodule.span K (Set.range b)) :
    Band p a P ∧ xdeg P ≤ n ∧ ∀ j, P.evalEval (x j) (y j) = 0 := by
  induction hP using Submodule.span_induction with
  | mem P h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨hb i,hd i,hv i⟩
  | zero => exact ⟨⟨by rw [natDegree_zero]; omega,by simp⟩,by simp [xdeg],by simp⟩
  | add P Q _ _ hP hQ =>
    refine ⟨hP.1.add hQ.1,(xdeg_add_le _ _).trans (max_le hP.2.1 hQ.2.1),?_⟩
    intro i
    rw [evalEval_add,hP.2.2,hQ.2.2,zero_add]
  | smul c P _ hP =>
    refine ⟨hP.1.smul c,(xdeg_const_smul_le _ _).trans hP.2.1,?_⟩
    intro i
    rw [evalEval_smul,hP.2.2,smul_zero]

def timesRow (F : K[X][Y]) : K[X] →ₗ[K] K[X][Y] where
  toFun Q := F * Q.map C
  map_add' P Q := by simp [mul_add]
  map_smul' c P := by
    rw [← mul_smul_comm]
    congr 1
    ext i : 2
    simp [smul_eq_C_mul]

lemma multiplier_space [Fintype κ] (hli : LinearIndependent K[X] b)
    (hF : xdeg F = 1) (hf : F ≠ 0)
    (hdeg : ∀ i, (b i).natDegree < n)
    (hdiv : ∀ i, F ∣ b i) (hx : ∀ i, xdeg (b i) = 1) :
    ∃ R : Submodule K K[X], finrank K R = Fintype.card κ ∧
      R ≤ degreeLT K (n-F.natDegree) ∧
      ∀ Q ∈ R, F * Q.map C ∈ Submodule.span K (Set.range b) := by
  have hm (i) : ∃ Q : K[X], b i = F * Q.map C := by
    obtain ⟨P,hP⟩ := hdiv i
    have hn : P ≠ 0 := right_ne_zero_of_mul (hP ▸ hli.ne_zero i : F * P ≠ 0)
    have h := hx i
    rw [hP,xdeg_mul hf hn,hF] at h
    obtain ⟨Q,rfl⟩ := xdeg_zero_iff.mp (show xdeg P = 0 by omega)
    exact ⟨Q,hP⟩
  choose q hq using hm
  have he : timesRow F ∘ q = b := funext fun i => (hq i).symm
  have hqi : LinearIndependent K q :=
    LinearIndependent.of_comp (timesRow F) (by rw [he]; exact independent_K hli)
  refine ⟨Submodule.span K (Set.range q), finrank_span_eq_card hqi, ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hd := hdeg i
    have hn : F * (q i).map C ≠ 0 := (hq i) ▸ hli.ne_zero i
    rw [hq,natDegree_mul hf (right_ne_zero_of_mul hn),natDegree_map_eq_of_injective
      C_injective] at hd
    apply mem_degreeLT.mpr
    rw [degree_eq_natDegree (hqi.ne_zero i)]
    exact_mod_cast (show (q i).natDegree < n-F.natDegree by omega)
  · intro Q hQ
    have hs : Submodule.span K (Set.range q) ≤
        (Submodule.span K (Set.range b)).comap (timesRow F) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨i,hq i⟩
    exact hs hQ

lemma vanish_dim [Fintype ι] (hd : V ≤ degreeLT K n) (hr : 0 < finrank K V)
    (hy : Function.Injective y)
    (hv : ∀ Q ∈ V, ∀ i, Q.eval (y i) = 0) :
    Fintype.card ι + finrank K V ≤ n := by
  let f : V →ₗ[K] (Fin (n-Fintype.card ι) → K) := {
    toFun := fun Q i => (Q : K[X]).coeff (Fintype.card ι+i.val)
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨Q,hQ⟩ hz
    apply Subtype.ext
    change Q = 0
    by_contra hne
    have hlo : Fintype.card ι ≤ Q.natDegree := by
      by_contra! h
      exact hne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hy (hv _ hQ) h)
    have hhi := mem_degreeLT.mp (hd hQ)
    rw [degree_eq_natDegree hne] at hhi
    have hhi' : Q.natDegree < n := by exact_mod_cast hhi
    have he := congrFun hz ⟨Q.natDegree-Fintype.card ι,by omega⟩
    change Q.coeff (Fintype.card ι + (Q.natDegree-Fintype.card ι)) = 0 at he
    rw [Nat.add_sub_of_le hlo] at he
    exact leadingCoeff_ne_zero.mpr hne he
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi,Fintype.card_fin] at h
  omega

lemma missed_marks [Fintype ι] [Fintype κ] (hy : Function.Injective y)
    (hcard : 0 < Fintype.card κ)
    (hli : LinearIndependent K[X] b)
    (hF : xdeg F = 1) (hf : F ≠ 0)
    (hdeg : ∀ i, (b i).natDegree < n)
    (hdiv : ∀ i, F ∣ b i) (hx : ∀ i, xdeg (b i) = 1)
    (hv : ∀ i j, (b i).evalEval (x j) (y j) = 0) :
    F.natDegree + (Fintype.card ι - (rowZeros univ x y F).card) + Fintype.card κ ≤ n := by
  classical
  obtain ⟨R,hr,hd,hmem⟩ := multiplier_space hli hF hf hdeg hdiv hx
  let T := univ \ rowZeros univ x y F
  have hv' (P : K[X][Y]) (hP : P ∈ Submodule.span K (Set.range b)) (i : ι) :
      P.evalEval (x i) (y i) = 0 := by
    induction hP using Submodule.span_induction with
    | mem P h =>
      obtain ⟨j,rfl⟩ := h
      exact hv _ _
    | zero => simp
    | add _ _ _ _ hp hq => rw [evalEval_add,hp,hq,zero_add]
    | smul _ _ _ hp => rw [evalEval_smul,hp,smul_zero]
  have h := vanish_dim hd (hr.symm ▸ hcard)
    (hy.comp (f := fun i : T => i.val) Subtype.val_injective) (by
      intro Q hQ i
      have hne : F.evalEval (x i.val) (y i.val) ≠ 0 := fun h =>
        (mem_sdiff.mp i.property).2 (mem_rowZeros.mpr ⟨mem_univ _,h⟩)
      have hq := hv' _ (hmem Q hQ) i.val
      rw [evalEval_mul,evalEval_map_C] at hq
      exact (mul_eq_zero.mp hq).resolve_left hne)
  rw [Fintype.card_coe,hr] at h
  unfold T at h
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at h
  omega

end PaleySquare

/-! The five linear multiples at p = 11 fill the polynomial multipliers
through degree four. The residual pair spans a space of two quartics. -/

noncomputable section
namespace PaleySquare

open Polynomial Polynomial.Bivariate Finset PaleyRows Module

variable {K ι κ : Type*} [Field K] {F : K[X][Y]} {b : κ → K[X][Y]} {x y : ι → K}

lemma five_multiples [Fintype κ] (hκ : Fintype.card κ = 5)
    (hli : LinearIndependent K[X] b)
    (hF : xdeg F = 1) (hf : F ≠ 0) (hu : F.natDegree = 12)
    (hb : ∀ i, Band 11 6 (b i)) (hdiv : ∀ i, F ∣ b i) (hx : ∀ i, xdeg (b i) = 1) :
    ∀ j : ℕ, j < 5 → F * Y^j ∈ Submodule.span K (Set.range b) := by
  obtain ⟨R,hr,hd,hmem⟩ := multiplier_space hli hF hf
    (fun i => (hb i).degree) hdiv hx
  rw [hu] at hd
  change R ≤ degreeLT K 5 at hd
  have hfin : Module.Finite K (degreeLT K 5) :=
    Module.Finite.of_surjective (degreeLTEquiv K 5).symm.toLinearMap
      (degreeLTEquiv K 5).symm.surjective
  have he : R = degreeLT K 5 := by
    apply Submodule.eq_of_le_of_finrank_le hd
    rw [(degreeLTEquiv K 5).finrank_eq,Module.finrank_pi,Fintype.card_fin,hr,hκ]
  intro j hj
  have hq : (X : K[X])^j ∈ R := by
    rw [he,mem_degreeLT,degree_X_pow]
    exact_mod_cast hj
  have hm := hmem _ hq
  rwa [Polynomial.map_pow,Polynomial.map_X] at hm

lemma five_sparse (hb : ∀ i, Band 11 6 (b i)) (hx : ∀ i, xdeg (b i) = 1)
    (hv : ∀ i j, (b i).evalEval (x j) (y j) = 0)
    (hu : F.natDegree = 12)
    (hm : ∀ j : ℕ, j < 5 → F * Y^j ∈ Submodule.span K (Set.range b)) :
    Band 11 2 F := by
  have hb' (j) (hj : j < 5) : Band 11 6 (F * Y^j) :=
    (band_span (by decide : 0 < 11) hb (fun i => (hx i).le) hv (hm j hj)).1
  have hb₀ := hb' 0 (by decide)
  rw [pow_zero,mul_one] at hb₀
  refine ⟨by omega,?_⟩
  intro j hj hj'
  by_cases h : 6 ≤ j
  · exact hb₀.gap _ h hj'
  rw [← coeff_mul_X_pow F 4 j]
  exact (hb' 4 (by decide)).gap _ (by omega) (by omega)

lemma five_span {P : K[X][Y]} (hu : F.natDegree = 12)
    (hm : ∀ j : ℕ, j < 5 → F * Y^j ∈ Submodule.span K (Set.range b))
    (hp : Band 11 6 P) (hd : F ∣ P) :
    P ∈ Submodule.span K[X] (Set.range b) := by
  by_cases h0 : P = 0
  · rw [h0]; exact Submodule.zero_mem _
  have h := hp.degree
  obtain ⟨A,rfl⟩ := hd
  rw [natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),hu] at h
  rw [A.as_sum_range_C_mul_X_pow' (by omega : A.natDegree < 5),mul_sum]
  apply Submodule.sum_mem
  intro j hj
  rw [mul_left_comm,← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.span_le_restrictScalars K K[X] _
    (hm j (mem_range.mp hj)))

lemma span_disjoint {s t : Finset κ} (hli : LinearIndependent K[X] b)
    (hdis : Disjoint s t) :
    Disjoint (Submodule.span K[X] (Set.range fun i : s => b i.val))
      (Submodule.span K[X] (Set.range fun i : t => b i.val)) := by
  have h := hli.disjoint_span_image (Finset.disjoint_coe.mpr hdis)
  rw [Set.image_eq_range,Set.image_eq_range] at h
  exact h

lemma full_graph [Fintype ι] [Fintype κ] (hN : Fintype.card ι = 63)
    (hκ : Fintype.card κ = 5)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hirr : Irreducible F) (hF : xdeg F = 1) (hlo : 0 < F.natDegree)
    (hli : LinearIndependent K[X] b) (hb : ∀ i, Band 11 6 (b i))
    (hdiv : ∀ i, F ∣ b i) (he : ∀ i, xdeg (b i) = 1)
    (hv : ∀ i j, (b i).evalEval (x j) (y j) = 0)
    {P : K[X][Y]} (hP : Band 11 6 P) (hP' : xdeg P = 4)
    (hnd : ¬ F ∣ P) (hpv : ∀ i, P.evalEval (x i) (y i) = 0) :
    F.natDegree = 12 ∧ ∀ i, F.evalEval (x i) (y i) = 0 := by
  classical
  let S := rowZeros univ x y F
  have h := missed_marks hy (by omega : 0 < Fintype.card κ) hli hF hirr.ne_zero
    (fun i => (hb i).degree) hdiv he hv
  change F.natDegree + (Fintype.card ι - S.card) + Fintype.card κ ≤ 11+6 at h
  have hupper : S.card ≤ 16+4*F.natDegree := by
    by_contra! h'
    apply hnd
    refine PaleyCurve.divides_of_many (s := S) (x := x) (y := y) hirr hlo.ne'
      hx.injOn (fun _ hi => (mem_rowZeros.mp hi).2) (fun i _ => hpv i) ?_
    change F.natDegree * xdeg P + P.natDegree * xdeg F < _
    rw [hP',hF,Nat.mul_one,Nat.mul_comm]
    have := hP.degree
    omega
  have heq : S = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
  exact ⟨by omega,fun i => (mem_rowZeros.mp (show i ∈ S by rw [heq]; simp)).2⟩

theorem five_to_two [Fintype ι] (hN : Fintype.card ι = 63)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hirr : Irreducible F) (hF : xdeg F = 1) (hlo : 0 < F.natDegree)
    (hli : LinearIndependent K[X] b) (hb : ∀ i, Band 11 6 (b i))
    (hv : ∀ i j, (b i).evalEval (x j) (y j) = 0)
    (s t : Finset κ) (hdis : Disjoint s t)
    (hs : s.card = 5) (ht : t.card = 2)
    (hds : ∀ i ∈ s, F ∣ b i) (hes : ∀ i ∈ s, xdeg (b i) = 1)
    (hdt : ∀ i ∈ t, ¬F ∣ b i) (het : ∀ i ∈ t, xdeg (b i) = 4) :
    F.natDegree = 12 ∧ Band 11 2 F ∧ (∀ i, F.evalEval (x i) (y i) = 0) ∧
    ∃ L : Submodule K K[X][Y], Module.Finite K L ∧ finrank K L = 2 ∧
    (∀ P ∈ L, Band 11 6 P) ∧ (∀ P ∈ L, xdeg P ≤ 4) ∧
    (∀ P ∈ L, ∀ i, P.evalEval (x i) (y i) = 0) ∧ (∀ P ∈ L, F ∣ P → P = 0) := by
  let bs := fun i : s => b i.val
  let bt := fun i : t => b i.val
  have hli' : LinearIndependent K[X] bs := hli.comp _ Subtype.val_injective
  have hbs : ∀ i, Band 11 6 (bs i) := fun i => hb i.val
  have hds' : ∀ i, F ∣ bs i := fun i => hds _ i.property
  have hes' : ∀ i, xdeg (bs i) = 1 := fun i => hes _ i.property
  have hvs : ∀ i j, (bs i).evalEval (x j) (y j) = 0 := fun i => hv i.val
  have hs' : Fintype.card s = 5 := by rwa [Fintype.card_coe]
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < t.card by omega)
  obtain ⟨hu,hmarks⟩ := full_graph hN hs' hx hy hirr hF hlo hli' hbs hds' hes' hvs
    (hb j) (het j hj) (hdt j hj) (hv j)
  have hm := five_multiples hs' hli' hF hirr.ne_zero hu hbs hds' hes'
  let L := Submodule.span K (Set.range bt)
  have hl : finrank K L = 2 := by
    have hli'' : LinearIndependent K[X] bt := hli.comp _ Subtype.val_injective
    rw [show L = _ from rfl,finrank_span_eq_card (independent_K hli''),Fintype.card_coe,ht]
  have hbound (P) (hP : P ∈ L) := band_span (b := bt) (by decide : 0 < 11)
    (fun i => hb i.val) (fun i => (het _ i.property).le) (fun i => hv i.val) hP
  refine ⟨hu,five_sparse hbs hes' hvs hu hm,hmarks,L,
    Module.Finite.span_of_finite _ (Set.finite_range _),hl,
    fun P hP => (hbound _ hP).1,fun P hP => (hbound _ hP).2.1,
    fun P hP => (hbound _ hP).2.2,?_⟩
  intro P hP hdiv
  exact Submodule.disjoint_def.mp (span_disjoint hli hdis) P
    (five_span hu hm (hbound _ hP).1 hdiv)
    (Submodule.span_le_restrictScalars K K[X] (Set.range bt) hP)

end PaleySquare

/-! The degree budget leaves just two quartics at p = 11. -/

noncomputable section
namespace PaleySquare

open Finset

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {a p N u : ℕ}

lemma gap_value (ha : 6 ≤ a) (hp : 2*a = p+1) (hN : p*(a-1)+a+2=N) :
    N = 2*(p+a-1) + ((a-1)*(2*a-7)+a) := by
  have h₁ := congrArg (fun r => (a-1)*r) (show 2*a-7+6 = p by omega)
  rw [Nat.mul_add, Nat.mul_comm (a-1) p] at h₁
  omega

theorem degree_pattern (ha : 6 ≤ a) (hp : 2*a = p+1) (hN : p*(a-1)+a+2=N)
    (hlo : a ≤ Fintype.card κ) (hhi : Fintype.card κ ≤ a+1)
    (s : Finset κ) (hs : s.card < a)
    (hu : u+s.card ≤ p+a)
    (e : κ → ℕ) (hpos : ∀ i, 1 ≤ e i)
    (hheight : a*a + (∑ i, e i) ≤ (a+1)*Fintype.card κ)
    (hmiss : ∀ i ∉ s, N+u ≤ 2*(p+a-1) + u*e i) :
    p=11 ∧ a=6 ∧ N=63 ∧ s.card=5 ∧ (univ \ s).card=2 ∧
      (∀ i ∈ s, e i = 1) ∧ ∀ i ∉ s, e i = 4 := by
  let t := univ \ s
  have ht : t.card + s.card = Fintype.card κ := by
    unfold t
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.sub_add_cancel (card_le_univ s)]
  let c := fun i => e i - 1
  have hc (i) : c i + 1 = e i := Nat.sub_add_cancel (hpos i)
  have hsum : (∑ i, c i) + Fintype.card κ = ∑ i, e i := by
    simp_rw [← hc]
    simp [sum_add_distrib]
  have htotal : a*a + (∑ i, c i) ≤ a*Fintype.card κ := by
    rw [Nat.add_mul,Nat.one_mul] at hheight
    omega
  let w := (a-1)*(2*a-7)+a
  have hgap : N = 2*(p+a-1)+w := gap_value ha hp hN
  have hcost (i) (hi : i ∈ t) : w ≤ u*c i := by
    have h := hmiss i (mem_sdiff.mp hi).2
    rw [← hc i,Nat.mul_add,Nat.mul_one] at h
    omega
  have hcombined : t.card*w ≤ u*(∑ i, c i) := by
    calc
      _ = ∑ _i ∈ t, w := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ i ∈ t, u*c i := sum_le_sum hcost
      _ ≤ _ := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left u (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))

  have hr : Fintype.card κ = a+1 := by
    by_contra h
    rw [show Fintype.card κ = a by omega] at htotal
    rw [show ∑ i, c i = 0 by omega,mul_zero] at hcombined
    have hw : 0 < w := by unfold w; omega
    exact (Nat.mul_pos (show 0 < t.card by omega) hw).not_ge hcombined
  rw [hr,Nat.mul_add,Nat.mul_one] at htotal
  have hbudget : ∑ i, c i ≤ a := by omega
  have hcmp : t.card*(2*a-7) ≤ 2*a := by
    have hu' : u ≤ 2*(a-1) + t.card := by omega
    have h := hcombined.trans (Nat.mul_le_mul hu' hbudget)
    unfold w at h
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm, Nat.mul_right_comm 2,
      Nat.mul_comm (2*a) (a-1)] at h
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right h) (by omega)
  have ht2 : t.card = 2 := by
    by_contra h
    have h' := Nat.mul_le_mul_right (2*a-7) (show 3 ≤ t.card by omega)
    omega
  rw [ht2] at hcmp
  have ha' : a ≤ 7 := by omega
  have hlarge (i) (hi : i ∈ t) : a-3 ≤ c i := by
    by_contra! h
    have h' := (hcost i hi).trans (Nat.mul_le_mul (show u ≤ 2*a by omega)
      (show c i ≤ a-4 by omega))
    unfold w at h'
    interval_cases a <;> norm_num at h'
  let g (i : κ) := if i ∈ t then a-3 else 0
  have hle (i : κ) (_ : i ∈ univ) : g i ≤ c i := by
    unfold g
    split
    · exact hlarge i (by assumption)
    · exact Nat.zero_le _
  have hg : ∑ i, g i = 2*(a-3) := by
    simp [g,ht2]
  have h₀ := sum_le_sum hle
  have ha6 : a=6 := by omega
  have heq := (sum_eq_sum_iff_of_le hle).mp (by omega : ∑ i, g i = ∑ i, c i)
  rw [ha6,show p=11 by omega] at hN
  refine ⟨by omega,ha6,by omega,by omega,ht2,?_,?_⟩
  · intro i hi
    have h := heq i (mem_univ i)
    simp [g,t,hi] at h
    have := hc i
    omega
  · intro i hi
    have h := heq i (mem_univ i)
    simp [g,t,hi] at h
    have := hc i
    omega

end PaleySquare

/-! Projection to the upper block of a sparse multiple of a high-degree
    polynomial. All row combinations are taken over the polynomial ring. -/

noncomputable section
namespace PaleySquare

open Polynomial Polynomial.Bivariate Finset Module PaleyRows

variable {K κ : Type*} [Field K] [Fintype κ] {p a n m : ℕ}
  {F P : K[X][Y]} {b : κ → K[X][Y]}

lemma row_sum_coeff (w : κ → K[X]) (b : κ → K[X][Y]) (j : ℕ) :
    (∑ i, w i • b i).coeff j = ∑ i, w i * (b i).coeff j := by
  simp only [finsetSum_coeff, smul_eq_C_mul, coeff_C_mul]

lemma row_sum_degree (h : ∀ i, (b i).natDegree < n) (hn : 0 < n) (w : κ → K[X]) :
    (∑ i, w i • b i).natDegree < n := by
  have hd : (∑ i, w i • b i).natDegree ≤ n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_smul_le _ _).trans (by have := h i; omega)
  omega

lemma row_sum_dvd (h : ∀ i, F ∣ b i) (w : κ → K[X]) : F ∣ ∑ i, w i • b i := by
  apply Finset.dvd_sum
  intro i _
  rw [smul_eq_C_mul]
  exact dvd_mul_of_dvd_right (h i) _

lemma row_slot_zero {w : κ → K[X]}
    (h : ∑ i, w i • (fun j : Fin n ↦ (b i).coeff (m+j.val)) = 0)
    {j : ℕ} (hj : m ≤ j) (hj' : j < m+n) : (∑ i, w i • b i).coeff j = 0 := by
  have hh := congrFun h ⟨j-m, by omega⟩
  rw [row_sum_coeff]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Nat.add_sub_of_le hj] using hh

/-- Even with the coefficient of Y^a allowed, the a upper coefficients
    determine a multiple of F. -/
lemma upper_card (ha : 0 < a) (hu : a < F.natDegree)
    (hli : LinearIndependent K[X] b) (hd : ∀ i, F ∣ b i)
    (hdeg : ∀ i, (b i).natDegree < p+a)
    (hgap : ∀ i j, a < j → j < p → (b i).coeff j = 0) :
    Fintype.card κ ≤ a := by
  have hi : LinearIndependent K[X] (fun i ↦ fun j : Fin a ↦ (b i).coeff (p+j.val)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw
    apply Fintype.linearIndependent_iff.mp hli
    by_contra hn
    have hlow := natDegree_le_of_dvd (row_sum_dvd hd w) hn
    have hhigh : (∑ i, w i • b i).natDegree ≤ a := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      by_cases hh : p+a ≤ j
      · exact coeff_eq_zero_of_natDegree_lt ((row_sum_degree hdeg (by omega) w).trans_le hh)
      by_cases hp : p ≤ j
      · exact row_slot_zero hw hp (by omega)
      rw [row_sum_coeff]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hgap i j hj (by omega),mul_zero]
    omega
  simpa only [finrank_fin_fun] using hi.fintype_card_le_finrank

/-- At full upper-block dimension, no extra multiple may have a nonzero
    coefficient of Y^a. -/
lemma no_extra_slot (ha : 0 < a) (hp : a < p) (hu : a < F.natDegree)
    (hcard : a ≤ Fintype.card κ) (hli : LinearIndependent K[X] b)
    (hb : ∀ i, Band p a (b i)) (hd : ∀ i, F ∣ b i)
    (hP : F ∣ P) (hdeg : P.natDegree < p+a)
    (hgap : ∀ j, a < j → j < p → P.coeff j = 0) :
    P.coeff a = 0 := by
  by_contra hn
  let b' : Option κ → K[X][Y] := fun i ↦ Option.elim i P b
  have hli' : LinearIndependent K[X] b' := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw
    rw [Fintype.sum_option] at hw
    change w none • P + ∑ i, w (some i) • b i = 0 at hw
    have hn0 : w none = 0 := by
      have h := congrArg (fun A : K[X][Y] ↦ A.coeff a) hw
      rw [coeff_add, row_sum_coeff, smul_eq_C_mul, coeff_C_mul, coeff_zero] at h
      have hz : ∀ i, (b i).coeff a = 0 := fun i ↦ (hb i).gap a le_rfl hp
      simp only [hz, mul_zero, Finset.sum_const_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hn
    rw [hn0, zero_smul, zero_add] at hw
    rintro (_|i)
    · exact hn0
    exact Fintype.linearIndependent_iff.mp hli (fun i ↦ w (some i)) hw i
  have h : Fintype.card (Option κ) ≤ a := by
    apply upper_card (p := p) ha hu hli'
    · rintro (_|i)
      · exact hP
      exact hd i
    · rintro (_|i)
      · exact hdeg
      exact (hb i).degree
    · rintro (_|i) j hj hj'
      · exact hgap j hj hj'
      exact (hb i).gap _ hj.le hj'
  rw [Fintype.card_option] at h
  omega


/-- Kill the upper coefficients beyond the initial position by a
    nonzero polynomial combination of the independent rows. -/
lemma first_upper_row (ha : 0 < a) (hcard : a ≤ Fintype.card κ)
    (hli : LinearIndependent K[X] b) (hb : ∀ i, Band p a (b i))
    (hd : ∀ i, F ∣ b i) :
    ∃ P : K[X][Y], P ≠ 0 ∧ F ∣ P ∧ P.natDegree ≤ p ∧
      ∀ j, a ≤ j → j < p → P.coeff j = 0 := by
  have hbad : ¬ LinearIndependent K[X]
      (fun i ↦ fun j : Fin (a-1) ↦ (b i).coeff (p+1+j.val)) := by
    intro h
    have hle := h.fintype_card_le_finrank
    rw [finrank_fin_fun] at hle
    omega
  obtain ⟨w,hw,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hbad
  refine ⟨∑ j, w j • b j,fun hz ↦ hi (Fintype.linearIndependent_iff.mp hli w hz i),
    row_sum_dvd hd w,?_,?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases hh : p+a ≤ j
    · exact coeff_eq_zero_of_natDegree_lt
        ((row_sum_degree (fun i ↦ (hb i).degree) (by omega) w).trans_le hh)
    exact row_slot_zero hw hj (by omega)
  intro j hj hj'
  rw [row_sum_coeff]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [(hb i).gap _ hj hj',mul_zero]

/-- A nonconstant lower piece could be shifted until it fills the
    forbidden coefficient. -/
lemma low_constant (ha : 0 < a) (hp : a < p) (hu : a < F.natDegree)
    (hcard : a ≤ Fintype.card κ) (hli : LinearIndependent K[X] b)
    (hb : ∀ i, Band p a (b i)) (hd : ∀ i, F ∣ b i)
    (hP : F ∣ P) (hdeg : P.natDegree ≤ p)
    (hgap : ∀ j, a ≤ j → j < p → P.coeff j = 0) :
    (piece 0 a P).natDegree = 0 := by
  by_contra hne
  let r := (piece 0 a P).natDegree
  have hr : 0 < r := Nat.pos_of_ne_zero hne
  have hra : r < a := piece_degree 0 ha P
  have hc : P.coeff r ≠ 0 := by
    have h : (piece 0 a P).coeff r ≠ 0 :=
      leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hr)
    rwa [piece_coeff, ite_eq_left hra, zero_add] at h
  let Q := Y^(a-r) * P
  have hq : Q.natDegree < p+a := by
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow]
    omega
  have hg : ∀ j, a < j → j < p → Q.coeff j = 0 := by
    intro j hj hj'
    rw [show Q = Y^(a-r)*P from rfl, coeff_X_pow_mul', ite_eq_left (by omega)]
    by_cases hja : a ≤ j-(a-r)
    · exact hgap _ hja (by omega)
    have hlow : (piece 0 a P).coeff (j-(a-r)) = 0 :=
      coeff_eq_zero_of_natDegree_lt (show r < j-(a-r) by omega)
    rwa [piece_coeff, ite_eq_left (by omega),zero_add] at hlow
  have hz := no_extra_slot ha hp hu hcard hli hb hd (dvd_mul_of_dvd_right hP _) hq hg
  rw [coeff_X_pow_mul', ite_eq_left (by omega),
    Nat.sub_sub_self hra.le] at hz
  exact hc hz


theorem full_band_inseparable [CharP K p] (ha : 0 < a)
    (hp : a < p) (hpa : p < a+a) (hu : a < F.natDegree) (hirr : Irreducible F)
    (hcard : a ≤ Fintype.card κ) (hli : LinearIndependent K[X] b)
    (hb : ∀ i, Band p a (b i)) (hd : ∀ i, F ∣ b i) :
    F.natDegree ≤ p ∧ F.derivative = 0 := by
  obtain ⟨P,hne,hP,hdeg,hgap⟩ := first_upper_row ha hcard hli hb hd
  have hl := low_constant ha hp hu hcard hli hb hd hP hdeg hgap
  have hh : (piece p a P).natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [piece_coeff]
    split
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl
  have hder : P.derivative = 0 := by
    have hband : Band p a P := ⟨by omega,hgap⟩
    have h := hband.split hp.le
    rw [eq_C_of_natDegree_eq_zero hh, eq_C_of_natDegree_eq_zero hl] at h
    rw [h,derivative_add,derivative_mul,derivative_X_pow,CharP.cast_eq_zero K[X] p]
    simp
  refine ⟨(natDegree_le_of_dvd hP hne).trans hdeg,?_⟩
  obtain ⟨Q,hQ⟩ := hP
  rw [hQ] at hne hdeg hder
  rw [natDegree_mul hirr.ne_zero (right_ne_zero_of_mul hne)] at hdeg
  rw [derivative_mul] at hder
  have hmul : F ∣ F.derivative * Q := by
    apply (dvd_add_left (dvd_mul_right F Q.derivative)).mp
    rw [hder]
    exact dvd_zero _
  apply dvd_derivative_iff.mp
  apply (hirr.prime.dvd_or_dvd hmul).resolve_right
  intro h
  have := natDegree_le_of_dvd h (right_ne_zero_of_mul hne)
  omega

end PaleySquare

/-! A full upper block of multiples would force a forbidden
    fractional linear agreement in the square case. -/

noncomputable section
namespace PaleySquare

open Polynomial Polynomial.Bivariate Finset PaleyRows

variable {K : Type*} [Field K] {p : ℕ} {F : K[X][Y]}

lemma expand_xdeg (hp : 0 < p) (G : K[X][Y]) :
    xdeg (expand K[X] p G) = xdeg G := by
  apply le_antisymm
  · apply xdeg_le_iff.mpr
    intro i
    rw [coeff_expand hp]
    split
    · exact xdeg_le_iff.mp le_rfl _
    · simp
  · apply xdeg_le_iff.mpr
    intro i
    rw [← coeff_expand_mul hp]
    exact xdeg_le_iff.mp le_rfl _

lemma contracted_line [CharP K p] (hp : 0 < p) (hirr : Irreducible F)
    (hF : xdeg F = 1) (hpos : 0 < F.natDegree) (hd : F.natDegree ≤ p)
    (hd' : F.derivative = 0) :
    ∃ G : K[X][Y], Irreducible G ∧ xdeg G = 1 ∧ G.natDegree = 1 ∧
      ∀ z : K, F.evalEval z (z^p) = G.evalEval z (z^(p^2)) := by
  let G := contract p F
  have he : expand K[X] p G = F := expand_contract p hd' hp.ne'
  have hdeg : G.natDegree * p = F.natDegree := by rw [← natDegree_expand, he]
  refine ⟨G, Polynomial.of_irreducible_expand hp.ne' (by rwa [he]),
    by rwa [← expand_xdeg hp,he],?_,?_⟩
  · have hlo : G.natDegree ≠ 0 := by
      intro h
      rw [h,zero_mul] at hdeg
      omega
    have hhi : G.natDegree ≤ 1 :=
      Nat.le_of_mul_le_mul_right (hdeg.le.trans (by rw [one_mul]; exact hd)) hp
    omega
  intro z
  conv_lhs => rw [← he,evalEval,expand_eq_comp_X_pow,eval_comp,eval_X_pow,← map_pow]
  rw [sq,pow_mul]

theorem few_divisibles {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ℕ}
    [Fact p.Prime] [CharP K p] {x : ι → K} {b : κ → K[X][Y]}
    (ha : 6 ≤ a) (hp : 2*a=p+1) (hN : p*(a-1)+a+2=Fintype.card ι)
    (hx : Function.Injective x)
    (hno : ∀ T : Finset ι, Fintype.card ι ≤ T.card + (p+a-1) →
      ¬ PaleyMixed.HasMobius (fun i : T ↦ x i.val) (p^2))
    (hirr : Irreducible F) (hF : xdeg F = 1) (hu : a < F.natDegree)
    (hM : Fintype.card ι + F.natDegree ≤
      (rowZeros univ x (fun i ↦ x i ^ p) F).card + (p+a-1))
    (hli : LinearIndependent K[X] b) (hb : ∀ i, Band p a (b i)) (hd : ∀ i, F ∣ b i) :
    Fintype.card κ < a := by
  by_contra! hcard
  obtain ⟨hdeg,hder⟩ := full_band_inseparable (by omega : 0 < a) (by omega : a < p)
    (by omega) hu hirr hcard hli hb hd
  obtain ⟨G,hG,hg,hg',he⟩ := contracted_line (by omega) hirr hF (by omega) hdeg hder
  let T := rowZeros univ x (fun i ↦ x i ^ p) F
  change Fintype.card ι + F.natDegree ≤ T.card + (p+a-1) at hM
  have hlo : p ≤ p*(a-1) := Nat.le_mul_of_pos_right _ (by omega)
  have hy : Function.Injective fun i ↦ x i^(p^2) :=
    (iterateFrobenius K p 2).injective.comp hx
  apply hno T (by omega)
  apply PaleyMixed.line_mobius hG hg hg' hy (by omega)
  intro i hi
  rw [← he]
  exact (mem_rowZeros.mp hi).2

end PaleySquare

/-! Two rows of inner degree at most four, modulo the last possible graph
at p=11, lead to a row whose ordinary specialization is too short. -/

noncomputable section

namespace PaleySquare

open Polynomial Polynomial.Bivariate Finset PaleyRows Module

variable {K ι : Type*} [Field K] {x : ι → K} {F P R : K[X][Y]}

/-- Eliminate the high block of P against the graph F. -/
def crossBlock (F P : K[X][Y]) : K[X][Y] :=
  piece 11 2 F * P - piece 11 6 P * F

lemma cross_degree (hf : Band 11 2 F) (hb : Band 11 6 P) :
    (crossBlock F P).natDegree ≤ 6 := by
  have he : crossBlock F P =
      piece 11 2 F * piece 0 6 P - piece 11 6 P * piece 0 2 F := by
    rw [crossBlock]
    conv_lhs =>
      lhs
      rhs
      rw [hb.split (by decide)]
    conv_lhs =>
      rhs
      rhs
      rw [hf.split (by decide)]
    ring
  rw [he]
  apply (natDegree_sub_le _ _).trans
  have hA := piece_degree 11 (show 0 < 2 by decide) F
  have hB := piece_degree 0 (show 0 < 6 by decide) P
  have hC := piece_degree 11 (show 0 < 6 by decide) P
  have hD := piece_degree 0 (show 0 < 2 by decide) F
  exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))


lemma cross_xdeg (hf : xdeg F = 1) (hp : xdeg P ≤ 4) :
    xdeg (crossBlock F P) ≤ 5 := by
  rw [xdeg,crossBlock,map_sub,map_mul,map_mul]
  apply (natDegree_sub_le _ _).trans
  have hA := piece_xdeg 11 2 F
  have hB := piece_xdeg 11 6 P
  unfold xdeg at *
  exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))

lemma cross_vanish (z : K) (hF : F.evalEval z (z^11) = 0)
    (hP : P.evalEval z (z^11) = 0) : (crossBlock F P).evalEval z (z^11) = 0 := by
  rw [crossBlock,evalEval_sub,evalEval_mul,evalEval_mul,hF,hP,mul_zero,mul_zero,sub_zero]

lemma cross_dvd (hirr : Irreducible F) (hu : F.natDegree = 12) (hf : Band 11 2 F)
    (hz : crossBlock F P = 0) : F ∣ P := by
  have hne : piece 11 2 F ≠ 0 := by
    intro he
    have hs := hf.split (by decide)
    rw [he,mul_zero,zero_add] at hs
    have h := piece_degree 0 (show 0 < 2 by decide) F
    rw [← hs] at h
    omega
  have hdiv : F ∣ piece 11 2 F * P := by
    rw [sub_eq_zero.mp hz]
    exact dvd_mul_left _ _
  refine (hirr.prime.dvd_or_dvd hdiv).resolve_left ?_
  intro h
  have hd := natDegree_le_of_dvd h hne
  have := piece_degree 11 (show 0 < 2 by decide) F
  omega

lemma cross_reduction (hu : F.natDegree = 12) (hf : Band 11 2 F)
    (hp : Band 11 6 P) (hr : Band 11 6 R) (hd : F ∣ Y*P + R) :
    (crossBlock F P).natDegree ≤ 5 := by
  have hd' : F ∣ Y*crossBlock F P + crossBlock F R := by
    have he : Y*crossBlock F P + crossBlock F R =
        piece 11 2 F*(Y*P+R) - (Y*piece 11 6 P+piece 11 6 R)*F := by
      unfold crossBlock
      ring
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_left _ _)
  have hpc := cross_degree hf hp
  have hrc := cross_degree hf hr
  have hz : Y*crossBlock F P + crossBlock F R = 0 := by
    by_contra hne
    have h1 := (natDegree_le_of_dvd hd' hne).trans (natDegree_add_le _ _)
    have h2 : (Y*crossBlock F P).natDegree ≤ 7 :=
      natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    omega
  by_cases hpz : crossBlock F P = 0
  · simp [hpz]
  · have h := congrArg natDegree (eq_neg_of_add_eq_zero_left hz)
    rw [natDegree_X_mul hpz,natDegree_neg] at h
    omega

def quarticMap (F : K[X][Y]) (L : Submodule K K[X][Y]) : (L × L) →ₗ[K] (Fin 3 → K) where
  toFun w j := (rho F 4 (Y * (w.1 : K[X][Y]) + (w.2 : K[X][Y]))).coeff (63+j.val)
  map_add' w v := by
    funext j
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,mul_add,map_add,coeff_add,
      Pi.add_apply]
    abel
  map_smul' c w := by
    funext j
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,mul_smul_comm,
      ← smul_add,map_smul,AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply,Pi.smul_apply]

lemma quartic_divides [Fintype ι] (hN : Fintype.card ι = 63)
    (hy : Function.Injective (fun i => x i ^ 11))
    (hirr : Irreducible F) (hF : xdeg F = 1) (hu : F.natDegree = 12)
    (hmarks : ∀ i, F.evalEval (x i) (x i ^ 11) = 0)
    (hp : Band 11 6 P) (hr : Band 11 6 R) (hp' : xdeg P ≤ 4) (hr' : xdeg R ≤ 4)
    (hv : ∀ i, P.evalEval (x i) (x i ^ 11) = 0)
    (hw : ∀ i, R.evalEval (x i) (x i ^ 11) = 0)
    (hc : ∀ j : Fin 3, (rho F 4 (Y*P+R)).coeff (63+j.val) = 0) : F ∣ Y*P + R := by
  have hh : xdeg (Y*P+R) ≤ 4 := by
    rw [xdeg,map_add,map_mul,swap_Y]
    have h := natDegree_mul_le (p := C X) (q := swap P)
    rw [natDegree_C,zero_add] at h
    exact (natDegree_add_le _ _).trans (max_le (h.trans hp') hr')
  have he : (Y*P+R).natDegree ≤ 17 := by
    have h1 := hp.degree
    have h2 := hr.degree
    refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
    · rw [natDegree_X]; omega
    · omega
  have hb := rho_degree F 4 (Y*P+R)
  have hlow : (rho F 4 (Y*P+R)).natDegree ≤ 62 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases h : i ≤ 65
    · have ht := hc ⟨i-63,by omega⟩
      simpa only [Nat.add_sub_of_le (show 63 ≤ i by omega)] using ht
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  apply (rho_eq_zero_iff hirr hF hh).mp
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hy ?_ (by omega)
  intro i
  apply rho_at hF hh (hmarks i)
  rw [evalEval_add,evalEval_mul,hv,hw,mul_zero,add_zero]

theorem quartic_contradiction [Fintype ι] {L : Submodule K K[X][Y]} [Module.Finite K L]
    (hN : Fintype.card ι = 63) (hx : Function.Injective x)
    (hy : Function.Injective fun i => x i ^ 11) (hirr : Irreducible F)
    (hF : xdeg F = 1) (hu : F.natDegree = 12) (hf : Band 11 2 F)
    (hmarks : ∀ i, F.evalEval (x i) (x i ^ 11) = 0) (hl : finrank K L = 2)
    (hb : ∀ P ∈ L, Band 11 6 P) (hd : ∀ P ∈ L, xdeg P ≤ 4)
    (hv : ∀ P ∈ L, ∀ i, P.evalEval (x i) (x i ^ 11) = 0)
    (hn : ∀ P ∈ L, F ∣ P → P=0) : False := by
  have hI : Function.Injective (quarticMap F L) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨⟨P,hP⟩,⟨R,hR⟩⟩ hc
    have hdiv := quartic_divides hN hy hirr hF hu hmarks (hb P hP) (hb R hR)
      (hd P hP) (hd R hR) (hv P hP) (hv R hR) (fun j => congrFun hc j)
    have hdeg := cross_reduction hu hf (hb P hP) (hb R hR) hdiv
    have hxd := cross_xdeg hF (hd P hP)
    have hz : crossBlock F P = 0 := vanish_small (p:=11) hx (by omega) (by omega)
      (fun i => cross_vanish _ (hmarks i) (hv P hP i))
    have hpz : P = 0 := hn P hP (cross_dvd hirr hu hf hz)
    rw [hpz,mul_zero,zero_add] at hdiv
    exact Prod.ext (Subtype.ext hpz) (Subtype.ext (hn R hR hdiv))
  have h := LinearMap.finrank_le_finrank_of_injective hI
  let : Module.Free K L := Module.Free.of_basis (Module.Basis.ofVectorSpace K L)
  rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,hl] at h
  omega

end PaleySquare

/-! Excluding the sparse row space in the square case. -/

noncomputable section
namespace PaleySquare

open Polynomial Polynomial.Bivariate PaleyRows PaleyMixed Finset Module

theorem square_rows {K ι : Type*} [Field K] [Fintype ι] {x : ι → K}
    {p a : ℕ} [Fact p.Prime] [CharP K p]
    (ha : 6 ≤ a) (hp : 2*a=p+1) (hN : p*(a-1)+a+2=Fintype.card ι)
    (hx : Function.Injective x)
    (hno : ∀ T : Finset ι, Fintype.card ι ≤ T.card + (p+a-1) →
      ¬ HasMobius (fun i : T => x i.val) (p^2))
    (V : Submodule K K[X][Y]) [Module.Finite K V]
    (hD : a*a ≤ finrank K V) (hdeg : ∀ P ∈ V, xdeg P ≤ a)
    (hb : ∀ P ∈ rowModule V, Band p a P)
    (hv : ∀ P ∈ rowModule V, ∀ i, P.evalEval (x i) (x i ^ p) = 0) :
    False := by
  classical
  have hy : Function.Injective fun i => x i ^ p := (frobenius K p).injective.comp hx
  obtain ⟨hlo,hhi⟩ := square_rank ha hp hN hx hy hD hdeg hb hv
  obtain ⟨b,hli,_,hs,_,hh⟩ := reduced_rows V hdeg
  have hpos (i) : 1 ≤ xdeg (b i) := Nat.pos_of_ne_zero (fun e =>
    hli.ne_zero i (band_no_constant ha hp hN hy hb hv _ (row_mem hs i) e))
  have ht (i) := hb _ (row_mem hs i)
  have hz (i) := hv _ (row_mem hs i)
  have hex : ∃ i, xdeg (b i) = 1 := by
    by_contra! h
    have h2 (i) (_ : i ∈ univ) : 2 ≤ xdeg (b i) := by
      have := h i
      have := hpos i
      omega
    have he := sum_le_sum h2
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at he
    rw [Nat.add_mul,Nat.one_mul] at hh
    have hm' := Nat.mul_le_mul_left (a-1) hhi
    nlinarith only [hm',hh,hD,he,ha,hlo,hhi,show a-1+1=a by omega]
  obtain ⟨j,hj⟩ := hex
  have hc := size_estimate ha hp
  obtain ⟨F,hf,hfx,hfy,hjF,hM⟩ := degree_one_factor hx hy
    (show p+a-1+1 < Fintype.card ι by omega) (hli.ne_zero j) hj
    (Nat.le_sub_one_of_lt (ht j).degree) (hz j)
  have hu := large_factor ha hp hN hx hD hdeg (fun _ h => hb _ (Submodule.subset_span h))
    (fun _ h => hv _ (Submodule.subset_span h)) hf hfx hM
  let s := univ.filter (fun i => F ∣ b i)
  have hds (i) (hi : i ∈ s) : F ∣ b i := (mem_filter.mp hi).2
  have hdt (i) (hi : i ∉ s) : ¬F ∣ b i := fun h =>
    hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hsmall := few_divisibles ha hp hN hx hno hf hfx hu hM
    (hli.comp (fun i : s => i.val) Subtype.val_injective)
    (fun i => ht i.val) (fun i => hds _ i.property)
  rw [Fintype.card_coe] at hsmall
  have hcount := divisor_rank s ⟨j,mem_filter.mpr ⟨mem_univ _,hjF⟩⟩ hli
    (fun i _ => (ht i).degree) hf.ne_zero hds
  have hmiss (i) (hi : i ∉ s) :
      Fintype.card ι + F.natDegree ≤ 2*(p+a-1) + F.natDegree*xdeg (b i) := by
    by_contra! h
    apply hdt i hi
    refine PaleyCurve.divides_of_many (s := rowZeros univ x (fun i => x i^p) F)
      (x := x) (y := fun i => x i^p) hf hfy.ne' hx.injOn
      (fun _ h => (mem_rowZeros.mp h).2) (fun k _ => hz i k) ?_
    change F.natDegree * xdeg (b i) + (b i).natDegree * xdeg F < _
    rw [hfx,mul_one]
    have := (ht i).degree
    omega
  obtain ⟨hpe,ra,hn,h5,h2,hes,het⟩ := degree_pattern ha hp hN
    (by rw [Fintype.card_fin]; exact hlo) (by rw [Fintype.card_fin]; exact hhi)
    s hsmall hcount (fun i => xdeg (b i)) hpos
    (by rw [Fintype.card_fin]; exact (Nat.add_le_add_right hD _).trans hh) hmiss
  subst p a
  obtain ⟨hf12,hband,hmarks,L,hfin,hl,hb',hd',hv',hn'⟩ := five_to_two hn hx hy hf hfx hfy
    hli ht hz s (univ \ s)
    (Finset.disjoint_left.mpr fun _ hi hi' => (mem_sdiff.mp hi').2 hi) h5 h2 hds hes
    (fun i hi => hdt i (mem_sdiff.mp hi).2) (fun i hi => het i (mem_sdiff.mp hi).2)
  exact quartic_contradiction hn hx hy hf hfx hf12 hband hmarks hl hb' hd' hv' hn'

end PaleySquare
