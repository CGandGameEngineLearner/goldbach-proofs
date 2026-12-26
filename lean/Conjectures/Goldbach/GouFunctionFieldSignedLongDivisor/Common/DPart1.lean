import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GouSafeMathlibImports
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Compat.Descent
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Compat.Counting
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Compat.FinalEstimate
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Compat.Regularity
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Compat.TraceMass

/- Resultant -/
section
open Polynomial Finset
open scoped Classical

namespace GFG

variable {F : Type} [Field F] {f g x y : F[X]} {m n : ℕ}

theorem res_pad (hf : f.Monic) (hg : g.natDegree ≤ n) :
    resultant f g f.natDegree n = resultant f g := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hg
  rw [hk,resultant_add_right_deg _ _ _ _ _ le_rfl,coeff_natDegree,hf,one_pow,one_mul]

theorem res_add (hf : f.Monic) (g a : F[X]) : resultant f (g+f*a) = resultant f g := by
  let n := max (g+f*a).natDegree (max g.natDegree (a.natDegree + f.natDegree))
  have h1 : (g+f*a).natDegree ≤ n := le_max_left _ _
  have h2 : g.natDegree ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : a.natDegree + f.natDegree ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  rw [← res_pad hf h1,← res_pad hf h2,resultant_add_mul_right _ _ _ _ _ h3 le_rfl]

theorem res_mul (hf : f.Monic) (x y : F[X]) :
    resultant f (x*y) = resultant f x * resultant f y := by
  rw [← res_pad hf (natDegree_mul_le (p := x) (q := y))]
  exact resultant_mul_right _ _ _ _ le_rfl

theorem res_prod (hf : f.Monic) (hg : g.Monic) (x : F[X]) :
    resultant (f*g) x = resultant f x * resultant g x := by
  rw [natDegree_mul hf.ne_zero hg.ne_zero,resultant_mul_left _ _ _ _ le_rfl]

theorem choose_two (m n : ℕ) :
    (m+n).choose 2 = m.choose 2 + n.choose 2 + m*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ,Nat.choose_succ_succ,ih]
    simp only [Nat.choose_one_right]
    ring

noncomputable def delta (f : F[X]) : F :=
  (-1)^f.natDegree.choose 2 * resultant f (derivative f)

theorem delta_mul (hf : f.Monic) (hg : g.Monic) :
    delta (f*g) = delta f * delta g * (resultant f g)^2 := by
  have h1 : resultant f (derivative (f*g)) =
      resultant f (derivative f) * resultant f g := by
    rw [derivative_mul,res_add hf,res_mul hf]
  have h2 : resultant g (derivative (f*g)) =
      resultant g f * resultant g (derivative g) := by
    rw [derivative_mul,add_comm,mul_comm (derivative f),res_add hg,res_mul hg]
  have he : ((-1:F)^(f.natDegree*g.natDegree))^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm _ 2,pow_mul,neg_one_sq,one_pow]
  unfold delta
  rw [res_prod hf hg,h1,h2,resultant_comm g f,Nat.mul_comm g.natDegree,
    natDegree_mul hf.ne_zero hg.ne_zero,choose_two,pow_add,pow_add]
  calc
    _ = ((-1:F)^(f.natDegree*g.natDegree))^2 *
        ((-1)^f.natDegree.choose 2 * resultant f (derivative f) *
          ((-1)^g.natDegree.choose 2 * resultant g (derivative g)) * (resultant f g)^2) := by ring
    _ = _ := by rw [he,one_mul]

theorem delta_eq_discr (hf : f.Monic) (hd : 0 < f.degree) :
    delta f = f.discr := by
  have he := resultant_deriv hd
  rw [res_pad hf (natDegree_derivative_le _),hf,mul_one,← Nat.choose_two_right] at he
  rw [delta, he,← mul_assoc,← sq, ← pow_mul,Nat.mul_comm _ 2,pow_mul,neg_one_sq,one_pow,one_mul]

variable [Fintype F]

theorem delta_ne_iff (hf : f.Monic) : delta f ≠ 0 ↔ Squarefree f := by
  rw [← PerfectField.separable_iff_squarefree]
  unfold delta Separable
  simp [mul_eq_zero,resultant_eq_zero_iff,hf.ne_zero]

noncomputable def quad (a : F) : ℝ := (quadraticChar F a : ℤ)

theorem quad_mul (a b : F) : quad (a*b) = quad a * quad b := by
  simp only [quad,map_mul, Int.cast_mul]

theorem quad_zero : quad (0:F) = 0 := by simp [quad]

theorem quad_one : quad (1:F) = 1 := by simp [quad]

theorem quad_square {a : F} (ha : a ≠ 0) : quad (a^2) = 1 := by
  rw [quad,quadraticChar_sq_one' ha,Int.cast_one]

theorem delta_character (hf : f.Monic) (hg : g.Monic) (hc : IsCoprime f g) :
    quad (delta (f*g)) = quad (delta f) * quad (delta g) := by
  rw [delta_mul hf hg,quad_mul,quad_square (resultant_ne_zero _ _ hc),mul_one,quad_mul]

end GFG
end

/- Frobenius -/
section
open Polynomial Finset
open scoped Classical

namespace GFG

variable {K F : Type} [Field K] [Field F] {n : ℕ}

theorem map_delta (φ : F →+* K) (f : F[X]) : φ (delta f) = delta (f.map φ) := by
  unfold delta
  rw [map_mul,map_pow,map_neg,map_one,derivative_map, natDegree_map_eq_of_injective φ.injective,
    natDegree_map_eq_of_injective φ.injective,resultant_map_map]

theorem delta_linear (a : K) : delta (X-C a) = 1 := by
  simp [delta]

theorem delta_roots (v : Fin n → K) :
    delta (∏ i, (X - C (v i))) = (Matrix.vandermonde v).det ^ 2 := by
  induction n with
  | zero => simp [delta]
  | succ n ih =>
    let u : Fin n → K := fun i => v i.succ
    let P := ∏ i, (X - C (u i))
    have hP : P.Monic := monic_prod_X_sub_C u univ
    have he : resultant (X-C (v 0)) P ^ 2 = (∏ i, (u i - v 0))^2 := by
      rw [natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ le_rfl]
      unfold P
      rw [eval_prod,← prod_pow,← prod_pow]
      apply prod_congr rfl
      intro i _
      rw [eval_sub,eval_X,eval_C,sub_sq_comm]
    rw [Fin.prod_univ_succ]
    change delta ((X - C (v 0))*P) = _
    rw [delta_mul (monic_X_sub_C _) hP, delta_linear,one_mul,he]
    have hp : delta P = (Matrix.vandermonde u).det ^ 2 := ih u
    rw [hp,Matrix.det_vandermonde, Matrix.det_vandermonde,
      Fin.prod_univ_succ (fun i : Fin (n+1) => ∏ j ∈ Ioi i, (v j-v i)),Fin.prod_Ioi_zero]
    simp_rw [Fin.prod_Ioi_succ]
    rw [mul_pow,mul_comm]

theorem det_rotate (σ : K →+* K) (x : Fin n → K)
    (he : ∀ i, σ (x i) = x (finRotate n i)) :
    σ (Matrix.vandermonde x).det = (-1)^(n-1) * (Matrix.vandermonde x).det := by
  have h : σ.mapMatrix (Matrix.vandermonde x) =
      (Matrix.vandermonde x).submatrix (finRotate n) id := by
    ext i j
    change σ (x i ^ j.val) = x (finRotate n i) ^ j.val
    rw [map_pow, he]
  rw [RingHom.map_det,h,Matrix.det_permute,sign_finRotate]
  simp

theorem rotate_orbit {M : Type} [Monoid M] (σ : M) (h : orderOf σ = n)
    (i : Fin n) : σ * σ ^ i.val = σ ^ (finRotate n i).val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [finRotate_apply,Fin.val_add_one,← pow_succ']
    split
    · rename_i he
      rw [he,Fin.val_last,← h,pow_orderOf_eq_one,pow_zero]
    · rfl

theorem product_linear {f : K[X]} (hf : f.Monic) (hd : f.natDegree = n)
    (x : Fin n → K) (hi : Function.Injective x) (hr : ∀ i, f.IsRoot (x i)) :
    f = ∏ i, (X - C (x i)) := by
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C x univ) hf
  · apply prod_dvd_of_coprime
    · intro i _ j _ hij
      exact isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hi.ne hij)))
    · exact fun i _ => dvd_iff_isRoot.mpr (hr i)
  · rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _),hd]
    simp

variable [Fintype F] {p : F[X]} [Fact (Irreducible p)]

theorem root_orbit (hp : p.Monic) :
    ∃ x : Fin p.natDegree → AdjoinRoot p, Function.Injective x ∧
      (∀ i, x i ^ Fintype.card F = x (finRotate p.natDegree i)) ∧
      (∀ i, x i = (FiniteField.frobeniusAlgHom F (AdjoinRoot p) ^ i.val) (AdjoinRoot.root p)) ∧
      p.map (algebraMap F (AdjoinRoot p)) = ∏ i, (X-C (x i)) := by
  let : Module.Finite F (AdjoinRoot p) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hp.ne_zero).basis
  let : Finite (AdjoinRoot p) := Module.finite_of_finite F
  let σ := FiniteField.frobeniusAlgHom F (AdjoinRoot p)
  have ho : orderOf σ = p.natDegree := by
    rw [show σ = FiniteField.frobeniusAlgHom F (AdjoinRoot p) by rfl,
      FiniteField.orderOf_frobeniusAlgHom,(AdjoinRoot.powerBasis hp.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]
  let x := fun i : Fin p.natDegree => (σ ^ i.val) (AdjoinRoot.root p)
  have hi : Function.Injective x := by
    intro i j he
    have h : σ ^ i.val = σ ^ j.val := AdjoinRoot.algHom_ext he
    exact Fin.ext (pow_injOn_Iio_orderOf (x := σ)
      (ho.symm ▸ i.isLt) (ho.symm ▸ j.isLt) h)
  refine ⟨x,hi,?_,fun _ => rfl,?_⟩
  · intro i
    change (σ * σ ^ i.val) _ = _
    rw [rotate_orbit σ ho]
  · apply product_linear (hp.map _) (natDegree_map _) x hi
    intro i
    rw [IsRoot,eval_map_algebraMap]
    unfold x
    rw [aeval_algHom_apply,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,map_zero]

theorem quad_of_rotate [Algebra F K] {a : F} {b : K} {m : ℕ}
    (ho : ringChar F ≠ 2) (hb : b ≠ 0) (hd : algebraMap F K a = b^2)
    (he : b ^ Fintype.card F = (-1)^m * b) :
    quad a = (-1)^m := by
  have hq : 2*(Fintype.card F / 2) + 1 = Fintype.card F := by
    have h := FiniteField.odd_card_of_char_ne_two ho
    omega
  have ha : a ≠ 0 := fun h => (pow_ne_zero 2 hb) (hd.symm.trans (by rw [h,map_zero]))
  have hx : a ^ (Fintype.card F / 2) = (-1)^m := by
    apply (algebraMap F K).injective
    rw [map_pow,hd,map_pow,map_neg,map_one]
    apply mul_right_cancel₀ hb
    rw [← pow_mul,← pow_succ,hq,he]
  rw [quad,quadraticChar_eq_pow_of_char_ne_two ho ha,hx]
  rcases Nat.even_or_odd m with hm|hm
  · simp [hm.neg_one_pow]
  · have h1 : (-1:F) ≠ 1 := by
      intro h
      apply Ring.two_ne_zero ho
      rw [← one_add_one_eq_two]
      exact neg_eq_iff_add_eq_zero.mp h
    simp [hm.neg_one_pow,h1]

theorem delta_irred (ho : ringChar F ≠ 2) (hp : p.Monic) :
    quad (delta p) = (-1)^(p.natDegree-1) := by
  obtain ⟨x,hi,he,_,hd⟩ := root_orbit hp
  let σ : AdjoinRoot p →+* AdjoinRoot p :=
    (FiniteField.frobeniusAlgHom F (AdjoinRoot p)).toRingHom
  refine quad_of_rotate ho (Matrix.det_vandermonde_ne_zero_iff.mpr hi) ?_ ?_
  · rw [map_delta,hd,delta_roots]
  · exact det_rotate σ x he

end GFG
end

/- Base -/
section
open Polynomial

namespace GFG

variable {F : Type} [Field F]

noncomputable def polyOf (n : ℕ) (a : Fin n → F) : F[X] :=
  ∑ i : Fin n, monomial i.1 (a i)

noncomputable def monicOf (n : ℕ) (a : Fin n → F) : F[X] :=
  X ^ n + polyOf n a

theorem polyOf_inj (n : ℕ) : Function.Injective (polyOf (F := F) n) := by
  intro a b hab
  apply (degreeLTEquiv F n).symm.injective
  exact Subtype.ext hab

theorem monicOf_inj (n : ℕ) : Function.Injective (monicOf (F := F) n) := by
  intro a b hab
  exact polyOf_inj n (add_left_cancel hab)

theorem exists_polyOf {n : ℕ} {p : F[X]} :
    (∃ a : Fin n → F, polyOf n a = p) ↔ p.degree < ↑n := by
  constructor
  · rintro ⟨a, rfl⟩
    exact mem_degreeLT.mp ((degreeLTEquiv F n).symm a).property
  · intro hp
    let x : degreeLT F n := ⟨p, mem_degreeLT.mpr hp⟩
    exact ⟨degreeLTEquiv F n x,
      congrArg Subtype.val ((degreeLTEquiv F n).symm_apply_apply x)⟩

theorem exists_monicOf {n : ℕ} {p : F[X]} :
    (∃ a : Fin n → F, monicOf n a = p) ↔ IsMonicOfDegree p n := by
  let e := (monicEquivDegreeLT (R := F) n).trans (degreeLTEquiv F n).toEquiv
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨(e.symm a).property.2, (e.symm a).property.1⟩
  · intro hp
    let x : {p : F[X] // p.Monic ∧ p.natDegree = n} := ⟨p, hp.monic, hp.natDegree_eq⟩
    exact ⟨e x, congrArg Subtype.val (e.symm_apply_apply x)⟩

variable (F) [Fintype F]

noncomputable def box (n : ℕ) : Finset F[X] := by
  classical
  exact (Finset.univ : Finset (Fin n → F)).image (polyOf n)

noncomputable def M (n : ℕ) : Finset F[X] := by
  classical
  exact (Finset.univ : Finset (Fin n → F)).image (monicOf n)

variable {F}

@[simp] theorem mem_box {p : F[X]} {n : ℕ} : p ∈ box F n ↔ p.degree < ↑n := by
  classical
  simp only [box, Finset.mem_image, Finset.mem_univ, true_and, exists_polyOf]

@[simp] theorem mem_M {p : F[X]} {n : ℕ} : p ∈ M F n ↔ IsMonicOfDegree p n := by
  classical
  simp only [M, Finset.mem_image, Finset.mem_univ, true_and, exists_monicOf]

@[simp] theorem card_M (F : Type) [Field F] [Fintype F] (n : ℕ) :
    (M F n).card = Fintype.card F ^ n := by
  classical
  rw [M, Finset.card_image_of_injective _ (monicOf_inj _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]

@[simp] theorem card_box (F : Type) [Field F] [Fintype F] (n : ℕ) :
    (box F n).card = Fintype.card F ^ n := by
  classical
  rw [box, Finset.card_image_of_injective _ (polyOf_inj _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]

@[simp] theorem box_zero (F : Type) [Field F] [Fintype F] : box F 0 = {0} := by
  classical
  ext p
  simp [mem_box, degree_eq_bot]

@[simp] theorem M_zero (F : Type) [Field F] [Fintype F] : M F 0 = {1} := by
  classical
  ext p
  simp

end GFG
end

/- Weights -/
section
open Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace GFG

variable {K : Type} [Field K]
variable {p f : K[X]} {k n : ℕ}

noncomputable def L (f : K[X]) : ℝ :=
  if h : ∃ (p : K[X]) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f=p^k then
    ((Classical.choose h).natDegree : ℝ) else 0

noncomputable def mu (f : K[X]) : ℝ :=
  if Squarefree f then (-1 : ℝ) ^ (normalizedFactors f).card else 0

theorem power_unique {q : K[X]} {a : ℕ}
    (hp : p.Monic) (hi : Irreducible p) (hk : 0 < k)
    (hq : q.Monic) (hj : Irreducible q) (he : p ^ k = q ^ a) : p = q := by
  have hd : p ∣ q ^ a := he ▸ dvd_pow_self p hk.ne'
  exact eq_of_monic_of_associated hp hq (hi.associated_of_dvd hj (hi.prime.dvd_of_dvd_pow hd))

theorem L_power (hp : p.Monic) (hi : Irreducible p) (hk : 0 < k) :
    L (p^k) = p.natDegree := by
  have hex : ∃ (r : K[X]) (e : ℕ), r.Monic ∧ Irreducible r ∧ 0 < e ∧ p^k=r^e :=
    ⟨p, k, hp, hi, hk, rfl⟩
  rw [L, dite_eq_left hex]
  obtain ⟨a,hm,hj,_,he⟩ := Classical.choose_spec hex
  rw [← power_unique hp hi hk hm hj he]

theorem L_cases (f : K[X]) :
    L f = 0 ∨ ∃ (p : K[X]) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧
      f = p ^ k ∧ L f = p.natDegree := by
  by_cases h : ∃ (p : K[X]) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f = p ^ k
  · obtain ⟨p,k,hm,hi,hk,rfl⟩ := h
    exact Or.inr ⟨p,k,hm,hi,hk,rfl,L_power hm hi hk⟩
  · exact Or.inl (dite_eq_right h)

theorem L_nonneg (f : K[X]) : 0 ≤ L f := by
  rcases L_cases f with h | ⟨p,_,_,_,_,_,h⟩
  · exact h.ge
  · rw [h]
    positivity

theorem L_le (f : K[X]) : L f ≤ f.natDegree := by
  rcases L_cases f with h | ⟨p,k,hp,_,hk,rfl,h⟩
  · rw [h]
    positivity
  · rw [h]
    exact Nat.cast_le.mpr (natDegree_le_of_dvd (dvd_pow_self p hk.ne') (pow_ne_zero k hp.ne_zero))

theorem mu_abs (f : K[X]) : |mu f| ≤ 1 := by
  unfold mu
  split <;> simp [abs_pow]

theorem mu_eq (hf : f.Monic) : mu f =
    if Squarefree f then (-1 : ℝ) ^ Set.ncard {p : K[X] | p.Monic ∧ Irreducible p ∧ p ∣ f}
    else 0 := by
  have he : {p : K[X] | p.Monic ∧ Irreducible p ∧ p ∣ f} =
      (↑(normalizedFactors f).toFinset : Set K[X]) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_normalizedFactors_iff hf.ne_zero, and_left_comm]
  rw [mu, he, Set.ncard_coe_finset]
  split
  · rename_i hs
    rw [Multiset.toFinset_card_of_nodup ((squarefree_iff_nodup_normalizedFactors hf.ne_zero).mp hs)]
  · rfl

theorem L_finsum (f : K[X]) :
    L f = ∑ᶠ p : K[X], if p.Monic ∧ Irreducible p ∧ ∃ k : ℕ, 0 < k ∧ f = p ^ k
      then (p.natDegree : ℝ) else 0 := by
  by_cases h : ∃ (p : K[X]) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f = p ^ k
  · obtain ⟨p,k,hp,hi,hk,rfl⟩ := h
    rw [L_power hp hi hk, finsum_eq_single _ p]
    · rw [ite_eq_left ⟨hp,hi,k,hk,rfl⟩]
    · intro q hne
      apply ite_eq_right
      rintro ⟨hq,hj,a,_,e⟩
      exact hne (power_unique hp hi hk hq hj e).symm
  · rw [L,dite_eq_right h]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro p
    exact ite_eq_right fun ⟨hp,hi,k,hk,e⟩ => h ⟨p,k,hp,hi,hk,e⟩

theorem powerset_cancel {α : Type} [DecidableEq α] (S : Finset α) (w : α → ℝ) :
    (∑ᶠ p, if S = {p} then w p else 0) =
    -(∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∑ p ∈ T, w p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp _ =>
    rw [finsum_eq_single _ p, Finset.sum_powerset_insert hp, ← Finset.sum_add_distrib]
    · have he : insert p s = ({p} : Finset α) ↔ s = ∅ := by
        constructor
        · intro h
          simpa [hp] using congrArg Finset.card h
        · rintro rfl
          rfl
      simp only [he]
      have hs : (∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card) = if s = ∅ then 1 else 0 := by
        exact_mod_cast (Finset.sum_powerset_neg_one_pow_card (x := s))
      calc
        _ = -((∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card) * -w p) := by
          rw [hs]
          split <;> simp
        _ = _ := by
          rw [Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro T hT
          have ht : p ∉ T := fun h => hp (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem ht, Finset.sum_insert ht, pow_succ]
          ring
    · intro x hx
      apply ite_eq_right
      intro h
      have hm : p ∈ ({x} : Finset α) := h ▸ Finset.mem_insert_self p s
      exact hx (Finset.mem_singleton.mp hm).symm

theorem L_divisors (hf : f.Monic) :
    L f = -(∑ᶠ C : K[X], if C.Monic ∧ C ∣ f then mu C * C.natDegree else 0) := by
  let S := (normalizedFactors f).toFinset
  have mem (P : Polynomial K) : P ∈ S ↔ Irreducible P ∧ P.Monic ∧ P ∣ f :=
    Multiset.mem_toFinset.trans (Polynomial.mem_normalizedFactors_iff hf.ne_zero)
  have prodF : (normalizedFactors f).prod = f :=
    (prod_normalizedFactors_eq hf.ne_zero).trans hf.normalize_eq_self
  have power (P : Polynomial K) :
      (P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P^a) ↔ S = {P} := by
    constructor
    · rintro ⟨hm, hi, a, ha, he⟩
      unfold S
      rw [he, normalizedFactors_of_irreducible_pow hi, hm.normalize_eq_self,
        Multiset.toFinset_replicate, ite_eq_right ha.ne']
    · intro hs
      have hP := (mem P).mp (by rw [hs]; exact Finset.mem_singleton_self _)
      have hr : normalizedFactors f = Multiset.replicate (normalizedFactors f).card P := by
        apply Multiset.eq_replicate_of_mem
        intro Q hQ
        have ht : Q ∈ S := Multiset.mem_toFinset.mpr hQ
        rwa [hs, Finset.mem_singleton] at ht
      have hn := ((Multiset.toFinset_eq_singleton_iff _ _).mp hs).1
      refine ⟨hP.2.1, hP.1, _, Nat.pos_of_ne_zero hn, prodF.symm.trans ?_⟩
      exact (congrArg Multiset.prod hr).trans (Multiset.prod_replicate _ _)
  have lhs : L f = ∑ᶠ P, if S = {P} then (P.natDegree : ℝ) else 0 := by
    rw [L_finsum]
    simp only [power]
  rw [lhs, powerset_cancel]
  congr 1
  let D := fun T : Finset (Polynomial K) => ∏ P ∈ T, P
  have eqD (T) : D T = T.val.prod := by
    simp only [D, Finset.prod_eq_multiset_prod, Multiset.map_id']
  have fac (T) (hT : T ∈ S.powerset) : normalizedFactors (D T) = T.val := by
    have h (P) (hp : P ∈ T) := (mem P).mp (Finset.mem_powerset.mp hT hp)
    rw [eqD, normalizedFactors_prod_eq _ (fun P hp => (h P hp).1)]
    exact (Multiset.map_congr rfl (fun P hp => (h P hp).2.1.normalize_eq_self)).trans
      (Multiset.map_id' _)
  have inj : Set.InjOn D ↑S.powerset := by
    intro T hT U hU he
    apply Finset.val_inj.mp
    rw [← fac T hT, ← fac U hU, he]
  symm
  rw [finsum_eq_sum_of_support_subset _ (s := S.powerset.image D), Finset.sum_image inj]
  · apply Finset.sum_congr rfl
    intro T hT
    have h (P) (hp : P ∈ T) := (mem P).mp (Finset.mem_powerset.mp hT hp)
    have hm : (D T).Monic := monic_prod_of_monic T _ (fun P hp => (h P hp).2.1)
    have hd : D T ∣ f := by
      rw [dvd_iff_normalizedFactors_le_normalizedFactors hm.ne_zero hf.ne_zero, fac T hT,
        Multiset.le_iff_subset T.nodup]
      exact fun P hp => Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hT hp)
    have hs : Squarefree (D T) := by
      rw [squarefree_iff_nodup_normalizedFactors hm.ne_zero, fac T hT]
      exact T.nodup
    have deg : (D T).natDegree = ∑ P ∈ T, P.natDegree :=
      natDegree_prod_of_monic T _ (fun P hp => (h P hp).2.1)
    rw [ite_eq_left (show (D T).Monic ∧ D T ∣ f from ⟨hm, hd⟩)]
    unfold mu
    rw [ite_eq_left hs, fac T hT, deg, Nat.cast_sum]
    rfl
  · intro C hC
    have hc : C.Monic ∧ C ∣ f := by
      by_contra ht
      exact hC (ite_eq_right ht)
    have hs : Squarefree C := by
      by_contra ht
      apply hC
      simp [mu, ht]
    have nd := (squarefree_iff_nodup_normalizedFactors hc.1.ne_zero).mp hs
    refine Finset.mem_image.mpr ⟨(normalizedFactors C).toFinset, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro P hp
      exact Multiset.mem_toFinset.mpr (Multiset.subset_of_le
        ((dvd_iff_normalizedFactors_le_normalizedFactors hc.1.ne_zero hf.ne_zero).mp hc.2)
        (Multiset.mem_toFinset.mp hp))
    · rw [eqD, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr nd,
        prod_normalizedFactors_eq hc.1.ne_zero, hc.1.normalize_eq_self]

open Finset

theorem prime_deg_sum {N : K[X]} (hN : N.Monic) :
    (∑ p ∈ (normalizedFactors N).toFinset, (p.natDegree : ℝ)) ≤ N.natDegree := by
  let s := (normalizedFactors N).toFinset
  have hm : ∀ p ∈ s, p.Monic := by
    intro p h
    exact ((Polynomial.mem_normalizedFactors_iff hN.ne_zero).mp
      (Multiset.mem_toFinset.mp h)).2.1
  have hd : (∏ p ∈ s, p) ∣ N := by
    have he := Multiset.prod_dvd_prod_of_le (Multiset.dedup_le (normalizedFactors N))
    rw [prod_normalizedFactors_eq hN.ne_zero, hN.normalize_eq_self] at he
    simpa only [s, Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val] using he
  have hl := natDegree_le_of_dvd hd hN.ne_zero
  rw [natDegree_prod_of_monic s _ hm] at hl
  exact_mod_cast hl

variable [Fintype K]

theorem bad_weight {N : K[X]} (hN : N.Monic) (n : ℕ) :
    (∑ f ∈ M K n with ¬ IsCoprime f N, L f) ≤ N.natDegree := by
  let s := (normalizedFactors N).toFinset
  let P := fun p : K[X] => p ^ (n / p.natDegree)
  let t := (M K n).filter (fun f => ¬ IsCoprime f N)
  have major (f : K[X]) (hf : f ∈ t) :
      L f ≤ ∑ p ∈ s, if P p = f then (p.natDegree : ℝ) else 0 := by
    rcases L_cases f with h | ⟨p,k,hp,hi,_,rfl,h⟩
    · rw [h]
      exact sum_nonneg fun _ _ => by split <;> positivity
    obtain ⟨hm,hc⟩ := mem_filter.mp hf
    have hd : p ∣ N := by
      by_contra hn
      exact hc (hi.coprime_iff_not_dvd.mpr hn).pow_left
    have hs : p ∈ s := Multiset.mem_toFinset.mpr
      ((Polynomial.mem_normalizedFactors_iff hN.ne_zero).mpr ⟨hi,hp,hd⟩)
    have he : P p = p ^ k := by
      unfold P
      rw [← (mem_M.mp hm).natDegree_eq, natDegree_pow, Nat.mul_comm, Nat.mul_div_cancel_left _ hi.natDegree_pos]
    refine le_trans ?_ (single_le_sum (f := fun r => if P r = p ^ k then (r.natDegree : ℝ)
      else 0) (fun _ _ => by split <;> positivity) hs)
    rw [h, ite_eq_left he]
  calc
    _ ≤ ∑ f ∈ t, ∑ p ∈ s, if P p = f then (p.natDegree : ℝ) else 0 := sum_le_sum major
    _ ≤ ∑ p ∈ s, (p.natDegree : ℝ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro p _
      rw [sum_ite_eq]
      split <;> simp
    _ ≤ _ := prime_deg_sum hN

theorem bad_original {N : K[X]} (hN : IsMonicOfDegree N (n+1)) :
    |(∑ f ∈ M K n, L f * L (N-f)) - (∑ f ∈ M K n with IsCoprime f N, L f * L (N-f))| ≤
      ((n:ℝ)+1)^2 := by
  rw [← sum_filter_add_sum_filter_not (M K n) (fun f => IsCoprime f N)
    (fun f => L f * L (N-f)), add_sub_cancel_left]
  rw [abs_of_nonneg (sum_nonneg fun f _ => mul_nonneg (L_nonneg _) (L_nonneg _))]
  calc
    _ ≤ ∑ f ∈ M K n with ¬ IsCoprime f N, L f * (N.natDegree : ℝ) := by
      apply sum_le_sum
      intro f hf
      apply mul_le_mul_of_nonneg_left _ (L_nonneg _)
      have hd := hN.sub (show f.natDegree < n+1 by
        rw [(mem_M.mp (mem_filter.mp hf).1).natDegree_eq]; omega)
      exact (L_le (N-f)).trans (by rw [hd.natDegree_eq,hN.natDegree_eq])
    _ ≤ (N.natDegree : ℝ) * N.natDegree := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (bad_weight hN.monic n) (by positivity)
    _ = _ := by rw [hN.natDegree_eq, Nat.cast_succ, sq]

theorem L_degree_sum (hf : IsMonicOfDegree f n) :
    L f = -(∑ j ∈ range (n+1), (j:ℝ) * ∑ c ∈ M K j with c ∣ f, mu c) := by
  let s := (range (n+1)).biUnion (M K)
  have hh : (↑(range (n+1)) : Set ℕ).PairwiseDisjoint (M K) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun c hi hj => hij ?_
    exact (mem_M.mp hi).natDegree_eq.symm.trans (mem_M.mp hj).natDegree_eq
  rw [L_divisors hf.monic, finsum_eq_sum_of_support_subset _ (s := s)]
  · unfold s
    rw [sum_biUnion hh]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro c hc
    have hm := mem_M.mp hc
    simp only [hm.monic, true_and, hm.natDegree_eq, mul_ite, mul_zero, mul_comm (mu c)]
  · intro c hc
    have h : c.Monic ∧ c ∣ f := by
      by_contra hn
      exact hc (ite_eq_right hn)
    have hle := natDegree_le_of_dvd h.2 hf.ne_zero
    rw [hf.natDegree_eq] at hle
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hle),mem_M.mpr ⟨rfl,h.1⟩⟩

end GFG
end

/- Pellet -/
section
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

namespace GFG

variable {F : Type} [Field F] [Fintype F] {f g : F[X]}

theorem delta_factors (ho : ringChar F ≠ 2) (s : Multiset F[X])
    (hv : ∀ p ∈ s, Irreducible p ∧ p.Monic) (hs : Squarefree s.prod) :
    quad (delta s.prod) = (-1)^s.prod.natDegree * (-1)^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [delta,quad_one]
  | cons p t ih =>
    obtain ⟨hp,hm⟩ := hv p (Multiset.mem_cons_self _ _)
    have : Fact (Irreducible p) := ⟨hp⟩
    have ht : ∀ q ∈ t, Irreducible q ∧ q.Monic :=
      fun q h => hv q (Multiset.mem_cons_of_mem h)
    have htm : t.prod.Monic := by
      simpa only [Multiset.map_id'] using
        monic_multiset_prod_of_monic t (fun x => x) (fun q h => (ht q h).2)
    rw [Multiset.prod_cons,squarefree_mul_iff] at hs
    have he : (-1:ℝ)^(p.natDegree-1) = (-1)^p.natDegree * (-1) := by
      rw [← pow_succ,show p.natDegree + 1 = p.natDegree - 1 + 2 by
        have := hp.natDegree_pos; omega,pow_add,neg_one_sq,mul_one]
    rw [Multiset.prod_cons,Multiset.card_cons,delta_character hm htm hs.1.isCoprime,
      delta_irred ho hm,he,ih ht hs.2.2,natDegree_mul hm.ne_zero htm.ne_zero,pow_add,pow_succ]
    ring

theorem pellet (ho : ringChar F ≠ 2) (hf : f.Monic) :
    mu f = (-1)^f.natDegree * quad (delta f) := by
  by_cases hs : Squarefree f
  · have prodF : (normalizedFactors f).prod = f :=
      (prod_normalizedFactors_eq hf.ne_zero).trans hf.normalize_eq_self
    have hv : ∀ p ∈ normalizedFactors f, Irreducible p ∧ p.Monic := by
      intro p hp
      obtain ⟨hi,hm,_⟩ := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp hp
      exact ⟨hi,hm⟩
    have hd := delta_factors ho _ hv (prodF.symm ▸ hs)
    rw [prodF] at hd
    rw [mu,ite_eq_left hs,hd,← mul_assoc,← sq,← pow_mul,Nat.mul_comm _ 2,pow_mul,neg_one_sq,
      one_pow,one_mul]
  · have he := not_ne_iff.mp (mt (delta_ne_iff hf).mp hs)
    rw [mu,ite_eq_right hs,he,quad_zero,mul_zero]

theorem pellet_discr (ho : ringChar F ≠ 2) (hf : f.Monic) (hd : 0 < f.degree) :
    mu f = (-1)^f.natDegree * quad f.discr := by
  rw [pellet ho hf,delta_eq_discr hf hd]

theorem mu_mul (ho : ringChar F ≠ 2) (hf : f.Monic) (hg : g.Monic)
    (hc : IsCoprime f g) : mu (f*g) = mu f * mu g := by
  rw [pellet ho (hf.mul hg),delta_character hf hg hc,natDegree_mul hf.ne_zero hg.ne_zero,
    pow_add,pellet ho hf,pellet ho hg]
  ring

end GFG
end

/- RootLabels -/
section
open Finset Polynomial
open scoped Classical
namespace GFGStep
noncomputable section
open GFG TgfqtShortProof Dwork TgfqtShortProof.Toric
open Table Descent Equiv
namespace Label

variable {K : Type} [Field K] [Fintype K]
variable {p : ℕ} [Fact p.Prime] {n d : ℕ} [Algebra K (Bar p)]
variable {f : K[X]} {x : Fin n → Bar p} {σ : Perm (Fin n)}

def factor (x : Fin n → Bar p) := ∏ i, (X - C (x i))
def labels (p n : ℕ) [Fact p.Prime] [Algebra K (Bar p)] (f : K[X]) :=
  (Fintype.piFinset (fun _ : Fin n => (f.rootSet (Bar p)).toFinset)).filter fun x =>
    f.map (algebraMap K (Bar p)) = factor x

omit [Fintype K] in
theorem cover (he : f.map (algebraMap K (Bar p)) = factor x) (y : Bar p) :
    aeval y f = 0 ↔ ∃ i, x i = y := by
  rw [← eval_map_algebraMap,he,factor,eval_prod,Finset.prod_eq_zero_iff]
  simp [sub_eq_zero,eq_comm]

omit [Fintype K] in
theorem mem_labels (hf : f.Monic) :
    x ∈ labels p n f ↔ f.map (algebraMap K (Bar p)) = factor x := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  refine Fintype.mem_piFinset.mpr (fun i => Set.mem_toFinset.mpr ?_)
  exact (mem_rootSet_of_ne hf.ne_zero).mpr ((cover h _).mpr ⟨i,rfl⟩)

omit [Fintype K] in
theorem discriminant (he : f.map (algebraMap K (Bar p)) = factor x) :
    algebraMap K (Bar p) (delta f) = (Matrix.vandermonde x).det ^ 2 := by
  rw [map_delta,he,factor,delta_roots]

theorem injective_iff (hf : f.Monic) (he : f.map (algebraMap K (Bar p)) = factor x) :
    Function.Injective x ↔ Squarefree f := by
  rw [← Matrix.det_vandermonde_ne_zero_iff,← delta_ne_iff hf,
    ← map_ne_zero (algebraMap K (Bar p)),discriminant he,pow_ne_zero_iff (by decide : 2 ≠ 0)]

theorem some_label (hf : f.Monic) (hd : f.natDegree = n) (hs : Squarefree f) :
    (labels p n f).Nonempty := by
  have hc : Fintype.card (f.rootSet (Bar p)) = n :=
    (card_rootSet_eq_natDegree (PerfectField.separable_iff_squarefree.mpr hs)
      (IsAlgClosed.splits _)).trans hd
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).val,(mem_labels hf).mpr ?_⟩
  apply product_linear (hf.map _) ((natDegree_map _).trans hd) _ (Subtype.val_injective.comp e.injective)
  intro i
  rw [IsRoot,eval_map_algebraMap]
  exact (mem_rootSet_of_ne hf.ne_zero).mp (e i).property

omit [Fintype K] in
theorem permute {y : Fin n → Bar p} (he : f.map (algebraMap K (Bar p)) = factor x)
    (hi : Function.Injective y) (hy : ∀ i, aeval (y i) f = 0) :
    ∃ σ : Perm (Fin n), ∀ i, x (σ i) = y i := by
  choose t ht using fun i => (cover he (y i)).mp (hy i)
  have hinj : Function.Injective t := fun i j hij =>
    hi ((ht i).symm.trans ((congrArg x hij).trans (ht j)))
  exact ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.mp hinj),ht⟩

theorem labels_card (hf : f.Monic) (hd : f.natDegree = n) (hs : Squarefree f) :
    (labels p n f).card = Fintype.card (Perm (Fin n)) := by
  obtain ⟨x,hx⟩ := some_label (p:=p) hf hd hs
  have he := (mem_labels hf).mp hx
  have hi := (injective_iff hf he).mpr hs
  symm
  rw [← card_univ]
  apply card_bij (fun σ _ i => x (σ i))
  · intro σ _
    rw [mem_labels hf,he,factor,factor]
    exact (Equiv.prod_comp σ (fun i => X - C (x i))).symm
  · intro σ _ τ _ he
    exact Equiv.ext (fun i => hi (congrFun he i))
  intro y hy
  have h := (mem_labels hf).mp hy
  obtain ⟨σ,hσ⟩ := permute he ((injective_iff hf h).mpr hs) fun i => (cover h _).mpr ⟨i,rfl⟩
  exact ⟨σ,mem_univ _,funext hσ⟩

variable (hc : Fintype.card K = p^d)

include hc in
theorem turn_exists (he : f.map (algebraMap K (Bar p)) = factor x)
    (hi : Function.Injective x) : ∃ σ, invariant σ (p^d) x := by
  let g := FiniteField.frobeniusAlgHom K (Bar p)
  have h (i) : g (x i) = x i ^ (p^d) := by rw [← hc];rfl
  obtain ⟨σ,hσ⟩ := permute he (g.injective.comp hi) (by
    intro i
    change aeval (g (x i)) f = 0
    rw [aeval_algHom_apply,(cover he _).mpr ⟨i,rfl⟩,map_zero])
  exact ⟨σ,fun i => (hσ i).trans (h i)⟩

def parity (σ : Perm (Fin n)) : ℝ := ((Perm.sign σ : ℤ) : ℝ)

include hc in
theorem turn_sign (ho : ringChar K ≠ 2) (he : f.map (algebraMap K (Bar p)) = factor x)
    (hi : Function.Injective x) (hσ : invariant σ (p^d) x) :
    parity σ = GFG.quad (GFG.delta f) := by
  let g := (FiniteField.frobeniusAlgHom K (Bar p)).toRingHom
  have hm : g.mapMatrix (Matrix.vandermonde x) =
      (Matrix.vandermonde x).submatrix σ id := by
    ext i j
    change g (x i ^ j.val) = x (σ i) ^ j.val
    rw [map_pow,hσ,← hc];rfl
  have ha : (Matrix.vandermonde x).det ^ Fintype.card K =
      ((Perm.sign σ : ℤ) : Bar p) * (Matrix.vandermonde x).det := by
    change g (Matrix.vandermonde x).det = _
    rw [RingHom.map_det,hm,Matrix.det_permute]
  have hn := Matrix.det_vandermonde_ne_zero_iff.mpr hi
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h
  · rw [parity,h]
    symm
    simpa using quad_of_rotate (m:=0) ho hn (discriminant he) (by simpa [h] using ha)
  rw [parity,h]
  symm
  simpa using quad_of_rotate (m:=1) ho hn (discriminant he) (by simpa [h] using ha)

theorem abs_parity (σ : Perm (Fin n)) : |parity σ| = 1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [parity,h]

def weight (d : ℕ) (x : Fin n → Bar p) :=
  ∑ σ : Perm (Fin n), if invariant σ (p^d) x then parity σ else 0

theorem repeated (d : ℕ) (hn : ¬Function.Injective x) : weight d x = 0 := by
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i,j,hx,hij⟩ := hn
  have he (k) : x (swap i j k) = x k := by
    rw [swap_apply_def]
    split
    · next h => rw [h,hx]
    split
    · next h => rw [h,hx]
    rfl
  have hs (σ : Perm (Fin n)) : invariant (swap i j * σ) (p^d) x ↔ invariant σ (p^d) x := by
    simp only [invariant,Perm.mul_apply,he]
  have hw : weight d x = -weight d x := by
    rw [weight,← sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulLeft (swap i j)) _ _ ?_
    intro σ
    change _ = -(if invariant (swap i j * σ) (p^d) x then parity (swap i j * σ) else 0)
    simp [hs,parity,Perm.sign_mul,Perm.sign_swap hij]
    split <;> simp
  linarith

include hc in
theorem weight_eq (ho : ringChar K ≠ 2) (hf : f.Monic)
    (he : f.map (algebraMap K (Bar p)) = factor x) :
    weight d x = GFG.quad (GFG.delta f) := by
  by_cases hi : Function.Injective x
  · obtain ⟨σ,hσ⟩ := turn_exists hc he hi
    rw [weight,sum_eq_single_of_mem σ (mem_univ _)]
    · rw [ite_eq_left hσ,turn_sign hc ho he hi hσ]
    intro τ _ hτ
    apply ite_eq_right
    intro ht
    exact hτ (Equiv.ext fun i => hi ((ht i).trans (hσ i).symm))
  have hz : GFG.delta f = 0 := not_ne_iff.mp
    (fun h => hi ((injective_iff hf he).mpr ((delta_ne_iff hf).mp h)))
  rw [repeated d hi,hz,quad_zero]

variable [NeZero d]

def fixedLabels (σ : Perm (Fin n)) (d : ℕ) [NeZero d] (p : ℕ) [Fact p.Prime]
    [Algebra K (Bar p)] (f : K[X]) :=
  univ.filter fun x : V σ p d => f.map (algebraMap K (Bar p)) = factor x.val

omit [Fintype K] in
theorem fixed_card (hf : f.Monic) :
    (fixedLabels σ d p f).card =
    ((labels p n f).filter fun x => invariant σ (p^d) x).card := by
  apply card_bij (fun x _ => x.val)
  · intro x hx
    exact mem_filter.mpr ⟨(mem_labels hf).mpr (mem_filter.mp hx).2,x.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  intro x hx
  exact ⟨⟨x,(mem_filter.mp hx).2⟩,mem_filter.mpr ⟨mem_univ _,
    (mem_labels hf).mp (mem_filter.mp hx).1⟩,rfl⟩

include hc in
theorem signed_labels (ho : ringChar K ≠ 2) (hf : f.Monic) (hd : f.natDegree = n) :
    (∑ σ : Perm (Fin n), parity σ * (fixedLabels σ d p f).card) =
      (Fintype.card (Perm (Fin n)) : ℝ) * ((-1)^n * GFG.mu f) := by
  have h (σ : Perm (Fin n)) :
      parity σ * (fixedLabels σ d p f).card =
      ∑ x ∈ labels p n f, if invariant σ (p^d) x then parity σ else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,fixed_card hf,mul_comm]
  simp_rw [h]
  rw [sum_comm]
  have he (x) (hx : x ∈ labels p n f) : weight d x = GFG.quad (GFG.delta f) :=
    weight_eq hc ho hf ((mem_labels hf).mp hx)
  change (∑ x ∈ labels p n f, weight d x) = _
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,pellet ho hf,hd,← mul_assoc ((-1:ℝ)^n),
    ← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  by_cases hs : Squarefree f
  · rw [labels_card hf hd hs]
  have hz : GFG.delta f = 0 := not_ne_iff.mp (fun h => hs ((delta_ne_iff hf).mp h))
  rw [hz,quad_zero,mul_zero,mul_zero]

include hc in
theorem base_of_fixed {z : Bar p} (hz : z^Fintype.card K = z) :
    z ∈ Set.range (algebraMap K (Bar p)) := by
  let m := algebraMap K (Bar p)
  have he (a : K) : m a ∈ FqSubfield p d 1 :=
    (fixed_std (NeZero.pos d)).mpr (by rw [← hc,← map_pow,FiniteField.pow_card])
  let e : K → Toric.Ext p d 1 := fun a => ⟨m a,he a⟩
  have hb : Function.Bijective e := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => m.injective (congrArg Subtype.val h),hc.trans (std_card _ (NeZero.pos d)).symm⟩
  obtain ⟨a,ha⟩ := hb.2 ⟨z,(fixed_std (NeZero.pos d)).mpr (hc ▸ hz)⟩
  exact ⟨a,congrArg Subtype.val ha⟩

include hc in
theorem descends (x : V σ p d) :
    ∃ f : K[X], f.Monic ∧ f.natDegree = n ∧ f.map (algebraMap K (Bar p)) = factor x.val := by
  let g := (FiniteField.frobeniusAlgHom K (Bar p)).toRingHom
  have hs : (factor x.val).map g = factor x.val := by
    have he (i) : g (x.val i) = x.val (σ i) := by rw [move,hc.symm];rfl
    simp only [factor,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,he]
    exact Equiv.prod_comp σ (fun i => X - C (x.val i))
  have hm : factor x.val ∈ lifts (algebraMap K (Bar p)) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro k
    apply base_of_fixed hc
    change g _ = _
    rw [← coeff_map,hs]
  obtain ⟨f,hf⟩ := hm
  change f.map (algebraMap K (Bar p)) = factor x.val at hf
  refine ⟨f,?_,?_,hf⟩
  · apply (monic_map_iff (f:=algebraMap K (Bar p))).mp
    rw [hf];exact monic_prod_X_sub_C _ _
  rw [← natDegree_map (f:=algebraMap K (Bar p)),hf,factor,
    natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

omit [Fintype K] [NeZero d] in
theorem coefficient (he : f.map (algebraMap K (Bar p)) = factor x) :
    algebraMap K (Bar p) f.nextCoeff = -∑ i, x i := by
  rw [← nextCoeff_map_eq,he,factor,Monic.nextCoeff_prod _ _ (fun i _ => monic_X_sub_C _)]
  simp [nextCoeff_X_sub_C]

end Label

end
end GFGStep
end

/- TraceClusters -/
section
open Finset
open scoped Classical
namespace GFGStep
noncomputable section
open TgfqtShortProof.Toric
open TgfqtShortProof.Toric.Table
variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {I J : Type} [Fintype I] [Fintype J] {W : IntermediateField k K}
variable {z : I → K} {α : J → K}

theorem escapes {x : K} (hW : completeIn W) (hx : x ∉ W) :
    ∃ V : ValuationSubring K, (∀ a ∈ W, a ∈ V) ∧ 1 < V.valuation x := by
  let R := W.toSubfield.toSubring
  let : IsIntegrallyClosedIn R K := by
    refine isIntegrallyClosedIn_iff.mpr ⟨?_,?_⟩
    · exact Subtype.val_injective
    intro y hy
    exact ⟨⟨y,hW y (show IsIntegral W y from hy).isAlgebraic⟩,rfl⟩
  obtain ⟨V,h,hv⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R:=R) hx
  exact ⟨V,fun _ ho => h ho,lt_of_not_ge fun he => hv ((V.valuation_le_one_iff x).mp he)⟩

theorem residue_faithful (V : ValuationSubring K) (hV : ∀ a ∈ W, a ∈ V)
    {x : K} (hx : x ∈ W) (h : V.valuation x < 1) : x = 0 := by
  by_contra h0
  have hi := (V.valuation_le_one_iff _).mpr (hV _ (W.inv_mem hx))
  have ht : V.valuation (x*x⁻¹) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hi (zero_le)).trans_lt (by rwa [mul_one])
  rw [mul_inv_cancel₀ h0,map_one] at ht
  exact lt_irrefl _ ht

theorem approaches (V : ValuationSubring K) {a : K} (ha : a ∈ V)
    (hp : (∏ i, (z i - a)) ∈ V)
    {x : K} (hx : x ∈ univ.image z) (he : 1 < V.valuation x) :
    ∃ y ∈ univ.image z, V.valuation (y-a) < 1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  by_contra! hh
  have h1 (k : I) := hh (z k) (mem_image_of_mem z (mem_univ k))
  have hi : 1 < V.valuation (z i - a) := by
    by_contra! hc
    exact he.not_ge ((sub_add_cancel (z i) a) ▸ V.valuation.map_add_le hc ((V.valuation_le_one_iff a).mpr ha))
  have hle := (V.valuation_le_one_iff _).mpr hp
  rw [map_prod, ← mul_prod_erase _ _ (mem_univ i)] at hle
  exact hle.not_gt (one_lt_mul_of_lt_of_le hi (one_le_prod fun k _ => h1 k))

theorem escape_partition (hW : completeIn W) (hin : Function.Injective α)
    (hα : ∀ j, α j ∈ W) (hp : ∀ j, (∏ i, (z i - α j)) ∈ W)
    (hc : (univ.image z).card ≤ Fintype.card J + 1)
    {x : K} (hx : x ∈ univ.image z) (he : x ∉ W) :
    (univ.image z).card = Fintype.card J + 1 ∧
    ∃ V : ValuationSubring K, (∀ a ∈ W, a ∈ V) ∧ x ∉ V ∧
      ∀ y ∈ univ.image z, y ≠ x → y ∈ V ∧ (y ∈ W → ∃ j, y = α j) := by
  obtain ⟨V,hV,hxV⟩ := escapes hW he
  choose f hf h using fun j => approaches V (hV _ (hα j)) (hV _ (hp j)) hx hxV
  have hi : Function.Injective f := by
    intro i j hij
    apply hin
    apply sub_eq_zero.mp
    have hh := V.valuation.map_sub_lt (h j) (h i)
    rw [hij,sub_sub_sub_cancel_left] at hh
    exact residue_faithful V hV (W.sub_mem (hα _) (hα _)) hh
  have hv (i : J) : f i ∈ V := by
    have ha := V.valuation.map_add_le (h i).le ((V.valuation_le_one_iff _).mpr (hV _ (hα i)))
    rw [sub_add_cancel] at ha
    exact (V.valuation_le_one_iff _).mp ha
  have ho : x ∉ V := fun he => hxV.not_ge ((V.valuation_le_one_iff _).mpr he)
  have hm : x ∉ univ.image f := fun he => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact ho (hv i)
  have hsub : insert x (univ.image f) ⊆ univ.image z := by
    apply insert_subset hx
    exact image_subset_iff.mpr fun i _ => hf i
  have hcard : (insert x (univ.image f)).card = Fintype.card J+1 := by
    rw [card_insert_of_notMem hm,card_image_of_injective _ hi,card_univ]
  have heq := eq_of_subset_of_card_le hsub (hc.trans (ge_of_eq hcard))
  refine ⟨heq ▸ hcard,V,hV,ho,fun y hy hyx => ?_⟩
  rw [← heq] at hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp ((mem_insert.mp hy).resolve_left hyx)
  exact ⟨hv _,fun ha => ⟨j,sub_eq_zero.mp
    (residue_faithful V hV (W.sub_mem ha (hα _)) (h _))⟩⟩

def clusterMult (z : I → K) (x : K) := (univ.filter fun i => z i = x).card

omit [Field K] in
theorem clusterMult_pos {x : K} (hx : x ∈ univ.image z) : 0 < clusterMult z x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩

omit [Field K] in
theorem clusterMult_sum (z : I → K) :
    ∑ x ∈ univ.image z, clusterMult z x = Fintype.card I := by
  have h := sum_fiberwise_of_maps_to
    (s:=univ) (t:=univ.image z) (g:=z) (fun i hi => mem_image_of_mem z hi) (fun _ => (1:ℕ))
  simpa [clusterMult] using h

theorem cluster_first (z : I → K) :
    ∑ x ∈ univ.image z, (clusterMult z x : K)*x = ∑ i, z i := by
  apply sum_image' z
  intro i _
  unfold clusterMult
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun j hj => (mem_filter.mp hj).2.symm

theorem escape_mult (hW : completeIn W) (hin : Function.Injective α)
    (hα : ∀ j, α j ∈ W) (hp : ∀ j, (∏ i, (z i - α j)) ∈ W)
    (hc : (univ.image z).card ≤ Fintype.card J + 1)
    (hs : ∑ i, z i ∈ W)
    {x : K} (hx : x ∈ univ.image z) (he : x ∉ W) : (clusterMult z x : K) = 0 := by
  obtain ⟨_,V,hV,hxV,h⟩ := escape_partition hW hin hα hp hc hx he
  by_contra h0
  have hu : ∑ y ∈ (univ.image z).erase x, (clusterMult z y : K)*y ∈ V := by
    apply V.toSubring.sum_mem
    intro y hy
    have h' := mem_erase.mp hy
    exact V.toSubring.mul_mem (hV _ (W.natCast_mem _)) (h y h'.2 h'.1).1
  rw [← cluster_first,← add_sum_erase _ _ hx] at hs
  have ht := V.sub_mem (hV _ hs) hu
  rw [add_sub_cancel_right] at ht
  have hh := V.toSubring.mul_mem (hV _ (W.inv_mem (W.natCast_mem (clusterMult z x)))) ht
  rw [inv_mul_cancel_left₀ h0] at hh
  exact hxV hh

theorem trace_cluster_alt (hW : completeIn W) (hin : Function.Injective α)
    (hα : ∀ j, α j ∈ W) (hp : ∀ j, (∏ i, (z i - α j)) ∈ W)
    (hc : (univ.image z).card ≤ Fintype.card J + 1)
    (hs : ∑ i, z i ∈ W) :
    (∀ i, z i ∈ W) ∨
      ((univ.image z).card = Fintype.card J + 1 ∧
        ∀ y ∈ univ.image z, (∃ j, y = α j) ∨ (clusterMult z y : K) = 0) := by
  by_cases h : ∀ i, z i ∈ W
  · exact Or.inl h
  obtain ⟨i,hi⟩ := not_forall.mp h
  obtain ⟨hc',_,_,_,hv⟩ := escape_partition hW hin hα hp hc (mem_image_of_mem z (mem_univ _)) hi
  refine Or.inr ⟨hc', fun y hy => ?_⟩
  by_cases h : y ∈ W
  · exact Or.inl ((hv y hy (by rintro rfl; contradiction)).2 h)
  exact Or.inr (escape_mult hW hin hα hp hc hs hy h)

theorem trace_cluster {p : ℕ} [CharP K p] (hW : completeIn W) (hin : Function.Injective α)
    (hα : ∀ j, α j ∈ W) (hp : ∀ j, (∏ i, (z i - α j)) ∈ W)
    (hc : (univ.image z).card ≤ Fintype.card J + 1)
    (hs : ∑ i, z i ∈ W) (hne : ∀ i j, z i ≠ α j)
    (hn : Fintype.card I < p * (Fintype.card J + 1)) : ∀ i, z i ∈ W := by
  rcases trace_cluster_alt hW hin hα hp hc hs with h|⟨he,h⟩
  · exact h
  have ht (y : K) (hy : y ∈ univ.image z) : p ≤ clusterMult z y := by
    refine Nat.le_of_dvd (clusterMult_pos hy) ((CharP.cast_eq_zero_iff K p _).mp ?_)
    apply (h y hy).resolve_left
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact fun ⟨j,hj⟩ => hne i j hj
  have hm := sum_le_sum ht
  rw [sum_const,smul_eq_mul,he,clusterMult_sum,mul_comm] at hm
  exact (hn.not_ge hm).elim

theorem trace_cluster_descent (hW : completeIn W) (hin : Function.Injective α)
    (hα : ∀ j, α j ∈ (algebraMap k K).range) (hp : ∀ j, (∏ i, (z i - α j)) ∈ W)
    (hc : (univ.image z).card ≤ Fintype.card J + 1)
    (hs : ∑ i, z i ∈ W) :
    (∀ i, z i ∈ W) ∨ (∑ i, z i) ∈ (algebraMap k K).range := by
  have hm (j : J) : α j ∈ W := by
    obtain ⟨a,ha⟩ := hα j
    rw [← ha]; exact W.algebraMap_mem _
  rcases trace_cluster_alt hW hin hm hp hc hs with hh|⟨_,he⟩
  · exact Or.inl hh
  right
  rw [← cluster_first]
  apply sum_mem
  intro y hy
  rcases he y hy with ⟨j,rfl⟩|h0
  · exact (algebraMap k K).range.mul_mem (natCast_mem _ _) (hα j)
  rw [h0,zero_mul]
  exact (algebraMap k K).range.zero_mem

open Polynomial TgfqtShortProof.ProductFiber
variable {v : J → K}

def nodePoly (α : J → K) := ∏ j, (X - C (α j))

def momentPoly (α v : J → K) := nodePoly α - numerator α v

theorem node_monic (α : J → K) : (nodePoly α).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem node_degree (α : J → K) : (nodePoly α).natDegree = Fintype.card J := by
  rw [nodePoly,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

theorem node_next (α : J → K) : (nodePoly α).nextCoeff = -∑ j, α j := by
  unfold nodePoly
  suffices h : ∀ s : Finset J, (∏ j ∈ s, (X-C (α j))).nextCoeff = -∑ j ∈ s, α j from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [nextCoeff]
  | @insert x s hx ih =>
    rw [prod_insert hx,sum_insert hx,
      (monic_X_sub_C _).nextCoeff_mul (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _),
      nextCoeff_X_sub_C,ih,neg_add]

theorem moment_rank [Nonempty J] (α v : J → K) :
    (momentPoly α v).Monic ∧ (momentPoly α v).natDegree = Fintype.card J := by
  have h := num_degree α v
  have hd : (numerator α v).natDegree < (nodePoly α).natDegree := by
    rw [node_degree]; have := Fintype.card_pos (α:=J); omega
  exact ⟨(node_monic _).sub_of_left (degree_lt_degree hd),
    (natDegree_sub_eq_left_of_natDegree_lt hd).trans (node_degree _)⟩

theorem moment_card [Nonempty J] [IsAlgClosed K] (α v : J → K) :
    Fintype.card (RootIx (momentPoly α v)) = Fintype.card J := by
  rw [Fintype.card_fin,Multiset.length_toList,← (IsAlgClosed.splits _).natDegree_eq_card_roots]
  exact (moment_rank α v).2

theorem moment_sum [Nonempty J] [IsAlgClosed K] (α v : J → K) :
    (∑ i : RootIx (momentPoly α v), labels (momentPoly α v) i) =
      (∑ j, α j) + ∑ j, v j := by
  obtain ⟨hm,hd⟩ := moment_rank α v
  have hp := Fintype.card_pos (α:=J)
  have h := (IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic hm
  rw [nextCoeff_of_natDegree_pos (hd.symm ▸ hp),hd,momentPoly,coeff_sub,top_num] at h
  have hu := node_next α
  rw [nextCoeff_of_natDegree_pos ((node_degree α).symm ▸ hp),node_degree] at hu
  rw [hu] at h
  unfold labels RootIx
  rw [← List.sum_ofFn,List.ofFn_get,← Multiset.sum_coe,Multiset.coe_toList,momentPoly]
  exact neg_injective (by rw [← h];ring)

theorem moment_product [Nonempty J] [IsAlgClosed K] (α v : J → K) (j : J) :
    (∏ i : RootIx (momentPoly α v), (labels (momentPoly α v) i - α j)) =
      v j * ((-1:K) ^ Fintype.card J * (-minors α j)) := by
  have hm := (moment_rank α v).1
  have h := (IsAlgClosed.splits _).eval_eq_prod_roots (α j) (f:=momentPoly α v)
  rw [hm.leadingCoeff,one_mul] at h
  have hz : (nodePoly α).eval (α j) = 0 := by
    rw [nodePoly,eval_prod]
    exact prod_eq_zero (mem_univ j) (by simp)
  have he : (momentPoly α v).eval (α j) = -(v j * minors α j) := by
    rw [momentPoly,eval_sub,hz,eval_minor,zero_sub]
  simp_rw [show ∀ x : K, x - α j = -1*(α j-x) by intro x;ring]
  rw [prod_mul_distrib,prod_const,card_univ,moment_card,label_prod,← h,he]
  ring

theorem moment_root {x : K} (α v : J → K)
    (h : ∑ j, v j / (x-α j) = 1) (hne : ∀ j, x-α j ≠ 0) :
    (momentPoly α v).eval x = 0 := by
  rw [momentPoly,eval_sub,eval_num,nodePoly,eval_prod,sub_eq_zero]
  simp only [eval_sub,eval_X,eval_C]
  conv_lhs => rw [← one_mul (∏ j, (x - α j)),← h,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ j),← mul_assoc,div_mul_cancel₀ _ (hne j)]

end
end GFGStep
end

/- MomentDefect -/
section
open Finset
open scoped Classical
namespace GFGStep
noncomputable section
open TgfqtShortProof.Toric
open TgfqtShortProof.Toric.Table
variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {I J : Type} [Fintype I] [Fintype J] {W : IntermediateField k K}
variable {z : I → K} {α : J → K}
open Polynomial TgfqtShortProof.ProductFiber
variable {v : J → K}

variable {β : J → K} {b : K}

structure MomentPoint (I : Type) [Fintype I] (α β : J → K) (b : K) where
  T : I → J → K
  v : J → K
  w : I → J → K
  prod : ∀ j, (∏ i, T i j) = β j
  nz : ∀ i j, T i j ≠ 0
  mul : ∀ i j, w i j * T i j = v j
  rows : ∀ i, ∑ j, w i j = 1
  trace : ∑ i, ∑ j, (T i j + α j) * w i j = b

variable (D : MomentPoint I α β b)

def MomentPoint.aligned (i : I) : Prop := ∃ x : K, ∀ j, D.T i j + α j = x

abbrev MomentPoint.Near := {i // D.aligned i}
abbrev MomentPoint.Far := {i // ¬ D.aligned i}

def MomentPoint.center (i : D.Near) : K := i.property.choose

theorem MomentPoint.shift_eq (i : D.Near) (j : J) :
    D.T i.val j = D.center i - α j := eq_sub_of_add_eq (i.property.choose_spec _)

theorem MomentPoint.weight (i : I) (j : J) :
    D.w i j = D.v j / D.T i j := (eq_div_iff (D.nz i j)).mpr (D.mul i j)

theorem MomentPoint.some [Nonempty I] : ∃ j, D.v j ≠ 0 := by
  let i := Classical.arbitrary I
  by_contra! h
  have he := D.rows i
  simp [D.weight,h] at he

theorem MomentPoint.center_root [Nonempty J] (i : D.Near) :
    ∃ a : RootIx (momentPoly α D.v), labels (momentPoly α D.v) a = D.center i := by
  apply (mem_label (moment_rank _ _).1.ne_zero _).mpr
  refine moment_root _ _ ?_ (fun j => by rw [← D.shift_eq]; exact D.nz _ _)
  simp_rw [← D.shift_eq i, ← D.weight]
  exact D.rows _

abbrev MomentPoint.Bundle := D.Near ⊕ D.Far × RootIx (momentPoly α D.v)

def MomentPoint.roots : D.Bundle → K := Sum.elim D.center (fun x => labels (momentPoly α D.v) x.2)

theorem MomentPoint.limited [Nonempty J] [IsAlgClosed K] :
    (univ.image D.roots).card ≤ Fintype.card J := by
  have h : univ.image D.roots ⊆ univ.image (labels (momentPoly α D.v)) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    cases i with
    | inl i =>
      obtain ⟨a,ha⟩ := D.center_root i
      exact mem_image.mpr ⟨a,mem_univ _,ha⟩
    | inr i => exact mem_image.mpr ⟨i.2,mem_univ _,rfl⟩
  exact (card_le_card h).trans (card_image_le.trans (by rw [card_univ,moment_card]))

def nodeSign (α : J → K) (j : J) := (-1:K)^Fintype.card J * (-minors α j)

theorem nodeSign_nonzero (hin : Function.Injective α) (j : J) :
    nodeSign α j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (neg_ne_zero.mpr (minors_ne hin _))

theorem nodeSign_mem (hα : ∀ j, α j ∈ W) (j : J) : nodeSign α j ∈ W :=
  W.mul_mem (pow_mem (W.neg_mem W.one_mem) _)
    (W.neg_mem (W.prod_mem fun _ _ => W.sub_mem (hα _) (hα _)))

theorem MomentPoint.roots_prod [Nonempty J] [IsAlgClosed K] (j : J) :
    (∏ u, (D.roots u - α j)) =
      β j * (∏ i : D.Far, (D.w i.val j * nodeSign α j)) := by
  have he (i : D.Far) :
      (∏ a : RootIx (momentPoly α D.v), (labels (momentPoly α D.v) a - α j)) =
        D.T i.val j * (D.w i.val j * nodeSign α j) := by
    rw [moment_product,← D.mul i.val j,nodeSign]
    ring
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [roots,Sum.elim_inl,Sum.elim_inr,← D.shift_eq]
  have hv := prod_congr (rfl : (univ : Finset D.Far) = univ) (fun i _ => he i)
  rw [hv,prod_mul_distrib (f:=fun i : D.Far => D.T i.val j),← mul_assoc,
    Fintype.prod_subtype_mul_prod_subtype D.aligned (fun i => D.T i j),D.prod]

def MomentPoint.linear (i : I) := ∑ j, α j * D.w i j

theorem MomentPoint.roots_sum [Nonempty J] [IsAlgClosed K] :
    ∑ u, D.roots u = b + ∑ i : D.Far, ((∑ j, α j) - D.linear i.val) := by
  have hi (i : D.Near) :
      ∑ j, (D.T i.val j + α j) * D.w i.val j = D.center i := by
    simp only [D.shift_eq i,sub_add_cancel]
    rw [← mul_sum,D.rows,mul_one]
  have ho (i : D.Far) :
      ∑ j, (D.T i.val j + α j) * D.w i.val j = (∑ j, D.v j) + D.linear i.val := by
    simp only [add_mul,sum_add_distrib,mul_comm (D.T _ _),D.mul,linear]
  have ht := D.trace
  rw [← Fintype.sum_subtype_add_sum_subtype D.aligned] at ht
  have hhi := sum_congr (rfl : (univ : Finset D.Near) = univ) (fun i _ => hi i)
  have hho := sum_congr (rfl : (univ : Finset D.Far) = univ) (fun i _ => ho i)
  rw [hhi,hho] at ht
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [roots,Sum.elim_inl,Sum.elim_inr,moment_sum]
  conv_rhs => lhs; rw [← ht]
  rw [add_assoc]
  congr 1
  conv_rhs => rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def MomentPoint.register (i : D.Far) (j : J) :=
  if D.v j = 0 then D.T i.val j else D.w i.val j

def MomentPoint.recorded (W : IntermediateField k K) :=
  (∀ i j, D.T i j ∈ W) ∧ ∀ i : D.Far, ∀ j, D.w i.val j ∈ W

theorem MomentPoint.pack_weight (i : D.Far) (j : J)
    (hj : D.register i j ∈ W) : D.w i.val j ∈ W := by
  by_cases h : D.v j = 0
  · simp [D.weight,h]
  simpa [register,h] using hj

theorem MomentPoint.pack_zero (i : D.Far) (j : J) (hj : D.v j = 0)
    (ht : D.register i j ∈ W) : D.T i.val j ∈ W := by
  simpa [register,hj] using ht

theorem MomentPoint.recover [Nonempty J] [IsAlgClosed K] (hin : Function.Injective α)
    (hα : ∀ j, α j ∈ W) (hr : ∀ u, D.roots u ∈ W)
    (hw : ∀ i : D.Far, ∀ j, D.w i.val j ∈ W) (i : I) (j : J)
    (ht : ∀ e : D.Far, e.val = i → D.v j = 0 → D.T e.val j ∈ W) : D.T i j ∈ W := by
  by_cases h : D.aligned i
  · let a : D.Near := ⟨i,h⟩
    exact (D.shift_eq a j).symm ▸ W.sub_mem (hr (.inl a)) (hα j)
  let e : D.Far := ⟨i,h⟩
  by_cases hz : D.v j = 0
  · exact ht e rfl hz
  have hv : D.v j ∈ W := by
    have hp : (∏ u : RootIx (momentPoly α D.v), (labels (momentPoly α D.v) u - α j)) ∈ W :=
      W.prod_mem fun u _ => W.sub_mem (hr (.inr (e,u))) (hα j)
    rw [moment_product] at hp
    exact (mul_div_cancel_right₀ (D.v j) (nodeSign_nonzero hin j)) ▸ W.div_mem hp (nodeSign_mem hα j)
  have hn : D.w i j ≠ 0 := by rw [weight];exact div_ne_zero hz (D.nz _ _)
  rw [show D.T i j = D.v j/D.w i j from
    (eq_div_iff hn).mpr ((mul_comm _ _).trans (D.mul i j))]
  exact W.div_mem hv (hw e j)

theorem MomentPoint.closure [Nonempty J] [IsAlgClosed K] (hin : Function.Injective α)
    (hW : completeIn W) (hα : ∀ j, α j ∈ W) (hβ : ∀ j, β j ∈ W)
    (hw : ∀ i : D.Far, ∀ j, D.w i.val j ∈ W) : ∀ u, D.roots u ∈ W := by
  let E := Fintype.equivOfCardEq (moment_card α D.v)
  let p : D.Bundle → J :=
    Sum.elim (fun i => E (D.center_root i).choose) (fun e => E e.2)
  have hl (u : D.Bundle) : labels (momentPoly α D.v) (E.symm (p u)) = D.roots u := by
    cases u with
    | inl i => exact (by simpa [p,roots] using (D.center_root i).choose_spec)
    | inr e => simp [p,roots]
  refine hW.cluster hin hα ?_ p (fun i j he => by rw [← hl i,← hl j,he])
  intro j
  rw [D.roots_prod]
  exact W.mul_mem (hβ _) (W.prod_mem fun i _ => W.mul_mem (hw i _) (nodeSign_mem hα _))

theorem MomentPoint.recover_one (i : D.Far) (a : J)
    (h : ∀ j, j ≠ a → D.register i j ∈ W) : ∀ j, D.w i.val j ∈ W := by
  have hx (j) (hj : j ≠ a) : D.w i.val j ∈ W := D.pack_weight _ _ (h j hj)
  intro j
  by_cases hj : j = a
  · subst j
    exact solve_single a (show ∑ l, (1:K) * D.w i.val l = 1 by simp [D.rows])
      W.one_mem (fun _ => W.one_mem) one_ne_zero hx
  exact hx _ hj

theorem MomentPoint.linear_mem (i : D.Far) (hα : ∀ j, α j ∈ W)
    (h : ∀ j, D.w i.val j ∈ W) : D.linear i.val ∈ W :=
  W.sum_mem fun _ _ => W.mul_mem (hα _) (h _)

theorem MomentPoint.recover_two [Nonempty J] [IsAlgClosed K] (hin : Function.Injective α)
    (hα : ∀ j, α j ∈ W) (hb : b ∈ W) (hs : (∑ u, D.roots u) ∈ W)
    (i : D.Far) (a e : J) (hae : a ≠ e)
    (h : ∀ i' : D.Far, ∀ j, j ≠ a → (i' ≠ i ∨ j ≠ e) → D.register i' j ∈ W) :
    ∀ i' : D.Far, ∀ j, D.w i'.val j ∈ W := by
  have ho (i' : D.Far) (hi : i' ≠ i) :=
    D.recover_one i' a (fun j hj => h i' j hj (Or.inl hi))
  have hlin : D.linear i.val ∈ W := by
    have hsub : ∑ t : D.Far, ((∑ j, α j) - D.linear t.val) ∈ W := by
      rw [D.roots_sum] at hs
      simpa using W.sub_mem hs hb
    have hal := W.sum_mem (t:=univ) (f:=α) (fun j _ => hα j)
    rw [← add_sum_erase _ _ (mem_univ i)] at hsub
    have hm := W.sub_mem hsub (W.sum_mem (t:=univ.erase i) fun t ht =>
      W.sub_mem hal (D.linear_mem t hα (ho t (mem_erase.mp ht).1)))
    rw [add_sub_cancel_right] at hm
    simpa using W.sub_mem hal hm
  intro i'
  by_cases hi : i' = i
  · subst i'
    exact close_pair (show ∑ l, (1:K) * D.w i.val l = 1 by simp [D.rows])
      (rfl : ∑ j, α j * D.w i.val j = D.linear i.val) W.one_mem hlin
      (fun _ => W.one_mem) hα a e (by simp [sub_ne_zero,hin.ne hae.symm])
      (fun j hj hk => D.pack_weight _ _ (h i j hj (Or.inr hk)))
  exact ho _ hi

theorem MomentPoint.recover_full [Nonempty J] [IsAlgClosed K] (hin : Function.Injective α)
    (hα : ∀ j, α j ∈ W) (hβ : ∀ j, β j ∈ W)
    (hW : completeIn W)
    (hw : ∀ i : D.Far, ∀ j, D.w i.val j ∈ W)
    (i : D.Far) (ht : ∀ i' : D.Far, i' ≠ i → ∀ j, D.v j = 0 → D.T i'.val j ∈ W) :
    D.recorded W := by
  have hr := D.closure hin hW hα hβ hw
  have he (t : I) (h : t ≠ i.val) (j : J) : D.T t j ∈ W :=
    D.recover hin hα hr hw t j fun z hz => ht z (by rintro rfl;exact h hz.symm) _
  refine ⟨?_, hw⟩
  intro t j
  by_cases h : t = i.val
  · subst t
    have hn : ∏ c ∈ univ.erase i.val, D.T c j ≠ 0 :=
      prod_ne_zero_iff.mpr fun _ _ => D.nz _ _
    have ho := W.div_mem (hβ j) (W.prod_mem (t:=univ.erase i.val)
      (f:=fun c => D.T c j) (fun c hc => he c (mem_erase.mp hc).1 j))
    have hx := D.prod j
    rw [← mul_prod_erase _ _ (mem_univ i.val)] at hx
    rw [← hx,mul_div_cancel_right₀ _ hn] at ho
    exact ho
  exact he _ h _

theorem in_intermediate_of_ground {x : K} (h : x ∈ (algebraMap k K).range) :
    x ∈ W := by
  obtain ⟨x,rfl⟩ := h
  exact W.algebraMap_mem _

theorem MomentPoint.ground_cost [Nonempty J] [IsAlgClosed K] [Nontrivial J]
    (hin : Function.Injective α) (hα : ∀ j, α j ∈ (algebraMap k K).range)
    {r : J} (hβ : ∀ j, j ≠ r → β j ∈ (algebraMap k K).range)
    (hb : b ∈ (algebraMap k K).range)
    (hs : (∑ u, D.roots u) ∈ (algebraMap k K).range) (i : D.Far) (a : J) (ha : D.v a ≠ 0) :
    Cost (Fintype.card D.Far * (Fintype.card J - 1)) (D.recorded (k:=k)) := by
  obtain ⟨e,he⟩ := exists_ne a
  let pair : D.Far × Core a := (i,⟨e,he⟩)
  let save : D.Far × Core a → K :=
    fun p => if p = pair then β r else D.register p.1 p.2.val
  have h := Cost.values (k:=k) save
  rw [Fintype.card_prod,core_card] at h
  refine h.use ?_
  intro W hW hv
  have hm : ∀ j, α j ∈ W := fun j => in_intermediate_of_ground (hα j)
  have hw : ∀ j, β j ∈ W := by
    intro j
    by_cases h : j = r
    · subst j
      simpa [save] using hv pair
    exact in_intermediate_of_ground (hβ j h)
  have hh (i' : D.Far) (j : J) (hj : j ≠ a) (hx : i' ≠ i ∨ j ≠ e) :
      D.register i' j ∈ W := by
    have ht : (i',⟨j,hj⟩) ≠ pair := by
      intro ht
      exact hx.elim (fun hh => hh (congrArg Prod.fst ht))
        (fun hh => hh (congrArg Subtype.val (congrArg Prod.snd ht)))
    simpa only [save,ite_eq_right ht] using hv (i',⟨j,hj⟩)
  have ht := D.recover_two hin hm (in_intermediate_of_ground hb)
    (in_intermediate_of_ground hs) i a e he.symm hh
  apply D.recover_full hin hm hw hW ht i
  intro t hit j hj
  have hja : j ≠ a := by rintro rfl; contradiction
  exact D.pack_zero _ _ hj (hh t j hja (Or.inl hit))

theorem MomentPoint.no_far [Nonempty J] [IsAlgClosed K] [IsEmpty D.Far]
    {p : ℕ} [CharP K p] (hn : Fintype.card I < p * Fintype.card J)
    (hin : Function.Injective α) (hα : ∀ j, α j ∈ W)
    {r : J} (hβ : ∀ j, j ≠ r → β j ∈ W) (hb : b ∈ W)
    (hW : completeIn W) :
    D.recorded W := by
  have hd : Fintype.card J = Fintype.card (Core r) + 1 := by
    rw [core_card];have := Fintype.card_pos (α:=J);omega
  have hm : ∀ u, D.roots u ∈ W := by
    apply trace_cluster (p:=p) hW (α:=fun j : Core r => α j.val)
      (hin.comp Subtype.val_injective) (fun j => hα _)
    · intro j
      rw [D.roots_prod,prod_of_isEmpty,mul_one];exact hβ _ j.property
    · exact D.limited.trans hd.le
    · rw [D.roots_sum,sum_of_isEmpty,add_zero];exact hb
    · rintro (i|⟨i,u⟩) j
      · change D.center i ≠ α j.val
        rw [← sub_ne_zero,← D.shift_eq]
        exact D.nz _ _
      exact isEmptyElim i
    rw [← hd,Fintype.card_sum,Fintype.card_prod,show Fintype.card D.Far = 0 from Fintype.card_eq_zero,
      zero_mul,add_zero]
    exact lt_of_le_of_lt (Fintype.card_subtype_le _) hn
  have hw : ∀ i : D.Far, ∀ j, D.w i.val j ∈ W := fun i => isEmptyElim i
  exact ⟨fun i j => D.recover hin hα hm hw i j fun e => isEmptyElim e,hw⟩

theorem MomentPoint.regular_cost [Nonempty I] [Nonempty J] [IsAlgClosed K]
    (hin : Function.Injective α) (hα : ∀ j, α j ∈ (algebraMap k K).range)
    {r : J} (hβ : ∀ j, j ≠ r → β j ∈ (algebraMap k K).range)
    (hb : b ∈ (algebraMap k K).range)
    (hs : (∑ u, D.roots u) ∉ (algebraMap k K).range) :
    Cost (Fintype.card D.Far * (Fintype.card J - 1)) (D.recorded (k:=k)) := by
  obtain ⟨a,ha⟩ := D.some
  have h := Cost.values (k:=k) (fun p : D.Far × Core a => D.register p.1 p.2.val)
  rw [Fintype.card_prod,core_card] at h
  refine h.use ?_
  intro W hW hv
  have hm : ∀ j, α j ∈ W := fun j => in_intermediate_of_ground (hα j)
  have hw (i : D.Far) : ∀ j, D.w i.val j ∈ W :=
    D.recover_one i a (fun j hj => hv (i,⟨j,hj⟩))
  have hp (j : Core r) : (∏ u, (D.roots u - α j.val)) ∈ W := by
    rw [D.roots_prod]
    exact W.mul_mem (in_intermediate_of_ground (hβ _ j.property))
      (W.prod_mem fun i _ => W.mul_mem (hw i _) (nodeSign_mem hm _))
  have hc : (univ.image D.roots).card ≤ Fintype.card (Core r) + 1 := by
    rw [core_card]; have := D.limited; omega
  have ht : ∑ u, D.roots u ∈ W := by
    rw [D.roots_sum]
    exact W.add_mem (in_intermediate_of_ground hb)
      (W.sum_mem fun t _ => W.sub_mem (W.sum_mem fun j _ => hm j) (D.linear_mem t hm (hw t)))
  have hz := (trace_cluster_descent hW (α:=fun j : Core r => α j.val)
    (hin.comp Subtype.val_injective) (fun j => hα _) hp hc ht).resolve_right hs
  refine ⟨fun i j => D.recover hin hm hz hw i j ?_,hw⟩
  intro e _ hj
  exact D.pack_zero e j hj (hv (e,⟨j,by rintro rfl;contradiction⟩))

theorem MomentPoint.cost [Nonempty I] [Nontrivial J] [IsAlgClosed K]
    {p : ℕ} [CharP K p] (hn : Fintype.card I < p * Fintype.card J)
    (hin : Function.Injective α) (hα : ∀ j, α j ∈ (algebraMap k K).range)
    {r : J} (hβ : ∀ j, j ≠ r → β j ∈ (algebraMap k K).range)
    (hb : b ∈ (algebraMap k K).range) :
    Cost (Fintype.card D.Far * (Fintype.card J - 1)) (D.recorded (k:=k)) := by
  cases isEmpty_or_nonempty D.Far with
  | inl he =>
    refine Cost.changeCost (Cost.of_all fun W hw => D.no_far hn hin
      (fun j => in_intermediate_of_ground (hα j)) (fun j hj => in_intermediate_of_ground (hβ j hj))
      (in_intermediate_of_ground hb) hw) (Nat.zero_le _)
  | inr he =>
    obtain ⟨i⟩ := he
    obtain ⟨a,ha⟩ := D.some
    by_cases h : (∑ u, D.roots u) ∈ (algebraMap k K).range
    · exact D.ground_cost hin hα hβ hb h i a ha
    exact D.regular_cost hin hα hβ hb h

variable {B : Type} [Fintype B] {c : I → B → Option J → K} {h : I → J → K}

structure TraceFailure (α β : J → K) (b : K)
    (c : I → B → Option J → K) (h : I → J → K) where
  d : MomentPoint I α β b
  Y : I → B → K
  rows : ∀ i a, Y i a ≠ 0 → ∑ j, (d.T i j + α j) * c i a (some j) = 0
  weight : ∀ i j, d.w i j = h i j + ∑ a, c i a (some j) * Y i a

abbrev extraTests (I B : Type) (r : J) := Option (I × Option B × Core r)

def traceTests (r : J) (c : I → B → Option J → K) (h : I → J → K)
    (β : J → K) : extraTests I B r → K
  | none => β r
  | some (i, none, j) => h i j.val
  | some (i, some a, j) => c i a (some j.val)

theorem reduced_line [Nonempty J] {f : J → K} {y : K}
    (he : ∑ j, f j = y) (hy : y ∈ (algebraMap k K).range) :
    Cost (Fintype.card J-1) (fun W : IntermediateField k K => ∀ j, f j ∈ W) := by
  let a := Classical.arbitrary J
  have h := Cost.subset (k:=k) (univ.erase a) f
  rw [card_erase_of_mem (mem_univ _),card_univ] at h
  refine h.use ?_
  intro W _ h j
  have ht (t : J) (ht : t ≠ a) := h t (mem_erase.mpr ⟨ht,mem_univ _⟩)
  by_cases hj : j = a
  · subst j
    exact solve_single a (show ∑ j, (1:K) * f j = y by simpa using he)
      (in_intermediate_of_ground hy) (fun _ => W.one_mem) one_ne_zero ht
  exact ht j hj

theorem TraceFailure.near_cost [Nonempty J] (D : TraceFailure α β b c h)
    (hc : ∀ i a, Line α (c i a)) (hh : ∀ i, ∑ j, h i j = 1) (i : D.d.Near) :
    Cost ((Fintype.card B + 1) * (Fintype.card J-1))
      (fun W : IntermediateField k K => (∀ a j, c i.val a (some j) ∈ W) ∧ ∀ j, h i.val j ∈ W) := by
  rw [add_mul,one_mul]
  exact (Cost.many (Q:=fun a (W : IntermediateField k K) => ∀ j, c i.val a (some j) ∈ W)
    (fun a => reduced_line (hc i.val a).zero (Subring.zero_mem _))).both
    (reduced_line (hh i.val) (Subring.one_mem _))

theorem TraceFailure.far_column [Nontrivial J] (D : TraceFailure α β b c h)
    (hc : ∀ i a, Line α (c i a)) (i : D.d.Far) (a : B) :
    Cost (Fintype.card J-1) (fun W : IntermediateField k K =>
      (∀ j, α j ∈ W) → D.d.recorded W →
        (∀ j, c i.val a (some j) ∈ W) ∧ D.Y i.val a ∈ W) := by
  by_cases hy : D.Y i.val a = 0
  · exact (reduced_line (k:=k) (hc i.val a).zero (Subring.zero_mem _)).use
      fun W _ h _ _ => ⟨h,hy.symm ▸ W.zero_mem⟩
  have he : ∃ u v, D.d.T i.val u + α u ≠ D.d.T i.val v + α v := by
    by_contra! h
    let r := Classical.arbitrary J
    exact i.property ⟨D.d.T i.val r + α r,fun j => h j r⟩
  obtain ⟨u,v,hu⟩ := he
  have hi : (∑ j, (1:K) * c i.val a (some j)) = 0 := by simp [(hc i.val a).zero]
  have ht := pair_cost (k:=k) hi (D.rows i.val a hy) u v
    (by simp [sub_ne_zero,Ne.symm hu])
  have hc' := ht.both (Cost.values (k:=k) fun _ : Unit => D.Y i.val a)
  have hn := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial J)
  rw [Fintype.card_unit,show Fintype.card J - 2 + 1 = Fintype.card J-1 by omega] at hc'
  exact hc'.use fun W _ hv hα hw => ⟨hv.1 W.zero_mem W.zero_mem (fun _ => W.one_mem)
    (fun j => W.add_mem (hw.1 _ _) (hα j)), hv.2 ()⟩

theorem TraceFailure.far_cost [Nontrivial J] (D : TraceFailure α β b c h)
    (hc : ∀ i a, Line α (c i a)) (i : D.d.Far) :
    Cost (Fintype.card B * (Fintype.card J - 1))
      (fun W : IntermediateField k K => (∀ j, α j ∈ W) → D.d.recorded W →
      (∀ a j, c i.val a (some j) ∈ W) ∧ ∀ j, h i.val j ∈ W) := by
  have hc' := Cost.many (Q:=fun a (W : IntermediateField k K) =>
      (∀ j, α j ∈ W) → D.d.recorded W →
        (∀ j, c i.val a (some j) ∈ W) ∧ D.Y i.val a ∈ W) (D.far_column hc i)
  refine hc'.use ?_
  intro W _ hw hα hd
  have he (a : B) := hw a hα hd
  refine ⟨fun a => (he a).1,fun j => ?_⟩
  have hh : h i.val j = D.d.w i.val j - ∑ a, c i.val a (some j) * D.Y i.val a :=
    eq_sub_iff_add_eq.mpr (D.weight i.val j).symm
  rw [hh]
  exact W.sub_mem (hd.2 i j) (W.sum_mem fun a _ => W.mul_mem ((he a).1 j) (he a).2)

theorem trace_regular [Nonempty I] [Nontrivial J] [IsAlgClosed K]
    {p : ℕ} [CharP K p] (hn : Fintype.card I < p * Fintype.card J)
    (hin : Function.Injective α) (hα : ∀ j, α j ∈ (algebraMap k K).range)
    {r : J} (hβ : ∀ j, j ≠ r → β j ∈ (algebraMap k K).range)
    (hb : b ∈ (algebraMap k K).range)
    (hc : ∀ i a, Line α (c i a)) (hh : ∀ i, ∑ j, h i j = 1)
    (hi : AlgebraicIndependent k (traceTests r c h β)) :
    IsEmpty (TraceFailure α β b c h) := by
  constructor
  intro D
  have h₁ := D.d.cost hn hin hα hβ hb
  have h₂ := Cost.many (Q:=fun (i : D.d.Far) (W : IntermediateField k K) =>
    (∀ j, α j ∈ W) → D.d.recorded W → (∀ a j, c i.val a (some j) ∈ W) ∧
      ∀ j, h i.val j ∈ W) (D.far_cost hc)
  have h₃ := Cost.many (Q:=fun (i : D.d.Near) (W : IntermediateField k K) =>
    (∀ a j, c i.val a (some j) ∈ W) ∧ ∀ j, h i.val j ∈ W) (D.near_cost hc hh)
  have he := (h₁.both h₂).both h₃
  have heq : Fintype.card D.d.Far + Fintype.card D.d.Near = Fintype.card I := by
    unfold MomentPoint.Far MomentPoint.Near
    rw [Fintype.card_subtype_compl]
    exact Nat.sub_add_cancel (Fintype.card_subtype_le _)
  have hv := he.lower hi (by
    rintro W _ ⟨⟨hw,ho⟩,hn⟩ u
    have h (i : I) : (∀ a j, c i a (some j) ∈ W) ∧ ∀ j, h i j ∈ W := by
      by_cases ht : D.d.aligned i
      · exact hn ⟨i,ht⟩
      exact ho ⟨i,ht⟩ (fun j => in_intermediate_of_ground (hα _)) hw
    rcases u with _|⟨i,_|a,j⟩
    · change β r ∈ W
      have eq := D.d.prod r
      exact eq ▸ W.prod_mem fun i _ => hw.1 i r
    · exact (h i).2 _
    · exact (h i).1 _ _)
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_prod,Fintype.card_option,core_card] at hv
  have hu := congrArg (fun m => m * ((Fintype.card B+1)*(Fintype.card J-1))) heq
  linarith only [hu,hv]

end
end GFGStep
end

/- IntegralEdges -/
section
open Finset
open scoped Classical
namespace GFGStep
noncomputable section
open TgfqtShortProof.Toric
variable {A E : Type}

def edgeSpan (x : E → A → ℤ) (s : Finset E) := Submodule.span ℤ (x '' (s : Set E))

theorem edgeSpan.mem (x : E → A → ℤ) {s : Finset E} {e : E} (he : e ∈ s) :
    x e ∈ edgeSpan x s :=
  Submodule.subset_span (Set.mem_image_of_mem _ he)

theorem edgeSpan.le {x : E → A → ℤ} {s t : Finset E}
    (h : ∀ e ∈ s, x e ∈ edgeSpan x t) : edgeSpan x s ≤ edgeSpan x t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨e,he,rfl⟩
  exact h e he

theorem edgeSpan.reduced (x : E → A → ℤ) (s : Finset E) :
    ∃ t ⊆ s, edgeSpan x s ≤ edgeSpan x t ∧ ∀ e ∈ t, x e ∉ edgeSpan x (t.erase e) := by
  let a := s.powerset.filter fun t => edgeSpan x s ≤ edgeSpan x t
  have hs : s ∈ a := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),le_rfl⟩
  obtain ⟨t,ht,hmin⟩ := exists_min_image a card ⟨s,hs⟩
  obtain ⟨hts,hst⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp hts
  refine ⟨t,hsub,hst,fun e he h => ?_⟩
  have hle : edgeSpan x t ≤ edgeSpan x (t.erase e) := by
    apply edgeSpan.le
    intro j hj
    by_cases hh : j = e
    · exact hh.symm ▸ h
    exact edgeSpan.mem _ (mem_erase.mpr ⟨hh,hj⟩)
  have hx := hmin (t.erase e) (mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.trans (erase_subset e t) hsub),hst.trans hle⟩)
  exact (card_erase_lt_of_mem he).not_ge hx

theorem edgeSpan.separate (x a b : E → A → ℤ) {s : Finset E}
    (hx : ∀ i ∈ s, x i = a i - b i)
    (hpot : ∀ f : (A → ℤ) → ℤ, ∃ d : (A → ℤ) →+ ℤ, ∀ j ∈ s, d (x j) = f (a j) - f (b j))
    (hred : ∀ e ∈ s, x e ∉ edgeSpan x (s.erase e)) (i : E) :
    ∃ d : (A → ℤ) →+ ℤ, i ∈ s → ∀ j ∈ s, d (x j) = if i=j then 1 else 0 := by
  let L := edgeSpan x (s.erase i)
  let f (v : A → ℤ) : ℤ := if a i - v ∈ L then 1 else 0
  obtain ⟨d,hd⟩ := hpot f
  refine ⟨d,fun hi j hj => ?_⟩
  rw [hd _ hj]
  by_cases h : i=j
  · subst j
    have hm : a i - b i ∉ L := by rw [← hx _ hi];exact hred _ hi
    simp [f,hm]
  have hm : a j - b j ∈ L := by
    rw [← hx _ hj];exact edgeSpan.mem x (mem_erase.mpr ⟨Ne.symm h,hj⟩)
  have he : a i - b j ∈ L ↔ a i - a j ∈ L := by
    rw [show a i - b j = a i - a j + (a j - b j) by abel,L.add_mem_iff_left hm]
  simp only [f,he,sub_self,ite_eq_right h]

theorem edgeSpan.reconstruct (x : E → A → ℤ) {s : Finset E} (d : E → (A → ℤ) →+ ℤ)
    (hd : ∀ i ∈ s, ∀ j ∈ s, d i (x j) = if i=j then 1 else 0)
    {v : A → ℤ} (hv : v ∈ edgeSpan x s) : (∑ i ∈ s, d i v • x i) = v := by
  unfold edgeSpan at hv
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨j,hj,rfl⟩ := h
    have hm : j ∈ s := hj
    rw [sum_eq_single_of_mem j hm]
    · rw [hd j hm j hm,ite_eq_left rfl,one_smul]
    intro i hi hij
    rw [hd i hi j hm,ite_eq_right hij,zero_smul]
  | zero => simp
  | add v w _ _ hi hj => simp only [map_add,add_smul,sum_add_distrib,hi,hj]
  | smul m v _ h =>
    simp only [map_zsmul,smul_assoc,← Finset.smul_sum,h]

theorem integral_edges [Fintype A] (F : Fan A E) (P : Mask F.cone)
    (s : Finset E) (a b : E → A → ℤ)
    (hx : ∀ i ∈ s, F.ray i = a i - b i)
    (hpot : ∀ f : (A → ℤ) → ℤ, ∃ d : (A → ℤ) →+ ℤ,
      ∀ j ∈ s, d (F.ray j) = f (a j) - f (b j))
    (hs : ∀ i ∈ s, P.onFace (F.point i))
    (hspan : ∀ e, P.onFace (F.point e) → F.ray e ∈ edgeSpan F.ray s) :
    Nonempty (IntegralFace F P) := by
  obtain ⟨t,ht,hst,hr⟩ := edgeSpan.reduced F.ray s
  choose d hd using edgeSpan.separate F.ray a b (s:=t) (fun i hi => hx i (ht hi))
    (fun f => by
      obtain ⟨d,h⟩ := hpot f
      exact ⟨d,fun j hj => h _ (ht hj)⟩) hr
  exact ⟨⟨t,d,fun i hi => hs i (ht hi),hd,
    fun e he => edgeSpan.reconstruct _ d hd (hst (hspan e he))⟩⟩

open Table
namespace Rack
variable {p : ℕ} [Fact p.Prime] {I J U : Type}

structure Links (U I : Type) where
  rel : U → I → Prop
  cover : ∀ i, ∃ u, rel u i

abbrev Axis (o : I) (U J : Type) := U ⊕ Core o × J
abbrev Tie (R : Links U I) := {a : U × I // R.rel a.1 a.2}
abbrev Key (R : Links U I) (J : Type) := U ⊕ Tie R × J

variable (o : I) (R : Links U I)

def row (u : U) : Axis o U J → ℤ := singleZ (.inl u)

def col (i : I) (j : J) : Axis o U J → ℤ :=
  Sum.elim (fun _ => 0) (fun z =>
    if z.2 = j then (if z.1.val = i then 1 else 0) - (if o = i then 1 else 0) else 0)

def term : Key R J → Axis o U J → ℤ
  | .inl u => row o u
  | .inr (a,j) => row o a.val.1 + col o a.val.2 j

theorem row_val (u t : U) :
    row (J:=J) o u (.inl t) = if t = u then 1 else 0 := by
  simp [row,singleZ,Pi.single_apply]

theorem row_rest (u : U) (z : Core o × J) : row o u (.inr z) = 0 := by
  simp [row,singleZ]

theorem col_single (i : Core o) (j : J) :
    col (U:=U) o i.val j = singleZ (.inr (i,j)) := by
  funext x
  rcases x with y|⟨k,l⟩
  · simp [col,singleZ]
  · by_cases h : k = i
    · subst k; simp [col,Ne.symm i.property,singleZ,Pi.single_apply]
    · have h' : k.val ≠ i.val := fun e => h (Subtype.ext e)
      simp [col,h,h',Ne.symm i.property,singleZ]

theorem sum_col [Fintype I] (j : J) : (∑ i, col (U:=U) o i j) = 0 := by
  funext x
  rcases x with y|⟨k,l⟩
  · simp [col]
  · by_cases h : l = j <;> simp [col,h,sum_sub_distrib]

def picked (R : Links U I) (i : I) : Tie R :=
  ⟨((R.cover i).choose,i),(R.cover i).choose_spec⟩

def pick : Axis o U J → Key R J
  | .inl u => .inl u
  | .inr (i,j) => .inr (picked R i.val,j)

theorem pick_col (i : Core o) (j : J) :
    term o R (.inr (picked R i.val,j)) - term o R (.inl (R.cover i.val).choose) =
    singleZ (.inr (i,j)) := by
  change row o (R.cover i.val).choose + col o i.val j - row o (R.cover i.val).choose = _
  rw [add_sub_cancel_left,col_single]

variable [Fintype I] [Fintype U] [Fintype J]

theorem full :
    Submodule.span ℚ (Set.range (castQ (Axis o U J) ∘ term o R)) = ⊤ := by
  let V := Submodule.span ℚ (Set.range (castQ (Axis o U J) ∘ term o R))
  have ht (e : Key R J) : castQ _ (term o R e) ∈ V :=
    Submodule.subset_span (Set.mem_range_self (f:=castQ _ ∘ term o R) e)
  have hf (i : Axis o U J) : castQ _ (singleZ i) ∈ V := by
    rcases i with u|⟨i,j⟩
    · exact ht (.inl u)
    · rw [← pick_col o R i j,map_sub]
      exact V.sub_mem (ht _) (ht _)
  apply top_unique
  intro x _
  have h : ∑ i, x i • castQ _ (singleZ i) = x := by
    funext j; simp [singleZ,coord_cast,Pi.single_apply]
  exact h ▸ V.sum_mem fun i _ => V.smul_mem _ (hf _)

def fan : Fan (Axis o U J) (Key R J) where
  ray := term o R
  linear := Sum.elim (fun _ => 1) (fun _ => 0)
  unit e := by
    cases e <;> simp [Fintype.sum_sum_type,term,row_val,col]
  full := full o R

theorem marking : (fan (J:=J) o R).marking (p:=p) (pick o R) := by
  intro x y h
  have hx (u : U) : x (row o u) = y (row o u) := h (.inl u)
  have he (i : Axis o U J) : x (singleZ i) = y (singleZ i) := by
    rcases i with u|⟨i,j⟩
    · exact hx u
    have ht : x (row o (R.cover i.val).choose + col o i.val j) =
        y (row o (R.cover i.val).choose + col o i.val j) := h (.inr (i,j))
    rw [AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,hx,col_single] at ht
    exact mul_left_cancel₀ (char_nz y _) ht
  apply AddChar.ext
  intro m
  rw [char_expansion,char_expansion y]
  exact prod_congr rfl fun i _ => by rw [he]

omit [Fintype I] [Fintype J] [Fintype U] in
def raw (i : I) (j : J) : (Axis o U J → ℤ) →+ ℤ where
  toFun m := if hi : i ≠ o then m (.inr (⟨i,hi⟩,j)) else 0
  map_zero' := by split <;> rfl
  map_add' _ _ := by split <;> simp

def read (i u : I) (j : J) : (Axis o U J → ℤ) →+ ℤ := raw o i j - raw o u j

omit [Fintype I] [Fintype J] [Fintype U] in
theorem raw_row (i : I) (j : J) (u : U) : raw o i j (row o u) = 0 := by
  simp [raw,row_rest]

omit [Fintype I] [Fintype J] [Fintype U] in
theorem raw_col (i k : I) (j l : J) :
    raw (U:=U) o i j (col o k l) =
    if j = l then (if i = k then 1 else 0) - (if o = k then 1 else 0) else 0 := by
  by_cases h : i = o
  · subst i; simp [raw]
  · simp [raw,h,col]

omit [Fintype I] [Fintype J] [Fintype U] in
theorem read_col (i u k : I) (j l : J) :
    read (U:=U) o i u j (col o k l) =
    if j = l then (if i = k then 1 else 0) - (if u = k then 1 else 0) else 0 := by
  simp only [read,AddMonoidHom.sub_apply,raw_col]
  split <;> abel

omit [Fintype I] [Fintype J] [Fintype U] in
theorem read_row (i v : I) (j : J) (u : U) : read o i v j (row o u) = 0 := by
  simp [read,raw_row]

omit [Fintype I] [Fintype J] [Fintype U] in
theorem col_eq [Nontrivial I] {i u : I} {j l : J}
    (h : col (U:=U) o i j = col o u l) : i = u ∧ j = l := by
  by_cases hi : i = u
  · subst u
    obtain ⟨a,ha⟩ := exists_ne i
    have hh := congrArg (read o i a j) h
    by_cases hj : j = l
    · exact ⟨rfl,hj⟩
    simp [read_col,ha,hj] at hh
  have hh := congrArg (read o i u j) h
  by_cases hj : j = l <;> simp [read_col,hi,Ne.symm hi,hj] at hh

omit [Fintype I] [Fintype J] [Fintype U] in
theorem term_injective [Nontrivial I] : Function.Injective (term (J:=J) o R) := by
  rintro (u|⟨a,j⟩) (v|⟨d,l⟩) h
  · have ht := congrFun h (.inl u)
    by_cases h : u = v
    · rw [h]
    simp [term,row_val,h] at ht
  · obtain ⟨x,hx⟩ := exists_ne d.val.2
    have he := congrArg (read o d.val.2 x l) h
    simp [term,read_row,read_col,hx] at he
  · obtain ⟨x,hx⟩ := exists_ne a.val.2
    have he := congrArg (read o a.val.2 x j) h
    simp [term,read_row,read_col,hx] at he
  have ht := congrFun h (.inl a.val.1)
  have hf : a.val.1 = d.val.1 := by
    by_contra hn
    simp [term,row_val,col,hn] at ht
  simp only [term,hf,add_right_inj] at h
  obtain ⟨hi,hj⟩ := col_eq o h
  rw [show a = d from Subtype.ext (Prod.ext hf hi),hj]

abbrev Lattice (o : I) (R : Links U I) (J : Type) [Fintype J] := (fan (J:=J) o R).cone

def basePt (u : U) : Lattice o R J := (fan o R).point (.inl u)
def cell (a : Tie R) (j : J) : Lattice o R J := (fan o R).point (.inr (a,j))

theorem cell_sum (a : I → Tie R) (ha : ∀ i, (a i).val.2 = i) (j : J) :
    (∑ i, cell o R (a i) j) = ∑ i, basePt o R (a i).val.1 := by
  apply Subtype.ext
  change (fan o R).cone.subtype (∑ i, cell o R (a i) j) =
    (fan (J:=J) o R).cone.subtype (∑ i, basePt o R (a i).val.1)
  rw [map_sum,map_sum]
  change (∑ i, term o R (.inr (a i,j))) = ∑ i, term o R (.inl (a i).val.1)
  simp only [term,ha,sum_add_distrib,sum_col,add_zero]

variable {o R} (P : Mask (Lattice o R J))

def visible (i : I) (j : J) : Prop :=
  ∃ a : Tie R, a.val.2 = i ∧ P.onFace (cell o R a j)

theorem seen_base (j : J) (h : ∀ i, visible P i j) (a : Tie R)
    (ha : P.onFace (cell o R a j)) : P.onFace (basePt o R a.val.1) := by
  choose t ht hv using h
  let g (i : I) := if i = a.val.2 then a else t i
  have hg (i : I) : (g i).val.2 = i := by
    unfold g;split
    · exact (by symm;assumption)
    exact ht _
  have hh (i : I) : P.onFace (cell o R (g i) j) := by
    unfold g;split
    · exact ha
    exact hv _
  have hm := (Table.mask_sum P _ univ).mpr (fun i _ => hh i)
  rw [cell_sum o R _ hg,Table.mask_sum] at hm
  simpa [g] using hm a.val.2 (mem_univ _)

def skip (j : J) : I :=
  if h : ∃ i, ¬ visible P i j then h.choose else o

theorem over_skip (j : J) (h : visible P (skip P j) j) (i : I) : visible P i j := by
  by_contra he
  have hex : ∃ i, ¬visible P i j := ⟨_,he⟩
  rw [skip,dite_eq_left hex] at h
  exact hex.choose_spec h

def retain : Key R J → Prop
  | .inl _ => True
  | .inr (a,j) => a.val.2 ≠ skip P j

def edges : Finset (Key R J) := univ.filter fun e => P.onFace ((fan o R).point e) ∧ retain P e

theorem edges_cell {a : Tie R} {j : J} (ha : P.onFace (cell o R a j))
    (he : a.val.2 ≠ skip P j) :
    term o R (.inr (a,j)) ∈ edgeSpan (term o R) (edges P) :=
  edgeSpan.mem _ (mem_filter.mpr ⟨mem_univ _,ha,he⟩)

theorem edges_base {u : U} (hu : P.onFace (basePt o R u)) :
    term o R (.inl u) ∈ edgeSpan (term o R) (edges P) :=
  edgeSpan.mem _ (mem_filter.mpr ⟨mem_univ _,hu,trivial⟩)

theorem edges_column {j : J} (h : ∀ i, visible P i j) (i : I) :
    col o i j ∈ edgeSpan (term o R) (edges P) := by
  let L := edgeSpan (term o R) (edges P)
  have hc (t : I) (ht : t ≠ skip P j) : col o t j ∈ L := by
    obtain ⟨a,rfl,ha⟩ := h t
    have hv := edges_cell P ha ht
    have hm := edges_base P (seen_base P j h _ ha)
    simpa only [term,add_sub_cancel_left] using L.sub_mem hv hm
  by_cases hi : i = skip P j
  · have hs := sum_col (U:=U) o j
    rw [← add_sum_erase _ _ (mem_univ i)] at hs
    rw [eq_neg_of_add_eq_zero_left hs]
    exact L.neg_mem (L.sum_mem fun t ht => hc t (hi ▸ (mem_erase.mp ht).1))
  exact hc i hi

theorem edges_span (e : Key R J) (he : P.onFace ((fan o R).point e)) :
    (fan o R).ray e ∈ edgeSpan (fan o R).ray (edges P) := by
  cases e with
  | inl u => exact edges_base P he
  | inr e =>
    obtain ⟨a,j⟩ := e
    by_cases hs : a.val.2 = skip P j
    · have h := over_skip P j ⟨a,hs,he⟩
      exact (edgeSpan (term o R) (edges P)).add_mem
        (edges_base P (seen_base P _ h a he)) (edges_column P h _)
    exact edges_cell P he hs

def source (o : I) (R : Links U I) : Key R J → Axis o U J → ℤ
  | .inl u => row o u
  | .inr (a,_) => row o a.val.1

def sink (o : I) (R : Links U I) : Key R J → Axis o U J → ℤ
  | .inl _ => 0
  | .inr (a,j) => -col o a.val.2 j

def potential (f : (Axis o U J → ℤ) → ℤ) : (Axis o U J → ℤ) →+ ℤ where
  toFun m := (∑ u, m (.inl u) * (f (row o u) - f 0)) +
    ∑ j, ∑ i, read o i (skip P j) j m * (f 0 - f (-col o i j))
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply,map_add,add_mul,sum_add_distrib]
    abel

theorem potential_row (f : (Axis o U J → ℤ) → ℤ) (u : U) :
    potential P f (row o u) = f (row o u) - f 0 := by
  simp [potential,read_row,row_val,ite_mul]

theorem potential_col (f : (Axis o U J → ℤ) → ℤ) (i : I) (j : J) (h : i ≠ skip P j) :
    potential P f (col o i j) = f 0 - f (-col o i j) := by
  change (∑ u, col o i j (.inl u) * (f (row o u) - f 0)) +
    (∑ l, ∑ a, read o a (skip P l) l (col o i j) * (f 0 - f (-col o a l))) = _
  rw [sum_eq_zero (fun u _ => by simp [col]),zero_add,sum_eq_single_of_mem j (mem_univ j)]
  · simp [read_col,Ne.symm h,ite_mul]
  intro l _ hl
  simp [read_col,hl]

theorem integral (o : I) (R : Links U I) :
    (fan (J:=J) o R).unimod := by
  intro P
  refine integral_edges (fan o R) P (edges P) (source o R) (sink o R)
    (fun e _ => ?_) ?_ (fun _ he => (mem_filter.mp he).2.1) (edges_span P)
  · cases e <;> simp [fan,term,source,sink]
  intro f
  refine ⟨potential P f,?_⟩
  rintro (u|⟨a,j⟩) he
  · exact potential_row P f u
  change potential P f (row o a.val.1 + col o a.val.2 j) =
    f (row o a.val.1) - f (-col o a.val.2 j)
  rw [map_add,potential_row,potential_col P f _ _ (mem_filter.mp he).2.2]
  abel

variable {K : Type} [Field K]
variable {χ : AddChar (Lattice o R J) K}

def coeff (a : U → K) (c : U → I → J → K) (t : I → J → K) : Key R J → K
  | .inl u => a u
  | .inr (v,j) => c v.val.1 v.val.2 j * t v.val.2 j

def yValue (χ : AddChar (Lattice o R J) K) (u : U) := χ (basePt o R u)
def xValue (χ : AddChar (Lattice o R J) K) (t : I → J → K) (e : Tie R) (j : J) :=
  t e.val.2 j * χ (cell o R e j)

variable {a : U → K} {c : U → I → J → K} {t : I → J → K}

def pos (o : I) (J : Type) (u : U) : (Axis o U J → ℤ) →+ ℤ where
  toFun m := m (.inl u)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem stationary_row (h : stationary (fan o R) (coeff a c t) χ) (u : U) :
    a u * yValue χ u + (∑ e : Tie R, ∑ j, if u = e.val.1 then
      c e.val.1 e.val.2 j * xValue χ t e j else 0) = 0 := by
  have he := stationary_along h (pos o J u)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at he
  simp [fan,pos,term,row_val,col,coeff,yValue,xValue,cell,basePt,ite_mul,mul_assoc] at he ⊢
  exact he

theorem stationary_flow (h : stationary (fan o R) (coeff a c t) χ) (i k : I) (j : J) :
    (∑ e : Tie R, if i = e.val.2 then c e.val.1 e.val.2 j * xValue χ t e j else 0) =
    (∑ e : Tie R, if k = e.val.2 then c e.val.1 e.val.2 j * xValue χ t e j else 0) := by
  have he := stationary_along h (read o (U:=U) i k j)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at he
  simp [fan,term,read_row,read_col,coeff,xValue,cell,ite_mul,sub_mul,
    sum_sub_distrib,mul_assoc] at he ⊢
  exact sub_eq_zero.mp he

def value (χ : AddChar (Lattice o R J) K) (t : I → J → K) (u : U) (i : I) :
    Option J → K
  | none => yValue χ u
  | some j => if h : R.rel u i then xValue χ t ⟨(u,i),h⟩ j else 0

theorem value_rank (χ : AddChar (Lattice o R J) K) (t : I → J → K)
    {u v : U} {i : I} (hu : R.rel u i) (hv : R.rel v i) (j l : Option J) :
    value χ t u i j * value χ t v i l = value χ t u i l * value χ t v i j := by
  let e (a : Tie R) : Option J → Lattice o R J
    | none => basePt o R a.val.1
    | some j => cell o R a j
  have he (a : U) (ha : R.rel a i) (s : Option J) :
      value χ t a i s = damp t i s * χ (e ⟨(a,i),ha⟩ s) := by
    cases s <;> simp [value,damp,yValue,xValue,e,ha]
  have H : e ⟨(u,i),hu⟩ j + e ⟨(v,i),hv⟩ l = e ⟨(u,i),hu⟩ l + e ⟨(v,i),hv⟩ j := by
    apply Subtype.ext
    have hh (a : U) (ha : R.rel a i) (s : Option J) :
        (e ⟨(a,i),ha⟩ s).val = row o a +
          (match s with | none => 0 | some j => col o i j) := by
      cases s
      · exact (add_zero _).symm
      · rfl
    simp only [AddSubmonoid.coe_add,hh]; abel
  simp only [he u hu,he v hv]
  have hh := congrArg χ H
  rw [AddChar.map_add_eq_mul,AddChar.map_add_eq_mul] at hh
  linear_combination damp t i j * damp t i l * hh

theorem value_prod (χ : AddChar (Lattice o R J) K) (t : I → J → K)
    (a : I → U) (ha : ∀ i, R.rel (a i) i) (j : J) :
    (∏ i, value χ t (a i) i (some j)) = (∏ i, t i j) * ∏ i, yValue χ (a i) := by
  let e (i : I) : Tie R := ⟨(a i,i),ha i⟩
  have hx (i : I) : value χ t (a i) i (some j) = t i j * χ (cell o R (e i) j) :=
    dite_eq_left (ha i)
  simp only [hx,prod_mul_distrib,yValue]
  rw [← basis_sum,← basis_sum,cell_sum o R e (fun _ => rfl)]

theorem value_off (χ : AddChar (Lattice o R J) K) (t : I → J → K)
    {u : U} {i : I} (h : ¬R.rel u i) (j : J) :
    value χ t u i (some j) = 0 := dite_eq_right h

theorem tie_sum (R : Links U I) {f : Tie R → K} {g : U → I → K}
    (hf : ∀ e, f e = g e.val.1 e.val.2)
    (hg : ∀ u i, ¬R.rel u i → g u i = 0) : ∑ e, f e = ∑ u, ∑ i, g u i := by
  let s := univ.filter fun a : U × I => R.rel a.1 a.2
  have hs (x : U × I) : x ∈ s ↔ R.rel x.1 x.2 := by simp [s]
  rw [← Fintype.sum_prod_type' g,← Fintype.sum_subset (s:=s) (f:=fun x : U × I => g x.1 x.2)
    (fun x hx => (hs x).mpr (by_contra fun h => hx (hg _ _ h)))]
  rw [sum_subtype s hs]
  exact sum_congr rfl fun e _ => hf e

theorem station_u (h : stationary (fan o R) (coeff a c t) χ) (u : U) :
    a u * yValue χ u + ∑ i, ∑ j, c u i j * value χ t u i (some j) = 0 := by
  have he := stationary_row h u
  have ht := tie_sum R (g:=fun v i => ∑ j, if u = v then c v i j * value χ t v i (some j) else 0)
    (f:=fun e => ∑ j, if u = e.val.1 then c e.val.1 e.val.2 j * xValue χ t e j else 0)
    (fun e => by simp [value,e.property]) (fun v i hv => by simp [value_off χ t hv])
  rw [ht,sum_eq_single_of_mem u (mem_univ u) (by intro v _ hv; simp [Ne.symm hv])] at he
  simpa using he

theorem station_i (h : stationary (fan o R) (coeff a c t) χ) (i k : I) (j : J) :
    (∑ u, c u i j * value χ t u i (some j)) = ∑ u, c u k j * value χ t u k (some j) := by
  have ht (i : I) := tie_sum R
    (g:=fun u a => if i = a then c u a j * value χ t u a (some j) else 0)
    (f:=fun e => if i=e.val.2 then c e.val.1 e.val.2 j * xValue χ t e j else 0)
    (fun e => by simp [value,e.property]) (fun u a hv => by simp [value_off χ t hv])
  have he := stationary_flow h i k j
  rw [ht i,ht k] at he
  simpa using he

end Rack

end
end GFGStep
end

/- TraceGeometry -/
section
open Finset
open scoped Classical
namespace GFGStep
noncomputable section
open TgfqtShortProof.Toric
open TgfqtShortProof.Toric.Table
variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {I J : Type} [Fintype I] [Fintype J] {W : IntermediateField k K}
variable {α : J → K}
open Polynomial TgfqtShortProof.ProductFiber

variable {β : J → K} {b : K}

variable {B : Type} [Fintype B] {c : I → B → Option J → K} {h : I → J → K}

variable {r : J}

def extensionRow (d : B → Option J → K) (g : J → K) (a : Option B) (j : J) : K :=
  match a with
  | none => g j
  | some t => d t (some j)

def ExtendedRank (k : Type) [Field k] [Algebra k K]
    (M : Option B → J → K) : Prop :=
  ∀ s : Finset J, s.card < Fintype.card J →
    AlgebraicIndependent k (fun e : Option B × ↥s => M e.1 e.2.val)

theorem extend_full {M : Option B → J → K}
    (hsum : ∀ t, (∑ j, M t j) ∈ (algebraMap k K).range)
    (hi : AlgebraicIndependent k (fun e : Option B × Core r => M e.1 e.2.val))
    (s : Finset J) (hs : s.card = Fintype.card J-1) :
    AlgebraicIndependent k (fun e : Option B × ↥s => M e.1 e.2.val) := by
  have hpos := Fintype.card_pos_iff.mpr ⟨r⟩
  apply exchange_card hi
  · rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,hs,core_card]
  intro W hw e
  obtain ⟨a,ha⟩ := card_eq_one.mp (show sᶜ.card = 1 by rw [card_compl,hs];omega)
  have ht (j : J) (hj : j ≠ a) : M e.1 j ∈ W :=
    hw (e.1,⟨j,by by_contra hn;have he := mem_compl.mpr hn;rw [ha,mem_singleton] at he; contradiction⟩)
  by_cases h : e.2.val = a
  · change M _ _ ∈ W
    rw [h]
    exact solve_single a (g:=M e.1) (f:=fun _ => 1) (by simp : ∑ j, (1:K) * M e.1 j = ∑ j, M e.1 j)
      (in_intermediate_of_ground (hsum _)) (fun _ => W.one_mem) one_ne_zero ht
  exact ht _ h

omit [Fintype I] in
theorem rank_extended (hc : ∀ i a, Line α (c i a)) (hh : ∀ i, ∑ j, h i j = 1)
    (hi : AlgebraicIndependent k (traceTests r c h β)) (i : I) :
    ExtendedRank k (extensionRow (c i) (h i)) := by
  let M := extensionRow (c i) (h i)
  have hs (t) : (∑ j, M t j) ∈ (algebraMap k K).range := by
    cases t with
    | none => simp [M,extensionRow,hh]
    | some a => simp [M,extensionRow,(hc i a).zero]
  have hx : AlgebraicIndependent k (fun e : Option B × Core r => M e.1 e.2.val) := by
    have he : (fun e : Option B × Core r => M e.1 e.2.val) =
        traceTests r c h β ∘ fun e => some (i,e) := by funext x;rcases x with ⟨_|t,j⟩ <;> rfl
    rw [he]; exact hi.comp _ (fun _ _ e => congrArg Prod.snd (Option.some.inj e))
  intro s hlt
  obtain ⟨t,ht,_,he⟩ := exists_subsuperset_card_eq (subset_univ s)
    (show s.card ≤ Fintype.card J-1 by omega) (by rw [card_univ];omega)
  let f : Option B × ↥s → Option B × ↥t := fun e => (e.1,⟨e.2.val,ht e.2.property⟩)
  have hin : Function.Injective f := fun u v e =>
    Prod.ext (congrArg (Prod.fst (β:=↥t)) e) (Subtype.ext (congrArg (fun z => z.2.val) e))
  exact (extend_full hs hx t he).comp f hin

def TraceRank (M : Option B → J → K) : Prop :=
  ∀ (X : J → K) (Y : Option B → K), (∃ j, X j ≠ 0) → Y none ≠ 0 →
    (∀ j, X j ≠ 0 → ∑ a, M a j * Y a = 0) →
    (∀ a, a ≠ none → Y a ≠ 0 → ∑ j, M a j * X j = 0) → False

set_option maxHeartbeats 500000 in
theorem ExtendedRank.good {M : Option B → J → K} (hr : ExtendedRank k M)
    (hs : ∀ a, ∑ j, M a j = if a=none then 1 else 0) : TraceRank M := by
  rintro X Y ⟨j,hj⟩ hy hcol hrow
  let s := univ.filter fun j => X j ≠ 0
  let t := univ.filter fun a => Y a ≠ 0
  have hn : none ∈ t := mem_filter.mpr ⟨mem_univ _,hy⟩
  have ht : s.card < Fintype.card J := by
    apply lt_of_not_ge
    intro h
    have he : univ = s := (eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ];exact h)).symm
    have hh := sum_eq_zero (s:=univ) (fun i hi =>
      hcol i (mem_filter.mp (show i ∈ s by rw [← he];exact hi)).2)
    rw [sum_comm] at hh
    simp only [← sum_mul,hs,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at hh
    exact hy hh
  have hd := hr s ht
  by_cases h : t.card ≤ s.card
  · let f : ↥s → ↥t → K := fun i a => M a.val i.val
    have hu : AlgebraicIndependent k (fun e : ↥s × ↥t => f e.1 e.2) :=
      hd.comp (fun e : ↥s × ↥t => (e.2.val,e.1))
        (fun _ _ he => Prod.ext (congrArg Prod.snd he) (Subtype.ext (congrArg Prod.fst he)))
    apply independent_matrix f hu (by simpa using h) (x:=fun a => Y a.val) (i:=⟨_,hn⟩) hy
    intro i
    rw [← hcol i.val (mem_filter.mp i.property).2]
    change (∑ a : ↥t, M a.val i.val * Y a.val) = _
    rw [sum_coe_sort t (fun a => M a i.val * Y a)]
    exact Fintype.sum_subset fun a ha => mem_filter.mpr ⟨mem_univ _,(mul_ne_zero_iff.mp ha).2⟩
  let u := t.erase none
  let f : ↥u → ↥s → K := fun a i => M a.val i.val
  have hu : AlgebraicIndependent k (fun e : ↥u × ↥s => f e.1 e.2) :=
    hd.comp (fun e : ↥u × ↥s => (e.1.val,e.2))
      (fun _ _ he => Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (Prod.snd (α:=Option B)) he))
  have hs : s.card ≤ u.card := by rw [show u=t.erase none from rfl,card_erase_of_mem hn];omega
  apply independent_matrix f hu (by simpa using hs) (x:=fun i => X i.val)
    (i:=⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩) hj
  intro a
  obtain ⟨ha,hb⟩ := mem_erase.mp a.property
  rw [← hrow a.val ha (mem_filter.mp hb).2]
  change (∑ i : ↥s, M a.val i.val * X i.val) = _
  rw [sum_coe_sort s (fun i => M a.val i * X i)]
  exact Fintype.sum_subset fun i hi => mem_filter.mpr ⟨mem_univ _,(mul_ne_zero_iff.mp hi).2⟩

def traceIntercept (α : J → K) (h : I → J → K) (b : K) :=
  (∑ i, ∑ j, α j * h i j) - b

omit [Fintype B] in
theorem intercept_ne [Nonempty I] [Nontrivial J]
    (hin : Function.Injective α) (hα : ∀ j, α j ∈ (algebraMap k K).range)
    (hb : b ∈ (algebraMap k K).range)
    (hh : ∀ i, ∑ j, h i j = 1) (hi : AlgebraicIndependent k (traceTests r c h β)) :
    traceIntercept α h b ≠ 0 := by
  intro he
  have ht := sub_eq_zero.mp he
  let f (ix : I × Core r) := h ix.1 ix.2.val
  have hu : AlgebraicIndependent k f := by
    have he : f = traceTests r c h β ∘ (fun e => some (e.1,none,e.2)) := rfl
    rw [he]
    exact hi.comp _ (by rintro ⟨i,j⟩ ⟨m,l⟩ h;simpa using h)
  let i := Classical.arbitrary I
  obtain ⟨u,hu'⟩ := exists_ne r
  let e : I × Core r := (i,⟨u,hu'⟩)
  have hl := Cost.subset (k:=k) (univ.erase e) f
  have hc := hl.lower hu (by
    intro W _ hf g
    have ha (j) : α j ∈ W := in_intermediate_of_ground (hα j)
    have hs (m) : (∑ j, (1:K)*h m j) = 1 := by simp [hh]
    have ho (m : I) (hm : m ≠ i) (j : J) : h m j ∈ W := by
      have hw (j) (hj : j ≠ r) : h m j ∈ W := hf (m,⟨j,hj⟩)
        (mem_erase.mpr ⟨fun he => hm (congrArg Prod.fst he),mem_univ _⟩)
      by_cases hj : j = r
      · subst j
        exact solve_single r (hs _) W.one_mem (fun _ => W.one_mem) one_ne_zero hw
      exact hw _ hj
    by_cases hg : g = e
    · subst g
      have hw : (∑ j, α j * h i j) ∈ W := by
        have hx : (∑ t ∈ univ.erase i, ∑ j, α j * h t j) ∈ W :=
          W.sum_mem fun t ht => W.sum_mem fun j _ => W.mul_mem (ha j) (ho t (mem_erase.mp ht).1 j)
        rw [← add_sum_erase _ _ (mem_univ i)] at ht
        have hz : b ∈ W := in_intermediate_of_ground hb
        rw [← ht] at hz
        simpa using W.sub_mem hz hx
      refine close_pair (hs i) rfl W.one_mem hw (fun _ => W.one_mem) ha r u
        (by simp [sub_ne_zero,hin.ne hu']) ?_ u
      intro j hj hj'
      exact hf (i,⟨j,hj⟩) (mem_erase.mpr ⟨fun he => hj'
        (congrArg Subtype.val (congrArg Prod.snd he)), mem_univ _⟩)
    exact hf _ (mem_erase.mpr ⟨hg,mem_univ _⟩))
  exact (card_erase_lt_of_mem (mem_univ e)).not_ge (by rwa [card_univ])

structure TracePerfect (α β : J → K) (b : K)
    (c : I → B → Option J → K) (h : I → J → K) : Prop where
  simple : Perfect c β
  normal : ∀ i, ∑ j, h i j = 1
  coeff : ∀ i j, h i j ≠ 0
  intercept : traceIntercept α h b ≠ 0
  rank : ∀ i, TraceRank (extensionRow (c i) (h i))
  clear : IsEmpty (TraceFailure α β b c h)

theorem trace_perfect [IsAlgClosed K] [Nonempty I]
    {p : ℕ} [CharP K p] (hn : Fintype.card I < p * Fintype.card J)
    (hm : 2 ≤ Fintype.card J) (he : Fintype.card B ≤ Fintype.card J-1)
    (hin : Function.Injective α) (hz : ∀ j, β j ≠ 0)
    (hα : ∀ j, α j ∈ (algebraMap k K).range)
    (hβ : ∀ j, j ≠ r → β j ∈ (algebraMap k K).range)
    (hb : b ∈ (algebraMap k K).range)
    (hc : ∀ i a, Line α (c i a)) (hh : ∀ i, ∑ j, h i j = 1)
    (hi : AlgebraicIndependent k (traceTests r c h β)) :
    TracePerfect α β b c h := by
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp hm
  have ho : AlgebraicIndependent k (tests r c β) := by
    let f : Param I B r → extraTests I B r := fun e => e.map fun u => (u.1,some u.2.1,u.2.2)
    have he : tests r c β = traceTests r c h β ∘ f := by
      funext u
      rcases u with _|⟨i,a,j⟩ <;> rfl
    rw [he]
    exact hi.comp f (by rintro (_|⟨i,a,j⟩) (_|⟨l,b,t⟩) e <;> simp [f] at e ⊢;exact e)
  refine ⟨perfect hm he hin hz hc hα hβ ho,hh,?_,intercept_ne hin hα hb hh hi,?_,
    trace_regular hn hin hα hβ hb hc hh hi⟩
  · intro i j
    exact ((rank_extended hc hh hi i) {j} (by rw [card_singleton];omega)).ne_zero (none,⟨j,by simp⟩)
  intro i
  apply (rank_extended hc hh hi i).good
  rintro (_|a)
  · simp [extensionRow,hh]
  simp [extensionRow,(hc i a).zero]

structure TableStress (α β : J → K) (b : K)
    (c : I → B → Option J → K) (h : I → J → K) where
  s : I → Option B → Option J → K
  u : K
  same : ∀ i, s i none none = u
  rank : ∀ i a d j l, s i a j * s i d l = s i a l * s i d j
  prod : ∀ (a : I → Option B) j,
    (∏ i, s i (a i) (some j)) = β j * ∏ i, s i (a i) none
  balance : ∀ i a, ∑ j, c i a j * s i (some a) j = 0
  intercept : traceIntercept α h b * u + ∑ i, ∑ j, h i j * s i none (some j) = 0
  flux : I → J → K
  flow : ∀ i k j, flux i j = flux k j
  field : ∀ i j, flux i j = ∑ a, extensionRow (c i) (h i) a j * s i a (some j)

variable (D : TableStress α β b c h)

theorem TableStress.pivot {i : I} {j : J} (h : D.flux i j ≠ 0) :
    ∃ a : I → Option B, ∀ t, D.s t (a t) none ≠ 0 := by
  have hh (t : I) : ∃ d, D.s t d (some j) ≠ 0 := by
    by_contra! hn
    apply h
    rw [D.flow i t,D.field];simp [hn]
  choose a ha using hh
  have hv : (∏ i, D.s i (a i) (some j)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => ha i
  rw [D.prod] at hv
  exact ⟨a,fun t => prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).2 t (mem_univ _)⟩

def TableStress.matrix (a : I → Option B) (i : I) (j : J) :=
  D.s i (a i) (some j) / D.s i (a i) none

theorem TableStress.factor {a : I → Option B} (ha : ∀ i, D.s i (a i) none ≠ 0)
    (i : I) (x : Option B) (j : J) :
    D.s i x (some j) = D.s i x none * D.matrix a i j := by
  rw [matrix,← mul_div_assoc,eq_div_iff (ha i),D.rank]

theorem TableStress.product {a : I → Option B} (ha : ∀ i, D.s i (a i) none ≠ 0)
    (j : J) : (∏ i, D.matrix a i j) = β j := by
  simp only [matrix,prod_div_distrib,D.prod]
  exact mul_div_cancel_right₀ _ (prod_ne_zero_iff.mpr fun _ _ => ha _)

theorem TableStress.line {a : I → Option B} (ha : ∀ i, D.s i (a i) none ≠ 0)
    (i : I) (x : B) (hx : D.s i (some x) none ≠ 0) :
    c i x none + ∑ j, c i x (some j) * D.matrix a i j = 0 := by
  have he := D.balance i x
  rw [Fintype.sum_option] at he
  simp only [D.factor ha,mul_left_comm (c i x _) (D.s i (some x) none),
    ← Finset.mul_sum,mul_comm (c i x none),← mul_add] at he
  exact (mul_eq_zero.mp he).resolve_left hx

theorem TableStress.waves {a : I → Option B} (ha : ∀ i, D.s i (a i) none ≠ 0)
    (i : I) (j : J) : D.flux i j =
    D.matrix a i j * (h i j * D.u + ∑ x, c i x (some j) * D.s i (some x) none) := by
  rw [D.field,Fintype.sum_option]
  simp only [extensionRow,D.factor ha,D.same,mul_add,Finset.mul_sum]
  congr 1
  · ring
  exact sum_congr rfl fun _ _ => by ring

theorem TableStress.defect {a : I → Option B} (ha : ∀ i, D.s i (a i) none ≠ 0)
    (hu : D.u = 0) {i : I} {j : J} (hf : D.flux i j ≠ 0) : Nonempty (Defect c β) := by
  refine ⟨⟨D.matrix a,(fun i x => D.s i (some x) none),D.flux i,⟨j,hf⟩,
    D.product ha,D.line ha,fun k l => ?_⟩⟩
  rw [D.flow i k,D.waves ha,hu,mul_zero,zero_add]

theorem TableStress.obstruction {a : I → Option B} (ha : ∀ i, D.s i (a i) none ≠ 0)
    (hu : D.u ≠ 0) (hc : ∀ i x, Line α (c i x)) (hh : ∀ i, ∑ j, h i j = 1)
    (hz : ∀ j, β j ≠ 0) (o : I) : Nonempty (TraceFailure α β b c h) := by
  let Y (i : I) (x : B) := D.s i (some x) none / D.u
  let w (i : I) (j : J) := h i j + ∑ x, c i x (some j) * Y i x
  have hm (i : I) (x : B) (hx : Y i x ≠ 0) :
      ∑ j, (D.matrix a i j + α j) * c i x (some j) = 0 := by
    have h₀ : D.s i (some x) none ≠ 0 :=
      fun hs => hx (by simp [Y,hs])
    have he := D.line ha i x h₀
    rw [(hc i x).origin,add_comm] at he
    simp only [add_mul,sum_add_distrib,mul_comm (D.matrix _ _ _)]
    exact he
  have ht (i : I) : ∑ j, (D.matrix a i j + α j) * w i j =
      ∑ j, (D.matrix a i j + α j) * h i j := by
    simp only [w,mul_add,sum_add_distrib]
    rw [add_eq_left]
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    rw [← sum_mul]
    by_cases hx : Y i x = 0
    · rw [hx,mul_zero]
    rw [hm i x hx,zero_mul]
  refine ⟨⟨⟨D.matrix a, fun j => D.flux o j / D.u,w,D.product ha,?_,?_,?_,?_⟩,
    Y,hm,fun _ _ => rfl⟩⟩
  · intro i j
    exact prod_ne_zero_iff.mp ((D.product ha j).symm ▸ hz j) i (mem_univ i)
  · intro i j
    rw [eq_div_iff hu,D.flow o i,D.waves ha]
    rw [mul_comm (w i j),mul_assoc]
    congr 1
    simp only [w,Y,add_mul,sum_mul,← mul_div_assoc,div_mul_cancel₀ _ hu]
  · intro i
    simp only [w,sum_add_distrib,hh]
    rw [add_eq_left,sum_comm]
    exact sum_eq_zero fun x _ => by rw [← sum_mul,(hc i x).zero,zero_mul]
  · rw [sum_congr rfl (fun i _ => ht i)]
    have he := D.intercept
    simp only [D.factor ha,D.same,traceIntercept,mul_left_comm (h _ _) D.u,← mul_sum] at he
    have hr := (mul_eq_zero.mp (show D.u *
        ((∑ i, ∑ j, α j * h i j) - b + ∑ i, ∑ j, h i j * D.matrix a i j) = 0 by
      rw [mul_add,mul_comm D.u (_-_)];exact he)).resolve_left hu
    simp only [add_mul,sum_add_distrib,mul_comm (D.matrix _ _ _)]
    linear_combination hr

theorem TableStress.star {i : I} (hu : D.u = 0) (hf : ∀ j, D.flux i j = 0)
    (hr : TraceRank (extensionRow (c i) (h i))) (l : Option J) : D.s i none l = 0 := by
  cases l with
  | none => exact (D.same i).trans hu
  | some j =>
    by_contra hj
    let X (l : J) := D.s i none (some l) / D.s i none (some j)
    let Y (a : Option B) := D.s i a (some j)
    have he (a : Option B) (l : J) : D.s i a (some l) = Y a * X l := by
      dsimp [X,Y]
      rw [← mul_div_assoc,eq_div_iff hj,D.rank]
    have hn (a : Option B) : D.s i a none = 0 := by
      apply (mul_eq_zero.mp (show D.s i a none * D.s i none (some j) = 0 by
        rw [D.rank,D.same,hu,mul_zero])).resolve_right hj
    apply hr X Y ⟨j,by simp [X,hj]⟩ hj
    · intro l hl
      have ht := hf l
      rw [D.field] at ht
      simp only [he,← mul_assoc,← sum_mul] at ht
      exact (mul_eq_zero.mp ht).resolve_right hl
    rintro (_|a) ha hy
    · contradiction
    have ht := D.balance i a
    rw [Fintype.sum_option,hn,mul_zero,zero_add] at ht
    simp only [he,mul_left_comm (c i a _) (Y (some a)),← mul_sum] at ht
    exact (mul_eq_zero.mp ht).resolve_left hy

theorem TableStress.plain {i : I} (hs : ∀ l, D.s i none l = 0)
    (hf : ∀ j, D.flux i j = 0) (hr : RowGood (c i)) (a : B) (l : Option J) :
    D.s i (some a) l = 0 := by
  have ht (j : J) : (∑ b, c i b (some j) * D.s i (some b) (some j)) = 0 := by
    have hx := hf j
    rw [D.field,Fintype.sum_option,hs,mul_zero,zero_add] at hx
    exact hx
  have hc (l : Option J) : (∑ b, c i b l * D.s i (some b) l) = 0 := by
    cases l with
    | some j => exact ht j
    | none =>
      have he := sum_eq_zero (s:=univ) (fun b _ => D.balance i b)
      rw [sum_comm,Fintype.sum_option] at he
      simpa only [ht,sum_const_zero,add_zero] using he
  by_contra hl
  let X (j : Option J) := D.s i (some a) j / D.s i (some a) l
  let Y (b : B) := D.s i (some b) l
  have he (b : B) (j : Option J) : D.s i (some b) j = Y b * X j := by
    dsimp [X,Y]
    rw [← mul_div_assoc,eq_div_iff hl,D.rank]
  apply hr X Y ⟨l,by simp [X,hl]⟩ ⟨a,hl⟩
  · intro b hb
    have hu := D.balance i b
    simp only [he,mul_left_comm (c i b _) (Y b),← mul_sum] at hu
    exact (mul_eq_zero.mp hu).resolve_left hb
  intro j hj
  have hu := hc j
  simp only [he,← mul_assoc,← sum_mul] at hu
  exact (mul_eq_zero.mp hu).resolve_right hj

theorem TableStress.zero (hp : TracePerfect α β b c h) (hc : ∀ i x, Line α (c i x))
    (hz : ∀ j, β j ≠ 0) (i : I) (a : Option B) (l : Option J) : D.s i a l = 0 := by
  have hu : D.u = 0 := by
    by_contra hn
    exact hp.clear.false (Classical.choice (D.obstruction (a:=fun _ => none)
      (fun t => by rw [D.same];exact hn) hn hc hp.normal hz i))
  have hf (j) : D.flux i j = 0 := by
    by_contra hn
    obtain ⟨u,ha⟩ := D.pivot hn
    exact hp.simple.empty.false (Classical.choice (D.defect ha hu hn))
  have hs := D.star hu hf (hp.rank i)
  cases a with
  | none => exact hs l
  | some x => exact D.plain hs hf (hp.simple.good i) x l

end
end GFGStep
end

/- PerfectLimit -/
section
open Finset Filter
open scoped Classical
namespace GFGStep
noncomputable section
open TgfqtShortProof Dwork TgfqtShortProof.Toric
open Table
namespace LiftTrace

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K]
variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
variable {α β γ : J → K} {b : K} {c : I → B → Option J → K} {h : I → J → K} {r : J}

theorem push_failure (f : K →+* L) (D : TraceFailure α β b c h) :
    Nonempty (TraceFailure (f ∘ α) (f ∘ β) (f b) (transport f c) (fun i => f ∘ h i)) := by
  refine ⟨⟨⟨(fun i => f ∘ D.d.T i),f ∘ D.d.v,(fun i => f ∘ D.d.w i),?_,?_,?_,?_,?_⟩,
    fun i => f ∘ D.Y i,?_,?_⟩⟩
  · intro j; simp only [Function.comp_apply,← map_prod,D.d.prod]
  · exact fun i j => (map_ne_zero f).mpr (D.d.nz i j)
  · intro i j; simp only [Function.comp_apply,← map_mul,D.d.mul]
  · intro i; simp only [Function.comp_apply,← map_sum,D.d.rows,map_one]
  · simp only [Function.comp_apply,← map_add,← map_mul,← map_sum,D.d.trace]
  · intro i a ha
    simp only [Function.comp_apply,transport,← map_add,← map_mul,← map_sum,
      D.rows i a ((map_ne_zero f).mp ha),map_zero]
  intro i j
  simp only [D.weight,Function.comp_apply,transport,map_add,map_sum,map_mul]

theorem pull_rank {d : Option B → J → K} (f : K →+* L)
    (hr : TraceRank (fun a => f ∘ d a)) : TraceRank d := by
  rintro X Y ⟨j,hj⟩ hy hc hd
  refine hr (f ∘ X) (f ∘ Y) ⟨j,(map_ne_zero f).mpr hj⟩ ((map_ne_zero f).mpr hy) ?_ ?_
  · intro l hl
    simp only [Function.comp_apply,← map_mul,← map_sum,hc l ((map_ne_zero f).mp hl),map_zero]
  intro a ha hy
  simp only [Function.comp_apply,← map_mul,← map_sum,hd a ha ((map_ne_zero f).mp hy),map_zero]

theorem pull_perfect (f : K →+* L)
    (hp : TracePerfect (f ∘ α) (f ∘ β) (f b) (transport f c) (fun i => f ∘ h i)) :
    TracePerfect α β b c h := by
  refine ⟨Perfect.back f hp.simple,?_,fun i j => (map_ne_zero f).mp (hp.coeff i j),?_,?_,
    ⟨fun D => hp.clear.false (Classical.choice (push_failure f D))⟩⟩
  · intro i
    apply f.injective
    rw [map_sum,map_one]
    exact hp.normal i
  · apply (map_ne_zero f).mp
    simp only [traceIntercept,map_sub,map_sum,map_mul]
    exact hp.intercept
  intro i
  apply pull_rank f
  have he : (fun a => f ∘ extensionRow (c i) (h i) a) =
      extensionRow (transport f c i) (f ∘ h i) := by funext a j; cases a <;> rfl
  rw [he];exact hp.rank i

theorem any_field [Nonempty I] {p : ℕ} [CharP K p]
    (hn : Fintype.card I < p * Fintype.card J)
    (hm : 2 ≤ Fintype.card J) (he : Fintype.card B ≤ Fintype.card J - 1)
    (ha : Function.Injective α) (hz : ∀ j, β j ≠ 0) (hc : ∀ i a, Line α (c i a))
    (hh : ∀ i, ∑ j, h i j = 1)
    (hα : ∀ j, α j ∈ (algebraMap k K).range)
    (hβ : ∀ j, j ≠ r → β j ∈ (algebraMap k K).range)
    (hb : b ∈ (algebraMap k K).range)
    (hu : AlgebraicIndependent k (traceTests r c h β)) : TracePerfect α β b c h := by
  let f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)
  let g := f.toRingHom
  have hg (z : K) (h : z ∈ (algebraMap k K).range) :
      g z ∈ (algebraMap k (AlgebraicClosure K)).range := by
    obtain ⟨a,rfl⟩ := h
    exact ⟨a,(f.commutes _).symm⟩
  apply pull_perfect g
  refine trace_perfect (k:=k) (r:=r) hn hm he (g.injective.comp ha)
    (fun j => (map_ne_zero g).mpr (hz j)) (fun j => hg _ (hα j)) (fun j hj => hg _ (hβ j hj))
    (hg _ hb) (fun i a => (hc i a).map g) ?_ ?_
  · intro i; simp only [Function.comp_apply,← map_sum,hh,map_one]
  have hx : traceTests r (transport g c) (fun i => g ∘ h i) (g ∘ β) =
      f ∘ traceTests r c h β := by
    funext u;rcases u with _|⟨i,_|a,j⟩ <;> rfl
  rw [hx]
  exact hu.map' f.injective

variable {M : Type} (U : Ultrafilter M)

theorem rank_event (d : M → Option B → J → K)
    (h : TraceRank (fun a j => collect U (fun m => d m a j))) :
    ∀ᶠ m in (U : Filter M), TraceRank (d m) := by
  by_contra hh
  have hv := Ultrafilter.eventually_not.mpr hh
  simp only [TraceRank,not_forall,not_false_eq_true] at hv
  obtain ⟨X,hX⟩ := hv.choice
  obtain ⟨Y,hY⟩ := hX.choice
  refine h (across U X) (across U Y) (collect_some U X (hY.mono fun _ h => h.1))
    ((ev_nz U _).mpr (hY.mono fun _ h => h.2.1)) ?_ ?_
  · intro j hj
    simp only [across,← map_mul,collect_sum,collect_zero]
    filter_upwards [hY,(ev_nz U _).mp hj] with m hm hj'
    exact hm.2.2.1 j hj'
  intro a ha hy
  simp only [across,← map_mul,collect_sum,collect_zero]
  filter_upwards [hY,(ev_nz U _).mp hy] with m hm hy'
  exact hm.2.2.2.choose a ha hy'

def array (h : M → I → J → K) (i : I) (j : J) := collect U (fun m => h m i j)

omit [Fintype B] [Fintype I] [Fintype J] in
theorem one (x : M → K) :
    collect U x = 1 ↔ ∀ᶠ m in (U : Filter M), x m = 1 := by
  rw [← map_one (collect U : (M → K) →+* _),collect_eq]
  rfl

variable (a z : M → J → K) (t : M → K)
    (C : M → I → B → Option J → K) (H : M → I → J → K)

theorem clear_event
    (h : IsEmpty (TraceFailure (across U a) (across U z) (collect U t)
      (data U C) (array U H))) :
    ∀ᶠ m in (U : Filter M), IsEmpty (TraceFailure (a m) (z m) (t m) (C m) (H m)) := by
  by_contra hh
  have hv : ∀ᶠ m in (U : Filter M), Nonempty (TraceFailure (a m) (z m) (t m) (C m) (H m)) :=
    (Ultrafilter.eventually_not.mpr hh).mono fun _ hm => not_isEmpty_iff.mp hm
  have he : ∀ᶠ m in (U : Filter M), ∃ (T w : I → J → K) (v : J → K) (Y : I → B → K),
      (∀ j, (∏ i, T i j) = z m j) ∧ (∀ i j, T i j ≠ 0) ∧
      (∀ i j, w i j * T i j = v j) ∧ (∀ i, ∑ j, w i j = 1) ∧
      (∑ i, ∑ j, (T i j + a m j) * w i j = t m) ∧
      (∀ i u, Y i u ≠ 0 → ∑ j, (T i j + a m j) * C m i u (some j) = 0) ∧
      (∀ i j, w i j = H m i j + ∑ u, C m i u (some j) * Y i u) :=
    hv.mono fun m ⟨D⟩ => ⟨D.d.T,D.d.w,D.d.v,D.Y,D.d.prod,D.d.nz,D.d.mul,D.d.rows,
      D.d.trace,D.rows,D.weight⟩
  obtain ⟨T,hT⟩ := he.choice
  obtain ⟨w,hw⟩ := hT.choice
  obtain ⟨v,hv⟩ := hw.choice
  obtain ⟨Y,hY⟩ := hv.choice
  refine h.false ⟨⟨array U T,across U v,array U w,?_,?_,?_,?_,?_⟩,array U Y,?_,?_⟩
  · intro j
    simp only [array,collect_prod,across,collect_eq]
    exact hY.mono fun _ h => h.1 j
  · intro i j
    exact (ev_nz U _).mpr (hY.mono fun _ h => h.2.1 i j)
  · intro i j
    simp only [array,across,← map_mul,collect_eq]
    exact hY.mono fun _ h => h.2.2.1 i j
  · intro i
    simp only [array,collect_sum,one]
    exact hY.mono fun _ h => h.2.2.2.1 i
  · simp only [array,across,← map_add,← map_mul,collect_sum,collect_eq]
    exact hY.mono fun _ h => h.2.2.2.2.1
  · intro i u hu
    simp only [array,across,data,← map_add,← map_mul,collect_sum,collect_zero]
    filter_upwards [hY,(ev_nz U _).mp hu] with m hm hu'
    exact hm.2.2.2.2.2.1 i u hu'
  intro i j
  simp only [array,data,← map_mul,collect_sum,← map_add,collect_eq]
  exact hY.mono fun _ h => h.2.2.2.2.2.2 i j

theorem perfect_limit (h : TracePerfect (across U a) (across U z) (collect U t)
      (data U C) (array U H)) :
    ∀ᶠ m in (U : Filter M), TracePerfect (a m) (z m) (t m) (C m) (H m) := by
  have hr (i) : ∀ᶠ m in (U : Filter M), TraceRank (extensionRow (C m i) (H m i)) := by
    apply rank_event
    have he : (fun u j => collect U (fun m => extensionRow (C m i) (H m i) u j)) =
        extensionRow (data U C i) (array U H i) := by funext u j;cases u <;> rfl
    rw [he];exact h.rank i
  have hh (i) : ∀ᶠ m in (U : Filter M), ∑ j, H m i j = 1 := by
    rw [← one,← collect_sum U (fun j m => H m i j)]
    exact h.normal i
  have hn (i j) : ∀ᶠ m in (U : Filter M), H m i j ≠ 0 := (ev_nz U _).mp (h.coeff i j)
  have he : ∀ᶠ m in (U : Filter M), traceIntercept (a m) (H m) (t m) ≠ 0 := by
    have hx := h.intercept
    simp only [traceIntercept,across,array,← map_mul,collect_sum,← map_sub,ev_nz] at hx
    exact hx
  filter_upwards [perfect_event U C z h.simple,eventually_all.mpr hh,
    eventually_all.mpr (fun i => eventually_all.mpr (hn i)),he,eventually_all.mpr hr,
    clear_event U a z t C H h.clear] with m h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

def Spoiled (I B : Type) [Fintype I] [Fintype B] (r : J) (α β γ : J → K)
    (b : K) (x : extraTests I B r → K) : Prop :=
  ∃ (c : I → B → Option J → K) (h : I → J → K) (z : J → K), traceTests r c h z = x ∧
    (∀ i a, Line α (c i a)) ∧ (∀ i, ∑ j, h i j = 1) ∧ (∀ j, z j ≠ 0) ∧
    (∀ j, j ≠ r → z j = β j ∨ z j = γ j) ∧ ¬ TracePerfect α z b c h

theorem spoiled_collect {a y z : M → J → K} {t : M → K} {x : M → extraTests I B r → K}
    (h : ∀ m, Spoiled I B r (a m) (y m) (z m) (t m) (x m)) :
    Spoiled I B r (across U a) (across U y) (across U z) (collect U t) (across U x) := by
  unfold Spoiled at h
  choose c w u hx hc hh hn hu hp using h
  refine ⟨data U c,array U w,across U u,?_,line_collect U c hc,?_,?_,?_,?_⟩
  · have he : traceTests r (data U c) (array U w) (across U u) =
        across U (fun m => traceTests r (c m) (w m) (u m)) := by
      funext l;rcases l with _|⟨i,_|a,j⟩ <;> rfl
    rw [he];simp only [hx]
  · intro i;simp only [array,collect_sum,one]
    exact Eventually.of_forall fun m => hh m i
  · exact fun j => (ev_nz U _).mpr (Eventually.of_forall fun m => hn m j)
  · intro j hj
    simp only [across,collect_eq,← Ultrafilter.eventually_or]
    exact Eventually.of_forall fun m => hu m j hj
  intro H
  obtain ⟨m,hm⟩ := (perfect_limit U a u t c w H).exists
  exact hp m hm

theorem ultraChar {p : ℕ} [CharP K p] : CharP (ultra U K) p :=
  charP_of_injective_ringHom (constantMap U (RingHom.id K)).injective p

open MvPolynomial

theorem avoid (I B : Type) [Fintype I] [Fintype B] [Nonempty I]
    {p : ℕ} [CharP K p] (hn : Fintype.card I < p * Fintype.card J)
    (r : J) (hm : 2 ≤ Fintype.card J) (he : Fintype.card B ≤ Fintype.card J - 1)
    (ha : Function.Injective α) (β γ : J → K) (b : K) :
    ∃ P : MvPolynomial (extraTests I B r) K, P ≠ 0 ∧
      ∀ x, Spoiled I B r α β γ b x → eval x P = 0 := by
  by_contra! h
  let S := extraTests I B r
  have hh (t : Tests S K) : ∃ x : S → K, Spoiled I B r α β γ b x ∧
      ∀ P ∈ t, P ≠ 0 → eval x P ≠ 0 := by
    let d := t.erase 0
    have h₀ : ∏ P ∈ d, P ≠ 0 := prod_ne_zero_iff.mpr fun _ h => (mem_erase.mp h).1
    obtain ⟨x,hb,hx⟩ := h _ h₀
    rw [map_prod] at hx
    exact ⟨x,hb,fun P hp h => prod_ne_zero_iff.mp hx _ (mem_erase.mpr ⟨h,hp⟩)⟩
  choose x hx hv using hh
  let U := testFilter S K
  let _ : Algebra K (ultra U K) := (constantMap U (RingHom.id K)).toAlgebra
  let _ : CharP (ultra U K) p := ultraChar U
  have hi : AlgebraicIndependent K (across U x) := by
    refine collect_independent U (RingHom.id K) rfl x (fun P hp => ?_)
    apply Eventually.filter_mono (Ultrafilter.of_le atTop)
    filter_upwards [eventually_ge_atTop ({P} : Tests S K)] with t ht
    exact hv t P (ht (mem_singleton_self _)) hp
  obtain ⟨c,w,u,hx',hc,hw,hu,hβ,hp⟩ :=
    spoiled_collect U (a:=fun _ => α) (y:=fun _ => β) (z:=fun _ => γ)
      (t:=fun _ => b) (x:=x) hx
  rw [← hx'] at hi
  refine hp (any_field hn hm he ((algebraMap K (ultra U K)).injective.comp ha) hu hc hw
    (fun j => ⟨α j,rfl⟩) ?_ ⟨b,rfl⟩ hi)
  intro j hj
  rcases hβ j hj with h|h
  · exact ⟨β j,h.symm⟩
  exact ⟨γ j,h.symm⟩

open Coord

theorem uniform (I B K : Type) [Fintype I] [Fintype B] [Nonempty I] [Field K]
    {p : ℕ} [CharP K p] (hn : Fintype.card I < p * Fintype.card J)
    (r : J) (hm : 2 ≤ Fintype.card J) (he : Fintype.card B ≤ Fintype.card J - 1) :
    ∃ H : ℕ, ∀ α β γ : J → K, ∀ b : K, Function.Injective α →
      ∀ D : Slots I (Option B) r → Slots I (Option B) r → K, Function.Surjective (mix D) →
      ∀ V : extraTests I B r → Finset K, (∀ i, H < (V i).card) →
      ∃ x, (∀ i, x i ∈ V i) ∧ ¬ Spoiled I B r α β γ b (sweep D x) := by
  by_contra! h
  choose a y z b ha D hD V hV hj using h
  let U := omegaFilter
  let _ : CharP (ultra U K) p := ultraChar U
  have hi : Function.Injective (across U a) := by
    intro i j hh
    obtain ⟨n,hn⟩ := ((collect_eq U _ _).mp hh).exists
    exact ha n hn
  obtain ⟨P,hP,hp⟩ := avoid I B hn r hm he hi (across U y) (across U z) (collect U b)
  let s := fun i => limitSet U (fun n => V n i)
  refine hP (sweep_dense s (fun i => limit_infinite _ (fun n => hV n i))
    (matrix_surj U D hD) ?_)
  intro x hx
  change ∀ i, ∃ f, (∀ n, f n ∈ V n i) ∧ collect U f = x i at hx
  choose f hf hf' using hx
  let X := fun n i => f i n
  have he' : across U X = x := funext hf'
  rw [← he',sweep_collect]
  exact hp _ (spoiled_collect U (fun n => hj n (X n) (fun i => hf i n)))

end LiftTrace

end
end GFGStep
end

/- Hasse -/
section
namespace GFGStep
noncomputable section
open Polynomial Finset BigOperators
open scoped Classical

lemma coeff_finset_sum' {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha]

section HasseDerivBinomial

end HasseDerivBinomial

section StepanovAuxiliary

def polyOfVec {K : Type*} [CommRing K] (D : ℕ) (v : Fin D → K) : K[X] :=
  ∑ t : Fin D, C (v t) * X ^ (t : ℕ)

lemma polyOfVec_natDegree_lt {K : Type*} [CommRing K] {D : ℕ} (hD : 0 < D)
    (v : Fin D → K) : (polyOfVec D v).natDegree < D := by
  unfold polyOfVec
  refine (natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  exact ⟨hD, fun t _ => (natDegree_C_mul_X_pow_le (v t) (t : ℕ)).trans_lt t.2⟩

lemma coeff_polyOfVec {K : Type*} [CommRing K] (D : ℕ) (v : Fin D → K) (t : Fin D) :
    (polyOfVec D v).coeff (t : ℕ) = v t := by
  unfold polyOfVec
  rw [coeff_finset_sum', Finset.sum_eq_single t]
  · simp
  · intro s _ hst
    have hne : (t : ℕ) ≠ (s : ℕ) := fun h => hst (Fin.ext h.symm)
    rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h hne]
  · intro ht; exact absurd (Finset.mem_univ t) ht

lemma polyOfVec_add {K : Type*} [CommRing K] (D : ℕ) (v w : Fin D → K) :
    polyOfVec D (v + w) = polyOfVec D v + polyOfVec D w := by
  simp [polyOfVec, map_add, add_mul, Finset.sum_add_distrib]

lemma polyOfVec_smul {K : Type*} [CommRing K] (D : ℕ) (a : K) (v : Fin D → K) :
    polyOfVec D (a • v) = C a * polyOfVec D v := by
  simp only [polyOfVec, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => by ring

end StepanovAuxiliary

end
end GFGStep
end

/- Exponents -/
section
namespace GFG

def cut (n : ℕ) := 5 * n / 6

def width (j k : ℕ) := j - k - 1

set_option maxRecDepth 4096 in
theorem field_gap (q : ℝ) (hq : 10 ^ 200 < q) :
    (10 : ℝ) ^ 8 ≤ q ^ (1 / 24 : ℝ) := by
  have h : ((10 : ℝ) ^ 8) ^ 24 ≤ q := by
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ (by norm_num) (by decide : 8 * 24 ≤ 200)) hq.le
  have hh := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 1 / 24)
  rw [← Real.rpow_natCast_mul (by positivity), show (↑(24:ℕ) : ℝ) * (1 / 24) = 1 by norm_num,
    Real.rpow_one] at hh
  exact hh

set_option maxRecDepth 4096 in
theorem absorb {q : ℝ} (hq : 10 ^ 200 < q) (d : ℕ) :
    (d : ℝ) ^ 4 * 10 ^ (6 * d) * q ^ (11 * (d : ℝ) / 12) ≤
      q ^ (23 * (d : ℝ) / 24) := by
  have hq0 : 0 < q := lt_trans (pow_pos (by norm_num : (0:ℝ) < 10) 200) hq
  have hd : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  have hbase : (2 : ℝ) ^ 4 * 10 ^ 6 ≤ q ^ (1 / 24 : ℝ) :=
    le_trans (by norm_num) (field_gap q hq)
  calc
    _ ≤ (2 ^ d : ℝ) ^ 4 * 10 ^ (6 * d) * q ^ (11 * (d : ℝ) / 12) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hd _) (by positivity)) (by positivity)
    _ = ((2 : ℝ) ^ 4 * 10 ^ 6) ^ d * q ^ (11 * (d : ℝ) / 12) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm d 4]
    _ ≤ (q ^ (1 / 24 : ℝ)) ^ d * q ^ (11 * (d : ℝ) / 12) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0]
      congr 1
      ring

end GFG
end

/- Scale -/
section
open Polynomial Finset
open scoped Classical

namespace GFG

noncomputable def q (F : Type) [Fintype F] : ℝ := Fintype.card F

noncomputable def scale (r : ℝ) (n : ℕ) : ℝ :=
  10 ^ (6 * (n+1)) * r ^ (11 * ((n:ℝ)+1) / 12)

noncomputable def target (r : ℝ) (n : ℕ) : ℝ := r ^ (23 * ((n:ℝ)+1) / 24)

def Huge (r : ℝ) : Prop := 10^200 < r

theorem field_real {F : Type} [Fintype F] (h : 10^200 < Fintype.card F) :
    Huge (q F) := by
  unfold Huge q
  rw [← Nat.cast_ofNat (R := ℝ) (n := 10), ← Nat.cast_pow, Nat.cast_lt]
  exact h

set_option maxRecDepth 4096 in
theorem large_field {r : ℝ} (hr : Huge r) : 128 ≤ r :=
  le_trans (show (128:ℝ) ≤ 10 ^ 3 by norm_num)
    ((pow_le_pow_right₀ (by norm_num) (by decide : 3 ≤ 200)).trans hr.le)

theorem scale_one {r : ℝ} (hr : 1 ≤ r) (n : ℕ) : 1 ≤ scale r n :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (Real.one_le_rpow hr (by positivity))

theorem target_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < target r n :=
  Real.rpow_pos_of_pos hr _

set_option maxRecDepth 4096 in
theorem scale_le {r : ℝ} (hr : Huge r) (n p : ℕ) (hp : p ≤ 4) :
    ((n:ℝ)+1)^p * scale r n ≤ target r n := by
  have h := absorb (q := r) hr (n+1)
  rw [Nat.cast_succ, mul_assoc] at h
  have hl := large_field hr
  have hpos : 0 ≤ scale r n := zero_le_one.trans (scale_one (by linarith) _)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp : (1:ℝ) ≤ n+1) hp) hpos).trans h

theorem abs_sum_bound {α : Type} (s : Finset α) (f : α → ℝ) (B : ℝ)
    (h : ∀ i ∈ s, |f i| ≤ B) : |∑ i ∈ s, f i| ≤ (s.card : ℝ)*B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul s (fun i => |f i|) B h

theorem abs_sum_card {α : Type} {s : Finset α} {f : α → ℝ} {B D : ℝ}
    (hB : 0 ≤ B) (hs : (s.card : ℝ) ≤ D) (h : ∀ i ∈ s, |f i| ≤ B) :
    |∑ i ∈ s, f i| ≤ D * B :=
  (abs_sum_bound s f B h).trans (mul_le_mul_of_nonneg_right hs hB)

theorem abs_monic_sum {F : Type} [Field F] [Fintype F] {m : ℕ}
    {f : F[X] → ℝ} {B : ℝ} (h : ∀ i ∈ M F m, |f i| ≤ B) :
    |∑ i ∈ M F m, f i| ≤ q F ^ m * B := by
  simpa only [card_M,Nat.cast_pow,q] using abs_sum_bound (M F m) f B h

theorem abs_weight {a b B D : ℝ} (ha : 0 ≤ a) (haD : a ≤ D)
    (hb : |b| ≤ B) : |a*b| ≤ D*B := by
  rw [abs_mul, abs_of_nonneg ha]
  exact mul_le_mul haD hb (abs_nonneg _) (ha.trans haD)

end GFG
end

/- Norm -/
section
open Polynomial Finset
open scoped Classical

namespace GFG

variable {F K : Type} [Field F] [Field K] [Fintype F] {p : F[X]}

theorem frob_iterate [Algebra F K] (y : K) (i : ℕ) :
    (FiniteField.frobeniusAlgHom F K ^ i) y = y ^ (Fintype.card F ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',AlgHom.mul_apply,ih,pow_succ, pow_mul]
    rfl

end GFG
end

/- Bessel -/
section
open Polynomial Finset
open scoped Classical

namespace GFG
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d k : ℕ}

variable {I U : Type} [Fintype I] [Fintype U]

theorem complex_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]; rfl

end
end GFG
end

/- Units -/
section
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

namespace GFG

variable {F : Type} [Field F] {p f g u : F[X]}

theorem crt_pair (hc : IsCoprime f g) (x y : F[X]) :
    ∃ v : F[X], f ∣ v-x ∧ g ∣ v-y := by
  obtain ⟨a,b,he⟩ := hc
  refine ⟨x+f*(a*(y-x)),⟨a*(y-x),by ring⟩,⟨b*(x-y),?_⟩⟩
  calc
    _ = (x-y)*(1-a*f) := by ring
    _ = _ := by rw [show 1-a*f = b*g by rw [← he];ring];ring

variable [Fintype F]

end GFG
end
