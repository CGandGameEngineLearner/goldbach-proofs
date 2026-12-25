import Mathlib
import Conjectures.Goldbach.FqMonicThreeIrreducibles.CurveCounts

noncomputable section
open Polynomial Finset GoldbachDesk.Hayes
namespace SunLow

variable {F : Type} [Field F]

def lifted (g Q : F[X]) (n : F) (d : ℕ) : Polynomial F[X] :=
  C g * Q.map C - C (C n) * X^d

lemma lifted_eval (g Q : F[X]) (n x y : F) (d : ℕ) :
    planeEval (lifted g Q n d) x y = g.eval x * Q.eval y - n*y^d := by
  have he : (Q.map C).map (evalRingHom x) = Q := by
    rw [Polynomial.map_map,show (evalRingHom x).comp C = RingHom.id F from by ext t;simp, Polynomial.map_id]
  simp only [planeEval,lifted,Polynomial.map_sub,Polynomial.map_mul,map_C,Polynomial.map_pow,
    map_X,he,eval_sub,eval_mul,eval_C,eval_pow,eval_X,coe_evalRingHom]

lemma lifted_irred {g Q : F[X]} {n : F} {d : ℕ} (hn : n ≠ 0) (hs : g.Separable)
    (hg : 0 < g.natDegree) (hq : Q.natDegree ≤ d) (h0 : Q.coeff 0 = 1)
    (hd : 0 < d) : Irreducible (lifted g Q n d) := by
  obtain ⟨p,_,hp,hpg⟩ := exists_monic_irreducible_factor g (by
    intro h; exact hg.ne' (natDegree_eq_zero_of_isUnit h))
  let f := lifted g Q n d
  have htop : f.coeff d = g * C (Q.coeff d) - C n := by
    simp [f,lifted,coeff_map]
  have hlo (i : ℕ) (hi : i < d) : f.coeff i = g * C (Q.coeff i) := by
    simp [f,lifted,hi.ne,coeff_map]
  have he : f.coeff 0 = g := by rw [hlo 0 hd,h0,map_one,mul_one]
  have hu (a : F[X]) (ha : a ∣ g) (ha' : a ∣ f.coeff d) : IsUnit a := by
    rw [htop] at ha'
    have h := dvd_sub (ha.mul_right (C (Q.coeff d))) ha'
    rw [sub_sub_cancel] at h
    exact isUnit_of_dvd_unit h (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn))
  have hp' : ¬ p ∣ f.coeff d := fun h => hp.not_isUnit (hu p hpg h)
  have hf : f.natDegree = d := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (fun h => hp' (by rw [h];exact dvd_zero _))
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hq))
      ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow _)))
  have hf0 : f ≠ 0 := by intro h;rw [h,natDegree_zero] at hf; omega
  have hdeg : f.degree = (d:WithBot ℕ) := by rw [degree_eq_natDegree hf0,hf]
  change Irreducible f
  refine irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime) ?_ ?_ ?_ ?_ ?_
  · rw [Ideal.mem_span_singleton, ← coeff_natDegree,hf]
    exact hp'
  · intro i hi
    rw [hdeg] at hi
    rw [Ideal.mem_span_singleton,hlo i (by exact_mod_cast hi)]
    exact hpg.mul_right _
  · rw [hdeg]
    exact_mod_cast hd
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,he,sq]
    exact fun h => hp.not_isUnit (hs.squarefree p h)
  · refine isPrimitive_iff_isUnit_of_C_dvd.mpr fun a ha => ?_
    have h := (C_dvd_iff_dvd_coeff a f).mp ha
    exact hu a (by rw [← he];exact h 0) (h d)

def overhead (d : ℕ) := planeErrorConstant ((4+d)*((4+d)+4))

theorem lifted_count [Fintype F] {g Q : F[X]} {n : F} {d : ℕ}
    (hn : n ≠ 0) (hs : g.Separable) (hg : 0 < g.natDegree) (hg' : g.natDegree ≤ 4)
    (hq : Q.natDegree ≤ d) (h0 : Q.coeff 0 = 1) (hd : 0 < d) :
    ∑ x : F, (planeFibre (lifted g Q n d) x).card ≤
      Fintype.card F + overhead d * Nat.sqrt (Fintype.card F) := by
  refine irreduciblePlanePointCount _ (4+d) (lifted_irred hn hs hg hq h0 hd) ?_
  unfold lifted
  refine planeBudgetSub ?_ ?_
  · intro j hj
    rw [coeff_C_mul,coeff_map] at hj ⊢
    have hj' : j ≤ d := by
      by_contra! h
      rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt h),map_zero,mul_zero] at hj
      contradiction
    have h1 := natDegree_mul_le (p:=g) (q:=C (Q.coeff j))
    rw [natDegree_C,add_zero] at h1
    omega
  · intro j hj
    rw [coeff_C_mul_X_pow] at hj ⊢
    split at hj <;> simp_all

lemma fibre [Fintype F] {G : Polynomial F[X]} {x y : F} :
    y ∈ planeFibre G x ↔ planeEval G x y = 0 := by
  classical
  simp [planeFibre]

lemma pinned_count [Fintype F] {g : F[X]} {n : F}
    (hg : 0 < g.natDegree) (hg' : g.natDegree ≤ 4) (hn : n ≠ 0)
    (b : F) (S : Finset F) (h : ∀ x ∈ S, g.eval x * b^4 = n) : S.card ≤ 4 := by
  classical
  by_cases hb : b = 0
  · have hS : S = ∅ := eq_empty_of_forall_notMem fun x hx => hn (by simpa [hb] using (h x hx).symm)
    simp [hS]
  let f := g * C (b^4) - C n
  have hd : f.natDegree = g.natDegree := by
    have he := natDegree_mul_C (p:=g) (pow_ne_zero 4 hb)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C,he];exact hg)).trans he
  have hf : f ≠ 0 := fun he => by rw [he,natDegree_zero] at hd;omega
  refine (card_le_card (t:=f.roots.toFinset) ?_).trans
    (f.roots.toFinset_card_le.trans ((card_roots' f).trans (hd.le.trans hg')))
  intro x hx
  rw [Multiset.mem_toFinset,mem_roots hf,IsRoot.def]
  simp [f,h x hx]

def ASform (p : ℕ) (c : F) : F[X] := (1 - X^(p-1) + C c * X^p)^4

theorem as_plane_count [Fintype F] [DecidableEq F] {g : F[X]} {n : F}
    (hn : n ≠ 0) (hs : g.Separable) (hg : 0 < g.natDegree) (hg' : g.natDegree ≤ 4)
    {p : ℕ} (hp : 1 < p) (c : F) :
    (univ.filter (fun z : F × F => g.eval z.1 * (z.2^p - z.2 + c)^4 = n)).card ≤
      Fintype.card F + (overhead (4*p) * Nat.sqrt (Fintype.card F) + 4) := by
  classical
  have hp0 : 0 < p := by omega
  have hq : (ASform p c).natDegree ≤ 4*p := by
    rw [ASform,natDegree_pow]
    exact Nat.mul_le_mul_left _ ((natDegree_add_le _ _).trans
      (max_le ((natDegree_sub_le _ _).trans (by rw [natDegree_one,natDegree_X_pow];omega))
        ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow _))))
  have h0 : (ASform p c).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    simp [ASform,show p-1 ≠ 0 by omega,hp0.ne']
  let G := lifted g (ASform p c) n (4*p)
  have hc := lifted_count hn hs hg hg' hq h0 (by omega)
  let S := univ.filter (fun z : F × F => g.eval z.1 * (z.2^p - z.2 + c)^4 = n)
  have hcut := card_filter_add_card_filter_not (s:=S) (fun z => z.2 ≠ 0)
  change S.card ≤ _
  rw [← hcut,← Nat.add_assoc]
  refine Nat.add_le_add ?_ ?_
  · refine le_trans ?_ hc
    change _ ≤ ∑ i : F, (planeFibre G i).card
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun z : F × F => (⟨z.1,z.2⁻¹⟩ : Σ _ : F, F)) ?_ ?_
    · rintro ⟨x,t⟩ hz
      obtain ⟨h,hne⟩ := mem_filter.mp hz
      have hh : g.eval x * (t^p-t+c)^4 = n := (mem_filter.mp h).2
      change t ≠ 0 at hne
      refine mem_sigma.mpr ⟨mem_univ _,fibre.mpr ?_⟩
      change planeEval G x t⁻¹ = 0
      have he : 1 - (t⁻¹)^(p-1) + c * (t⁻¹)^p = (t^p - t + c) * (t⁻¹)^p := by
        have ha : (t⁻¹)^(p-1) = t * (t⁻¹)^p := by
          conv_rhs => rw [← Nat.sub_add_cancel hp0, pow_succ]
          field_simp
        rw [ha,inv_pow]
        field_simp
        <;> ring
      rw [lifted_eval,sub_eq_zero,ASform,eval_pow,eval_add,eval_sub,eval_one,eval_mul,
        eval_C,eval_pow,eval_pow,eval_X,he,mul_pow,←mul_assoc,hh,←pow_mul,Nat.mul_comm p]
    · intro z hz w hw he
      exact Prod.ext (congrArg Sigma.fst he)
        (inv_injective (congrArg (fun i : Σ _ : F, F => i.2) he))
  · let U := univ.filter (fun x : F => g.eval x * c^4 = n)
    refine le_trans ?_ (pinned_count hg hg' hn c U (fun x hx => (mem_filter.mp hx).2))
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro z hz
      obtain ⟨h,hne⟩ := mem_filter.mp hz
      have hz' := not_not.mp hne
      exact mem_filter.mpr ⟨mem_univ _,by simpa [hz',hp0.ne'] using (mem_filter.mp h).2⟩
    · intro z hz w hw he
      exact Prod.ext he ((not_not.mp (mem_filter.mp hz).2).trans (not_not.mp (mem_filter.mp hw).2).symm)

end SunLow
