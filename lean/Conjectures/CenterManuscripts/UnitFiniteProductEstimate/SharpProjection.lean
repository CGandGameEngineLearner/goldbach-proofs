import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.ExtrapolationSchedule

-- PrimeCancel

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}

lemma prod_discount {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : v (x*y) = 1) :
    logHeight₁ (x*y) + |log (v x)| ≤ logHeight₁ x + logHeight₁ y := by
  classical
  have ha {a b : ℝ} (h1 : 0 < a) (h2 : 0 < b) : log⁺ (a*b) ≤ log⁺ a + log⁺ b := by
    change max 0 (log (a*b)) ≤ max 0 (log a) + max 0 (log b)
    rw [log_mul h1.ne' h2.ne']
    exact max_le (add_nonneg (le_max_left ..) (le_max_left ..))
      (add_le_add (le_max_right ..) (le_max_right ..))
  have hf (a : K) (hn : a ≠ 0) : Function.HasFiniteSupport (fun w : FinitePlace K ↦ log⁺ (w a)) := by
    refine (FinitePlace.hasFiniteMulSupport hn).subset ?_
    intro w hw
    change log⁺ (w a) ≠ 0 at hw
    change w a ≠ 1
    exact fun e ↦ hw (by simp [e])
  let S := insert v ((hf x hx).toFinset ∪ (hf y hy).toFinset ∪ (hf (x*y) (mul_ne_zero hx hy)).toFinset)
  have he (a : K) (hn : a ≠ 0) (hs : (hf a hn).toFinset ⊆ S) :
      (∑ᶠ w : FinitePlace K, log⁺ (w a)) = ∑ w ∈ S, log⁺ (w a) :=
    finsum_eq_sum_of_support_subset _ fun i hi ↦ hs (((hf a hn).mem_toFinset).mpr hi)
  have hb : |log (v x)| ≤ ∑ w ∈ S, (log⁺ (w x) + log⁺ (w y) - log⁺ (w (x*y))) := by
    apply le_trans _ (single_le_sum (f := fun w : FinitePlace K ↦
      log⁺ (w x) + log⁺ (w y) - log⁺ (w (x*y))) (fun w _ ↦ sub_nonneg.mpr (by
        rw [map_mul]; exact ha (FinitePlace.pos_iff.mpr hx) (FinitePlace.pos_iff.mpr hy)))
      (mem_insert_self v _))
    rw [h,show log⁺ 1 = 0 by simp,sub_zero]
    have hl := congrArg log h
    rw [map_mul,log_mul (FinitePlace.pos_iff.mpr hx).ne' (FinitePlace.pos_iff.mpr hy).ne',log_one] at hl
    change _ ≤ max 0 (log (v x)) + max 0 (log (v y))
    rw [abs_le]
    constructor <;> linarith [le_max_left (0:ℝ) (log (v x)),le_max_left (0:ℝ) (log (v y)),
      le_max_right (0:ℝ) (log (v x)),le_max_right (0:ℝ) (log (v y))]
  rw [sum_sub_distrib,sum_add_distrib] at hb
  rw [NumberField.logHeight₁_eq,NumberField.logHeight₁_eq,NumberField.logHeight₁_eq,
    he x hx (by unfold S; grind),he y hy (by unfold S; grind),
    he _ (mul_ne_zero hx hy) (by unfold S; grind),add_assoc,add_add_add_comm
      (∑ w : InfinitePlace K, ↑w.mult * log⁺ (w x))]
  refine add_le_add ?_ (by linarith only [hb])
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [← mul_add,map_mul]
  exact mul_le_mul_of_nonneg_left (ha (InfinitePlace.pos_iff.mpr hx) (InfinitePlace.pos_iff.mpr hy))
    (Nat.cast_nonneg _)

lemma prime_sharp (v : FinitePlace K) (hp : 0 < p) (hs : v (p:K) < 1) (hq : p ≤ normQ v)
    {x : K} (hx : x ≠ 0) :
    logHeight₁ (projectPrime v p x) ≤ Module.finrank ℚ K * logHeight₁ x := by
  obtain ⟨he,he'⟩ := prime_order v hp hs hq
  have ha : |(ord v x:ℝ)| * log (normQ v) = |log (v x)| := by
    rw [← abs_of_pos (logQ_pos v),← abs_mul,← neg_log_eq v hx,abs_neg]
  have hb : |log (v x)| ≤ logHeight₁ x :=
    abs_le.mpr ⟨neg_le.mp (liouville v hx),log_le_height v hx⟩
  have h1 := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (show (ord v (p:K):ℝ) ≤ Module.finrank ℚ K by
    exact_mod_cast he'))
  have h2 := mul_le_mul_of_nonneg_left ((nat_height (K := K) p).trans
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity : 0 < (p:ℝ)) (Nat.cast_le.mpr hq))
      (Nat.cast_nonneg _))) (abs_nonneg (ord v x:ℝ))
  have hz := projectPrime_unit v hp hx
  rw [projectPrime,div_eq_mul_inv] at hz ⊢
  have hh := prod_discount (zpow_ne_zero _ hx) (inv_ne_zero (zpow_ne_zero _
    (Nat.cast_ne_zero.mpr hp.ne'))) hz
  rw [map_zpow₀,log_zpow,abs_mul,logHeight₁_inv,logHeight₁_zpow,logHeight₁_zpow] at hh
  simp only [Int.cast_abs,Nat.cast_natAbs,abs_of_pos (show 0 < (ord v (p:K):ℝ) by exact_mod_cast he)] at hh
  linarith only [h1,h2,hh,congrArg (fun a : ℝ ↦ (Module.finrank ℚ K:ℝ) * a) ha]

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- PrimeExtra

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}

def Raised (s d q : ℕ) (V B δ : ℝ) : Prop :=
  2^(s-1) * mainTerm s d q V δ ≤ δ*B/J s d

def Extra (v : FinitePlace K) (s : ℕ) := ∃ u b z B δ,
  UnitFailure v s u b z B δ ∧
  Raised s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ

lemma raise_bound {d q : ℕ} {V : ℝ} (hs : 4 ≤ s) (hd : 0 < d) (hq : 1 < q)
    (hV : 0 < V) (hδ : 0 < δ) (B : ℝ) :
    ∃ B' ≥ B, Raised s d q V B' δ ∧ U s d q V B' δ ≤ U s d q (2^(s-1)*V) B δ := by
  let T := max (mainTerm s d q (2^(s-1)*V) δ) (δ*B/J s d)
  have hj := J_pos s hd
  have he : δ * (T * J s d / δ) / J s d = T := by field_simp
  have h1 : (1:ℝ) ≤ 2^(s-1) := one_le_pow₀ (by norm_num)
  have hP : 0 < P s d V := by unfold P; positivity
  have hh : 2^(s-1)*mainTerm s d q V δ ≤ mainTerm s d q (2^(s-1)*V) δ := by
    have hm := M_pos s hd hq
    have hp : P s d (2^(s-1)*V) = 2^(s-1)*P s d V := by unfold P; ring
    rw [mainTerm,mainTerm,hp,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl
      (log_le_log (by positivity) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hP.le h1) hm.le) hδ.le))) (by positivity)
  refine ⟨T * J s d / δ,?_,?_,?_⟩
  · rw [ge_iff_le,le_div_iff₀ hδ,mul_comm]
    exact (div_le_iff₀ hj).mp (le_max_right ..)
  · rw [Raised,he]; exact hh.trans (le_max_left ..)
  rw [U,U,he]
  exact mul_le_mul_of_nonneg_left (max_le ((le_mul_of_one_le_left
    (hP.le.trans (mainTerm_ge _ _ _ hV.le _)) h1).trans (hh.trans (le_max_left ..))) le_rfl)
    (C_pos (by omega) hd hq).le

lemma Violation.extra_transfer (h : Violation v s u b z B δ)
    (hn : 4 ≤ n) {w : Fin (n-1) → K} {c : Fin (n-1) → ℤ} {ξ : K}
    {Δ : ℤ} {B' δ' : ℝ} (hΔ : Δ ≠ 0)
    (hu : ∀ i, v (w i) = 1) (hw : ∀ i, w i ≠ 0) (hi : Independent w)
    (hz : ∃ l : ℕ, 0 < l ∧ ξ^l = 1)
    (he : ξ * ∏ i, w i ^ c i = (z*∏ i, u i ^ b i)^Δ)
    (hB : 1 ≤ B') (hb : ∀ i, |(c i:ℝ)| ≤ B') (hd : 0 < δ') (hd' : δ' ≤ 1/2)
    (hle : U n (Module.finrank ℚ K) (normQ v) (2^(n-1)*(∏ i, logHeight₁ (w i))) B' δ' /
        unitFactor n (Module.finrank ℚ K) ≤
      U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ) :
    Extra v n := by
  obtain ⟨_,hne,hv⟩ := h.data
  have hnz := monomial_not_root h.indep hne
  have hy := nontorsion hnz h.root hΔ
  have hx : v (z*∏ i, u i ^ b i) = 1 := by
    obtain ⟨k,hk,hz⟩ := h.root
    rw [map_mul,hv,root_unit v hk hz,one_mul]
  obtain ⟨R,hR,hr,heR⟩ := raise_bound hn (show 0 < Module.finrank ℚ K from Module.finrank_pos) (normQ_gt v)
    (prod_pos (fun i _ ↦ ht_pos hw hi i)) hd B'
  refine ⟨w,c,ξ,R,δ',⟨hn,hu,hw,hi,?_,hz,hB.trans hR,fun i ↦ (hb i).trans hR,by rw [he]; exact hy,hd,hd',?_⟩,hr⟩
  · intro h0
    obtain ⟨l,hl,hξ⟩ := hz
    simp only [h0,Pi.zero_apply,zpow_zero,prod_const_one,mul_one] at he
    rw [he,← zpow_natCast,← zpow_mul] at hξ
    exact nontorsion hnz h.root (mul_ne_zero hΔ (Int.natCast_ne_zero.mpr hl.ne'))
      (sub_eq_zero.mpr hξ.symm)
  · rw [he]
    exact ((div_le_div_of_nonneg_right heR (unitFactor_pos _ Module.finrank_pos).le).trans hle).trans_lt (h.fail.trans_le (neg_le_neg (log_le_log
      (FinitePlace.pos_iff.mpr hy) (close_int v hx Δ))))

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- PrimeGain

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}

section
variable {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {B δ : ℝ}
lemma Violation.gain_original (h : Violation v s u b z B δ) (hv : ∀ i, v (u i) = 1) :
    Extra v s := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hd' : (1:ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast hd
  have hV : 0 < ∏ i, logHeight₁ (u i) := prod_pos (fun i _ ↦ ht_pos h.nonzero h.indep i)
  refine h.extra_transfer h.four (Δ := 1) one_ne_zero hv h.nonzero h.indep h.root
    (by rw [zpow_one]) h.large h.bounded h.pos h.small ?_
  exact prime_budget_same h.four hd (normQ_gt v) h.pos h.small h.large hV (mul_pos (by positivity) hV)
    (prod_control (s := s) h.nonzero h.indep).1
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _) hV.le)
end

variable {u : Fin (n+1) → K} {b : Fin (n+1) → ℤ} {z : K} {B δ : ℝ}

theorem Violation.gain (h : Violation v (n+2) u b z B δ) (hn : 5 ≤ n+2) :
    Extra v (n+2) ∨ Extra v (n+1) := by
  obtain ⟨p,hp,hs,f,hf,hq⟩ := residue_prime v
  have hpq : p ≤ normQ v := by rw [hq]; exact Nat.le_self_pow hf.ne' _
  let d := Module.finrank ℚ K
  let e := ord v (p:K)
  let w i := projectPrime v p (u i)
  let V := ∏ i, logHeight₁ (u i)
  let F := M (n+2) d (normQ v) * P (n+2) d V
  have hd : 0 < d := Module.finrank_pos
  have he : 0 < e := (prime_order v hp.pos hs hpq).1
  have hw (i) : w i ≠ 0 := projectPrime_ne v hp.pos (h.nonzero i)
  have hv (i) : v (w i) = 1 := projectPrime_unit v hp.pos (h.nonzero i)
  have hh2 (i) : 2 * logHeight₁ (w i) ≤ 2 * (d:ℝ) * logHeight₁ (u i) := by
    linarith only [prime_sharp v hp.pos hs hpq (h.nonzero i)]
  have hh (i) : logHeight₁ (w i) ≤ 2 * (d:ℝ) * logHeight₁ (u i) :=
    projectPrime_height v hp.pos hs hpq (h.nonzero i)
  have hV : 0 < V := prod_pos (fun i _ ↦ ht_pos h.nonzero h.indep i)
  have hR := (prod_control (s := n+2) h.nonzero h.indep).1
  have hid : ∏ i, w i ^ b i = (∏ i, u i ^ b i) ^ e := by
    unfold w
    erw [projectPrime_prod v hp.pos,ord_relation v h.nonzero h.data.2.2,zpow_zero,div_one]
  by_cases hi : Independent w
  · left
    have hz : ∃ k : ℕ, 0 < k ∧ (z^e)^k = 1 := by
      simpa only [zpow_zero,mul_one] using torsion_product h.root h.root e 0
    refine h.extra_transfer (by omega : 4 ≤ n+2) he.ne' hv hw hi hz
      (by erw [hid,mul_zpow]; rfl) h.large h.bounded h.pos h.small ?_
    refine prime_budget_same (by omega : 4 ≤ n+2) hd (normQ_gt v) h.pos h.small h.large hV
      (mul_pos (by positivity) (prod_pos (fun i _ ↦ ht_pos hw hi i))) hR ?_
    rw [show (2:ℝ)^(n+2-1) = ∏ _ : Fin (n+1), (2:ℝ) by simp]
    erw [← prod_mul_distrib]
    refine le_trans (prod_le_prod₀ (fun _ _ ↦ mul_nonneg (by norm_num) (zero_le_logHeight₁ _)) (fun i _ ↦ hh2 i)) ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    exact le_rfl
  right
  unfold Independent at hi
  push Not at hi
  obtain ⟨r,hr,hr'⟩ := hi
  obtain ⟨T,ht,hth,htp⟩ := projection_grid (s := n+2) (by omega) (normQ_gt v) h.nonzero h.indep
  have hT (i) : 36 * (d:ℝ) * Fintype.card (Fin (n+1)) * logHeight₁ (w i) ≤ T i := by
    refine le_trans (mul_le_mul_of_nonneg_left (hh i) (by positivity)) (le_trans ?_ (hth i))
    rw [Fintype.card_fin]
    change _ ≤ 72 * (d:ℝ)^2 * ((n+2:ℕ):ℝ) * _
    push_cast
    linarith only [mul_nonneg (sq_nonneg (d:ℝ)) (zero_le_logHeight₁ (u i))]
  obtain ⟨a,j,haj,hrj,ha,hroot⟩ := small_torsion_relation hw T ht hT r hr' hr
  let y := ∏ i, w i ^ a i
  let w' i := w (j.succAbove i)
  let c i := b (j.succAbove i) * a j - a (j.succAbove i) * b j
  have hi' : Independent w' := prime_complement hp.pos he h.nonzero h.indep hr j hrj
  have hF : 1 ≤ F := by
    refine le_trans hR (mul_le_mul_of_nonneg_right ?_ (by unfold P; positivity))
    exact (le_mul_of_one_le_right (N_pos _ hd).le
      (show (1:ℝ) ≤ normQ v by exact_mod_cast (normQ_gt v).le)).trans
      (Nq_le_M (by omega) hd (normQ_gt v))
  have hf' : 0 < F := by linarith
  have hB := zero_le_one.trans h.large
  have hcb (i) : |(c i:ℝ)| ≤ F*B := by
    let k := j.succAbove i
    simp only [c,Int.cast_sub,Int.cast_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,mul_comm |(b (j.succAbove i):ℝ)|]
    have hb' (l l') := mul_le_mul (ha l) (h.bounded l') (abs_nonneg _) (by positivity)
    refine (add_le_add (hb' j k) (hb' k j)).trans ?_
    change _ ≤ F*B
    have hll : 4 * (∏ i : Fin (n+1), (T i:ℝ)) ≤ F := htp
    linarith only [mul_le_mul_of_nonneg_right hll hB]
  have hW : 0 < ∏ i, logHeight₁ (w' i) := prod_pos
    (fun i _ ↦ ht_pos (fun i ↦ hw _) hi' i)
  have hc : 2^n * (∏ i, logHeight₁ (w' i)) ≤ 36 * d * (2*(d:ℝ))^n * V := by
    rw [show (2:ℝ)^n = ∏ _ : Fin n, (2:ℝ) by simp,← prod_mul_distrib]
    refine le_trans (prod_le_prod₀ (fun _ _ ↦ mul_nonneg (by norm_num) (zero_le_logHeight₁ _))
      (fun i _ ↦ hh2 (j.succAbove i))) ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    have h1 : 1 ≤ logHeight₁ (u j) * (36*d) := (div_le_iff₀ (by positivity)).mp
      (height_floor _ (h.nonzero j) (h.indep.not_root j))
    unfold V
    rw [Fin.prod_univ_succAbove _ j]
    refine le_trans (le_mul_of_one_le_left (by
      exact mul_nonneg (by positivity) (prod_nonneg (fun i _ ↦ zero_le_logHeight₁ _))) h1) ?_
    exact le_of_eq (by ring)
  have hξ := torsion_product h.root hroot (e * a j) (b j)
  refine h.extra_transfer (by omega : 4 ≤ n+1) (mul_ne_zero he.ne' haj)
    (w := w') (c := c) (fun i ↦ hv _) (fun i ↦ hw _) hi' hξ ?_
    (one_le_mul_of_one_le_of_one_le hF h.large) hcb (div_pos h.pos hf')
    ((div_le_self h.pos.le hF).trans h.small)
    (prime_budget_drop (by omega : 3 ≤ n+1) hd (normQ_gt v) h.pos h.small h.large hV (mul_pos (by positivity) hW) hR hc)
  change z^(e*a j) * y^(b j) * (∏ i, w (j.succAbove i) ^ c i) = _
  unfold c
  rw [erase_relation hw j b a,hid,← zpow_mul,mul_assoc,
    mul_div_cancel₀ _ (zpow_ne_zero _ (prod_ne_zero_iff.mpr (fun i _ ↦ zpow_ne_zero _ (hw i)))),
    mul_zpow]
  rfl

theorem Counter.to_extra (h : Counter v s) :
    ∃ m ≤ s, Extra v m := by
  obtain ⟨m,hm,u,b,z,B,δ,h⟩ := least_failure h
  have hs := h.toViolation.four
  by_cases h4 : m ≤ 4
  · exact ⟨m,hm,h.toViolation.gain_original (h.flat h4)⟩
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  rcases h.toViolation.gain (by omega) with h' | h'
  · exact ⟨_,hm,h'⟩
  · exact ⟨_,by omega,h'⟩
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- PrimeCore

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}

theorem Counter.raised_core (h : Counter v s) :
    ∃ n ≤ s, ∃ w t B δ p r, Core v n w t B δ p r ∧ Raised n (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (w i)) B δ := by
  obtain ⟨m,hm,w,c,ξ,L,δ',hh⟩ := least_failure h
  obtain ⟨n,hn,u,b,z,B,δ,hf,hr⟩ := Counter.to_extra (v := v) (s := m)
    ⟨w,c,ξ,L,δ',hh.toViolation⟩
  obtain ⟨t,p,r,g,hi,hg⟩ := hf.with_factor
  refine ⟨n,hn.trans hm,u,t,B,δ,p,r,⟨hi,?_⟩,hr⟩
  intro ν hν hsize l hl ht
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hd' : (1:ℝ) ≤ Module.finrank ℚ K := Nat.one_le_cast.mpr hd
  have hV : 0 < ∏ i, logHeight₁ (u i) := prod_pos fun i _ ↦ ht_pos hi.nonzero hi.indep _
  rcases hsize.eq_or_lt with hsize | hsize
  · subst ν
    obtain ⟨f,hdet⟩ := Matveev.Zero.exists_minor l hl
    have hb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective,rfl⟩
    have he : ∏ k, Short.ht u (f k) = ∏ i, logHeight₁ (u i) :=
      (Equiv.ofBijective f hb).prod_comp (Short.ht u)
    refine ⟨f,?_⟩
    rw [weight,he,minor_eq]
    have hmr : (1:ℝ) ≤ ((n-1:ℕ):ℝ) := Nat.one_le_cast.mpr hν
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (show 1 ≤ unitFactor n (Module.finrank ℚ K) from
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))))
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hdet)))
    exact le_mul_of_one_le_left hV.le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hmr hmr))
  by_contra! hbad
  apply hh.minimal (ν+1) (by omega)
  apply hf.smaller hν hsize hl
  · have he : b = (g:ℤ) • t := funext fun i ↦ (hg i).trans (mul_comm _ _)
    rw [he]
    exact Submodule.smul_mem _ _ ht
  intro f
  exact (hbad f).le.trans (le_mul_of_one_le_left hV.le (one_le_pow₀
    (by nlinarith : 1 ≤ 128*(Module.finrank ℚ K:ℝ)^2)))
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
