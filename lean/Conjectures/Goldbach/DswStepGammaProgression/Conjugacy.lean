import Conjectures.Goldbach.DswStepGammaProgression.Folded
import Conjectures.Goldbach.DswStepGammaProgression.Peak

/- Valuation -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime]
variable {z x q : ℂ_[p]} {T U V : ℕ → ℂ_[p]} {d e : ℤ}

def Value (z : ℂ_[p]) (T : ℕ → ℂ_[p]) (d : ℤ) : Prop :=
  ∃ (F G : PS ℂ_[p]) (X Y : ℕ → ℂ_[p]) (m n : ℕ),
    IsZeta X F ∧ IsZeta Y G ∧ AtOrder F z⁻¹ m ∧ AtOrder G z⁻¹ n ∧
    (∀ j, 1 ≤ j → T j = Y j - X j) ∧ d = (m:ℤ) - n

namespace Value
lemma congr (h : Value z T d) (he : ∀ j, 1 ≤ j → T j = U j) : Value z U d := by
  obtain ⟨F,G,X,Y,m,n,hf,hg,hm,hn,ht,rfl⟩ := h
  exact ⟨F,G,X,Y,m,n,hf,hg,hm,hn,fun j hj => (he j hj).symm.trans (ht j hj),rfl⟩

lemma zero (z : ℂ_[p]) : Value z (fun _ => 0) 0 := by
  have hz := factor_log (∅ : Finset ℂ_[p]) (fun _ => 0)
  simp only [factor,prod_empty,sums,sum_empty,neg_zero] at hz
  exact ⟨_,_,_,_,0,0,hz,hz,AtOrder.one _,AtOrder.one _,fun _ _ => (sub_self _).symm,by simp⟩

lemma add (h : Value z T d) (k : Value z U e) : Value z (fun j => T j + U j) (d+e) := by
  obtain ⟨F,G,X,Y,m,n,hf,hg,hm,hn,ht,rfl⟩ := h
  obtain ⟨A,B,W,Z,r,s,ha,hb,hr,hs,hu,rfl⟩ := k
  refine ⟨_,_,_,_,_,_,hf.mul ha,hg.mul hb,hm.mul hr,hn.mul hs,?_,by omega⟩
  intro j hj
  dsimp only
  rw [ht j hj,hu j hj]
  ring

lemma neg (h : Value z T d) : Value z (fun j => -T j) (-d) := by
  obtain ⟨F,G,X,Y,m,n,hf,hg,hm,hn,ht,rfl⟩ := h
  exact ⟨_,_,_,_,_,_,hg,hf,hn,hm,fun j hj => by simp only [ht j hj,neg_sub],by omega⟩

lemma sub (h : Value z T d) (k : Value z U e) : Value z (fun j => T j - U j) (d-e) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma unique (hz : z ≠ 0) (h : Value z T d) (k : Value z T e) : d = e := by
  obtain ⟨F,G,X,Y,m,n,hf,hg,hm,hn,ht,rfl⟩ := h
  obtain ⟨A,B,W,Z,r,s,ha,hb,hr,hs,hu,rfl⟩ := k
  have he : F * B = A * G := by
    apply zeta_eq (hf.mul hb) (ha.mul hg)
    intro j hj
    have hl := (ht j hj).symm.trans (hu j hj)
    linear_combination -hl
  have hh := hm.mul hs
  rw [he] at hh
  have := hh.unique (inv_ne_zero hz) (hr.mul hn)
  omega

lemma sum {ι : Type} {s : Finset ι} {W : ι → ℕ → ℂ_[p]} {v : ι → ℤ}
    (h : ∀ i ∈ s, Value z (W i) (v i)) : Value z (fun j => ∑ i ∈ s, W i j) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero z
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun y hy => h y (mem_insert_of_mem hy)))

lemma single (hz : z ≠ 0) (x : ℂ_[p]) (d : ℕ) :
    Value z (fun j => (d:ℂ_[p])*x^j) (if x = z then (d:ℤ) else 0) := by
  have h0 := factor_log (∅ : Finset ℂ_[p]) (fun _ => 0)
  simp only [factor,prod_empty,sums,sum_empty,neg_zero] at h0
  by_cases he : x = z
  · subst x
    exact ⟨_,_,_,_,_,_,power_log z d,h0,self_order _ _,AtOrder.one _,
      fun j _ => by simp,by simp⟩
  · exact ⟨_,_,_,_,_,_,power_log x d,h0,(other_order hz he).pow d,AtOrder.one _,
      fun j _ => by simp,by simp [he]⟩

end Value

def signedCount (A B : Block p) (z : ℂ_[p]) : ℤ :=
  (A.dim z⁻¹:ℤ) - B.dim z⁻¹

lemma value_block (A B : Block p) (hz : z ≠ 0) :
    Value z (fun j => A.trace j - B.trace j) (signedCount A B z) := by
  refine ⟨_,_,_,_,_,_,GpFruit.Spectrum.fredholm_log A.nuc,GpFruit.Spectrum.fredholm_log B.nuc,
    A.local_order (inv_ne_zero hz),B.local_order (inv_ne_zero hz),?_,rfl⟩
  intro j _
  change A.trace j - B.trace j = -(B.trace j) - -(A.trace j)
  ring

lemma dilated_block (A B : Block p) (q : ℂ_[p]) (hz : z ≠ 0) :
    Value z (fun j => q^j*(A.trace j - B.trace j)) (signedCount A B (z/q)) := by
  simpa only [Labels.scale_trace,signedCount,Labels.scale_dim,mul_sub,show (z/q)⁻¹ = z⁻¹ * q by rw [inv_div,div_eq_inv_mul]] using
    value_block (Labels.scale q A) (Labels.scale q B) hz

def massAt (s : Finset ℂ_[p]) (a : ℂ_[p] → ℕ) (x : ℂ_[p]) :=
  if x ∈ s then a x else 0

def diffAt (s : Finset ℂ_[p]) (a b : ℂ_[p] → ℕ) (x : ℂ_[p]) : ℤ :=
  (massAt s a x:ℤ) - massAt s b x

lemma value_sums (s : Finset ℂ_[p]) (a : ℂ_[p] → ℕ) (hq : q ≠ 0) (hz : z ≠ 0) :
    Value z (fun j => q^j*sums s a j) (massAt s a (z/q)) := by
  have h := Value.sum (s:=s) (fun x _ => Value.single hz (x*q) (a x))
  simp only [← eq_div_iff hq,Finset.sum_ite_eq'] at h
  simp only [massAt,Nat.cast_ite,Nat.cast_zero]
  apply h.congr
  intro j _
  rw [sums,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_pow]
  ring

lemma PowerData.value {T : ℕ → ℤ} {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ}
    (h : PowerData T s a b) (hq : q ≠ 0) (hz : z ≠ 0) :
    Value z (fun j => q^j*(T j:ℂ_[p])) (diffAt s a b (z/q)) := by
  refine ((value_sums s a hq hz).sub (value_sums s b hq hz)).congr fun j hj => ?_
  rw [h.2.2 j hj,mul_sub]

lemma dim_high (A : Block p) (h : ‖A.op‖ < ‖z‖) : A.dim z⁻¹ = 0 := by
  have hz : 0 < ‖z‖ := (norm_nonneg _).trans_lt h
  have hs : ‖z⁻¹ • A.op‖ < 1 := by
    rw [norm_smul,norm_inv,← div_eq_inv_mul]
    exact (div_lt_one hz).mpr h
  have hk : roots A.op z⁻¹ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro v ⟨n,hn⟩
    change v = 0
    induction n with
    | zero => simpa using hn
    | succ m ih =>
      apply ih
      rw [pow_succ',mul_apply_eq_comp,sub_apply,
        one_apply_eq_self,sub_eq_zero] at hn
      by_contra he
      have ht := lt_of_le_of_lt ((z⁻¹ • A.op).le_opNorm (((1-z⁻¹ • A.op)^m) v))
        (mul_lt_of_lt_one_left (norm_pos_iff.mpr he) hs)
      exact lt_irrefl _ ((congrArg norm hn).trans_lt ht)
  rw [Block.dim,hk,finrank_bot]

open Filter Topology
lemma count_eventually (A B : Block p) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) :
    ∀ᶠ k : ℕ in atTop, signedCount A B (z/q^k) = 0 := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq).const_mul
    (max ‖A.op‖ ‖B.op‖)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (norm_pos_iff.mpr hz))] with k hk
  have hu : max ‖A.op‖ ‖B.op‖ < ‖z/q^k‖ := by
    rw [norm_div,norm_pow]
    exact (lt_div_iff₀ (pow_pos (norm_pos_iff.mpr hq0) _)).mpr hk
  rw [signedCount,dim_high A (lt_of_le_of_lt (le_max_left _ _) hu),
    dim_high B (lt_of_le_of_lt (le_max_right _ _) hu),sub_self]
end Freq
end GammaProg
end
end

/- FixedIntegers -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime]

lemma extend_automorphism (K E : Type) [Field K] [Field E] [Algebra K E] [IsAlgClosed E]
    (σ : K ≃+* K) : ∃ τ : E ≃+* E, ∀ a : K, τ (algebraMap K E a) = algebraMap K E (σ a) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K E
  let v : s → E := (↑)
  let A := Algebra.adjoin K (Set.range v)
  let _ : IsAlgClosure A E := IsAlgClosed.isAlgClosure_of_transcendence_basis v hs
  let e : MvPolynomial s K ≃ₐ[K] A := hs.1.aevalEquiv
  let u := e.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv s σ).trans e.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv E E u,fun a => ?_⟩
  have he (b : K) : algebraMap K E b = algebraMap A E (algebraMap K A b) := rfl
  rw [he,IsAlgClosure.equivOfEquiv_algebraMap,he (σ a)]
  change algebraMap A E (e (MvPolynomial.map σ.toRingHom (e.symm (algebraMap K A a)))) = _
  rw [e.symm.commutes, MvPolynomial.algebraMap_eq,MvPolynomial.map_C,← MvPolynomial.algebraMap_eq,
    e.commutes]
  rfl

lemma fixed_integer {K : Type} [Field K] [CharZero K] [Algebra ℤ K] [IsAlgClosed K] {x : K}
    (hx : IsIntegral ℤ x) (hf : ∀ τ : K ≃+* K, τ x = x) : ∃ a : ℤ, x = a := by
  let _ := IsScalarTower.of_algebraMap_eq (R:=ℤ) (S:=ℚ) (A:=K) (fun a => by simp)
  let L := algebraicClosure ℚ K
  have ha : x ∈ L := hx.tower_top (A:=ℚ)
  let y : L := ⟨x,ha⟩
  have he : algebraMap L K y = x := rfl
  have hu : y ∈ Set.range (algebraMap ℚ L) := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    obtain ⟨τ,hτ⟩ := extend_automorphism L K σ.toRingEquiv
    apply (algebraMap L K).injective
    exact (hτ y).symm.trans (hf τ)
  obtain ⟨q,hq⟩ := hu
  have hqx : algebraMap ℚ K q = x := by rw [IsScalarTower.algebraMap_apply ℚ L K,hq,he]
  have hi : IsIntegral ℤ q := by
    rw [← isIntegral_algebraMap_iff (B:=K),hqx]
    exact hx
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨a,by rw [← hqx,← ha];simp⟩

lemma integer_product (a : ℤ) (ha : a ≠ 0) :
    1 ≤ ‖(a:ℂ_[p])‖*‖(a:ℂ)‖ := by
  have h : (a:ℂ_[p]) = ((a:ℚ_[p]):ℂ_[p]) := by
    change _ = algebraMap ℚ_[p] ℂ_[p] (a:ℚ_[p])
    rw [map_intCast]
  rw [h,PadicComplex.norm_extends']
  have hn : (a:ℚ_[p]) ≠ 0 := by exact_mod_cast ha
  let n := (a:ℚ_[p]).valuation.toNat
  have he : ‖(a:ℚ_[p])‖ = (p:ℝ)^(-(n:ℤ)) := by
    have h1 : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have h2 := Padic.norm_int_le_one (p:=p) a
    rw [Padic.norm_eq_zpow_neg_valuation hn,← zpow_zero (p:ℝ),
      zpow_le_zpow_iff_right₀ h1,neg_nonpos] at h2
    rw [Padic.norm_eq_zpow_neg_valuation hn,Int.toNat_of_nonneg h2]
  have hd := (Padic.norm_int_le_pow_iff_dvd (p:=p) a n).mp he.le
  have hl : (p:ℝ)^n ≤ ‖(a:ℂ)‖ := by
    have hh := Int.natAbs_le_of_dvd_ne_zero hd ha
    rw [Int.natAbs_pow,Int.natAbs_natCast] at hh
    rw [← norm_natAbs,Complex.norm_natCast]
    exact_mod_cast hh
  rw [he,zpow_neg,zpow_natCast,← div_eq_inv_mul]
  exact (one_le_div (pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _)).mpr hl

lemma invariant_product {x : ℂ_[p]} (hx : IsIntegral ℤ x) (h0 : x ≠ 0)
    (hf : ∀ τ : ℂ_[p] ≃+* ℂ_[p], τ x = x) (ι : ℂ_[p] ≃+* ℂ) :
    1 ≤ ‖x‖ * ‖ι x‖ := by
  obtain ⟨a,rfl⟩ := fixed_integer hx hf
  rw [map_intCast]
  exact integer_product _ (by exact_mod_cast h0)
end Freq
end GammaProg
end
end

/- SpectralIntegers -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime]

open Polynomial
variable {K : Type} [Field K]

lemma integral_of_orbit {z D : K} (h : D ≠ 0) (M : Submodule ℤ K) (hM : M.FG)
    (ha : ∀ n : ℕ, D*z^n ∈ M) : IsIntegral ℤ z := by
  let s := Set.range (fun n : ℕ => D*z^n)
  let N := Submodule.span ℤ s
  have hn (n : ℕ) : D*z^n ∈ N := Submodule.subset_span (Set.mem_range_self n)
  have hne : N ≠ ⊥ := by
    intro h'
    have ht := hn 0
    rw [h',Submodule.mem_bot,pow_zero,mul_one] at ht
    exact h ht
  have hl : N ≤ M := Submodule.span_le.mpr (by rintro _ ⟨n,rfl⟩;exact ha n)
  apply isIntegral_of_smul_mem_submodule N hne (hM.of_le hl) z
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n,rfl⟩ := hx
    rw [smul_eq_mul,mul_left_comm,← pow_succ']
    exact hn _
  | zero => rw [smul_zero];exact N.zero_mem
  | add x y _ _ hx hy => rw [smul_add];exact N.add_mem hx hy
  | smul a x _ hx => rw [smul_comm];exact N.smul_mem a hx

lemma integral_of_trace {s : Finset K} {c : K → K} {T : ℕ → ℤ}
    (ht : ∀ i : ℕ, 1 ≤ i → (T i:K) = ∑ x ∈ s, c x * x^i)
    {z : K} (hz : z ∈ s) (h0 : z ≠ 0) (hc : c z ≠ 0) : IsIntegral ℤ z := by
  let P := Lagrange.basis s id z
  let u := range (P.natDegree+1)
  let M := Submodule.span ℤ (↑(u.image P.coeff) : Set K)
  refine integral_of_orbit (mul_ne_zero hc h0) M (Submodule.fg_span (finite_toSet _)) ?_
  intro n
  have he : c z*z*z^n = ∑ i ∈ u, (T (i+(n+1)):K)*P.coeff i := by
    simp_rw [ht _ (Nat.le_add_left_of_le (Nat.le_add_left 1 n)),sum_mul]
    rw [sum_comm,sum_eq_single_of_mem z hz]
    · have hs : P.eval z = 1 := Lagrange.eval_basis_self (v:=id) (Set.injOn_id _) hz
      rw [← mul_one (c z*z*z^n),← hs,eval_eq_sum_range,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [pow_add,pow_succ]
      ring
    intro x hx h
    have he : P.eval x = 0 := Lagrange.eval_basis_of_ne (v:=id) (Ne.symm h) hx
    rw [← mul_zero (c x*x*x^n),← he,eval_eq_sum_range,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add,pow_succ]
    ring
  rw [he]
  refine Submodule.sum_mem M (fun i hi => ?_)
  rw [← zsmul_eq_mul]
  exact M.smul_mem _ (Submodule.subset_span (mem_image_of_mem _ hi))

lemma int_transport {z : K} (h : IsIntegral ℤ z) {v : Algebra ℤ K} :
    @IsIntegral ℤ K _ _ v z := by
  rw [Subsingleton.elim v (Ring.toIntAlgebra K)]
  exact h

variable {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ} {T : ℕ → ℤ} {z : ℂ_[p]}
lemma PowerData.integral (h : PowerData T s a b) (hz : z ∈ s)
    (ha : a z ≠ 0 ∨ b z ≠ 0) : IsIntegral ℤ z := by
  apply int_transport
  refine integral_of_trace (K:=ℂ_[p]) (z:=z) (s:=s) (T:=T) (c:=fun x => (a x:ℂ_[p]) - b x) ?_ hz
    (by rintro rfl;exact h.1 hz) ?_
  · intro i hi
    simpa only [sub_mul,sum_sub_distrib,sums] using h.2.2 i hi
  · have := h.2.1 z
    exact sub_ne_zero.mpr (by exact_mod_cast (show a z ≠ b z by omega))

lemma PowerData.conjugate (h : PowerData T s a b) (σ : ℂ_[p] ≃+* ℂ_[p]) :
    PowerData T (s.image σ) (a ∘ σ.symm) (b ∘ σ.symm) := by
  refine ⟨?_,fun x => h.2.1 _,fun i hi => ?_⟩
  · intro hx
    obtain ⟨u,hu,he⟩ := mem_image.mp hx
    exact h.1 (((map_eq_zero_iff σ σ.injective).mp he) ▸ hu)
  simpa only [sums,map_sub,map_sum,map_mul,map_pow,map_intCast,map_natCast,
    sum_image σ.injective.injOn,Function.comp_apply,RingEquiv.symm_apply_apply] using
    congrArg σ (h.2.2 i hi)

lemma PowerData.diff_unique {r : Finset ℂ_[p]} {u v : ℂ_[p] → ℕ}
    (h : PowerData T s a b) (k : PowerData T r u v) (hz : z ≠ 0) :
    diffAt s a b z = diffAt r u v z := by
  simpa only [div_one] using (h.value one_ne_zero hz).unique hz (k.value one_ne_zero hz)

lemma PowerData.stable (h : PowerData T s a b) (σ : ℂ_[p] ≃+* ℂ_[p]) (z : ℂ_[p]) :
    diffAt s a b (σ z) = diffAt s a b z := by
  by_cases hz : z = 0
  · rw [hz,map_zero]
  have h' := h.diff_unique (h.conjugate σ) ((map_ne_zero_iff σ σ.injective).mpr hz)
  simpa only [diffAt,massAt,mem_image,σ.injective.eq_iff,exists_eq_right,Function.comp_apply,
    RingEquiv.symm_apply_apply] using h'

lemma PowerData.mass_stable (h : PowerData T s a b) (σ : ℂ_[p] ≃+* ℂ_[p]) (z : ℂ_[p]) :
    massAt s a (σ z) = massAt s a z ∧ massAt s b (σ z) = massAt s b z := by
  have he := h.stable σ z
  unfold diffAt massAt at he
  unfold massAt
  have ha := h.2.1 z
  have hb := h.2.1 (σ z)
  split_ifs at * <;> omega

lemma integral_norm_le_one (h : IsIntegral ℤ z) : ‖z‖ ≤ 1 := by
  obtain ⟨P,hP,he⟩ := h
  change aeval z P = 0 at he
  by_contra! hz
  have hp := natDegree_pos_of_monic_of_aeval_eq_zero hP he
  rw [aeval_eq_sum_range,sum_range_succ,hP.coeff_natDegree,one_smul] at he
  have he := eq_neg_of_add_eq_zero_left he
  have hh : ‖z‖^P.natDegree ≤ ‖z‖^(P.natDegree-1) := by
    rw [← norm_pow,← norm_neg,← he]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro j hj
    rw [mem_range] at hj
    rw [zsmul_eq_mul,norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (norm_intCast_padicComplex_le_one _)).trans
      (pow_le_pow_right₀ hz.le (by omega))
  exact (pow_lt_pow_right₀ hz (by omega : P.natDegree-1 < P.natDegree)).not_ge hh
end Freq
end GammaProg
end
end

/- Conjugacy -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime]

variable {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ} {T : ℕ → ℤ} {z : ℂ_[p]}

theorem large_conjugate {R : ℝ} (h : IsIntegral ℤ z) (h0 : z ≠ 0)
    (hf : ∀ σ : ℂ_[p] ≃+* ℂ_[p], σ z ∈ s)
    (ι : ℂ_[p] ≃+* ℂ) (ha : ∀ σ : ℂ_[p] ≃+* ℂ_[p], ‖ι (σ z)‖ < R) :
    ∃ σ : ℂ_[p] ≃+* ℂ_[p], 1 < ‖σ z‖ * R := by
  let u := s.filter fun x => ∃ σ : ℂ_[p] ≃+* ℂ_[p], σ z = x
  have hm (x) : x ∈ u ↔ ∃ σ : ℂ_[p] ≃+* ℂ_[p], σ z = x := by
    refine (mem_filter.trans ⟨And.right,?_⟩)
    rintro ⟨σ,rfl⟩
    exact ⟨hf σ,σ,rfl⟩
  have hne : u.Nonempty := ⟨z,(hm _).mpr ⟨RingEquiv.refl _,rfl⟩⟩
  have hl (σ : ℂ_[p] ≃+* ℂ_[p]) {x} (hx : x ∈ u) : σ x ∈ u := by
    obtain ⟨τ,rfl⟩ := (hm x).mp hx
    exact (hm _).mpr ⟨τ.trans σ,rfl⟩
  have hi : IsIntegral ℤ (∏ x ∈ u, x) := by
    refine IsIntegral.prod _ fun x hx => ?_
    obtain ⟨σ,rfl⟩ := (hm x).mp hx
    let e : ℂ_[p] →ₐ[ℤ] ℂ_[p] := ⟨σ.toRingHom,fun n => by simp⟩
    exact h.map e
  have hp (x) (hx : x ∈ u) : x ≠ 0 := by
    obtain ⟨σ,rfl⟩ := (hm x).mp hx
    exact (map_ne_zero_iff σ σ.injective).mpr h0
  have he (σ : ℂ_[p] ≃+* ℂ_[p]) : σ (∏ x ∈ u,x) = ∏ x ∈ u,x := by
    rw [map_prod]
    refine prod_nbij' σ σ.symm (fun _ hx => hl σ hx) (fun _ hx => hl σ.symm hx)
      (fun x _ => σ.symm_apply_apply x) (fun x _ => σ.apply_symm_apply x) (fun _ _ => rfl)
  have hu := invariant_product hi (prod_ne_zero_iff.mpr hp) he ι
  rw [map_prod,norm_prod,norm_prod,← prod_mul_distrib] at hu
  by_contra! hn
  have hs : (∏ x ∈ u, ‖x‖ * ‖ι x‖) < 1 := by
    have hl (x) (hx : x ∈ u) : ‖x‖ * ‖ι x‖ < 1 := by
      obtain ⟨σ,rfl⟩ := (hm x).mp hx
      exact (mul_lt_mul_of_pos_left (ha σ) (norm_pos_iff.mpr (hp _ hx))).trans_le (hn σ)
    obtain ⟨x,hx⟩ := hne
    rw [← mul_prod_erase _ _ hx]
    have he' : ∏ y ∈ u.erase x, ‖y‖ * ‖ι y‖ ≤ ∏ _y ∈ u.erase x, (1:ℝ) :=
      prod_le_prod₀ (fun _ _ => by positivity) fun y hy => (hl _ (mem_of_mem_erase hy)).le
    rw [prod_const_one] at he'
    exact (mul_le_of_le_one_right (by positivity) he').trans_lt (hl _ hx)
  exact hs.not_ge hu

lemma PowerData.active (h : PowerData T s a b) (hz : z ∈ s)
    (hc : a z ≠ 0 ∨ b z ≠ 0) (σ : ℂ_[p] ≃+* ℂ_[p]) :
    σ z ∈ s ∧ (a (σ z) ≠ 0 ∨ b (σ z) ≠ 0) := by
  obtain ⟨ha,hb⟩ := h.mass_stable σ z
  have hl : σ z ∈ s := by
    by_contra hn
    simp only [massAt,ite_eq_right hn,ite_eq_left hz] at ha hb
    omega
  simp only [massAt,ite_eq_left hl,ite_eq_left hz] at ha hb
  exact ⟨hl,by rwa [ha,hb]⟩

lemma sqrt_lt_radius (p l t : ℕ) [Fact p.Prime] [NeZero l] :
    Real.sqrt (p^l:ℕ)^(t+1) < GpFruit.radius p t ^ l := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hl : 0 < (l:ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  have hp' := zero_lt_one.trans hp
  rw [GpFruit.radius,GpFruit.Raw.Canonical.rate,Real.sqrt_eq_rpow,Nat.cast_pow,
    ← Real.rpow_natCast (p:ℝ) l,← Real.rpow_mul hp'.le,
    ← Real.rpow_mul_natCast hp'.le,inv_pow (p:ℝ) (t+2),inv_inv,
    ← Real.rpow_natCast (p:ℝ) (t+2),← Real.rpow_mul_natCast hp'.le]
  apply Real.rpow_lt_rpow_of_exponent_lt hp
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) hl.le]

theorem PowerData.some_low (h : PowerData T s a b) (hz : z ∈ s)
    (hc : a z ≠ 0 ∨ b z ≠ 0) {l t : ℕ} [NeZero l]
    (hg : Orbit.Growth (Real.sqrt (p^l:ℕ)) t T) (ι : ℂ_[p] ≃+* ℂ) :
    ∃ σ : ℂ_[p] ≃+* ℂ_[p], Labels.Limited p l t (σ z) := by
  have hq : 0 < Real.sqrt (p^l:ℕ) :=
    Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (pow_pos (Fact.out : p.Prime).pos _))
  refine large_conjugate (h.integral hz hc) (by rintro rfl;exact h.1 hz)
    (fun σ => (h.active hz hc σ).1) ι (fun σ => ?_)
  obtain ⟨hu,hv⟩ := h.active hz hc σ
  exact (h.poles ι hq hg hu hv).trans_lt (sqrt_lt_radius _ _ _)
end Freq
end GammaProg
end
end
