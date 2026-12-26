import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Peak
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Excision

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Conjugacy
section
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

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.PowerPeak
section
/- Screen -/
section
noncomputable section
open Module GammaDwork Equiv Finset
open scoped Classical
namespace GpFruit.Nuclear.PeriodComplex
variable {p : ℕ} [Fact p.Prime] {P M L Q : PeriodComplex p} {z : ℂ_[p]} {R : ℝ}

structure Screen (P : PeriodComplex p) where
  u : P.even.space →L[ℂ_[p]] P.even.space
  v : P.odd.space →L[ℂ_[p]] P.odd.space
  uu : ∀ x, u (u x) = u x
  vv : ∀ y, v (v y) = v y
  du : ∀ x, v (P.chain.d (u x)) = v (P.chain.d x)
  ev : ∀ y, u (P.chain.e (v y)) = u (P.chain.e y)
  even : ∀ x, u (P.even.op (u x)) = u (P.even.op x)
  odd : ∀ y, v (P.odd.op (v y)) = v (P.odd.op y)

namespace Screen
variable (S : Screen P)

abbrev block (X : Block p) (u : X.space →L[ℂ_[p]] X.space) : Block p :=
  ⟨_,_,u.comp X.op,X.nuc.comp_left _⟩

abbrev cut : PeriodComplex p where
  even := block P.even S.u
  odd := block P.odd S.v
  chain := {
    d := S.v.toLinearMap.comp P.chain.d
    e := S.u.toLinearMap.comp P.chain.e
    de := fun y => (S.du (P.chain.e y)).trans (by rw [P.chain.de,map_zero])
    ed := fun x => (S.ev (P.chain.d x)).trans (by rw [P.chain.ed,map_zero]) }
  even_map x := by
    change S.v (P.chain.d (S.u (P.even.op x))) = S.v (P.odd.op (S.v (P.chain.d x)))
    rw [S.du,P.even_map,S.odd]
  odd_map y := by
    change S.u (P.chain.e (S.v (P.odd.op y))) = S.u (P.even.op (S.u (P.chain.e y)))
    rw [S.ev,P.odd_map,S.even]

def morph : P.Map S.cut where
  chain := ⟨S.u.toLinearMap,S.v.toLinearMap,S.du,S.ev⟩
  even x := (S.even x).symm
  odd x := (S.odd x).symm

lemma power (X : Block p) (u : X.space →L[ℂ_[p]] X.space)
    (hu : ∀ x, u (X.op (u x)) = u (X.op x)) {n : ℕ} (hn : 1 ≤ n) :
    (block X u).op ^ n = u.comp (X.op ^ n) := by
  induction n,hn using Nat.le_induction with
  | base => rw [pow_one,pow_one]
  | succ n _ ih =>
    rw [pow_succ',ih,pow_succ']
    exact ContinuousLinearMap.ext fun x => hu ((X.op^n) x)

lemma fixed (X : Block p) (u : X.space →L[ℂ_[p]] X.space)
    (hu : ∀ x, u (u x) = u x) (x : X.space) (hx : Root (block X u).op z x) : u x = x := by
  obtain ⟨n,hn⟩ := hx
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hn
    change x = 0 at hn
    rw [hn,map_zero]
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at hn
    have h := ih _ hn
    change u (x - z • u (X.op x)) = x - z • u (X.op x) at h
    rw [map_sub,map_smul,hu] at h
    exact sub_left_inj.mp h

end Screen

structure Selection (D : Deletion P M L Q) (S : Screen P) where
  put : Map P M
  back : M.chain.Arrow P.chain
  re : ∀ x, back.f (put.chain.f x) = x
  ro : ∀ y, back.g (put.chain.g y) = y
  left : ∀ u, S.u (back.f (D.left.chain.f u)) = 0
  zero : ∀ x, S.u x = 0 → D.right.chain.f (put.chain.f x) = 0
  zero' : ∀ y, S.v y = 0 → D.right.chain.g (put.chain.g y) = 0

namespace Selection
variable {D : Deletion P M L Q} {S : Screen P} (A : Selection D S)
include A

lemma killed (hq : Q.Killed R id) : S.cut.Killed R id := by
  intro z hz ht x hx hd
  have hf := Screen.fixed P.even S.u S.uu x hx
  let X : roots S.cut.even.op z := ⟨x,hx⟩
  obtain ⟨w,hw⟩ := Block.mapRoot_lift hz S.morph.chain.f S.morph.even X ⟨x,hf⟩
  have hw' : S.u w.val = x := congrArg Subtype.val hw
  have hu : S.v (P.chain.d w.val) = 0 := by
    rw [← S.du,hw']
    exact hd
  let v := (D.right.localize z).f ((A.put.localize z).f w)
  have hv : Q.chain.d v.val = 0 := by
    change Q.chain.d (D.right.chain.f (A.put.chain.f w.val)) = 0
    rw [D.right.chain.df,A.put.chain.df]
    exact A.zero' _ hu
  obtain ⟨b,hb⟩ := hq z hz ht _ v.property hv
  obtain ⟨a,rfl⟩ := D.surjOdd b
  change Q.chain.e (D.right.chain.g a) = D.right.chain.f (A.put.chain.f w.val) at hb
  obtain ⟨c,hc⟩ := D.kerEven (M.chain.e a - A.put.chain.f w.val)
    (by rw [map_sub,← D.right.chain.eg,hb,sub_self])
  have he := A.left c
  rw [hc,map_sub,← A.back.eg,A.re,map_sub,hw',sub_eq_zero] at he
  exact ⟨A.back.g a,he⟩

lemma reflect (hl : L.shift.Killed R id) (hz : z ≠ 0) (ht : 1 < ‖z⁻¹‖ * R)
    (x : roots P.odd.op z) (hx : P.chain.e x.val = 0)
    (v : P.even.space) (hv : S.v (P.chain.d v) = S.v x.val) :
    ∃ y, P.chain.d y = x.val := by
  let u := (A.put.localize z).g x
  let w := (D.right.localize z).g u
  have he : Q.chain.d (D.right.chain.f (A.put.chain.f v)) = w.val := by
    rw [D.right.chain.df,A.put.chain.df]
    have he := A.zero' (P.chain.d v - x.val) (by rw [map_sub,hv,sub_self])
    rw [map_sub,map_sub,sub_eq_zero] at he
    exact he
  obtain ⟨b,hb⟩ := Block.mapRoot_lift hz Q.chain.d Q.even_map w ⟨_,he⟩
  obtain ⟨a,rfl⟩ := Block.mapRoot_surjective hz _ D.right.even D.surjEven b
  let f := D.right.localize z
  have hc : f.g (u - (M.localChain z).d a) = 0 := by
    rw [map_sub,← f.df]
    change w - (Q.localChain z).d (f.f a) = 0
    exact sub_eq_zero.mpr hb.symm
  obtain ⟨c,hc'⟩ := Block.mapRoot_lift hz _ D.left.odd (u - (M.localChain z).d a)
    (D.kerOdd _ (congrArg Subtype.val hc))
  have he' : D.left.chain.g c.val = A.put.chain.g x.val - M.chain.d a.val := congrArg Subtype.val hc'
  have hu : L.chain.e c.val = 0 := by
    apply D.injEven
    rw [← D.left.chain.eg,he',map_sub,A.put.chain.eg,hx,M.chain.ed,map_zero,map_zero,sub_zero]
  obtain ⟨d,hd⟩ := hl z hz ht _ c.property hu
  change L.chain.d d = c.val at hd
  refine ⟨A.back.f (D.left.chain.f d + a.val),?_⟩
  erw [A.back.df,map_add,D.left.chain.df,hd,he',sub_add_cancel,A.ro]

lemma inject (hl : L.shift.Killed R id) (hz : z ≠ 0) (ht : 1 < ‖z⁻¹‖ * R) :
    (P.localChain z).flip.hdim ≤ (S.cut.localChain z).flip.hdim := by
  have h₁ := (resolved_nuclear P.odd.nuc hz).1
  have h₂ := (resolved_nuclear S.cut.odd.nuc hz).1
  refine ((S.morph.localize z).flip).reflect fun x hx v hv => ?_
  exact Block.mapRoot_lift hz _ P.even_map x
    (A.reflect hl hz ht x (congrArg Subtype.val hx) v.val (congrArg Subtype.val hv))

lemma dim_bound (hl : L.shift.Killed R id) (hq : Q.Killed R id)
    (hz : z ≠ 0) (ht : 1 < ‖z⁻¹‖ * R) :
    (P.localChain z).flip.hdim ≤ S.cut.odd.dim z - S.cut.even.dim z := by
  refine (A.inject hl hz ht).trans ?_
  have h₁ := (resolved_nuclear S.cut.even.nuc hz).1
  have h₂ := (resolved_nuclear S.cut.odd.nuc hz).1
  have he := (A.killed hq).local_exact hz ht
  let T := S.cut.localChain z
  have hk : T.d.ker ≤ T.e.range := fun x hx => he x hx
  have hd := Submodule.finrank_mono hk
  have h := T.d.finrank_range_add_finrank_ker
  have h' := T.e.finrank_range_add_finrank_ker
  rw [Folded.hdim_eq]
  change finrank ℂ_[p] T.e.ker - finrank ℂ_[p] T.d.range ≤
    finrank ℂ_[p] (roots S.cut.odd.op z) - finrank ℂ_[p] (roots S.cut.even.op z)
  omega
end Selection
end PeriodComplex
end Nuclear
end GpFruit
end
end

/- SingletonMap -/
section
noncomputable section
open Module GammaDwork Equiv Finset
open scoped Classical
namespace GpFruit.Nuclear.PeriodComplex
variable {p : ℕ} [Fact p.Prime] {P M L Q : PeriodComplex p} {z : ℂ_[p]} {R : ℝ}

open Block

def select (F : P.Map Q) (u : P.even.space →L[ℂ_[p]] P.even.space)
    (v : P.odd.space →L[ℂ_[p]] P.odd.space)
    (hu : ∀ x, u x = 0 ↔ F.chain.f x = 0)
    (hv : ∀ x, v x = 0 ↔ F.chain.g x = 0)
    (uu : ∀ x, u (u x) = u x) (vv : ∀ x, v (v x) = v x) : P.Screen := by
  have hf (x) : F.chain.f (u x - x) = 0 := (hu _).mp (by rw [map_sub,uu,sub_self])
  have hg (x) : F.chain.g (v x - x) = 0 := (hv _).mp (by rw [map_sub,vv,sub_self])
  refine ⟨u,v,uu,vv,?_,?_,?_,?_⟩
  · intro x
    rw [← sub_eq_zero,← map_sub,← map_sub,hv,← F.chain.df,hf,map_zero]
  · intro x
    rw [← sub_eq_zero,← map_sub,← map_sub,hu,← F.chain.eg,hg,map_zero]
  · intro x
    rw [← sub_eq_zero,← map_sub,← map_sub,hu,F.even,hf,map_zero]
  · intro x
    rw [← sub_eq_zero,← map_sub,← map_sub,hv,F.odd,hg,map_zero]

def Map.after (G : M.Map Q) (F : P.Map M) : P.Map Q where
  chain := {
    f := G.chain.f.comp F.chain.f
    g := G.chain.g.comp F.chain.g
    df := fun x => by rw [LinearMap.comp_apply,G.chain.df,F.chain.df];rfl
    eg := fun x => by rw [LinearMap.comp_apply,G.chain.eg,F.chain.eg];rfl }
  even x := by rw [LinearMap.comp_apply,F.even,G.even];rfl
  odd x := by rw [LinearMap.comp_apply,F.odd,G.odd];rfl

variable {J : Type} [Fintype J] {τ : Perm J} {j : J}

def oneCopy (τ : Perm J) (B : Block p) (j : J) :
    B.space →ₗ[ℂ_[p]] (copies τ B).space :=
  (coordinates τ B).symm.toLinearMap.comp (LinearMap.pi fun i =>
    if i = j then LinearMap.id else 0)

lemma single_eq (B : Block p) (x : B.space) (i : J) :
    coordinates τ B (oneCopy τ B j x) i = if i = j then x else 0 := by
  change coordinates τ B ((coordinates τ B).symm _) i = _
  rw [LinearEquiv.apply_symm_apply,LinearMap.pi_apply]
  split <;> rfl

lemma single_chain {A B : Block p} (D : A.space →ₗ[ℂ_[p]] B.space) (x : A.space) :
    copyMap (X:=A) (Y:=B) τ D (oneCopy τ A j x) = oneCopy τ B j (D x) := by
  apply (coordinates τ B).injective
  funext i
  rw [copyMap_apply,single_eq,single_eq]
  split <;> simp

lemma single_op (hj : τ j = j) (B : Block p) (x : B.space) :
    oneCopy τ B j (B.op x) = (copies τ B).op (oneCopy τ B j x) := by
  apply (coordinates τ B).injective
  funext i
  obtain ⟨i,rfl⟩ := τ.surjective i
  rw [single_eq,coord_op,single_eq,show τ i = j ↔ i = j from by
    conv_lhs => rhs; rw [← hj]
    exact τ.injective.eq_iff]
  split <;> simp

def embed (P : PeriodComplex p) (hj : τ j = j) : P.Map (repeated τ P) where
  chain := ⟨oneCopy τ P.even j,oneCopy τ P.odd j,single_chain P.chain.d,single_chain P.chain.e⟩
  even := single_op hj P.even
  odd := single_op hj P.odd

lemma embed_eval (hj : τ j = j) (x : P.even.space) :
    (evaluation τ P j).f ((embed P hj).chain.f x) = x := by
  change coordinates τ P.even (oneCopy τ P.even j x) j = x
  rw [single_eq,ite_eq_left rfl]

lemma embed_eval_odd (hj : τ j = j) (x : P.odd.space) :
    (evaluation τ P j).g ((embed P hj).chain.g x) = x := by
  change coordinates τ P.odd (oneCopy τ P.odd j x) j = x
  rw [single_eq,ite_eq_left rfl]
end PeriodComplex
end Nuclear
end GpFruit
end
end

/- SelectFace -/
section
noncomputable section
open Finset Equiv GammaDwork GpFruit.Rank.Tate
open scoped Classical
namespace GpFruit.Nuclear.Cube
open Block PeriodComplex Levels
variable {p m t : ℕ} [Fact p.Prime] {J ι : Type} [Fintype J] [Fintype ι]
    [LinearOrder J] {X : ℕ → Type} (j : J)

def retain (X : ℕ → Type) (t : ℕ) :
    Ball p (Whole J X t) →L[ℂ_[p]] Ball p (Whole J X t) :=
  Flat.build fun I => if j ∈ I.val then Flat.get I else 0

lemma get_retain (x : Ball p (Whole J X t)) (I : Face J t) :
    Flat.get I (retain j X t x) = if j ∈ I.val then Flat.get I x else 0 := by
  rw [retain,Flat.get_build]
  split <;> rfl

lemma retain_idem (x : Ball p (Whole J X t)) :
    retain j X t (retain j X t x) = retain j X t x := by
  apply Flat.ext
  intro I
  rw [get_retain,get_retain]
  split <;> rfl

lemma retain_absent (x : Ball p (Marked J X false t)) :
    retain j X t (spread false j x) = 0 := by
  apply Flat.ext
  intro I
  rw [get_retain,map_zero]
  split
  · rename_i h
    exact spread_off (show ¬matchesSide false j I from not_not.mpr h) _
  · rfl

lemma retain_iff (x : Ball p (Whole J X t)) :
    retain j X t x = 0 ↔ ∀ I : Face J t, j ∈ I.val → Flat.get I x = 0 := by
  constructor
  · intro h I hI
    have he := get_retain j x I
    rwa [h,map_zero,ite_eq_left hI,eq_comm] at he
  · intro h
    apply Flat.ext
    intro I
    rw [get_retain,map_zero]
    split
    · exact h I ‹_›
    · rfl

namespace Data
variable (C : Data p J X) (s : ι → ℕ) (η : Perm ι)

def keep : C.FSpace s →L[ℂ_[p]] C.FSpace s :=
  ∑ i, (push (C.W s) i).comp ((retain j X (s i)).comp (pull (C.W s) i))

lemma keep_pull (x : C.FSpace s) (i : ι) :
    pull (C.W s) i (C.keep j s x) = retain j X (s i) (pull (C.W s) i x) := by
  rw [keep,sum_apply,map_sum,sum_eq_single_of_mem i (mem_univ _)]
  · exact pull_push (C.W s) i _
  intro k _ hk
  exact pull_push_other (C.W s) hk _

lemma keep_idem (x : C.FSpace s) : C.keep j s (C.keep j s x) = C.keep j s x := by
  apply by_components
  intro i
  rw [keep_pull,keep_pull,retain_idem]

lemma keep_zero (x : C.FSpace s) :
    C.keep j s x = 0 ↔ ∀ i (I : Face J (s i)), j ∈ I.val → Flat.get I (pull (C.W s) i x) = 0 := by
  simp_rw [← retain_iff,← C.keep_pull]
  exact ⟨fun he i => by rw [he,map_zero],fun he =>
    by_components _ (fun i => (he i).trans (map_zero _).symm)⟩

lemma keep_left (x : C.LSpace s) :
    C.keep j s (C.merge s η (x,0) j) = 0 := by
  apply by_components
  intro i
  rw [keep_pull,merge_left,retain_absent,map_zero]

lemma keep_right (x : C.FSpace s) :
    C.keep j s x = 0 ↔ ((C.merge s η).symm (fun k => if k = j then x else 0)).2 = 0 := by
  rw [C.keep_zero]
  let y (k : J) := if k = j then x else 0
  constructor
  · intro hx
    apply by_components (C.H s η)
    intro i
    rw [C.merge_right,map_zero]
    apply Flat.ext
    rintro ⟨⟨k,I⟩,hk⟩
    rw [get_collect,map_zero]
    change Flat.get I (pull (C.W s) (η i) (if k = j then x else 0)) = 0
    by_cases he : k = j
    · subst k
      rw [ite_eq_left rfl]
      exact hx _ I hk
    rw [ite_eq_right he,map_zero,map_zero]
  · intro h i I hi
    obtain ⟨k,rfl⟩ := η.surjective i
    let v : Slice J true (s (η k)) := ⟨(j,I),hi⟩
    have h0 := congrArg (fun u => Flat.get v (pull (C.H s η) k u)) h
    change Flat.get v (pull (C.H s η) k ((C.merge s η).symm y).2) =
      Flat.get v (pull (C.H s η) k 0) at h0
    rw [merge_right,get_collect,map_zero,map_zero] at h0
    simpa only [v,y,ite_true] using h0

variable {j}
def ontoMark (h : C.π j = j) :
    C.total.folded.Map C.right.folded.shift :=
  C.partition.right.after (embed C.total.folded h)

lemma keep_f (h : C.π j = j) (x : C.total.folded.even.space) :
    C.keep j evenDeg x = 0 ↔ (C.ontoMark h).chain.f x = 0 := by
  let P := C.total.folded
  change _ ↔ (C.partition.even.symm
    (coordinates C.π P.even (oneCopy C.π P.even j x))).2 = 0
  rw [show coordinates C.π P.even (oneCopy C.π P.even j x) =
    (fun k => if k = j then x else 0) by funext k; rw [single_eq]; congr 1]
  exact C.keep_right j _ (Equiv.refl _) _

lemma keep_g (h : C.π j = j) (x : C.total.folded.odd.space) :
    C.keep j oddDeg x = 0 ↔ (C.ontoMark h).chain.g x = 0 := by
  let P := C.total.folded
  change _ ↔ (C.partition.odd.symm
    (coordinates C.π P.odd (oneCopy C.π P.odd j x))).2 = 0
  rw [show coordinates C.π P.odd (oneCopy C.π P.odd j x) =
    (fun k => if k = j then x else 0) by funext k; rw [single_eq]; congr 1]
  exact C.keep_right j _ (prev _) _

abbrev screen (h : C.π j = j) : Screen C.total.folded :=
  PeriodComplex.select (C.ontoMark h) (C.keep j evenDeg) (C.keep j oddDeg)
    (C.keep_f h) (C.keep_g h) (C.keep_idem j _) (C.keep_idem j _)

def selection (h : C.π j = j) :
    Selection (C.partition.deletion j) (C.screen h) where
  put := embed _ h
  back := evaluation _ _ j
  re := embed_eval h
  ro := embed_eval_odd h
  left x := by
    let P := C.total.folded
    let q := coordinates C.π P.even
    change C.keep j evenDeg (q (q.symm (C.partition.even (x,0))) j) = 0
    rw [LinearEquiv.apply_symm_apply]
    exact C.keep_left j _ (Equiv.refl _) x
  zero x := (C.keep_f h x).mp
  zero' x := (C.keep_g h x).mp

theorem selected_bound (hj : C.π j = j) {z : ℂ_[p]} {R : ℝ}
    (hr : 0 < R) (hl : C.High false R) (hq : C.High true R)
    (hz : z ≠ 0) (ht : 1 < ‖z⁻¹‖ * R) :
    (C.total.folded.localChain z).flip.hdim ≤
      (C.screen hj).cut.odd.dim z - (C.screen hj).cut.even.dim z := by
  apply (C.selection hj).dim_bound _ _ hz ht
  · exact C.left.odd_killed hr ((C.cutLevels false).all_odd hr (C.cut_vacant false)
      (fun t => hl t (Nat.zero_le _)))
  · exact C.right.odd_killed hr ((C.cutLevels true).shifted_odd hr (C.cut_vacant true)
      C.cut_zero hq)
end Data
end Cube
end Nuclear
end GpFruit
end
end

/- FaceTrace -/
section
-- Trace over selected faces, adapting Data.trace_eq from
-- DswStepPerturbedSawinSum/Cube by @xiao-qiu-qiu 10423e4295.

noncomputable section
open Finset Equiv GammaDwork GpFruit.Rank.Tate
open scoped Classical
namespace GpFruit.Nuclear.Cube
open Block PeriodComplex Levels
variable {p m t k : ℕ} [Fact p.Prime] {J ι : Type} [Fintype J] [Fintype ι]
    [LinearOrder J] {X : ℕ → Type} (j : J)

open GpFruit.Digits GammaProg.Pins
namespace Data
variable (C : Data p J X)

lemma push_power {I : Type} [Fintype I] (F : I → Block p) (i : I) (k : ℕ) (x : (F i).space) :
    ((pack F).op ^ k) (push F i x) = push F i (((F i).op^k) x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',pow_succ' (F i).op,mul_apply_eq_comp,ih,op_push,mul_apply_eq_comp]

lemma trace_keep (s : ι → ℕ) (hk : 1 ≤ k) :
    nuclearTrace ((C.keep j s).comp ((pack (C.W s)).op ^ k)) =
      ∑ i, nuclearTrace ((retain j X (s i)).comp
        ((C.fullProj (s i)).comp (C.fullOp (s i)^k))) := by
  rw [trace_components (C.W s) _ (((pack (C.W s)).nuc.pow hk).comp_left _)]
  refine sum_congr rfl fun i _ => ?_
  apply congrArg nuclearTrace
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,push_power,keep_pull,pull_push]
  rw [Projected.pow (A:=C.fullStage (s i)) hk]
  rfl

def selectedTerm (t k : ℕ) :=
  ∑ I ∈ univ.filter (fun I : Finset J => I.card = t ∧ send (C.π^k) I = I ∧ j ∈ I),
    nuclearTrace ((C.proj t).comp (C.iterate t I k))

lemma one_diag (I : Face J t) (k : ℕ) :
    nuclearTrace (((Flat.get I).comp ((retain j X t).comp
      ((C.fullProj t).comp (C.fullOp t ^ k)))).comp (Flat.put I)) =
      if send (C.π^k) I.val = I.val ∧ j ∈ I.val then
        nuclearTrace ((C.proj t).comp (C.iterate t I.val k)) else 0 := by
  by_cases hj : j ∈ I.val
  · have he : (Flat.get I).comp ((retain j X t).comp ((C.fullProj t).comp (C.fullOp t ^ k))) =
        (Flat.get I).comp ((C.fullProj t).comp (C.fullOp t ^ k)) := by
      apply ContinuousLinearMap.ext
      intro x
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,get_retain,ite_eq_left hj]
      rfl
    rw [he,C.diagonal_trace]
    simp only [hj,and_true]
  have he : ((Flat.get I).comp ((retain j X t).comp
      ((C.fullProj t).comp (C.fullOp t ^ k)))).comp (Flat.put I) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,get_retain,ite_eq_right hj]
    rfl
  rw [he,nuclearTrace_zero,ite_eq_right (fun h => hj h.2)]

lemma trace_retain (t : ℕ) (hk : 1 ≤ k) :
    nuclearTrace ((retain j X t).comp ((C.fullProj t).comp (C.fullOp t ^ k))) =
      C.selectedTerm j t k := by
  rw [Flat.trace _ ((((C.fullStage t).raw.nuc.pow hk).comp_left (C.fullProj t)).comp_left _)]
  let g (I : Finset J) := if send (C.π^k) I = I ∧ j ∈ I then
    nuclearTrace ((C.proj t).comp (C.iterate t I k)) else 0
  let s := univ.filter (fun I : Finset J => I.card = t)
  calc
    _ = ∑ I : Face J t, g I.val := sum_congr rfl fun I _ => C.one_diag j I k
    _ = ∑ I ∈ s, g I :=
      (Finset.sum_subtype (p := fun I => I.card = t) s (by simp [s]) g).symm
    _ = _ := by
      unfold g s selectedTerm
      rw [← sum_filter,filter_filter]

lemma selected_total (k n : ℕ) (hn : Fintype.card J < n) :
    (∑ t ∈ range n, (-1:ℂ_[p])^t * C.selectedTerm j t k) = selectedSum C k j := by
  simp only [selectedTerm,selectedSum,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  rw [sum_eq_single_of_mem I.card (mem_range.mpr (I.card_le_univ.trans_lt hn))]
  · simp only [true_and,eq_self,mul_ite,mul_zero]
  · intro t _ ht
    rw [ite_eq_right (fun h => ht h.1.symm),mul_zero]

lemma trace_sides (S : Screen (C.total.folded))
    (hk : 1 ≤ k) :
    S.cut.even.trace k - S.cut.odd.trace k =
    nuclearTrace (S.u.comp (C.total.folded.even.op ^ k)) -
      nuclearTrace (S.v.comp (C.total.folded.odd.op ^ k)) :=
  congrArg₂ (· - ·) (congrArg nuclearTrace (Screen.power _ _ S.even hk))
    (congrArg nuclearTrace (Screen.power _ _ S.odd hk))

lemma trace_component (s : ι → ℕ) (hk : 1 ≤ k) :
    nuclearTrace ((C.keep j s).comp ((pack (C.W s)).op ^ k)) =
    ∑ i, C.selectedTerm j (s i) k := by
  rw [trace_keep _ _ _ hk]
  exact sum_congr rfl fun i _ => C.trace_retain j _ hk

lemma degree_sum (_hk : 1 ≤ k) :
    (∑ i : Index (Fintype.card J), C.selectedTerm j (evenDeg i) k) -
    (∑ i : Index (Fintype.card J), C.selectedTerm j (oddDeg i) k) = selectedSum C k j := by
  let n := Fintype.card J + 1
  rw [← sum_sub_distrib]
  change (∑ i : Fin n, (fun a => C.selectedTerm j (2*a) k -
    C.selectedTerm j (2*a+1) k) i.val) = _
  refine (Fin.sum_univ_eq_sum_range (fun a => C.selectedTerm j (2*a) k -
    C.selectedTerm j (2*a+1) k) n).trans ?_
  exact (pair_sum (fun a => C.selectedTerm j a k) n).trans
    (C.selected_total j k _ (by unfold n;omega))

variable {j} in
theorem trace_screen (hj : C.π j = j) (hk : 1 ≤ k) :
    (C.screen hj).cut.even.trace k - (C.screen hj).cut.odd.trace k = selectedSum C k j := by
  exact (C.trace_sides (C.screen hj) hk).trans
    ((congrArg₂ (· - ·) (C.trace_component j (evenDeg (m:=Fintype.card J)) hk)
      (C.trace_component j (oddDeg (m:=Fintype.card J)) hk)).trans (C.degree_sum j hk))
end Data
end Cube
end Nuclear
end GpFruit
end
end

/- AlgebraicMass -/
section
noncomputable section
open Module GammaDwork Equiv Finset
open scoped Classical
namespace GpFruit.Nuclear
variable {p : ℕ} [Fact p.Prime] {P : PeriodComplex p} {z w : ℂ_[p]} {n : ℕ}

lemma Root.power {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ_[p] Y]
    {T : Y →L[ℂ_[p]] Y} {x : Y} (h : Root T z x) (k : ℕ) :
    Root (T^k) (z^k) x := by
  obtain ⟨m,hm⟩ := h
  let A := z • T
  have he : Commute (∑ i ∈ range k, A^i) (1-A) :=
    (geom_sum_mul_neg A k).trans (mul_neg_geom_sum A k).symm
  refine ⟨m,?_⟩
  rw [← smul_pow,← geom_sum_mul_neg,he.mul_pow,mul_apply_eq_comp,hm,map_zero]

namespace PeriodComplex
variable (P)

def onQuot : Module.End ℂ_[p] (P.even.space ⧸ P.chain.e.range) :=
  P.chain.e.range.mapQ _ P.even.op.toLinearMap (by
    rintro _ ⟨x,rfl⟩
    exact ⟨P.odd.op x,P.odd_map x⟩)

def toQuot (z : ℂ_[p]) : roots P.even.op z →ₗ[ℂ_[p]] P.even.space ⧸ P.chain.e.range :=
  P.chain.e.range.mkQ.comp (roots P.even.op z).subtype

def weight (z : ℂ_[p]) := (P.localChain z).d.ker.map (P.toQuot z)

lemma weight_ne (hz : z ≠ 0) :
    (P.toQuot z).ker = (P.localChain z).e.range := by
  ext x
  rw [LinearMap.mem_ker,toQuot,LinearMap.comp_apply,← LinearMap.mem_ker,
    Submodule.ker_mkQ]
  constructor
  · exact Block.mapRoot_lift hz P.chain.e P.odd_map x
  rintro ⟨y,rfl⟩
  exact ⟨y.val,rfl⟩

lemma weight_dim (hz : z ≠ 0) :
    finrank ℂ_[p] (P.weight z) = (P.localChain z).hdim := by
  have h := (resolved_nuclear P.even.nuc hz).1
  have he : (P.localChain z).e.range ≤ (P.localChain z).d.ker := by
    rintro _ ⟨y,rfl⟩
    exact (P.localChain z).de y
  rw [weight,image_dimension,P.weight_ne hz,inf_eq_right.mpr he,Folded.hdim_eq]

lemma weight_finite (hz : z ≠ 0) : FiniteDimensional ℂ_[p] (P.weight z) := by
  have h := (resolved_nuclear P.even.nuc hz).1
  unfold weight
  infer_instance

lemma weight_le (hz : z ≠ 0) : P.weight z ≤ P.onQuot.maxGenEigenspace z⁻¹ := by
  rintro _ ⟨y,_,rfl⟩
  exact Root.image (T:=P.onQuot) hz P.chain.e.range.mkQ (fun _ => rfl)
    (A:=P.even.op) (y:=y.val) y.property

lemma collect (s : Finset ℂ_[p]) (hs : 0 ∉ s) :
    FiniteDimensional ℂ_[p] ↥(s.sup P.weight) ∧
    finrank ℂ_[p] ↥(s.sup P.weight) = ∑ z ∈ s, (P.localChain z).hdim ∧
    s.sup P.weight ≤ pieces P.onQuot s := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty,sum_empty]
    exact ⟨inferInstance,finrank_bot _ _,bot_le⟩
  | @insert z s hz ih =>
    have h0 : z ≠ 0 := by rintro rfl;exact hs (mem_insert_self _ _)
    obtain ⟨hf,hm,hle⟩ := ih fun h => hs (mem_insert_of_mem h)
    have he := P.weight_finite h0
    have hd := (separate_pieces (T:=P.onQuot) hz).mono (P.weight_le h0) hle
    have hh := Submodule.finrank_sup_add_finrank_inf_eq (P.weight z) (s.sup P.weight)
    rw [hd.eq_bot,finrank_bot,add_zero,hm,P.weight_dim h0] at hh
    rw [sup_insert,sum_insert hz]
    refine ⟨inferInstance,hh,?_⟩
    unfold pieces
    rw [sup_insert]
    exact sup_le_sup (P.weight_le h0) hle

lemma merged_rank (s : Finset ℂ_[p]) (hs : 0 ∉ s)
    (W : Submodule ℂ_[p] (P.even.space ⧸ P.chain.e.range)) [FiniteDimensional ℂ_[p] W]
    (hc : ∀ z ∈ s, P.weight z ≤ W) :
    (∑ z ∈ s, (P.localChain z).hdim) ≤ finrank ℂ_[p] W := by
  rw [← (P.collect s hs).2.1]
  exact Submodule.finrank_mono (Finset.sup_le hc)

abbrev mult (n : ℕ) (hn : 1 ≤ n) (B : Block p) : Block p :=
  ⟨_,_,B.op ^ n,B.nuc.pow hn⟩

lemma sequence {A B : Block p} (f : A.space →ₗ[ℂ_[p]] B.space)
    (h : ∀ x, f (A.op x) = B.op (f x)) (n : ℕ) (x : A.space) :
    f ((A.op ^ n) x) = (B.op ^ n) (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,h,ih,pow_succ',mul_apply_eq_comp]

abbrev power (n : ℕ) (hn : 1 ≤ n) : PeriodComplex p where
  even := mult n hn P.even
  odd := mult n hn P.odd
  chain := P.chain
  even_map := sequence _ P.even_map n
  odd_map := sequence _ P.odd_map n

lemma weight_power (hn : 1 ≤ n) (x : ℂ_[p]) :
    P.weight x ≤ (P.power n hn).weight (x ^ n) := by
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨⟨y.val,Root.power (T:=P.even.op) (z:=x) (x:=y.val) y.property n⟩,?_,rfl⟩
  have he : P.chain.d y.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hy)
  exact Subtype.ext he

lemma merge_power (hn : 1 ≤ n) (s : Finset ℂ_[p]) (hs : 0 ∉ s)
    (hw : w ≠ 0) (hc : ∀ z ∈ s, z^n = w) :
    (∑ z ∈ s, (P.localChain z).hdim) ≤ ((P.power n hn).localChain w).hdim := by
  let Q := P.power n hn
  have hf := Q.weight_finite hw
  rw [← Q.weight_dim hw]
  apply P.merged_rank s hs (Q.weight w)
  intro x hx
  rw [← hc x hx]
  exact P.weight_power hn _
end PeriodComplex
end Nuclear
end GpFruit
end
end

/- Repeated -/
section
noncomputable section
open Finset Equiv GammaDwork GpFruit.Rank.Tate
open scoped Classical
namespace GpFruit.Nuclear.Cube
open Block PeriodComplex Levels
variable {p m t : ℕ} [Fact p.Prime] {J ι : Type} [Fintype J] [Fintype ι]
    [LinearOrder J] {X : ℕ → Type} (j : J)

namespace Data
variable {k : ℕ} (C E : Data p J X)

structure Runs (k : ℕ) : Prop where
  perm : E.π = C.π^k
  iter : ∀ t (I : Finset J), I.card = t → E.T t I = C.iterate t I k
  edge : E.D = C.D
  proj : E.proj = C.proj

variable {C E}

lemma Runs.full (h : C.Runs E k) (t : ℕ) : C.fullOp t ^ k = E.fullOp t := by
  have he (I : Face J t) (x : Ball p (X t)) :
      (C.fullOp t ^ k) (Flat.put I x) = E.fullOp t (Flat.put I x) := by
    rw [C.full_pow]
    have hi : (facePerm C.π t ^ k) I = facePerm E.π t I := by
      apply Subtype.ext
      rw [iter_face,face_val,h.perm]
    rw [hi,← h.iter _ _ I.property]
    exact (Flat.permute_put (facePerm E.π t) (fun a => E.T t a.val) I x).symm
  apply ContinuousLinearMap.ext
  intro x
  rw [← Flat.expand x,map_sum,map_sum]
  exact sum_congr rfl fun I _ => he I _


def coords (C : Data p J X) (s : ι → ℕ) :
    C.FSpace s ≃ₗ[ℂ_[p]] (∀ i, Ball p (Whole J X (s i))) :=
  components (C.W s)

def moveTo (C E : Data p J X) (s : ι → ℕ) := (C.coords s).trans (E.coords s).symm

lemma pull_move (C E : Data p J X) (s : ι → ℕ) (i : ι) (x : C.FSpace s) :
    E.coords s (C.moveTo E s x) i = C.coords s x i :=
  congrFun ((E.coords s).apply_symm_apply (C.coords s x)) i

def raised (C : Data p J X) (t k : ℕ) :
    Ball p (Whole J X t) →L[ℂ_[p]] Ball p (Whole J X t) :=
  (Flat.across (C.proj t)).comp (C.fullOp t ^ k)

lemma rises (C : Data p J X) (s : ι → ℕ) (hk : 1 ≤ k) (i : ι) (x : C.FSpace s) :
    C.coords s (((pack (C.W s)).op ^ k) x) i =
      C.raised (s i) k (C.coords s x i) := by
  have he (k : ℕ) : pull (C.W s) i (((pack (C.W s)).op ^ k) x) =
      ((C.W s i).op ^ k) (pull (C.W s) i x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp,pull_op,ih,pow_succ',mul_apply_eq_comp]
  refine (he k).trans ?_
  exact DFunLike.congr_fun (Projected.pow (A:=C.fullStage (s i)) hk) _

lemma Runs.raised (h : C.Runs E k) (t : ℕ) : C.raised t k = E.raised t 1 := by
  unfold Data.raised
  rw [pow_one,h.full,← h.proj]

lemma Runs.period (h : C.Runs E k) (hk : 1 ≤ k) (s : ι → ℕ) (x : C.FSpace s) :
    C.moveTo E s (((pack (C.W s)).op ^ k) x) = (pack (E.W s)).op (C.moveTo E s x) := by
  apply (E.coords s).injective
  funext i
  have he := E.rises s (le_refl 1) i (C.moveTo E s x)
  rw [pow_one] at he
  rw [pull_move,he,C.rises s hk,h.raised,pull_move]

def fallAt (C : Data p J X) (s t : ℕ) :
    Ball p (Whole J X s) →ₗ[ℂ_[p]] Ball p (Whole J X t) :=
  C.fullLevels.jump s t

lemma Runs.lower (h : C.Runs E k) (t : ℕ) : C.lower t = E.lower t := by
  unfold Data.lower Data.edge
  rw [h.edge]

lemma Runs.fall (h : C.Runs E k) (s t : ℕ) : C.fallAt s t = E.fallAt s t := by
  by_cases hh : s = t+1
  · subst s
    unfold fallAt
    rw [jump_succ,jump_succ]
    exact congrArg ContinuousLinearMap.toLinearMap (h.lower t)
  unfold fallAt
  rw [jump_miss _ hh,jump_miss _ hh]

lemma peek_down (C : Data p J X) (i : Index (Fintype.card J)) (x : C.total.folded.even.space) :
    C.coords oddDeg (C.total.folded.chain.d x) (prev _ i) =
      C.fallAt (evenDeg i) (oddDeg (prev _ i)) (C.coords evenDeg x i) :=
  pull_assemble C.total.E C.total.O C.total.σ C.total.d i x

lemma peek_up (C : Data p J X) (i : Index (Fintype.card J)) (x : C.total.folded.odd.space) :
    C.coords evenDeg (C.total.folded.chain.e x) i =
      C.lower (evenDeg i) (C.coords oddDeg x i) :=
  pull_assemble C.total.O C.total.E (Equiv.refl _) C.total.e i x

lemma Runs.down (h : C.Runs E k) (x : C.total.folded.even.space) :
    E.total.folded.chain.d (C.moveTo E evenDeg x) = C.moveTo E oddDeg (C.total.folded.chain.d x) := by
  apply (E.coords oddDeg).injective
  funext i
  obtain ⟨a,rfl⟩ := (prev (Fintype.card J)).surjective i
  rw [peek_down,pull_move,pull_move,peek_down,h.fall]

lemma Runs.up (h : C.Runs E k) (x : C.total.folded.odd.space) :
    E.total.folded.chain.e (C.moveTo E oddDeg x) = C.moveTo E evenDeg (C.total.folded.chain.e x) := by
  apply (E.coords evenDeg).injective
  funext i
  rw [peek_up,pull_move,pull_move,peek_up,h.lower]

def Runs.chain (h : C.Runs E k) (hk : 1 ≤ k) :
    Map (C.total.folded.shift.power k hk) E.total.folded.shift where
  chain := ⟨(C.moveTo E oddDeg).toLinearMap,(C.moveTo E evenDeg).toLinearMap,h.up,h.down⟩
  even := h.period hk (oddDeg (m:=(Fintype.card J)))
  odd := h.period hk (evenDeg (m:=(Fintype.card J)))

theorem Runs.bound (h : C.Runs E k) (hk : 1 ≤ k) {w : ℂ_[p]}
    (s : Finset ℂ_[p]) (hs : 0 ∉ s) (hw : w ≠ 0) (hc : ∀ z ∈ s, z^k = w) :
    (∑ z ∈ s, (C.total.folded.localChain z).flip.hdim) ≤
      (E.total.folded.localChain w).flip.hdim := by
  let Q := C.total.folded.shift.power k hk
  let u := C.moveTo E (oddDeg (m:=Fintype.card J))
  let v := C.moveTo E (evenDeg (m:=Fintype.card J))
  have hu (x) : C.total.folded.chain.e (u.symm x) = v.symm (E.total.folded.chain.e x) := by
    apply v.injective
    rw [v.apply_symm_apply,← show E.total.folded.chain.e (u (u.symm x)) =
      v (C.total.folded.chain.e (u.symm x)) from h.up _,u.apply_symm_apply]
  have hv (x) : C.total.folded.chain.d (v.symm x) = u.symm (E.total.folded.chain.d x) := by
    apply u.injective
    rw [u.apply_symm_apply,← show E.total.folded.chain.d (v (v.symm x)) =
      u (C.total.folded.chain.d (v.symm x)) from h.down _,v.apply_symm_apply]
  let r : E.total.folded.shift.chain.Arrow Q.chain :=
    ⟨u.symm.toLinearMap,v.symm.toLinearMap,hu,hv⟩
  exact (C.total.folded.shift.merge_power hk s hs hw hc).trans
    ((h.chain hk).reflect r (fun x => u.symm_apply_apply x) hw)
end Data
end Cube
end Nuclear
end GpFruit
end
end

/- PowerPeak -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
variable {D : ℕ} [NeZero D]

def board (n d : ℕ) [LinearOrder (Positions n d)] (hp : 2 ≤ p)
    (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y) :=
  Stage.cube (Equiv.refl (Positions n d)) hp ht (place_cycle h.based)

theorem board_runs (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y)
    (D : ℕ) [NeZero D] :
    (board n d hp ht h).Runs (board n d hp ht (h.power D)) D where
  perm := rotate_pow _ _
  iter t I hi := by
    rw [board,board,Stage.iterate_cube _ _ _ _ hi D (NeZero.pos _)]
    change Stage.transfer _ _ _ _ _ _ (rotate (τ^D)) _ _ = _
    rw [rotate_pow]
  edge := rfl
  proj := rfl

lemma stationary (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y)
    (hD : τ^D = 1) : (board n d hp ht (h.power D)).π none = none := by
  change rotate (τ^D) none = _
  simp [hD,rotate,permCongr_apply]

omit [NeZero D] [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))] in
lemma sign_split (p n : ℕ) [Fact p.Prime] (hD : τ^D = 1) : sign p τ n ^ D = 1 := by
  have hh : (((Perm.sign τ : ℤ) : ℂ_[p])^D) = 1 := by
    rw [← Int.cast_pow,← Units.val_pow_eq_pow_val,← map_pow,hD,map_one,Units.val_one,Int.cast_one]
  rw [sign,Marked.twist,mul_pow,hh,← pow_mul,Nat.mul_comm,pow_mul,hh,one_pow,one_mul]

variable (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y)
variable (hD : τ^D = 1)
abbrev endpoint (n d : ℕ) [LinearOrder (Positions n d)] (hp : 2 ≤ p)
    (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y) (hD : τ^D = 1) :=
  ((board n d hp ht (h.power D)).screen (stationary hp ht h hD)).cut

theorem endpoint_trace (hd : d < n) (j : ℕ) [NeZero j] :
    let M := endpoint n d hp ht h hD
    (1 - (p^(b*D*j):ℕ) : ℂ_[p]) * (M.odd.trace j - M.even.trace j) =
      (band (b*D*j) (n-d) d x y:ℂ_[p]) := by
  have h0 := excision hp ht hd (h.power D) (show (τ^D)^j = 1 by rw [hD,one_pow])
  have he := (board n d hp ht (h.power D)).trace_screen (stationary hp ht h hD) (NeZero.pos j)
  dsimp only
  erw [← neg_sub _ (1:ℂ_[p]),← neg_sub ((endpoint n d hp ht h hD).even.trace j)
    ((endpoint n d hp ht h hD).odd.trace j),neg_mul_neg,he]
  exact h0

lemma board_high (hd : d ≤ n) (hn : t+1 ≤ n) (side : Bool) :
    (board n d hp ht h).High side (GpFruit.radius p (n-(t+1))^b) := by
  let a := Fintype.equivFinOfCardEq (show Fintype.card (Option (Fin t)) = t+1 by simp)
  exact Stage.high _ hp ht a (cardPos hd) (by simpa using hn)
    side (place_cycle h.based) (place_clear h.distinct h.units 0)

theorem low_minus (hd : d < t) (hn : t+1 ≤ n) (w : ℂ_[p])
    (hw : Limited p (b*D) (n-(t+1)) w)
    (u : Finset ℂ_[p]) (hu : ∀ z ∈ u, z^D = w)
    {r : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hd₀ : PowerData (signal b n d τ x y) r a c)
    (hr : u ⊆ r) : (∑ z ∈ u,c z) ≤
      (endpoint n d hp ht h hD).odd.dim w⁻¹ - (endpoint n d hp ht h hD).even.dim w⁻¹ := by
  let f (z : ℂ_[p]) := z⁻¹ * sign p τ n
  have hf : Function.Injective f := fun _ _ hij =>
    inv_injective (mul_right_cancel₀ (sign_ne p τ n) hij)
  have ha (z) (hz : z ∈ u) : f z ≠ 0 := mul_ne_zero
    (inv_ne_zero (by rintro rfl;exact hd₀.1 (hr hz))) (sign_ne _ _ _)
  have h0 : 0 ∉ u.image f := by
    intro h'
    obtain ⟨z,hz,he⟩ := mem_image.mp h'
    exact ha z hz he
  have h1 (v) (hv : v ∈ u.image f) : v^D = w⁻¹ := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    rw [show f z = z⁻¹ * sign p τ n from rfl,mul_pow,sign_split p n hD,mul_one,inv_pow,hu z hz]
  have hw' := inv_ne_zero hw.ne
  have h2 := (board_runs (n:=n) (d:=d) hp ht h D).bound (NeZero.pos D) _ h0 hw' h1
  rw [sum_image hf.injOn] at h2
  let H := h.power D
  have hb := board_high (n:=n) (d:=d) hp ht H (by omega) hn
  refine le_trans (sum_le_sum fun z hz => ?_) (h2.trans
    ((board n d hp ht H).selected_bound (stationary hp ht h hD)
      (pow_pos (GpFruit.radius_pos _ _) _) (hb false) (hb true) hw' (by rw [inv_inv]; exact hw)))
  rw [((signed h hp ht hd (by omega : d < n)).orders hd₀ (hr hz)).2,scale_dim,scale_dim]
  exact (period n d hp ht h).shift.local_euler (ha z hz)
end Labels
end GammaProg
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Negative
section
/- Sheets -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime]
variable {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ} {T U : ℕ → ℤ} {z : ℂ_[p]}
variable {R S : ℝ} {n m : ℕ}

structure Reserve (a : ℂ_[p] → ℕ) (n : ℕ) : Prop where
  fixed : ∀ σ : ℂ_[p] ≃+* ℂ_[p], ∀ z, a (σ z) = a z
  total : ∀ r : Finset ℂ_[p], (∑ x ∈ r,a x) ≤ n

def Major (z : ℂ_[p]) (W : ℕ → ℂ_[p]) (n : ℕ) : Prop :=
  ∃ d : ℤ, Value z W d ∧ d ≤ n

lemma Major.congr {X Y : ℕ → ℂ_[p]} (h : Major z X n) (he : ∀ j, 1 ≤ j → X j = Y j) :
    Major z Y n := by
  obtain ⟨d,hd,hl⟩ := h
  exact ⟨d,hd.congr he,hl⟩

def Sheet (p : ℕ) [Fact p.Prime] (R : ℝ) (T : ℕ → ℤ) (n : ℕ) :=
  ∃ a : ℂ_[p] → ℕ, Reserve a n ∧ ∀ z c : ℂ_[p], z ≠ 0 → c ≠ 0 →
    1 < ‖z/c‖ * R → Major z (fun j => c^j*(T j:ℂ_[p])) (a (z/c))

namespace Sheet
lemma zero (p : ℕ) [Fact p.Prime] (R : ℝ) : Sheet p R (fun _ => 0) 0 := by
  refine ⟨fun _ => 0,⟨fun _ _ => rfl,fun _ => by simp⟩,fun z c _ _ _ => ⟨0,?_,by simp⟩⟩
  simpa only [Int.cast_zero,mul_zero] using Value.zero z

lemma mono (h : Sheet p R T n) (hl : n ≤ m) : Sheet p R T m := by
  obtain ⟨a,ha,ht⟩ := h
  exact ⟨a,⟨ha.fixed,fun u => (ha.total _).trans hl⟩,ht⟩

lemma congr (h : Sheet p R T n) (he : ∀ j, 1 ≤ j → T j = U j) : Sheet p R U n := by
  obtain ⟨a,ha,ht⟩ := h
  refine ⟨a,ha,fun z c hz hc hr => (ht z c hz hc hr).congr (fun j hj => ?_)⟩
  rw [he j hj]

lemma add (h : Sheet p R T n) (k : Sheet p R U m) : Sheet p R (fun j => T j + U j) (n+m) := by
  obtain ⟨a,ha,ht⟩ := h
  obtain ⟨b,hb,hu⟩ := k
  refine ⟨fun x => a x + b x,⟨fun σ x => by rw [ha.fixed,hb.fixed],?_⟩,?_⟩
  · intro u
    rw [sum_add_distrib]
    exact Nat.add_le_add (ha.total _) (hb.total _)
  intro z c hz hc hr
  obtain ⟨d,hd,hl⟩ := ht z c hz hc hr
  obtain ⟨e,he,hk⟩ := hu z c hz hc hr
  exact ⟨d+e,(hd.add he).congr fun j _ => by rw [Int.cast_add,mul_add],by rw [Nat.cast_add];exact add_le_add hl hk⟩

lemma sum {ι : Type} (u : Finset ι) {W : ι → ℕ → ℤ} {v : ι → ℕ}
    (h : ∀ i ∈ u, Sheet p R (W i) (v i)) :
    Sheet p R (fun j => ∑ i ∈ u, W i j) (∑ i ∈ u,v i) := by
  induction u using Finset.induction_on with
  | empty => simp only [sum_empty];exact zero p R
  | @insert i u hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun y hy => h y (mem_insert_of_mem hy)))

lemma scale (h : Sheet p R T n) (q : ℤ) (hq : (q:ℂ_[p]) ≠ 0)
    (hl : ‖(q:ℂ_[p])‖ * S ≤ R) : Sheet p S (fun j => q^j * T j) n := by
  obtain ⟨a,ha,ht⟩ := h
  let f (x : ℂ_[p]) := x/q
  have hi : Function.Injective f := fun _ _ he => (div_left_inj₀ hq).mp he
  refine ⟨a ∘ f,⟨?_,?_⟩,?_⟩
  · intro σ z
    simpa only [Function.comp_apply,f,map_div₀,map_intCast] using ha.fixed σ (z/q)
  · intro u
    simpa only [sum_image hi.injOn,Function.comp_apply] using ha.total (u.image f)
  intro z c hz hc hs
  have hr : 1 < ‖z / (c*q)‖ * R := by
    rw [← div_div, norm_div,div_mul_eq_mul_div,lt_div_iff₀ (norm_pos_iff.mpr hq),
      one_mul]
    have hd := mul_le_mul_of_nonneg_left hl (norm_nonneg (z/c))
    refine lt_of_lt_of_le ?_ hd
    rw [mul_left_comm,← mul_assoc]
    exact (lt_mul_of_one_lt_right (norm_pos_iff.mpr hq) hs).trans_eq (mul_assoc _ _ _).symm
  have hv := ht z (c*q) hz (mul_ne_zero hc hq) hr
  simp only [Function.comp_apply,f,div_div]
  exact hv.congr (fun j _ => by rw [mul_pow,Int.cast_mul,Int.cast_pow,mul_assoc])

end Sheet

lemma PowerData.sheet (h : PowerData T s a b) (R : ℝ) (ha : ∑ x ∈ s,a x ≤ n) :
    Sheet p R T n := by
  refine ⟨massAt s a,⟨fun σ x => (h.mass_stable σ x).1,?_⟩,fun z c hz hc _ => ?_⟩
  · intro u
    simp only [massAt,← sum_filter]
    exact (sum_le_sum_of_subset (fun x hx => (mem_filter.mp hx).2)).trans ha
  exact ⟨_,h.value hc hz,sub_le_self _ (Int.natCast_nonneg _)⟩

lemma PowerData.outside (h : PowerData T s a b) : Sheet p 1 T 0 := by
  refine ⟨fun _ => 0,⟨fun _ _ => rfl,fun _ => by simp⟩,fun z c hz hc hl => ⟨_,h.value hc hz,?_⟩⟩
  rw [mul_one] at hl
  have ha : massAt s a (z/c) = 0 := by
    unfold massAt
    split
    · rename_i hm
      by_contra hn
      exact hl.not_ge (integral_norm_le_one (h.integral hm (.inl hn)))
    rfl
  rw [diffAt,ha]
  omega
end Freq
end GammaProg
end
end

/- Walk -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime]
variable {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ} {T U : ℕ → ℤ} {z : ℂ_[p]}
variable {R S : ℝ} {n m : ℕ}

open Filter Topology
variable {q : ℂ_[p]} {A B : Block p}

def Difference (q : ℂ_[p]) (A B : Block p) (T : ℕ → ℤ) :=
  ∀ j, 1 ≤ j → (1 - q^j) * (A.trace j - B.trace j) = (T j:ℂ_[p])

lemma Difference.bound (h : Difference q A B T) (hz : z ≠ 0)
    (hc : Major z (fun j => (T j:ℂ_[p])) n) :
    signedCount A B z ≤ signedCount A B (z/q) + n := by
  obtain ⟨d,hd,hn⟩ := hc
  have hx := (value_block A B hz).sub (dilated_block A B q hz)
  have hy := hd.congr (U:=fun j => (A.trace j-B.trace j)-q^j*(A.trace j-B.trace j))
    (fun j hj => by rw [← h j hj,sub_mul,one_mul])
  have he := hx.unique hz hy
  omega

lemma walk_window (hr : 1 < ‖z‖ * R) (hq : ‖q‖ < 1) (h0 : q ≠ 0) (k : ℕ) :
    1 < ‖z/q^k‖ * R := by
  rw [norm_div,norm_pow,div_mul_eq_mul_div,lt_div_iff₀ (pow_pos (norm_pos_iff.mpr h0) _),one_mul]
  exact (pow_le_one₀ (norm_nonneg _) hq.le).trans_lt hr

lemma walk_estimate (h : Difference q A B T)
    (ha : ∀ w : ℂ_[p], w ≠ 0 → 1 < ‖w‖ * R → Major w (fun j => (T j:ℂ_[p])) (a w))
    (hr : 1 < ‖z‖ * R) (hq : ‖q‖ < 1) (h0 : q ≠ 0) (hz : z ≠ 0) (k : ℕ) :
    signedCount A B z ≤ signedCount A B (z/q^k) + ↑(∑ i ∈ range k,a (z/q^i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := div_ne_zero hz (pow_ne_zero k h0)
    have hu := h.bound hh (ha _ hh (walk_window hr hq h0 k))
    rw [div_div,← pow_succ] at hu
    rw [sum_range_succ,Nat.cast_add]
    omega

lemma Sheet.walk (hs : Sheet p R T n) (h : Difference q A B T) (hq : ‖q‖ < 1) (h0 : q ≠ 0) :
    ∃ a : ℂ_[p] → ℕ, Reserve a n ∧ ∀ z : ℂ_[p], z ≠ 0 → 1 < ‖z‖*R →
      ∀ᶠ k : ℕ in atTop, A.dim z⁻¹ - B.dim z⁻¹ ≤ ∑ i ∈ range k,a (z/q^i) := by
  obtain ⟨a,ha,hc⟩ := hs
  have hu (w : ℂ_[p]) (hw : w ≠ 0) (hr : 1 < ‖w‖ * R) :
      Major w (fun j => (T j:ℂ_[p])) (a w) := by
    simpa only [div_one,one_pow,one_mul] using hc w 1 hw one_ne_zero (by rwa [div_one])
  refine ⟨a,ha,fun z hz hr => ?_⟩
  filter_upwards [count_eventually A B hq h0 hz] with k hk
  have he := walk_estimate h hu hr hq h0 hz k
  rw [hk,signedCount] at he
  omega

variable {ι : ℂ_[p] ≃+* ℂ} {D : ℕ} [NeZero D] {L : ℝ}
def apart (ι : ℂ_[p] ≃+* ℂ) (q : ℂ_[p]) (u : Finset ℂ_[p]) :=
  ∀ x ∈ u, ∀ y ∈ u, ‖ι y‖ < ‖ι q‖ * ‖ι x‖

lemma Thin.distinct (h : Thin ι L s) (he : ‖ι q‖ = L^D) :
    apart ι q (s.image (fun z => z^D)) := by
  obtain ⟨R,hR⟩ := h
  intro x hx y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  rw [map_pow,norm_pow,map_pow,norm_pow,he,← mul_pow]
  exact pow_lt_pow_left₀ ((hR w hw).1.trans_lt (hR z hz).2) (norm_nonneg _) (NeZero.ne D)

lemma apart.unique_index (h : apart ι q s) (h0 : q ≠ 0) (hq : 1 ≤ ‖ι q‖)
    {x y : ℂ_[p]} (hx : x ∈ s) (hy : y ∈ s) {i j : ℕ} (he : x/q^i = y/q^j) :
    j ≤ i := by
  by_contra! hlt
  have hs : y = x*q^(j-i) := by
    rw [eq_comm,div_eq_div_iff (pow_ne_zero _ h0) (pow_ne_zero _ h0)] at he
    apply mul_right_cancel₀ (pow_ne_zero i h0)
    rw [he,mul_assoc,← pow_add,Nat.sub_add_cancel hlt.le]
  have hh := h _ hx _ hy
  rw [hs,map_mul,map_pow,norm_mul,norm_pow,mul_comm] at hh
  exact hh.not_ge (mul_le_mul_of_nonneg_right (le_self_pow₀ hq (by omega)) (norm_nonneg _))

lemma Reserve.shifts (ha : Reserve a n) (h : apart ι q s) (h0 : q ≠ 0)
    (hq : 1 ≤ ‖ι q‖) (k : ℕ) : ∑ x ∈ s, ∑ i ∈ range k, a (x/q^i) ≤ n := by
  let f : ℂ_[p] × ℕ → ℂ_[p] := fun v => v.1 / q^v.2
  have hi : Set.InjOn f (↑(s ×ˢ range k)) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    have hx' := (mem_product.mp hx).1
    have hy' := (mem_product.mp hy).1
    change x/q^i = y/q^j at he
    obtain rfl := le_antisymm (h.unique_index h0 hq hy' hx' he.symm)
      (h.unique_index h0 hq hx' hy' he)
    exact Prod.ext ((div_left_inj₀ (pow_ne_zero _ h0)).mp he) rfl
  have hs := ha.total ((s ×ˢ range k).image f)
  rw [sum_image hi,sum_product] at hs
  exact hs

lemma Reserve.combine (ha : Reserve a n) (h : apart ι q s) (h0 : q ≠ 0)
    (hq : 1 ≤ ‖ι q‖) (c : ℂ_[p] → ℕ)
    (hc : ∀ z ∈ s, ∀ᶠ k : ℕ in atTop, c z ≤ ∑ i ∈ range k, a (z/q^i)) :
    ∑ z ∈ s,c z ≤ n := by
  have hs : ∀ᶠ k : ℕ in atTop, ∀ z ∈ s, c z ≤ ∑ i ∈ range k, a (z/q^i) :=
    (eventually_all_finite s.finite_toSet).mpr hc
  obtain ⟨k,hk⟩ := hs.exists
  exact (sum_le_sum hk).trans (ha.shifts h h0 hq k)
end Freq
end GammaProg
end
end

/- Through -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime]
variable {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ} {T U : ℕ → ℤ} {z : ℂ_[p]}
variable {R S : ℝ} {n m : ℕ}

open Filter Topology
variable {q : ℂ_[p]} {A B : Block p}

variable {ι : ℂ_[p] ≃+* ℂ} {D : ℕ} [NeZero D] {L : ℝ}
variable {u : Finset ℂ_[p]} {c : ℂ_[p] → ℕ} {l t : ℕ} [NeZero l]

omit [NeZero D] in
lemma reserve_fiber (h : PowerData T s a b) (hc : Reserve c n)
    (hq : ∀ σ : ℂ_[p] ≃+* ℂ_[p], σ q = q)
    (hd : u ⊆ s) (hu : ∀ x ∈ u,x^D = z)
    (σ : ℂ_[p] ≃+* ℂ_[p])
    (hk : ∀ v : Finset ℂ_[p], v ⊆ s → (∀ x ∈ v,x^D = σ z) →
      ∀ᶠ k : ℕ in atTop, ∑ w ∈ v,b w ≤ ∑ i ∈ range k,c (σ z/q^i)) :
    ∀ᶠ k : ℕ in atTop, ∑ w ∈ u,b w ≤ ∑ i ∈ range k,c (z/q^i) := by
  let v := u.filter fun x => b x ≠ 0
  have hv (x) (hx : x ∈ v) : σ x ∈ s := (h.active (hd (mem_filter.mp hx).1)
    (.inr (mem_filter.mp hx).2) σ).1
  have hm : v.image σ ⊆ s := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hv x hx
  have hu' (x) (hx : x ∈ v.image σ) : x^D = σ z := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    rw [← map_pow,hu w (mem_filter.mp hw).1]
  have he : ∑ w ∈ u,b w = ∑ w ∈ v.image σ,b w := by
    rw [sum_image σ.injective.injOn,← sum_filter_ne_zero]
    refine sum_congr rfl fun x hx => ?_
    have hj := (h.mass_stable σ x).2
    rw [massAt,massAt,ite_eq_left (hv x hx),ite_eq_left (hd (mem_filter.mp hx).1)] at hj
    exact hj.symm
  filter_upwards [hk _ hm hu'] with k hh
  rw [he]
  refine hh.trans_eq (sum_congr rfl (fun i _ => ?_))
  simpa only [map_div₀,map_pow,hq] using hc.fixed σ (z/q^i)

lemma Reserve.through (hc : Reserve c n) (h : PowerData T s a b)
    (hg : Orbit.Growth (Real.sqrt (p^l:ℕ)) t T)
    (hq : ∀ σ : ℂ_[p] ≃+* ℂ_[p], σ q = q)
    (hq' : ‖ι q‖ = L^D) (hq1 : 1 ≤ ‖ι q‖) (h0 : q ≠ 0)
    (hk : ∀ z, Labels.Limited p (l*D) t z → ∀ v : Finset ℂ_[p], v ⊆ s →
      (∀ x ∈ v,x^D = z) →
      ∀ᶠ k : ℕ in atTop, ∑ w ∈ v,b w ≤ ∑ i ∈ range k,c (z/q^i))
    (hu : u ⊆ s) (hr : Thin ι L u) : (∑ w ∈ u,b w) ≤ n := by
  let f (x : ℂ_[p]) := x^D
  have hm : ∀ w ∈ u,f w ∈ u.image f := fun _ hw => mem_image_of_mem f hw
  rw [← sum_fiberwise_of_maps_to hm]
  apply hc.combine (hr.distinct hq') h0 hq1
  intro z _
  let v := u.filter fun w => f w = z
  have hl : v ⊆ s := (filter_subset _ _).trans hu
  have hd (x) (hx : x ∈ v) : x^D = z := (mem_filter.mp hx).2
  by_cases hy : ∃ x ∈ v,b x ≠ 0
  · obtain ⟨x,hx,hb⟩ := hy
    obtain ⟨σ,hσ⟩ := h.some_low (hl hx) (.inr hb) hg ι
    have hh : Labels.Limited p (l*D) t (σ z) := by
      rw [Labels.Limited,← hd x hx,map_pow,norm_pow,pow_mul,← mul_pow]
      exact one_lt_pow₀ hσ (NeZero.ne D)
    exact reserve_fiber h hc hq hl hd σ (hk _ hh)
  push Not at hy
  exact Eventually.of_forall fun k => by rw [sum_eq_zero hy];exact Nat.zero_le _
end Freq
end GammaProg
end
end

/- Negative -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
variable {D : ℕ} [NeZero D]

def packet (l k d : ℕ) [NeZero l] (x y : Fin (t+1) → Bar p) (j : ℕ) : ℤ :=
  ∑ i ∈ range (k+1), ((((p^l:ℕ):ℤ)^i)^j *
    signal l (k-i+d) d 1 (tail x) (advanced x y i) j +
  if d = 0 then 0 else
    (((p^l:ℕ):ℤ)^(i+1))^j * signal l (k-i+(d-1)) (d-1) 1 (tail x)
      (advanced x y (i+1)) j)

variable (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y)
variable (hD : τ^D = 1)

theorem differ (hd : d < n) :
    Difference ((p:ℂ_[p])^(b*D)) (endpoint n d hp ht h hD).odd (endpoint n d hp ht h hD).even
      (packet (b*D) (n-d) d x y) := by
  intro j hj
  let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
  have he := endpoint_trace hp ht h hD hd j
  dsimp only at he
  rw [band_signal,Nat.cast_pow,pow_mul (p:ℂ_[p]) (b*D) j] at he
  exact he

omit [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))] in
lemma norm_power (p l : ℕ) [Fact p.Prime] [NeZero l] :
    ‖(p:ℂ_[p])^l‖ < 1 ∧ (p:ℂ_[p])^l ≠ 0 := by
  have h1 : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp : ‖(p:ℂ_[p])‖ < 1 := by rw [norm_p_padicComplex];exact inv_lt_one_of_one_lt₀ h1
  rw [norm_pow]
  exact ⟨pow_lt_one₀ (norm_nonneg _) hp (NeZero.ne l),pow_ne_zero _
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero)⟩

include hp ht h hD in
theorem negative {r u : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} {N : ℕ}
    (hd : d < t) (hn : t+1 ≤ n) (hd₀ : PowerData (signal b n d τ x y) r a c)
    (hs : Sheet p (GpFruit.radius p (n-(t+1)) ^ (b*D)) (packet (b*D) (n-d) d x y) N)
    (ι : ℂ_[p] ≃+* ℂ) (hu : u ⊆ r) (hr : Thin ι (p^b:ℕ) u) :
    (∑ z ∈ u,c z) ≤ N := by
  obtain ⟨hq,h0⟩ := norm_power p (b*D)
  obtain ⟨f,hf,hv⟩ := hs.walk (differ (n:=n) (d:=d) hp ht h hD (by omega)) hq h0
  have he : ‖ι ((p:ℂ_[p])^(b*D))‖ = ((p^b:ℕ):ℝ)^D := by
    rw [map_pow,map_natCast,norm_pow,Complex.norm_natCast,Nat.cast_pow,pow_mul]
  have h1 : 1 ≤ ‖ι ((p:ℂ_[p])^(b*D))‖ := by
    rw [he]
    exact one_le_pow₀ (Nat.one_le_cast.mpr (pow_pos (Fact.out : p.Prime).pos _))
  have hg : Orbit.Growth (Real.sqrt (p^b:ℕ)) (n-(t+1)) (signal b n d τ x y) := by
    simpa only [Nat.add_sub_of_le hn] using h.growth (by omega) (by omega : d < t+1) (n-(t+1))
  refine hf.through hd₀ hg (fun σ => by rw [map_pow,map_natCast]) he h1 h0 ?_ hu hr
  intro w hw v hv' hu'
  exact (hv w hw.ne hw).mono fun k hk =>
    (low_minus hp ht h hD hd hn w hw v hu' hd₀ hv').trans hk
end Labels
end GammaProg
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Tiers
section
/- Witt -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Orbit
open GammaProg.Freq ArithmeticFunction
variable {p : ℕ} [Fact p.Prime]
variable {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ} {T U : ℕ → ℤ} {z : ℂ_[p]}
variable {R S : ℝ} {n m : ℕ}

def PeriodicSum (T : ℕ → ℤ) := ∃ u : ℕ → ℤ,
  ∀ k : ℕ, k > 0 → ∑ i ∈ k.divisors, (i:ℤ) * u i = T k

lemma PeriodicSum.orbits (h : integerOrbits T) : PeriodicSum T := by
  obtain ⟨u,hu⟩ := h
  refine ⟨fun i => u i,fun k hk => ?_⟩
  rw [hu k hk,← sum_filter]
  have he : k.divisors = (Icc 1 k).filter fun i => i ∣ k := by
    ext i
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun ⟨h,_⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h hk,Nat.le_of_dvd hk h⟩,h⟩,
      fun h => ⟨h.2,hk.ne'⟩⟩
  rw [he]

lemma PeriodicSum.congr (h : PeriodicSum T) (he : ∀ k > 0,T k = U k) : PeriodicSum U := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,fun k hk => (hu k hk).trans (he k hk)⟩

lemma PeriodicSum.mult (h : PeriodicSum T) (c : ℤ) : PeriodicSum (fun k => c * T k) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨fun i => c * u i,fun k hk => ?_⟩
  dsimp only
  rw [← hu k hk,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma PeriodicSum.sum {I : Type} (r : Finset I) (V : I → ℕ → ℤ)
    (h : ∀ i ∈ r,PeriodicSum (V i)) : PeriodicSum (fun k => ∑ i ∈ r,V i k) := by
  unfold PeriodicSum at h
  choose! u hu using h
  refine ⟨fun k => ∑ i ∈ r,u i k,fun k hk => ?_⟩
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => hu i hi k hk

lemma card_pairs (n : ℕ) : n.divisorsAntidiagonal.card ≤ 2*n.sqrt := by
  let u := Icc 1 n.sqrt
  let f (i : ℕ) := (i,n/i)
  let g (i : ℕ) := (n/i,i)
  have hs : n.divisorsAntidiagonal ⊆ u.image f ∪ u.image g := by
    rintro ⟨i,j⟩ h
    obtain ⟨hij,hne⟩ := Nat.mem_divisorsAntidiagonal.mp h
    change i*j = n at hij
    have hp : 0 < i ∧ 0 < j := by
      apply And.intro <;> apply Nat.pos_of_ne_zero <;> intro h' <;> simp [h',hne.symm] at hij
    have hl : i ≤ n.sqrt ∨ j ≤ n.sqrt := by
      by_contra! h'
      exact (Nat.lt_succ_sqrt n).not_ge ((Nat.mul_le_mul h'.1 h'.2).trans_eq hij)
    rw [mem_union]
    rcases hl with hl|hl
    · exact Or.inl (mem_image.mpr ⟨i,mem_Icc.mpr ⟨hp.1,hl⟩,
        Prod.ext rfl (Nat.div_eq_of_eq_mul_right hp.1 hij.symm)⟩)
    · exact Or.inr (mem_image.mpr ⟨j,mem_Icc.mpr ⟨hp.2,hl⟩,
        Prod.ext (Nat.div_eq_of_eq_mul_left hp.2 hij.symm) rfl⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  have he : u.card = n.sqrt := by simp [u]
  rw [two_mul,← he]
  exact Nat.add_le_add card_image_le card_image_le

lemma periodic_vanish {u : ℕ → ℤ} (hu : ∀ k : ℕ, k > 0 → ∑ i ∈ k.divisors,(i:ℤ)*u i = T k)
    (hb : ∀ i > 0, |T i| ≤ m) (hn : (2*m)^2 < n) : (n:ℤ) * u n = 0 := by
  have hn' : 0 < n := by omega
  have he := sum_eq_iff_sum_mul_moebius_eq.mp hu n hn'
  have hd : |(n:ℤ)*u n| ≤ (n.divisorsAntidiagonal.card:ℤ) * m := by
    rw [← he]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx => ?_
    have hk := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have h0 : 0 < x.2 := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hk;omega)
    rw [abs_mul,Int.cast_id]
    exact (mul_le_of_le_one_left (abs_nonneg _) abs_moebius_le_one).trans (hb _ h0)
  have hl : n.divisorsAntidiagonal.card * m < n := by
    have hs := Nat.sqrt_le' n
    have hsq : n.sqrt*(2*m) < n := by
      nlinarith [sq_nonneg ((n.sqrt:ℤ) - 2*m)]
    exact (Nat.mul_le_mul_right m (card_pairs n)).trans_lt (by linarith)
  by_contra hv
  have hh := Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right (n:ℤ) (u n)) hv
  rw [Int.natAbs_natCast] at hh
  have hh' : (n:ℤ) ≤ |(n:ℤ)*u n| := by rw [← Int.natCast_natAbs];exact_mod_cast hh
  exact (not_le.mpr (show (n.divisorsAntidiagonal.card:ℤ) * m < n by exact_mod_cast hl))
    (hh'.trans hd)

lemma PeriodicSum.truncate (h : PeriodicSum T) (hb : ∀ i > 0,|T i| ≤ m) :
    ∃ u : ℕ → ℤ,∀ k > 0, T k =
      ∑ i ∈ Icc 1 ((2*m)^2),if i ∣ k then (i:ℤ) * u i else 0 := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u,fun k hk => ?_⟩
  rw [← hu k hk,← sum_filter]
  symm
  refine sum_subset ?_ ?_
  · intro i hi
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2,hk.ne'⟩
  intro i hi h'
  apply periodic_vanish hu hb
  exact lt_of_not_ge fun hl => h' (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi,hl⟩,(Nat.mem_divisors.mp hi).1⟩)

lemma geometric_cycle {ζ : ℂ_[p]} (h : IsPrimitiveRoot ζ n) (k : ℕ) :
    ∑ i ∈ range n,(ζ^i)^k = if n ∣ k then (n:ℂ_[p]) else 0 := by
  simp_rw [← pow_mul,mul_comm _ k,pow_mul]
  split
  · rename_i hk
    simp [(h.pow_eq_one_iff_dvd _).mpr hk]
  rename_i hk
  have hl : ζ^k - 1 ≠ 0 := sub_ne_zero.mpr (mt (h.pow_eq_one_iff_dvd _).mp hk)
  apply mul_right_cancel₀ hl
  rw [geom_sum_mul,← pow_mul,mul_comm k n,pow_mul,h.pow_eq_one,one_pow,sub_self,zero_mul]

lemma cycle_free (hn : 1 ≤ n) (u : ℤ) :
    Sheet p 1 (fun k => if n ∣ k then (n:ℤ) * u else 0) 0 := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] n
  refine ⟨fun _ => 0,⟨fun _ _ => rfl,fun _ => by simp⟩,fun z c hz hc hm => ?_⟩
  rw [mul_one] at hm
  have hu (i : ℕ) : ζ^i*c ≠ z := by
    intro he
    have h1 : (z/c)^n = 1 := by
      rw [← he,mul_div_cancel_right₀ _ hc,← pow_mul,mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
    have h2 := one_lt_pow₀ hm (NeZero.ne n)
    rw [← norm_pow,h1,norm_one] at h2
    exact lt_irrefl _ h2
  have hf (d : ℕ) :
      Value z (fun j => ∑ i ∈ range n,(d:ℂ_[p]) * (ζ^i*c)^j) 0 := by
    have h := Value.sum (s:=range n) (fun i _ => Value.single hz (ζ^i*c) d)
    simpa only [ite_eq_right (hu _),sum_const_zero] using h
  refine ⟨_,((hf u.toNat).sub (hf (-u).toNat)).congr (fun k _ => ?_),by simp⟩
  have hd : (u.toNat:ℂ_[p]) - (-u).toNat = u := by
    exact_mod_cast (show (u.toNat:ℤ) - (-u).toNat = u by omega)
  simp only [mul_pow,← mul_sum,← sum_mul,← sub_mul,hd,geometric_cycle hζ]
  split <;> push_cast <;> ring

lemma PeriodicSum.bounded (p : ℕ) [Fact p.Prime] (h : PeriodicSum T)
    (hb : ∀ i > 0,|T i| ≤ m) : Sheet p 1 T 0 := by
  obtain ⟨u,hu⟩ := h.truncate hb
  have hv := Sheet.sum (p:=p) (Icc 1 ((2*m)^2)) (v:=fun _ => 0)
    (W:=fun i j => if i ∣ j then (i:ℤ)*u i else 0)
    (fun i hi => cycle_free (mem_Icc.mp hi).1 _)
  rw [sum_const_zero] at hv
  exact hv.congr fun k hk => (hu k hk).symm
end Orbit
end GammaProg
end
end

/- OrbitTail -/
section
noncomputable section
open GammaDwork Finset Function Polynomial GammaProg.RH GammaBezoutAux Equiv
open scoped Classical
namespace GammaProg.Orbit
variable {p b j : ℕ} [Fact p.Prime]
variable {K : Type} [Field K] {I : Type} [Fintype I]

lemma periodic_push (e : K ≃+* FExt p b 1) (hb : 1 ≤ b) (hj : 1 ≤ j)
    {g : K[X]} (hg : g.Monic) (a : K[X]) (n : ℕ) (W : Polynomial (MvPolynomial I K)) :
    PeriodicSum (fun s => push e g a n W (j*s)) := by
  induction n using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      let P := equations g a W
      refine (show PeriodicSum (fun s => geoCount (fun i => (P i).map e.toRingHom) (j*s))
        from PeriodicSum.orbits (dilated _ hb hj)).congr ?_
      intro s _
      rw [push,signed_zero,test_one _ hg]
      exact (geoCount_congr (s:=j*s) P e.toRingHom
        ((fqSubfieldIncl p b (j*s)).comp e.toRingHom) (RingEquiv.refl _) rfl)
    have h := PeriodicSum.sum (range n) (fun i s => push e g a i (addFactor (n-i) W) (j*s))
      (fun i hi => ih i (mem_range.mp hi) _)
    refine (h.mult (-1)).congr ?_
    intro s _
    simp only [neg_one_mul,push,signed_recurrence (Nat.pos_of_ne_zero hn),test_add]


theorem periodic (e : K ≃+* FExt p b 1) (hb : 1 ≤ b)
    {g : K[X]} (hg : g.Monic) (a : K[X]) (r d : ℕ) :
    PeriodicSum (sequence e r d g a) := by
  simpa only [one_mul] using (show PeriodicSum (fun s => sequence e r d g a (1*s)) from
    periodic_push e hb le_rfl hg a _ _)

theorem small (e : K ≃+* FExt p b 1) {g : K[X]} (hg : g.Monic)
    (a : K[X]) {n d : ℕ} (hd : d ≤ n) (hn : n ≤ g.natDegree) (j : ℕ) :
    |sequence e n d g a j| ≤ n.choose d := by
  let f := (fqSubfieldIncl p b j).comp e.toRingHom
  have hp : |(sequence e n d g a j:ℝ)| ≤ n.choose d := by
    rw [value]
    change |(signedClass n d (g.map f) (a.map f):ℝ)| ≤ _
    rw [actual hd]
    unfold prog
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (n.choose d:ℝ)
      (fun y hy => G_le (mem_filter.mp hy).1 d)).trans ?_
    have hl := fiber_le (hg.map f) (a.map f) n
    rw [natDegree_map,Nat.sub_eq_zero_of_le hn,pow_zero] at hl
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by exact_mod_cast hl)
  exact_mod_cast hp
end GammaProg.Orbit

namespace GammaProg.Labels
open GammaProg.Freq
variable {p b n m d : ℕ} [Fact p.Prime] [NeZero b] {α β : Fin m → Bar p}

theorem outside (h : Regular b 1 α β) (hd : d ≤ n) (hn : n ≤ m) :
    Sheet p 1 (signal b n d 1 α β) 0 := by
  obtain ⟨g,hg,hs,hr,a,_,hv⟩ := h.polys (base p b) (base_card p b) n
  obtain ⟨hm,he⟩ := mem_mon_iff.mp hg
  have hi := Orbit.periodic (RingEquiv.refl _) (NeZero.pos b) hm a n d
  have ht : Orbit.PeriodicSum (signal b n d 1 α β) := by
    apply (hi.mult ((-1)^m * (-1)^d)).congr
    intro j hj
    simp only [signal_eq hs hd hr hv 1 hj,map_one,Units.val_one,one_pow,one_mul]
  refine ht.bounded p (m:=n.choose d) (fun j hj => ?_)
  simp only [signal_eq hs hd hr hv 1 hj,map_one,Units.val_one,one_pow,one_mul,
    abs_mul,abs_pow,abs_neg,abs_one]
  exact Orbit.small _ hm a hd (he.symm ▸ hn) _
end Labels
end GammaProg
end
end

/- Tiers -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
open GammaProg.Ranks
variable {i k u e : ℕ}

lemma shift_rate (p : ℕ) [Fact p.Prime] (hs : s+2 ≤ i+k) :
    GpFruit.radius p s ≤ (p:ℝ)^i * (GpFruit.Raw.Canonical.rate p ^ k)⁻¹ := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [GpFruit.radius,GpFruit.Raw.Canonical.rate,inv_pow,inv_pow,inv_inv,inv_inv,← pow_add]
  exact pow_le_pow_right₀ hp.le hs

omit [NeZero b] in
lemma shift_scale {T : ℕ → ℤ} {N : ℕ} (h : Sheet p ((GpFruit.Raw.Canonical.rate p ^ k)⁻¹ ^ b) T N)
    (hs : s+2 ≤ i+k) :
    Sheet p (GpFruit.radius p s ^ b) (fun j => (((p^b:ℕ):ℤ)^i)^j * T j) N := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine h.scale _ ?_ ?_
  · push_cast
    exact pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  push_cast
  rw [norm_pow,norm_pow,norm_p_padicComplex,inv_pow,inv_pow,← pow_mul,
    Nat.mul_comm b i,pow_mul,← div_eq_inv_mul,div_le_iff₀ (by positivity),mul_comm _ ((_ ^ i)^b),
    ← mul_pow]
  exact pow_le_pow_left₀ (GpFruit.radius_pos _ _).le (shift_rate p hs) _

variable {W w : ℕ}

def Tier (p b t s d : ℕ) [Fact p.Prime] [NeZero b] (W w : ℕ) :=
  ∀ e ≤ d, ∀ u ≤ s+1, ∀ α β : Fin t → Bar p, Regular b 1 α β →
    Sheet p (GpFruit.radius p u ^ b) (signal b (t+u) e 1 α β) (W * row t e u / w)

def due (t s e i : ℕ) := if i ≤ s+1 then row t e (s+1-i) else 0

lemma Tier.single (h : Tier p b t s d W w) {α β : Fin t → Bar p} (ha : Regular b 1 α β)
    (he : e ≤ d) (hn : e ≤ n) (hi : i+n = t+1+s) :
    Sheet p (GpFruit.radius p s ^ b)
      (fun j => (((p^b:ℕ):ℤ)^i)^j * signal b n e 1 α β j) (W * due t s e i / w) := by
  unfold due
  split
  · rename_i hl
    have h0 := h e he (s+1-i) (by omega) _ _ ha
    rw [show t+(s+1-i) = n by omega,GpFruit.radius] at h0
    exact shift_scale h0 (by omega)
  · rw [Nat.mul_zero,Nat.zero_div]
    have h0 := outside ha hn (by omega : n ≤ t)
    apply shift_scale (k:=0) _ (by omega)
    simpa only [pow_zero,inv_one,one_pow] using h0

lemma Tier.slice (h : Tier p b t s d W w) (ha : Regular b 1 x y)
    (hk : k+d = t+1+s) (hi : i ≤ k) :
    Sheet p (GpFruit.radius p s ^ b) (fun j =>
      (((p^b:ℕ):ℤ)^i)^j * signal b (k-i+d) d 1 (tail x) (advanced x y i) j +
      if d = 0 then 0 else
        (((p^b:ℕ):ℤ)^(i+1))^j * signal b (k-i+(d-1)) (d-1) 1 (tail x)
          (advanced x y (i+1)) j)
      (W * due t s d i / w + if d = 0 then 0 else W * due t s (d-1) (i+1) / w) := by
  have h0 := h.single (i:=i) (n:=k-i+d) (advance_regular ha i) (e:=d)
    le_rfl (by omega) (by omega)
  by_cases hd : d = 0
  · simpa only [ite_eq_left hd,add_zero] using h0
  · simp only [ite_eq_right hd]
    exact h0.add (h.single (advance_regular ha (i+1)) (by omega) (by omega) (by omega))

lemma due_pair (t s d i : ℕ) :
    due t s d i + (if d = 0 then 0 else due t s (d-1) (i+1)) =
      if i ≤ s+1 then row t d (s+1-i) + prior t d (s+1-i) else 0 := by
  cases d with
  | zero =>
    have h (u) : prior t 0 u = 0 := rfl
    simp [due,h]
  | succ d =>
    simp only [due,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    by_cases hi : i ≤ s
    · rw [ite_eq_left (show i ≤ s+1 by omega),ite_eq_left (by omega : i+1 ≤ s+1),
        show s+1-i = (s-i)+1 by omega,show s+1-(i+1) = s-i by omega,prior,ite_eq_left (by omega : i ≤ s+1)]
    by_cases he : i = s+1
    · subst i
      simp [prior]
    rw [ite_eq_right (show ¬i ≤ s+1 by omega),ite_eq_right (by omega : ¬i+1 ≤ s+1),add_zero,ite_eq_right (show ¬i ≤ s+1 by omega)]

lemma due_count (ht : 1 ≤ t) (hd : d < t) (hk : k+d = t+1+s) :
    (∑ i ∈ range (k+1), (due t s d i + if d = 0 then 0 else due t s (d-1) (i+1))) =
      t.choose d * Small.B t s := by
  simp_rw [due_pair]
  rw [← sum_filter]
  have he : (range (k+1)).filter (fun i => i ≤ s+1) = range (s+2) := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    omega
  have hr := sum_range_reflect (fun j => row t d j + prior t d j) (s+2)
  simp only [show s+2-1 = s+1 by omega] at hr
  rw [he,hr]
  simpa only [Ranks.bottom,ite_eq_right hd.ne,add_zero] using packet_count ht hd.le s

lemma Tier.packet_bound (hw : 0 < w) (h : Tier p b t s d W w) (ha : Regular b 1 x y)
    (hd : d < t) (hk : k+d = t+1+s) :
    Sheet p (GpFruit.radius p s ^ b) (packet b k d x y) (W * (t.choose d * Small.B t s) / w) := by
  rw [← due_count (by omega : 1 ≤ t) hd hk]
  apply (Sheet.sum (range (k+1)) (fun i hi => h.slice ha hk
    (Nat.le_of_lt_succ (mem_range.mp hi)))).mono
  rw [Nat.le_div_iff_mul_le hw,sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hg : d = 0
  · simp only [ite_eq_left hg,add_zero]
    exact Nat.div_mul_le_self _ _
  simp only [ite_eq_right hg,add_mul,mul_add]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))] {D : ℕ} [NeZero D]
include D in
theorem bounded_negative (hp : 2 ≤ p) (h : Regular b τ x y) (hD : τ^D = 1)
    {r u : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hd : d < t) (hn : n = t+1+s)
    (hd₀ : PowerData (signal b n d τ x y) r a c)
    (hw : 0 < w) (hrank : Tier p (b*D) t s d W w)
    (ι : ℂ_[p] ≃+* ℂ) (hu : u ⊆ r) (hr : Thin ι (p^b:ℕ) u) :
    (∑ z ∈ u,c z) ≤ W * (t.choose d * Small.B t s) / w := by
  have ht : 1 ≤ Fintype.card (Fin t) := by rw [Fintype.card_fin];omega
  have ha := h.power D
  rw [hD] at ha
  apply negative hp ht h hD hd (by omega) hd₀ _ ι hu hr
  rw [show n - (t+1) = s by omega]
  exact hrank.packet_bound hw ha hd (by omega)
end Labels
end GammaProg
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GaloisMass
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime]
variable {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ} {T U : ℕ → ℤ} {z : ℂ_[p]}
variable {R S : ℝ} {n m : ℕ}
variable {l t : ℕ} [NeZero l]

def rootProduct (s : Finset ℂ_[p]) (a : ℂ_[p] → ℕ) := ∏ x ∈ s,x ^ a x

lemma PowerData.fixed_product (h : PowerData T s a b) (σ : ℂ_[p] ≃+* ℂ_[p]) :
    σ (rootProduct s a) = rootProduct s a := by
  let u := s.filter fun x => a x ≠ 0
  have he : rootProduct s a = ∏ x ∈ u,x^a x := by
    symm
    refine prod_subset (filter_subset _ _) ?_
    intro x hx h'
    rw [show a x = 0 from Classical.byContradiction fun hh => h' (mem_filter.mpr ⟨hx,hh⟩),pow_zero]
  have hu (τ : ℂ_[p] ≃+* ℂ_[p]) (x) (hx : x ∈ u) :
      τ x ∈ u ∧ a (τ x) = a x := by
    obtain ⟨hl,hr⟩ := mem_filter.mp hx
    have hm := (h.active hl (.inl hr) τ).1
    have hk := (h.mass_stable τ x).1
    rw [massAt,massAt,ite_eq_left hm,ite_eq_left hl] at hk
    exact ⟨mem_filter.mpr ⟨hm,hk ▸ hr⟩,hk⟩
  rw [he,map_prod]
  refine prod_nbij' σ σ.symm (fun x hx => (hu σ x hx).1) (fun x hx => (hu σ.symm x hx).1)
    (fun x _ => σ.symm_apply_apply x) (fun x _ => σ.apply_symm_apply x) ?_
  intro x hx
  rw [map_pow,(hu σ x hx).2]

lemma PowerData.det_bound (h : PowerData T s a b) (ι : ℂ_[p] ≃+* ℂ) :
    1 ≤ ‖rootProduct s a‖ * ‖ι (rootProduct s a)‖ := by
  have hi : IsIntegral ℤ (rootProduct s a) := by
    refine IsIntegral.prod _ fun x hx => ?_
    by_cases ha : a x = 0
    · rw [ha,pow_zero]
      exact isIntegral_one
    exact (h.integral hx (.inl ha)).pow _
  have h0 : rootProduct s a ≠ 0 :=
    prod_ne_zero_iff.mpr fun x hx => pow_ne_zero _ (by rintro rfl;exact h.1 hx)
  exact invariant_product hi h0 h.fixed_product ι

def light (R : ℝ) (s : Finset ℂ_[p]) :=
  s.filter fun z => 1 < ‖z‖ * R

lemma PowerData.radius_bound (h : PowerData T s a b) (hR : 0 ≤ R) :
    ‖rootProduct s a‖ * R^(∑ x ∈ s,a x) ≤ R^(∑ x ∈ light R s,a x) := by
  unfold rootProduct light
  rw [norm_prod,← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib,prod_filter]
  refine prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro x hx
  rw [norm_pow,← mul_pow]
  split
  · by_cases ha : a x = 0
    · rw [ha,pow_zero,pow_zero]
    have hu := integral_norm_le_one (h.integral hx (.inl ha))
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hR hu) _
  · rename_i hh
    exact pow_le_one₀ (by positivity) (le_of_not_gt hh)

lemma PowerData.arch_bound (_h : PowerData T s a b) (ι : ℂ_[p] ≃+* ℂ) (_hS : 0 ≤ S)
    (hw : ∀ x ∈ s, a x ≠ 0 → ‖ι x‖ ≤ S) :
    ‖ι (rootProduct s a)‖ ≤ S^(∑ x ∈ s,a x) := by
  rw [rootProduct,map_prod,norm_prod,← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro x hx
  rw [map_pow,norm_pow]
  by_cases ha : a x = 0
  · rw [ha,pow_zero,pow_zero]
  exact pow_le_pow_left₀ (norm_nonneg _) (hw x hx ha) _

lemma PowerData.compare (h : PowerData T s a b) (ι : ℂ_[p] ≃+* ℂ)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hw : ∀ x ∈ s, a x ≠ 0 → ‖ι x‖ ≤ S) :
    R^(∑ x ∈ s,a x) ≤ R^(∑ x ∈ light R s,a x) * S^(∑ x ∈ s,a x) := by
  have hh := mul_le_mul (h.radius_bound hR) (h.arch_bound ι hS hw) (norm_nonneg _)
    (pow_nonneg hR _)
  rw [mul_right_comm _ (R^_) _] at hh
  exact (le_mul_of_one_le_left (pow_nonneg hR _) (h.det_bound ι)).trans hh

lemma radius_twenty (p l t : ℕ) [Fact p.Prime] :
    (GpFruit.radius p t ^ l)^20 = ((p^l:ℕ):ℝ)^(20*(t+2)) := by
  rw [GpFruit.radius,GpFruit.Raw.Canonical.rate,inv_pow (p:ℝ) (t+2),inv_inv,Nat.cast_pow,← pow_mul,
    ← pow_mul,← pow_mul]
  ring

lemma compare_powers {q R : ℝ} {j k t m : ℕ} (hq : 1 < q) (hR : 0 ≤ R)
    (he : R^20 = q^(20*(t+2))) (h : R^j ≤ R^k * (Real.sqrt q^m)^j) :
    20*(t+2)*j ≤ 20*(t+2)*k + 10*m*j := by
  have hp := zero_lt_one.trans hq
  have hu := pow_le_pow_left₀ (pow_nonneg hR _) h 20
  have hs : (Real.sqrt q)^20 = q^10 := by
    rw [show 20 = 2*10 by rfl,pow_mul,Real.sq_sqrt hp.le]
  rw [pow_right_comm R j 20,mul_pow,pow_right_comm R k 20,he,
    pow_right_comm _ j 20,pow_right_comm _ m 20,hs,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    ← pow_add] at hu
  rw [mul_assoc 10]
  exact (pow_le_pow_iff_right₀ hq).mp hu

theorem PowerData.mass_bound (h : PowerData T s a b)
    (hg : Orbit.Growth (Real.sqrt (p^l:ℕ)) t T) :
    (t+12)*(∑ x ∈ s,a x) ≤ 11*(t+2)*(∑ x ∈ light (GpFruit.radius p t^l) s,a x) := by
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  have hq : 1 < ((p^l:ℕ):ℝ) := Nat.one_lt_cast.mpr
    (one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne l))
  have hs : 0 < Real.sqrt (p^l:ℕ) := Real.sqrt_pos_of_pos (zero_lt_one.trans hq)
  have hr := (pow_pos (GpFruit.radius_pos p t) l).le
  have hm := h.compare ι hr (pow_nonneg hs.le (t+1)) fun _ hx ha =>
    h.poles ι hs hg hx (.inl ha)
  have he := compare_powers hq hr (radius_twenty p l t) hm
  linarith only [he,Nat.zero_le ((9*t+9)*(∑ x ∈ s,a x))]

end Freq
end GammaProg
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GlobalRank
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
open GammaProg.Ranks
variable {i k u e : ℕ}

theorem global_rank (hp : 2 ≤ p) (h : Regular b τ x y) (hd : d < t)
    {r : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hr : PowerData (signal b (t+1+s) d τ x y) r a c) :
    (s+12) * (∑ z ∈ r,a z) ≤ 11*(s+2)*row (t+1) d s := by
  let e := Fintype.equivFin (Positions (t+1+s) d)
  let _ : LinearOrder (Positions (t+1+s) d) := LinearOrder.lift' e e.injective
  let _ : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (finSuccEquiv t).symm (finSuccEquiv t).symm.injective
  have hg := h.growth (by omega) (by omega : d < t+1) s
  refine (hr.mass_bound hg).trans (Nat.mul_le_mul_left _ ?_)
  have hs := low_plus h hp hd (Nat.le_add_right (t+1) s)
    (light (GpFruit.radius p s ^ b) r) ?_ hr (filter_subset _ _)
  · simpa only [Nat.add_sub_cancel_left] using hs
  intro z hz
  rw [Nat.add_sub_cancel_left]
  exact (mem_filter.mp hz).2

theorem higher_rank {N C : ℕ} (h : (u+12)*N ≤ 11*(u+2)*C) (hu : u ≤ s+1) :
    N ≤ 11*(s+3)*C / (s+13) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hm := Nat.mul_le_mul_right (s+13) h
  have hl := Nat.mul_le_mul_right C hu
  apply Nat.le_of_mul_le_mul_left _ (show 0 < u+12 by omega)
  nlinarith

theorem tier_relaxed (hp : 2 ≤ p) (hd : d+1 < t) :
    Tier p b t s d (11*(s+3)) (s+13) := by
  intro e he u hu α β h
  cases t with
  | zero => omega
  | succ t =>
    have he' : e < t := by omega
    obtain ⟨r,a,c,hr⟩ := finite_signal h hp he' u
    exact hr.sheet _ (higher_rank (global_rank hp h he' hr) hu)

theorem global_negative (hp : 2 ≤ p) (h : Regular b τ x y)
    {r u : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hd : d+1 < t)
    (hd₀ : PowerData (signal b (t+1+s) d τ x y) r a c)
    (ι : ℂ_[p] ≃+* ℂ) (hu : u ⊆ r) (hr : Thin ι (p^b:ℕ) u) :
    (∑ z ∈ u,c z) ≤ 11*(s+3)*(t.choose d * Small.B t s) / (s+13) := by
  let e := Fintype.equivFin (Positions (t+1+s) d)
  let _ : LinearOrder (Positions (t+1+s) d) := LinearOrder.lift' e e.injective
  let _ : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (finSuccEquiv t).symm (finSuccEquiv t).symm.injective
  let _ : NeZero (orderOf τ) := ⟨(orderOf_pos τ).ne'⟩
  exact bounded_negative hp h (pow_orderOf_eq_one τ) (by omega) rfl hd₀
    (by omega) (tier_relaxed hp hd) ι hu hr

def reduced (q : ℝ) (t d s : ℕ) :=
  let first := 11*(s+2)*row (t+1) d s / (s+12)
  let second := 11*(s+3)*(t.choose d * Small.B t s) / (s+13)
  (first:ℝ) * Real.sqrt q^(s+1) + (second:ℝ) * (10/9 * Real.sqrt q^(s+1))

theorem all_mass (hp : 2 ≤ p) (h : Regular b τ x y) (hd : d+1 < t) (s : ℕ)
    (hq : 10 ≤ ((p^b:ℕ):ℝ)) :
    |(measured b (t+1+s) d τ x y : ℝ)| ≤ reduced (p^b:ℕ) t d s := by
  obtain ⟨r,a,c,hr⟩ := finite_signal h hp (by omega : d < t) s
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  have hg := h.growth (by omega) (by omega : d < t+1) s
  have hs : 0 < Real.sqrt (p^b:ℕ) := Real.sqrt_pos_of_pos (by linarith)
  have hl : (∑ z ∈ r,a z) ≤ 11*(s+2)*row (t+1) d s / (s+12) := by
    rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
    exact global_rank hp h (by omega) hr
  have hc : Band ((p^b:ℕ):ℝ) (fun z => ‖ι z‖) r c
      (11*(s+3)*(t.choose d * Small.B t s) / (s+13)) := by
    intro u hu R hR
    exact global_negative hp h hd hr ι hu ⟨R,hR⟩
  have hi (z : ℂ_[p]) (hz : z ∈ r) : 0 < ‖ι z‖ := norm_pos_iff.mpr
    ((map_ne_zero_iff ι ι.injective).mpr (by rintro rfl;exact hr.1 hz))
  rw [← signal_one]
  refine (hr.at_one ι).trans (add_le_add ?_ (hc.bound hq hi (pow_pos hs _).le ?_))
  · refine (mass r a _ (pow_pos hs (s+1)).le ?_).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hl) (by positivity))
    exact fun z hz ha => hr.poles ι hs hg hz (.inl ha)
  exact fun z hz ha => hr.poles ι hs hg hz (.inr ha)

open Polynomial

theorem prog_bound {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K p]
    {g a : K[X]} (hp : 2 ≤ p) (hq : 10 ≤ Fintype.card K) (hd : d+1 < t)
    (hsq : Squarefree g) (he : g.natDegree = t+1) (ha : IsCoprime a g) (s : ℕ) :
    |prog (t+1+s) d g a| ≤ reduced (Fintype.card K) t d s := by
  obtain ⟨l,_,hl⟩ := FiniteField.card K p
  let _ : NeZero (l:ℕ) := ⟨l.pos.ne'⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra _ _
  let f := (IsAlgClosed.lift (R:=ZMod p) : K →ₐ[ZMod p] Bar p).toRingHom
  obtain ⟨π,α,β,hi,hu,hv,hn,hw⟩ := actual_words f hl
    (show d ≤ t+1+s by omega) hsq he ha
  rw [hw,hl]
  rw [hl] at hq
  exact all_mass hp ⟨hi,hu,hv,hn⟩ hd s (by exact_mod_cast hq)

end Labels
end GammaProg
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.LiftPositive
section
/- Mahler -/
section
noncomputable section
open GammaDwork GammaProg.Gauge Finset
open scoped Classical
namespace GammaProg.Mahler
variable {p a l i n : ℕ} [Fact p.Prime]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E] [IsUltrametricDist E]
variable {F X : E →L[ℂ_[p]] E}

lemma norm_q (p l : ℕ) [Fact p.Prime] : ‖((p^l:ℕ):ℂ_[p])‖ = ((p^l:ℕ):ℝ)⁻¹ := by
  rw [Nat.cast_pow,Nat.cast_pow,norm_pow,norm_p_padicComplex,inv_pow]

lemma factor_gap (ha : a < p^l) (hi : i < p^l) (he : a ≠ i) :
    ‖((p^l:ℕ):ℂ_[p])‖ < ‖(a:ℂ_[p]) - i‖ := by
  have hne : (a:ℤ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
  have h := Freq.integer_product (p:=p) _ hne
  have hl : ‖(((a:ℤ)-i:ℤ):ℂ)‖ < ((p^l:ℕ):ℝ) := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show |(a:ℤ)-i| < (p^l:ℕ) by rw [abs_lt];omega)
  rw [norm_q]
  have hq : 0 < ((p^l:ℕ):ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos l
  rw [← one_div,div_lt_iff₀ hq]
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at h
  exact h.trans_lt (mul_lt_mul_of_pos_left hl (norm_pos_iff.mpr (sub_ne_zero.mpr
    (by exact_mod_cast he))))

def digit (X : E →L[ℂ_[p]] E) (q a : ℕ) := (q:ℂ_[p]) • X + (a:ℂ_[p]) • (1 : E →L[ℂ_[p]] E)

lemma op_ultra (A B : E →L[ℂ_[p]] E) : ‖A+B‖ ≤ max ‖A‖ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  change ‖A x+B x‖ ≤ _
  rw [max_mul_of_nonneg _ _ (norm_nonneg x)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (A.le_opNorm x) (B.le_opNorm x))

lemma small_factor (hX : ‖X‖ ≤ 1) (ha : a < p^l) (hi : i < p^l) :
    ‖digit X (p^l) a - (i:ℂ_[p]) • 1‖ ≤ ‖((a+p^l-i:ℕ):ℂ_[p])‖ := by
  have hx : ‖((p^l:ℕ):ℂ_[p]) • X‖ ≤ ‖((p^l:ℕ):ℂ_[p])‖ :=
    (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hX)
  have hl : ‖((a:ℂ_[p])-i) • (1:E →L[ℂ_[p]] E)‖ ≤ ‖(a:ℂ_[p])-i‖ :=
    by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (show ‖(1:E →L[ℂ_[p]] E)‖ ≤ 1 from ContinuousLinearMap.norm_id_le)
  rw [digit,add_sub_assoc,← sub_smul,Nat.cast_sub (by omega),Nat.cast_add,add_sub_right_comm]
  refine (op_ultra _ _).trans (max_le ?_ ?_)
  · by_cases he : a = i
    · simpa only [he,sub_self,zero_add] using hx
    rw [norm_add_eq_of_norm_lt (factor_gap ha hi he)]
    exact hx.trans (factor_gap ha hi he).le
  · by_cases he : a = i
    · rw [he,sub_self,zero_smul,norm_zero]
      exact norm_nonneg _
    rw [norm_add_eq_of_norm_lt (factor_gap ha hi he)]
    exact hl

lemma factorial_bound (hX : ‖X‖ ≤ 1) (ha : a < p^l) (hn : n ≤ p^l) :
    ‖fall (digit X (p^l) a) n‖ ≤ ‖(n.factorial:ℂ_[p])‖ := by
  have hh : ‖fall (digit X (p^l) a) n‖ ≤ ‖((a+p^l).descFactorial n:ℂ_[p])‖ := by
    induction n with
    | zero =>
      rw [fall,Nat.descFactorial_zero,Nat.cast_one,norm_one (α:=ℂ_[p])]
      exact ContinuousLinearMap.norm_id_le
    | succ i ih =>
      rw [fall,Nat.descFactorial_succ,Nat.cast_mul,norm_mul (α:=ℂ_[p])]
      exact (norm_mul_le _ _).trans (mul_le_mul (small_factor hX ha hn) (ih (by omega))
        (norm_nonneg _) (norm_nonneg _))
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,norm_mul (α:=ℂ_[p])] at hh
  exact hh.trans (mul_le_of_le_one_right (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one _ _))

def weight (X : E →L[ℂ_[p]] E) (n : ℕ) :=
  (n.factorial:ℂ_[p])⁻¹ • fall X n

lemma weight_bound (hX : ‖X‖ ≤ 1) (ha : a < p^l) (hn : n ≤ p^l) :
    ‖weight (digit X (p^l) a) n‖ ≤ 1 := by
  have hn' : (n.factorial:ℂ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [weight,norm_smul,norm_inv,← div_eq_inv_mul]
  exact (div_le_one (norm_pos_iff.mpr hn')).mpr (factorial_bound hX ha hn)

lemma pass (hf : ∀ v, F (X v) = digit X (p^l) a (F v)) (n : ℕ) (v : E) :
    F (weight X n v) = weight (digit X (p^l) a) n (F v) := by
  have h (n) : F (fall X n v) = fall (digit X (p^l) a) n (F v) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [fall_succ,map_sub,map_smul,hf,ih,fall_succ]
  unfold weight
  rw [smul_apply,map_smul,h,smul_apply]

variable {z : ℂ_[p]} {φ : E →L[ℂ_[p]] ℂ_[p]} {j b : ℕ}

structure Branch (X : E →L[ℂ_[p]] E) (l : ℕ) (F : E →L[ℂ_[p]] E) : Prop where
  short : ‖F‖ ≤ 1
  digit_action : ∃ a < p^l, ∀ v, F (X v) = digit X (p^l) a (F v)

lemma Branch.comp {G : E →L[ℂ_[p]] E} (hf : Branch X l F) (hg : Branch X j G) :
    Branch X (l+j) (G.comp F) := by
  refine ⟨(G.opNorm_comp_le F).trans ((mul_le_of_le_one_left (norm_nonneg _) hg.short).trans hf.short),?_⟩
  obtain ⟨a,ha,hF⟩ := hf.digit_action
  obtain ⟨c,hc,hG⟩ := hg.digit_action
  refine ⟨a + p^l*c,?_,fun v => ?_⟩
  · rw [pow_add]
    exact (Nat.add_lt_add_right ha _).trans_le (by
      rw [add_comm,← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hc)
  simp only [ContinuousLinearMap.comp_apply,hF,digit,add_apply,
    smul_apply,one_apply_eq_self,map_add,map_smul,hG,Nat.cast_add,Nat.cast_mul,pow_add]
  module

def Expansion (X : E →L[ℂ_[p]] E) (l : ℕ) (φ : E →L[ℂ_[p]] ℂ_[p]) (z : ℂ_[p]) :=
  ∃ (I : Type) (_ : Fintype I) (F : I → E →L[ℂ_[p]] E),
    (∀ i, Branch X l (F i)) ∧ ∀ v, z * φ v = ∑ i, φ (F i v)

lemma Expansion.comp {w : ℂ_[p]} (h : Expansion X l φ z) (k : Expansion X j φ w) :
    Expansion X (l+j) φ (w*z) := by
  obtain ⟨I,hI,F,hf,hz⟩ := h
  obtain ⟨J,hJ,G,hg,hw⟩ := k
  refine ⟨I × J,inferInstance,fun i => (G i.2).comp (F i.1),
    fun i => (hf i.1).comp (hg i.2),fun v => ?_⟩
  rw [mul_assoc,hz,mul_sum,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => hw _

lemma Expansion.iterate (h : Expansion X b φ z) (j : ℕ) : Expansion X (b*j) φ (z^j) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,pow_zero]
    refine ⟨Unit,inferInstance,fun _ => 1,fun _ => ⟨ContinuousLinearMap.norm_id_le,
      0,by simp,fun v => ?_⟩,fun v => ?_⟩ <;> simp [digit]
  | succ j ih =>
    rw [Nat.mul_succ,pow_succ']
    exact ih.comp h

lemma Expansion.estimate (h : Expansion X l φ z) (hX : ‖X‖ ≤ 1) (hn : n ≤ p^l) (v : E) :
    ‖z * φ (weight X n v)‖ ≤ ‖φ‖ * ‖v‖ := by
  obtain ⟨I,hI,F,hf,hz⟩ := h
  rw [hz]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i _
  obtain ⟨a,ha,h⟩ := (hf i).digit_action
  rw [pass h]
  refine (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact ((weight _ _).le_of_opNorm_le (weight_bound hX ha hn) _).trans
    (by rw [one_mul];simpa only [one_mul] using (F i).le_of_opNorm_le (hf i).short v)

lemma Expansion.moment (h : Expansion X b φ z) (hz : z ≠ 0) (hX : ‖X‖ ≤ 1)
    (hn : n ≤ p^(b*j)) : ‖φ.comp (weight X n)‖ ≤ ‖φ‖ * (‖z‖⁻¹)^j := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  rw [ContinuousLinearMap.comp_apply, mul_right_comm,inv_pow,← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (norm_pos_iff.mpr hz) _),mul_comm _ (‖z‖^j),← norm_pow,← norm_mul]
  exact (h.iterate j).estimate hX hn v

lemma Expansion.polynomial (h : Expansion X b φ z) (hz : z ≠ 0) (hX : ‖X‖ ≤ 1) (hb : 0 < b) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ‖φ.comp (weight X n)‖ ≤ C * n ^ k := by
  have hq := one_lt_pow₀ (Fact.out : p.Prime).one_lt hb.ne'
  have hq' : (1:ℝ) < (p^b:ℕ) := by exact_mod_cast hq
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (‖z‖⁻¹) hq'
  refine ⟨‖φ‖ * ‖z‖⁻¹,k,by positivity,fun n hn => ?_⟩
  have hl : n ≤ p^(b*((Nat.log (p^b) n).succ)) := by
    rw [pow_mul]
    exact (Nat.lt_pow_succ_log_self hq n).le
  refine (h.moment hz hX hl).trans ?_
  rw [pow_succ',← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hk.le _).trans ?_
  rw [pow_right_comm]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.pow_log_le_self (p^b) hn.ne') _

open Filter Topology
lemma Expansion.decay (h : Expansion X b φ z) (hz : z ≠ 0) (hX : ‖X‖ ≤ 1) (hb : 0 < b)
    {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) :
    Tendsto (fun n : ℕ => ‖φ.comp (weight X n)‖ * r^n) atTop (𝓝 0) := by
  obtain ⟨C,k,hC,hb'⟩ := h.polynomial hz hX hb
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k hr hl).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb' n hn) (pow_nonneg hr _)
end Mahler
end GammaProg
end
end

/- EigenDigit -/
section
noncomputable section
namespace GpFruit.Stage
open Finset Equiv GammaDwork GammaProg GammaProg.Mahler Silent.Tate Digits
open scoped Classical
variable {p n d k : ℕ} [Fact p.Prime] {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
variable {e : A ≃ Fin d ⊕ Fin k} {hb : 1 ≤ Fintype.card B} {S : Stage p B}
variable {φ : Sheet p A B 0 →L[ℂ_[p]] ℂ_[p]} {z : ℂ_[p]}

def Direct (e : A ≃ Fin d ⊕ Fin k) (hb : 1 ≤ Fintype.card B)
    (S : Stage p B) (φ : Sheet p A B 0 →L[ℂ_[p]] ℂ_[p]) :=
  (∀ x, project e p B 0 x = 0 → φ x = 0) ∧ (∀ i x, φ (diff A hb S 0 i x) = 0)

lemma of_edges (e : A ≃ Fin d ⊕ Fin k) (hb : 1 ≤ Fintype.card B) (S : Stage p B)
    (φ : Sheet p A B 0 →L[ℂ_[p]] ℂ_[p])
    (hp : ∀ x, project e p B 0 x = 0 → φ x = 0) (he : ∀ i x, φ (diff A hb S 0 i x) = 0) :
    Direct e hb S φ := ⟨hp,he⟩

lemma Direct.trim_fix (h : Direct e hb S φ) (x : Sheet p A B 0) :
    φ (trim p A B 0 x) = φ x :=
  sub_eq_zero.mp ((map_sub φ _ _).symm.trans (h.1 _ (by rw [map_sub,project_trim,sub_self])))

variable [LinearOrder (Option B)] [NeZero n]
variable (hp : 2 ≤ p)

def piece (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B)
    (h : Move S S n 1) (a : Darts (p^n) (∅ : Finset (Option B))) : Maps p A B 0 0 :=
  ink S.scalar 1 ∅ (Grid.digits a.val) •
    Drift.allRows A (Drift.cartier p 1 (p^n) (Grid.digits a.val))
      (selected hp hb h (available (card_empty (α:=Option B))) card_empty a).base

lemma short_piece (hb : 1 ≤ Fintype.card B) (h : Move S S n 1)
    (a : Darts (p^n) (∅ : Finset (Option B))) (i : Option B) :
    Branch (mulVar i) n (piece hp A hb h a) := by
  unfold piece
  refine ⟨?_,Grid.digits a.val i,(a.val i).isLt,fun x => ?_⟩
  · rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_ink (scalar_le S) _ _ _)).trans ?_
    exact Drift.allRows_bound _ _ (norm_base hb _ hp _)
  have he := Drift.allRows_var A (Drift.cartier p 1 (p^n) (Grid.digits a.val))
    (selected hp hb h (available (card_empty (α:=Option B))) card_empty a).base i x
  rw [smul_apply,he,smul_add]
  simp only [digit,add_apply,smul_apply,one_apply_eq_self,Drift.cartier,Perm.one_apply,map_smul]
  module

lemma Direct.expand (h : Direct e hb S φ) (hs : Move S S n 1)
    (he : ∀ x, φ (transfer A hp hb S S n 1 0 ∅ x) = z * φ x) (i : Option B) :
    Expansion (mulVar i) n φ z := by
  refine ⟨_,inferInstance,piece hp A hb hs,fun a => short_piece hp hb hs a i,fun x => ?_⟩
  rw [← he,transfer_eq A hp hb hs card_empty]
  simp only [blend,sum_apply,smul_apply,map_sum,piece,map_smul,
    branch,fanout,ContinuousLinearMap.comp_apply,h.trim_fix]
  exact sum_congr Orbit.agree (fun _ _ => rfl)

lemma Direct.moments (h : Direct e hb S φ) (hs : Move S S n 1)
    (he : ∀ x, φ (transfer A hp hb S S n 1 0 ∅ x) = z * φ x) (hz : z ≠ 0)
    (i : Option B) :
    ∃ (C : ℝ) (l : ℕ), 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      ‖φ.comp (Mahler.weight (mulVar i) m)‖ ≤ C * m ^ l := by
  apply (h.expand hp hs he i).polynomial hz _ (NeZero.pos n)
  exact WeightedC0.norm_mkCLM_le _ _ _ _
end Stage
end GpFruit
end
end

/- Dual -/
section
noncomputable section
open Finset Module GammaDwork
open scoped Classical
namespace GpFruit.Nuclear
variable {p N m : ℕ} [Fact p.Prime] {z : ℂ_[p]} {R : ℝ}

theorem Witness.dual {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ_[p] X]
    {T : Module.End ℂ_[p] X} (h : Witness T z m) (hm : 0 < m)
    (hn : Within (⊤ : Submodule ℂ_[p] X) N) :
    ∃ φ : X →L[ℂ_[p]] ℂ_[p], φ ≠ 0 ∧ ∀ x, φ (T x) = z⁻¹ * φ x := by
  obtain ⟨hf,_⟩ := hn
  let _ : FiniteDimensional ℂ_[p] X :=
    FiniteDimensional.of_injective (LinearMap.id.codRestrict
      (⊤ : Submodule ℂ_[p] X) (fun _ => Submodule.mem_top))
        (fun _ _ he => congrArg Subtype.val he)
  obtain ⟨W,hW,_,hl,hw⟩ := h
  have hg : T.HasGenEigenvalue z⁻¹ (finrank ℂ_[p] X) := by
    change T.genEigenspace z⁻¹ _ ≠ ⊥
    rw [← T.maxGenEigenspace_eq_genEigenspace_finrank]
    intro he
    rw [he] at hl
    rw [eq_bot_iff.mpr hl,finrank_bot] at hw
    omega
  have he : (T - z⁻¹ • 1).ker ≠ ⊥ := by
    rw [← Module.End.eigenspace_def]
    exact Module.End.hasEigenvalue_of_hasGenEigenvalue hg
  have hr : (T - z⁻¹ • 1).range.dualAnnihilator ≠ ⊥ :=
    fun hr => he (LinearMap.ker_eq_bot_iff_range_eq_top.mpr
      (Submodule.dualAnnihilator_eq_bot_iff.mp hr))
  obtain ⟨f,hs,hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
  refine ⟨f.toContinuousLinearMap,fun h => hf (congrArg ContinuousLinearMap.toLinearMap h),fun x => ?_⟩
  have hv := (Submodule.mem_dualAnnihilator _).mp hs _ ⟨x,rfl⟩
  change f (T x - z⁻¹ • x) = 0 at hv
  rw [map_sub,map_smul,sub_eq_zero,smul_eq_mul] at hv
  exact hv

namespace Cube.Data
open Flat Rank.Tate
variable {J : Type} [Fintype J] [LinearOrder J] {X : ℕ → Type} (C : Data p J X)

lemma commute_origin (x : Ball p (X 0)) :
    C.total.endOp 0 (C.baseF x) = C.baseF (C.T 0 ∅ x) := by
  change C.baseK.mkQ (C.fullOp 0 (put (origin J) x)) =
    C.baseK.mkQ (put (origin J) (C.T 0 ∅ x))
  have hh := C.move (origin J) (put (origin J) x)
  rw [origin_eq (facePerm C.π 0 (origin J)),get_put] at hh
  rw [← put_origin (C.fullOp 0 (put (origin J) x)),hh]
  rfl

theorem positive_dual (j : J) (hN : Within (⊤ : Submodule ℂ_[p] C.baseSpace) N)
    (hr : 0 < R) (hl : C.High false R) (hq : C.High true R) (hz : z ≠ 0)
    (ht : 1 < ‖z⁻¹‖ * R) (hm : 0 < C.total.folded.even.dim z - C.total.folded.odd.dim z) :
    ∃ φ : Ball p (X 0) →L[ℂ_[p]] ℂ_[p], φ ≠ 0 ∧
      (∀ x, C.proj 0 x = 0 → φ x = 0) ∧ (∀ i x, φ (C.D 0 i x) = 0) ∧
      ∀ x, φ (C.T 0 ∅ x) = z⁻¹ * φ x := by
  have hc := C.baseK_closed
  have hw : Witness (C.total.endOp 0) z (C.total.folded.localChain z).hdim :=
    C.total.bottom_witness 0 (C.kill_rest j hr hl hq) hz ht
  have hw' : Witness (X:=C.baseSpace) (C.total.endOp 0) z (C.total.folded.localChain z).hdim := hw
  obtain ⟨f,hf,he⟩ := hw'.dual (hm.trans_le (C.total.folded.local_euler hz)) hN
  refine ⟨f.comp C.baseF,?_,?_,?_,?_⟩
  · intro h
    apply hf
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := C.baseF_onto y
    exact DFunLike.congr_fun h x
  · intro x hx
    rw [ContinuousLinearMap.comp_apply,C.baseF_zero _ hx,map_zero]
  · intro i x
    rw [ContinuousLinearMap.comp_apply,C.baseF_edge,map_zero]
  intro x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← C.commute_origin]
  exact he (C.baseF x)
end Data
end Cube
end Nuclear
end GpFruit
end
end

/- LiftPositive -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
open GammaProg.Ranks
variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
variable {D : ℕ} [NeZero D]
variable {r : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} {z : ℂ_[p]}


open GpFruit.Rank.Tate
open GpFruit.Digits (send)
lemma scalar_iterate {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} (C : Data p J X)
    (φ : Ball p (X 0) →L[ℂ_[p]] ℂ_[p])
    (he : ∀ x, φ (C.T 0 ∅ x) = z * φ x) (m : ℕ) (x : Ball p (X 0)) :
    φ (C.iterate 0 ∅ m x) = z ^ m * φ x := by
  induction m with
  | zero => rw [Data.iterate,pow_zero,one_mul];rfl
  | succ m ih =>
    have hh : send (C.π^m) (∅ : Finset J) = ∅ := by simp [send]
    rw [Data.iterate,hh,ContinuousLinearMap.comp_apply,he,ih,pow_succ',mul_assoc]

theorem to_witness (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y)
    (hd : d < t) (hn : t+1 ≤ n) (hD : τ^D = 1)
    (hd₀ : PowerData (signal b n d τ x y) r a c) (hz : z ∈ r) (ha : 0 < a z)
    (hw : Limited p b (n-(t+1)) z) :
    let S := place h.distinct y 0
    ∃ φ : Stage.Sheet p (Positions n d) (Fin t) 0 →L[ℂ_[p]] ℂ_[p],
      φ ≠ 0 ∧ Stage.Direct (Equiv.refl (Positions n d)) ht S φ ∧
      ∀ v, φ (Stage.transfer _ hp ht S S (b*D) 1 0 ∅ v) = z^D * φ v := by
  let C := board n d hp ht h
  let w := z⁻¹ * sign p τ n
  have hm : 0 < C.total.folded.even.dim w - C.total.folded.odd.dim w := by
    rw [((signed h hp ht hd (by omega : d < n)).orders hd₀ hz).1,scale_dim,scale_dim] at ha
    exact ha
  have hl : 1 < ‖w⁻¹‖ * GpFruit.radius p (n-(t+1))^b := by
    unfold w
    rw [norm_inv,norm_mul,norm_inv,sign_norm,mul_one,inv_inv]
    exact hw
  have hb := Stage.ground_bound ht (place h.distinct y 0)
    (r:=n) (d:=d) (Equiv.refl (Positions n d)) (prior_stage h)
    (by simpa) (by simpa) C rfl rfl
  have hall := board_high hp ht h (by omega : d ≤ n) hn
  obtain ⟨φ,hφ,hk,hdiff,he⟩ := C.positive_dual none hb (pow_pos (GpFruit.radius_pos _ _) _)
    (hall false) (hall true) (mul_ne_zero (inv_ne_zero hw.ne) (sign_ne _ _ _)) hl hm
  exact ⟨φ,hφ,Stage.of_edges _ ht _ φ hk hdiff,by
    intro v
    have hi := scalar_iterate C φ he D v
    have hm' := (board_runs (n:=n) (d:=d) hp ht h D).iter 0 ∅ rfl
    change (board n d hp ht (h.power D)).T 0 ∅ = C.iterate 0 ∅ D at hm'
    rw [← hm',inv_pow,show w^D = (z^D)⁻¹ by unfold w; rw [mul_pow,
      sign_split p n hD,mul_one,inv_pow],inv_inv] at hi
    change φ (Stage.transfer _ hp ht (place h.distinct y 0) (place h.distinct y 0)
      (b*D) (rotate (τ^D)) 0 ∅ v) = _ at hi
    rwa [show rotate (τ^D) = 1 by ext i; simp [hD,rotate,permCongr_apply]] at hi⟩

open GpFruit.Silent.Tate

theorem lift_moments (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y)
    (hd : d < t) (hn : t+1 ≤ n) (hD : τ^D = 1)
    (hd₀ : PowerData (signal b n d τ x y) r a c) (hz : z ∈ r) (ha : 0 < a z)
    (hw : Limited p b (n-(t+1)) z) :
    let S := place h.distinct y 0
    ∃ φ : Stage.Sheet p (Positions n d) (Fin t) 0 →L[ℂ_[p]] ℂ_[p],
      φ ≠ 0 ∧ Stage.Direct (Equiv.refl (Positions n d)) ht S φ ∧
      (∀ v, φ (Stage.transfer _ hp ht S S (b*D) 1 0 ∅ v) = z^D * φ v) ∧
      ∀ i : Option (Fin t), ∃ (C : ℝ) (l : ℕ), 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
        ‖φ.comp (Mahler.weight (mulVar i) m)‖ ≤ C * m ^ l := by
  obtain ⟨φ,hφ,hv,he⟩ := to_witness hp ht h hd hn hD hd₀ hz ha hw
  have hs := (place_cycle (h.power D).based).move
  rw [show rotate (τ^D) = 1 by ext i; simp [hD,rotate,permCongr_apply]] at hs
  exact ⟨φ,hφ,hv,he,hv.moments hp hs he (pow_ne_zero D hw.ne)⟩
end Labels
end GammaProg
end
end

end
