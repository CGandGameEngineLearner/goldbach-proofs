import Conjectures.CenterManuscripts.FieldIntegralCurveInfinity.FieldMordellWeil
import Conjectures.CenterManuscripts.FieldIntegralDecision
import Conjectures.CenterManuscripts.FieldFiniteEnumeration
noncomputable section
namespace FICI_RankPlane

-- Halve the valuations of a principal ideal outside a finite set.
section
open scoped nonZeroDivisors NNReal ENNReal
open NumberField FractionalIdeal IsDedekindDomain
variable {L:Type} [Field L] [NumberField L]

abbrev Frac (L:Type) [Field L] [NumberField L]:=FractionalIdeal (𝓞 L)⁰ L

lemma integral_of_exponents (I:Frac L) (hi:I≠0)
  (h:∀ v:HeightOneSpectrum (𝓞 L), 0≤count L v I):I≤1 := by
 classical
 conv_lhs=>rw [← finprod_heightOneSpectrum_factorization' L hi]
 have mul (a b:Frac L) (ha:a≤1) (hb:b≤1):a*b≤1 := by
  simpa using (mul_le_mul_right hb a).trans (by simpa using ha:a*1≤1)
 refine finprod_induction (fun j:Frac L=>j≤1) le_rfl mul fun v=>?_
 rw [← Int.toNat_of_nonneg (h v), zpow_natCast]
 induction (count L v I).toNat with
 | zero=>simp
 | succ n ih=>rw [pow_succ]; exact mul _ _ ih coeIdeal_le_one

lemma norm_at_least_one (I:Frac L) (hi:I≠0) (h:I≤1):
  1≤absNorm I := by
 obtain ⟨J,rfl⟩:=le_one_iff_exists_coeIdeal.mp h
 rw [coeIdeal_absNorm]
 have hJ:Ideal.absNorm J≠0:=
  mt Ideal.absNorm_eq_zero_iff.mp (fun hj=>hi (by simp [hj]))
 exact_mod_cast Nat.one_le_iff_ne_zero.mpr hJ

def EvenAway (u:Lˣ) (N:ℕ):Prop:=
 ∀ v:HeightOneSpectrum (𝓞 L), count L v (spanSingleton (𝓞 L)⁰ (N:L))=0→
  (2:ℤ) ∣ count L v (spanSingleton (𝓞 L)⁰ (u:L))

lemma half_ideal (u:Lˣ) (N:ℕ) (hN:0 < N) (hu:EvenAway u N):
  ∃ I:(Frac L)ˣ, spanSingleton (𝓞 L)⁰ (u:L)*I.val^2≤1∧
   |Algebra.norm ℚ (u:L)| *absNorm I.val^2≤(N:ℚ)^Module.finrank ℚ L := by
 classical
 let U:=toPrincipalIdeal (𝓞 L) L u
 let I:=(nthRootFun (𝓞 L) L 2 U)⁻¹
 let J:Frac L:=U.val*I.val^2
 let B:=spanSingleton (𝓞 L)⁰ (N:L)
 have hb:B≠0:=spanSingleton_ne_zero_iff.mpr (by exact_mod_cast hN.ne')
 have hj:J≠0:=mul_ne_zero U.ne_zero (pow_ne_zero _ I.ne_zero)
 have hcount (v:HeightOneSpectrum (𝓞 L)):
   count L v J=count L v U.val - 2*(count L v U.val / 2) := by
  rw [show J=U.val*(I.val*I.val) by rw [← sq],
   count_mul L v U.ne_zero (mul_ne_zero I.ne_zero I.ne_zero),
   count_mul L v I.ne_zero I.ne_zero]
  simp only [I,Units.val_inv_eq_inv_val,count_inv,count_nthRootFun,Nat.cast_ofNat]
  ring
 have hB:B≤1 := by
  have e:B=((Ideal.span {(N:𝓞 L)}):Frac L) := by
   rw [coeIdeal_span_singleton, map_natCast]
  exact e.le.trans coeIdeal_le_one
 have hdiff:B*J⁻¹≤1 := by
  apply integral_of_exponents _ (mul_ne_zero hb (inv_ne_zero hj))
  intro v
  rw [count_mul L v hb (inv_ne_zero hj), count_inv, hcount]
  have h0:0≤count L v B := by
   have e:B=((Ideal.span {(N:𝓞 L)}):Frac L) := by
    rw [coeIdeal_span_singleton, map_natCast]
   rw [e]
   exact count_coeIdeal_nonneg _ _ _
  by_cases h:count L v B=0
  ·have he:(2:ℤ) ∣ count L v U.val := by
    rw [show U.val=spanSingleton (𝓞 L)⁰ (u:L) from coe_toPrincipalIdeal _]
    exact hu v h
   omega
  ·omega
 refine ⟨I,?_,?_⟩
 ·change J≤1
  exact integral_of_exponents J hj fun v=>by rw [hcount]; omega
 ·have h:=norm_at_least_one _ (mul_ne_zero hb (inv_ne_zero hj)) hdiff
  rw [map_mul, map_inv₀, ← div_eq_mul_inv] at h
  have hp:0 < absNorm J:=
   lt_of_le_of_ne (absNorm_nonneg J) (Ne.symm (mt absNorm_eq_zero_iff.mp hj))
  have hh:=(one_le_div hp).mp h
  dsimp only [J,B,U] at hh
  rw [map_mul, map_pow, coe_toPrincipalIdeal, absNorm_span_singleton,
   absNorm_span_singleton, Algebra.norm_natCast, abs_of_nonneg (by positivity:0≤(N:ℚ)^Module.finrank ℚ L)] at hh
  exact hh
end

-- Use radii inversely proportional to the square roots of the local sizes.
section
open scoped nonZeroDivisors NNReal ENNReal
open NumberField FractionalIdeal InfinitePlace mixedEmbedding MeasureTheory
variable {L:Type} [Field L] [NumberField L]

lemma weighted_product (u:Lˣ) (B:ℝ) (f:InfinitePlace L→ℝ≥0)
  (hf:∀ w, (f w:ℝ)=B / Real.sqrt (w u)):
  (∏ w, (f w:ℝ)^mult w)^2*|(Algebra.norm ℚ (u:L):ℝ)|=
   (B^Module.finrank ℚ L)^2 := by
 classical
 rw [← Rat.cast_abs, ← prod_eq_abs_norm, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
  ← sum_mult_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow]
 refine Finset.prod_congr rfl fun w _=>?_
 have hw:0 < w u:=pos_iff.mpr u.ne_zero
 rw [hf, pow_right_comm, pow_right_comm B, ← mul_pow, div_pow,
  Real.sq_sqrt hw.le, div_mul_cancel₀ _ hw.ne']
set_option maxHeartbeats 2500000 in

lemma weighted_point (u:Lˣ) (I:(Frac L)ˣ) (B:ℝ) (hb:0 < B)
  (h:(absNorm I.val:ℝ)^2*|(Algebra.norm ℚ (u:L):ℝ)| *
   |(discr L:ℝ)| *((2:ℝ)^Module.finrank ℚ L)^2 <
   (B^Module.finrank ℚ L)^2):
  ∃ z∈I.val, z≠0∧∀ w:InfinitePlace L, w ((u:L)*z^2) < B^2 := by
 classical
 have hw (w:InfinitePlace L):0 < w u:=pos_iff.mpr u.ne_zero
 let f:InfinitePlace L→ℝ≥0:=fun w=>⟨B / Real.sqrt (w u),
  (div_pos hb (Real.sqrt_pos.mpr (hw w))).le⟩
 have hf (w:InfinitePlace L):(f w:ℝ)=B / Real.sqrt (w u):=rfl
 have hI:0≤(absNorm I.val:ℝ):=Rat.cast_nonneg.mpr (absNorm_nonneg _)
 have hprod:(absNorm I.val:ℝ)*Real.sqrt |(discr L:ℝ)| *
   2^Module.finrank ℚ L < ∏ w, (f w:ℝ)^mult w := by
  by_contra! hle
  have hs:=mul_le_mul_of_nonneg_right
   (pow_le_pow_left₀ (by positivity) hle 2) (abs_nonneg (Algebra.norm ℚ (u:L):ℝ))
  rw [weighted_product u B f hf, mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _)] at hs
  exact (not_lt.mpr (hs.trans_eq (by ring))) h
 have hvol:minkowskiBound L I < volume (convexBodyLT L f) := by
  apply lt_of_not_ge
  intro hle
  have hreal:=ENNReal.toReal_mono (minkowskiBound_lt_top L I).ne hle
  rw [convexBodyLT_volume, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
   mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
   ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs,
   ENNReal.toReal_ofReal hI] at hreal
  have hc:1≤(convexBodyLTFactor L:ℝ) := by
   exact_mod_cast one_le_convexBodyLTFactor L
  have hc':(2:ℝ)⁻¹^nrComplexPlaces L≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  simp only [NNReal.coe_prod, NNReal.coe_pow] at hreal
  apply hprod.not_ge
  calc
   _≤_:=(le_mul_of_one_le_left (by positivity) hc).trans hreal
   _≤(absNorm I.val:ℝ)*Real.sqrt |(discr L:ℝ)| *2^Module.finrank ℚ L:=
    mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.sqrt_nonneg _) hc') hI)
     (by positivity)
 obtain ⟨z,hz,hn,hlt⟩:=exists_ne_zero_mem_ideal_lt L I hvol
 refine ⟨z,hz,hn,fun w=>?_⟩
 have hh:=hlt w
 rw [hf, lt_div_iff₀ (Real.sqrt_pos.mpr (hw w))] at hh
 have hp:=pow_lt_pow_left₀ hh (mul_nonneg (apply_nonneg w z) (Real.sqrt_nonneg _)) (by decide:2≠0)
 rw [mul_pow, Real.sq_sqrt (hw w).le, mul_comm] at hp
 rwa [map_mul, map_pow]

def radius (D N:ℕ):=4*(D+1)*(N+1)

lemma bounded_label (u:Lˣ) (N D:ℕ) (hn:0 < N) (hd:|discr L|≤(D:ℤ))
  (hu:EvenAway u N):
  ∃ z:L, z≠0∧IsIntegral ℤ ((u:L)*z^2)∧
   ∀ w:InfinitePlace L, w ((u:L)*z^2) < (radius D N:ℝ)^2 := by
 obtain ⟨I,hi,hm⟩:=half_ideal u N hn hu
 have hp:0 < Module.finrank ℚ L:=Module.finrank_pos
 let n:=Module.finrank ℚ L
 have he:(absNorm I.val:ℝ)^2*|(Algebra.norm ℚ (u:L):ℝ)|≤(N:ℝ)^n := by
  rw [mul_comm, ← Rat.cast_abs]
  exact_mod_cast hm
 have hd':|(discr L:ℝ)|≤(D:ℝ) := by exact_mod_cast hd
 have hs:(N:ℝ)^n*D*(2^n:ℝ)^2 < ((radius D N:ℝ)^n)^2 := by
  have hD:(D:ℝ)≤(D+1:ℝ)^n:=
   (show (D:ℝ)≤D+1 by linarith).trans (le_self_pow₀ (by simp) hp.ne')
  calc
   _≤(N:ℝ)^n*(D+1:ℝ)^n*(2^n:ℝ)^2 := by gcongr
   _=(N*(D+1)*(2:ℝ)^2)^n := by rw [mul_pow, mul_pow, pow_right_comm (2:ℝ)]
   _ < ((radius D N:ℝ)^2)^n := by
    apply pow_lt_pow_left₀ _ (by positivity) hp.ne'
    unfold radius
    push_cast
    nlinarith [show 0≤(N:ℝ)^2*D^2 by positivity, show 0≤(N:ℝ)^2*D by positivity,
     show 0≤(N:ℝ)*D^2 by positivity, show 0≤(N:ℝ)*D by positivity]
   _=_:=pow_right_comm _ _ _
 obtain ⟨z,hz,h0,hz'⟩:=weighted_point u I (radius D N) (by unfold radius; positivity)
  ((mul_le_mul_of_nonneg_right (mul_le_mul he hd' (abs_nonneg _) (by positivity))
   (by positivity)).trans_lt hs)
 refine ⟨z,h0,?_,hz'⟩
 have hmem:(u:L)*z^2∈(1:Frac L) := by
  apply hi
  rw [sq,sq]
  exact mul_mem_mul (mem_spanSingleton_self _ _) (mul_mem_mul hz hz)
 obtain ⟨a,ha⟩:=(mem_one_iff (𝓞 L)⁰).mp hmem
 rw [← ha]
 exact a.isIntegral_coe
end

-- Translate the cubic to a root and compare valuations of its three terms.
section
open scoped nonZeroDivisors
open NumberField IsDedekindDomain FractionalIdeal
variable {L:Type} [Field L] [NumberField L]

def Good (a b:L) (N:ℕ):=
 0 < N∧b≠0∧IsIntegral ℤ ((N:L)*a)∧
  IsIntegral ℤ ((N:L)*b)∧IsIntegral ℤ ((N:L)*b⁻¹)

lemma even_translated {a b:L} {N:ℕ} (h:Good a b N)
  (u:Lˣ) {y:L} (hy:y≠0)
  (he:y^2=(u:L)*((u:L)^2+a*u+b)):
  EvenAway u N := by
 classical
 obtain ⟨hN,hb,hai,hbi,hci⟩:=h
 intro w hw
 let v:=w.valuation L
 have hv:v (N:L)=1 := by
  rw [show v=w.valuation L by rfl,valuation_eq_exp_neg_count w
   (by exact_mod_cast hN.ne':(N:L)≠0), hw, neg_zero, WithZero.exp_zero]
 have intle (x:L) (hi:IsIntegral ℤ ((N:L)*x)):v x≤1 := by
  have ht:v ((N:L)*x)≤1:=w.valuation_le_one (⟨(N:L)*x,hi⟩:𝓞 L)
  rwa [map_mul,hv,one_mul] at ht
 have ha:=intle a hai
 have hB:v b=1 := by
  refine le_antisymm (intle b hbi) ?_
  have ht:=mul_le_mul_right (intle b⁻¹ hci) (v b)
  rwa [← map_mul, mul_inv_cancel₀ hb, map_one, mul_one] at ht
 have cert (z:Lˣ) (hz:v (u:L)=v (z:L)^2):
   (2:ℤ) ∣ count L w (spanSingleton (𝓞 L)⁰ (u:L)) := by
  have hdiv:=w.dvd_toAdd_valuationOfNeZero (u:=u) (z:=z) (n:=2) hz
  simpa only [toAdd_valuationOfNeZero, dvd_neg, Nat.cast_ofNat] using hdiv
 rcases lt_trichotomy (v (u:L)) 1 with hl | heq | hg
 ·have hs:v ((u:L)^2+a*u) < v b := by
   apply lt_of_le_of_lt (v.map_add _ _)
   rw [map_pow,map_mul,hB]
   exact max_lt (pow_lt_one₀ (by exact bot_le) hl (by decide))
    ((mul_le_of_le_one_left (by exact bot_le) ha).trans_lt hl)
  apply cert (Units.mk0 y hy)
  rw [Units.val_mk0,← map_pow,he,map_mul,v.map_add_eq_of_lt_right hs,hB,mul_one]
 ·exact cert 1 (by rw [heq,Units.val_one,map_one,one_pow])
 ·have hqa:v (a*u) < v ((u:L)^2) := by
   rw [map_mul,map_pow,sq]
   exact mul_lt_mul_of_pos_right (ha.trans_lt hg) (zero_lt_one.trans hg)
  have hqb:v b < v ((u:L)^2+a*u) := by
   rw [hB,v.map_add_eq_of_lt_left hqa,map_pow]
   exact one_lt_pow₀ hg (by decide)
  apply cert (Units.mk0 (y / u) (div_ne_zero hy u.ne_zero))
  rw [Units.val_mk0,map_div₀,div_pow,← map_pow,he,map_mul,v.map_add_eq_of_lt_left hqb,
   v.map_add_eq_of_lt_left hqa,map_pow,mul_div_cancel_right₀ _ (pow_ne_zero 2
    (zero_lt_one.trans hg).ne')]
end

-- Bound the discP and the coefficients of a small representative.
section
open NumberField Polynomial
variable {L:Type} [Field L] [NumberField L]

lemma clear (s:Finset L):
  ∃ n:ℕ, 0 < n∧∀ x∈s, IsIntegral ℤ ((n:L)*x) := by
 obtain ⟨m,hm,h⟩:=exists_integral_multiples ℤ ℚ s
 refine ⟨m.natAbs,Int.natAbs_pos.mpr hm,fun x hx=>?_⟩
 have e:=h x hx
 rw [zsmul_eq_mul] at e
 rw [← Int.cast_natCast,Int.natCast_natAbs]
 rcases abs_choice m with h' | h'
 ·rwa [h']
 ·rw [h',Int.cast_neg,neg_mul]
  exact e.neg

lemma good_exists (a b:L) (hb:b≠0):∃ n, Good a b n := by
 classical
 obtain ⟨n,hn,h⟩:=clear ({a,b,b⁻¹}:Finset L)
 exact ⟨n,hn,hb,h _ (by simp),h _ (by simp),h _ (by simp)⟩

def weight (pb:PowerBasis ℚ L):=aeval pb.gen (minpoly ℚ pb.gen).derivative

lemma disc_bound (pb:PowerBasis ℚ L) (ht:IsIntegral ℤ pb.gen)
  (hw:IsIntegral ℤ (weight pb)) (m:ℕ) (hm:0 < m)
  (hc:IsIntegral ℤ ((m:L) / weight pb)):
  |discr L|≤(↑(m^Module.finrank ℚ L):ℤ) := by
 have e:=Algebra.discr_powerBasis_eq_norm ℚ pb
 have hd:IsIntegral ℤ (Algebra.discr ℚ pb.basis) := by
  rw [e]
  exact ((isIntegral_one.neg).pow _).mul (Algebra.isIntegral_norm ℚ hw)
 obtain ⟨d,hd⟩:=IsIntegrallyClosed.isIntegral_iff.mp hd
 rw [eq_intCast] at hd
 obtain ⟨q,hq⟩:=NumberField.exists_eq_discr_mul_sq pb ht hd.symm
 have hw0:weight pb≠0 := by
  intro hz
  have h0:=Algebra.discr_not_zero_of_basis ℚ pb.basis
  rw [e,show aeval pb.gen (minpoly ℚ pb.gen).derivative=weight pb by rfl,hz,
   Algebra.norm_zero,mul_zero] at h0
  exact h0 rfl
 obtain ⟨z,hz⟩:=IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hc)
 rw [eq_intCast] at hz
 have he:|(d:ℚ)*z|=(m:ℚ)^Module.finrank ℚ L := by
  rw [hd,e,hz,mul_assoc,← map_mul,show aeval pb.gen (minpoly ℚ pb.gen).derivative=
   weight pb by rfl,mul_div_cancel₀ _ hw0,Algebra.norm_natCast,abs_mul,abs_pow,
   abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity)]
 have he':|d*z|=(↑(m^Module.finrank ℚ L):ℤ) := by exact_mod_cast he
 rw [← he',hq,mul_assoc,abs_mul]
 have hn:q^2*z≠0 := by
  intro h
  rw [hq,mul_assoc,h,mul_zero,abs_zero] at he'
  exact (by positivity:(0:ℤ) < ↑(m^Module.finrank ℚ L)).ne he'
 exact le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hn)

def sizeBound (D N n:ℕ):=max (radius D N^2) 1^n*n.choose (n / 2)

def SmallRoot (D N:ℕ) (x:L):Prop:=
 ∃ p:Polynomial ℤ, p.Monic∧p.natDegree≤Module.finrank ℚ L∧
  (∀ i, |p.coeff i|≤(sizeBound D N (Module.finrank ℚ L):ℤ))∧aeval x p=0

lemma small_root (x:L) (D N:ℕ) (hi:IsIntegral ℤ x)
  (hh:∀ w:InfinitePlace L, w x < (radius D N:ℝ)^2):SmallRoot D N x := by
 have hp:=minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
 refine ⟨minpoly ℤ x,minpoly.monic hi,?_,fun i=>?_,minpoly.aeval ℤ x⟩
 ·rw [← (minpoly.monic hi).natDegree_map (algebraMap ℤ ℚ),← hp]
  exact minpoly.natDegree_le x
 ·have he (σ:L→+*ℂ):‖σ x‖≤(radius D N:ℝ)^2:=(hh (InfinitePlace.mk σ)).le
  have h:=Embeddings.coeff_bdd_of_norm_le he i
  rw [hp,coeff_map,eq_intCast,Int.norm_cast_rat,Int.norm_eq_abs,← Int.cast_abs] at h
  unfold sizeBound
  exact_mod_cast h

lemma component_cover {a b:L} {N D:ℕ} (hg:Good a b N)
  (hd:|discr L|≤(D:ℤ)) (u:Lˣ) {y:L} (hy:y≠0)
  (he:y^2=(u:L)*((u:L)^2+a*u+b)):
  ∃ z:Lˣ, SmallRoot D N ((u:L)*(z:L)^2) := by
 obtain ⟨z,hz,hi,hh⟩:=bounded_label u N D hg.1 hd (even_translated hg u hy he)
 exact ⟨Units.mk0 z hz,small_root _ D N hi hh⟩
end

-- An isotropic vector gives a hyperbolic pair and a one parameter chart.
section
variable {K V:Type} [Field K] [CharZero K] [CommRing V] [Algebra K V]
 [FiniteDimensional K V]

def Frame (q:V→ₗ[K] K) (p b c:V):Prop:=
 q (p*p)=0∧q (b*b)=0∧q (p*b)=1∧
  q (p*c)=0∧q (b*c)=0∧c≠0

def combine (p b c:V) (a:K×K×K):=a.1•p+a.2.1•b+a.2.2•c
variable {q:V→ₗ[K] K} {p b c:V}
omit [FiniteDimensional K V] [CharZero K] in

lemma pair_combine (q:V→ₗ[K] K) (p b c x:V) (a:K×K×K):
  q (x*combine p b c a)=a.1*q (x*p)+a.2.1*q (x*b)+a.2.2*q (x*c) := by
 simp [combine, mul_add]
omit [CharZero K] in

lemma spans (dim:Module.finrank K V=3) (h:Frame q p b c) (x:V):
  ∃ a:K×K×K, combine p b c a=x := by
 let f:K×K×K→ₗ[K] V:=
  {toFun:=combine p b c
   map_add' := by intro a d; simp [combine, add_smul]; abel
   map_smul' := by intro t a; simp [combine, smul_add, smul_smul] }
 have inj:Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  rintro ⟨r,s,t⟩ he
  change combine p b c (r,s,t)=0 at he
  obtain ⟨hpp,hbb,hpb,hpc,hbc,hc⟩:=h
  have hs:=pair_combine q p b c p (r,s,t)
  have hr:=pair_combine q p b c b (r,s,t)
  simp only [he,mul_zero,map_zero,hpp,hpb,hpc,mul_one,add_zero,zero_add] at hs
  simp only [he,mul_zero,map_zero,hbb,mul_comm b p,hpb,hbc,mul_one,add_zero] at hr
  subst s
  subst r
  have ht:t=0 := by simpa [combine,hc] using he
  subst t
  rfl
 exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
  (show Module.finrank K (K×K×K)=Module.finrank K V by
   simp [Module.finrank_prod, dim])).mp inj x

def Perfect (q:V→ₗ[K] K):=∀ x:V, x≠0→∃ y, q (x*y)≠0

lemma frame_exists (dim:Module.finrank K V=3) (hq:Perfect q)
  (hp:p≠0) (hz:q (p*p)=0):∃ b c, Frame q p b c := by
 obtain ⟨y,hy⟩:=hq p hp
 let d:=(q (p*y))⁻¹•y
 have hd:q (p*d)=1 := by simp [d,hy]
 let b:=d - (q (d*d)/2)•p
 have hpb:q (p*b)=1 := by simp [b,mul_sub,hz,hd]
 have hbb:q (b*b)=0 := by
  simp only [b,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,map_sub,map_smul,
   mul_comm d p,hd,hz,smul_eq_mul]
  ring
 let f:=(q.comp (LinearMap.mul K V p)).prod (q.comp (LinearMap.mul K V b))
 have hk:LinearMap.ker f≠⊥:=
  LinearMap.ker_ne_bot_of_finrank_lt (by simp [dim,Module.finrank_prod])
 obtain ⟨c,hc,hne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hk
 have he:(q (p*c),q (b*c))=(0,0):=LinearMap.mem_ker.mp hc
 exact ⟨b,c,hz,hbb,hpb,(Prod.mk.inj he).1,(Prod.mk.inj he).2,hne⟩
omit [CharZero K] in

lemma anisotropic_tail (dim:Module.finrank K V=3) (hq:Perfect q)
  (h:Frame q p b c):q (c*c)≠0 := by
 obtain ⟨y,hy⟩:=hq c h.2.2.2.2.2
 obtain ⟨a,rfl⟩:=spans dim h y
 intro hc
 exact hy (by rw [pair_combine,mul_comm c p,mul_comm c b,h.2.2.2.1,h.2.2.2.2.1,hc]; ring)
omit [FiniteDimensional K V] [CharZero K] in

lemma conic_equation (h:Frame q p b c) (r s t:K):
  q (combine p b c (r,s,t)*combine p b c (r,s,t))=2*r*s+q (c*c)*t^2 := by
 obtain ⟨hpp,hbb,hpb,hpc,hbc,_⟩:=h
 simp only [combine,add_mul,smul_mul_assoc,map_add,map_smul,mul_add,mul_smul_comm,
  smul_eq_mul,mul_comm b p,mul_comm c p,mul_comm c b,hpp,hbb,hpb,hpc,hbc]
 ring

def pencil (q:V→ₗ[K] K) (p b c:V) (u:K):=
 combine p b c (-(q (c*c)*u^2)/2, 1, u)

lemma on_chart (dim:Module.finrank K V=3) (hq:Perfect q)
  (h:Frame q p b c) (x:V) (hx:x≠0):
  q (x*x)=0↔∃ s:K, s≠0∧(x=s•p∨∃ u, x=s•pencil q p b c u) := by
 constructor
 ·intro he
  obtain ⟨⟨r,s,t⟩,rfl⟩:=spans dim h x
  rw [conic_equation h] at he
  by_cases hs:s=0
  ·subst s
   have ht:t=0 := by simpa [anisotropic_tail dim hq h] using he
   subst t
   exact ⟨r,fun hr=>hx (by simp [combine,hr]),Or.inl (by simp [combine])⟩
  ·refine ⟨s,hs,Or.inr ⟨t/s,?_⟩⟩
   have hr:s*(-(q (c*c)*(t/s)^2)/2)=r := by
    field_simp
    linear_combination -he
   simp only [pencil,combine,smul_add,smul_smul,hr,mul_one,mul_div_cancel₀ _ hs]
 ·rintro ⟨s,_,rfl | ⟨u,rfl⟩⟩
  ·simp [h.1]
  ·rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,pencil,conic_equation h]
   simp only [smul_eq_mul]
   ring
end

-- Count the range of descent and separate the excV classes.
section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
variable {K:Type} [Field K] [DecidableEq K] (W:Affine K)
 [W.IsElliptic] [W.IsCharNeTwoNF]

abbrev Two:=(nsmulAddMonoidHom (α:=W.Point) 2).ker

def rootPoint:Option {x:K // W.f.eval x=0}→W.Point
 | none=>0
 | some x=>.some x.val 0 (nonsingular_of_eval_f_eq_zero x.property)

lemma rootPoint_mem (r:Option {x:K // W.f.eval x=0}):
  rootPoint W r∈Two W := by
 rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_smul]
 cases r with
 | none=>simp [rootPoint]
 | some x=>
  apply Point.add_self_of_Y_eq
  simp

lemma rootPoint_bij:Function.Bijective
  (fun r=>(⟨rootPoint W r, rootPoint_mem W r⟩:Two W)) := by
 constructor
 ·intro r s h
  have hs:rootPoint W r=rootPoint W s:=congrArg Subtype.val h
  cases r<;>cases s
  ·rfl
  ·exact (Point.some_ne_zero _ hs.symm).elim
  ·exact (Point.some_ne_zero _ hs).elim
  ·exact congrArg some (Subtype.ext (Point.some.inj hs).1)
 ·rintro ⟨P,hP⟩
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_smul] at hP
  cases P with
  | zero=>exact ⟨none, rfl⟩
  | some x y h=>
   have he:=eq_neg_of_add_eq_zero_left hP
   rw [Point.neg_some, Point.some.injEq, negY_of_isCharNeTwoNF] at he
   have hy:y=0 := by
    apply (mul_eq_zero.mp (show 2*y=0 by rw [two_mul, ← sub_neg_eq_add,
     ← he.2, sub_self])).resolve_left
    exact W.two_ne_zero
   subst y
   have hx:=(W.equation_iff_eval_f_eq_sq x 0).mp h.1
   rw [zero_pow (by decide:2≠0)] at hx
   exact ⟨some ⟨x,hx⟩,rfl⟩

lemma two_count:Nat.card (Two W)=Nat.card {x:K // W.f.eval x=0}+1 := by
 classical
 have hf:Set.Finite {x:K | W.f.eval x=0}:=
  (W.f.roots.toFinset.finite_toSet.subset fun x hx=>
   Multiset.mem_toFinset.mpr ((Polynomial.mem_roots W.f_ne_zero).mpr hx))
 let:Finite {x:K // W.f.eval x=0}:=hf.to_subtype
 rw [← Nat.card_congr (Equiv.ofBijective _ (rootPoint_bij W))]
 let _:=Fintype.ofFinite {x:K // W.f.eval x=0}
 simp only [Nat.card_eq_fintype_card, Fintype.card_option]

lemma count [NumberField K]:
  Nat.card (μ (W:=W)).range=2^Module.finrank ℤ W.Point*
   (Nat.card {x:K // W.f.eval x=0}+1) := by
 have:IsAddFG W.Point:=fg_point_of_numberField
 rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange (μ (W:=W))).toEquiv,
  ker_μ_eq, ← two_count W]
 change ((nsmulAddMonoidHom (α:=W.Point) 2).range.toSubgroup).index=_
 rw [AddSubgroup.index_toSubgroup,
  AddSubgroup.index_range_nsmul_of_fg W.Point (by decide:2≠0)]
omit [W.IsElliptic] [W.IsCharNeTwoNF] [DecidableEq K] in

lemma norm_linear (x:K):
  Algebra.norm K (AdjoinRoot.mk W.f (C x - X))=W.f.eval x := by
 have h:(C x - X).natDegree=1 := by compute_degree!
 rw [AdjoinRoot.norm_mk_eq_resultant W.monic_f, h, resultant_C_sub_X _ _ _ le_rfl]
omit [W.IsElliptic] [W.IsCharNeTwoNF] [DecidableEq K] in

lemma label_eq (d e:W.Aˣ):
  (QuotientGroup.mk d:W.M)=QuotientGroup.mk e↔
   ∃ v:W.A, (d:W.A)*v^2=(e:W.A) := by
 rw [QuotientGroup.eq]
 constructor
 ·rintro ⟨v,hv⟩
  change v^2=d⁻¹*e at hv
  have h:=congrArg Units.val (show d*v^2=e by rw [hv, mul_inv_cancel_left])
  exact ⟨v,by simpa using h⟩
 ·rintro ⟨v,hv⟩
  have hu:IsUnit v := by
   have h:IsUnit ((d:W.A)*(v*v)) := by rw [← sq,hv]; exact e.isUnit
   exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp h).2).1
  refine ⟨hu.unit, ?_⟩
  change hu.unit^2=d⁻¹*e
  apply (eq_inv_mul_iff_mul_eq).mpr
  exact Units.ext (by simpa using hv)

def Ordinary (d:W.Aˣ):Prop:=
 (∃ t:K, Algebra.norm K (d:W.A)=t^2)∧
  ∃ (x:K) (v:W.A), W.f.eval x≠0∧
   (d:W.A)*v^2=AdjoinRoot.mk W.f (C x - X)

lemma ordinary_iff (d:W.Aˣ):
  Ordinary W d↔∃ x y:K, W.Equation x y∧W.f.eval x≠0∧
   (QuotientGroup.mk d:W.M)=W.μX x := by
 constructor
 ·rintro ⟨⟨t,ht⟩,x,v,hx,he⟩
  refine ⟨x,t*Algebra.norm K v,?_,hx,?_⟩
  ·rw [W.equation_iff_eval_f_eq_sq, ← norm_linear W, ← he, map_mul, map_pow, ht, mul_pow]
  ·rw [μX_of_eval_f_ne_zero hx]
   exact (label_eq W d _).mpr ⟨v,he⟩
 ·rintro ⟨x,y,he,hx,hl⟩
  rw [μX_of_eval_f_ne_zero hx] at hl
  obtain ⟨v,hv⟩:=(label_eq W d _).mp hl
  change (d:W.A)*v^2=AdjoinRoot.mk W.f (C x - X) at hv
  refine ⟨⟨y / Algebra.norm K v,?_⟩,x,v,hx,hv⟩
  have hn:=norm_linear W x
  rw [← hv, map_mul, map_pow] at hn
  have nz:Algebra.norm K v≠0:=fun h=>hx (by rw [← hn,h]; ring)
  rw [div_pow, eq_div_iff (pow_ne_zero 2 nz), hn]
  exact (W.equation_iff_eval_f_eq_sq x y).mp he

lemma accepted (d:W.Aˣ):
  (QuotientGroup.mk d:W.M)∈(μ (W:=W)).range↔
   (QuotientGroup.mk d:W.M)=1∨
   (∃ r, W.f.eval r=0∧(QuotientGroup.mk d:W.M)=W.μX r)∨Ordinary W d := by
 rw [ordinary_iff]
 constructor
 ·rintro ⟨P,hP⟩
  obtain ⟨P,rfl⟩:=Multiplicative.ofAdd.surjective P
  rw [μ_apply] at hP
  cases P with
  | zero=>exact Or.inl hP.symm
  | some x y h=>
   by_cases hx:W.f.eval x=0
   ·exact Or.inr (Or.inl ⟨x,hx,hP.symm⟩)
   ·exact Or.inr (Or.inr ⟨x,y,h.1,hx,hP.symm⟩)
 ·rintro (h | ⟨r,hr,h⟩ | ⟨x,y,he,_,h⟩)
  ·rw [h]; exact one_mem _
  ·exact ⟨.ofAdd (.some r 0 (nonsingular_of_eval_f_eq_zero hr)),h.symm⟩
  ·exact ⟨.ofAdd (.some x y ((equation_iff_nonsingular_of_Δ_ne_zero
    W.isUnit_Δ.ne_zero).mp he)),h.symm⟩
end

-- The reciprocal equation excludes both a zero scale and a singular fibre.
section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
variable {K:Type} [Field K] (W:Affine K)

abbrev theta:=AdjoinRoot.root W.f

def bm:K×K×K→ₗ[K] W.A where
 toFun v:=combine (1:W.A) (theta W) (theta W^2) v
 map_add' := by intro v w; simp [combine, add_smul]; abel
 map_smul' := by intro r v; simp [combine, smul_add, smul_smul]

lemma basisMap_onto:Function.Surjective (bm W) := by
 intro x
 obtain ⟨r,s,t,h⟩:=W.exists_mk_eq x
 refine ⟨(t,s,r),?_⟩
 rw [h]
 simp only [bm,LinearMap.coe_mk,AddHom.coe_mk,combine,Algebra.smul_def,
  map_add,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,theta,mul_one]
 ac_rfl

def coords:W.A ≃ₗ[K] K×K×K := by
 have:FiniteDimensional K W.A:=Module.Finite.of_basis (AdjoinRoot.powerBasis W.f_ne_zero).basis
 exact (LinearEquiv.ofBijective (bm W)
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
   (by simp [W.finrank_A,Module.finrank_prod])).mpr (basisMap_onto W), basisMap_onto W⟩).symm
@[simp] lemma coords_basis (r s t:K):
  coords W (r•(1:W.A)+s•theta W+t•(theta W^2))=(r,s,t):=
 (coords W).apply_symm_apply (r,s,t)

lemma coords_sub (x:K):coords W (AdjoinRoot.mk W.f (C x - X))=(x,-1,0) := by
 rw [← coords_basis W x (-1) 0]
 simp [Algebra.smul_def,theta,sub_eq_add_neg]

def high (d:W.Aˣ):W.A→ₗ[K] K:=
 (LinearMap.snd K K K).comp ((LinearMap.snd K K (K×K)).comp
  ((coords W).toLinearMap.comp (LinearMap.mul K W.A (d:W.A))))

lemma high_apply (d:W.Aˣ) (x:W.A):
  high W d x=(coords W (d*x)).2.2:=rfl

lemma high_perfect (d:W.Aˣ):Perfect (high W d) := by
 intro x hx
 by_contra! bad
 have hz (y:W.A):(coords W (((d:W.A)*x)*y)).2.2=0 := by
  rw [mul_assoc]
  exact bad y
 obtain ⟨⟨r,s,t⟩,he⟩:=basisMap_onto W (d*x)
 change r•(1:W.A)+s•theta W+t•(theta W^2)=_ at he
 have h:=hz 1
 rw [mul_one, ← he, coords_basis] at h
 change t=0 at h
 subst t
 have hs:=hz (theta W)
 rw [← he,zero_smul,add_zero,add_mul,smul_mul_assoc,one_mul,smul_mul_assoc,← sq] at hs
 have e:=coords_basis W 0 r s
 rw [zero_smul, zero_add] at e
 rw [e] at hs
 change s=0 at hs
 subst s
 have hr:=hz (theta W^2)
 simp only [← he,zero_smul,add_zero,smul_mul_assoc,one_mul] at hr
 have e':=coords_basis W 0 0 r
 simp only [zero_smul,zero_add] at e'
 rw [e'] at hr
 change r=0 at hr
 subst r
 simp only [zero_smul,zero_add] at he
 exact hx (d.isUnit.mul_right_eq_zero.mp he.symm)

def lo (d:W.Aˣ) (w:W.A):=(coords W ((d:W.A)*w^2)).1

def den (d:W.Aˣ) (w:W.A):=-(coords W ((d:W.A)*w^2)).2.1

def cubic (r h:K):=r^3+W.a₂*r^2*h+W.a₄*r*h^2+W.a₆*h^3

def query (d:W.Aˣ) (w:W.A) (z:K):=
 z^2*den W d w*cubic W (lo W d w) (den W d w)^2 - 1

lemma cubic_scale (r h s:K) (hs:s^2*h=1):
  W.f.eval (s^2*r)=(s^2)^3*cubic W r h := by
 rw [W.eval_f,cubic]
 calc
  _=(s^2*r)^3+W.a₂*(s^2*r)^2*(s^2*h)+W.a₄*(s^2*r)*(s^2*h)^2+
    W.a₆*(s^2*h)^3 := by rw [hs]; ring
  _=_ := by ring

lemma coords_scale (d:W.Aˣ) (w:W.A) (s:K):
  coords W ((d:W.A)*(s•w)^2)=
   (s^2*lo W d w, -(s^2*den W d w), s^2*high W d (w*w)) := by
 rw [sq,smul_mul_assoc,mul_smul_comm,mul_smul_comm,mul_smul_comm,map_smul,map_smul]
 ext<;>simp [lo,den,high_apply,sq,mul_assoc]

def Fibre (d:W.Aˣ) (v:W.A):=
 ∃ x:K, W.f.eval x≠0∧(d:W.A)*v^2=AdjoinRoot.mk W.f (C x - X)

lemma query_correct (d:W.Aˣ) (w:W.A) (hw:high W d (w*w)=0):
  (∃ z, query W d w z=0)↔∃ s:K, s≠0∧Fibre W d (s•w) := by
 let F:=cubic W (lo W d w) (den W d w)
 constructor
 ·rintro ⟨z,hz⟩
  have ht:(z*F)^2*den W d w=1 := by
   rw [mul_pow,mul_right_comm]
   exact sub_eq_zero.mp hz
  have hne:z*F≠0:=fun e=>one_ne_zero (by rw [← ht,e]; ring)
  refine ⟨z*F,hne,(z*F)^2*lo W d w,?_,(coords W).injective ?_⟩
  ·rw [cubic_scale W _ _ _ ht]
   exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hne)) (right_ne_zero_of_mul hne)
  ·rw [coords_sub,coords_scale,hw,ht,mul_zero]
 ·rintro ⟨s,_,x,hx,he⟩
  have ec:=congrArg (coords W) he
  rw [coords_sub,coords_scale,hw,mul_zero,Prod.mk.injEq,Prod.mk.injEq,neg_inj] at ec
  obtain ⟨rfl,ht,_⟩:=ec
  rw [cubic_scale W _ _ _ ht] at hx
  have hf:F≠0:=right_ne_zero_of_mul hx
  refine ⟨s/F,sub_eq_zero.mpr ?_⟩
  change (s/F)^2*den W d w*F^2=1
  rw [mul_right_comm,div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 hf),ht]

lemma fibre_chart [CharZero K] (d:W.Aˣ) {p b c:W.A} (h:Frame (high W d) p b c):
  (∃ v, Fibre W d v)↔(∃ z, query W d p z=0)∨
   ∃ u z, query W d (pencil (high W d) p b c u) z=0 := by
 have:FiniteDimensional K W.A:=Module.Finite.of_basis (AdjoinRoot.powerBasis W.f_ne_zero).basis
 have hp (u:K):high W d (pencil (high W d) p b c u*pencil (high W d) p b c u)=0 := by
  rw [pencil,conic_equation h]
  ring
 simp_rw [query_correct W d p h.1,fun u=>query_correct W d _ (hp u)]
 constructor
 ·rintro ⟨v,x,hx,he⟩
  have ec:=congrArg (coords W) he
  rw [coords_sub] at ec
  have hv:v≠0 := by
   rintro rfl
   simpa using congrArg (fun t:K×K×K=>t.2.1) ec
  have hz:high W d (v*v)=0 := by rw [high_apply,← sq,ec]
  obtain ⟨s,hs,hv'⟩:=(on_chart W.finrank_A (high_perfect W d) h v hv).mp hz
  rcases hv' with rfl | ⟨u,rfl⟩
  ·exact Or.inl ⟨s,hs,x,hx,he⟩
  ·exact Or.inr ⟨u,s,hs,x,hx,he⟩
 ·rintro (⟨s,_,hf⟩ | ⟨u,s,_,hf⟩)<;>exact ⟨_,hf⟩
end

-- Apply the bound in each field and compare square classes componentwise.
section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField
variable {K:Type} [Field K] (W:Affine K)

lemma root_relation:theta W^3+algebraMap K W.A W.a₂*theta W^2+
  algebraMap K W.A W.a₄*theta W+algebraMap K W.A W.a₆=0 := by
 have h:AdjoinRoot.mk W.f W.f=0:=AdjoinRoot.mk_self
 unfold WeierstrassCurve.Affine.f at h
 simp only [map_add,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X] at h
 exact h
variable {L:Type} [Field L] (φ:W.A→+*L)

def embed:=φ.comp (algebraMap K W.A)

def slopeA:=3*φ (theta W)+embed W φ W.a₂

def slopeB:=3*φ (theta W)^2+2*embed W φ W.a₂*φ (theta W)+embed W φ W.a₄

lemma root_image:
  φ (theta W)^3+embed W φ W.a₂*φ (theta W)^2+
   embed W φ W.a₄*φ (theta W)+embed W φ W.a₆=0 := by
 simpa only [embed,RingHom.comp_apply,map_add,map_mul,map_pow,map_zero]
  using congrArg φ (root_relation W)

lemma slopeB_ne [W.IsElliptic] [W.IsCharNeTwoNF]:slopeB W φ≠0 := by
 obtain ⟨u,v,he⟩:=W.separable_f
 have he':φ (AdjoinRoot.mk W.f (u*W.f+v*derivative W.f))=1 := by
  rw [he,map_one,map_one]
 rw [map_add,map_mul,map_mul,AdjoinRoot.mk_self,mul_zero,zero_add,map_mul] at he'
 have e:φ (AdjoinRoot.mk W.f (derivative W.f))=slopeB W φ := by
  rw [W.derivative_f]
  simp [theta,slopeB,embed,map_ofNat]
 exact fun h=>by rw [e,h,mul_zero] at he'; exact zero_ne_one he'

lemma translated {x y:K} (he:W.f.eval x=y^2):
  (embed W φ y)^2=φ (AdjoinRoot.mk W.f (C x - X))*
   (φ (AdjoinRoot.mk W.f (C x - X))^2+slopeA W φ*
    φ (AdjoinRoot.mk W.f (C x - X))+slopeB W φ) := by
 rw [← map_pow,← he,W.eval_f,map_add,map_add,map_add,map_mul,map_mul,map_pow,map_pow,
  map_sub,AdjoinRoot.mk_C,AdjoinRoot.mk_X,map_sub]
 change _=(embed W φ x - φ (theta W))*((embed W φ x - φ (theta W))^2+
  slopeA W φ*(embed W φ x - φ (theta W))+slopeB W φ)
 unfold slopeA slopeB
 linear_combination root_image W φ
variable {ι:Type} (F:ι→Type) [∀ i, Field (F i)]
 (e:W.A ≃+*((i:ι)→F i))

def projection (i:ι):W.A→+*F i:=(Pi.evalRingHom F i).comp e.toRingHom

lemma same_class (d t:W.Aˣ):
  (QuotientGroup.mk d:W.M)=QuotientGroup.mk t↔
   ∀ i, ∃ u:F i, e (d:W.A) i*u^2=e (t:W.A) i := by
 rw [label_eq]
 constructor
 ·rintro ⟨v,h⟩ i
  exact ⟨e v i,by simp only [← h,map_mul,map_pow,Pi.mul_apply,Pi.pow_apply]⟩
 ·intro h
  choose v hv using h
  refine ⟨e.symm v,e.injective ?_⟩
  rw [map_mul,map_pow,e.apply_symm_apply]
  exact funext hv
variable [∀ i, NumberField (F i)] [W.IsElliptic] [W.IsCharNeTwoNF]

def Bounds (N D:ι→ℕ):=
 ∀ i, Good (slopeA W (projection W F e i)) (slopeB W (projection W F e i)) (N i)∧
  |discr (F i)|≤(D i:ℤ)
omit [W.IsElliptic] [W.IsCharNeTwoNF] in

lemma all_components {N D:ι→ℕ} (h:Bounds W F e N D)
  (vs:∀ i, List (F i)) (hv:∀ i x, SmallRoot (D i) (N i) x→x∈vs i)
  {x y:K} (he:W.f.eval x=y^2) (hx:W.f.eval x≠0):
  ∃ d:W.Aˣ, (∀ i, e (d:W.A) i∈vs i)∧
   (QuotientGroup.mk d:W.M)=
    QuotientGroup.mk (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit := by
 let u:=(isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit
 have hy:y≠0 := by rintro rfl; rw [zero_pow (by decide:2≠0)] at he; exact hx he
 have hs (i:ι):∃ z:F i, z≠0∧e u.val i*z^2∈vs i := by
  let φ:=projection W F e i
  have hy':embed W φ y≠0:=fun h0=>hy ((embed W φ).injective (h0.trans (map_zero _).symm))
  obtain ⟨z,hz⟩:=component_cover (h i).1 (h i).2 (Units.map φ.toMonoidHom u) hy'
   (translated W φ he)
  exact ⟨z,z.ne_zero,hv i _ hz⟩
 choose z hz hm using hs
 let v:=(Units.mapEquiv e.symm.toMulEquiv) (⟨z,fun i=>(z i)⁻¹,
  funext fun i=>mul_inv_cancel₀ (hz i),funext fun i=>inv_mul_cancel₀ (hz i)⟩:
   ((i:ι)→F i)ˣ)
 refine ⟨u*v^2,?_,Eq.symm ((label_eq W u _).mpr ⟨v,by simp⟩)⟩
 intro i
 have ev:e v.val=z:=e.apply_symm_apply z
 simpa only [Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,Pi.mul_apply,Pi.pow_apply,ev]
  using hm i
end

-- Computable programs on codes and operations on plane equations.
section
open FieldRect

structure Pr (X Y:Type) [Primcodable X] [Primcodable Y] where
 run:X→Y
 alg:Computable run
namespace Pr
variable {X Y Z U:Type} [Primcodable X] [Primcodable Y] [Primcodable Z] [Primcodable U]

def arg:Pr X X:=⟨id,Computable.id⟩

def lit (a:Y):Pr X Y:=⟨fun _=>a,Computable.const a⟩

def join (f:Pr X Y) (g:Pr X Z):Pr X (Y×Z):=
 ⟨_,f.alg.pair g.alg⟩

def left (f:Pr X (Y×Z)):Pr X Y:=⟨_,Computable.fst.comp f.alg⟩

def right (f:Pr X (Y×Z)):Pr X Z:=⟨_,Computable.snd.comp f.alg⟩

def pull (f:Pr Y Z) (a:Pr X Y):Pr X Z:=⟨_,f.alg.comp a.alg⟩

def up (f:Pr X Y):Pr (X×Z) Y:=f.pull arg.left

def branch (p:Pr X Bool) (f g:Pr X Y):Pr X Y:=
 ⟨_,Computable.cond p.alg f.alg g.alg⟩

def both (p q:Pr X Bool):Pr X Bool:=p.branch q (lit false)

def either (p q:Pr X Bool):Pr X Bool:=p.branch (lit true) q

def flip (p:Pr X Bool):Pr X Bool:=p.branch (lit false) (lit true)

def length (l:Pr X (List Y)):Pr X ℕ:=⟨_,Computable.list_length.comp l.alg⟩

def indices (n:Pr X ℕ):Pr X (List ℕ):=⟨_,Primrec.list_range.to_comp.comp n.alg⟩

def append (l r:Pr X (List Y)):Pr X (List Y):=
 ⟨_,Computable.list_append.comp l.alg r.alg⟩

def cons (x:Pr X Y) (l:Pr X (List Y)):Pr X (List Y):=
 ⟨_,Computable.list_cons.comp x.alg l.alg⟩

def get [Inhabited Y] (l:Pr X (List Y)) (i:Pr X ℕ):Pr X Y:=
 ⟨_,(Primrec.list_getD default).to_comp.comp l.alg i.alg⟩

def map [Inhabited Y] (l:Pr X (List Y)) (f:Pr (X×Y) Z):
  Pr X (List Z):=⟨_,mapC l.alg f.alg.to₂⟩

def any [Inhabited Y] (l:Pr X (List Y)) (f:Pr (X×Y) Bool):
  Pr X Bool:=⟨_,anyC l.alg f.alg.to₂⟩

def every [Inhabited Y] (l:Pr X (List Y)) (f:Pr (X×Y) Bool):
  Pr X Bool:=(l.any f.flip).flip

def fold [Inhabited Y] (l:Pr X (List Y)) (z:Pr X Z)
  (f:Pr (X×Y×Z) Z):Pr X Z:=⟨_,foldC l.alg z.alg f.alg.to₂⟩

def plus (f g:Pr X P):Pr X P:=f.append g

def mul (f g:Pr X P):Pr X P:=⟨_,timesC.comp f.alg g.alg⟩

def neg (f:Pr X P):Pr X P:=⟨_,scaleC.comp (Computable.const (-1)) f.alg⟩

def sub (f g:Pr X P):Pr X P:=f.plus g.neg

def pow (f:Pr X P) (n:ℕ):Pr X P:=
 ⟨_,powerC.comp f.alg (Computable.const n)⟩

def rat (r:ℚ):Pr X P:=lit (atom [r])

def sca (v:Pr X A):Pr X P:=⟨_,atomC.comp v.alg⟩

def ask (oracle:Pr Input Bool) (l:Pr X A) (f:Pr X P):=
 oracle.pull (l.join f)
@[simp] lemma pull_run (f:Pr Y Z) (a:Pr X Y) (x:X):
  (f.pull a).run x=f.run (a.run x):=rfl
@[simp] lemma lit_run (a:Y) (x:X):(lit a).run x=a:=rfl
@[simp] lemma join_run (f:Pr X Y) (g:Pr X Z) (x:X):
  (f.join g).run x=(f.run x,g.run x):=rfl
@[simp] lemma input_run (x:X):arg.run x=x:=rfl
@[simp] lemma left_run (f:Pr X (Y×Z)) (x:X):
  f.left.run x=(f.run x).1:=rfl
@[simp] lemma right_run (f:Pr X (Y×Z)) (x:X):
  f.right.run x=(f.run x).2:=rfl
@[simp] lemma up_run (f:Pr X Y) (x:X) (z:Z):
  f.up.run (x,z)=f.run x:=rfl
@[simp] lemma both_run (p q:Pr X Bool) (x:X):
  (p.both q).run x=true↔p.run x=true∧q.run x=true := by
 change (bif p.run x then q.run x else false)=true↔_
 cases p.run x<;>simp
@[simp] lemma either_run (p q:Pr X Bool) (x:X):
  (p.either q).run x=true↔p.run x=true∨q.run x=true := by
 change (bif p.run x then true else q.run x)=true↔_
 cases p.run x<;>simp
@[simp] lemma flip_run (p:Pr X Bool) (x:X):
  p.flip.run x=true↔¬p.run x=true := by
 change (bif p.run x then false else true)=true↔_
 cases p.run x<;>simp
@[simp] lemma any_run [Inhabited Y] (l:Pr X (List Y)) (f:Pr (X×Y) Bool) (x:X):
  (l.any f).run x=true↔∃ y∈l.run x, f.run (x,y)=true:=List.any_eq_true
@[simp] lemma every_run [Inhabited Y] (l:Pr X (List Y)) (f:Pr (X×Y) Bool) (x:X):
  (l.every f).run x=true↔∀ y∈l.run x, f.run (x,y)=true := by
 simp [every]
@[simp] lemma map_run [Inhabited Y] (l:Pr X (List Y)) (f:Pr (X×Y) Z) (x:X):
  (l.map f).run x=(l.run x).map (fun y=>f.run (x,y)):=rfl
variable {K:Type} [Field K] [NumberField K] (a:K)

def atXY (f:Pr X P) (x:X) (u v:K):=evalP a (f.run x) u v
@[simp] lemma plus_eval (f g:Pr X P) (x:X) (u v:K):
  atXY a (f.plus g) x u v=atXY a f x u v+atXY a g x u v:=eval_add _ _ _ _ _
@[simp] lemma mul_eval (f g:Pr X P) (x:X) (u v:K):
  atXY a (f.mul g) x u v=atXY a f x u v*atXY a g x u v:=eval_times _ _ _ _ _
@[simp] lemma neg_eval (f:Pr X P) (x:X) (u v:K):
  atXY a f.neg x u v=-atXY a f x u v := by
 change evalP a (scale (-1) _) _ _=_
 simp [eval_scale,atXY]
@[simp] lemma sub_eval (f g:Pr X P) (x:X) (u v:K):
  atXY a (f.sub g) x u v=atXY a f x u v - atXY a g x u v := by
 rw [sub,plus_eval,neg_eval,sub_eq_add_neg]
@[simp] lemma pow_eval (f:Pr X P) (n:ℕ) (x:X) (u v:K):
  atXY a (f.pow n) x u v=atXY a f x u v^n:=eval_power _ _ _ _ _
@[simp] lemma scalar_eval (f:Pr X A) (x:X) (u v:K):
  atXY a f.sca x u v=val a (f.run x):=eval_atom _ _ _ _
@[simp] lemma rat_eval (r:ℚ) (x:X) (u v:K):
  atXY a (rat r) x u v=algebraMap ℚ K r := by
 change evalP a (atom [r]) u v=_
 simp [val_cons]

lemma ask_spec (g:Pr Input Bool) (l:Pr X A) (x:X)
  (hg:correct a g.run (l.run x)) (f:Pr X P):
  (ask g l f).run x=true↔∃ u v, atXY a f x u v=0 := by
 rw [ask,pull_run,join_run,hg]
 exact ⟨fun ⟨⟨u,v⟩,h⟩=>⟨u,v,h⟩,fun ⟨u,v,h⟩=>⟨(u,v),h⟩⟩
end Pr
end

-- Recognize valid presentations before searching for witnesses.
section
open Polynomial FieldRect

def Legal (l:A):=(pol l).Monic∧Irreducible (pol l)

def Pres {K:Type} [Field K] [NumberField K] (a:K) (l:A):=
 minpoly ℚ a=pol l∧Algebra.adjoin ℚ ({a}:Set K)=⊤

lemma legal_of {K:Type} [Field K] [NumberField K] {a:K} {l:A}
  (ha:Pres a l):Legal l := by
 rw [Legal,← ha.1]
 exact ⟨minpoly.monic (Algebra.IsIntegral.isIntegral a),
  minpoly.irreducible (Algebra.IsIntegral.isIntegral a)⟩

lemma realization (l:A) (h:Legal l):
  ∃ (K:Type) (_:Field K) (_:NumberField K) (a:K), Pres a l := by
 let _:Fact (Irreducible (pol l)):=⟨h.2⟩
 let K:=AdjoinRoot (pol l)
 have:FiniteDimensional ℚ K:=Module.Finite.of_basis (AdjoinRoot.powerBasis h.2.ne_zero).basis
 let _:NumberField K:=NumberField.of_module_finite ℚ K
 exact ⟨K,inferInstance,inferInstance,AdjoinRoot.root (pol l),
  AdjoinRoot.minpoly_powerBasis_gen_of_monic h.1,AdjoinRoot.adjoinRoot_eq_top⟩
section
open SystemOps DensePower IntegralTest Primrec

abbrev Normalize:=ℤ×List ℤ

def scaled (l:DensePower.Raw) (w:Normalize):=
 w.1≠0∧U (SystemOps.mul (IntegralTest.sub DensePower.xx [w.1]) (pack l).1)=
  U (IntegralTest.sub DensePower.xx w.2)

lemma scaledP:PrimrecRel scaled := by
 have q:Primrec fun z:DensePower.Raw×Normalize=>z.2.1:=fst.comp snd
 exact (Primrec.eq.comp q (const 0)).not.and (sameU.comp
  (mulP.comp (subP.comp (const DensePower.xx) (list_cons.comp q (const [])))
   (fst.comp (packP.comp fst))) (subP.comp (const DensePower.xx) (snd.comp snd)))

lemma scaled_iff (l:DensePower.Raw) (w:Normalize):
  scaled l w↔w.1≠0∧C (w.1:ℚ)*FieldRect.pol (decodeVec l)=qp w.2 := by
 simp only [scaled,umul,sub_ok,ux,comp_X,(pack_ok l).1,qcons,q0,zero_mul,add_zero]
 rfl

lemma scale_exists (l:DensePower.Raw):∃ w, scaled l w := by
 let p:=FieldRect.pol (decodeVec l)
 obtain ⟨z,hz,h⟩:=IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
 obtain ⟨v,hv⟩:=ontoZ (IsLocalization.integerNormalization (nonZeroDivisors ℤ) p)
 refine ⟨(z,v),(scaled_iff _ _).mpr ⟨mem_nonZeroDivisors_iff_ne_zero.mp hz,?_⟩⟩
 rw [qp,hv,h,← Polynomial.smul_eq_C_mul]
 exact (Int.cast_smul_eq_zsmul ℚ z p)

lemma scaled_legal (l:DensePower.Raw) (w:Normalize) (hw:scaled l w):
  Legal (decodeVec l)↔(lc w.2=w.1∧Irreducible (qp w.2)) := by
 obtain ⟨hn,he⟩:=(scaled_iff l w).mp hw
 have hn':(w.1:ℚ)≠0 := by exact_mod_cast hn
 have hu:=(isUnit_iff_ne_zero.mpr hn').map (C:ℚ→+*ℚ[X])
 have hl:=lc_q w.2
 rw [← he, leadingCoeff_mul,leadingCoeff_C] at hl
 rw [Legal,← he, (associated_unit_mul_left _ _ hu).irreducible_iff]
 refine and_congr_left' ?_
 rw [Monic.def,← @Int.cast_inj ℚ,← hl]
 exact ⟨fun h=>by rw [h,mul_one],fun h=>mul_left_cancel₀ hn' (h.trans (mul_one _).symm)⟩

lemma legal_algorithm:∃ f:FieldRect.A→Bool, Computable f∧∀ l, f l=true↔Legal l := by
 classical
 obtain ⟨raw,cr,hr⟩:=DensePower.encodeVec
 obtain ⟨s,cs,hs⟩:=DensePower.search scaled scaledP scale_exists
 have test:PrimrecPred (fun w:Normalize=>lc w.2=w.1∧Irreducible (qp w.2)):=
  (Primrec.eq.comp (lcP.comp snd) fst).and (irrP.comp snd)
 refine ⟨_,test.decide.to_comp.comp (cs.comp cr),fun l=>?_⟩
 rw [decide_eq_true_eq,← scaled_legal _ _ (hs _),hr]
end

lemma degree_algorithm:∃ f:A→ℕ, Computable f∧∀ l, f l=(pol l).natDegree := by
 obtain ⟨r,c,h⟩:=DensePower.encodeVec
 refine ⟨_,(Primrec.snd.comp DensePower.packP).to_comp.comp c,fun l=>?_⟩
 exact (DensePower.pack_ok (r l)).2.trans (by rw [h]; rfl)
end

-- A nonsquare merges two equations. An inverse detects an omitted root.
section
open FieldRect Pr
variable {K:Type} [Field K] [NumberField K]

lemma missing_square (K:Type) [Field K] [NumberField K]:
  ∃ d:K, ¬∃ z:K, z^2=d := by
 classical
 let S:={x:K | IsIntegral ℤ x∧∀ σ:K→+*ℂ, ‖σ x‖≤1}
 have:Finite S:=(NumberField.Embeddings.finite_of_norm_le K ℂ 1).to_subtype
 let f:S→S:=fun x=>⟨x.val^2,x.property.1.pow _,fun σ=>by
  rw [map_pow,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (x.property.2 σ)⟩
 by_contra! hall
 have hs:Function.Surjective f := by
  intro x
  obtain ⟨z,hz⟩:=hall x.val
  have hi:IsIntegral ℤ z:=IsIntegral.of_pow (by decide:0 < 2) (hz.symm ▸ x.property.1)
  refine ⟨⟨z,hi,fun σ=>?_⟩,Subtype.ext hz⟩
  have h:=x.property.2 σ
  rw [← hz,map_pow,norm_pow] at h
  nlinarith
 have ho:(1:K)∈S:=⟨isIntegral_one,by simp⟩
 have hn:(-1:K)∈S:=⟨isIntegral_one.neg,by simp⟩
 have he:=(Finite.injective_iff_surjective.mpr hs)
  (show f ⟨1,ho⟩=f ⟨-1,hn⟩ from Subtype.ext (by change (1:K)^2=(-1)^2; ring))
 have:(1:K)=-1:=congrArg Subtype.val he
 norm_num at this
omit [NumberField K] in

lemma merge_zero {d:K} (hd:¬∃ z:K, z^2=d) (u v:K):
  u^2 - d*v^2=0↔u=0∧v=0 := by
 constructor
 ·intro h
  by_cases hv:v=0
  ·simp [hv] at h
   exact ⟨h,hv⟩
  exact (hd ⟨u/v,by rw [div_pow,div_eq_iff (pow_ne_zero 2 hv)]; exact sub_eq_zero.mp h⟩).elim
 ·rintro ⟨rfl,rfl⟩
  simp

def AllOracle (g:Pr Input Bool):=∀ (K:Type) [Field K] [NumberField K]
 (a:K) (l:A), Pres a l→correct a g.run l

lemma complete_search {X Y:Type} [Primcodable X] [Primcodable Y] [Inhabited Y]
  (p:Pr (X×Y) Bool) (h:∀ x, ∃ y, p.run (x,y)=true):
  ∃ f:Pr X Y, ∀ x, p.run (x,f.run x)=true := by
 obtain ⟨s,cs,hs⟩:=FieldRect.search (test:=fun x y=>p.run (x,y)) p.alg.to₂
 choose f hf good using fun x=>hs x (h x)
 exact ⟨⟨f,cs.of_eq_tot hf⟩,good⟩

def Xp {X:Type} [Primcodable X]:Pr X P:=lit xp

def Yp {X:Type} [Primcodable X]:Pr X P:=lit yp
@[simp] lemma eval_Xp {X:Type} [Primcodable X] (a:K) (x:X) (u v:K):
  atXY a Xp x u v=u:=eval_x _ _ _
@[simp] lemma eval_Yp {X:Type} [Primcodable X] (a:K) (x:X) (u v:K):
  atXY a Yp x u v=v:=eval_y _ _ _

lemma nonSquareProg (g:Pr Input Bool) (hg:AllOracle g):
  ∃ d:Pr A A, ∀ (K:Type) [Field K] [NumberField K] (a:K) (l:A),
   Pres a l→¬∃ z:K, z^2=val a (d.run l) := by
 obtain ⟨f,cf,hf⟩:=legal_algorithm
 let legal:Pr A Bool:=⟨f,cf⟩
 let t:Pr (A×A) Bool:=
  (legal.up.both (ask g arg.left ((Xp.pow 2).sub arg.right.sca))).flip
 have ht {K:Type} [Field K] [NumberField K] (a:K) (l:A) (ha:Pres a l) (v:A):
   t.run (l,v)=true↔¬∃ z:K, z^2=val a v := by
  unfold t
  rw [flip_run,both_run,up_run,
   show legal.run l=true from (hf l).mpr (legal_of ha),
   ask_spec a g _ _ (hg K a l ha)]
  simp [sub_eq_zero]
 have hex (l:A):∃ v, t.run (l,v)=true := by
  by_cases h:Legal l
  ·obtain ⟨L,_,_,a,ha⟩:=realization l h
   obtain ⟨d,hd⟩:=missing_square L
   obtain ⟨v,rfl⟩:=val_onto a ha.2 d
   exact ⟨v,(ht a l ha v).mpr hd⟩
  ·exact ⟨[],by simp [t,legal,hf,h]⟩
 obtain ⟨d,hd⟩:=complete_search t hex
 exact ⟨d,fun _ _ _ a l ha=>(ht a l ha _).mp (hd l)⟩
variable {X:Type} [Primcodable X]

def hitList (g:Pr Input Bool) (l d:Pr X A)
  (f:Pr X P) (s:Pr X (List A)):=
 let r:Pr X P:=⟨_,vanishC.comp Xp.alg s.alg⟩
 let t:=(r.mul Yp).sub (rat 1)
 (ask g l ((f.pow 2).sub (d.sca.mul (t.pow 2)))).flip

lemma hitList_spec (g:Pr Input Bool) (l d:Pr X A)
  (f:Pr X P) (s:Pr X (List A)) (a:K) (x:X)
  (hg:correct a g.run (l.run x)) (hd:¬∃ z:K, z^2=val a (d.run x))
  (p:K→K) (hp:∀ u v, atXY a f x u v=p u):
  (hitList g l d f s).run x=true↔∀ u, p u=0→u∈(s.run x).map (val a) := by
 unfold hitList
 rw [flip_run,ask_spec a g l x hg]
 simp only [sub_eval,pow_eval,mul_eval,scalar_eval,rat_eval,map_one,eval_Yp,hp,
  merge_zero hd,sub_eq_zero]
 change (¬∃ u v:K, p u=0∧evalP a (vanish xp (s.run x)) u v*v=1)↔_
 simp only [eval_vanish,eval_x]
 constructor
 ·intro h u hu
  rw [← factor_zero]
  by_contra hn
  exact h ⟨u,_,hu,mul_inv_cancel₀ hn⟩
 ·rintro h ⟨u,v,hu,he⟩
  change factor a (s.run x) u*v=1 at he
  rw [(factor_zero _ _ _).mpr (h u hu),zero_mul] at he
  exact zero_ne_one he
end

-- Enumerate monic polynomials in a coefficient box.
section
open FieldRect Pr HilbertSingularDecisionAux Polynomial

def alphabet (B:ℕ):=(List.range (B+1)).flatMap fun (n:ℕ)=>[(n:ℤ),-(n:ℤ)]

lemma in_alphabet (z:ℤ) (B:ℕ) (h:|z|≤(B:ℤ)):z∈alphabet B := by
 refine List.mem_flatMap.mpr ⟨z.natAbs,List.mem_range.mpr ?_,?_⟩
 ·exact Nat.lt_succ_of_le (by exact_mod_cast (show (z.natAbs:ℤ)≤B by simpa using h))
 ·simp only [Int.natCast_natAbs,List.mem_cons,List.not_mem_nil,or_false]
  rcases abs_choice z with ha|ha
  ·exact Or.inl ha.symm
  ·exact Or.inr (by rw [ha, neg_neg])

def tuples {Y:Type} (alphabet:List Y) (n:ℕ):List (List Y):=
 Nat.rec [[]] (fun _ r=>[]::alphabet.flatMap (fun y=>r.map (y::·))) n

lemma in_tuples {Y:Type} (t:List Y) (l:List Y) (n:ℕ)
  (h:l.length≤n) (hm:∀ y∈l, y∈t):l∈tuples t n := by
 induction n generalizing l with
 | zero=>
  have he:l=[]:=List.eq_nil_of_length_eq_zero (by omega)
  simp [he,tuples]
 | succ n ih=>
  cases l with
  | nil=>exact List.mem_cons_self
  | cons a s=>
   simp only [List.length_cons,Nat.succ_le_succ_iff] at h
   exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨a,hm _ List.mem_cons_self,List.mem_map.mpr
     ⟨s,ih s h (fun y hy=>hm y (List.mem_cons_of_mem _ hy)),rfl⟩⟩)
section
open Primrec

lemma alphabetP:Primrec alphabet := by
 have c:Primrec fun z:ℕ×ℕ=>(z.2:ℤ):=primrec_int_ofNat.comp snd
 exact list_flatMap (list_range.comp Primrec.succ)
  (list_cons.comp c (list_cons.comp (primrec_int_neg.comp c) (const []))).to₂

lemma tuplesP {Y:Type} [Primcodable Y]:Primrec₂ (@tuples Y) := by
 have h:Primrec₂ (fun l:List Y=>fun p:ℕ×List (List Y)=>
   []::l.flatMap fun a=>p.2.map (a::·)) := by
  refine (list_cons.comp (const ([]:List Y)) (list_flatMap (g:=fun (z:List Y×ℕ×List (List Y)) (a:Y)=>z.2.2.map (a::·)) fst ?_)).to₂
  exact (list_map (snd.comp (snd.comp fst))
   (list_cons.comp (snd.comp fst) snd).to₂).to₂
 exact Primrec.nat_rec (const [[]]) h

lemma int_rat:Primrec (fun z:ℤ=>(z:ℚ)) := by
 apply (primrec_mkRatSafe.comp (Primrec.id.pair (const 1))).of_eq
 intro z
 rw [mkRatSafe_eq_div (by simp)]
 simp
end

def horner (v:List ℤ):P:=
 v.foldr (fun (z:ℤ) r=>atom [(z:ℚ)]++times r xp) oneP

lemma hornerC:Computable horner := by
 open Computable in
  exact foldC (l:=fun x:List ℤ=>x) (b:=fun _ (r:ℤ×P)=>atom [(r.1:ℚ)]++times r.2 xp)
   Computable.id (const oneP)
   (list_append.comp
    (atomC.comp (list_cons.comp (int_rat.to_comp.comp (fst.comp snd)) (const [])))
    (timesC.comp (snd.comp snd) (const xp))).to₂

def wordPoly (v:List ℤ):=IntegralTest.zp (v++[1])

lemma word_ne (v:List ℤ):wordPoly v≠0 := by
 intro he
 have ht:=congrArg (fun p:Polynomial ℤ=>p.coeff v.length) he
 simp [wordPoly,IntegralTest.coeffZ,List.getD_eq_getElem?_getD] at ht

lemma word_mem {p:Polynomial ℤ} (h:p.Monic) (n B:ℕ) (hd:p.natDegree≤n)
  (hb:∀ i, |p.coeff i|≤(B:ℤ)):
  ∃ v∈tuples (alphabet B) n, wordPoly v=p := by
 let v:=(List.range p.natDegree).map p.coeff
 refine ⟨v,in_tuples _ _ _ (by simpa [v]) ?_,?_⟩
 ·intro y hy
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hy
  exact in_alphabet _ _ (hb i)
 ·ext i
  rw [wordPoly,IntegralTest.coeffZ,List.getD_eq_getElem?_getD]
  rcases lt_trichotomy i p.natDegree with hi|rfl|hi
  ·simp [v,hi,List.getElem?_append_left]
  ·simp [v,h.coeff_natDegree]
  ·have e:(v++[1]).length≤ i := by simp only [v,List.length_append,
    List.length_map,List.length_range,List.length_singleton]; omega
   rw [List.getElem?_eq_none e,coeff_eq_zero_of_natDegree_lt hi]
   rfl
variable {K:Type} [Field K] [NumberField K]

lemma horner_spec (a:K) (v:List ℤ) (x y:K):
  evalP a (horner v) x y=aeval x (wordPoly v) := by
 induction v with
 | nil=>simp [horner,wordPoly,IntegralTest.zp]
 | cons z v ih=>
  change evalP a (atom [(z:ℚ)]++times (horner v) xp) x y=
   aeval x (C z+wordPoly v*X)
  simp [ih,val_cons]

def bound (D N n:ℕ):=max (radius D N^2) 1^n*2^n

lemma bound_le (D N n:ℕ):sizeBound D N n≤bound D N n:=
 Nat.mul_le_mul_left _ (Nat.choose_le_two_pow n _)

lemma boundC:Computable (fun t:ℕ×ℕ×ℕ=>bound t.1 t.2.1 t.2.2) := by
 have p:Primrec₂ ((·^·):ℕ→ℕ→ℕ):=Primrec₂.unpaired'.1 Nat.Primrec.pow
 open Primrec in
  exact (nat_mul.comp (p.comp
   (nat_max.comp (p.comp
    (nat_mul.comp (nat_mul.comp (const 4) (Primrec.succ.comp fst))
     (Primrec.succ.comp (fst.comp snd))) (const 2)) (const 1)) (snd.comp snd))
   (p.comp (const 2) (snd.comp snd))).to_comp
end
section
open FieldRect Pr Polynomial
variable {K:Type} [Field K] [NumberField K]

lemma codes_for (a:K) {l:A} (ha:Pres a l) (s:Set K) (hs:s.Finite):
  ∃ vs:List A, (vs.map (val a)).Nodup∧∀ u, u∈vs.map (val a)↔u∈s := by
 classical
 obtain ⟨r,hr⟩:=(val_onto a ha.2).hasRightInverse
 refine ⟨hs.toFinset.toList.map r,?_⟩
 rw [List.map_map,show val a ∘ r=id from funext hr,List.map_id]
 exact ⟨Finset.nodup_toList _,fun u=>by simp⟩

abbrev Limits:=A×ℕ×ℕ×ℕ

def wordList:Pr Limits (List (List ℤ)):=
 let b:Pr (ℕ×ℕ×ℕ) ℕ:=⟨_,boundC⟩
 ⟨_,tuplesP.to_comp.comp (alphabetP.to_comp.comp (b.pull arg.right).alg)
  arg.right.right.right.alg⟩

def checkBox (g:Pr Input Bool) (d:Pr A A):Pr (Limits×List A) Bool:=
 let l:Pr ((Limits×List A)×List ℤ) A:=arg.left.left.left
 wordList.up.every (hitList g l (d.pull l)
  ((⟨_,hornerC⟩:Pr (List ℤ) P).pull arg.right) arg.left.right)

lemma checkBox_spec (g:Pr Input Bool) (d:Pr A A)
  (a:K) (l:A) (hg:correct a g.run l) (hd:¬∃ z, z^2=val a (d.run l))
  (D N n:ℕ) (vs:List A):
  (checkBox g d).run ((l,D,N,n),vs)=true↔
   ∀ v∈tuples (alphabet (bound D N n)) n, ∀ x:K, aeval x (wordPoly v)=0→
    x∈vs.map (val a) := by
 rw [checkBox, every_run,up_run]
 refine forall_congr' fun v=>imp_congr_right fun _=>?_
 let cl:Pr ((Limits×List A)×List ℤ) A:=arg.left.left.left
 exact hitList_spec g cl (d.pull cl) ((⟨_,hornerC⟩:Pr (List ℤ) P).pull arg.right)
  arg.left.right a (((l,D,N,n),vs),v) hg hd (fun x=>aeval x (wordPoly v)) (horner_spec a v)

lemma code_box (g:Pr Input Bool) (hg:AllOracle g):
  ∃ box:Pr Limits (List A), ∀ (K:Type) [Field K] [NumberField K] (a:K)
   (l:A), Pres a l→∀ D N, ∀ x:K, SmallRoot D N x→
    x∈(box.run (l,D,N,Module.finrank ℚ K)).map (val a) := by
 classical
 obtain ⟨d,hd⟩:=nonSquareProg g hg
 obtain ⟨f,cf,hf⟩:=legal_algorithm
 let legal:Pr A Bool:=⟨f,cf⟩
 let check:Pr (Limits×List A) Bool:=
  (legal.pull arg.left.left).flip.either (checkBox g d)
 have total (t:Limits):∃ vs, check.run (t,vs)=true := by
  obtain ⟨l,D,N,n⟩:=t
  by_cases hl:Legal l
  ·obtain ⟨L,_,_,u,hu⟩:=realization l hl
   let s:=tuples (alphabet (bound D N n)) n
   have hs:(⋃ v∈(s.toFinset:Finset (List ℤ)), (wordPoly v).rootSet L).Finite:=
    s.toFinset.finite_toSet.biUnion (fun v _=>rootSet_finite _ _)
   obtain ⟨vs,_,hvs⟩:=codes_for u hu _ hs
   refine ⟨vs,either_run .. |>.mpr (Or.inr ((checkBox_spec g d u l (hg _ u l hu)
    (hd _ u l hu) D N n vs).mpr ?_))⟩
   intro v hv x hx
   rw [hvs]
   exact Set.mem_iUnion₂.mpr ⟨v,List.mem_toFinset.mpr hv,mem_rootSet.mpr ⟨word_ne v,hx⟩⟩
  ·exact ⟨[],by simp [check,legal,hf,hl]⟩
 obtain ⟨box,hbox⟩:=complete_search check total
 refine ⟨box,?_⟩
 rintro K _ _ a l ha D N x ⟨p,hp,hdeg,hB,hx⟩
 obtain ⟨v,hv,rfl⟩:=word_mem hp _ _ hdeg (fun i=>(hB i).trans
  (Int.ofNat_le.mpr (bound_le D N _)))
 have h:=hbox (l,D,N,Module.finrank ℚ K)
 simp only [check,either_run,flip_run,pull_run,left_run,input_run] at h
 exact (checkBox_spec g d a l (hg K a l ha) (hd K a l ha) _ _ _ _).mp
  (h.resolve_left (not_not.mpr ((hf l).mpr (legal_of ha)))) v hv x hx
end

-- Multiplication in the cubic algebra in the power basis.
section
open FieldRect Pr WeierstrassCurve

abbrev Vec:=A×A×A

abbrev Form (X:Type) [Primcodable X]:=Pr X P×Pr X P×Pr X P
namespace Form
variable {X:Type} [Primcodable X]

def read (v:Pr X Vec):Form X:=
 (v.left.sca,v.right.left.sca,v.right.right.sca)

def plus (v w:Form X):Form X:=
 (v.1.plus w.1,v.2.1.plus w.2.1,v.2.2.plus w.2.2)

def scale (r:Pr X P) (v:Form X):Form X:=
 (r.mul v.1,r.mul v.2.1,r.mul v.2.2)

def turn (f v:Form X):Form X:=
 ((f.2.2.mul v.2.2).neg,v.1.sub (f.2.1.mul v.2.2),v.2.1.sub (f.1.mul v.2.2))

def mul (f v w:Form X):Form X:=
 plus (plus (scale v.1 w) (scale v.2.1 (turn f w))) (scale v.2.2 (turn f (turn f w)))

def pairing (f d v w:Form X):=(mul f d (mul f v w)).2.2

def line (f d p b c:Form X):Form X:=
 let s:=((rat (-1/2)).mul (pairing f d c c)).mul (Xp.pow 2)
 plus (plus (scale s p) b) (scale Xp c)

def test (f d w:Form X):Pr X P:=
 let m:=mul f d (mul f w w)
 let r:=m.1
 let h:=m.2.1.neg
 let a:=(r.pow 3).plus ((f.1.mul (r.pow 2)).mul h)
 let b:=a.plus ((f.2.1.mul r).mul (h.pow 2))
 let t:=b.plus (f.2.2.mul (h.pow 3))
 (((Yp.pow 2).mul h).mul (t.pow 2)).sub (rat 1)
variable {K:Type} [Field K] [NumberField K] (a:K)
 (x:X) (u v:K) (W:Affine K)

def view (w:Form X):=
 (atXY a w.1 x u v,atXY a w.2.1 x u v,atXY a w.2.2 x u v)

def value (w:Form X):=bm W (view a x u v w)

lemma parts (w:Form X):
  coords W (value a x u v W w)=view a x u v w:=
 (coords W).apply_symm_apply _
@[simp] lemma read_value (w:Pr X Vec):value a x u v W (read w)=
  bm W (val a (w.run x).1,val a (w.run x).2.1,val a (w.run x).2.2) := by
 simp [value,view,read]
@[simp] lemma plus_value (r s:Form X):
  value a x u v W (plus r s)=value a x u v W r+value a x u v W s := by
 rw [value,value,value,← map_add]
 congr 1
 ext<;>simp [plus,view]
@[simp] lemma scale_value (r:Pr X P) (s:Form X):
  value a x u v W (scale r s)=atXY a r x u v•value a x u v W s := by
 rw [value,value,← map_smul]
 congr 1
 ext<;>simp [scale,view]

lemma turn_value (f w:Form X) (hf:view a x u v f=(W.a₂,W.a₄,W.a₆)):
  value a x u v W (turn f w)=theta W*value a x u v W w := by
 simp only [view,Prod.mk.injEq] at hf
 simp only [value,view,turn,neg_eval,mul_eval,sub_eval,hf.1,hf.2.1,hf.2.2,
  bm,LinearMap.coe_mk,AddHom.coe_mk,combine,Algebra.smul_def,map_neg,map_mul,map_sub]
 linear_combination -(algebraMap K W.A (atXY a w.2.2 x u v))*root_relation W

lemma mul_value (f r s:Form X) (hf:view a x u v f=(W.a₂,W.a₄,W.a₆)):
  value a x u v W (mul f r s)=value a x u v W r*value a x u v W s := by
 rw [mul,plus_value,plus_value,scale_value,scale_value,scale_value,
  turn_value _ _ _ _ _ _ _ hf,turn_value _ _ _ _ _ _ _ hf,turn_value _ _ _ _ _ _ _ hf]
 change _=(atXY a r.1 x u v•(1:W.A)+atXY a r.2.1 x u v•theta W+
  atXY a r.2.2 x u v•theta W^2)*_
 simp only [add_mul,smul_mul_assoc,one_mul,sq,mul_assoc]

lemma pairing_value (f d r s:Form X) (hf:view a x u v f=(W.a₂,W.a₄,W.a₆))
  (t:W.Aˣ) (hd:value a x u v W d=(t:W.A)):
  atXY a (pairing f d r s) x u v=high W t (value a x u v W r*value a x u v W s) := by
 rw [high_apply,← hd,← mul_value _ _ _ _ _ _ _ _ hf,← mul_value _ _ _ _ _ _ _ _ hf,parts]
 rfl

lemma line_value (f d p b c:Form X) (hf:view a x u v f=(W.a₂,W.a₄,W.a₆))
  (t:W.Aˣ) (hd:value a x u v W d=(t:W.A)):
  value a x u v W (line f d p b c)=
   pencil (high W t) (value a x u v W p) (value a x u v W b) (value a x u v W c) u := by
 unfold line
 rw [plus_value,plus_value,scale_value,scale_value,mul_eval,mul_eval,
  pairing_value _ _ _ _ _ _ _ _ _ hf t hd,rat_eval,pow_eval,eval_Xp,pencil,combine,one_smul]
 have e (t:K):algebraMap ℚ K (-1/2)*t*u^2=-(t*u^2)/2 := by
  norm_num
  ring
 rw [e]

lemma test_value (f d w:Form X) (hf:view a x u v f=(W.a₂,W.a₄,W.a₆))
  (t:W.Aˣ) (hd:value a x u v W d=(t:W.A)):
  atXY a (test f d w) x u v=query W t (value a x u v W w) v := by
 have hm:view a x u v (mul f d (mul f w w))=
   coords W ((t:W.A)*value a x u v W w^2) := by
  rw [← parts a x u v W,mul_value _ _ _ _ _ _ _ _ hf,hd,mul_value _ _ _ _ _ _ _ _ hf,sq]
 have hr:atXY a (mul f d (mul f w w)).1 x u v=lo W t (value a x u v W w):=
  congrArg Prod.fst hm
 have hs:-atXY a (mul f d (mul f w w)).2.1 x u v=den W t (value a x u v W w):=
  congrArg (fun z=>-z.2.1) hm
 simp only [view,Prod.mk.injEq] at hf
 simp only [test,sub_eval,mul_eval,pow_eval,plus_eval,neg_eval,eval_Yp,rat_eval,map_one,
  hf.1,hf.2.1,hf.2.2,hr,hs,query,cubic]
end Form
end
section
open FieldRect Pr WeierstrassCurve Polynomial

structure Kit where
 g:Pr Input Bool
 hg:AllOracle g
 legal:Pr A Bool
 hl:∀ l, legal.run l=true↔Legal l
 degree:Pr A ℕ
 hdeg:∀ l, degree.run l=(pol l).natDegree
 integer:Pr (A×A) Bool
 hi:∀ (K:Type) [Field K] [NumberField K] (a:K) (l:A), Pres a l→
  ∀ v, integer.run (l,v)=true↔IsIntegral ℤ (val a v)
 nonsq:Pr A A
 hn:∀ (K:Type) [Field K] [NumberField K] (a:K) (l:A), Pres a l→
  ¬∃ z:K, z^2=val a (nonsq.run l)
 box:Pr Limits (List A)
 hb:∀ (K:Type) [Field K] [NumberField K] (a:K) (l:A), Pres a l→
  ∀ D N, ∀ x:K, SmallRoot D N x→x∈(box.run (l,D,N,Module.finrank ℚ K)).map (val a)

lemma kit_of (g:Pr Input Bool) (hg:AllOracle g):Nonempty Kit := by
 obtain ⟨f,cf,hf⟩:=legal_algorithm
 obtain ⟨d,cd,hd⟩:=degree_algorithm
 obtain ⟨i,ci,hi⟩:=Conjectures.CenterManuscripts.FieldIntegralDecision
 obtain ⟨s,hs⟩:=nonSquareProg g hg
 obtain ⟨b,hb⟩:=code_box g hg
 exact ⟨⟨g,hg,⟨f,cf⟩,hf,⟨d,cd⟩,hd,⟨i,ci⟩,hi,s,hs,b,hb⟩⟩

abbrev Base:=A×Vec
variable {K:Type} [Field K] [NumberField K]

def ec (a:K) (b:Base):Affine K:=
 ⟨0,val a b.2.1,0,val a b.2.2.1,val a b.2.2.2⟩

lemma normal (a:K) (b:Base):(ec a b).IsCharNeTwoNF := by
 constructor<;>rfl

def decV (a:K) (W:Affine K) (v:Vec):=
 bm W (val a v.1,val a v.2.1,val a v.2.2)

lemma decode_onto {a:K} {l:A} (ha:Pres a l) (W:Affine K):
  Function.Surjective (decV a W) := by
 intro x
 obtain ⟨⟨r,s,t⟩,rfl⟩:=basisMap_onto W x
 obtain ⟨u,rfl⟩:=val_onto a ha.2 r
 obtain ⟨v,rfl⟩:=val_onto a ha.2 s
 obtain ⟨w,rfl⟩:=val_onto a ha.2 t
 exact ⟨(u,v,w),rfl⟩
variable {X:Type} [Primcodable X] (k:Kit)

def zt (l:Pr X A) (p:Pr X P):=ask k.g l p

lemma zero_spec (l:Pr X A) (p:Pr X P) (x:X) (a:K) (ha:Pres a (l.run x))
  (r:K) (h:∀ u v, atXY a p x u v=r):
  (zt k l p).run x=true↔r=0 := by
 rw [zt,ask_spec a k.g _ _ (k.hg K a _ ha)]
 simp [h]

def discP (f:Form X):=
 let x:=f.1
 let y:=f.2.1
 let z:=f.2.2
 let r:=((x.pow 2).mul (y.pow 2)).sub ((rat 4).mul (y.pow 3))
 let s:=(r.sub (((rat 4).mul (x.pow 3)).mul z)).sub ((rat 27).mul (z.pow 2))
 s.plus ((((rat 18).mul x).mul y).mul z)

def adm:Pr Base Bool:=
 (k.legal.pull arg.left).both (zt k arg.left (discP (Form.read arg.right))).flip

lemma admissible_iff (b:Base) (a:K) (ha:Pres a b.1):
  (adm k).run b=true↔(ec a b).IsElliptic := by
 have:=normal a b
 have h (u v:K):
   atXY a (discP (Form.read (arg:Pr Base Base).right)) b u v=
    (ec a b).f.discr := by
  rw [Affine.discr_f]
  norm_num [discP,Form.read,ec]
 rw [adm,both_run,pull_run,left_run,input_run,k.hl,flip_run,
  zero_spec k _ _ b a ha _ h,WeierstrassCurve.isElliptic_iff,isUnit_iff_ne_zero,
  Affine.Δ_eq_discr_f]
 simp [legal_of ha]

lemma model_exists (b:Base) (h:(adm k).run b=true):
  ∃ (K:Type) (_:Field K) (_:NumberField K) (a:K),
   Pres a b.1∧(ec a b).IsElliptic := by
 have hl:Legal b.1:=(k.hl _).mp ((both_run _ _ _).mp h).1
 obtain ⟨L,_,_,c,hc⟩:=realization _ hl
 exact ⟨L,_,_,c,hc,(admissible_iff k b c hc).mp h⟩

lemma guarded {Y:Type} [Primcodable Y] [Inhabited Y] (ok:Pr X Bool)
  (t:Pr (X×Y) Bool)
  (h:∀ x, ok.run x=true→∃ y, t.run (x,y)=true):
  ∃ f:Pr X Y, ∀ x, ok.run x=true→t.run (x,f.run x)=true := by
 let p:=ok.up.flip.either t
 have hp (x:X):∃ y:Y, p.run (x,y)=true := by
  by_cases he:ok.run x=true
  ·obtain ⟨y,hy⟩:=h x he
   exact ⟨y,by simp [p,hy]⟩
  ·exact ⟨default, by simp [p,he]⟩
 obtain ⟨f,hf⟩:=complete_search p hp
 exact ⟨f,fun x hx=>by simpa [p,hx] using hf x⟩

def cubicP (f:Form X) (t:Pr X P):=
 (((t.pow 3).plus (f.1.mul (t.pow 2))).plus (f.2.1.mul t)).plus f.2.2

lemma cubicP_spec (a:K) (b:Pr X Base) (t:Pr X P) (x:X) (u v:K):
  atXY a (cubicP (Form.read b.right) t) x u v=
   (ec a (b.run x)).f.eval (atXY a t x u v) := by
 simp [cubicP,Form.read,ec]
end
section
open FieldRect Pr WeierstrassCurve

abbrev Probe:=Base×Vec

abbrev Directions:=Vec×Vec×Vec
variable {K:Type} [Field K] [NumberField K] (a:K)
 {X:Type} [Primcodable X] (k:Kit)

lemma read_curve (x:X) (p:Pr X Base) (u v:K):
  Form.view a x u v (Form.read p.right)=
   ((ec a (p.run x)).a₂,(ec a (p.run x)).a₄,(ec a (p.run x)).a₆) := by
 simp [Form.view,Form.read,ec]

lemma read_at (x:X) (p:Pr X Vec) (u v:K) (W:Affine K):
  Form.value a x u v W (Form.read p)=decV a W (p.run x):=
 Form.read_value ..

def isZeroV (l:Pr X A) (v:Form X):=
 (zt k l v.1).both ((zt k l v.2.1).both (zt k l v.2.2))

lemma zeroV_spec (l:Pr X A) (v:Form X) (x:X) (ha:Pres a (l.run x))
  (W:Affine K) (r:W.A) (h:∀ u w, Form.value a x u w W v=r):
  (isZeroV k l v).run x=true↔r=0 := by
 have hv (u w:K):Form.view a x u w v=coords W r:=
  (Form.parts a x u w W v).symm.trans (congrArg _ (h u w))
 rw [isZeroV,both_run,both_run,
  zero_spec k l _ _ a ha _ (fun u w=>congrArg Prod.fst (hv u w)),
  zero_spec k l _ _ a ha _ (fun u w=>congrArg (fun t=>t.2.1) (hv u w)),
  zero_spec k l _ _ a ha _ (fun u w=>congrArg (fun t=>t.2.2) (hv u w))]
 rw [← (coords W).map_eq_zero_iff]
 exact ⟨fun h0=>Prod.ext h0.1 (Prod.ext h0.2.1 h0.2.2),fun h0=>by simp [h0]⟩

def conic (p:Pr X Probe):Pr X Bool:=
 let q:=fun w=>ask k.g p.left.left (Form.pairing (Form.read p.left.right)
  (Form.read p.right) w w)
 (q (rat 1,Xp,Yp)).either ((q (Xp,rat 1,Yp)).either (q (Xp,Yp,rat 1)))

def Isotropic (W:Affine K) (d:W.Aˣ):=∃ p:W.A, p≠0∧high W d (p*p)=0

lemma conic_spec (p:Pr X Probe) (x:X)
  (ha:Pres a (p.run x).1.1) (d:(ec a (p.run x).1).Aˣ)
  (hd:decV a _ (p.run x).2=d.val):
  (conic k p).run x=true↔Isotropic (ec a (p.run x).1) d := by
 let W:=ec a (p.run x).1
 let Q:=fun z:K×K×K=>high W d (bm W z*bm W z)
 have spec (w:Form X):
   (ask k.g p.left.left (Form.pairing (Form.read p.left.right)
    (Form.read p.right) w w)).run x=true↔∃ u v:K, Q (Form.view a x u v w)=0 := by
  rw [ask_spec a _ _ _ (k.hg K a _ ha)]
  exact exists_congr fun u=>exists_congr fun v=>by
   rw [Form.pairing_value a x u v W _ _ _ _ (read_curve a x p.left u v) d
    ((read_at a x p.right u v W).trans hd)]
   rfl
 unfold conic
 rw [either_run,either_run,spec,spec,spec]
 simp only [Form.view,rat_eval,map_one,eval_Xp,eval_Yp]
 have make (z:K×K×K) (hz:z≠0) (h:Q z=0):Isotropic W d:=
  ⟨bm W z,fun he=>hz ((coords W).symm.map_eq_zero_iff.mp he),h⟩
 constructor
 ·rintro (⟨u,v,h⟩ | ⟨u,v,h⟩ | ⟨u,v,h⟩)
  ·exact make (1,u,v) (by simp) h
  ·exact make (u,1,v) (by simp) h
  ·exact make (u,v,1) (by simp) h
 ·rintro ⟨z,hz,hq⟩
  obtain ⟨⟨r,s,t⟩,rfl⟩:=basisMap_onto W z
  have zero (y:K):Q (y*r,y*s,y*t)=0 := by
   change high W d (bm W (y•(r,s,t))*bm W (y•(r,s,t)))=0
   rw [map_smul,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,hq,smul_zero,smul_zero]
  by_cases hr:r=0
  ·by_cases hs:s=0
   ·have ht:t≠0:=fun h=>hz (by rw [hr,hs,h]; exact map_zero _)
    exact Or.inr (Or.inr ⟨_,_,by simpa only [inv_mul_cancel₀ ht] using zero t⁻¹⟩)
   ·exact Or.inr (Or.inl ⟨_,_,by simpa only [inv_mul_cancel₀ hs] using zero s⁻¹⟩)
  ·exact Or.inl ⟨_,_,by simpa only [inv_mul_cancel₀ hr] using zero r⁻¹⟩

def chartOk (p:Pr X Probe) (t:Pr X Directions):Pr X Bool:=
 let b:=Form.read t.left
 let c:=Form.read t.right.left
 let e:=Form.read t.right.right
 let q:=Form.pairing (Form.read p.left.right) (Form.read p.right)
 let z:=zt k p.left.left
 (z (q b b)).both ((z (q c c)).both ((z ((q b c).sub (rat 1))).both
  ((z (q b e)).both ((z (q c e)).both (isZeroV k p.left.left e).flip))))

def chartHit (p:Pr X Probe) (t:Pr X Directions):Pr X Bool:=
 let f:=Form.read p.left.right
 let d:=Form.read p.right
 let b:=Form.read t.left
 let c:=Form.read t.right.left
 let e:=Form.read t.right.right
 let sol:=fun w=>ask k.g p.left.left (Form.test f d w)
 (sol b).either (sol (Form.line f d b c e))
end
section
open FieldRect Pr WeierstrassCurve
variable {K:Type} [Field K] [NumberField K] (a:K)
 {X:Type} [Primcodable X] (k:Kit)

def FrameData (W:Affine K) (d:W.Aˣ) (t:Directions):=
 Frame (high W d) (decV a W t.1) (decV a W t.2.1) (decV a W t.2.2)
variable (p:Pr X Probe) (t:Pr X Directions) (x:X)
 (ha:Pres a (p.run x).1.1) (d:(ec a (p.run x).1).Aˣ)
 (hd:decV a _ (p.run x).2=d.val)
include ha hd
set_option maxHeartbeats 3000000 in

lemma ok_spec:(chartOk k p t).run x=true↔FrameData a _ d (t.run x) := by
 let W:=ec a (p.run x).1
 let P:=fun z:Pr X Vec=>decV a W (z.run x)
 let f:=Form.read p.left.right
 let m:=Form.read p.right
 have ev (r s:Pr X Vec) (u v:K):
   atXY a (Form.pairing f m (Form.read r) (Form.read s)) x u v=
    high W d (P r*P s) := by
  rw [Form.pairing_value a x u v W _ _ _ _ (read_curve a x p.left u v) d
   ((read_at a x p.right u v W).trans hd), read_at, read_at]
 have q (r s:Pr X Vec):=
  zero_spec k p.left.left (Form.pairing f m (Form.read r) (Form.read s)) x a ha _ (ev r s)
 have h1:=zero_spec k p.left.left
  ((Form.pairing f m (Form.read t.left) (Form.read t.right.left)).sub (rat 1))
  x a ha (high W d (P t.left*P t.right.left) - 1) (by
   intro u v; rw [sub_eval,ev,rat_eval,map_one])
 have he:=zeroV_spec a k p.left.left (Form.read t.right.right) x ha W (P t.right.right)
  (fun u v=>read_at a x t.right.right u v W)
 unfold chartOk
 simp only [both_run,flip_run]
 rw [q t.left t.left,q t.right.left t.right.left,h1,sub_eq_zero,q t.left t.right.right,
  q t.right.left t.right.right,he]
 rfl
set_option maxHeartbeats 3000000 in

lemma chart_spec (ht:FrameData a _ d (t.run x)):
  (chartHit k p t).run x=true↔∃ v, Fibre _ d v := by
 let W:=ec a (p.run x).1
 let f:=Form.read p.left.right
 let m:=Form.read p.right
 let b:=Form.read t.left
 let c:=Form.read t.right.left
 let e:=Form.read t.right.right
 have ev (w:Form X) (u v:K):
   atXY a (Form.test f m w) x u v=query W d (Form.value a x u v W w) v:=
  Form.test_value a x u v W _ _ _ (read_curve a x p.left u v) d
   ((read_at a x p.right u v W).trans hd)
 have hline (u v:K):
   Form.value a x u v W (Form.line f m b c e)=
    pencil (high W d) (decV a W (t.run x).1) (decV a W (t.run x).2.1)
     (decV a W (t.run x).2.2) u := by
  rw [Form.line_value a x u v W _ _ _ _ _ (read_curve a x p.left u v) d
   ((read_at a x p.right u v W).trans hd)]
  simp only [b,c,e,read_at,left_run,right_run]
 rw [fibre_chart W d ht,chartHit,either_run,ask_spec a k.g p.left.left x (k.hg K a _ ha),
  ask_spec a k.g p.left.left x (k.hg K a _ ha)]
 change (∃ u v, atXY a (Form.test f m b) x u v=0)∨
  (∃ u v, atXY a (Form.test f m (Form.line f m b c e)) x u v=0)↔_
 have hb (u v:K):Form.value a x u v W b=decV a W (t.run x).1:=
  read_at a x t.left u v W
 simp only [ev,hline,hb,exists_const]
 rfl
omit ha hd

def fibreCheck:Pr X Bool:=
 (conic k p).flip.either ((chartOk k p t).both (chartHit k p t).flip)
set_option maxHeartbeats 5000000 in

lemma empty_fibre (k:Kit) (z:Probe) (h:Pres a z.1.1)
  (m:(ec a z.1).Aˣ) (hm:decV a _ z.2=m.val):
  (∃ y, (fibreCheck k (arg:Pr (Probe×Directions) (Probe×Directions)).left
   arg.right).run (z,y)=true)↔¬∃ v, Fibre _ m v := by
 let W:=ec a z.1
 let l:Pr (Probe×Directions) Probe:=arg.left
 let r:Pr (Probe×Directions) Directions:=arg.right
 have htest (y:Directions):
   (fibreCheck k l r).run (z,y)=true↔
    ¬ Isotropic W m∨FrameData a W m y∧¬∃ v, Fibre W m v := by
  rw [fibreCheck,either_run,flip_run,conic_spec a k l (z,y) h m hm,both_run,
   ok_spec a k l r (z,y) h m hm,flip_run]
  exact or_congr_right (and_congr_right fun hf=>
   not_congr (chart_spec a k l r (z,y) h m hm hf))
 rw [show (∃ y, (fibreCheck k l r).run (z,y)=true)↔_ from exists_congr htest]
 constructor
 ·rintro ⟨y, hn | ⟨_,hn⟩⟩
  ·rintro ⟨v,s,_,he⟩
   have hu:=congrArg (coords W) he
   rw [coords_sub] at hu
   refine hn ⟨v,?_,?_⟩
   ·rintro rfl
    simpa using congrArg (fun t:K×K×K=>t.2.1) hu
   ·rw [high_apply,← sq,hu]
  ·exact hn
 ·intro hn
  by_cases hi:Isotropic W m
  ·obtain ⟨b,hb,hq⟩:=hi
   have:FiniteDimensional K W.A:=Module.Finite.of_basis
    (AdjoinRoot.powerBasis W.f_ne_zero).basis
   obtain ⟨c,e,he⟩:=frame_exists W.finrank_A (high_perfect W m) hb hq
   obtain ⟨i,rfl⟩:=decode_onto h W b
   obtain ⟨j,rfl⟩:=decode_onto h W c
   obtain ⟨u,rfl⟩:=decode_onto h W e
   exact ⟨(i,j,u),Or.inr ⟨he,hn⟩⟩
  ·exact ⟨default,Or.inl hi⟩
end
section
open FieldRect Pr WeierstrassCurve Polynomial
variable {K:Type} [Field K] [NumberField K] (a:K)
 {X:Type} [Primcodable X] (k:Kit)

def annihilates (p:Pr X Probe) (w:Pr X Vec):=
 (isZeroV k p.left.left (Form.read w)).flip.both
  (isZeroV k p.left.left (Form.mul (Form.read p.left.right) (Form.read p.right) (Form.read w)))

lemma annihilates_spec (p:Pr X Probe) (w:Pr X Vec) (x:X)
  (ha:Pres a (p.run x).1.1):
  (annihilates k p w).run x=true↔
   let W:=ec a (p.run x).1
   decV a W (w.run x)≠0∧decV a W (p.run x).2*decV a W (w.run x)=0 := by
 let W:=ec a (p.run x).1
 rw [annihilates,both_run,flip_run,
  zeroV_spec a k _ _ x ha W _ (fun u v=>read_at a x w u v W),
  zeroV_spec a k _ _ x ha W (decV a W (p.run x).2*decV a W (w.run x)) (by
   intro u v
   rw [Form.mul_value a x u v W _ _ _ (read_curve a x p.left u v),read_at,read_at]
   rfl)]
omit [NumberField K] in

lemma singular_witness (W:Affine K) (d:W.A) (hd:¬IsUnit d):
  ∃ v:W.A, v≠0∧d*v=0 := by
 have:FiniteDimensional K W.A:=Module.Finite.of_basis
  (AdjoinRoot.powerBasis W.f_ne_zero).basis
 by_contra! h
 have inj:Function.Injective (LinearMap.mul K W.A d):=
  (injective_iff_map_eq_zero _).mpr fun v hv=>by_contra fun hn=>h v hn hv
 obtain ⟨u,hu⟩:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj 1
 exact hd (IsUnit.of_mul_eq_one _ hu)

def pointTest (p:Pr X Probe) (r:Pr X A) (w:Pr X Vec):=
 let l:=p.left.left
 let f:=Form.read p.left.right
 let t:=Form.read w
 let d:=Form.read p.right
 let m:=Form.plus (Form.mul f d (Form.mul f t t)) (r.sca.neg,rat 1,rat 0)
 (zt k l (cubicP f r.sca)).flip.both (isZeroV k l m)

def sqrtTest (p:Pr X Probe) (r:Pr X A):=
 ask k.g p.left.left ((cubicP (Form.read p.left.right) r.sca).sub (Xp.pow 2))

lemma point_spec (p:Pr X Probe) (r:Pr X A) (w:Pr X Vec) (x:X)
  (ha:Pres a (p.run x).1.1):
  (pointTest k p r w).run x=true↔
   let W:=ec a (p.run x).1
   let t:=val a (r.run x)
   W.f.eval t≠0∧decV a W (p.run x).2*(decV a W (w.run x))^2=
    AdjoinRoot.mk W.f (C t - Polynomial.X) := by
 let W:=ec a (p.run x).1
 let t:=val a (r.run x)
 let D:=decV a W (p.run x).2
 let V:=decV a W (w.run x)
 unfold pointTest
 rw [both_run,flip_run,zero_spec k _ _ x a ha (W.f.eval t)
  (fun u v=>by rw [cubicP_spec,scalar_eval]; rfl)]
 rw [zeroV_spec a k _ _ x ha W (D*V^2 - AdjoinRoot.mk W.f (C t - Polynomial.X)) ?_]
 ·simp only [sub_eq_zero]
  rfl
 ·intro u v
  rw [Form.plus_value,Form.mul_value a x u v W _ _ _ (read_curve a x p.left u v),
   Form.mul_value a x u v W _ _ _ (read_curve a x p.left u v),read_at,read_at,sq,sub_eq_add_neg]
  congr 1
  apply (coords W).injective
  rw [Form.parts,map_neg,coords_sub]
  ext<;>simp [Form.view,t]

lemma sqrt_spec (p:Pr X Probe) (r:Pr X A) (x:X)
  (ha:Pres a (p.run x).1.1):
  (sqrtTest k p r).run x=true↔
   ∃ y:K, (ec a (p.run x).1).f.eval (val a (r.run x))=y^2 := by
 rw [sqrtTest,ask_spec a _ _ x (k.hg K a _ ha)]
 simp only [sub_eval,cubicP_spec,scalar_eval,eval_Xp,pow_eval,sub_eq_zero,exists_const,left_run]
omit [NumberField K] in

lemma square_transfer (W:Affine K) (d:W.Aˣ) (r:K) (v:W.A) (hr:W.f.eval r≠0)
  (he:(d:W.A)*v^2=AdjoinRoot.mk W.f (C r - Polynomial.X)):
  Ordinary W d↔∃ y:K, W.f.eval r=y^2 := by
 have h:=norm_linear W r
 rw [← he,map_mul,map_pow] at h
 constructor
 ·rintro ⟨⟨t,ht⟩,_⟩
  exact ⟨t*Algebra.norm K v,by rw [← h,ht,mul_pow]⟩
 ·rintro ⟨y,hy⟩
  have hn:Algebra.norm K v≠0:=fun hz=>hr (by rw [← h,hz]; ring)
  refine ⟨⟨y / Algebra.norm K v,?_⟩,r,v,hr,he⟩
  rw [div_pow,eq_div_iff (pow_ne_zero 2 hn),h,hy]
end

-- Search for a point or a certificate excluding the whole fibre.
section
open FieldRect Pr WeierstrassCurve

abbrev Evidence:=Directions×A×Vec
variable (k:Kit)

def wit:Pr (Probe×Evidence) Bool:=pointTest k arg.left arg.right.right.left
 arg.right.right.right

def refuse:Pr (Probe×Evidence) Bool:=
 ((fibreCheck k arg.left arg.right.left).either
  (annihilates k arg.left arg.right.right.right))
set_option maxHeartbeats 4000000 in

lemma decision (k:Kit):∃ alg:Pr Probe Bool, ∀ (K:Type) [Field K] [NumberField K] (a:K)
  (p:Probe), Pres a p.1.1→(ec a p.1).IsElliptic→
  ∀ d:(ec a p.1).Aˣ, decV a _ p.2=d.val→
   (alg.run p=true↔Ordinary _ d) := by
 classical
 let ok:=(adm k).pull (arg:Pr Probe Probe).left
 let test:=(wit k).either (refuse k)
 have total (p:Probe) (h:ok.run p=true):∃ w, test.run (p,w)=true := by
  obtain ⟨L,_,_,a,ha,_⟩:=model_exists k p.1 h
  let W:=ec a p.1
  let r:=decV a W p.2
  by_cases hd:IsUnit r
  ·by_cases hf:∃ v, Fibre W hd.unit v
   ·obtain ⟨v,x,hx,he⟩:=hf
    obtain ⟨s,rfl⟩:=val_onto a ha.2 x
    obtain ⟨t,rfl⟩:=decode_onto ha W v
    let w:Evidence:=(default,s,t)
    refine ⟨w,(either_run ..).mpr (Or.inl ?_)⟩
    exact (point_spec a k arg.left arg.right.right.left arg.right.right.right
     (p,w) ha).mpr ⟨hx,he⟩
   ·obtain ⟨dirs,ht⟩:=(empty_fibre a k p ha hd.unit rfl).mpr hf
    exact ⟨(dirs,[],default),(either_run ..).mpr (Or.inr ((either_run ..).mpr
     (Or.inl ht)))⟩
  ·obtain ⟨v,hv,hz⟩:=singular_witness W r hd
   obtain ⟨t,rfl⟩:=decode_onto ha W v
   let w:Evidence:=(default,[],t)
   exact ⟨w,(either_run ..).mpr (Or.inr ((either_run ..).mpr (Or.inr
    ((annihilates_spec a k arg.left arg.right.right.right (p,w) ha).mpr ⟨hv,hz⟩))))⟩
 obtain ⟨choose,hc⟩:=guarded ok test total
 let ans:=(wit k).both (sqrtTest k arg.left arg.right.right.left)
 refine ⟨ans.pull (arg.join choose),?_⟩
 intro K _ _ a p ha he d hd
 have h:=hc p ((admissible_iff k p.1 a ha).mpr he)
 let w:=choose.run p
 change ans.run (p,w)=true↔Ordinary _ d
 rw [both_run,sqrt_spec a k _ _ (p,w) ha]
 by_cases hw:(wit k).run (p,w)=true
 ·have ht:=(point_spec a k arg.left arg.right.right.left arg.right.right.right
   (p,w) ha).mp hw
  simp only [left_run,right_run,input_run] at ht
  change (ec a p.1).f.eval (val a w.2.1)≠0∧
   decV a (ec a p.1) p.2*decV a (ec a p.1) w.2.2^2=
    AdjoinRoot.mk (ec a p.1).f (Polynomial.C (val a w.2.1) - Polynomial.X) at ht
  rw [hd] at ht
  rw [and_iff_right hw,square_transfer _ _ _ _ ht.1 ht.2]
  rfl
 ·have hr:=((either_run ..).mp h).resolve_left hw
  have hn:¬ ∃ v, Fibre _ d v := by
   rcases (either_run ..).mp hr with hf|hz
   ·exact (empty_fibre a k p ha d hd).mp ⟨w.1,hf⟩
   ·have ht:=(annihilates_spec a k arg.left arg.right.right.right (p,w) ha).mp hz
    have hz':decV a (ec a p.1) p.2*decV a (ec a p.1) w.2.2=0:=ht.2
    rw [hd] at hz'
    exact (ht.1 (d.isUnit.mul_right_eq_zero.mp hz')).elim
  exact ⟨fun hv=>(hw hv.1).elim,fun ⟨_,x,v,hx,hv⟩=>(hn ⟨v,x,hx,hv⟩).elim⟩
end
section
open FieldRect Pr Polynomial

def plug (r:P) (c:A):P×P:=
 c.foldr (fun q t=>(atom [q]++times t.1 r,t.1++times t.2 r)) ([],[])

lemma plugC:Computable₂ plug := by
 open Computable in
  have cf:Computable (fun x:(P×A)×ℚ×P×P=>x.1.1):=fst.comp fst
  have ca:Computable (fun x:(P×A)×ℚ×P×P=>x.2.2.1):=fst.comp (snd.comp snd)
  have cb:Computable (fun x:(P×A)×ℚ×P×P=>x.2.2.2):=snd.comp (snd.comp snd)
  have cq:Computable (fun x:(P×A)×ℚ×P×P=>atom [x.2.1]):=
   atomC.comp (list_cons.comp (fst.comp snd) (const []))
  exact (foldC (l:=fun x:P×A=>x.2) (b:=fun x t=>
   (atom [t.1]++times t.2.1 x.1,t.2.1++times t.2.2 x.1)) snd (const ([],[]))
   ((list_append.comp cq (timesC.comp ca cf)).pair
    (list_append.comp ca (timesC.comp cb cf))).to₂).to₂
variable {X:Type} [Primcodable X] {K:Type} [Field K] [NumberField K]

lemma plug_eval (a:K) (r:P) (c:A) (u v:K):
  evalP a (plug r c).1 u v=val (evalP a r u v) c∧
  evalP a (plug r c).2 u v=aeval (evalP a r u v) (derivative (pol c)) := by
 induction c with
 | nil=>simp [plug,pol]
 | cons q c ih=>
  change evalP a (atom [q]++times (plug r c).1 r) u v=_∧
   evalP a ((plug r c).1++times (plug r c).2 r) u v=_
  rw [FieldRect.eval_add,eval_atom,val_cons,val_nil,eval_times,ih.1,val_cons,FieldRect.eval_add,ih.1,eval_times,ih.2]
  simp [pol_cons,derivative_mul,val,add_comm]

def applied (r:Pr X P) (c:Pr X A):Pr X P:=
 (⟨_,plugC.comp r.alg c.alg⟩:Pr X (P×P)).left

def jac (l:Pr X A):Pr X P:=
 (⟨_,plugC.comp (Computable.const (atom [0,1])) l.alg⟩:Pr X (P×P)).right
@[simp] lemma applied_spec (a:K) (r:Pr X P) (c:Pr X A) (x:X) (u v:K):
  atXY a (applied r c) x u v=val (atXY a r x u v) (c.run x):=
 (plug_eval ..).1
@[simp] lemma jac_spec (a:K) (l:Pr X A) (x:X) (u v:K):
  atXY a (jac l) x u v=aeval a (derivative (pol (l.run x))) := by
 have h:=(plug_eval a (atom [0,1]) (l.run x) u v).2
 rw [eval_atom,val_cons,val_cons,val_nil] at h
 simp only [map_zero,map_one,zero_mul,add_zero,one_mul,zero_add] at h
 exact h

def specialize (p:Pr X P):Pr X P:=
 ⟨_,substC.comp p.alg (Computable.const (atom [],atom []))⟩
@[simp] lemma specialize_spec (a:K) (p:Pr X P) (x:X) (u v:K):
  atXY a (specialize p) x u v=atXY a p x 0 0 := by
 change evalP a (substP (p.run x) (atom [],atom [])) u v=_
 rw [eval_subst,eval_atom,val_nil]
 rfl

def Represents (p:Pr Input A):=∀ (L:Type) [Field L] [NumberField L]
  (a:L) (l:A), Pres a l→∀ r:P, val a (p.run (l,r))=evalP a r 0 0

lemma represent (k:Kit):∃ p, Represents p := by
 let l:Pr (Input×A) A:=arg.left.left
 let t:=zt k l (arg.right.sca.sub (specialize arg.left.right))
 have ht {L:Type} [Field L] [NumberField L] (a:L) (s:Input) (ha:Pres a s.1) (w:A):
   t.run (s,w)=true↔val a w=evalP a s.2 0 0 := by
  rw [← sub_eq_zero (a:=val a w)]
  exact zero_spec k l (arg.right.sca.sub (specialize arg.left.right)) (s,w) a ha
   (val a w - evalP a s.2 0 0) (fun u v=>by
   rw [sub_eval,scalar_eval,specialize_spec]; rfl)
 have total (s:Input) (h:(k.legal.pull arg.left).run s=true):
   ∃ y, t.run (s,y)=true := by
  obtain ⟨L,_,_,a,ha⟩:=realization s.1 ((k.hl _).mp h)
  obtain ⟨y,hy⟩:=val_onto a ha.2 (evalP a s.2 0 0)
  exact ⟨y,(ht a s ha y).mpr hy⟩
 obtain ⟨p,hp⟩:=guarded (k.legal.pull arg.left) t total
 exact ⟨p,fun _ _ _ a s ha r=>(ht a (s,r) ha _).mp
  (hp (s,r) ((k.hl _).mpr (legal_of ha)))⟩
variable (k:Kit)

def toCode (p:Pr Input A) (l:Pr X A) (r:Pr X P):=p.pull (l.join r)

def vectorCode (p:Pr Input A) (l:Pr X A) (v:Form X):=
 (toCode p l v.1).join ((toCode p l v.2.1).join (toCode p l v.2.2))

lemma vector_spec {p:Pr Input A} (hp:Represents p) (l:Pr X A)
  (v:Form X) (x:X) (a:K) (ha:Pres a (l.run x))
  (W:WeierstrassCurve.Affine K):
  decV a W ((vectorCode p l v).run x)=Form.value a x 0 0 W v := by
 simp only [vectorCode,toCode,decV,join_run,pull_run,hp K a _ ha,Form.value,Form.view,atXY]
end

-- Certify surjectivity onto a product by isolating the individual factors.
section
open FieldRect Pr WeierstrassCurve Polynomial NumberField
variable {K:Type} [Field K] [NumberField K]

def genBasis (a:K) {l:A} (ha:Pres a l):=
 PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral a) ha.2

lemma dim_eq {a:K} {l:A} (ha:Pres a l):
  Module.finrank ℚ K=(pol l).natDegree := by
 rw [← ha.1,(genBasis a ha).finrank]
 rfl

lemma integral_gen (K:Type) [Field K] [NumberField K]:
  ∃ a:K, IsIntegral ℤ a∧Algebra.adjoin ℚ ({a}:Set K)=⊤ := by
 classical
 let p:=Field.powerBasisOfFiniteOfSeparable ℚ K
 obtain ⟨m,hm,h⟩:=clear ({p.gen}:Finset K)
 refine ⟨(m:K)*p.gen,h p.gen (by simp),p.adjoin_eq_top_of_gen_mem_adjoin ?_⟩
 have hi:=Algebra.subset_adjoin (R:=ℚ)
  (Set.mem_singleton ((m:K)*p.gen))
 have ht:=(Algebra.adjoin ℚ ({(m:K)*p.gen}:Set K)).mul_mem
  ((Algebra.adjoin ℚ _).algebraMap_mem ((m:ℚ)⁻¹)) hi
 rwa [map_inv₀,map_natCast,inv_mul_cancel_left₀ (by exact_mod_cast hm.ne':(m:K)≠0)] at ht

lemma gen_weight (p:PowerBasis ℚ K) (h:IsIntegral ℤ p.gen):
  weight p≠0∧IsIntegral ℤ (weight p) := by
 have h0:=Algebra.discr_not_zero_of_basis ℚ p.basis
 rw [Algebra.discr_powerBasis_eq_norm ℚ p] at h0
 constructor
 ·intro e
  rw [show aeval p.gen (minpoly ℚ p.gen).derivative=weight p by rfl,e,
   Algebra.norm_zero,mul_zero] at h0
  exact h0 rfl
 ·rw [weight,minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h,derivative_map,aeval_map_algebraMap]
  generalize (minpoly ℤ p.gen).derivative=q
  induction q using Polynomial.induction_on' with
  | add _ _ h₁ h₂=>rw [map_add]; exact h₁.add h₂
  | monomial n z=>
   rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C]
   exact (isIntegral_algebraMap).mul (h.pow _)
variable {ι:Type} [Fintype ι] (F:ι→Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
variable (W:Affine K) (φ:∀ i, W.A→+*F i)

def splitMap:W.A→+*(∀ i, F i):=RingHom.pi φ

lemma surj_of_spikes (g:∀ i, F i)
  (hg:∀ i, Algebra.adjoin ℚ ({g i}:Set (F i))=⊤)
  (c t:ι→W.A) (hc:∀ i, φ i (c i)=1) (hz:∀ i j, i≠j→φ j (c i)=0)
  (ht:∀ i, φ i (t i)=g i):Function.Surjective (splitMap F W φ) := by
 classical
 intro v
 have h (i:ι):∃ p:Polynomial ℚ, aeval (g i) p=v i := by
  have hh:=hg i
  rw [Algebra.adjoin_singleton_eq_range_aeval,AlgHom.range_eq_top] at hh
  exact hh (v i)
 choose p hp using h
 refine ⟨∑ i, c i*aeval (t i) (p i),funext fun j=>?_⟩
 change φ j (∑ i, c i*aeval (t i) (p i))=v j
 rw [map_sum,Finset.sum_eq_single j]
 ·rw [map_mul,hc,one_mul]
  change (φ j).toRatAlgHom (aeval (t j) (p j))=_
  rw [← aeval_algHom_apply,RingHom.toRatAlgHom_apply,ht,hp]
 ·intro i _ hij
  rw [map_mul,hz i j hij,zero_mul]
 ·simp

lemma dimA:
  Module.finrank ℚ W.A=Module.finrank ℚ K*3 := by
 have:FiniteDimensional K W.A:=Module.Finite.of_basis
  (AdjoinRoot.powerBasis W.f_ne_zero).basis
 rw [← Module.finrank_mul_finrank ℚ K W.A,W.finrank_A]

lemma iso_of_spikes (g:∀ i, F i)
  (hg:∀ i, Algebra.adjoin ℚ ({g i}:Set (F i))=⊤)
  (c t:ι→W.A) (hc:∀ i, φ i (c i)=1) (hz:∀ i j, i≠j→φ j (c i)=0)
  (ht:∀ i, φ i (t i)=g i) (hr:∑ i, Module.finrank ℚ (F i)=Module.finrank ℚ K*3):
  Function.Bijective (splitMap F W φ) := by
 have:FiniteDimensional K W.A:=Module.Finite.of_basis
  (AdjoinRoot.powerBasis W.f_ne_zero).basis
 have:FiniteDimensional ℚ W.A:=Module.Finite.trans K _
 have hs:=surj_of_spikes F W φ g hg c t hc hz ht
 have hm:Module.finrank ℚ W.A=Module.finrank ℚ (∀ i, F i) := by
  rw [Module.finrank_pi_fintype,hr,dimA]
 exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
  (f:=(splitMap F W φ).toRatAlgHom.toLinearMap) hm).mpr hs,hs⟩
end
section
open FieldRect Pr WeierstrassCurve Polynomial NumberField

structure Engine extends Kit where
 convertP:Pr Input A
 hc:Represents convertP
 invert:Pr (A×A) A
 iv:∀ (K:Type) [Field K] [NumberField K] (a:K) (l:A), Pres a l→
  ∀ x:A, val a x≠0→val a (invert.run (l,x))=(val a x)⁻¹

lemma engine (k:Kit):Nonempty Engine := by
 obtain ⟨p,hp⟩:=represent k
 obtain ⟨f,cf,hf⟩:=Conjectures.CenterManuscripts.FieldPowerInverse
 refine ⟨⟨k,p,hp,⟨f,cf⟩,?_⟩⟩
 intro K _ _ a l ha x hx
 exact (inv_eq_of_mul_eq_one_right (hf K a l ha x hx).1).symm

abbrev Row:=A×A×A×Vec×Vec×ℕ×ℕ

abbrev Rows:=List Row

def alpha {L:Type} [Field L] [NumberField L] (b:L) (r:Row):=val b r.2.1

def tau {L:Type} [Field L] [NumberField L] (b:L) (r:Row):=val b r.2.2.1

def Nrow (r:Row):=r.2.2.2.2.2.1

def Mrow (r:Row):=r.2.2.2.2.2.2

def Drow (r:Row):=Mrow r^(pol r.1).natDegree

def oneRow (r:Row):=r.2.2.2.1

def genRow (r:Row):=r.2.2.2.2.1
variable {X:Type} [Primcodable X] {L:Type} [Field L] [NumberField L] (b:L)
 (k:Engine)

def number (n:Pr X ℕ):Pr X P:=
 (Pr.cons (⟨_,int_rat.to_comp.comp
  (HilbertSingularDecisionAux.primrec_int_ofNat.to_comp.comp n.alg)⟩:Pr X ℚ)
  (lit [])).sca
@[simp] lemma number_eval (n:Pr X ℕ) (x:X) (u v:L):
  atXY b (number n) x u v=(n.run x:L) := by
 change evalP b (atom [((n.run x:ℤ):ℚ)]) u v=_
 simp [val_cons]

def checkInt (l:Pr X A) (r:Pr X P):=
 k.integer.pull (l.join (toCode k.convertP l r))

def reciprocal (l:Pr X A) (r:Pr X P):=
 (k.invert.pull (l.join (toCode k.convertP l r))).sca

lemma checkInt_spec (l:Pr X A) (r:Pr X P) (x:X)
  (ha:Pres b (l.run x)):
  (checkInt k l r).run x=true↔IsIntegral ℤ (atXY b r x 0 0) := by
 rw [checkInt,pull_run,join_run,k.hi L b _ ha,toCode,pull_run,join_run,k.hc L b _ ha]
 rfl

lemma reciprocal_eval (l:Pr X A) (r:Pr X P) (x:X)
  (ha:Pres b (l.run x)) (h:atXY b r x 0 0≠0) (u v:L):
  atXY b (reciprocal k l r) x u v=(atXY b r x 0 0)⁻¹ := by
 have he:val b ((toCode k.convertP l r).run x)=atXY b r x 0 0:=k.hc L b _ ha _
 rw [reciprocal,scalar_eval,pull_run,join_run,k.iv L b _ ha _ (he.trans_ne h),he]

def inC (r:Pr X Row) (t:Pr X Vec):=
 let a:=r.right.left.sca
 let z:=r.right.right.left.sca
 ((applied a t.left).plus ((applied a t.right.left).mul z)).plus
  ((applied a t.right.right).mul (z.pow 2))

def valC (r:Row) (t:Vec):=
 val (alpha b r) t.1+val (alpha b r) t.2.1*tau b r+
  val (alpha b r) t.2.2*tau b r^2
@[simp] lemma component_eval (r:Pr X Row) (t:Pr X Vec) (x:X) (u v:L):
  atXY b (inC r t) x u v=valC b (r.run x) (t.run x) := by
 simp [inC,alpha,tau,valC]

def localA (s:Base) (r:Row):=3*tau b r+val (alpha b r) s.2.1

def localB (s:Base) (r:Row):=3*tau b r^2+
 2*val (alpha b r) s.2.1*tau b r+val (alpha b r) s.2.2.1

def localOK (s:Base) (r:Row):=
 val (alpha b r) s.1=0∧(ec (alpha b r) s).f.eval (tau b r)=0∧
  Good (localA b s r) (localB b s r) (Nrow r)∧IsIntegral ℤ b∧
  IsIntegral ℤ (aeval b (derivative (pol r.1)))∧0 < Mrow r∧
  IsIntegral ℤ ((Mrow r:L) / aeval b (derivative (pol r.1)))

def rowForm (r:Pr X Row) (s:Pr X Base):Form X:=
 let a:=r.right.left.sca
 (applied a s.right.left,applied a s.right.right.left,applied a s.right.right.right)

def testRow (s:Pr X Base) (r:Pr X Row):Pr X Bool:=
 let l:=r.left
 let a:=r.right.left.sca
 let t:=r.right.right.left.sca
 let n:=r.right.right.right.right.right.left
 let m:=r.right.right.right.right.right.right
 let f:=rowForm r s
 let h:=((rat 3).mul t).plus f.1
 let i:=(((rat 3).mul (t.pow 2)).plus (((rat 2).mul f.1).mul t)).plus f.2.1
 let z:=zt k.toKit l
 let it:=checkInt k l
 let c:=fun w=>it ((number n).mul w)
 let u:=((z (number n)).flip).both ((z i).flip.both
  ((c h).both ((c i).both (c (reciprocal k l i)))))
 let w:=(it (lit (atom [0,1]))).both ((it (jac l)).both
  ((z (number m)).flip.both (it ((number m).mul (reciprocal k l (jac l))))))
 (k.legal.pull l).both ((z (applied a s.left)).both ((z (cubicP f t)).both (u.both w)))

lemma jac_ne (r:Row) (hb:Pres b r.1):
  aeval b (derivative (pol r.1))≠0 := by
 rw [← hb.1]
 have h:=Algebra.discr_not_zero_of_basis ℚ (genBasis b hb).basis
 rw [Algebra.discr_powerBasis_eq_norm ℚ (genBasis b hb)] at h
 intro e
 have he:weight (genBasis b hb)=0:=e
 unfold weight at he
 rw [he,Algebra.norm_zero,mul_zero] at h
 exact h rfl
end
section
open FieldRect Pr WeierstrassCurve NumberField Polynomial
variable {L:Type} [Field L] [NumberField L] (b:L) (k:Engine)
 {X:Type} [Primcodable X]
set_option maxHeartbeats 6000000 in

lemma row_spec (s:Pr X Base) (r:Pr X Row) (x:X)
  (hb:Pres b (r.run x).1):
  (testRow k s r).run x=true↔localOK b (s.run x) (r.run x) := by
 let l:=r.left
 let a:=r.right.left.sca
 let t:=r.right.right.left.sca
 let n:=r.right.right.right.right.right.left
 let m:=r.right.right.right.right.right.right
 let f:=rowForm r s
 let h:=((rat 3).mul t).plus f.1
 let i:=(((rat 3).mul (t.pow 2)).plus (((rat 2).mul f.1).mul t)).plus f.2.1
 have z (p:Pr X P) (v:L) (e:∀ u w, atXY b p x u w=v):=
  zero_spec k.toKit l p x b hb v e
 have e₁:=z (applied a s.left) (val (alpha b (r.run x)) (s.run x).1)
  (fun _ _=>by simp [a,alpha])
 have e₂:=z (cubicP f t) ((ec (alpha b (r.run x)) (s.run x)).f.eval (tau b (r.run x)))
  (fun _ _=>by simp [cubicP,f,t,rowForm,ec,alpha,tau])
 have eh (u v:L):atXY b h x u v=localA b (s.run x) (r.run x) := by
  norm_num [h,t,f,localA,rowForm,alpha,tau]
 have ei (u v:L):atXY b i x u v=localB b (s.run x) (r.run x) := by
  norm_num [i,t,f,localB,rowForm,alpha,tau]
 have en:=z (number n) (Nrow (r.run x):L) (fun _ _=>by rw [number_eval]; rfl)
 have em:=z (number m) (Mrow (r.run x):L) (fun _ _=>by rw [number_eval]; rfl)
 have ht:k.legal.run (l.run x)=true:=(k.hl _).mpr (legal_of hb)
 have der:atXY b (jac l) x 0 0≠0 := by rw [jac_spec]; exact jac_ne b _ hb
 have litgen:atXY b (lit (atom [0,1])) x 0 0=b := by simp [atXY,val_cons]
 unfold testRow
 simp only [both_run,flip_run]
 rw [pull_run,ht,e₁,e₂,en,z i _ ei,em]
 have ic (p:Pr X P):=checkInt_spec b k r.left p x hb
 rw [ic,ic,ic,ic,ic,ic]
 simp only [true_and,mul_eval,number_eval,litgen,Nat.cast_eq_zero,
  localOK,Good, Nat.pos_iff_ne_zero,div_eq_mul_inv]
 rw [eh,ei,reciprocal_eval b k r.left (jac r.left) x hb der,jac_spec]
 by_cases h0:localB b (s.run x) (r.run x)=0
 ·simp [h0]
 ·have hn:atXY b i x 0 0≠0:=(ei _ _).trans_ne h0
  rw [reciprocal_eval b k l i x hb hn,ei]
  rfl

lemma row_legal (s:Pr X Base) (r:Pr X Row) (x:X)
  (h:(testRow k s r).run x=true):Legal (r.run x).1:=
 (k.hl _).mp ((both_run ..).mp h).1

lemma row_discr (r:Row) (s:Base) (hb:Pres b r.1) (h:localOK b s r):
  |discr L|≤(Drow r:ℤ) := by
 obtain ⟨_,_,_,ht,hw,hm,hc⟩:=h
 have e:weight (genBasis b hb)=aeval b (derivative (pol r.1)) := by
  rw [weight,genBasis,PowerBasis.ofAdjoinEqTop_gen,hb.1]
 rw [Drow,← dim_eq hb]
 exact disc_bound (genBasis b hb) ht (e.symm ▸ hw) _ hm (by rw [e]; exact hc)
end
section
open FieldRect Pr WeierstrassCurve Polynomial NumberField
variable {K L:Type} [Field K] [NumberField K] [Field L] [NumberField L]

lemma val_map (ψ:K→+*L) (a:K) (v:A):ψ (val a v)=val (ψ a) v := by
 change ψ.toRatAlgHom (aeval a (pol v))=_
 rw [← aeval_algHom_apply]
 rfl

lemma map_form (W:Affine K) (φ:W.A→+*L) (a:K) (v:Vec):
  φ (decV a W v)=val (embed W φ a) v.1+
   val (embed W φ a) v.2.1*φ (theta W)+
   val (embed W φ a) v.2.2*φ (theta W)^2 := by
 change φ (val a v.1•(1:W.A)+val a v.2.1•theta W+val a v.2.2•theta W^2)=_
 simp only [Algebra.smul_def,mul_one,map_add,map_mul,map_pow]
 rw [← val_map,← val_map,← val_map]
 rfl

def Matches (a:K) (s:Base) (b:L) (r:Row) (φ:(ec a s).A→+*L):=
 embed (ec a s) φ a=alpha b r∧φ (theta (ec a s))=tau b r

lemma matches_eval {a:K} {s:Base} {b:L} {r:Row} {φ:(ec a s).A→+*L}
  (h:Matches a s b r φ) (v:Vec):
  φ (decV a (ec a s) v)=valC b r v := by
 rw [map_form,h.1,h.2]; rfl

lemma matches_slopes {a:K} {s:Base} {b:L} {r:Row} {φ:(ec a s).A→+*L}
  (h:Matches a s b r φ):
  slopeA (ec a s) φ=localA b s r∧slopeB (ec a s) φ=localB b s r := by
 let W:=ec a s
 have ea:embed W φ W.a₂=val (alpha b r) s.2.1 := by
  change embed (ec a s) φ (val a _)=_
  rw [val_map,h.1]
 have eb:embed W φ W.a₄=val (alpha b r) s.2.2.1 := by
  change embed (ec a s) φ (val a _)=_
  rw [val_map,h.1]
 exact ⟨by unfold slopeA; rw [h.2,ea]; rfl,by unfold slopeB; rw [h.2,ea,eb]; rfl⟩

lemma make_map (a:K) (s:Base) (ha:Pres a s.1) (b:L) (r:Row)
  (h:localOK b s r):∃ φ, Matches a s b r φ := by
 let W:=ec a s
 have e:aeval (alpha b r) (minpoly ℚ (genBasis a ha).gen)=0 := by
  rw [genBasis,PowerBasis.ofAdjoinEqTop_gen,ha.1]
  exact h.1
 let ψ:=(genBasis a ha).lift (alpha b r) e
 have he:ψ a=alpha b r:=(genBasis a ha).lift_gen _ e
 have eval (v:A):ψ.toRingHom (val a v)=val (alpha b r) v := by
  rw [val_map,AlgHom.toRingHom_eq_coe]
  exact congrArg (fun x=>val x v) he
 have ht:W.f.eval₂ ψ.toRingHom (tau b r)=0 := by
  have hz:=h.2.1
  rw [Affine.eval_f] at hz
  simp only [Affine.f,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
  change tau b r^3+ψ.toRingHom (val a s.2.1)*tau b r^2+
   ψ.toRingHom (val a s.2.2.1)*tau b r+ψ.toRingHom (val a s.2.2.2)=0
  rw [eval,eval,eval]
  exact hz
 refine ⟨AdjoinRoot.lift ψ.toRingHom (tau b r) ht,?_,AdjoinRoot.lift_root ..⟩
 change AdjoinRoot.lift ψ.toRingHom (tau b r) ht (AdjoinRoot.of W.f a)=_
 rw [AdjoinRoot.lift_of]
 exact he

lemma make_row (a:K) (s:Base) (ha:Pres a s.1)
  (hell:(ec a s).IsElliptic) (φ:(ec a s).A→+*L) (v:Vec) (w:L→Vec):
  ∃ (b:L) (r:Row), Pres b r.1∧Matches a s b r φ∧
   localOK b s r∧oneRow r=v∧genRow r=w b := by
 classical
 let W:=ec a s
 have:=normal a s
 obtain ⟨b,hb,ht⟩:=integral_gen L
 obtain ⟨l,hl⟩:=pol_onto (minpoly ℚ b)
 have hpr:Pres b l:=⟨hl.symm,ht⟩
 obtain ⟨c,hc⟩:=val_onto b ht (embed W φ a)
 obtain ⟨d,hd⟩:=val_onto b ht (φ (theta W))
 obtain ⟨N,hN⟩:=good_exists (slopeA W φ) (slopeB W φ) (slopeB_ne W φ)
 let t:=aeval b (derivative (pol l))
 obtain ⟨m,hm,hm'⟩:=clear ({t⁻¹}:Finset L)
 let r:Row:=(l,c,d,v,w b,N,m)
 have h:Matches a s b r φ:=⟨hc.symm,hd.symm⟩
 have es:=matches_slopes h
 refine ⟨b,r,hpr,h,⟨?_,?_,?_,hb,?_,hm,?_⟩,rfl,rfl⟩
 ·rw [← h.1,← val_map]
  simp only [val,← ha.1,minpoly.aeval,map_zero]
 ·rw [Affine.eval_f,← h.2]
  change φ (theta W)^3+val (alpha b r) s.2.1*φ (theta W)^2+
   val (alpha b r) s.2.2.1*φ (theta W)+val (alpha b r) s.2.2.2=0
  rw [← h.1,← val_map,← val_map,← val_map]
  exact root_image W φ
 ·rw [← es.1,← es.2]; exact hN
 ·have hw:=(gen_weight (genBasis b hpr) hb).2
  rw [weight,genBasis,PowerBasis.ofAdjoinEqTop_gen,hpr.1] at hw
  exact hw
 ·rw [div_eq_mul_inv]; exact hm' t⁻¹ (by simp)
end
section
open FieldRect Pr WeierstrassCurve NumberField Polynomial
variable {X:Type} [Primcodable X] {Y:Type} [Primcodable Y]
variable (k:Engine)

def allIdx (n:Pr X ℕ) (p:Pr (X×ℕ) Bool):=n.indices.every p

lemma allIdx_spec (n:Pr X ℕ) (p:Pr (X×ℕ) Bool) (x:X):
  (allIdx n p).run x=true↔∀ i:Fin (n.run x), p.run (x,i.val)=true := by
 rw [allIdx,every_run]
 exact ⟨fun h i=>h _ (List.mem_range.mpr i.isLt),
  fun h i hi=>h ⟨i,List.mem_range.mp hi⟩⟩

def testEq (x y:Pr X ℕ):Pr X Bool:=
 ⟨_,Primrec.eq.decide.to_comp.comp x.alg y.alg⟩
@[simp] lemma testEq_spec (u v:Pr X ℕ) (x:X):
  (testEq u v).run x=true↔u.run x=v.run x:=decide_eq_true_iff

def totalDegree (l:Pr X Rows):Pr X ℕ:=
 let ns:=l.map (k.degree.pull arg.right.left)
 ⟨_,(Primrec.list_sum Primrec.id).to_comp.comp ns.alg⟩

def idx (rs:Rows) (i:Fin rs.length):Row:=rs.getD i.val default

lemma deg_sum (l:Pr X Rows) (x:X):
  (totalDegree k l).run x=∑ i:Fin (l.run x).length, (pol (idx (l.run x) i).1).natDegree := by
 change ((l.run x).map (fun r=>k.degree.run r.1)).sum=_
 rw [← List.sum_ofFn]
 congr 1
 apply List.ext_getElem
 ·simp
 ·intro i hi hi'
  simp [idx,List.getD_eq_getElem?_getD,k.hdeg]

def spike (s:Pr X Row) (r:Pr X Row) (i j:Pr X ℕ):=
 let l:=r.left
 let v:=s.right.right.right.left
 let w:=r.right.right.right.right.left
 let z:=zt k.toKit l
 let e:=(testEq i j).branch (rat 1) (rat 0)
 (z ((inC r v).sub e)).both
  (z ((inC r w).sub (lit (atom [0,1]))))

lemma spike_spec {L:Type} [Field L] [NumberField L] (b:L) (s r:Pr X Row)
  (i j:Pr X ℕ) (x:X) (h:Pres b (r.run x).1):
  (spike k s r i j).run x=true↔
   valC b (r.run x) (oneRow (s.run x))=(if i.run x=j.run x then 1 else 0)∧
   valC b (r.run x) (genRow (r.run x))=b := by
 let e:=(testEq i j).branch (rat 1) (rat 0)
 have hp (u v:L):atXY b e x u v=if i.run x=j.run x then 1 else 0 := by
  by_cases he:i.run x=j.run x
  ·simp [e,branch,atXY,he,rat,val_cons]
  ·simp [e,branch,atXY,he,rat,val_cons]
 have hq (u v:L):atXY b (lit (atom [0,1])) x u v=b := by simp [atXY,val_cons]
 rw [spike,both_run]
 refine and_congr ?_ ?_
 ·refine (zero_spec k.toKit r.left _ x b h
   (valC b (r.run x) (oneRow (s.run x)) - (if i.run x=j.run x then 1 else 0))
   ?_).trans sub_eq_zero
  intro u v; rw [sub_eval,component_eval,hp]; rfl
 ·refine (zero_spec k.toKit r.left _ x b h
   (valC b (r.run x) (genRow (r.run x)) - b) ?_).trans sub_eq_zero
  intro u v; rw [sub_eval,component_eval,hq]; rfl

abbrev Packet:=Base×Rows

def validate:Pr Packet Bool:=
 let b:Pr Packet Base:=arg.left
 let rs:Pr Packet Rows:=arg.right
 let n:=rs.length
 let r:Pr (Packet×ℕ) Row:=rs.up.get arg.right
 let row:=testRow k b.up r
 let col:=allIdx n.up (spike k (rs.up.up.get arg.right) r.up arg.right arg.left.right)
 let d:=k.degree.pull b.left
 let h:Pr Packet ℕ:=⟨_,Primrec.nat_mul.to_comp.comp d.alg (Computable.const 3)⟩
 (testEq (totalDegree k rs) h).both (allIdx n (row.both col))

def Verified (s:Base) (rs:Rows):=
 (∑ i:Fin rs.length, (pol (idx rs i).1).natDegree)=(pol s.1).natDegree*3∧
  ∀ j:Fin rs.length,
   (testRow k (lit s) (lit (idx rs j)):Pr Unit Bool).run ()=true∧
    ∀ i:Fin rs.length,
     (spike k (lit (idx rs i)) (lit (idx rs j)) (lit i.val) (lit j.val):
      Pr Unit Bool).run ()=true

lemma validate_spec (s:Base) (rs:Rows):
  (validate k).run (s,rs)=true↔Verified k s rs := by
 rw [validate,both_run,testEq_spec,deg_sum,allIdx_spec]
 refine and_congr ?_ (forall_congr' fun j=>?_)
 ·change (_=k.degree.run s.1*3)↔_
  rw [k.hdeg]; rfl
 ·rw [both_run,allIdx_spec]
  rfl
end

-- The dimension sum turns the certified surjection into an isomorphism.
section
open FieldRect Pr WeierstrassCurve NumberField Polynomial
variable {K:Type} [Field K] [NumberField K]
 (a:K) (s:Base) (k:Engine)

def Atlas (rs:Rows):=
 ∃ (F:Fin rs.length→Type) (_:∀ i, Field (F i)) (_:∀ i, NumberField (F i))
  (b:∀ i, F i) (e:(ec a s).A ≃+*(∀ i, F i)),
  ∀ i, Pres (b i) (idx rs i).1∧localOK (b i) s (idx rs i)∧
   Matches a s (b i) (idx rs i) (projection (ec a s) F e i)
set_option maxHeartbeats 4000000 in

lemma validate_sound (ha:Pres a s.1) (rs:Rows) (v:Verified k s rs):
  Atlas a s rs := by
 classical
 let W:=ec a s
 have real (i:Fin rs.length):
   ∃ (L:Type) (_:Field L) (_:NumberField L) (b:L), Pres b (idx rs i).1:=
  realization _ (row_legal k (lit s) (lit (idx rs i)) () (v.2 i).1)
 choose F fld nf b hb using real
 have ho (i:Fin rs.length):localOK (b i) s (idx rs i):=
  (row_spec (b i) k (lit s) (lit (idx rs i)) () (hb i)).mp (v.2 i).1
 choose φ hφ using fun i=>make_map a s ha (b i) (idx rs i) (ho i)
 let c:=fun i=>decV a W (oneRow (idx rs i))
 let t:=fun i=>decV a W (genRow (idx rs i))
 have spikes (i j:Fin rs.length):
   φ j (c i)=(if i.val=j.val then 1 else 0)∧φ j (t j)=b j := by
  unfold c t W
  rw [matches_eval (hφ j),matches_eval (hφ j)]
  exact (spike_spec k (b j) (lit (idx rs i)) (lit (idx rs j))
   (lit i.val) (lit j.val) () (hb j)).mp ((v.2 j).2 i)
 have dim:∑ i, Module.finrank ℚ (F i)=Module.finrank ℚ K*3 := by
  rw [dim_eq ha,← v.1]
  exact Finset.sum_congr rfl (fun i _=>dim_eq (hb i))
 have bij:=iso_of_spikes F W φ b (fun i=>(hb i).2) c t
  (fun i=>by simpa using (spikes i i).1)
  (fun i j h=>by simpa [show i.val≠j.val from mt Fin.ext h] using (spikes i j).1)
  (fun i=>(spikes i i).2) dim
 exact ⟨F,fld,nf,b,RingEquiv.ofBijective _ bij,fun i=>⟨hb i,ho i,hφ i⟩⟩

lemma split_exists (he:(ec a s).IsElliptic):
  ∃ (n:ℕ) (F:Fin n→Type) (_:∀ i, Field (F i)) (_:∀ i, NumberField (F i)),
   Nonempty ((ec a s).A ≃+*(∀ i, F i)) := by
 classical
 let W:=ec a s
 have:=normal a s
 have:=Polynomial.Factors.finite W.f_ne_zero
 let _:=Fintype.ofFinite W.f.Factors
 let L:=fun p:W.f.Factors=>AdjoinRoot (p:K[X])
 have nf (p:W.f.Factors):NumberField (L p):=NumberField.of_module_finite K _
 let i:=Fintype.equivFin W.f.Factors
 let f:=(AdjoinRoot.equivPiFactors W.f_ne_zero W.squarefree_f).toRingEquiv
 exact ⟨_,fun j=>L (i.symm j),inferInstance,fun j=>nf (i.symm j),
  ⟨f.trans (RingEquiv.piCongrLeft' L i)⟩⟩
set_option maxHeartbeats 6000000 in

lemma validate_total (ha:Pres a s.1) (he:(ec a s).IsElliptic):
  ∃ rs, Verified k s rs := by
 classical
 let W:=ec a s
 obtain ⟨n,F,_,_,⟨e⟩⟩:=split_exists a s he
 let φ:=projection W F e
 have span (i:Fin n) (z:F i):∃ u, e (decV a W u)=Pi.single i z:=
  (e.surjective.comp (decode_onto ha W)) (Pi.single i z)
 choose c hc using span
 choose b r hb hm ho h1 ht using fun i=>
  make_row a s ha he (φ i) (c i 1) (c i)
 have key (i j:Fin n):
   valC (b j) (r j) (oneRow (r i))=(if i.val=j.val then 1 else 0)∧
   valC (b j) (r j) (genRow (r j))=b j := by
  rw [h1,ht,← matches_eval (hm j),← matches_eval (hm j)]
  change e (decV a W (c i 1)) j=_∧e (decV a W (c j (b j))) j=_
  rw [hc,hc,Pi.single_eq_same]
  by_cases h:i=j
  ·subst i; simp
  ·simp [Pi.single_eq_of_ne (Ne.symm h),show i.val≠j.val from mt Fin.ext h]
 have dim:(∑ i, (pol (r i).1).natDegree)=(pol s.1).natDegree*3 := by
  have:FiniteDimensional K W.A:=Module.Finite.of_basis (AdjoinRoot.powerBasis W.f_ne_zero).basis
  have:FiniteDimensional ℚ W.A:=Module.Finite.trans K _
  rw [← dim_eq ha,← dimA W, e.toRatAlgEquiv.toLinearEquiv.finrank_eq,
   Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl (fun i _=>(dim_eq (hb i)).symm)
 let rs:=List.ofFn r
 let u:Fin rs.length ≃ Fin n:=finCongr (List.length_ofFn)
 have hr (i:Fin rs.length):idx rs i=r (u i) := by
  simp [idx,rs,List.getD_eq_getElem?_getD,show i.val < n by simpa [rs] using i.isLt,u]
  rfl
 refine ⟨rs,?_,?_⟩
 ·rw [← dim]
  exact Fintype.sum_equiv u _ _ (fun i=>by rw [hr])
 ·intro j
  rw [hr]
  refine ⟨(row_spec (b (u j)) k _ _ _ (hb (u j))).mpr (ho _),fun i=>?_⟩
  rw [hr]
  exact (spike_spec k (b (u j)) _ _ _ _ _ (hb (u j))).mpr (key (u i) (u j))

lemma split_algorithm (k:Engine):∃ f:Pr Base Rows,
  ∀ (K:Type) [Field K] [NumberField K] (a:K) (s:Base), Pres a s.1→
   (ec a s).IsElliptic→Atlas a s (f.run s) := by
 have ex (s:Base) (h:(adm k.toKit).run s=true):
   ∃ rs, (validate k).run (s,rs)=true := by
  obtain ⟨L,_,_,b,hb,he⟩:=model_exists k.toKit s h
  obtain ⟨rs,hr⟩:=validate_total b s k hb he
  exact ⟨rs,(validate_spec k s rs).mpr hr⟩
 obtain ⟨f,hf⟩:=guarded _ _ ex
 exact ⟨f,fun _ _ _ a s ha he=>validate_sound a s k ha _ ((validate_spec ..).mp
  (hf s ((admissible_iff k.toKit s a ha).mpr he)))⟩
end
section
open FieldRect Pr WeierstrassCurve NumberField Polynomial

def expNat {X:Type} [Primcodable X] (m n:Pr X ℕ):Pr X ℕ:=
 let h:Primrec₂ ((·^·):ℕ→ℕ→ℕ):=Primrec₂.unpaired'.1 Nat.Primrec.pow
 ⟨_,h.to_comp.comp m.alg n.alg⟩
variable (k:Engine)

def rowBox:Pr Row (List A):=
 let n:Pr Row ℕ:=arg.right.right.right.right.right.left
 let m:Pr Row ℕ:=arg.right.right.right.right.right.right
 let d:=k.degree.pull (arg:Pr Row Row).left
 k.box.pull (arg.left.join ((expNat m d).join (n.join d)))

lemma rowBox_spec {L:Type} [Field L] [NumberField L] (b:L) (r:Row)
  (hb:Pres b r.1) (x:L) (hx:SmallRoot (Drow r) (Nrow r) x):
  x∈((rowBox k).run r).map (val b) := by
 change x∈(k.box.run (r.1,Mrow r^k.degree.run r.1,Nrow r,k.degree.run r.1)).map _
 rw [k.hdeg,← dim_eq hb]
 simpa only [Drow,← dim_eq hb] using k.hb L b r.1 hb (Drow r) (Nrow r) x hx

def palette:Pr Rows (List A):=
 let t:=(arg:Pr Rows Rows).map ((rowBox k).pull arg.right)
 ⟨_,Primrec.list_flatten.to_comp.comp t.alg⟩

def samples:Pr Rows (List (List A)):=
 ⟨_,tuplesP.to_comp.comp (palette k).alg (arg:Pr Rows Rows).length.alg⟩

lemma samples_spec (rs:Rows) (c:Fin rs.length→A)
  (hc:∀ i, c i∈(rowBox k).run (idx rs i)):
  List.ofFn c∈(samples k).run rs := by
 apply in_tuples ((palette k).run rs) _ rs.length (by simp)
 intro y hy
 obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hy
 change c i∈(rs.map (rowBox k).run).flatten
 apply List.mem_flatten.mpr
 refine ⟨_,List.mem_map.mpr ⟨idx rs i,?_,rfl⟩,hc i⟩
 simp [idx,List.getD_eq_getElem?_getD]
end
section
open FieldRect Pr WeierstrassCurve WeierstrassCurve.Affine

structure Solver extends Engine where
 rows:Pr Base Rows
 split:∀ (K:Type) [Field K] [NumberField K] (a:K) (s:Base), Pres a s.1→
  (ec a s).IsElliptic→Atlas a s (rows.run s)
 ordinary:Pr Probe Bool
 ho:∀ (K:Type) [Field K] [NumberField K] (a:K)
  (p:Probe), Pres a p.1.1→(ec a p.1).IsElliptic→
  ∀ d:(ec a p.1).Aˣ, decV a _ p.2=d.val→
   (ordinary.run p=true↔Ordinary _ d)

lemma solver (k:Engine):Nonempty Solver := by
 obtain ⟨r,hr⟩:=split_algorithm k
 obtain ⟨o,ho⟩:=decision k.toKit
 exact ⟨⟨k,r,hr,o,ho⟩⟩

abbrev Request:=Base×List A
variable (k:Solver)

def interp:Pr (Request×Vec) Bool:=
 let rs:=k.rows.pull (arg:Pr (Request×Vec) (Request×Vec)).left.left
 let r:=rs.up.get (arg:Pr ((Request×Vec)×ℕ) _).right
 allIdx rs.length (zt k.toKit r.left ((inC r arg.left.right).sub
  (arg.left.left.right.get arg.right).sca))
variable {K:Type} [Field K] [NumberField K] (a:K) (s:Base)
 {F:Fin (k.rows.run s).length→Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
 {b:∀ i, F i} {e:(ec a s).A ≃+*(∀ i, F i)}

def Compatible (rs:Rows) (F:Fin rs.length→Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (b:∀ i, F i) (e:(ec a s).A ≃+*(∀ i, F i)):=
 ∀ i, Pres (b i) (idx rs i).1∧localOK (b i) s (idx rs i)∧
  Matches a s (b i) (idx rs i) (projection (ec a s) F e i)
set_option maxHeartbeats 2500000 in

lemma interpolate_spec (h:Compatible a s (k.rows.run s) F b e) (t:List A) (v:Vec):
  (interp k).run ((s,t),v)=true↔
   ∀ i, e (decV a _ v) i=val (b i) (t.getD i.val []) := by
 rw [interp,allIdx_spec]
 refine forall_congr' (fun i:Fin (k.rows.run s).length=>?_)
 let r:=idx (k.rows.run s) i
 change (zt k.toKit (lit r.1) ((inC (lit r) (lit v)).sub
  (lit (t.getD i.val [])).sca):Pr Unit Bool).run ()=true↔_
 refine (zero_spec k.toKit (lit r.1) _ () (b i) (h i).1
  (e (decV a _ v) i - val (b i) (t.getD i.val [])) ?_).trans sub_eq_zero
 intro u w
 rw [sub_eval,component_eval,scalar_eval,lit_run,lit_run,lit_run,← matches_eval (h i).2.2]
 rfl

lemma interpolation:∃ f:Pr Request Vec, ∀ s t,
  (adm k.toKit).run s=true→(interp k).run ((s,t),f.run (s,t))=true := by
 let ok:=(adm k.toKit).pull (arg:Pr Request Request).left
 have total (p:Request) (hp:ok.run p=true):∃ v, (interp k).run (p,v)=true := by
  obtain ⟨L,_,_,c,hc,he⟩:=model_exists k.toKit p.1 hp
  obtain ⟨F,_,_,b,e,h⟩:=k.split L c p.1 hc he
  obtain ⟨v,hv⟩:=(e.surjective.comp (decode_onto hc (ec c p.1)))
   (fun i=>val (b i) (p.2.getD i.val []))
  exact ⟨v,(interpolate_spec k c p.1 h p.2 v).mpr (congrFun hv)⟩
 obtain ⟨f,hf⟩:=guarded ok _ total
 exact ⟨f,fun s t=>hf (s,t)⟩
end

-- Lift the finite product of root lists back to the cubic algebra.
section
open FieldRect Pr WeierstrassCurve WeierstrassCurve.Affine
variable {K:Type} [Field K] [NumberField K]

def Label (a:K) (s:Base) (v:Vec) (z:(ec a s).M):=
 ∃ d:(ec a s).Aˣ, decV a _ v=d.val∧QuotientGroup.mk d=z

lemma unique_label {a:K} {s:Base} {v:Vec} {z t:(ec a s).M}
  (h:Label a s v z) (h':Label a s v t):z=t := by
 obtain ⟨d,hd,rfl⟩:=h
 obtain ⟨u,hu,rfl⟩:=h'
 rw [show d=u from Units.ext (hd.symm.trans hu)]
variable (k:Solver)
set_option maxHeartbeats 4000000 in

lemma candidates (k:Solver):∃ g:Pr Base (List Vec),
  ∀ (K:Type) [Field K] [NumberField K] [DecidableEq K] (a:K) (s:Base),
  Pres a s.1→∀ [_h:(ec a s).IsElliptic] [_h':(ec a s).IsCharNeTwoNF],
  ∀ x y:K, (ec a s).f.eval x=y^2→(ec a s).f.eval x≠0→
   ∃ v∈g.run s, Label a s v ((ec a s).μX x) := by
 obtain ⟨f,hf⟩:=interpolation k
 refine ⟨((samples k.toEngine).pull k.rows).map f,?_⟩
 intro K _ _ _ a s ha he _ x y hxy hx
 let W:=ec a s
 let rs:=k.rows.run s
 obtain ⟨F,_,_,b,e,h⟩:=k.split K a s ha he
 let N:=fun i=>Nrow (idx rs i)
 let D:=fun i=>Drow (idx rs i)
 have bounds:Bounds W F e N D := by
  intro i
  obtain ⟨ha',ho,hm⟩:=h i
  obtain ⟨h1,h2⟩:=matches_slopes hm
  rw [h1,h2]
  exact ⟨ho.2.2.1,row_discr _ _ _ ha' ho⟩
 let vs:=fun i=>((rowBox k.toEngine).run (idx rs i)).map (val (b i))
 obtain ⟨d,hd,hm⟩:=all_components W F e bounds vs
  (fun i=>rowBox_spec k.toEngine _ _ (h i).1) hxy hx
 choose c hc hv using fun i=>List.mem_map.mp (hd i)
 let t:=List.ofFn c
 refine ⟨f.run (s,t),List.mem_map.mpr ⟨t,samples_spec k.toEngine rs c hc,rfl⟩,d,?_,?_⟩
 ·have ht:=(interpolate_spec k a s h t _).mp
   (hf s t ((admissible_iff k.toKit s a ha).mpr he))
  apply e.injective
  funext i
  rw [ht,← hv i]
  simp [t,List.getD_eq_getElem?_getD]
 ·rw [μX_of_eval_f_ne_zero hx]
  exact hm
end
section
open FieldRect Pr WeierstrassCurve
variable (k:Kit) {K:Type} [Field K] [NumberField K]

def rootTest:Pr (Base×A) Bool:=zt k arg.left.left
 (cubicP (Form.read arg.left.right) arg.right.sca)

def rootsTest:Pr (Base×List A) Bool:=
 let l:Pr (Base×List A) A:=arg.left.left
 let p:=cubicP (Form.read (arg:Pr (Base×List A) _).left.right) Xp
 (hitList k.g l (k.nonsq.pull l) p arg.right).both
  (arg.right.every ((rootTest k).pull (arg.left.left.join arg.right)))

lemma rootTest_spec (a:K) (s:Base) (ha:Pres a s.1) (u:A):
  (rootTest k).run (s,u)=true↔(ec a s).f.eval (val a u)=0 := by
 refine zero_spec k arg.left.left _ (s,u) a ha _ ?_
 intro x y
 rw [cubicP_spec,scalar_eval]; rfl
set_option maxHeartbeats 1500000 in

lemma rootsTest_spec (a:K) (s:Base) (ha:Pres a s.1) (l:List A):
  (rootsTest k).run (s,l)=true↔∀ z, z∈l.map (val a)↔(ec a s).f.eval z=0 := by
 rw [rootsTest,both_run,hitList_spec k.g arg.left.left
  (k.nonsq.pull arg.left.left) (cubicP (Form.read arg.left.right) Xp) arg.right a (s,l) (k.hg K a _ ha) (k.hn K a _ ha)
  (fun u=>(ec a s).f.eval u) (fun u v=>by rw [cubicP_spec,eval_Xp]; rfl),
  every_run]
 simp only [right_run,input_run,pull_run,join_run,left_run,rootTest_spec k a s ha]
 exact ⟨fun ⟨h,g⟩ z=>⟨by
  intro hz
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
  exact g x hx,h z⟩,fun h=>⟨fun z=>(h z).mpr,
   fun x hx=>(h _).mp (List.mem_map_of_mem hx)⟩⟩

def RootList (r:Pr Base (List A)):=∀ (K:Type) [Field K] [NumberField K]
 (a:K) (s:Base), Pres a s.1→(ec a s).IsElliptic→
  ∀ z, z∈(r.run s).map (val a)↔(ec a s).f.eval z=0

lemma rootProgram (k:Kit):∃ r, RootList r := by
 classical
 have h (s:Base) (hs:(adm k).run s=true):
   ∃ l, (rootsTest k).run (s,l)=true := by
  obtain ⟨L,_,_,a,ha,_⟩:=model_exists k s hs
  let W:=ec a s
  have hf:Set.Finite {x:L | W.f.eval x=0}:=
   (W.f.roots.toFinset.finite_toSet.subset fun x hx=>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots W.f_ne_zero).mpr hx))
  obtain ⟨l,_,hl⟩:=codes_for a ha _ hf
  exact ⟨l,(rootsTest_spec k a s ha l).mpr hl⟩
 obtain ⟨r,hr⟩:=guarded _ _ h
 exact ⟨r,fun _ _ _ a s ha he=>
  (rootsTest_spec k a s ha _).mp (hr s ((admissible_iff k s a ha).mpr he))⟩
end
section
open FieldRect Pr WeierstrassCurve

abbrev PairCode:=Base×Vec×Vec
variable (k:Solver)

def unitCheck:Pr Probe Bool:=
 let rs:=k.rows.pull (arg:Pr Probe Probe).left
 let r:=rs.up.get (arg:Pr (Probe×ℕ) _).right
 allIdx rs.length (zt k.toKit r.left (inC r arg.left.right)).flip

def cmpV:Pr PairCode Bool:=
 let rs:=k.rows.pull (arg:Pr PairCode PairCode).left
 let r:=rs.up.get (arg:Pr (PairCode×ℕ) _).right
 let v:=inC r arg.left.right.left
 let w:=inC r arg.left.right.right
 allIdx rs.length (ask k.g r.left ((v.mul (Xp.pow 2)).sub w))
variable {K:Type} [Field K] [NumberField K] (a:K) (s:Base)
 (ha:Pres a s.1) (he:(ec a s).IsElliptic)
include ha he

lemma unitCheck_spec (v:Vec):
  (unitCheck k).run (s,v)=true↔IsUnit (decV a (ec a s) v) := by
 obtain ⟨F,_,_,b,e,h⟩:=k.split K a s ha he
 let W:=ec a s
 let d:=decV a W v
 rw [unitCheck,allIdx_spec]
 refine Iff.trans (b:=∀ i, e d i≠0) ?_ ?_
 ·refine forall_congr' (fun i:Fin (k.rows.run s).length=>?_)
  let r:=idx (k.rows.run s) i
  rw [flip_run]
  apply not_congr
  exact zero_spec k.toKit (lit r.1) (inC (lit r) (lit v)) () (b i)
   (h i).1 (e d i) (fun u w=>by rw [component_eval]; exact (matches_eval (h i).2.2 v).symm)
 ·constructor
  ·intro hn
   have hu:IsUnit (e d):=
    ⟨⟨e d,fun i=>(e d i)⁻¹,funext fun i=>mul_inv_cancel₀ (hn i),
     funext fun i=>inv_mul_cancel₀ (hn i)⟩,rfl⟩
   simpa only [e.symm_apply_apply] using hu.map e.symm
  ·exact fun hu i=>(hu.map (projection W F e i)).ne_zero
set_option maxHeartbeats 2000000 in

lemma compare_spec (v w:Vec) (d t:(ec a s).Aˣ)
  (hd:decV a _ v=d.val) (ht:decV a _ w=t.val):
  (cmpV k).run (s,v,w)=true↔
   (QuotientGroup.mk d:(ec a s).M)=QuotientGroup.mk t := by
 obtain ⟨F,_,_,b,e,h⟩:=k.split K a s ha he
 rw [cmpV,allIdx_spec,same_class _ F e,← hd,← ht]
 refine forall_congr' (fun i:Fin (k.rows.run s).length=>?_)
 let r:=idx (k.rows.run s) i
 let q:Pr Unit P:=(((inC (lit r) (lit v)).mul (Xp.pow 2)).sub
  (inC (lit r) (lit w)))
 change (ask k.g (lit r.1) q).run ()=true↔_
 rw [ask_spec (b i) k.g _ _ (k.hg _ _ _ (h i).1)]
 simp only [q,sub_eval,mul_eval,component_eval,lit_run,pow_eval,eval_Xp,sub_eq_zero,
  exists_const_iff,show Nonempty (F i) from ⟨0⟩,true_and]
 rw [← matches_eval (h i).2.2,← matches_eval (h i).2.2]
 rfl
end

-- Count distinct accepted values even when several codes have one value.
section
open FieldRect Pr
variable {X Y Z:Type} [Primcodable X] [Primcodable Y] [Inhabited Y]

def entries (R:Y→Z→Prop) (l:List Y):Set Z:={z | ∃ y∈l, R y z}

def plusOne (n:Pr X ℕ):Pr X ℕ:=⟨_,Primrec.succ.to_comp.comp n.alg⟩

def increment (p:Pr (X×Y) Bool) (q:Pr (X×Y×Y) Bool):
  Pr (X×Y×List Y×ℕ) (List Y×ℕ):=
 let t:Pr (X×Y×List Y×ℕ) _:=arg
 let y:=t.right.left
 let l:=t.right.right.left
 let n:=t.right.right.right
 let seen:=l.any ((p.pull (t.left.up.join arg.right)).both
  (q.pull (t.left.up.join (y.up.join arg.right))))
 (y.cons l).join (((p.pull (t.left.join y)).both seen.flip).branch (plusOne n) n)

def tally (l:Pr X (List Y)) (p:Pr (X×Y) Bool)
  (q:Pr (X×Y×Y) Bool):=(l.fold (lit ([],0)) (increment p q)).right

lemma tally_spec (l:Pr X (List Y)) (p:Pr (X×Y) Bool)
  (q:Pr (X×Y×Y) Bool) (x:X) (R:Y→Z→Prop)
  (hu:∀ y z w, R y z→R y w→z=w)
  (hp:∀ y, p.run (x,y)=true↔∃ z, R y z)
  (hq:∀ y t z w, R y z→R t w→(q.run (x,y,t)=true↔z=w)):
  (tally l p q).run x=(entries R (l.run x)).ncard := by
 let f:=fun y r=>(increment p q).run (x,y,r)
 have h (v:List Y):v.foldr f ([],0)=(v,(entries R v).ncard)∧
   (entries R v).Finite := by
  induction v with
  | nil=>
   have he:entries R []=∅ := by ext; simp [entries]
   simp [he]
  | cons y v ih=>
   rw [List.foldr_cons,ih.1]
   let b:=(bif p.run (x,y) then
    (bif v.any (fun t=>bif p.run (x,t) then q.run (x,y,t) else false) then false else true)
    else false)
   have hb':b=(p.run (x,y) && !(v.any fun t=>p.run (x,t) && q.run (x,y,t))) := by
    have hb1 (r s:Bool):(bif r then s else false)=(r && s) := by cases r<;>rfl
    have hb2 (r:Bool):(bif r then false else true)=!r := by cases r<;>rfl
    simp only [b,hb1,hb2]
   change ((y::v,bif b then (entries R v).ncard+1 else (entries R v).ncard)=
    (y::v,(entries R (y::v)).ncard)∧_)
   by_cases hy:∃ z, R y z
   ·obtain ⟨z,hz⟩:=hy
    have he:entries R (y::v)=insert z (entries R v) := by
     ext w
     change (∃ t∈y::v, R t w)↔w=z∨∃ t∈v, R t w
     simp only [List.mem_cons]
     exact ⟨fun ⟨t,ht,hw⟩=>ht.elim (fun e=>Or.inl (hu y w z (e ▸ hw) hz))
      (fun h=>Or.inr ⟨t,h,hw⟩),by
       rintro (rfl|⟨t,ht,hw⟩)
       ·exact ⟨y,Or.inl rfl,hz⟩
       ·exact ⟨t,Or.inr ht,hw⟩⟩
    have hb:b=true↔z∉entries R v := by
     rw [hb',(hp y).mpr ⟨z,hz⟩,Bool.true_and]
     have flip (r:Bool):(!r)=true↔¬r=true := by cases r<;>simp
     rw [flip,List.any_eq_true]
     simp only [Bool.and_eq_true,hp]
     apply not_congr
     exact ⟨fun ⟨t,ht,⟨w,hw⟩,h⟩=>⟨t,ht,((hq y t z w hz hw).mp h).symm ▸ hw⟩,
      fun ⟨t,ht,h⟩=>⟨t,ht,⟨z,h⟩,(hq y t z z hz h).mpr rfl⟩⟩
    rw [he]
    refine ⟨?_,ih.2.insert z⟩
    by_cases hm:z∈entries R v
    ·rw [Bool.eq_false_iff.mpr (fun h=>hb.mp h hm),Set.ncard_insert_of_mem hm]; rfl
    ·rw [hb.mpr hm,Set.ncard_insert_of_notMem hm ih.2]; rfl
   ·have he:entries R (y::v)=entries R v := by
     ext z
     simp [entries,show ¬ R y z from fun h=>hy ⟨z,h⟩]
    have hb:p.run (x,y)=false:=Bool.eq_false_iff.mpr (mt (hp y).mp hy)
    simp [he,b,hb,ih.2]
 exact congrArg Prod.snd (h (l.run x)).1
end
section
open FieldRect Pr WeierstrassCurve
variable (k:Kit) (r:Pr Base (List A))

def equalScalar:Pr (Base×A×A) Bool:=
 zt k arg.left.left (arg.right.left.sca.sub arg.right.right.sca)

def rootNumber:=tally r (lit true) (equalScalar k)

lemma rootNumber_spec (hr:RootList r) {K:Type} [Field K] [NumberField K]
  (a:K) (s:Base) (ha:Pres a s.1) (he:(ec a s).IsElliptic):
  (rootNumber k r).run s=Nat.card {x:K // (ec a s).f.eval x=0} := by
 let R:=fun y z=>val a y=z
 have h:entries R (r.run s)={z:K | (ec a s).f.eval z=0} := by
  ext z
  change z∈entries R (r.run s)↔(ec a s).f.eval z=0
  rw [← hr K a s ha he,List.mem_map]
  rfl
 rw [rootNumber,tally_spec _ _ _ s R (fun _ _ _ h1 h2=>h1.symm.trans h2)
  (fun y=>iff_of_true rfl ⟨_,rfl⟩) ?_,h,Set.ncard_ofPred]
 rintro y t _ _ rfl rfl
 refine (zero_spec k arg.left.left (arg.right.left.sca.sub arg.right.right.sca)
  (s,y,t) a ha (val a y - val a t) ?_).trans sub_eq_zero
 intro u v
 rw [sub_eval,scalar_eval,scalar_eval]; rfl
end

-- Add the identity and the corrected labels at cubic roots.
section
open FieldRect Pr WeierstrassCurve WeierstrassCurve.Affine Polynomial
variable (k:Solver) (r:Pr Base (List FieldRect.A))

def atRoot:Pr (Base×FieldRect.A) Vec:=
 let x:Pr (Base×FieldRect.A) P:=arg.right.sca
 let f:=Form.read (arg:Pr (Base×FieldRect.A) _).left.right
 let u:=x.plus (((x.pow 2).plus (f.1.mul x)).plus f.2.1)
 let v:=(x.plus f.1).sub (rat 1)
 vectorCode k.convertP arg.left.left (u,v,rat 1)

def idV:Vec:=([1],[],[])

def excV:=(lit idV).cons (r.map (atRoot k))
variable {K:Type} [Field K] [NumberField K] [DecidableEq K] (a:K) (s:Base)
 (ha:Pres a s.1) [(ec a s).IsElliptic] [(ec a s).IsCharNeTwoNF]

lemma atRoot_spec (ha:Pres a s.1) (c:FieldRect.A)
  (hc:(ec a s).f.eval (val a c)=0):
  Label a s ((atRoot k).run (s,c)) ((ec a s).μX (val a c)) := by
 let W:=ec a s
 let x:=val a c
 refine ⟨(isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hc).unit,?_,
  (μX_of_eval_f_eq_zero hc).symm⟩
 change decV a W _=AdjoinRoot.mk W.f (C x - X+W.fCofactor x)
 rw [atRoot,vector_spec k.hc _ _ _ _ ha]
 have hb (u:K×K×K):bm W u=
   u.1•(1:W.A)+u.2.1•theta W+u.2.2•theta W^2:=rfl
 simp only [Form.value,Form.view,Form.read,hb,plus_eval,mul_eval,sub_eval,pow_eval,
  rat_eval,scalar_eval,left_run,right_run,input_run,map_one,Algebra.smul_def,
  fCofactor,theta,map_add,map_mul,map_sub,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X,x]
 simp only [show W.a₂=val a s.2.1 from rfl,show W.a₄=val a s.2.2.1 from rfl,
  show AdjoinRoot.of W.f=algebraMap K W.A from rfl]
 ring

def Special (m:(ec a s).M):=
 m=1∨∃ x, (ec a s).f.eval x=0∧m=(ec a s).μX x
omit [DecidableEq K] [(ec a s).IsElliptic] [(ec a s).IsCharNeTwoNF] in

lemma identity_spec:Label a s idV 1 := by
 refine ⟨1,?_,rfl⟩
 simp [decV,idV,val_cons,bm,combine]
variable (hr:RootList r)
include ha hr

lemma special_sound {v:Vec} (hv:v∈(excV k r).run s):
  ∃ z, Label a s v z∧Special a s z := by
 change v∈idV::(r.run s).map (fun c=>(atRoot k).run (s,c)) at hv
 rcases List.mem_cons.mp hv with h|h
 ·subst v
  exact ⟨1,identity_spec a s,Or.inl rfl⟩
 obtain ⟨c,hc,rfl⟩:=List.mem_map.mp h
 have hz:=(hr K a s ha inferInstance _).mp (List.mem_map_of_mem hc)
 exact ⟨_,atRoot_spec k a s ha c hz,Or.inr ⟨_,hz,rfl⟩⟩

lemma special_complete {z:(ec a s).M} (hz:Special a s z):
  ∃ v∈(excV k r).run s, Label a s v z := by
 rcases hz with h|⟨x,hx,h⟩
 ·subst z
  exact ⟨_,List.mem_cons_self,identity_spec a s⟩
 obtain ⟨c,hc,rfl⟩:=List.mem_map.mp ((hr K a s ha inferInstance x).mpr hx)
 subst z
 exact ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem (f:=fun c=>
  (atRoot k).run (s,c)) hc),atRoot_spec k a s ha c hx⟩
end
section
open FieldRect Pr WeierstrassCurve WeierstrassCurve.Affine
variable (k:Solver) (r:Pr Base (List FieldRect.A))

def specialCheck:Pr Probe Bool:=
 (excV k r).up.any ((cmpV k).pull
  (arg.left.left.join (arg.left.right.join arg.right)))

def passes:=(unitCheck k).both ((specialCheck k r).either k.ordinary)
variable {K:Type} [Field K] [NumberField K] [DecidableEq K] (a:K) (s:Base)
 [(ec a s).IsElliptic] [(ec a s).IsCharNeTwoNF]

def InRange (v:Vec) (z:(ec a s).M):=
 Label a s v z∧z∈(μ (W:=ec a s)).range
variable (hr:RootList r) (ha:Pres a s.1)
include ha hr

lemma specialCheck_spec (v:Vec) (d:(ec a s).Aˣ) (hd:decV a _ v=d.val):
  (specialCheck k r).run (s,v)=true↔Special a s (QuotientGroup.mk d) := by
 rw [specialCheck,any_run,up_run]
 simp only [pull_run,join_run,left_run,right_run,input_run]
 constructor
 ·rintro ⟨w,hw,hc⟩
  obtain ⟨z,⟨t,ht,rfl⟩,hz⟩:=special_sound k r a s ha hr hw
  rw [(compare_spec k a s ha inferInstance v w d t hd ht).mp hc]
  exact hz
 ·intro h
  obtain ⟨w,hw,t,ht,he⟩:=special_complete k r a s ha hr h
  exact ⟨w,hw,(compare_spec k a s ha inferInstance v w d t hd ht).mpr he.symm⟩

lemma passes_spec (v:Vec):
  (passes k r).run (s,v)=true↔∃ z, InRange a s v z := by
 rw [passes,both_run,either_run,unitCheck_spec k a s ha inferInstance]
 have h (d:(ec a s).Aˣ) (hd:decV a _ v=d.val):
   ((specialCheck k r).run (s,v)=true∨k.ordinary.run (s,v)=true)↔
    QuotientGroup.mk d∈(μ (W:=ec a s)).range := by
  rw [specialCheck_spec k r a s hr ha v d hd,k.ho K a (s,v) ha inferInstance d hd,
   accepted,Special,or_assoc]
 constructor
 ·rintro ⟨hu,hv⟩
  exact ⟨_,⟨hu.unit,rfl,rfl⟩,(h hu.unit rfl).mp hv⟩
 ·rintro ⟨_,⟨d,hd,rfl⟩,hm⟩
  exact ⟨hd.symm ▸ d.isUnit,(h d hd).mpr hm⟩
end

-- The filtered classes are precisely the image of descent.
section
open FieldRect Pr WeierstrassCurve WeierstrassCurve.Affine

lemma indexProgram (k:Solver) (r:Pr Base (List FieldRect.A)) (hr:RootList r):
  ∃ f:Pr Base ℕ, ∀ (K:Type) [Field K] [NumberField K] [DecidableEq K] (a:K)
   (s:Base), Pres a s.1→∀ [(ec a s).IsElliptic],
   f.run s=2^Module.finrank ℤ (ec a s).Point*((rootNumber k.toKit r).run s+1) := by
 obtain ⟨g,hg⟩:=candidates k
 let l:=(excV k r).append g
 refine ⟨tally l (passes k r) (cmpV k),?_⟩
 intro K _ _ _ a s ha he
 have:=normal a s
 let W:=ec a s
 have cover:entries (InRange a s) (l.run s)={z | z∈(μ (W:=W)).range} := by
  ext z
  change (∃ v∈(excV k r).run s++g.run s, InRange a s v z)↔
   z∈(μ (W:=W)).range
  refine ⟨fun ⟨_,_,h⟩=>h.2,fun hz=>?_⟩
  by_cases h:Special a s z
  ·obtain ⟨v,hv,hl⟩:=special_complete k r a s ha hr h
   exact ⟨v,List.mem_append_left _ hv,hl,hz⟩
  obtain ⟨d,rfl⟩:=QuotientGroup.mk_surjective z
  have ho:Ordinary W d := by
   rcases (accepted W d).mp hz with h'|h'|h'
   ·exact (h (Or.inl h')).elim
   ·exact (h (Or.inr h')).elim
   ·exact h'
  obtain ⟨x,y,hxy,hx,hd⟩:=(ordinary_iff W d).mp ho
  obtain ⟨v,hv,hl⟩:=hg K a s ha x y ((W.equation_iff_eval_f_eq_sq x y).mp hxy) hx
  exact ⟨v,List.mem_append_right _ hv,hd.symm ▸ hl,hz⟩
 rw [tally_spec _ _ _ _ (InRange a s) (fun _ _ _ h t=>unique_label h.1 t.1)
  (passes_spec k r a s hr ha) ?_,cover,Set.ncard_ofPred,
  rootNumber_spec k.toKit r hr a s ha he]
 ·exact count W
 ·rintro v w _ _ ⟨⟨d,hd,rfl⟩,_⟩ ⟨⟨t,ht,rfl⟩,_⟩
  exact compare_spec k a s ha he v w d t hd ht
end
section
open FieldRect Pr WeierstrassCurve

lemma baseRank (k:Solver):
  ∃ f:Pr Base ℕ, ∀ (K:Type) [Field K] [NumberField K] [DecidableEq K]
   (a:K) (s:Base), Pres a s.1→∀ [(ec a s).IsElliptic],
   f.run s=Module.finrank ℤ (ec a s).Point := by
 classical
 obtain ⟨r,hr⟩:=rootProgram k.toKit
 obtain ⟨f,hf⟩:=indexProgram k r hr
 let t:=plusOne (rootNumber k.toKit r)
 let b:Pr (Base×ℕ) ℕ:=expNat (lit 2) arg.right
 let c:Pr (Base×ℕ) ℕ:=⟨_,Primrec.nat_mul.to_comp.comp b.alg t.up.alg⟩
 let q:=testEq f.up c
 have ex (s:Base) (hs:(adm k.toKit).run s=true):∃ n, q.run (s,n)=true := by
  obtain ⟨K,_,_,a,ha,_⟩:=model_exists k.toKit s hs
  exact ⟨Module.finrank ℤ (ec a s).Point,(testEq_spec ..).mpr (hf K a s ha)⟩
 obtain ⟨g,hg⟩:=guarded _ _ ex
 refine ⟨g,?_⟩
 intro K _ _ _ a s ha he
 have h:f.run s=2^g.run s*t.run s:=
  (testEq_spec ..).mp (hg s ((admissible_iff k.toKit s a ha).mpr he))
 exact Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_right
  (show 0 < t.run s from Nat.succ_pos _) (h.symm.trans (hf K a s ha)))
end

-- Complete the square and transport rank through the point equivalence.
section
open FieldRect Pr WeierstrassCurve

abbrev Data6:=A×A×A×A×A×A

def completeSquare (k:Solver):Pr Data6 Base:=
 let p:Pr Data6 Data6:=arg
 let u:=p.right.left.sca
 let v:=p.right.right.right.left.sca
 let c:=p.right.right.left.sca
 let e:=p.right.right.right.right.left.sca
 let f:=p.right.right.right.right.right.sca
 let q:=fun (x y:Pr Data6 P)=>x.plus ((rat (1/4)).mul (y.pow 2))
 p.left.join (vectorCode k.convertP p.left
  (q c u,e.plus (((rat (1/2)).mul u).mul v),q f v))

lemma full (k:Solver):∃ g:Pr Data6 ℕ, ∀ (K:Type) [Field K] [NumberField K]
  [DecidableEq K] (a:K) (l:A), Pres a l→∀ b c d e f:A,
  let E:WeierstrassCurve K:=⟨val a b,val a c,val a d,val a e,val a f⟩
  ∀ [E.IsElliptic], g.run (l,b,c,d,e,f)=Module.finrank ℤ E.toAffine.Point := by
 obtain ⟨g,hg⟩:=baseRank k
 refine ⟨g.pull (completeSquare k),?_⟩
 intro K _ _ _ a l ha b c d e f E he
 let:=invertibleOfNonzero (two_ne_zero (α:=K))
 let t:=(completeSquare k).run (l,b,c,d,e,f)
 have hc (w:Pr Data6 P):
   val a ((toCode k.convertP arg.left w).run (l,b,c,d,e,f))=
   atXY a w (l,b,c,d,e,f) 0 0:=k.hc K a _ ha _
 have h:ec a t=E.toCharNeTwoNF•E := by
  ext<;>simp only [ec,t,completeSquare,vectorCode,join_run,hc,plus_eval,mul_eval,
   pow_eval,scalar_eval,rat_eval,left_run,right_run,input_run,variableChange_a₁,
   variableChange_a₂,variableChange_a₃,variableChange_a₄,variableChange_a₆]
   <;>norm_num [E,toCharNeTwoNF,invOf_eq_inv]<;>ring
 have:(ec a t).IsElliptic := by rw [h]; infer_instance
 change g.run t=_
 rw [hg K a t ha,h]
 exact (Affine.Point.equivVariableChange E E.toCharNeTwoNF).toIntLinearEquiv.finrank_eq
end
end FICI_RankPlane
end
theorem Conjectures.CenterManuscripts.FieldIntegralCurveInfinity.FieldRankFromPlane : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let D := ∃ g : A × P → Bool, Computable g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, (g (l,p) = true ↔ (Z a p).Nonempty); let R := ∃ r : A × A × A × A × A × A → ℕ, Computable r ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ b c d e f : A, let E : WeierstrassCurve K := ⟨val a b,val a c,val a d,val a e,val a f⟩; ∀ [E.IsElliptic], r (l,b,c,d,e,f) = Module.finrank ℤ E.toAffine.Point; D → R) := by
  classical
  intro A P pol valid val Z D R
  rintro ⟨g,cg,hg⟩
  obtain ⟨k⟩ := FICI_RankPlane.kit_of ⟨g,cg⟩ hg
  obtain ⟨e⟩ := FICI_RankPlane.engine k
  obtain ⟨u⟩ := FICI_RankPlane.solver e
  obtain ⟨f,hf⟩ := FICI_RankPlane.full u
  exact ⟨f.run,f.alg,fun K _ _ => hf K⟩
