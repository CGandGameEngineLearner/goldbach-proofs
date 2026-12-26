import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Common.DPart6

/- SliceScale -/
section
open Finset Polynomial
open scoped Classical BigOperators Topology

namespace GFGStep
noncomputable section
open GFG TgfqtShortProof Filter Dwork
open UniqueFactorizationMonoid
open GFGSeries (Valid prodP)
variable {F K E : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Field E] [Fintype E]
variable {D f g N c z B Q P a b : F[X]} {j k l m n r t d s p A : ℕ}
variable {J I H : Type}

namespace Label

theorem slice_transfer (e : F ≃+* K) (ho : ringChar F ≠ 2) (ho' : ringChar K ≠ 2)
    (j : ℕ) (f : F[X]) :
    sliceMu j (f.map e.toRingHom) = sliceMu j f := by
  symm
  unfold sliceMu
  apply sum_bij (fun c _ => c.map e.toRingHom)
  · intro c hc
    obtain ⟨hc,hd⟩ := mem_filter.mp hc
    have hm := mem_M.mp hc
    exact mem_filter.mpr ⟨mem_M.mpr ⟨(natDegree_map _).trans hm.natDegree_eq,
      hm.monic.map _⟩,Polynomial.map_dvd _ hd⟩
  · exact fun _ _ _ _ he => Polynomial.map_injective _ e.injective he
  · intro g hg
    obtain ⟨hg,hd⟩ := mem_filter.mp hg
    have hm := mem_M.mp hg
    have he := Polynomial.map_dvd e.symm.toRingHom hd
    rw [Polynomial.map_map,show e.symm.toRingHom.comp e.toRingHom = RingHom.id F from
      RingHom.ext fun a => e.symm_apply_apply a,Polynomial.map_id] at he
    refine ⟨g.map e.symm.toRingHom,mem_filter.mpr
      ⟨mem_M.mpr ⟨(natDegree_map _).trans hm.natDegree_eq,hm.monic.map _⟩,he⟩,?_⟩
    rw [Polynomial.map_map,show e.toRingHom.comp e.symm.toRingHom = RingHom.id K from
      RingHom.ext fun a => e.apply_symm_apply a,Polynomial.map_id]
  exact fun _ hc => (mu_transfer e ho ho' (mem_M.mp (mem_filter.mp hc).1).monic).symm

def sliceRun (j l : ℕ) (c Q : F[X]) : ℝ := ∑ w ∈ box F l, sliceMu j (c+Q*w)

def SliceGrowth (j l : ℕ) (c Q : F[X]) (ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [Fintype E] (ι : F →+* E),
    |sliceRun j l (c.map ι) (Q.map ι)| ≤ C * q E ^ ρ

theorem sliceRun_vec (j l : ℕ) (c Q : F[X]) :
    sliceRun j l c Q = ∑ t : Fin l → F, sliceMu j (c+Q*polyOf l t) := by
  rw [sliceRun,GFG.box,Finset.sum_image (polyOf_inj l).injOn]

theorem sliceRun_transfer (e : F ≃+* K) (ho : ringChar F ≠ 2) (ho' : ringChar K ≠ 2)
    (j l : ℕ) (c Q : F[X]) :
    sliceRun j l (c.map e.toRingHom) (Q.map e.toRingHom) =
      sliceRun j l c Q := by
  rw [sliceRun_vec,sliceRun_vec]
  symm
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e.toEquiv) _ _ fun t => ?_
  rw [← slice_transfer e ho ho']
  simp only [polyOf,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sum,Polynomial.map_monomial]
  rfl

theorem slice_forms [Fact p.Prime] (j l : ℕ) (c Q : (FExt p d 1)[X]) (s : ℕ) :
    (sliceTotal j (formAt l c Q) s:ℝ) =
      sliceRun j l (c.map (fqSubfieldIncl p d s)) (Q.map (fqSubfieldIncl p d s)) := by
  rw [sliceRun_vec,sliceTotal,Int.cast_sum]
  exact sum_congr (by ext x; simp) (fun _ _ => sliceZ_cast _ _)

theorem sliceRun_bound (ho : Odd (Fintype.card F)) (hq : (2:ℝ)^24 < q F)
    (hc : FormDegree l k c Q) (hn : 2 ≤ n)
    (hk : k ≤ n) (hj : 1 ≤ j) (hj' : j ≤ k) (hl : 2*l ≤ n) {ρ : ℝ} (h : SliceGrowth j l c Q ρ) :
    |sliceRun j l c Q| ≤ signMass l n * q F ^ ρ := by
  let p := ringChar F
  obtain ⟨d,hp,hd⟩ := FiniteField.card F p
  let _ : Fact p.Prime := ⟨hp⟩
  let d₀ : ℕ := d
  have hd₀ : 1 ≤ d₀ := d.pos
  let _ : NeZero d₀ := ⟨by omega⟩
  have he : Fintype.card F = Fintype.card (FExt p d₀ 1) := by
    rw [card_fqSubfield p d₀ 1 hd₀ le_rfl,mul_one]
    exact hd
  have hq' : q F = (p:ℝ)^d₀ := by unfold q; rw [hd,Nat.cast_pow]
  have h₂ : p ≠ 2 := odd_char ho
  let e := FiniteField.ringEquivOfCardEq (K:=F) (K':=FExt p d₀ 1) he
  have hx := hc.transmit e.toRingHom
  have ha := sliceTotal_expansion h₂ (form_monic hx) (form_defined _ _ _)
    hn hk hj hj' (by rw [Fintype.card_fin];exact hl)
    (hq'.symm ▸ hq : (2:ℝ)^24 < (p:ℝ)^d₀)
  obtain ⟨C,hC,hR⟩ := h
  have hp0 : 0 < q F := by unfold q; positivity
  have hh := ha.apply_poles hC (Real.rpow_pos_of_pos hp0 ρ) (by
    intro s hs
    have hb := hR (FExt p d₀ s) ((fqSubfieldIncl p d₀ s).comp e.toRingHom)
    have hs' : q (FExt p d₀ s) = q F ^ s := by
      rw [hq',q,card_fqSubfield p d₀ s hd₀ hs,Nat.cast_pow,pow_mul]
    rw [hs',← Real.rpow_natCast_mul hp0.le,mul_comm (s:ℝ) ρ,Real.rpow_mul_natCast hp0.le] at hb
    rw [slice_forms,Polynomial.map_map,Polynomial.map_map]
    exact hb)
  have he' : (fqSubfieldIncl p d₀ 1).comp e.toRingHom = e.toRingHom := RingHom.ext fun _ => rfl
  have h₂' : ringChar (FExt p d₀ 1) ≠ 2 := by rw [ringChar.eq _ p];exact h₂
  rw [slice_forms,Polynomial.map_map,Polynomial.map_map,
    he',sliceRun_transfer e h₂ h₂',Fintype.card_fin] at hh
  exact hh

end Label
end
end GFGStep
end

/- MixedMass -/
section
open Finset Polynomial
open scoped Classical
namespace GFGStep
noncomputable section
open GFG TgfqtShortProof.ProductFiber UniqueFactorizationMonoid
namespace Label

variable {K : Type} [Field K] [Fintype K]
variable {p m n d : ℕ} {f g a z c : K[X]} {b u : K}

variable {j l D : ℕ} {P N T : K[X]}

theorem mix_sign (j : ℕ) (hg : g.Monic) (hc : IsMonicOfDegree c (g.natDegree + (l+1))) :
    mixed (g.natDegree+(l+1)) j g c c.nextCoeff = sliceRun j l c g := by
  symm
  apply sum_bij (fun w _ => c+g*w)
  · intro w hw
    have hd : (g*w).degree < ↑(g.natDegree+l) := by
      by_cases h : w = 0
      · rw [h,mul_zero,degree_zero]; exact WithBot.bot_lt_coe _
      have h' := (natDegree_lt_iff_degree_lt h).mpr (mem_box.mp hw)
      rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hg.ne_zero h),natDegree_mul hg.ne_zero h]
      omega
    have hd' : (g*w).degree < ↑(g.natDegree+(l+1)) := hd.trans
      (WithBot.coe_lt_coe.mpr (show g.natDegree+l < g.natDegree+(l+1) by omega))
    refine mem_filter.mpr ⟨translate_M (mem_M.mpr hc) hd',by rw [add_sub_cancel_left]; exact dvd_mul_right _ _,?_⟩
    rw [next_translate hc (by omega) hd',show g.natDegree+(l+1)-1 = g.natDegree+l by omega,
      coeff_eq_zero_of_degree_lt hd,add_zero]
  · exact fun _ _ _ _ h => mul_left_cancel₀ hg.ne_zero (add_left_cancel h)
  · intro f hf
    obtain ⟨hf,hdiv, he⟩ := mem_classes.mp hf
    obtain ⟨w,hw⟩ := hdiv
    have hd := sub_deg hf hc (by omega) he
    rw [hw,show g.natDegree+(l+1)-1 = g.natDegree+l by omega] at hd
    refine ⟨w,mem_box.mpr ?_,by rw [← hw,add_sub_cancel]⟩
    by_cases h : w = 0
    · rw [h,degree_zero]; exact WithBot.bot_lt_coe _
    rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hg.ne_zero h),natDegree_mul hg.ne_zero h] at hd
    exact (natDegree_lt_iff_degree_lt h).mp (by omega)
  exact fun _ _ => rfl

theorem mix_growth (ho : Odd (Fintype.card K)) (hj : j ≤ g.natDegree+(l+1))
    (hl : g.natDegree+(l+1)-j+1 ≤ g.natDegree)
    (hg : g.Monic) (hs : Squarefree g)
    (hc : IsMonicOfDegree c (g.natDegree + (l+1))) (ha : IsCoprime c g)
    (ht : g.natDegree + (l+1) < ringChar K * (g.natDegree+1)) :
    SliceGrowth j l c g ((l+1:ℝ)/2) := by
  have hp := CharP.char_is_prime K (ringChar K)
  let : Fact (Nat.Prime (ringChar K)) := ⟨hp⟩
  obtain ⟨A,hA,h⟩ := mix_absolute (hp.odd_of_ne_two (odd_char ho)) hj hl (by omega) ht
  refine ⟨A,hA,?_⟩
  intro E _ _ ι
  let : CharP E (ringChar K) := charP_of_injective_ringHom ι.injective _
  have hs' : Squarefree (g.map ι) := PerfectField.separable_iff_squarefree.mp
    ((PerfectField.separable_iff_squarefree.mpr hs).map)
  have hc' : IsMonicOfDegree (c.map ι) ((g.map ι).natDegree + (l+1)) :=
    ⟨by rw [natDegree_map,natDegree_map,hc.natDegree_eq],hc.monic.map _⟩
  rw [← mix_sign j (hg.map ι) hc',natDegree_map]
  apply (h E _ _ _ (hg.map ι) (natDegree_map _) hs' (ha.map (Polynomial.mapRingHom ι))).trans
  rw [Nat.add_sub_cancel_left,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
  unfold q
  push_cast
  exact le_of_eq (by ring_nf)

theorem mix_mass (ho : Odd (Fintype.card K)) (hq : 2^24 < q K)
    (hj : j ≤ g.natDegree+(l+1)) (hgap : g.natDegree+(l+1)-j+1 ≤ g.natDegree) (hg : g.Monic) (hs : Squarefree g)
    (hc : IsMonicOfDegree c (g.natDegree + (l+1))) (ha : IsCoprime c g)
    (ht : D < ringChar K * (g.natDegree+1)) (hD : g.natDegree + (l+1) ≤ D)
    (hr : 5*D ≤ 12*g.natDegree) :
    |mixed (g.natDegree+(l+1)) j g c c.nextCoeff| ≤
    2^28 * 2^(8*D) * Real.sqrt (q K) ^ (l+1) := by
  have hc' : FormDegree l (g.natDegree+(l+1)) c g := ⟨by omega,hc,.inr (by omega)⟩
  let r := D+D/6+1
  have h₁ : g.natDegree+(l+1)+1 ≤ r := by unfold r;omega
  have h₂ : 2*l ≤ r := by unfold r;omega
  rw [mix_sign j hg hc]
  apply (sliceRun_bound ho hq hc' (by omega) (by omega) (by omega) hj h₂
    (mix_growth ho hj hgap hg hs hc ha (by omega))).trans
  have hq' : 0 ≤ q K := by unfold q;positivity
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hq',
    show 1 / (2:ℝ) * ↑(l+1) = (l+1:ℝ)/2 by push_cast;ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (signMass_refined l r).trans ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold r;omega)

theorem mix_replace (hc : c ∈ classes n g a b) :
    mixed n j g a b = mixed n j g c c.nextCoeff := by
  apply sum_congr _ fun _ _ => rfl
  obtain ⟨_,hdvd,rfl⟩ := mem_classes.mp hc
  ext f
  simp only [mem_classes]
  have he : g ∣ f-a ↔ g ∣ f-c :=
    ⟨fun h => by simpa using dvd_sub h hdvd,fun h => by simpa using dvd_add h hdvd⟩
  rw [he]

theorem mix_bound (ho : Odd (Fintype.card K)) (hq : 2^24 < q K)
    (hgap : n-j+1 ≤ g.natDegree) (hg : g.Monic) (hs : Squarefree g)
    (ha : IsCoprime a g) (b : K)
    (ht : D < ringChar K * (g.natDegree+1)) (hD : n ≤ D)
    (hr : 5*D ≤ 12*g.natDegree) :
    |mixed n j g a b| ≤ 2^28 * 2^(8*D) * Real.sqrt (q K) ^ (n-g.natDegree) := by
  by_cases hj : n < j
  · rw [mixed_high hj,abs_zero];positivity
  by_cases hn : n ≤ g.natDegree
  · rw [Nat.sub_eq_zero_of_le hn,pow_zero,mul_one]
    have h : |mixed n j g a b| ≤ 2^n := by
      by_cases h : n = 0
      · simpa [h] using mixed_trivial n j g a b
      exact mixed_last (by omega) (by omega) _ _ _
    refine h.trans ?_
    rw [← pow_add];exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨r,hr'⟩ : ∃ r, n = g.natDegree + (r+1) := ⟨n-g.natDegree-1,by omega⟩
  subst n
  rw [Nat.add_sub_cancel_left]
  by_cases h : (classes (g.natDegree+(r+1)) g a b).Nonempty
  · obtain ⟨c,hc⟩ := h
    rw [mix_replace (j:=j) hc]
    obtain ⟨hc,hf,_⟩ := mem_classes.mp hc
    exact mix_mass ho hq (by omega) hgap hg hs hc (unit_of_dvd_sub ha hf) ht hD hr
  rw [mixed,not_nonempty_iff_eq_empty.mp h,sum_empty,abs_zero]
  positivity

end Label
end
end GFGStep
end

/- MixedGate -/
section
open Finset Polynomial
open scoped Classical
namespace GFGStep
noncomputable section
open GFG TgfqtShortProof.ProductFiber UniqueFactorizationMonoid
namespace Label

variable {K : Type} [Field K] [Fintype K]
variable {p m n d : ℕ} {f g a z c : K[X]} {b u : K}

variable {j l D : ℕ} {P N T : K[X]}

def maskedMix (n j : ℕ) (g a : K[X]) (b : K) (N : K[X]) : ℝ :=
  ∑ f ∈ classes n g a b, if IsCoprime f N then sliceMu j f else 0

theorem maskedMix_diff (hp : GFGSeries.Good P)
    (n j : ℕ) (g a : K[X]) (b : K) (T : K[X]) :
    maskedMix n j g a b T - maskedMix n j g a b (P*T) =
    ∑ f ∈ classes n g a b with P ∣ f, if IsCoprime f T then sliceMu j f else 0 := by
  rw [maskedMix,maskedMix,← sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro f _
  rw [IsCoprime.mul_right_iff,isCoprime_comm (x:=f) (y:=P),hp.2.coprime_iff_not_dvd]
  split_ifs <;> simp_all

theorem maskedMix_same (hp : GFGSeries.Good P) (ha : IsCoprime a g)
    (h : ¬(IsCoprime g P ∧ P.natDegree ≤ n)) (b : K) (T : K[X]) :
    maskedMix n j g a b T - maskedMix n j g a b (P*T) = 0 := by
  rw [maskedMix_diff hp]
  apply sum_eq_zero
  intro f hf
  obtain ⟨hf,hd⟩ := mem_filter.mp hf
  obtain ⟨h₁,h₂,_⟩ := mem_classes.mp hf
  exact (h ⟨(unit_of_dvd_sub ha h₂).symm.of_isCoprime_of_dvd_right hd,
    (natDegree_le_of_dvd hd h₁.ne_zero).trans_eq h₁.natDegree_eq⟩).elim

theorem mask_change (hp : GFGSeries.Good P)
    (he : ∀ f, g ∣ P*f-a ↔ g ∣ f-c) (n j : ℕ) (b : K) (T : K[X]) :
    maskedMix (P.natDegree+n) j g a b T - maskedMix (P.natDegree+n) j g a b (P*T) =
      if IsCoprime P T then maskedMix n j g c (b-P.nextCoeff) T -
        if P.natDegree ≤ j then maskedMix n (j-P.natDegree) g c (b-P.nextCoeff) (P*T)
        else 0
      else 0 := by
  rw [maskedMix_diff hp,mul_fiber hp.1 he,maskedMix,maskedMix]
  by_cases ht : IsCoprime P T
  · rw [ite_eq_left ht,ite_sum_zero,← sum_sub_distrib]
    apply sum_congr rfl
    intro f hf
    rw [IsCoprime.mul_left_iff,IsCoprime.mul_right_iff,slice_step hp,
      isCoprime_comm (x:=f) (y:=P),show IsCoprime P f ↔ ¬P ∣ f from hp.2.coprime_iff_not_dvd]
    by_cases hd : P ∣ f <;> by_cases hh : IsCoprime f T <;> simp [hd,hh,ht]
  rw [ite_eq_right ht]
  exact sum_eq_zero fun f _ => by rw [IsCoprime.mul_left_iff,ite_eq_right (by tauto)]

theorem mask_last (hn : n ≤ g.natDegree) (j : ℕ) (g' : K[X]) (b : K) :
    |maskedMix n j g g' b N| ≤ 2^n := by
  have hs : (classes n g g' b).card ≤ 1 := by
    by_cases h : n=0
    · exact (card_le_card (filter_subset _ (GFG.M K n))).trans (by simp [h])
    exact class_last (by omega) (by omega) _ _
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2^n:ℝ) ?_).trans ?_)
  · intro f hf
    split
    · exact slice_cap (mem_classes.mp hf).1 j
    rw [abs_zero];positivity
  rw [nsmul_eq_mul]
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hs)

def slicePrice (D w n m : ℕ) (r : ℝ) : ℝ :=
  2^w * (2^28 * 2^(8*D) * Real.sqrt r ^ (n-m))

theorem mask_drop {w v l : ℕ} {r : ℝ} (hq : 2^24 < r)
    (hw : w ≤ v) (hn : l < n) (hm : m < n) (D : ℕ) :
    4 * slicePrice D w l m r ≤ slicePrice D v n m r := by
  have ht : 4 ≤ Real.sqrt r := (Real.le_sqrt (by norm_num)
    (by linarith : 0 ≤ r)).mpr (by linarith)
  have h1 : 1 ≤ Real.sqrt r := by linarith
  have hh : 4 * Real.sqrt r ^ (l-m) ≤ Real.sqrt r ^ (n-m) := by
    apply le_trans _ (pow_le_pow_right₀ h1 (show l-m+1 ≤ n-m by omega))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  unfold slicePrice
  rw [mul_left_comm,mul_left_comm 4 (2^28 * (2:ℝ)^(8*D))]
  gcongr
  norm_num

theorem mask_half {w v : ℕ} (hw : w < v) (D n m : ℕ) (r : ℝ) :
    2 * slicePrice D w n m r ≤ slicePrice D v n m r := by
  unfold slicePrice
  rw [← mul_assoc,← pow_succ']
  gcongr
  · norm_num
  exact hw

set_option maxRecDepth 4096 in
theorem mask_bound (ho : Odd (Fintype.card K)) (hq : 2^24 < q K)
    (hgap : n-j+1 ≤ g.natDegree) (hg : g.Monic) (hs : Squarefree g)
    (ha : IsCoprime a g) (b : K) (hN : N.Monic)
    (ht : D < ringChar K * (g.natDegree+1)) (hD : n ≤ D)
    (hr : 5*D ≤ 12*g.natDegree) :
    |maskedMix n j g a b N| ≤ slicePrice D N.natDegree n g.natDegree (q K) := by
  generalize h : n + N.natDegree = t
  induction t using Nat.strong_induction_on generalizing n j a b N with
  | ind t ih =>
    by_cases hn : n ≤ g.natDegree
    · apply (mask_last hn _ _ _).trans
      unfold slicePrice
      rw [Nat.sub_eq_zero_of_le hn,pow_zero,mul_one,← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    by_cases hu : IsUnit N
    · rw [hN.eq_one_of_isUnit hu]
      simp only [maskedMix,isCoprime_one_right,ite_true,slicePrice,natDegree_one,pow_zero,one_mul]
      exact mix_bound ho hq hgap hg hs ha b ht hD hr
    obtain ⟨P,hP,hp,T,rfl⟩ := exists_monic_irreducible_factor N hu
    have hpp : GFGSeries.Good P := ⟨hP,hp⟩
    have hT := hP.of_mul_monic_left hN
    have hw : T.natDegree < (P*T).natDegree := by
      rw [hP.natDegree_mul hT];have := hpp.pos;omega
    let A := slicePrice D (P*T).natDegree n g.natDegree (q K)
    have hx : 2*|maskedMix n j g a b T| ≤ A :=
      (mul_le_mul_of_nonneg_left (ih _ (by omega : n+T.natDegree < t) hgap ha b hT hD rfl)
        (by norm_num : (0:ℝ) ≤ 2)).trans (mask_half hw _ _ _ _)
    have hy : 2*|maskedMix n j g a b T - maskedMix n j g a b (P*T)| ≤ A := by
      have hA : 0 ≤ A := by unfold A slicePrice;positivity
      by_cases hc : IsCoprime g P ∧ P.natDegree ≤ n
      · obtain ⟨c,hc',he⟩ := inverse_class ha hc.1
        have h₁ := mask_change hpp he (n-P.natDegree) j b T
        rw [Nat.add_sub_of_le hc.2] at h₁
        rw [h₁]
        split
        · have hsmall : n-P.natDegree < n := Nat.sub_lt (hpp.pos.trans_le hc.2) hpp.pos
          have hh {U : K[X]} (hU : U.Monic) (hd : U.natDegree ≤ (P*T).natDegree)
              (k : ℕ) (hk : n-P.natDegree-k+1 ≤ g.natDegree) :
              4*|maskedMix (n-P.natDegree) k g c (b-P.nextCoeff) U| ≤ A :=
            (mul_le_mul_of_nonneg_left (ih _ (by omega : n-P.natDegree+U.natDegree < t)
              hk hc' _ hU (by omega) rfl) (by norm_num : (0:ℝ) ≤ 4)).trans
              (mask_drop hq hd hsmall (by omega) D)
          have hh₁ := hh hT hw.le j (by omega)
          split
          · have hh₂ := hh hN le_rfl (j-P.natDegree) (by omega)
            exact le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)) (by linarith)
          rw [sub_zero];linarith
        rw [abs_zero,mul_zero];exact hA
      rw [maskedMix_same hpp ha hc,abs_zero,mul_zero];exact hA
    have hh := abs_sub (maskedMix n j g a b T)
      (maskedMix n j g a b T - maskedMix n j g a b (P*T))
    rw [sub_sub_cancel] at hh
    exact hh.trans (by change _ ≤ A;linarith)

end Label
end
end GFGStep
end

/- TowerPoles -/
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG TgfqtShortProof Filter Dwork
open UniqueFactorizationMonoid
open GFGSeries (Valid prodP)
variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
variable {D f g N c z B Q P a b w : F[X]} {j k l m n r t d : ℕ} {σ : Bool} {ρ : ℝ}

variable {H : ℝ}

variable {I : Type} {U : ℕ → ℝ} {M R C : ℝ}

theorem visible_pole (s : Finset I) (α c : I → ℂ) (hC : 0 ≤ C) (hR : 0 < R)
    (h : ∀ r : ℕ, 1 ≤ r → ‖∑ i ∈ s, c i * α i ^ r‖ ≤ C * R ^ r)
    {z : ℂ} (hz : z ∈ s.image α) (hz' : TgfqtShortProof.coeff s α c z ≠ 0) :
    ‖z‖ ≤ R := by
  by_cases hz₀ : z = 0
  · simpa [hz₀] using hR.le
  let t := TgfqtShortProof.roots s α
  let e := (Fintype.equivFin ↥t).symm
  let v := fun i => (e i).val
  have hv : Function.Injective v := Subtype.val_injective.comp e.injective
  have hv0 : ∀ i, v i ≠ 0 := fun i => (Finset.mem_erase.mp (e i).property).1
  have transfer (f : ℂ → ℂ) :
      (∑ i, f (v i)) = ∑ z ∈ t, f z := by
    calc
      _ = ∑ z : ↥t, f z.val := Equiv.sum_comp e (fun z => f z.val)
      _ = ∑ z ∈ t, f z := Finset.sum_attach t f
  let w := fun i => TgfqtShortProof.coeff s α c (v i)
  have hh (r : ℕ) (hr : 1 ≤ r) : ‖∑ i, w i * v i ^ r‖ ≤ C * R ^ r := by
    have he := (transfer (fun z => TgfqtShortProof.coeff s α c z * z ^ r)).trans
      (merge_sum s α c hr)
    exact (congrArg norm he).le.trans (h r hr)
  have key := SignedSupport.FqtPoleDecoupling _ v w _ C R hv hv0 hC hR le_rfl hh
  obtain ⟨i,hi⟩ := e.surjective ⟨z,Finset.mem_erase.mpr ⟨hz₀,hz⟩⟩
  have hi' : v i = z := congrArg Subtype.val hi
  have hw : w i ≠ 0 := by unfold w;rw [hi'];exact hz'
  simpa [hi'] using key.1 i hw

theorem tower_orth (s : Finset I) (α c : I → ℂ) {b : ℕ} (hb : 0 < b)
    (hC : 0 ≤ C) (hR : 0 < R)
    (h : ∀ r : ℕ, 1 ≤ r → ‖∑ i ∈ s, c i * α i ^ (b*r+1)‖ ≤ C * (R^b) ^ r) :
    ‖∑ i ∈ s, c i * α i‖ ≤ (∑ i ∈ s, ‖c i‖) * R := by
  let β := fun i => α i ^ b
  let w := fun i => c i * α i
  have hh (r) (hr : 1 ≤ r) : ‖∑ i ∈ s, w i * β i ^ r‖ ≤ C * (R^b) ^ r := by
    convert h r hr using 2
    refine sum_congr rfl fun i _ => ?_
    unfold w β
    rw [pow_succ',pow_mul,mul_assoc]
  have ha : (∑ i ∈ s, w i) = ∑ i ∈ s, if ‖α i‖ ≤ R then w i else 0 := by
    rw [← sum_fiberwise_of_maps_to (g:=β) (fun i hi => mem_image_of_mem β hi),
        ← sum_fiberwise_of_maps_to (s:=s) (g:=β) (fun i hi => mem_image_of_mem β hi)
          (fun i => if ‖α i‖ ≤ R then w i else 0)]
    refine sum_congr rfl fun z hz => ?_
    by_cases hlow : ‖z‖ ≤ R^b
    · apply sum_congr rfl
      intro i hi
      have hβ : α i ^ b = z := (mem_filter.mp hi).2
      have hl := hlow
      rw [← hβ,norm_pow] at hl
      exact (ite_eq_left (le_of_pow_le_pow_left₀ hb.ne' hR.le hl)).symm
    have hc : TgfqtShortProof.coeff s β w z = 0 :=
      by_contradiction fun hh' => hlow (visible_pole s β w hC (by positivity) hh hz hh')
    have he : (∑ i ∈ s with β i = z, w i) = 0 := by rw [sum_filter];exact hc
    rw [he]
    symm
    refine sum_eq_zero fun i hi => ite_eq_right fun hl => hlow ?_
    rw [← (mem_filter.mp hi).2,show β i = α i^b from rfl,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hl _
  change ‖∑ i ∈ s, w i‖ ≤ _
  rw [ha,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i hi
    rw [show w i = _ from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)
  rw [norm_zero]
  positivity

def OnTower (b : ℕ) (U : ℕ → ℝ) (M : ℝ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (α c : ι → ℂ), (∑ i ∈ s, ‖c i‖) ≤ M ∧
    ∀ r : ℕ, (U (b*r+1):ℂ) = ∑ i ∈ s, c i * α i ^ (b*r+1)

namespace OnTower
variable {b : ℕ} {V : ℕ → ℝ} {A : ℝ}

theorem of_expansion (b : ℕ) (h : expansion U M) : OnTower b U M := by
  obtain ⟨ι,s,α,c,hw,he⟩ := h
  exact ⟨ι,s,α,c,hw,fun r => he _ (by omega)⟩

theorem cong (h : OnTower b U M) (he : ∀ r, V (b*r+1) = U (b*r+1)) :
    OnTower b V M := by
  obtain ⟨ι,s,α,c,hw,hU⟩ := h
  exact ⟨ι,s,α,c,hw,fun r => by rw [he,hU]⟩

theorem scale (h : OnTower b U M) {x : ℝ} (hx : |x| ≤ 1) :
    OnTower b (fun r => x*U r) M := by
  obtain ⟨ι,s,α,c,hw,hU⟩ := h
  refine ⟨ι,s,α,fun i => x * c i,(sum_le_sum ?_).trans hw,?_⟩
  · intro i _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hx
  intro r
  simp only [Complex.ofReal_mul,hU,Finset.mul_sum,mul_assoc]

theorem mono (h : OnTower b U M) (hm : M ≤ A) : OnTower b U A := by
  obtain ⟨ι,s,α,c,hw,hU⟩ := h
  exact ⟨ι,s,α,c,hw.trans hm,hU⟩

theorem empty (b : ℕ) (hM : 0 ≤ M) : OnTower b (fun _ => 0) M :=
  ⟨Unit,∅,0,0,by simpa,by simp⟩

theorem collection (b : ℕ) {W : I → ℕ → ℝ} (t : Finset I) {B : I → ℝ}
    (h : ∀ i ∈ t, OnTower b (W i) (B i)) :
    OnTower b (fun r => ∑ i ∈ t, W i r) (∑ i ∈ t, B i) := by
  have h' (i : ↥t) := h i.val i.property
  unfold OnTower at h'
  choose ι s α c hm he using h'
  refine ⟨(i : ↥t) × ι i,univ.sigma s,fun x => α x.1 x.2,fun x => c x.1 x.2,?_,?_⟩
  · rw [sum_sigma]
    apply (sum_le_sum (fun i _ => hm i)).trans_eq
    exact sum_attach t B
  intro r
  dsimp only
  rw [sum_sigma,← sum_attach t (fun i => W i (b*r+1)),Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => he i r

theorem base (h : OnTower b U M) (hb : 0 < b) (hC : 0 ≤ C) (hR : 0 < R)
    (hh : ∀ r : ℕ, 1 ≤ r → |U (b*r+1)| ≤ C * R^(b*r+1)) :
    |U 1| ≤ M * R := by
  obtain ⟨ι,s,α,c,hw,hU⟩ := h
  have h₀ := hU 0
  simp only [mul_zero,zero_add,pow_one] at h₀
  rw [← Real.norm_eq_abs,← Complex.norm_real,h₀]
  apply (tower_orth s α c hb (mul_nonneg hC hR.le) hR ?_).trans
  · exact mul_le_mul_of_nonneg_right hw hR.le
  intro r hr
  rw [← hU,Complex.norm_real,Real.norm_eq_abs,mul_assoc,← pow_mul,← pow_succ']
  exact hh _ hr

end OnTower

namespace Tower
variable {p : ℕ} [Fact p.Prime] [NeZero d]
variable (e : F ≃+* FExt p d 1)
def lift (s : ℕ) := (fqSubfieldIncl p d s).comp e.toRingHom

def draw (s : ℕ) (f : F[X]) := f.map (lift e s)
omit [Fintype F] [NeZero d] in
theorem draw_one (f : F[X]) : draw e 1 f = f.map e.toRingHom := rfl

def family (l : ℕ) (c Q z B : F[X]) (s : ℕ) : ℝ :=
  signRun l (draw e s c) (draw e s Q) (draw e s z) (draw e s B)

omit [Fintype F] in
theorem raw_tower (b : ℕ) (ho : p ≠ 2) (hq : (2:ℝ)^24 < (p:ℝ)^d)
    (hc : FormDegree l j c Q) (hz : FormDegree l k z B)
    (hj : j+k ≤ n) (hl : 2*l ≤ n) :
    OnTower b (family e l c Q z B) (signMass l n) := by
  have hx := hc.transmit e.toRingHom
  have hy := hz.transmit e.toRingHom
  have ha := pairZ_mass ho (form_monic hx) (form_monic hy)
    (form_defined _ _ _) (form_defined _ _ _) hj (by rw [Fintype.card_fin];exact hl) hq
  rw [Fintype.card_fin] at ha
  apply (OnTower.of_expansion b ha).cong
  intro r
  rw [pairZ_forms,Polynomial.map_map,Polynomial.map_map,Polynomial.map_map,Polynomial.map_map]
  rfl

end Tower

end
end GFGStep
end

/- TowerSieve -/
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG TgfqtShortProof Filter Dwork
open UniqueFactorizationMonoid
open GFGSeries (Valid prodP)
variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
variable {D f g N c z B Q P a b w : F[X]} {j k l m n r t d : ℕ} {σ : Bool} {ρ : ℝ}

variable {H : ℝ}

namespace Tower
variable {s : ℕ} {ι : F →+* K}
theorem prime_same (ι : F →+* K) (hcard : Nat.card K = Nat.card F ^ s)
    (hp : Irreducible P) (hc : P.natDegree.Coprime s) :
    Irreducible (P.map ι) := by
  have hd : 0 < (P.map ι).natDegree := by rw [natDegree_map];exact hp.natDegree_pos
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime hd,natDegree_map,hcard]
  constructor
  · have h := hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_mul_left P.natDegree s)
    simpa only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,pow_mul] using
      Polynomial.map_dvd ι h
  intro m hm he
  have h : IsCoprime P (X ^ Nat.card F ^ (s*m) - X) := by
    rw [hp.coprime_iff_not_dvd,← hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X]
    exact fun h => he (Nat.dvd_antisymm hm (hc.dvd_of_dvd_mul_left h))
  change IsCoprime (P.map ι) _
  rw [← pow_mul]
  have ht := h.map (Polynomial.mapRingHom ι)
  change IsCoprime (P.map ι) ((X^Nat.card F^(s*m)-X: F[X]).map ι) at ht
  rwa [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X] at ht

theorem factor_lift (ι : F →+* K) (hcard : Nat.card K = Nat.card F ^ s)
    (hc : d.factorial.Coprime s) (hN : N.Monic) (hn : N.natDegree ≤ d)
    {Z : K[X]} (hz : Z.Monic) (h : Z ∣ N.map ι) :
    ∃ D : F[X], D.Monic ∧ D ∣ N ∧ D.map ι = Z := by
  induction N using WellFounded.induction (measure (fun f : F[X] => f.natDegree)).wf
      generalizing Z with
  | h N ih =>
    by_cases h₁ : IsUnit N
    · rw [hN.eq_one_of_isUnit h₁,Polynomial.map_one] at h
      exact ⟨1,monic_one,one_dvd _,by rw [Polynomial.map_one,hz.eq_one_of_isUnit (isUnit_of_dvd_one h)]⟩
    obtain ⟨P,hP,hp,T,rfl⟩ := exists_monic_irreducible_factor N h₁
    have hT := hP.of_mul_monic_left hN
    have hd := hP.natDegree_mul hT
    have hp' : 0 < P.natDegree := hp.natDegree_pos
    have hsm : T.natDegree < (P*T).natDegree := by omega
    have hpK := prime_same ι hcard hp (Nat.Coprime.of_dvd_left (Nat.dvd_factorial hp' (by omega)) hc)
    rw [Polynomial.map_mul] at h
    by_cases hu : P.map ι ∣ Z
    · obtain ⟨Y,rfl⟩ := hu
      have hv := (hP.map ι).of_mul_monic_left hz
      obtain ⟨D,hD,hf,rfl⟩ := ih T hsm hT (by omega) hv ((mul_dvd_mul_iff_left hpK.ne_zero).mp h)
      exact ⟨P*D,hP.mul hD,mul_dvd_mul_left _ hf,Polynomial.map_mul ι⟩
    have h' := (hpK.coprime_iff_not_dvd.mpr hu).symm.dvd_of_dvd_mul_left h
    obtain ⟨D,hD,hf,rfl⟩ := ih T hsm hT (by omega) hz h'
    exact ⟨D,hD,dvd_mul_of_dvd_right hf P,rfl⟩

omit [Fintype F] [Fintype K] in
theorem lift_dvd (ι : F →+* K) (hP : P.Monic) (f : F[X]) :
    P.map ι ∣ f.map ι ↔ P ∣ f := by
  rw [← modByMonic_eq_zero_iff_dvd (hP.map ι),← Polynomial.map_modByMonic ι hP,
    Polynomial.map_eq_zero,modByMonic_eq_zero_iff_dvd hP]

theorem mu_lift (ι : F →+* K) (hcard : Nat.card K = Nat.card F ^ s)
    (hc : d.factorial.Coprime s) (hN : N.Monic) (hn : N.natDegree ≤ d) :
    mu (N.map ι) = mu N := by
  induction N using WellFounded.induction (measure (fun f : F[X] => f.natDegree)).wf with
  | h N ih =>
    by_cases h₁ : IsUnit N
    · rw [hN.eq_one_of_isUnit h₁,Polynomial.map_one];simp [mu]
    obtain ⟨P,hP,hp,T,rfl⟩ := exists_monic_irreducible_factor N h₁
    have hT := hP.of_mul_monic_left hN
    have hd := hP.natDegree_mul hT
    have hp' : 0 < P.natDegree := hp.natDegree_pos
    have hsm : T.natDegree < (P*T).natDegree := by omega
    have hpK := prime_same ι hcard hp (Nat.Coprime.of_dvd_left (Nat.dvd_factorial hp' (by omega)) hc)
    have he : IsCoprime (T.map ι) (P.map ι) ↔ IsCoprime T P := by
      rw [isCoprime_comm,hpK.coprime_iff_not_dvd,lift_dvd ι hP,isCoprime_comm,hp.coprime_iff_not_dvd]
    simp only [Polynomial.map_mul,mu_mul_prime ⟨hP,hp⟩ hT,
      mu_mul_prime ⟨hP.map ι,hpK⟩ (hT.map ι),he,ih T hsm hT (by omega)]

theorem lifted_expansion (ι : F →+* K) (hcard : Nat.card K = Nat.card F ^ s)
    (hc : d.factorial.Coprime s) (hN : IsMonicOfDegree N d) (l : ℕ) (Q B c z : F[X]) :
    affineSum l (N.map ι) (Q.map ι) (B.map ι) (c.map ι) (z.map ι) true =
      ∑ D ∈ monDiv d N, mu D *
        signedClass l (D.map ι) (c.map ι) (Q.map ι) (z.map ι) (B.map ι) := by
  have hk : IsMonicOfDegree (N.map ι) d :=
    ⟨(natDegree_map ι).trans hN.natDegree_eq,hN.monic.map ι⟩
  rw [class_expansion hk]
  symm
  apply sum_bij (fun D _ => D.map ι)
  · intro D hD
    obtain ⟨hm,hv⟩ := (mem_monDiv hN).mp hD
    exact (mem_monDiv hk).mpr ⟨hm.map _,Polynomial.map_dvd ι hv⟩
  · exact fun _ _ _ _ h => Polynomial.map_injective ι ι.injective h
  · intro Y hY
    obtain ⟨hm,hv⟩ := (mem_monDiv hk).mp hY
    obtain ⟨D,hD,ht,he⟩ := factor_lift ι hcard hc hN.monic hN.natDegree_eq.le hm hv
    exact ⟨D,(mem_monDiv hN).mpr ⟨hD,ht⟩,he⟩
  intro D hD
  obtain ⟨hm,hv⟩ := (mem_monDiv hN).mp hD
  rw [mu_lift ι hcard hc hm ((natDegree_le_of_dvd hv hN.ne_zero).trans_eq hN.natDegree_eq)]

end Tower

namespace Tower

omit [Fintype F] in
theorem residue_exists (hD : D.Monic) (hq : IsCoprime D Q) (c : F[X]) :
    ∃ a, a.degree < D.degree ∧ D ∣ c + Q*a := by
  obtain ⟨u,v,hu⟩ := hq
  let x := -(v*c)
  have hx : D ∣ c + Q*x := by
    refine ⟨u*c,?_⟩
    unfold x
    linear_combination -c*hu
  refine ⟨x %ₘ D,degree_modByMonic_lt _ hD,?_⟩
  have h : D ∣ (c + Q*x) - Q*(x - x %ₘ D) :=
    dvd_sub hx (dvd_mul_of_dvd_right (Label.mod_dvd x D) Q)
  rwa [mul_sub,sub_sub_eq_add_sub,add_right_comm,add_sub_cancel_right] at h

theorem no_new_residue (ι : F →+* K) (hD : D.Monic) (hq : IsCoprime D Q)
    (h : ¬∃ a ∈ box F l, D ∣ c + Q*a) :
    ¬∃ a ∈ box K l, D.map ι ∣ c.map ι + Q.map ι*a := by
  obtain ⟨x,hx,hx'⟩ := residue_exists hD hq c
  rintro ⟨y,hy,hu⟩
  apply h
  refine ⟨x,mem_box.mpr ?_,hx'⟩
  by_contra hl
  have hd : D.map ι ∣ x.map ι - y := by
    have hq' : IsCoprime (D.map ι) (Q.map ι) := hq.map (Polynomial.mapRingHom ι)
    apply hq'.dvd_of_dvd_mul_left
    rw [mul_sub,← add_sub_add_left_eq_sub _ _ (c.map ι)]
    exact dvd_sub (by simpa only [Polynomial.map_add,Polynomial.map_mul] using
      Polynomial.map_dvd ι hx') hu
  have hv : y.degree < D.degree := (mem_box.mp hy).trans ((le_of_not_gt hl).trans_lt hx)
  have hm := modByMonic_eq_of_dvd_sub (hD.map ι) hd
  rw [(modByMonic_eq_self_iff (hD.map ι)).mpr (by rw [degree_map,degree_map];exact hx),
    (modByMonic_eq_self_iff (hD.map ι)).mpr (by rw [degree_map];exact hv)] at hm
  have hxy := mem_box.mp hy
  rw [← hm,degree_map] at hxy
  exact hl hxy

omit [Fintype F] in
theorem clip_degree (hc : IsMonicOfDegree c j) (hj : 1 ≤ j) (Q : F[X])
    (h : 0 < l → Q.natDegree+l ≤ j) :
    FormDegree l j c (if l = 0 then 0 else Q) := by
  refine ⟨hj,hc,?_⟩
  split
  · exact Or.inl rfl
  exact Or.inr (h (by omega))

theorem renormalize (ι : F →+* K) (hD : D.Monic) (hq : IsCoprime D Q)
    (ha : a ∈ box F l) (he : D ∣ c + Q*a) (z B : F[X]) :
    let L := l-D.natDegree
    signedClass l (D.map ι) (c.map ι) (Q.map ι) (z.map ι) (B.map ι) =
    signRun L ((c+Q*a).map ι) ((if L = 0 then 0 else Q*D).map ι)
      ((z-B*a).map ι) ((if L = 0 then 0 else -(B*D)).map ι) := by
  intro L
  have hm : IsCoprime (D.map ι) (Q.map ι) := hq.map (Polynomial.mapRingHom ι)
  have hn : D.map ι ∣ c.map ι + Q.map ι * a.map ι := by
    simpa only [Polynomial.map_add,Polynomial.map_mul] using Polynomial.map_dvd ι he
  have hv : a.map ι ∈ box K l := mem_box.mpr (by rw [degree_map];exact mem_box.mp ha)
  rw [signedClass_run (hD.map ι) hm hv hn,natDegree_map]
  by_cases hl : L = 0
  · unfold L at *
    simp [hl,signRun,box_zero]
  simp [hl,L]

end Tower

end
end GFGStep
end

/- JointTower -/
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG TgfqtShortProof Filter Dwork
open UniqueFactorizationMonoid
open GFGSeries (Valid prodP)
variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
variable {D f g N c z B Q P a b w : F[X]} {j k l m n r t d : ℕ} {σ : Bool} {ρ : ℝ}

variable {H : ℝ}

namespace Tower

variable {p e₀ : ℕ} [Fact p.Prime] [NeZero e₀]
variable (e : F ≃+* FExt p e₀ 1)

def term (l : ℕ) (D c Q z B : F[X]) (s : ℕ) : ℝ :=
  signedClass l (draw e s D) (draw e s c) (draw e s Q) (draw e s z) (draw e s B)

def signed (l : ℕ) (N c Q z B : F[X]) (s : ℕ) : ℝ :=
  affineSum l (draw e s N) (draw e s Q) (draw e s B) (draw e s c) (draw e s z) true

def shortMass (l n : ℕ) : ℝ := 2^24 * 2^(5*n+n/2+l)

theorem term_mass (b : ℕ) (ho : p ≠ 2) (hq : (2:ℝ)^24 < (p:ℝ)^e₀)
    (hc : FormDegree l j c Q) (hz : FormDegree l k z (-B)) (hj : 2*l ≤ j+k)
    (hQ : Q.Monic) (hB : B.Monic) (hD : D.Monic) (hcop : IsCoprime D Q) :
    OnTower b (term e l D c Q z B) (shortMass l (j+k)) := by
  by_cases hx : ∃ a ∈ box F l, D ∣ c+Q*a
  · obtain ⟨a,ha,he⟩ := hx
    let L := l-D.natDegree
    have hu : IsMonicOfDegree (c+Q*a) j := by
      obtain ⟨t,_,rfl⟩ := mem_image.mp ha
      exact hc.stable t
    have hv : IsMonicOfDegree (z-B*a) k := by
      obtain ⟨t,_,rfl⟩ := mem_image.mp ha
      rw [sub_eq_add_neg,← neg_mul]
      exact hz.stable t
    have h₁ : FormDegree L j (c+Q*a) (if L=0 then 0 else Q*D) := by
      apply clip_degree hu hc.1
      intro h
      rcases hc.2.2 with h0 | h0
      · exact (hQ.ne_zero h0).elim
      have hl := natDegree_mul_le (p:=Q) (q:=D)
      unfold L at *
      omega
    have h₂ : FormDegree L k (z-B*a) (if L=0 then 0 else -(B*D)) := by
      apply clip_degree hv hz.1
      intro h
      rcases hz.2.2 with h0 | h0
      · exact (hB.ne_zero (neg_eq_zero.mp h0)).elim
      rw [natDegree_neg] at h0 ⊢
      have hl := natDegree_mul_le (p:=B) (q:=D)
      unfold L at *
      omega
    have ht := raw_tower e b ho hq h₁ h₂ le_rfl (by unfold L;omega)
    have hm : signMass L (j+k) ≤ shortMass l (j+k) := by
      refine (mass_tight L (j+k)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (by unfold L;omega)) (by positivity))
    refine (ht.mono hm).cong ?_
    intro r
    exact renormalize (lift e _) hD hcop ha he z B
  apply (OnTower.empty b (by unfold shortMass;positivity)).cong
  intro r
  unfold term signedClass
  rw [filter_eq_empty_iff.mpr (by
    intro a ha hv
    exact no_new_residue (lift e _) hD hcop hx ⟨a,ha,hv⟩),sum_empty]

include e in
theorem field_size (s : ℕ) (hs : 1 ≤ s) :
    Fintype.card (FExt p e₀ s) = Fintype.card F ^ s := by
  have he := NeZero.pos e₀
  rw [Fintype.card_congr e.toEquiv,card_fqSubfield p e₀ s he hs,
    card_fqSubfield p e₀ 1 he le_rfl,mul_one,pow_mul]

set_option maxRecDepth 4096 in
theorem signed_mass (b : ℕ) (hb : d.factorial ∣ b)
    (ho : p ≠ 2) (hq : (2:ℝ)^24 < (p:ℝ)^e₀)
    (hc : FormDegree l j c Q) (hz : FormDegree l k z (-B)) (hj : 2*l ≤ j+k)
    (hN : IsMonicOfDegree N d) (hg : Good N B Q) (hQ : Q.Monic) (hB : B.Monic) :
    OnTower b (signed e l N c Q z B) (2^d * shortMass l (j+k)) := by
  have ht (D) (hD : D ∈ monDiv d N) :
      OnTower b (fun s => mu D * term e l D c Q z B s) (shortMass l (j+k)) := by
    obtain ⟨hD,hv⟩ := (mem_monDiv hN).mp hD
    have hcop := IsCoprime.of_isCoprime_of_dvd_left hg.2.2.symm hv
    exact (term_mass e b ho hq hc hz hj hQ hB hD hcop).scale (mu_abs _)
  have he := OnTower.collection b (W:=fun D s => mu D * term e l D c Q z B s)
    (monDiv d N) (B:=fun _ => shortMass l (j+k)) ht
  have hm : (∑ _ ∈ monDiv d N, shortMass l (j+k)) ≤ 2^d * shortMass l (j+k) := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast divisor_number hN)
      (by unfold shortMass;positivity)
  apply (he.mono hm).cong
  intro r
  have hs : Nat.card (FExt p e₀ (b*r+1)) = Nat.card F ^ (b*r+1) := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,field_size e _ (by omega)]
  have hs' : d.factorial.Coprime (b*r+1) :=
    Nat.Coprime.of_dvd_left hb ((Nat.coprime_mul_left_add_right b 1 r).mpr (Nat.coprime_one_right _))
  exact lifted_expansion (lift e _) hs hs' hN _ _ _ _ _

omit [NeZero e₀] in
theorem signed_first (ho : ringChar F ≠ 2) (ho' : p ≠ 2)
    (hN : N.Monic) (hc : FormDegree l j c Q) (hz : FormDegree l k z (-B)) :
    |signed e l N c Q z B 1| = |affineSum l N Q B c z true| := by
  have h₁ := screen_degree hN hc
  have h₂ := other_degree hz true
  obtain ⟨hm,hs,_⟩ := screen_props hN
  have hk : ringChar (FExt p e₀ 1) ≠ 2 := by rw [ringChar.eq _ p];exact ho'
  have ht := signRun_transfer e ho hk h₁ h₂
  rw [← signRun_screen (N:=N) ho hm hs (radical_cop hN) hc,← ht]
  simp only [signed,draw_one,otherSlope,otherBase,Polynomial.map_neg,ite_true,Polynomial.map_mul]
  exact (signRun_screen hk (hm.map _) (screen_map_sq _ hN) (screen_map_cop _ hN)
    (hc.transmit e.toRingHom) (z.map _) (B.map _) true).symm

end Tower

def Across (l : ℕ) (c Q z B : F[X]) (ρ : ℝ) : Prop :=
  ∃ (t : ℕ) (C : ℝ), 1 ≤ t ∧ 0 ≤ C ∧
    ∀ (r : ℕ), 1 ≤ r → ∀ (E : Type) [Field E] [Fintype E] (ι : F →+* E),
    Fintype.card E = Fintype.card F ^ (t*r+1) →
    |jointProduct l (c.map ι) (Q.map ι) (z.map ι) (B.map ι)| ≤ C * q E ^ ρ

omit [Fintype F] in
theorem draw_signed {ι : F →+* K} (ho : ringChar F ≠ 2) (hg : Good N B Q)
    (he : B*c + Q*z = N) (hc : FormDegree l j c Q) (hz : FormDegree l k z (-B)) :
    affineSum l (N.map ι) (Q.map ι) (B.map ι) (c.map ι) (z.map ι) true =
      jointProduct l (c.map ι) (Q.map ι) (z.map ι) (B.map ι) := by
  let φ := Polynomial.mapRingHom ι
  have hg' : Good (N.map ι) (B.map ι) (Q.map ι) :=
    ⟨hg.1.map φ,hg.2.1.map φ,hg.2.2.map φ⟩
  have he' : B.map ι*c.map ι + Q.map ι*z.map ι = N.map ι := by
    rw [← he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul]
  have hz' := hz.transmit ι
  rw [Polynomial.map_neg] at hz'
  let _ : CharP K (ringChar F) := charP_of_injective_ringHom ι.injective _
  exact jointProduct_eq (by rwa [ringChar.eq K (ringChar F)]) hg' he' (hc.transmit ι) hz'

set_option maxRecDepth 4096 in
theorem through_tower (ho : Odd (Fintype.card F)) (hq : (2:ℝ)^24 < q F)
    (hc : FormDegree l j c Q) (hz : FormDegree l k z (-B)) (hj : 2*l ≤ j+k)
    (hN : IsMonicOfDegree N d) (hg : Good N B Q) (hQ : Q.Monic) (hB : B.Monic)
    (he : B*c + Q*z = N) (h : Across l c Q z B ρ) :
    |affineSum l N Q B c z true| ≤ 2^d * Tower.shortMass l (j+k) * q F ^ ρ := by
  let p := ringChar F
  obtain ⟨e₀,hp,hd⟩ := FiniteField.card F p
  let _ : Fact p.Prime := ⟨hp⟩
  let d₀ : ℕ := e₀
  have hd₀ : 1 ≤ d₀ := e₀.pos
  let _ : NeZero d₀ := ⟨by omega⟩
  have he' : Fintype.card F = Fintype.card (FExt p d₀ 1) := by
    rw [card_fqSubfield p d₀ 1 hd₀ le_rfl,mul_one]
    exact hd
  have hq' : q F = (p:ℝ)^d₀ := by unfold q; rw [hd,Nat.cast_pow]
  have h₂ : p ≠ 2 := odd_char ho
  let e := FiniteField.ringEquivOfCardEq (K:=F) (K':=FExt p d₀ 1) he'
  obtain ⟨t,C,ht,hC,h⟩ := h
  have ha := Tower.signed_mass e (t*d.factorial) (dvd_mul_left _ _) h₂
    (hq'.symm ▸ hq) hc hz hj hN hg hQ hB
  rw [← Tower.signed_first e (odd_char ho) h₂ hN.monic hc hz]
  have hp0 : 0 < q F := by unfold q; positivity
  apply ha.base (Nat.mul_pos ht (Nat.factorial_pos _)) hC (Real.rpow_pos_of_pos hp0 ρ)
  intro r hr
  let s := t*d.factorial*r+1
  have hs : 1 ≤ s := by unfold s;omega
  have hcard := Tower.field_size e s hs
  have hh := h (d.factorial*r) (Nat.mul_pos (Nat.factorial_pos _) hr)
    (FExt p d₀ s) (Tower.lift e s) (by rw [← mul_assoc];exact hcard)
  have hs' : q (FExt p d₀ s) = q F ^ s := by unfold q;rw [hcard,Nat.cast_pow]
  rw [hs',← Real.rpow_natCast_mul hp0.le,mul_comm (s:ℝ) ρ,Real.rpow_mul_natCast hp0.le] at hh
  unfold Tower.signed Tower.draw
  rw [draw_signed (odd_char ho) hg he hc hz]
  exact hh

end
end GFGStep
end

/- MixedGrid -/
section
open Finset Polynomial
open scoped Classical
namespace GFGStep
noncomputable section
open GFG TgfqtShortProof.ProductFiber UniqueFactorizationMonoid
namespace Label

variable {K : Type} [Field K] [Fintype K]
variable {p m n d : ℕ} {f g a z c : K[X]} {b u : K}

variable {j l D : ℕ} {P N T : K[X]}

variable {k : ℕ} {B Q : K[X]}

theorem grid_as_mixed (hN : N ∈ GFG.M K (n+1)) (hj : j ≤ n+1)
    (hk : k ≤ n) (hz : z ∈ GFG.M K k) :
    (∑ B ∈ GFG.M K (n+1-j), ∑ f ∈ GFG.M K j, qfiber n k N B f z) =
    maskedMix (n+1) j z N (N.nextCoeff-1) N * GFG.mu z := by
  let V := fun g : K[X] => if z ∣ g-N ∧ g.nextCoeff = N.nextCoeff-1 ∧ IsCoprime g N
    then (1:ℝ) else 0
  have h : maskedMix (n+1) j z N (N.nextCoeff-1) N =
      ∑ g ∈ GFG.M K (j+(n+1-j)), sliceMu j g * V g := by
    rw [Nat.add_sub_of_le hj,maskedMix,classes,sum_filter]
    refine sum_congr rfl fun g _ => ?_
    simp only [V,mul_ite,mul_one,mul_zero]
    split_ifs <;> tauto
  rw [h,mixed_test,sum_mul]
  refine sum_congr rfl fun B hB => ?_
  rw [sum_mul]
  refine sum_congr rfl fun f hf => ?_
  have hem : B*f ∈ GFG.M K (n+1) := by
    have hw := (mem_M.mp hB).mul (mem_M.mp hf)
    rw [Nat.sub_add_cancel hj] at hw
    exact mem_M.mpr hw
  rw [qfiber_eq hk hz]
  simp only [V,mul_comm f B,complementary_coeff hN hem,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  simp only [add_eq_zero_iff_eq_neg,neg_sub]

theorem mixed_grid (ho : Odd (Fintype.card K)) (hq : 2^24 < q K)
    (hmin : 2 ≤ n) (hN : N ∈ GFG.M K (n+1)) (hj : outerCut n < j) (hj' : j ≤ n+1) (hk : k ≤ n)
    (hr : 5*(n+1) ≤ 12*k) :
    |grid n N j (n-k) true| ≤ q K^k *
      (2^28 * 2^(9*(n+1)) * Real.sqrt (q K) ^ (n+1-k)) := by
  rw [qfiber_grid N j hk,sum_comm]
  refine abs_monic_sum fun z hz => ?_
  by_cases h : ∃ B f, qfiber n k N B f z ≠ 0
  · obtain ⟨B,f,hf⟩ := h
    obtain ⟨_,hn,_,hs⟩ := qfiber_coprime hk hz hf
    rw [grid_as_mixed hN hj' hk hz,abs_mul]
    have hp : 3 ≤ ringChar K := by
      have := (CharP.char_is_prime K (ringChar K)).two_le
      have := odd_char ho
      omega
    have hd := (mem_M.mp hz).natDegree_eq
    have ht : n+1 < ringChar K * (z.natDegree+1) := by
      have := Nat.mul_le_mul_right (z.natDegree+1) hp
      omega
    refine (mul_le_of_le_one_right (abs_nonneg _) (GFG.mu_abs z)).trans
      ((mask_bound ho hq (by unfold outerCut at hj;omega) (mem_M.mp hz).monic hs hn _
        (mem_M.mp hN).monic ht le_rfl (by omega)).trans ?_)
    rw [slicePrice,hd,(mem_M.mp hN).natDegree_eq,← mul_assoc,← pow_add,← pow_add,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  push Not at h
  simp only [h,sum_const_zero,abs_zero]
  positivity

set_option maxRecDepth 4096 in
theorem mixed_scale {r : ℝ} (hr : Huge r)
    (hk : k ≤ n) (hc : 125*k ≤ 111*(n+1)+250) :
    ((n:ℝ)+1)^4 * (r^k *
      (2^28 * 2^(9*(n+1)) * Real.sqrt r ^ (n+1-k))) ≤
      2^44 * r * target r n := by
  have h1 : 1 ≤ r := le_trans (by norm_num) (large_field hr)
  have h0 := zero_lt_one.trans_le h1
  have hs := small_fourth (n+1)
  rw [Nat.cast_add,Nat.cast_one] at hs
  have hc' : 125*(k:ℝ) ≤ 111*((n:ℝ)+1)+250 := by exact_mod_cast hc
  have h₁ : 4*(↑((n+1)/4):ℝ) ≤ (n:ℝ)+1 := by
    exact_mod_cast (show 4*((n+1)/4) ≤ n+1 by omega)
  have h := slope_scale hr n ((n+1)/4+9*(n+1))
    (x:= (k:ℝ)+1/2*↑(n+1-k)-1)
    (by rw [Nat.cast_sub (show k ≤ n+1 by omega)];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [Real.rpow_sub_one h0.ne',Real.rpow_add h0,Real.rpow_natCast,
    Real.rpow_mul_natCast h0.le,← Real.sqrt_eq_rpow,mul_div_assoc',
    div_le_iff₀ h0,pow_add] at h
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2^44)
  linarith only [h']

def corner (n : ℕ) (N : K[X]) : ℝ :=
  ∑ j ∈ Icc (outerCut n+1) (n+1), ∑ k ∈ Icc (rayCut n+1) n,
    (j:ℝ)*k*(if narrowDerivative K n j k ∧ 111*(n+1)+250 < 125*k
      then grid n N j (n-k) true else 0)

set_option maxRecDepth 4096 in
theorem corner_diff (ho : Odd (Fintype.card K)) (hr : Huge (q K))
    (hn : 2 ≤ n) (hN : N ∈ M K (n+1)) :
    |slopeRest n N - corner n N| ≤ 2^44 * q K * target (q K) n := by
  have hq : 0 < q K := by unfold q;positivity
  have ht := target_pos hq n
  rw [slopeRest,corner,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib,← mul_sub]
  apply weighted_grid_estimate (by positivity)
  · rw [Nat.card_Icc]; exact_mod_cast (show n+1-(rayCut n+1) ≤ n+1 by omega)
  · exact fun _ hk => (mem_Icc.mp hk).2
  intro j hj hj' k hk
  by_cases hy : narrowDerivative K n j k
  · rw [ite_eq_left hy]
    split
    · rw [sub_self,abs_zero,mul_zero];positivity
    rename_i he
    rw [sub_zero]
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
    have h₃ : 5*(n+1) ≤ 12*k := by unfold rayCut at h₁;omega
    have h₄ : 2^24 < q K := lt_trans (by norm_num : (2:ℝ)^24 < 10^200) hr
    have hgap : 125*k ≤ 111*(n+1)+250 := le_of_not_gt fun hx => he ⟨hy,hx⟩
    refine (mul_le_mul_of_nonneg_left (mixed_grid ho h₄ hn hN hj hj' h₂ h₃)
      (by positivity)).trans (mixed_scale hr h₂ hgap)
  simp only [hy,false_and,ite_false,sub_self,abs_zero,mul_zero]
  positivity

set_option maxRecDepth 4096 in
theorem corner_iff (ho : Odd (Fintype.card K)) (hr : Huge (q K)) :
    HasUniformBound K deltaG ↔ HasUniformBound K corner := by
  rw [slope_iff ho hr]
  have hp : 0 < q K := by unfold q;positivity
  have ha : 0 ≤ 2^44 * q K := by positivity
  constructor
  · apply has_bound_of_diff ha
    intro n hn N hN
    rw [abs_sub_comm]
    exact corner_diff ho hr hn hN
  exact has_bound_of_diff ha (fun _ hn _ hN => corner_diff ho hr hn hN)

theorem corner_width (hj : outerCut n < j) (hk : k ≤ n)
    (hc : 111*(n+1)+250 < 125*k) :
    389*(n+1)+500 ≤ 500*GFG.width j (n-k) := by
  unfold outerCut at hj
  unfold GFG.width
  omega

end Label
end
end GFGStep
end

/- CornerPower -/
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG TgfqtShortProof Filter Dwork
open UniqueFactorizationMonoid
open GFGSeries (Valid prodP)
variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
variable {D f g N c z B Q P a b w : F[X]} {j k l m n r t d : ℕ} {σ : Bool} {ρ : ℝ}

variable {H : ℝ}

def cornerPower (d l : ℕ) : ℝ :=
  max ((l:ℝ)-(d:ℝ)/16) (23*(l:ℝ)/25)

def cornerCost (d l : ℕ) (r H : ℝ) : ℝ :=
  2^d * Tower.shortMass l (d+l) * r^(cornerPower d l + H)

set_option maxRecDepth 4096 in
theorem corner_price {r : ℝ} (hr : Huge r) (H : ℝ) (hm : k+m+l = n)
    (hl : 389*(n+1)+500 ≤ 500*l) :
    ((n:ℝ)+1)^4 * (r^m * (r^k * cornerCost (n+1) l r H)) ≤
      2^40 * r^H * target r n := by
  have h1 : 1 ≤ r := le_trans (by norm_num) (large_field hr)
  have h0 := zero_lt_one.trans_le h1
  have hs := small_fourth (n+1)
  rw [Nat.cast_add,Nat.cast_one] at hs
  have he : (k:ℝ)+m+l=n := by exact_mod_cast hm
  have hf : 389*((n:ℝ)+1)+500 ≤ 500*l := by exact_mod_cast hl
  let a := n+1+l
  have h₁ : 4*(↑((n+1)/4):ℝ) ≤ (n:ℝ)+1 := by
    exact_mod_cast (show 4*((n+1)/4) ≤ n+1 by omega)
  have h₂ : 2*(↑(a/2):ℝ) ≤ ((n:ℝ)+1)+l := by
    exact_mod_cast (show 2*(a/2) ≤ n+1+l by unfold a;omega)
  have h := slope_scale hr n ((n+1)/4+((n+1)+(5*a+a/2+l)))
    (x:=(m:ℝ)+k+cornerPower (n+1) l) (by
      unfold a at *
      unfold cornerPower
      push_cast
      have hx : (l:ℝ) ≤ n := by exact_mod_cast (show l ≤ n by omega)
      rcases le_total ((l:ℝ)-((n:ℝ)+1)/16) (23*(l:ℝ)/25) with h|h
      · rw [max_eq_right h];linarith [Nat.cast_nonneg (α:=ℝ) l]
      rw [max_eq_left h];linarith [Nat.cast_nonneg (α:=ℝ) l])
  rw [Real.rpow_add h0,Real.rpow_add h0,Real.rpow_natCast,Real.rpow_natCast,
    pow_add,pow_add _ (n+1)] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2^40 * r^H by positivity)
  refine (mul_le_mul_of_nonneg_right hs (by unfold cornerCost Tower.shortMass;positivity)).trans ?_
  unfold cornerCost Tower.shortMass
  rw [Real.rpow_add h0]
  exact le_trans (le_of_eq (by unfold a;ring : _ = _)) h'

def CornerRange (F : Type) [Field F] [Fintype F] (H : ℝ) : Prop :=
  ∀ (n j k : ℕ), 2 ≤ n → outerCut n < j → j ≤ n+1 → rayCut n < k → k ≤ n →
    narrowDerivative F n j k → 111*(n+1)+250 < 125*k →
    ∀ (N c Q z B : F[X]), IsMonicOfDegree N (n+1) → IsMonicOfDegree c j →
      IsMonicOfDegree Q (n-k) → IsMonicOfDegree z k → IsMonicOfDegree B (n+1-j) →
      Good N B Q → B*c+Q*z=N →
      Across (GFG.width j (n-k)) c Q z B (cornerPower (n+1) (GFG.width j (n-k)) + H)

set_option maxRecDepth 4096 in
theorem corner_cell (ho : Odd (Fintype.card F)) (hr : Huge (q F))
    (h : CornerRange F H) (hn : 2 ≤ n) (hN : IsMonicOfDegree N (n+1))
    (hj : outerCut n < j) (hj' : j ≤ n+1) (hk : rayCut n < k) (hk' : k ≤ n)
    (hu : narrowDerivative F n j k) (hv : 111*(n+1)+250 < 125*k)
    (hb : IsMonicOfDegree B (n+1-j)) (hq : IsMonicOfDegree Q (n-k)) :
    |cell n N j (n-k) true B Q| ≤ cornerCost (n+1) (GFG.width j (n-k)) (q F) H := by
  have hq₁ : 0 < q F := by unfold q;positivity
  by_cases hg : Good N B Q
  · obtain ⟨hj₁,hk₁,h₁,_⟩ := outer_width hj hj' hk hk'
    have hd : IsMonicOfDegree N (n-k + (n+1-j + GFG.width j (n-k) + 1)) := by
      rw [show n-k + (n+1-j + GFG.width j (n-k) + 1) = n+1 by omega]
      exact hN
    obtain ⟨c,z,hc,hz,he⟩ := center_exists hd hb hq hg.1
    have hf := fiber_sum hc hz he hb hq hg (fun x y => mu x * sideMu true Q y)
    rw [← add_assoc (n-k),← hj₁,← hk₁] at hf
    rw [cell,Nat.sub_sub_self hk',hf]
    rw [← add_assoc (n-k),← hj₁] at hc
    rw [← hk₁] at hz
    have hh := h n j k hn hj hj' hk hk' hu hv _ _ _ _ _ hN hc hq hz hb hg he
    have hq₂ : (2:ℝ)^24 < q F := lt_trans (by norm_num : (2:ℝ)^24 < 10^200) hr
    have hm : FormDegree (GFG.width j (n-k)) j c Q :=
      ⟨by omega,hc,Or.inr (by rw [hq.natDegree_eq];omega)⟩
    have hm' : FormDegree (GFG.width j (n-k)) k z (-B) :=
      ⟨by omega,hz,Or.inr (by rw [natDegree_neg,hb.natDegree_eq];omega)⟩
    have hbound := through_tower ho hq₂ hm hm' (by omega) hN hg hq.monic hb.monic he hh
    rw [show j+k=n+1+GFG.width j (n-k) by omega] at hbound
    exact hbound
  · rw [cell,bad_fiber _ _ hg (fun x y => mu x * sideMu true Q y),abs_zero]
    unfold cornerCost Tower.shortMass
    positivity

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem from_corner (ho : Odd (Fintype.card F)) (hr : Huge (q F))
    (h : CornerRange F H) : HasUniformBound F deltaG := by
  have hp : 0 < q F := by unfold q;positivity
  refine (Label.corner_iff ho hr).mpr ⟨2^40 * q F^H,by positivity,fun n hn N hN => ?_⟩
  have ht := target_pos hp n
  apply weighted_grid_estimate (by positivity)
  · rw [Nat.card_Icc]; exact_mod_cast (show n+1-(rayCut n+1) ≤ n+1 by omega)
  · exact fun _ hk => (mem_Icc.mp hk).2
  intro j hj hj' k hk
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  split
  · rename_i hc
    have hm := (outer_width hj hj' hl hu).2.2.1
    have hw := Label.corner_width hj hu hc.2
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (corner_price hr H hm hw)
    apply abs_monic_sum
    intro B hb
    apply abs_monic_sum
    intro Q hq
    exact corner_cell ho hr h hn (mem_M.mp hN) hj hj' hl hu hc.1 hc.2
      (mem_M.mp hb) (mem_M.mp hq)
  rw [abs_zero,mul_zero]; positivity

end
end GFGStep
end

/- GwxData -/
section
open Finset Polynomial
open scoped Classical

namespace GFGStep.GWX
noncomputable section
open GFG UniqueFactorizationMonoid

variable {F E : Type} [Field F] [Field E]
variable {N B Q f g c z P w : F[X]} {l j k n d : ℕ}

structure Family (l d : ℕ) (N c Q z B : F[X]) : Prop where
  target : IsMonicOfDegree N d
  first : c.Monic
  second : z.Monic
  slopeQ : Q.Monic
  slopeB : B.Monic
  good : Good N B Q
  center : B*c+Q*z=N
  leftDeg : c.natDegree = Q.natDegree + l + 1
  rightDeg : z.natDegree = B.natDegree + l

theorem of_corner (hj : outerCut n < j) (hj' : j ≤ n+1) (hk : rayCut n < k) (hk' : k ≤ n)
    (hN : IsMonicOfDegree N (n+1)) (hc : IsMonicOfDegree c j)
    (hq : IsMonicOfDegree Q (n-k)) (hz : IsMonicOfDegree z k)
    (hb : IsMonicOfDegree B (n+1-j)) (h : Good N B Q) (he : B*c+Q*z=N) :
    Family (GFG.width j (n-k)) (n+1) N c Q z B := by
  obtain ⟨ha,ha',_⟩ := outer_width hj hj' hk hk'
  refine ⟨hN,hc.monic,hz.monic,hq.monic,hb.monic,h,he,?_,?_⟩
  · rw [hc.natDegree_eq,hq.natDegree_eq];exact ha
  rw [hz.natDegree_eq,hb.natDegree_eq];exact ha'

theorem Family.extend (h : Family l d N c Q z B) (ι : F →+* E) :
    Family l d (N.map ι) (c.map ι) (Q.map ι) (z.map ι) (B.map ι) := by
  let φ := Polynomial.mapRingHom ι
  refine ⟨⟨(natDegree_map ι).trans h.target.natDegree_eq,h.target.monic.map ι⟩,
    h.first.map ι,h.second.map ι,h.slopeQ.map ι,h.slopeB.map ι,
    ⟨h.good.1.map φ,h.good.2.1.map φ,h.good.2.2.map φ⟩,?_,?_,?_⟩
  · rw [← h.center,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul]
  · simpa only [natDegree_map] using h.leftDeg
  simpa only [natDegree_map] using h.rightDeg

theorem Family.stable (h : Family l d N c Q z B) (hw : w.degree < ↑l) :
    IsMonicOfDegree (c+Q*w) c.natDegree ∧ IsMonicOfDegree (z-B*w) z.natDegree := by
  by_cases hl : l = 0
  · have hw' : w = 0 := by simpa [hl,degree_eq_bot] using hw
    simp only [hw',mul_zero,add_zero,sub_zero]
    exact ⟨⟨rfl,h.first⟩,⟨rfl,h.second⟩⟩
  obtain ⟨t,rfl⟩ := exists_polyOf.mpr hw
  have h₁ := h.leftDeg
  have h₂ := h.rightDeg
  have hc : FormDegree l c.natDegree c Q := ⟨by omega,⟨rfl,h.first⟩,Or.inr (by omega)⟩
  have hz : FormDegree l z.natDegree z (-B) :=
    ⟨by omega,⟨rfl,h.second⟩,Or.inr (by rw [natDegree_neg];omega)⟩
  rw [sub_eq_add_neg,← neg_mul]
  exact ⟨hc.stable t,hz.stable t⟩

theorem Family.sum_degrees (h : Family l d N c Q z B) :
    c.natDegree + z.natDegree = d + l := by
  have h1 := h.leftDeg
  have h2 := h.rightDeg
  have hbc := natDegree_mul h.slopeB.ne_zero h.first.ne_zero
  have hqz := natDegree_mul h.slopeQ.ne_zero h.second.ne_zero
  have hn := h.target.natDegree_eq
  rw [← h.center,natDegree_add_eq_left_of_natDegree_lt (by omega)] at hn
  omega

theorem Family.over_field [Fintype E] (h : Family l d N c Q z B) (ι : F →+* E) :
    jointProduct l (c.map ι) (Q.map ι) (z.map ι) (B.map ι) =
      filtered l (N.map ι) (c.map ι) (Q.map ι) (z.map ι) (B.map ι) :=
  joint_eq_filtered (h.extend ι).good (h.extend ι).center l

end
end GFGStep.GWX
end

/- GwxBudget -/
section
open Finset Polynomial
open scoped Classical

namespace GFGStep.GWX
noncomputable section
open GFG UniqueFactorizationMonoid

variable {F E : Type} [Field F] [Field E]
variable {N B Q f g c z P w : F[X]} {l j k n d : ℕ}

theorem budget_iff (d l : ℕ) :
    (l:ℝ) ≤ cornerPower d l + 3 ↔ l ≤ 37 ∨ d ≤ 48 := by
  unfold cornerPower
  have h₁ : (l:ℝ) ≤ (l:ℝ)-(d:ℝ)/16+3 ↔ d ≤ 48 := by
    rw [show d ≤ 48 ↔ (d:ℝ) ≤ 48 by norm_cast]
    constructor <;> intro h <;> linarith
  have h₂ : (l:ℝ) ≤ 23*(l:ℝ)/25+3 ↔ l ≤ 37 := by
    have h : 2*l ≤ 75 ↔ l ≤ 37 := by omega
    rw [← h,show 2*l ≤ 75 ↔ (2:ℝ)*l ≤ 75 by norm_cast]
    constructor <;> intro h <;> linarith
  rw [← h₂,← h₁,← max_add_add_right,le_max_iff,or_comm]

theorem beta_nonneg (d l : ℕ) : 0 ≤ cornerPower d l :=
  le_trans (by positivity) (le_max_right _ _ : 23*(l:ℝ)/25 ≤ cornerPower d l)

variable [Fintype F]

theorem field_one (F : Type) [Field F] [Fintype F] : 1 ≤ q F := by
  unfold q
  exact_mod_cast (show 1 ≤ Fintype.card F from Fintype.card_pos)

theorem joint_count (l : ℕ) (c Q z B : F[X]) :
    |jointProduct l c Q z B| ≤ q F ^ l := by
  unfold jointProduct
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _w ∈ box F l, (1:ℝ) := sum_le_sum (fun _ _ => mu_abs _)
    _ = _ := by rw [sum_const,card_box,nsmul_eq_mul,mul_one,Nat.cast_pow]; rfl

theorem count_across {x : ℝ} (hx : (l:ℝ) ≤ x) (c Q z B : F[X]) :
    Across l c Q z B x := by
  refine ⟨1,1,le_rfl,zero_le_one,?_⟩
  intro a _ E _ _ ι _
  apply (joint_count ..).trans
  rw [one_mul,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (field_one E) hx

def Tail (l : ℕ) (N c Q z B : F[X]) (x : ℝ) : Prop :=
  ∃ (t : ℕ) (C R : ℝ), 1 ≤ t ∧ 0 ≤ C ∧ 1 ≤ R ∧
    ∀ (a : ℕ), 1 ≤ a → ∀ (E : Type) [Field E] [Fintype E] (ι : F →+* E),
    Fintype.card E = Fintype.card F ^ (t*a+1) → R ≤ q E →
    |filtered l (N.map ι) (c.map ι) (Q.map ι) (z.map ι) (B.map ι)| ≤ C * q E ^ x

theorem Family.absorb (h : Family l d N c Q z B) {x : ℝ} (hx : 0 ≤ x)
    (ht : Tail l N c Q z B x) : Across l c Q z B x := by
  obtain ⟨t,C,R,ht,hC,hR,hh⟩ := ht
  have hr := zero_lt_one.trans_le hR
  refine ⟨t,max C (R^l),ht,le_trans hC (le_max_left ..),?_⟩
  intro a ha E _ _ ι hE
  have he := field_one E
  by_cases hl : R ≤ q E
  · rw [h.over_field ι]
    exact (hh a ha E ι hE hl).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (by linarith) _))
  exact (joint_count ..).trans ((pow_le_pow_left₀ (zero_le_one.trans he) (le_of_not_ge hl) l).trans
    ((le_max_right ..).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow he hx))))

end
end GFGStep.GWX
end

/- GwxBridge -/
section
open Finset Polynomial
open scoped Classical

namespace GFGStep.GWX
noncomputable section
open GFG UniqueFactorizationMonoid

variable {F E : Type} [Field F] [Field E]
variable {N B Q f g c z P w : F[X]} {l j k n d : ℕ}

def Frozen : Prop := (
by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
    let q := Fintype.card F
    Odd q → 10^200 < q →
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → F)).image (fun a =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.monomial i.1 (a i))
    let L := fun f : Polynomial F =>
      if h : ∃ (p : Polynomial F) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f=p^k then
        ((Classical.choose h).natDegree : ℝ) else 0
    let S := fun D : Polynomial F => ∏' p : Polynomial F, if p.Monic ∧ Irreducible p then
      if p ∣ D then (1 - 1 / (q : ℝ) ^ p.natDegree)⁻¹
      else 1 - 1 / ((q : ℝ) ^ p.natDegree - 1)^2 else 1
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 3 ≤ d → ∀ N ∈ M d,
      |(∑ f ∈ M (d-1), L f * L (N-f)) - (q:ℝ)^(d-1) * S N| ≤ C * (q:ℝ)^((23:ℝ)*d/24))

set_option maxRecDepth 4096 in
theorem of_uniform (h : ∀ (F : Type) [Field F] [Fintype F],
    Odd (Fintype.card F) → Huge (q F) → HasUniformBound F deltaG) : Frozen := by
  intro K _ _ qK ho hq M' L' S'
  obtain ⟨C,hC,h⟩ := h K ho (field_real hq)
  refine ⟨C,hC,?_⟩
  intro d hd N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hb := h n (by omega) N hN
  rw [target,← Nat.cast_succ] at hb
  exact hb

set_option maxRecDepth 4096 in
theorem of_large_char (h : ∀ (F : Type) [Field F] [Fintype F],
    Odd (Fintype.card F) → Huge (q F) → 11 ≤ ringChar F → HasUniformBound F deltaG) :
    Frozen := by
  refine of_uniform (fun K _ _ ho hq => ?_)
  by_cases hp : 11 ≤ ringChar K
  · exact h K ho hq hp
  have hp' : ringChar K ≤ 7 := by
    have hh := CharP.char_is_prime K (ringChar K)
    have h8 : ringChar K ≠ 8 := fun he => (by decide : ¬ Nat.Prime 8) (he ▸ hh)
    have h9 : ringChar K ≠ 9 := fun he => (by decide : ¬ Nat.Prime 9) (he ▸ hh)
    have h10 : ringChar K ≠ 10 := fun he => (by decide : ¬ Nat.Prime 10) (he ▸ hh)
    omega
  exact Label.goldbach_char_le_seven ho hq hp'

set_option maxRecDepth 4096 in
def LargeCells (F : Type) [Field F] [Fintype F] (H : ℝ) : Prop :=
  ∀ (n j k : ℕ), 2 ≤ n → outerCut n < j → j ≤ n+1 → rayCut n < k → k ≤ n →
    narrowDerivative F n j k → 111*(n+1)+250 < 125*k →
    48 < n+1 → 37 < GFG.width j (n-k) →
    ∀ (N c Q z B : F[X]), Family (GFG.width j (n-k)) (n+1) N c Q z B →
    c.natDegree = j → z.natDegree = k →
    Tail (GFG.width j (n-k)) N c Q z B (cornerPower (n+1) (GFG.width j (n-k)) + H)

variable [Fintype F] {H : ℝ}

set_option maxRecDepth 4096 in
theorem to_corner (hH : 3 ≤ H) (h : LargeCells F H) : CornerRange F H := by
  intro n j k hn hj hj' hk hk' hu hv N c Q z B hN hc hq hz hb hg he
  let L := GFG.width j (n-k)
  by_cases hs : L ≤ 37 ∨ n+1 ≤ 48
  · exact count_across (((budget_iff (n+1) L).mpr hs).trans
      (add_le_add_right hH _)) c Q z B
  have hf := of_corner hj hj' hk hk' hN hc hq hz hb hg he
  exact hf.absorb (add_nonneg (beta_nonneg ..) (by linarith))
    (h n j k hn hj hj' hk hk' hu hv (by omega) (by omega)
      N c Q z B hf hc.natDegree_eq hz.natDegree_eq)

set_option maxRecDepth 4096 in
theorem of_large_cells (hH : 3 ≤ H) (h : ∀ (K : Type) [Field K] [Fintype K],
    Odd (Fintype.card K) → Huge (q K) → 11 ≤ ringChar K → LargeCells K H) :
    Frozen :=
  of_large_char fun K _ _ ho hr hp => from_corner ho hr (to_corner hH (h K ho hr hp))

end
end GFGStep.GWX
end
