import Zsqrt2FiniteTernaryAndChen

/-!
# Mitsui's odd-target asymptotic and even-target density in ℤ[√2]

This file connects two explicit analytic hypotheses with the registered
ternary Goldbach statement. It proves the finite embedding-box exceptional-set
inequality, including its boundary and denominator estimates, inside Lean.
See Mitsui.md for the specialized source theorems and the replay commands.
-/

namespace Zsqrt2GoldbachEvidence

/-! ## The ordered representation count in Theorem 10.1 -/

def orderedTriples (z : R) : Set (R × R × R) :=
  {t | Prime t.1 ∧ Prime t.2.1 ∧ Prime t.2.2 ∧ TotallyPositive t.1 ∧
    TotallyPositive t.2.1 ∧ TotallyPositive t.2.2 ∧ z=t.1+t.2.1+t.2.2}

private def possibleTerm (z : R) : Finset R :=
  ((Finset.Icc (0:ℤ) z.re) ×ˢ Finset.Icc (-z.re) z.re).image
    (fun indices => (⟨indices.1,indices.2⟩ : R))

private theorem mem_possibleTerm {z w : R} (tw : TotallyPositive w) (h : w.re≤z.re) :
    w ∈ possibleTerm z := by
  obtain ⟨ha,hn⟩ := tw
  rw [Zsqrtd.norm_def] at hn
  have hhi : w.im≤w.re := by
    by_contra hc
    have hh := mul_nonneg (by omega : 0≤w.im-w.re) (by omega : 0≤w.im+w.re)
    nlinarith only [hh,hn,sq_nonneg w.im]
  have hlo : -w.re≤w.im := by
    by_contra hc
    have hh := mul_nonneg (by omega : 0≤ -w.im-w.re) (by omega : 0≤ -w.im+w.re)
    nlinarith only [hh,hn,sq_nonneg w.im]
  exact Finset.mem_image.mpr ⟨(w.re,w.im),Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨ha.le,h⟩,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩,rfl⟩

theorem finite_orderedTriples (z : R) : (orderedTriples z).Finite := by
  classical
  refine (possibleTerm z ×ˢ (possibleTerm z ×ˢ possibleTerm z)).finite_toSet.subset ?_
  rintro ⟨p,q,r⟩ ⟨_,_,_,tp,tq,tr,hz⟩
  have he : z.re=p.re+q.re+r.re := congrArg Zsqrtd.re hz
  have hp : 0<p.re := tp.1
  have hq : 0<q.re := tq.1
  have hr : 0<r.re := tr.1
  exact Finset.mem_product.mpr ⟨mem_possibleTerm (w:=p) tp (by omega),Finset.mem_product.mpr
    ⟨mem_possibleTerm (w:=q) tq (by omega),mem_possibleTerm (w:=r) tr (by omega)⟩⟩

theorem orderedTriples_pos_iff (z : R) : 0<(orderedTriples z).ncard ↔ TernaryAt z := by
  rw [Set.ncard_pos (finite_orderedTriples z)]
  constructor
  · rintro ⟨⟨p,q,r⟩,ht⟩
    exact ⟨p,q,r,ht⟩
  · rintro ⟨p,q,r,ht⟩
    exact ⟨⟨p,q,r⟩,ht⟩

noncomputable def normalizedOddCount (z : R) : ℝ :=
  ((orderedTriples z).ncard : ℝ)*(Real.log (z.norm:ℝ))^3/(z.norm:ℝ)^2

def BalancedOddTarget (z : R) : Prop :=
  TotallyPositive z ∧ -z.re≤2*z.im ∧ 2*z.im≤z.re ∧ ¬rootTwo∣z

/-- The specialization of Mitsui 10.1 needed here. The field constant times
the singular series is uniformly bounded below and the normalized count
differs from it by an error tending uniformly to zero with the target norm. -/
def MitsuiOddAsymptotic : Prop :=
  ∃ main : R → ℝ, ∃ c : ℝ, 0<c ∧
    (∀ z : R, BalancedOddTarget z → c ≤ main z) ∧
    ∀ ε : ℝ, 0<ε → ∃ M : ℕ, ∀ z : R, BalancedOddTarget z → (M:ℤ)≤z.norm →
      |normalizedOddCount z-main z|≤ε

theorem balanced_odd_ternary_of_Mitsui_asymptotic (h : MitsuiOddAsymptotic) :
    ∃ M : ℕ, ∀ z : R, TotallyPositive z → -z.re≤2*z.im → 2*z.im≤z.re →
      (M:ℤ)≤z.norm → ¬rootTwo∣z → TernaryAt z := by
  obtain ⟨main,c,hc,hmain,herr⟩ := h
  obtain ⟨M,hM⟩ := herr (c/2) (half_pos hc)
  refine ⟨M,?_⟩
  intro z tz hl hu hn ho
  have hz : BalancedOddTarget z := ⟨tz,hl,hu,ho⟩
  apply (orderedTriples_pos_iff z).mp
  by_contra hc0
  have hzero : (orderedTriples z).ncard=0 := by omega
  have hfit := (abs_le.mp (hM z hz hn)).1
  simp [normalizedOddCount,hzero] at hfit
  linarith [hmain z hz]

/-! ## Pointwise odd targets and finite embedding boxes -/

theorem odd_ternary_of_balanced_odd {M : ℕ} (h : ∀ w : R, TotallyPositive w →
    -w.re ≤ 2*w.im → 2*w.im ≤ w.re → (M:ℤ) ≤ w.norm → ¬rootTwo∣w → TernaryAt w)
    (z : R) (tz : TotallyPositive z) (hN : (M:ℤ) ≤ z.norm) (ho : ¬rootTwo∣z) : TernaryAt z := by
  obtain ⟨w,e,tw,hn,hl,hu,he,te,_,hz⟩ := balanced_representative_unit tz
  have how : ¬rootTwo∣w := by
    intro hw
    apply ho
    rw [hz]
    exact dvd_mul_of_dvd_left hw e
  rw [hz]
  exact ternary_mul_positive_unit (h w tw hl hu (by omega) how) e he te

/-- Under the odd part of Mitsui 10.1, the full registered ternary statement
is equivalent to bounded norm among its totally positive even exceptions. -/
theorem ternary_iff_bounded_even_exceptions {M : ℕ} (hodd : ∀ w : R, TotallyPositive w →
    -w.re ≤ 2*w.im → 2*w.im ≤ w.re → (M:ℤ) ≤ w.norm → ¬rootTwo∣w → TernaryAt w) :
    (∃ N : ℕ, ∀ z : R, TotallyPositive z → (N:ℤ) ≤ z.norm → TernaryAt z) ↔
    ∃ B : ℕ, ∀ z : R, TotallyPositive z → rootTwo∣z → ¬TernaryAt z → z.norm≤(B:ℤ) := by
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N,?_⟩
    intro z tz _ hf
    by_contra h
    exact hf (hN z tz (by omega))
  · rintro ⟨B,hB⟩
    refine ⟨max M (B+1),?_⟩
    intro z tz hn
    by_cases he : rootTwo∣z
    · by_contra ht
      have := hB z tz he ht
      omega
    · exact odd_ternary_of_balanced_odd hodd z tz (by omega) he

noncomputable def sigmaPlus (z : R) : ℝ := z.re + (z.im : ℝ)*Real.sqrt 2
noncomputable def sigmaMinus (z : R) : ℝ := z.re - (z.im : ℝ)*Real.sqrt 2

def InEmbeddingBox (X : ℕ) (z : R) : Prop :=
  0 < sigmaPlus z ∧ sigmaPlus z ≤ X ∧ 0 < sigmaMinus z ∧ sigmaMinus z ≤ X

private theorem box_coordinates {X : ℕ} {z : R} (hz : InEmbeddingBox X z) :
    0 ≤ z.re ∧ z.re ≤ (X:ℤ) ∧ -(X:ℤ) ≤ z.im ∧ z.im ≤ (X:ℤ) := by
  obtain ⟨hp,hP,hm,hM⟩ := hz
  unfold sigmaPlus at hp hP
  unfold sigmaMinus at hm hM
  have hr0 : 0 ≤ (z.re:ℝ) := by linarith
  have hr1 : (z.re:ℝ) ≤ X := by linarith
  have hs : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hlow : -(X:ℝ) ≤ z.im := by
    by_contra h
    have hs' := mul_le_mul_of_nonpos_left hs (show (z.im:ℝ) ≤ 0 by
      have := Nat.cast_nonneg (α:=ℝ) X
      linarith)
    linarith
  have hhigh : (z.im:ℝ) ≤ X := by
    by_contra h
    have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ (z.im:ℝ) by
      have := Nat.cast_nonneg (α:=ℝ) X
      linarith)
    linarith
  exact ⟨by exact_mod_cast hr0,by exact_mod_cast hr1,by exact_mod_cast hlow,
    by exact_mod_cast hhigh⟩

/-- Mitsui's positive embedding box A(X) for the two real places. -/
noncomputable def embeddingBox (X : ℕ) : Finset R := by
  classical
  let pairs := (Finset.Icc (0:ℤ) X) ×ˢ (Finset.Icc (-(X:ℤ)) X)
  exact (pairs.image (fun c => (⟨c.1,c.2⟩ : R))).filter (InEmbeddingBox X)

theorem mem_embeddingBox {X : ℕ} {z : R} : z ∈ embeddingBox X ↔ InEmbeddingBox X z := by
  classical
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2
  · intro hz
    obtain ⟨h0,h1,h2,h3⟩ := box_coordinates hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(z.re,z.im),Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨h0,h1⟩,Finset.mem_Icc.mpr ⟨h2,h3⟩⟩,rfl⟩,hz⟩

def PositiveBinaryAt (z : R) : Prop := ∃ p q : R, Prime p ∧ Prime q ∧
    TotallyPositive p ∧ TotallyPositive q ∧ z=p+q

noncomputable def evenExceptions (P : R → Prop) (X : ℕ) : Finset R := by
  classical
  exact (embeddingBox X).filter (fun z => rootTwo∣z ∧ ¬P z)

private noncomputable def side (plus : Bool) (z : R) : ℝ :=
  if plus then sigmaPlus z else sigmaMinus z

private noncomputable def strip (plus : Bool) (X : ℕ) : Finset R := by
  classical
  exact (embeddingBox X).filter (fun z => side plus z ≤ 4)

private theorem strip_card (plus : Bool) (X : ℕ) : (strip plus X).card ≤ (X+1)*4 := by
  classical
  let f (z : R) := (z.re.toNat,(z.im%4).toNat)
  let target := Finset.range (X+1) ×ˢ Finset.range 4
  have bound : (strip plus X).card ≤ target.card := by
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      have hB := mem_embeddingBox.mp (Finset.mem_filter.mp hz).1
      obtain ⟨h0,h1,_,_⟩ := box_coordinates hB
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [f]; omega),
        Finset.mem_range.mpr (by dsimp [f]; omega)⟩
    · intro x hx y hy hxy
      obtain ⟨hx0,hx1⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy0,hy1⟩ := Finset.mem_filter.mp hy
      have hxB := mem_embeddingBox.mp hx0
      have hyB := mem_embeddingBox.mp hy0
      have hxp := (box_coordinates hxB).1
      have hyp := (box_coordinates hyB).1
      have hreal : x.re=y.re := by
        have h := congrArg Prod.fst hxy
        change x.re.toNat=y.re.toNat at h
        omega
      have hmod : x.im%4=y.im%4 := by
        have h := congrArg Prod.snd hxy
        change (x.im%4).toNat=(y.im%4).toNat at h
        omega
      apply Zsqrtd.ext hreal
      by_contra hne
      have hgap : (4:ℝ) ≤ |(x.im:ℝ)-(y.im:ℝ)| := by
        have h4 : (4:ℤ)≤x.im-y.im ∨ (4:ℤ)≤y.im-x.im := by omega
        rcases h4 with h | h
        · rw [abs_of_nonneg (by exact_mod_cast (show 0≤x.im-y.im by omega))]
          exact_mod_cast h
        · rw [abs_of_nonpos (by exact_mod_cast (show x.im-y.im≤0 by omega))]
          exact_mod_cast (show 4 ≤ -(x.im-y.im) by omega)
      have hroot : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      have hscaled : (4:ℝ) ≤ |(x.im:ℝ)-(y.im:ℝ)| * Real.sqrt 2 :=
        hgap.trans (le_mul_of_one_le_right (abs_nonneg _) hroot)
      obtain ⟨xp,_,xm,_⟩ := hxB
      obtain ⟨yp,_,ym,_⟩ := hyB
      have hsmall : |(x.im:ℝ)-(y.im:ℝ)| * Real.sqrt 2 < 4 := by
        rw [← abs_of_nonneg (Real.sqrt_nonneg 2),← abs_mul]
        apply abs_lt.mpr
        cases plus <;> simp [side,sigmaPlus,sigmaMinus] at hx1 hy1 <;>
          simp [sigmaPlus,sigmaMinus] at xp yp xm ym <;> rw [hreal] at xp xm hx1 <;>
          constructor <;> nlinarith
      linarith
  simpa [target] using bound

private abbrev shift : R := ⟨2,1⟩

private theorem shift_boxes {X : ℕ} {z : R} (hz : InEmbeddingBox X z)
    (hp : 4 < sigmaPlus z) (hm : 4 < sigmaMinus z) : InEmbeddingBox X (z-shift) := by
  obtain ⟨_,h1,_,h2⟩ := hz
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have h0 := Real.sqrt_nonneg 2
  have hmax : Real.sqrt 2 < 2 := by nlinarith
  have hplus : sigmaPlus (z-shift)=sigmaPlus z-(2+Real.sqrt 2) := by
    simp [sigmaPlus,shift]; ring
  have hminus : sigmaMinus (z-shift)=sigmaMinus z-(2-Real.sqrt 2) := by
    simp [sigmaMinus,shift]; ring
  unfold InEmbeddingBox
  rw [hplus,hminus]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem reinsert {z : R} (hz : PositiveBinaryAt (z-shift)) : TernaryAt z := by
  obtain ⟨p,q,hp,hq,tp,tq,hs⟩ := hz
  refine ⟨shift,p,q,(Conjectures.Goldbach.Zsqrt2PrimeNormCriterion shift).mpr (.inl (by decide)),
    hp,hq,⟨by decide,by decide⟩,tp,tq,?_⟩
  rw [add_assoc,← hs]
  abel

/-- Every interior even ternary exception maps to a binary exception in the
same embedding box. The two omitted coordinate strips contain at most 8(X+1)
lattice points in total. -/
theorem ternary_exception_bound (X : ℕ) :
    (evenExceptions TernaryAt X).card ≤ (evenExceptions PositiveBinaryAt X).card + 8*(X+1) := by
  classical
  let interior := (evenExceptions TernaryAt X).filter
    (fun z => 4<sigmaPlus z ∧ 4<sigmaMinus z)
  have hI : interior.card ≤ (evenExceptions PositiveBinaryAt X).card := by
    apply Finset.card_le_card_of_injOn (fun z => z-shift)
    · intro z hz
      obtain ⟨houter,hp,hm⟩ := Finset.mem_filter.mp hz
      obtain ⟨hB,he,ht⟩ := Finset.mem_filter.mp houter
      exact Finset.mem_filter.mpr ⟨mem_embeddingBox.mpr (shift_boxes (mem_embeddingBox.mp hB) hp hm),
        dvd_sub he (show rootTwo∣shift from ⟨⟨1,1⟩,by decide⟩),fun hw => ht (reinsert hw)⟩
    · intro x _ y _ he
      simpa only [sub_add_cancel] using congrArg (fun v : R => v+shift) he
  have hcover : evenExceptions TernaryAt X ⊆ interior ∪ (strip true X ∪ strip false X) := by
    intro z hz
    have hB := (Finset.mem_filter.mp hz).1
    by_cases hp : 4<sigmaPlus z
    · by_cases hm : 4<sigmaMinus z
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,hp,hm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hB,le_of_not_gt hm⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hB,le_of_not_gt hp⟩))
  have h0 := Finset.card_le_card hcover
  have h1 := Finset.card_union_le interior (strip true X ∪ strip false X)
  have h2 := Finset.card_union_le (strip true X) (strip false X)
  have h3 := strip_card true X
  have h4 := strip_card false X
  omega

/-- A natural-valued formulation of E(X)=o(X²). -/
def NegligibleInBoxes (E : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀, k*E X ≤ X*X

private theorem negligible_of_linear_error {A B : ℕ → ℕ} (C : ℕ)
    (bound : ∀ X, A X ≤ B X+C*(X+1)) (h : NegligibleInBoxes B) : NegligibleInBoxes A := by
  intro k
  obtain ⟨X₀,hX₀⟩ := h (2*k)
  refine ⟨max X₀ (4*C*k+1),?_⟩
  intro X hx
  have hbase := hX₀ X (by omega)
  have hbd : 2*C*k*(X+1) ≤ X*X := calc
    _ ≤ 2*C*k*(2*X) := Nat.mul_le_mul_left _ (by omega)
    _ = (4*C*k)*X := by ring
    _ ≤ _ := Nat.mul_le_mul_right X (by omega)
  have h := Nat.mul_le_mul_left (2*k) (bound X)
  nlinarith only [hbase,hbd,h]

/-- Mitsui's even binary exceptional-set estimate, used explicitly as a
hypothesis, gives density one for the even ternary conclusion. -/
theorem ternary_density_of_binary_density
    (h : NegligibleInBoxes (fun X => (evenExceptions PositiveBinaryAt X).card)) :
    NegligibleInBoxes (fun X => (evenExceptions TernaryAt X).card) :=
  negligible_of_linear_error 8 ternary_exception_bound h

noncomputable def evenTargets (X : ℕ) : Finset R := by
  classical
  exact (embeddingBox X).filter (fun z => rootTwo∣z)

/-- The even targets already include a rectangle of lattice points with
floor(X/8) choices in each direction. -/
theorem even_target_lower_bound (X : ℕ) : (X/8)^2 ≤ (evenTargets X).card := by
  classical
  let k := X/8
  let f (ij : ℕ × ℕ) : R := ⟨2*((k:ℤ)+(ij.1:ℤ)),(ij.2:ℤ)⟩
  have hcard : (Finset.range k ×ˢ Finset.range k).card ≤ (evenTargets X).card := by
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨i,j⟩ hpair
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hpair
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      refine Finset.mem_filter.mpr ⟨mem_embeddingBox.mpr ?_,?_⟩
      · have hr := Real.sqrt_nonneg 2
        have hs : Real.sqrt 2≤2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
        have h8 : (8:ℝ)*k≤X := by exact_mod_cast (show 8*k≤X by dsimp [k]; omega)
        have hri : (i:ℝ)<k := by exact_mod_cast hi'
        have hrj : (j:ℝ)<k := by exact_mod_cast hj'
        have hi0 := Nat.cast_nonneg (α:=ℝ) i
        have hj0 := Nat.cast_nonneg (α:=ℝ) j
        have hmul := mul_le_mul_of_nonneg_left hs hj0
        have hmul0 := mul_nonneg hj0 hr
        simp [InEmbeddingBox,sigmaPlus,sigmaMinus,f]
        exact ⟨by linarith,by linarith,by linarith,by linarith⟩
      · exact (RamifiedTwoProof.sqrt_dvd _).mpr ⟨(k:ℤ)+(i:ℤ),rfl⟩
    · rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ he
      have hre : 2*((k:ℤ)+i)=2*((k:ℤ)+i') := congrArg Zsqrtd.re he
      have him : (j:ℤ)=(j':ℤ) := congrArg Zsqrtd.im he
      exact Prod.ext (by omega) (by omega)
  simpa [k,pow_two] using hcard

/-- Relative to the actual number of even targets, the fraction of even
ternary exceptions tends to zero, given the binary box estimate. -/
theorem even_ternary_relative_density
    (hbin : NegligibleInBoxes (fun X => (evenExceptions PositiveBinaryAt X).card)) (k : ℕ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, k*(evenExceptions TernaryAt X).card ≤ (evenTargets X).card := by
  obtain ⟨X₀,h⟩ := ternary_density_of_binary_density hbin (256*k)
  refine ⟨max X₀ 16,?_⟩
  intro X hX
  have hc := h X (by omega)
  dsimp at hc
  have hstep : X≤16*(X/8) := by omega
  have hsq := Nat.mul_le_mul hstep hstep
  have hbound : X*X≤256*(X/8)^2 := by nlinarith only [hsq]
  have hlow := even_target_lower_bound X
  have hc' : 256*(k*(evenExceptions TernaryAt X).card) ≤ X*X := by
    simpa only [Nat.mul_assoc] using hc
  omega

private theorem box_totally_positive {X : ℕ} {z : R} (hz : InEmbeddingBox X z) :
    TotallyPositive z := by
  obtain ⟨hp,_,hm,_⟩ := hz
  unfold sigmaPlus at hp
  unfold sigmaMinus at hm
  have hreal : 0 < (z.re:ℝ) := by linarith
  have hn : (z.norm:ℝ) =
      ((z.re:ℝ)+(z.im:ℝ)*Real.sqrt 2)*((z.re:ℝ)-(z.im:ℝ)*Real.sqrt 2) := by
    rw [Zsqrtd.norm_def]
    push_cast
    calc
      _ = (z.re:ℝ)^2-(z.im:ℝ)^2*(Real.sqrt 2)^2 := by
        rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]; ring
      _ = _ := by ring
  exact ⟨by exact_mod_cast hreal,by exact_mod_cast (show (0:ℝ)<z.norm by
    rw [hn]; exact mul_pos hp hm)⟩

private noncomputable def smallNorm (M X : ℕ) : Finset R := by
  classical
  exact (embeddingBox X).filter (fun z => z.norm < (M:ℤ))

private theorem small_norm_card (M X : ℕ) : (smallNorm M X).card ≤ 2*M*(X+1) := by
  classical
  let f (z : R) := (z.re.toNat,z.norm.toNat,decide (z.im<0))
  let target := Finset.range (X+1) ×ˢ (Finset.range M ×ˢ (Finset.univ : Finset Bool))
  have hh : (smallNorm M X).card ≤ target.card := by
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      obtain ⟨hb,hs⟩ := Finset.mem_filter.mp hz
      have hbox := mem_embeddingBox.mp hb
      obtain ⟨h0,h1,_,_⟩ := box_coordinates hbox
      have hn := (box_totally_positive hbox).2
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [f]; omega),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [f]; omega),Finset.mem_univ _⟩⟩
    · intro x hx y hy he
      have hxB := mem_embeddingBox.mp (Finset.mem_filter.mp hx).1
      have hyB := mem_embeddingBox.mp (Finset.mem_filter.mp hy).1
      have hx0 := (box_coordinates hxB).1
      have hy0 := (box_coordinates hyB).1
      have hxn := (box_totally_positive hxB).2
      have hyn := (box_totally_positive hyB).2
      obtain ⟨ha,hN,hs⟩ : x.re.toNat=y.re.toNat ∧ x.norm.toNat=y.norm.toNat ∧
          (x.im<0 ↔ y.im<0) := by simpa [f] using he
      have hr : x.re=y.re := by omega
      have hn : x.norm=y.norm := by omega
      rw [Zsqrtd.norm_def,Zsqrtd.norm_def,hr] at hn
      have hp : (x.im-y.im)*(x.im+y.im)=0 := by nlinarith only [hn]
      apply Zsqrtd.ext hr
      rcases mul_eq_zero.mp hp with h | h <;> omega
  simpa [target,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hh

/-- All ternary exceptions in the positive embedding box, with both parities. -/
noncomputable def allTernaryExceptions (X : ℕ) : Finset R := by
  classical
  exact (embeddingBox X).filter (fun z => ¬TernaryAt z)

/-- The two explicit analytic inputs are the large balanced odd-target
conclusion of Mitsui 10.1 and the binary exceptional-set bound of 11.1. -/
theorem all_ternary_density_of_Mitsui {M : ℕ} (hodd : ∀ w : R, TotallyPositive w →
    -w.re ≤ 2*w.im → 2*w.im ≤ w.re → (M:ℤ) ≤ w.norm → ¬rootTwo∣w → TernaryAt w)
    (hbin : NegligibleInBoxes (fun X => (evenExceptions PositiveBinaryAt X).card)) :
    NegligibleInBoxes (fun X => (allTernaryExceptions X).card) := by
  classical
  apply negligible_of_linear_error (2*M) (B:=fun X => (evenExceptions TernaryAt X).card) ?_
    (ternary_density_of_binary_density hbin)
  intro X
  have hsub : allTernaryExceptions X ⊆ evenExceptions TernaryAt X ∪ smallNorm M X := by
    intro z hz
    obtain ⟨hb,ht⟩ := Finset.mem_filter.mp hz
    by_cases he : rootTwo∣z
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,he,ht⟩)
    · apply Finset.mem_union_right _
      refine Finset.mem_filter.mpr ⟨hb,?_⟩
      by_contra hM
      exact ht (odd_ternary_of_balanced_odd hodd z (box_totally_positive (mem_embeddingBox.mp hb))
        (by omega) he)
  have hx := Finset.card_le_card hsub
  have hu := Finset.card_union_le (evenExceptions TernaryAt X) (smallNorm M X)
  have hs := small_norm_card M X
  omega

/-- Registered statement of L-goldbach-zsqrt2-totally-positive-ternary. -/
noncomputable def RegisteredTernary : Prop := by
    classical
    exact ∃ N : ℕ, ∀ z : Zsqrtd 2, (0 < z.re ∧ 0 < z.norm) → N ≤ z.norm →
      ∃ p q r : Zsqrtd 2, Prime p ∧ Prime q ∧ Prime r ∧
        (0 < p.re ∧ 0 < p.norm) ∧ (0 < q.re ∧ 0 < q.norm) ∧ (0 < r.re ∧ 0 < r.norm) ∧
        z = p + q + r

/-- Mitsui's two analytic estimates imply that all sufficiently large odd
targets have ternary representations and that the number of exceptions of
either parity in A(X) is o(X²). The full registered problem is equivalent
to a bound on the norms of the even exceptions. -/
theorem ternary_scope_of_Mitsui (hodd : MitsuiOddAsymptotic)
    (hbin : NegligibleInBoxes (fun X => (evenExceptions PositiveBinaryAt X).card)) :
    (∃ M : ℕ, ∀ z : R, TotallyPositive z → (M : ℤ) ≤ z.norm → ¬ rootTwo ∣ z → TernaryAt z) ∧
    NegligibleInBoxes (fun X => (allTernaryExceptions X).card) ∧
    (RegisteredTernary ↔ ∃ B : ℕ, ∀ z : R, TotallyPositive z → rootTwo ∣ z →
      ¬ TernaryAt z → z.norm ≤ (B : ℤ)) := by
  obtain ⟨M,hM⟩ := balanced_odd_ternary_of_Mitsui_asymptotic hodd
  exact ⟨⟨M,fun z tz hn ho => odd_ternary_of_balanced_odd hM z tz hn ho⟩,
    all_ternary_density_of_Mitsui hM hbin,ternary_iff_bounded_even_exceptions hM⟩

#print axioms orderedTriples_pos_iff
#print axioms ternary_exception_bound
#print axioms even_target_lower_bound
#print axioms even_ternary_relative_density
#print axioms ternary_scope_of_Mitsui

end Zsqrt2GoldbachEvidence
