import B23ShoulderCandidates

/-! Exact integer intervals and factor supports for the analytic rectangles. -/
namespace B23ShoulderRectangle

open Finset B23ShoulderSigned B23ShoulderRecords B23ShoulderCandidates
open scoped BigOperators Classical
noncomputable section

def endpoint (η : ℝ) (j : ℕ) : ℕ := ⌈Real.exp ((j:ℝ)*η)⌉₊-1

/-- This is the integer interval used by the B22 geometry. A lattice point at
the real left edge belongs to the cell that starts at that edge. -/
theorem cell_integer_interval {η : ℝ} (hη : 0 < η) {x j : ℕ} (hx : 0 < x) :
    cell η x = j ↔ x ∈ Ioc (endpoint η j) (endpoint η (j+1)) := by
  have hxR : (0:ℝ) < x := by exact_mod_cast hx
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hL : 0 ≤ Real.log (x:ℝ)/η := div_nonneg (Real.log_nonneg hx1) hη.le
  have hfloor : cell η x = j ↔ (j:ℝ) ≤ Real.log (x:ℝ)/η ∧ Real.log (x:ℝ)/η < (j:ℝ)+1 := by
    unfold cell
    constructor
    · rintro rfl
      exact ⟨Nat.floor_le hL,Nat.lt_floor_add_one _⟩
    · rintro ⟨h₁,h₂⟩
      exact le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast (Nat.floor_le hL).trans_lt h₂))
        (Nat.le_floor h₁)
  have h₁ : ((j:ℝ) ≤ Real.log (x:ℝ)/η) ↔ Real.exp ((j:ℝ)*η) ≤ (x:ℝ) := by
    rw [le_div_iff₀ hη,← Real.exp_le_exp,Real.exp_log hxR]
  have h₂ : (Real.log (x:ℝ)/η < (j:ℝ)+1) ↔ (x:ℝ) < Real.exp ((j+1:ℕ)*η) := by
    rw [div_lt_iff₀ hη,← Real.exp_lt_exp,Real.exp_log hxR]
    norm_cast
  rw [hfloor,h₁,h₂,← Nat.ceil_le,← Nat.lt_ceil,mem_Ioc]
  have hceil (i : ℕ) : 0 < ⌈Real.exp ((i:ℝ)*η)⌉₊ :=
    Nat.lt_ceil.mpr (by simpa only [Nat.cast_zero] using Real.exp_pos ((i:ℝ)*η))
  obtain ⟨hlo,hhi⟩ := And.intro (hceil j) (hceil (j+1))
  unfold endpoint
  omega

def activeAtLabel (α : ℝ) (k n j : ℕ) (P : Pattern) : Finset ℕ :=
  (activePool α k n P).filter fun u => u ∈ Icc (2^j) (4*2^j)

def leftAtLabel (α η : ℝ) (k n j : ℕ) (P : Pattern) (g : Grid) : Finset Left :=
  (leftPool α k n P).filter fun l =>
    cell η l.key=g.q ∧ cell η l.a₀=g.a₀ ∧ cell η l.inactiveCutoff=g.cut ∧
      cell η l.h=g.h ∧ l.key ≤ n/2^j

def roughAtLabel (n : ℕ) (η : ℝ) (g : Grid) : Finset ℕ :=
  (roughPool n).filter fun m => m ∈ Ioc (endpoint η g.m) (endpoint η (g.m+1)) ∧ m.Coprime n

def rightAtLabel (dir : Direction) (α η Cβ : ℝ) (k n : ℕ) (g : Grid) : Finset Right :=
  (rightPool dir α k n).filter fun r =>
    r.key ∈ Ioc (endpoint η g.v) (endpoint η (g.v+1)) ∧
      cell η r.s=g.s ∧ cell η r.b₀=g.b₀ ∧
      (r.s:ℝ) ≤ Real.exp ((Real.log (n:ℝ))^(9/10 : ℝ)) ∧
      Real.log (n:ℝ)*(r.key.divisors.card:ℝ)^2 ≤ (Real.log (n:ℝ))^Cβ

theorem activeAtLabel_exact {α : ℝ} {k n j : ℕ} {P : Pattern}
    (hP : validMode α k n P) (hY : 4*2^j ≤ n) :
    activeAtLabel α k n j P = (Icc (2^j) (4*2^j)).filter (readsProduct α n P.active) := by
  ext u
  simp only [activeAtLabel,activePool,mem_filter,hP,true_and,mem_Icc]
  have hp : 1 ≤ (2:ℕ)^j := pow_pos (by decide : 0 < (2:ℕ)) j
  exact ⟨fun h => ⟨h.2,h.1.2⟩,
    fun h => ⟨⟨⟨hp.trans h.1.1,h.1.2.trans hY⟩,h.2⟩,h.1⟩⟩

private theorem rough_iff_minFac {n m : ℕ} (hm : 0 < m) :
    B23ShoulderEnumeration.rough (roughCut n) m ↔
      m=1 ∨ Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ)) < (m.minFac:ℝ) := by
  by_cases h₁ : m=1
  · simp [h₁,B23ShoulderEnumeration.rough]
  · simp only [h₁,false_or]
    constructor
    · intro h
      apply Nat.lt_of_floor_lt
      exact h _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h₁,Nat.minFac_dvd m,hm.ne'⟩)
    · intro h p hp
      apply (Nat.floor_lt' (Nat.prime_of_mem_primeFactors hp).ne_zero).mpr
      have hle : m.minFac ≤ p :=
        Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le (Nat.dvd_of_mem_primeFactors hp)
      exact h.trans_le (by exact_mod_cast hle)

theorem roughAtLabel_exact {n : ℕ} {η : ℝ} {g : Grid} (hMax : endpoint η (g.m+1) ≤ n) :
    roughAtLabel n η g =
      (Ioc (endpoint η g.m) (endpoint η (g.m+1))).filter
        (fun m => (m=1 ∨ Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ)) < (m.minFac:ℝ)) ∧ m.Coprime n) := by
  ext m
  simp only [roughAtLabel,roughPool,mem_filter,mem_Icc,mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hm,_⟩,hR⟩,hcell,hcop⟩
    exact ⟨hcell,(rough_iff_minFac hm).mp hR,hcop⟩
  · rintro ⟨hcell,hR,hcop⟩
    have hm : 0 < m := Nat.zero_le _ |>.trans_lt hcell.1
    exact ⟨⟨⟨hm,hcell.2.trans hMax⟩,(rough_iff_minFac hm).mpr hR⟩,hcell,hcop⟩

def independentTuples (dir : Direction) (α η Cβ : ℝ) (k n j : ℕ) (P : Pattern) (g : Grid) :
    Finset FactorTuple :=
  ((activeAtLabel α k n j P ×ˢ leftAtLabel α η k n j P g) ×ˢ
    (roughAtLabel n η g ×ˢ rightAtLabel dir α η Cβ k n g)).filter
      (fun t => t.1.1*t.1.2.key+t.2.1*t.2.2.key=n)

theorem mem_independentTuples {dir : Direction} {α η Cβ : ℝ} {k n j : ℕ} {P : Pattern} {g : Grid}
    {t : FactorTuple} (hη : 0 < η) :
    t ∈ independentTuples dir α η Cβ k n j P g ↔
      t ∈ cellTuples (activePool α k n P) (roughPool n) (leftPool α k n P) (rightPool dir α k n)
        n η Cβ g ∧ t.1.1 ∈ Icc (2^j) (4*2^j) ∧ t.1.2.key ≤ n/2^j := by
  by_cases hm : t.2.1 ∈ roughPool n
  · by_cases hr : t.2.2 ∈ rightPool dir α k n
    · have hM : 0 < t.2.1 := (mem_Icc.mp (mem_filter.mp hm).1).1
      obtain ⟨hs,hb,hℓ,_⟩ := mem_rightPool.mp hr
      have hV : 0 < t.2.2.key :=
        Nat.mul_pos (Nat.mul_pos (mem_Icc.mp hs).1 (mem_Icc.mp hb).1) (mem_Icc.mp hℓ).1
      simp only [independentTuples,activeAtLabel,leftAtLabel,roughAtLabel,rightAtLabel,cellTuples,
        mem_filter,mem_product,← cell_integer_interval hη hM,← cell_integer_interval hη hV]
      tauto
    · simp [independentTuples,activeAtLabel,leftAtLabel,roughAtLabel,rightAtLabel,cellTuples,hr]
  · simp [independentTuples,activeAtLabel,leftAtLabel,roughAtLabel,rightAtLabel,cellTuples,hm]

/-- The additional left height cutoff follows from the target equation on
the support of the real bump, so inserting it preserves the signed sum. -/
theorem rectangle_on_integer_intervals (dir : Direction) (α η Cβ : ℝ) (k n j : ℕ)
    (P : Pattern) (g : Grid) (hη : 0 < η) :
    (∑ z ∈ (candidatePool dir α k n P).filter
      (fun z => z.x+z.y=n ∧ ¬excluded n Cβ z ∧ grid η z=g),
        (bumpAt z.activeProduct j : ℂ)*signedWeight α n P z) =
      ∑ t ∈ independentTuples dir α η Cβ k n j P g,
        leftCoeff α n P t.1.2 * ((bumpAt t.1.1 j * μ t.2.1 : ℝ) : ℂ) * rightCoeff t.2.2 := by
  unfold candidatePool
  rw [rectangle_factors]
  symm
  apply sum_subset (fun t ht => ((mem_independentTuples hη).mp ht).1)
  intro t ht hnot
  have hzero : bumpAt t.1.1 j = 0 := by
    by_contra h
    have ⟨hlo,hhi⟩ := bumpAt_support h
    have he := ((mem_cellTuples.mp ht).2).1
    change t.1.1*t.1.2.key + t.2.1*t.2.2.key = n at he
    have hb : t.1.2.key ≤ n/2^j := by
      apply (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < (2:ℕ)) j)).mpr
      rw [mul_comm]
      exact (Nat.mul_le_mul_right _ hlo.le).trans (he ▸ Nat.le_add_right _ _)
    exact hnot ((mem_independentTuples hη).mpr ⟨ht,mem_Icc.mpr ⟨hlo.le,hhi.le⟩,hb⟩)
  simp [hzero]

def divisorPositions (n : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (Ioo 0 n).filter fun x => ∃ d ∈ D, d ∣ x

theorem divisorPositions_card (n : ℕ) (D : Finset ℕ) :
    (divisorPositions n D).card ≤ ∑ d ∈ D, n/d := by
  let multiples (d : ℕ) := (Ioc 0 n).filter (fun x => d ∣ x)
  have hs : divisorPositions n D ⊆ D.biUnion multiples := by
    intro x hx
    obtain ⟨hx,d,hd,hdiv⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨d,hd,mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨(mem_Ioo.mp hx).1,(mem_Ioo.mp hx).2.le⟩,hdiv⟩⟩
  calc
    _ ≤ (D.biUnion multiples).card := card_le_card hs
    _ ≤ ∑ d ∈ D, (multiples d).card := card_biUnion_le
    _ = _ := sum_congr rfl fun d _ => Nat.Ioc_filter_dvd_card_eq_div n d

theorem reflectedDivisorPositions_card (n : ℕ) (D : Finset ℕ) :
    ((Ioo 0 n).filter (fun x => ∃ d ∈ D, d ∣ n-x)).card ≤ ∑ d ∈ D, n/d := by
  apply le_trans ?_ (divisorPositions_card n D)
  apply card_le_card_of_injOn (fun x : ℕ => n-x)
  · intro x hx
    obtain ⟨hx,hxD⟩ := mem_filter.mp (show x ∈ (Ioo 0 n).filter (fun x => ∃ d ∈ D, d ∣ n-x) from hx)
    obtain ⟨hx₀,hxn⟩ := mem_Ioo.mp hx
    change n-x ∈ divisorPositions n D
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,hxD⟩
  · intro x hx y hy h
    have hx' := (mem_Ioo.mp (mem_filter.mp (show x ∈ (Ioo 0 n).filter (fun x => ∃ d ∈ D, d ∣ n-x) from hx)).1).2
    have hy' := (mem_Ioo.mp (mem_filter.mp (show y ∈ (Ioo 0 n).filter (fun x => ∃ d ∈ D, d ∣ n-x) from hy)).1).2
    change n-x=n-y at h
    omega

def divisorStrip (n : ℕ) (t E : ℝ) : Finset ℕ :=
  (Ioc 0 n).filter fun d => |Real.log (d:ℝ)-t| ≤ 2*E

theorem divisorNear_iff_strip {n x : ℕ} {t E : ℝ} (hx : 0 < x) (hxn : x ≤ n) :
    divisorNear x t E ↔ ∃ d ∈ divisorStrip n t E, d ∣ x := by
  constructor
  · rintro ⟨d,hd,hnear⟩
    have hD := Nat.dvd_of_mem_divisors hd
    exact ⟨d,mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd hx hD).trans hxn⟩,hnear⟩,hD⟩
  · rintro ⟨d,hd,hD⟩
    exact ⟨d,Nat.mem_divisors.mpr ⟨hD,hx.ne'⟩,(mem_filter.mp hd).2⟩

theorem divisorNear_positions_card (n : ℕ) (t E : ℝ) :
    ((Ioo 0 n).filter (fun x => divisorNear x t E)).card ≤ ∑ d ∈ divisorStrip n t E, n/d := by
  apply le_trans ?_ (divisorPositions_card n (divisorStrip n t E))
  apply card_le_card
  intro x hx
  obtain ⟨hx,hnear⟩ := mem_filter.mp hx
  obtain ⟨hx₀,hxn⟩ := mem_Ioo.mp hx
  exact mem_filter.mpr ⟨hx,(divisorNear_iff_strip hx₀ hxn.le).mp hnear⟩

theorem reflectedDivisorNear_positions_card (n : ℕ) (t E : ℝ) :
    ((Ioo 0 n).filter (fun x => divisorNear (n-x) t E)).card ≤ ∑ d ∈ divisorStrip n t E, n/d := by
  apply le_trans ?_ (reflectedDivisorPositions_card n (divisorStrip n t E))
  apply card_le_card
  intro x hx
  obtain ⟨hx,hnear⟩ := mem_filter.mp hx
  obtain ⟨_,hxn⟩ := mem_Ioo.mp hx
  exact mem_filter.mpr ⟨hx,(divisorNear_iff_strip (by omega) (Nat.sub_le _ _)).mp hnear⟩

/-- Harmonic budget for a log strip, including the possible lattice point
at either sharp end. -/
theorem divisorStrip_harmonic_budget (n : ℕ) (B E : ℝ) (hB : 0 < B) (hE : 0 ≤ E) :
    (∑ d ∈ divisorStrip n (Real.log B) E, ((n/d : ℕ):ℝ)) ≤
      (n:ℝ)*(Real.exp (4*E)-1+Real.exp (2*E)/B) := by
  let a := B*Real.exp (-(2*E))
  let b := B*Real.exp (2*E)
  let D := divisorStrip n (Real.log B) E
  have ha : 0 < a := mul_pos hB (Real.exp_pos _)
  have hb : 0 < b := mul_pos hB (Real.exp_pos _)
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hB.le
  have hread (d : ℕ) (hd : d ∈ D) : a ≤ (d:ℝ) ∧ (d:ℝ) ≤ b := by
    obtain ⟨hd,hnear⟩ := mem_filter.mp hd
    have hdR : 0 < (d:ℝ) := by exact_mod_cast (mem_Ioc.mp hd).1
    obtain ⟨hl,hh⟩ := abs_le.mp hnear
    constructor
    · have h : Real.log B + -(2*E) ≤ Real.log (d:ℝ) := by linarith
      simpa only [a,Real.exp_add,Real.exp_log hB,Real.exp_log hdR] using Real.exp_le_exp.mpr h
    · have h : Real.log (d:ℝ) ≤ Real.log B + 2*E := by linarith
      simpa only [b,Real.exp_add,Real.exp_log hB,Real.exp_log hdR] using Real.exp_le_exp.mpr h
  have hsub : D ⊆ Icc ⌈a⌉₊ ⌊b⌋₊ := by
    intro d hd
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (hread d hd).1,Nat.le_floor (hread d hd).2⟩
  have hlen : (D.card:ℝ) ≤ b-a+1 := by
    by_cases h : ⌈a⌉₊ ≤ ⌊b⌋₊
    · have he := card_le_card hsub
      rw [Nat.card_Icc] at he
      have he' : (D.card:ℝ) ≤ ((⌊b⌋₊+1-⌈a⌉₊:ℕ):ℝ) := by exact_mod_cast he
      rw [Nat.cast_sub (h.trans (Nat.le_succ _)),Nat.cast_succ] at he'
      linarith only [he',Nat.floor_le hb.le,Nat.le_ceil a]
    · have hempty : D = ∅ := eq_empty_iff_forall_notMem.mpr (fun d hd =>
        h ((mem_Icc.mp (hsub hd)).1.trans (mem_Icc.mp (hsub hd)).2))
      simp only [hempty,card_empty,Nat.cast_zero]
      linarith
  have hrew : (b-a+1)/a = Real.exp (4*E)-1+Real.exp (2*E)/B := by
    dsimp [a,b]
    rw [show 4*E = 2*E+2*E by ring,Real.exp_add,Real.exp_neg]
    field_simp
  calc
    _ ≤ ∑ _d ∈ D, (n:ℝ)/a := by
      apply sum_le_sum
      intro d hd
      exact Nat.cast_div_le.trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) ha (hread d hd).1)
    _ = (D.card:ℝ)*((n:ℝ)/a) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (b-a+1)*((n:ℝ)/a) := mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = _ := by rw [show (b-a+1)*((n:ℝ)/a) = (n:ℝ)*((b-a+1)/a) by ring,hrew]

end
end B23ShoulderRectangle
