import Mathlib

namespace LingzeExc

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
def X (i x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i
def W (t x : ℕ) := ((Finset.range t).filter (fun i => X i x % 2 = 1)).card
open Real

noncomputable def lg (z : ℝ) := log z / log 2
noncomputable def g := lg 3 - 1
noncomputable def loss (D : ℕ) := lg (2 * ((D:ℝ)+2)/((D:ℝ)+3))
def high (x A D : ℕ) := (Finset.range A).filter fun i => X i x % 2 = 1 ∧ D < X i x
def inside (x D u v : ℕ) := (Finset.Ico u v).filter fun i => X i x % 2 = 1 ∧ D < X i x
def evenCount (x u v : ℕ) := ((Finset.Ico u v).filter (fun j => X j x % 2 = 0)).card
noncomputable def gain (x D u v : ℕ) :=
  lg (((X v x:ℝ)+1)/((D:ℝ)+1)) + loss D * (evenCount x u v:ℝ)
lemma step (x i : ℕ) : X (i+1) x = T (X i x) := rfl

lemma gpos : 0 < g := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3)
  exact sub_pos.mpr ((one_lt_div (log_pos (by norm_num) : 0 < Real.log 2)).mpr h)

lemma logRise (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (e : 2*b=3*a+1) :
    log b - log a + log 2 - log 3 ≤ 1/(3*a) := by
  have pos : 0 < (2*b)/(3*a) := by positivity
  have h := log_le_sub_one_of_pos pos
  have e' : (2*b)/(3*a) - 1 = 1/(3*a) := by rw [e];field_simp;ring
  rw [e',log_div (by positivity) (by positivity),log_mul (by norm_num) hb.ne',
    log_mul (by norm_num) ha.ne'] at h
  linarith

lemma lnStep (a m D : ℕ) (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ T a) :
    3*(m:ℝ) * ((log (T a) - log a) + log 2 -
       (if a % 2 = 1 then (1:ℝ) else 0) * log 3) +
      (1 - (m:ℝ) / ((D:ℝ)+1)) * (if a % 2 = 1 ∧ D < a then (1:ℝ) else 0) ≤
        if a % 2 = 1 then (1:ℝ) else 0 := by
  have pa : (0:ℝ) < a := by exact_mod_cast hm.trans_le ha
  have pb : (0:ℝ) < T a := by exact_mod_cast hm.trans_le hb
  have pm : (0:ℝ) < m := by exact_mod_cast hm
  by_cases odd : a % 2 = 1
  · have e : (2:ℝ)*T a=3*a+1 := by exact_mod_cast (show 2*T a=3*a+1 by unfold T;split <;> omega)
    have h := mul_le_mul_of_nonneg_left (logRise _ _ pa pb e) (show 0 ≤ 3*(m:ℝ) by positivity)
    have eq : 3*(m:ℝ)*(1/(3*a)) = (m:ℝ) / a := by field_simp
    rw [eq] at h
    simp only [odd,ite_true,true_and,one_mul]
    split
    · rename_i hi
      have hi' : (D:ℝ)+1 ≤ a := by exact_mod_cast (show D+1 ≤ a from hi)
      have := div_le_div_of_nonneg_left pm.le (by positivity : (0:ℝ)<D+1) hi'
      linarith
    · have := (div_le_one pa).mpr (show (m:ℝ) ≤ a by exact_mod_cast ha)
      linarith
  · have e : (2:ℝ)*T a = a := by exact_mod_cast (show 2*T a=a by unfold T;split <;> omega)
    have f := congrArg log e
    rw [log_mul (by norm_num) pb.ne'] at f
    simp only [odd,ite_false,false_and]
    rw [← f]
    apply le_of_eq
    ring

lemma lnSum (x A m D : ℕ) (hm : 0 < m) (hx : ∀ i ≤ A, m ≤ X i x) :
    3*(m:ℝ) * log (((2:ℝ)^A * (X A x:ℝ))/((3:ℝ)^(W A x) * (x:ℝ))) +
      (1 - (m:ℝ) / ((D:ℝ)+1)) * (high x A D).card ≤ (W A x:ℝ) := by
  have px : 0 < x := hm.trans_le (hx 0 (by omega))
  have pA := hm.trans_le (hx A le_rfl)
  have ls (i : ℕ) (hi : i ∈ Finset.range A) := lnStep (X i x) m D hm
    (hx i (Finset.mem_range.mp hi).le) (hx (i+1) (Finset.mem_range.mp hi))
  have sum := Finset.sum_le_sum ls
  simp only [← step] at sum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_range_sub (fun i => log (X i x)), ← Finset.sum_mul,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_boole,
    Finset.sum_boole] at sum
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow]
  unfold high W
  rw [show X 0 x = x by rfl] at sum
  convert sum using 1
  ring

lemma lgDiv (a b : ℝ) (pa : 0 < a) (pb : 0 < b) : lg (a/b) = lg a - lg b := by
  simp only [lg,Real.log_div pa.ne' pb.ne',sub_div]

lemma lgMono {a b : ℝ} (pa : 0 < a) (le : a ≤ b) : lg a ≤ lg b :=
  div_le_div_of_nonneg_right (log_le_log pa le) (log_pos (by norm_num : (1:ℝ) < 2)).le

lemma lgRise (a : ℕ) (h : a % 2 = 1) :
    lg ((T a:ℝ)+1) - lg ((a:ℝ)+1) = g := by
  have e : (2:ℝ)*((T a:ℝ)+1)=3*((a:ℝ)+1) := by
    exact_mod_cast (show 2*(T a+1)=3*(a+1) by unfold T;split <;> omega)
  have k := congrArg log e
  have p : 0 < log 2 := log_pos (by norm_num)
  simp only [log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (T a:ℝ)+1 ≠ 0),
    log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity : (a:ℝ)+1 ≠ 0)] at k
  unfold g lg
  field_simp
  linarith only [k]

lemma lgFall (a D : ℕ) (h : a % 2 = 0) (e : D < T a) :
    lg ((T a:ℝ)+1) - lg ((a:ℝ)+1) + loss D ≤ 0 := by
  have eq : (a:ℝ) = 2*(T a:ℝ) := by exact_mod_cast (show a = 2*T a by unfold T;rw [ite_eq_left h];omega)
  have lo : (D:ℝ)+1 ≤ (T a:ℝ) := by exact_mod_cast (show D+1 ≤ T a from e)
  have aux : 2*((D:ℝ)+2)/((D:ℝ)+3) ≤ ((a:ℝ)+1)/((T a:ℝ)+1) := by
    rw [eq,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [lo,Nat.cast_nonneg (α:=ℝ) D]
  have le := lgMono (by positivity) aux
  rw [lgDiv _ _ (by positivity : (0:ℝ)<a+1) (by positivity)] at le
  unfold loss
  linarith

lemma localStep (x D u v : ℕ) (hu : X u x ≤ D)
    (h : ∀ i : ℕ, u < i → i ≤ v → D < X i x) (i : ℕ) (hi : i ∈ Finset.Ico u v) :
    (lg ((X (i+1) x:ℝ)+1) - lg ((X i x:ℝ)+1)) +
       loss D * (if X i x % 2 = 0 then (1:ℝ) else 0) ≤
      (if i = u then g else 0) + g * (if X i x % 2 = 1 ∧ D < X i x then (1:ℝ) else 0) := by
  obtain ⟨lo,lt⟩ := Finset.mem_Ico.mp hi
  rw [step]
  by_cases he : X i x % 2 = 0
  · have next := h (i+1) (by omega) lt
    have f := lgFall (X i x) D he next
    simp only [he,ite_true,mul_one,zero_ne_one,false_and,ite_false,mul_zero,add_zero]
    split
    · exact f.trans gpos.le
    · exact f
  · have ho : X i x % 2 = 1 := by omega
    rw [lgRise _ ho]
    rcases lo.eq_or_lt with eq|le
    · subst i
      simp [ho,not_lt.mpr hu]
    · simp [ho,le.ne',h _ le lt.le]

lemma oneGain (x D u v : ℕ) (uv : u < v) (hu : X u x ≤ D)
    (h : ∀ i : ℕ, u < i → i ≤ v → D < X i x) :
    gain x D u v ≤ g + g * (inside x D u v).card := by
  have s := Finset.sum_le_sum (localStep x D u v hu h)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_Ico_sub (fun i => lg ((X i x:ℝ)+1)) uv.le,← Finset.mul_sum,
    ← Finset.mul_sum,Finset.sum_boole,Finset.sum_boole,
    Finset.sum_ite_eq',ite_eq_left (Finset.mem_Ico.mpr ⟨le_rfl,uv⟩)] at s
  have hle : (X u x:ℝ)+1 ≤ D+1 := by exact_mod_cast Nat.add_le_add_right hu 1
  have l := lgMono (by positivity) hle
  unfold gain evenCount inside
  rw [lgDiv _ _ (by positivity) (by positivity)]
  linarith only [l,s]

def outside (x A D : ℕ) (S : Finset ℕ) (u v : ℕ → ℕ) :=
  ((high x A D).filter fun j => ∀ k ∈ S, j < u k ∨ v k ≤ j).card

lemma totalCount (x A D : ℕ) (S : Finset ℕ) (u v : ℕ → ℕ)
    (endOk : ∀ k ∈ S, v k ≤ A)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v i ≤ u j ∨ v j ≤ u i) :
    (∑ k ∈ S, (inside x D (u k) (v k)).card) + outside x A D S u v = (high x A D).card := by
  let J := fun k => inside x D (u k) (v k)
  let B := (high x A D).filter fun j => ∀ k ∈ S, j < u k ∨ v k ≤ j
  have dis : (S : Set ℕ).PairwiseDisjoint J := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have f := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
    have l := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
    have cut := sep i hi j hj ne
    omega
  have miss : Disjoint (S.biUnion J) B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨i,hi,pi⟩ := Finset.mem_biUnion.mp hp
    have f := Finset.mem_Ico.mp (Finset.mem_filter.mp pi).1
    have l := (Finset.mem_filter.mp hq).2 i hi
    omega
  have eq : (S.biUnion J) ∪ B = high x A D := by
    ext p
    rw [Finset.mem_union,Finset.mem_biUnion]
    constructor
    · rintro (⟨i,hi,hp⟩|ho)
      · obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          ((Finset.mem_Ico.mp hm).2.trans_le (endOk i hi)),hp⟩
      · exact (Finset.mem_filter.mp ho).1
    · intro hp
      by_cases h : ∀ k ∈ S, p < u k ∨ v k ≤ p
      · exact Or.inr (Finset.mem_filter.mpr ⟨hp,h⟩)
      · push Not at h
        obtain ⟨k,hk,lo,lt⟩ := h
        exact Or.inl ⟨k,hk,Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨lo,lt⟩,(Finset.mem_filter.mp hp).2⟩⟩
  have e := congrArg Finset.card eq
  rw [Finset.card_union_of_disjoint miss,Finset.card_biUnion dis] at e
  exact e

noncomputable def estimate (x A D : ℕ) (S : Finset ℕ) (u v : ℕ → ℕ) :=
  (∑ k ∈ S, gain x D (u k) (v k))/g + (outside x A D S u v:ℝ) - (S.card:ℝ)

lemma estimate_le (x A D : ℕ) (S : Finset ℕ) (u v : ℕ → ℕ)
    (exc : ∀ k ∈ S, u k < v k ∧ v k ≤ A ∧ X (u k) x ≤ D ∧
      (∀ i : ℕ, u k < i → i ≤ v k → D < X i x))
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v i ≤ u j ∨ v j ≤ u i) :
    estimate x A D S u v ≤ ((high x A D).card:ℝ) := by
  have each (k : ℕ) (hk : k ∈ S) := oneGain x D (u k) (v k) (exc k hk).1
    (exc k hk).2.2.1 (exc k hk).2.2.2
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul, ← Finset.mul_sum] at sum
  have div : (∑ k ∈ S, gain x D (u k) (v k))/g ≤ (S.card:ℝ) +
      ∑ k ∈ S, ((inside x D (u k) (v k)).card:ℝ) :=
    (div_le_iff₀ gpos).mpr (by linarith only [sum])
  have c := totalCount x A D S u v (fun k hk => (exc k hk).2.1) sep
  have e := congrArg (fun a : ℕ => (a:ℝ)) c
  push_cast at e
  unfold estimate
  linarith only [div,e]

theorem solve (x A m D : ℕ) (S : Finset ℕ) (u v : ℕ → ℕ)
    (hm : 0 < m) (hd : m ≤ D) (hx : ∀ i ≤ A, m ≤ X i x)
    (exc : ∀ k ∈ S, u k < v k ∧ v k ≤ A ∧ X (u k) x ≤ D ∧
      (∀ i : ℕ, u k < i → i ≤ v k → D < X i x))
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v i ≤ u j ∨ v j ≤ u i) :
    estimate x A D S u v ≤ ((high x A D).card:ℝ) ∧
    3*(m:ℝ)*log (((2:ℝ)^A*(X A x:ℝ))/((3:ℝ)^(W A x)*(x:ℝ))) +
      (1 - (m:ℝ)/((D:ℝ)+1)) * estimate x A D S u v ≤ (W A x:ℝ) := by
  have h := estimate_le x A D S u v exc sep
  have c : 0 ≤ 1 - (m:ℝ)/((D:ℝ)+1) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast (show m ≤ D+1 by omega)))
  exact ⟨h,le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h c)) (lnSum x A m D hm hx)⟩

end LingzeExc

theorem Conjectures.Collatz.PeakExcursionSum : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x % 2 = 1)).card; let lg : ℝ → ℝ := fun z => Real.log z / Real.log 2; let g : ℝ := lg 3 - 1; ∀ (x A m D : ℕ) (S : Finset ℕ) (u v : ℕ → ℕ), 0 < m → m ≤ D → (∀ i : ℕ, i ≤ A → m ≤ X i x) → (∀ k ∈ S, u k < v k ∧ v k ≤ A ∧ X (u k) x ≤ D ∧ (∀ i : ℕ, u k < i → i ≤ v k → D < X i x)) → (∀ i ∈ S, ∀ j ∈ S, i ≠ j → v i ≤ u j ∨ v j ≤ u i) → (let U : ℕ → ℕ := fun k => ((Finset.Ico (u k) (v k)).filter (fun j => X j x % 2 = 0)).card; let high := (Finset.range A).filter (fun i => X i x % 2 = 1 ∧ D < X i x); let Wout := (high.filter (fun j => ∀ k ∈ S, j < u k ∨ v k ≤ j)).card; let d := lg (2 * ((D : ℝ) + 2) / ((D : ℝ) + 3)); let Z : ℝ := ∑ k ∈ S, (lg (((X (v k) x : ℝ) + 1) / ((D : ℝ) + 1)) + d * (U k : ℝ)); let Q := Z / g + (Wout : ℝ) - (S.card : ℝ); Q ≤ (high.card : ℝ) ∧ 3 * (m : ℝ) * Real.log (((2 : ℝ) ^ A * (X A x : ℝ)) / ((3 : ℝ) ^ (W A x) * (x : ℝ))) + (1 - (m : ℝ) / ((D : ℝ) + 1)) * Q ≤ (W A x : ℝ)))) := by
  intro T' X' W' lg' g' x A m D S u v hm hd hx exc sep
  exact LingzeExc.solve x A m D S u v hm hd hx exc sep
