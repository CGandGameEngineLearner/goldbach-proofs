import Conjectures.Goldbach.Ogp06ModelDivisor.Sharp.Switch

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}


def Cycle {α : Type*} (d : ℕ) (f : ℕ → α) : Prop :=
  ∀ ⦃m n : ℕ⦄, m ≡ n [MOD d] → f m = f n

def mask (P : ℕ → Prop) (W : ℕ → ℝ) (n : ℕ) : ℝ := if P n then W n else 0

def res (d b n : ℕ) : Prop := n ≡ b [MOD d]

def masses (W : ℕ → ℝ) (d b : ℕ) := mean (part W d b)

def Every (W : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ b, HasMean (part W d b) (masses W d b)

structure Regular (W : ℕ → ℝ) : Prop where
  ev : Every W
  inv : ∀ d : ℕ, 0 < d → ∀ u : ℕ, u.Coprime d → ∀ b, masses W d b = masses W d (b*u)

lemma regular (f : Form N k χ a) (hn : ¬ CM a) : Regular (wt k a) :=
  ⟨fun _ hd => ap_limit f hn hd,fun _ hd _ hu => mean_mul f hn hd hu⟩

variable {P Q : ℕ → Prop}

lemma cycle_res (d b : ℕ) : Cycle d (res d b) := by
  exact fun _ _ h => propext ⟨fun h' => h.symm.trans h',fun h' => h.trans h'⟩

lemma Cycle.widen {α : Type*} {f : ℕ → α} (h : Cycle d f) (hd : d ∣ q) :
    Cycle q f := fun _ _ he => h (he.of_dvd hd)

lemma Cycle.twist {α : Type*} {f : ℕ → α} (h : Cycle d f) (u : ℕ) :
    Cycle d (fun n => f (n*u)) := fun _ _ he => h (he.mul_right u)

lemma Cycle.and (h : Cycle d P) (h' : Cycle d Q) :
    Cycle d (fun n => P n ∧ Q n) := fun _ _ he => congrArg₂ And (h he) (h' he)

lemma mask_and (P Q : ℕ → Prop) (W : ℕ → ℝ) : mask P (mask Q W) =
    mask (fun n => P n ∧ Q n) W := by
  funext n
  rw [mask,mask,mask]
  split <;> simp_all

lemma part_res (W : ℕ → ℝ) (d b : ℕ) : part W d b = mask (res d b) W := by
  funext n
  by_cases h : n ≡ b [MOD d] <;> simp [part,select,mask,res,h]

lemma part_one (W : ℕ → ℝ) (b : ℕ) : part W 1 b = W := by
  funext n
  exact ite_eq_left (show n ≡ b [MOD 1] from Nat.modEq_one)

lemma Every.base (h : Every W) : HasMean W (mean W) := by
  simpa only [masses,part_one] using h 1 one_pos 0

lemma mask_decomp (h : Cycle d P) (hd : 0 < d) (W : ℕ → ℝ) (n : ℕ) :
    mask P W n = ∑ b ∈ (range d).filter P, part W d b n := by
  rw [sum_filter,sum_eq_single (n % d)]
  · have he : n ≡ n % d [MOD d] := (Nat.mod_modEq n d).symm
    rw [mask,part,select,ite_eq_left he,h he]
  · intro b hb hne
    have ht : ¬ n ≡ b [MOD d] := fun he => hne ((Nat.mod_eq_of_lt (mem_range.mp hb)).symm.trans
      (show n % d = b % d from he).symm)
    simp [part,select,ht]
  intro he
  exact (he (mem_range.mpr (Nat.mod_lt n hd))).elim

theorem Every.mask_limit (h : Every W) (hd : 0 < d) (hp : Cycle d P) :
    HasMean (mask P W) (∑ b ∈ (range d).filter P, masses W d b) := by
  have he (X : ℝ) : normSum (mask P W) X =
      ∑ b ∈ (range d).filter P, normSum (part W d b) X := by
    unfold normSum
    simp_rw [mask_decomp hp hd W]
    rw [sum_comm,sum_div]
  rw [HasMean,funext he]
  exact tendsto_finsetSum _ (fun b _ => h d hd b)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}


def Layer (p : ℕ) (A W V : ℕ → ℝ) : Prop :=
  ∀ j n : ℕ, (if p ∣ n then 0 else W (p^j*n)) = A (p^j)*V n

def ascend (p j : ℕ) (P : ℕ → Prop) (m : ℕ) := P (p^j*m)

def PrimeData (W : ℕ → ℝ) (p : ℕ) : Prop :=
  (∀ j, 0 ≤ localW p W j) ∧ Summable (localW p W)

def seriesAt (p : ℕ) (W : ℕ → ℝ) := ∑' j : ℕ, localW p W j

variable {A : ℕ → ℝ} {P : ℕ → Prop}

lemma form_data (f : Form N k χ a) (hp : p.Prime) : PrimeData (wt k a) p :=
  ⟨f.weights.local_pos p,f.local_summable hp⟩

lemma Layer.masked (h : Layer p A W V) (P : ℕ → Prop) (j n : ℕ) :
    (if p ∣ n then 0 else mask P W (p^j*n)) = A (p^j)*mask (ascend p j P) V n := by
  rw [mask,mask,ascend]
  by_cases hp : P (p^j*n)
  · rw [ite_eq_left hp,ite_eq_left hp]
    exact h j n
  simp [hp]

lemma Layer.fin (h : Layer p A W V) (hp : p.Prime) (P : ℕ → Prop) (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, mask P W n = ∑ j ∈ range (Y+1),
      A (p^j) * ∑ m ∈ Icc 1 (Y/p^j), mask (ascend p j P) V m := by
  rw [piece_sum hp (Subset.refl (Icc 1 Y))]
  refine sum_congr rfl fun j _ => ?_
  rw [pieces,sum_filter,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
  have hpj := pow_pos hp.pos j
  have ht : p^j*m ∈ Icc 1 Y :=
    mem_Icc.mpr ⟨Nat.mul_pos hpj h₁, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hpj).mp h₂⟩
  simp only [ht,and_true,ite_not]
  exact h.masked _ _ _

lemma Layer.expand (h : Layer p A W V) (hp : p.Prime) (P : ℕ → Prop) (X : ℝ) :
    normSum (mask P W) X = ∑' j, localW p A j *
      normSum (mask (ascend p j P) V) (X/↑(p^j:ℕ)) := by
  have hp' := hp.pos
  rw [tsum_eq_sum (s:=range (⌊X⌋₊+1))]
  · rw [normSum,h.fin hp,sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [normSum,Nat.floor_div_natCast,localW,Nat.cast_pow]
    by_cases hx : X = 0
    · simp [hx]
    field_simp
  intro j hj
  have h₁ : ⌊X⌋₊ < j := by rw [mem_range] at hj;omega
  have h₂ : ⌊X⌋₊ < p^j :=
    h₁.trans ((Nat.lt_two_pow_self (n:=j)).trans_le (Nat.pow_le_pow_left hp.two_le j))
  rw [normSum,Nat.floor_div_natCast,Nat.div_eq_of_lt h₂]
  simp

lemma Cycle.asc (h : Cycle d P) (p j : ℕ) : Cycle d (ascend p j P) :=
  fun _ _ he => h (he.mul_left _)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}


variable {P Q : ℕ → Prop}

lemma masses_eq (W : ℕ → ℝ) (he : m ≡ n [MOD d]) : masses W d m = masses W d n := by
  have ht : part W d m = part W d n := by
    rw [part_res,part_res,show res d m = res d n by
      exact funext fun b => propext ⟨fun h => h.trans he,fun h => h.trans he.symm⟩]
  rw [masses,masses,ht]

lemma Regular.rotate (h : Regular W) (hd : 0 < d) (hu : u.Coprime d)
    (hp : Cycle d P) (hq : Cycle d Q) (he : ∀ m, P m ↔ Q (m*u)) :
    mean (mask P W) = mean (mask Q W) := by
  rw [(h.ev.mask_limit hd hp).id,(h.ev.mask_limit hd hq).id]
  refine sum_bij (fun m _ => m*u % d) ?_ ?_ ?_ ?_
  · intro m hm
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),?_⟩
    rw [hq (Nat.mod_modEq _ _)]
    exact (he m).mp (mem_filter.mp hm).2
  · intro m hm n hn ht
    have heq : m ≡ n [MOD d] := Nat.ModEq.cancel_right_of_coprime hu.symm.gcd_eq_one ht
    exact heq.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hm).1) (mem_range.mp (mem_filter.mp hn).1)
  · intro m hm
    obtain ⟨n,hn⟩ := solve_right hd hu m
    have hn' := ((Nat.mod_modEq n d).mul_right u).trans hn
    refine ⟨n % d,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),?_⟩,?_⟩
    · rw [he,hq hn']
      exact (mem_filter.mp hm).2
    exact (show (n % d*u) % d=m % d from hn').trans (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hm).1))
  intro m _
  exact (h.inv d hd u hu m).trans (masses_eq W (Nat.mod_modEq _ _).symm)

def off (p n : ℕ) := ¬ p ∣ n

lemma off_cycle (p : ℕ) : Cycle p (off p) := by
  intro m n h
  unfold off
  rw [← Nat.modEq_zero_iff_dvd,← Nat.modEq_zero_iff_dvd]
  exact congrArg Not (propext ⟨fun h' => h.symm.trans h',fun h' => h.trans h'⟩)

lemma cut_mask (W : ℕ → ℝ) (p : ℕ) : OGP.cut p W = mask (off p) W := by
  funext n
  by_cases h : p ∣ n <;> simp [OGP.cut,mask,off,h]

lemma off_res (d p b : ℕ) : Cycle (p*d) (fun n => res d b n ∧ off p n) :=
  ((cycle_res d b).widen (dvd_mul_left _ _)).and ((off_cycle p).widen (dvd_mul_right _ _))

lemma Regular.remove (h : Regular W) (hp : 0 < p) : Regular (OGP.cut p W) := by
  constructor
  · intro d hd b
    rw [masses,part_res,cut_mask,mask_and]
    exact (h.ev.mask_limit (Nat.mul_pos hp hd) (off_res d p b)).unique
  intro d hd u hu b
  rw [masses,masses,part_res,part_res,cut_mask,mask_and,mask_and]
  obtain ⟨r,hr,he⟩ := lift hp hd (ZMod.unitOfCoprime u hu)
  have he' := (ZMod.natCast_eq_natCast_iff _ _ _).mp (he.trans (ZMod.coe_unitOfCoprime _ _))
  have hh := hr.of_dvd_right (dvd_mul_right p d)
  have hd' := hr.of_dvd_right (dvd_mul_left d p)
  refine h.rotate (Nat.mul_pos hp hd) hr (off_res _ _ _) (off_res _ _ _) ?_
  intro m
  have ht : p ∣ m*r ↔ p ∣ m := ⟨hh.symm.dvd_of_dvd_mul_right,
    fun h => dvd_mul_of_dvd_left h r⟩
  unfold off res
  rw [ht]
  exact and_congr_left' ⟨fun h => h.mul he',fun h => Nat.ModEq.cancel_right_of_coprime
    hd'.symm.gcd_eq_one (h.trans (he'.symm.mul_left b))⟩

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}


def plain (_n : ℕ) : ℝ := 1

lemma plain_pos (d b n : ℕ) : 0 ≤ part plain d b n := select_nn _ _ _ zero_le_one

lemma plain_cycle (d b : ℕ) : Cycle d (part plain d b) := by
  intro m n h
  rw [part_res,mask,mask,cycle_res d b h,plain,plain]

lemma plain_single (hd : 0 < d) (b : ℕ) : ∑ n ∈ range d, part plain d b n = 1 := by
  rw [sum_eq_single_of_mem (b % d) (mem_range.mpr (Nat.mod_lt _ hd))]
  · exact ite_eq_left (Nat.mod_modEq b d)
  intro n hn hn'
  exact ite_eq_right (fun h : n ≡ b [MOD d] =>
    hn' ((Nat.mod_eq_of_lt (mem_range.mp hn)).symm.trans h))

lemma plain_full (hd : 0 < d) (b m : ℕ) : ∑ n ∈ range (d*m), part plain d b n = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ]
    congr 1
    refine (sum_congr rfl (fun n _ => plain_cycle d b ?_)).trans (plain_single hd b)
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d m)).add_right n

lemma plain_partial (hd : 0 < d) (b n : ℕ) :
    |(∑ j ∈ Icc 1 n, part plain d b j) - n/(d:ℝ)| ≤ 2 := by
  let m := n/d
  let F := part plain d b
  have hl : d*m ≤ n := Nat.mul_div_le _ _
  have hu : n+1 ≤ d*(m+1) := by
    rw [Nat.mul_succ]
    have hm := Nat.div_add_mod n d
    have hh := Nat.mod_lt n hd
    unfold m
    omega
  have hA : (m:ℝ) ≤ ∑ j ∈ range (n+1), F j := by
    rw [← plain_full hd b m]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => plain_pos _ _ _)
  have hB : (∑ j ∈ range (n+1), F j) ≤ (m:ℝ)+1 := by
    rw [← Nat.cast_succ,← plain_full hd b (m+1)]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hu) (fun _ _ _ => plain_pos _ _ _)
  have hd' : 0 < (d:ℝ) := by positivity
  have h₁ : (m:ℝ) ≤ n/d := (le_div_iff₀ hd').mpr (by rw [mul_comm];exact_mod_cast hl)
  have h₂ : (n:ℝ)/d ≤ m+1 := (div_le_iff₀ hd').mpr (by
    rw [mul_comm]
    exact_mod_cast (show n ≤ d*(m+1) by omega))
  have he : (∑ j ∈ range (n+1), F j) = F 0 + ∑ j ∈ Icc 1 n, F j := by
    have hh : (range (n+1)).erase 0 = Icc 1 n := by
      ext j
      simp only [mem_erase,mem_range,mem_Icc]
      omega
    rw [← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos n)),hh]
  have hh : F 0 ≤ 1 := select_le _ _ _ zero_le_one
  have hg : 0 ≤ F 0 := plain_pos _ _ _
  change |(∑ j ∈ Icc 1 n, F j) - n/(d:ℝ)| ≤ 2
  exact abs_le.mpr ⟨by linarith only [he,hA,h₂,hh],by linarith only [he,hB,h₁,hg]⟩

lemma plain_ap (hd : 0 < d) (hx : 0 < X) (b : ℕ) :
    |ap plain d b X - 1/d| ≤ 3/X := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hf : |(⌊X⌋₊:ℝ)-X| ≤ 1 := abs_le.mpr
    ⟨by linarith only [Nat.lt_floor_add_one X],by linarith only [Nat.floor_le hx.le]⟩
  have he : |(⌊X⌋₊:ℝ)/d-X/d| ≤ 1 := by
    rw [← sub_div,abs_div,abs_of_nonneg (show 0 ≤ (d:ℝ) from Nat.cast_nonneg d)]
    exact (div_le_self (abs_nonneg _) hd').trans hf
  rw [ap,normSum,show 1/(d:ℝ) = X/d/X by field_simp,← sub_div,abs_div,abs_of_pos hx]
  exact div_le_div_of_nonneg_right ((abs_sub_le _ _ _).trans
    ((add_le_add (plain_partial hd b ⌊X⌋₊) he).trans_eq (by norm_num))) hx.le


lemma plain_limit (hd : 0 < d) (b : ℕ) : HasMean (part plain d b) (1/d) := by
  rw [HasMean,tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x:=(3:ℝ))).div_atTop
      (show Tendsto id (atTop : Filter ℝ) atTop from tendsto_id))
    (Eventually.of_forall fun X => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with X hx
  rw [Real.norm_eq_abs]
  exact plain_ap hd hx b

lemma plain_regular : Regular plain :=
  ⟨fun _ hd b => (plain_limit hd b).unique,
    fun _ hd _ _ b => (plain_limit hd b).id.trans (plain_limit hd _).id.symm⟩

lemma mean_plain : mean plain = 1 := by
  simpa only [part_one,Nat.cast_one,div_one] using (plain_limit one_pos 1).id

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}


structure Linear (W : ℕ → ℝ) : Prop where
  nn : ∀ n, 0 ≤ W n
  bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X → normSum W X ≤ C

variable {A : ℕ → ℝ} {P : ℕ → Prop}

lemma normSum_nn (h : ∀ n, 0 ≤ W n) (X : ℝ) (hx : 0 ≤ X) : 0 ≤ normSum W X :=
  div_nonneg (sum_nonneg fun n _ => h n) hx

lemma normSum_mono (h : ∀ n, 0 < n → W n ≤ V n) (hx : 0 ≤ X) :
    normSum W X ≤ normSum V X :=
  div_le_div_of_nonneg_right (sum_le_sum fun n hn => h n (mem_Icc.mp hn).1) hx

lemma linear (hw : Weight W) : Linear W := by
  obtain ⟨C,hc,h⟩ := hw.upper
  exact ⟨hw.pos,C,hc.le,fun _ hx => (div_le_iff₀ hx).mpr (count_le hw.pos hc.le h hx.le)⟩

lemma plain_linear : Linear plain := by
  refine ⟨fun _ => zero_le_one,1,zero_le_one,fun X hx => ?_⟩
  rw [normSum,div_le_one hx]
  simpa [plain,Nat.card_Icc] using Nat.floor_le hx.le

lemma Linear.mask_nn (h : Linear V) (P : ℕ → Prop) (n : ℕ) : 0 ≤ mask P V n := by
  rw [mask];split
  · exact h.nn n
  exact le_rfl

lemma Linear.mask_le (h : Linear V) (P : ℕ → Prop) (hx : 0 ≤ X) :
    normSum (mask P V) X ≤ normSum V X := by
  refine normSum_mono (fun n _ => ?_) hx
  rw [mask];split
  · exact le_rfl
  exact h.nn n

lemma Linear.restrict (h : Linear V) (P : ℕ → Prop) : Linear (mask P V) := by
  obtain ⟨C,hc,hh⟩ := h.bd
  exact ⟨h.mask_nn P,C,hc,fun X hx => (h.mask_le P hx.le).trans (hh X hx)⟩

lemma Linear.remove (h : Linear V) (p : ℕ) : Linear (OGP.cut p V) := by
  rw [cut_mask]
  exact h.restrict _

lemma mask_all (W : ℕ → ℝ) : mask (fun _ => True) W = W := by ext;simp [mask]

lemma Layer.linear (h : Layer p A W V) (hp : p.Prime) (ha : PrimeData A p)
    (hv : Linear V) (hw : ∀ n, 0 ≤ W n) : Linear W := by
  obtain ⟨C,hc,hh⟩ := hv.bd
  have hs := ha.2.mul_right C
  refine ⟨hw,∑' j, localW p A j*C,tsum_nonneg
    (fun j => mul_nonneg (ha.1 _) hc),fun X hx => ?_⟩
  have he := h.expand hp (fun _ => True) X
  have h₁ : ∀ j, 0 ≤ localW p A j * normSum V (X/↑(p^j:ℕ)) :=
    fun j => mul_nonneg (ha.1 _) (normSum_nn hv.nn _ (by positivity))
  have h₂ (j : ℕ) : localW p A j * normSum V (X/↑(p^j:ℕ)) ≤ localW p A j*C :=
    mul_le_mul_of_nonneg_left (hh _ (by have := hp.pos;positivity)) (ha.1 _)
  simp only [show ∀ j, ascend p j (fun _ => True) = fun _ => True from fun _ => rfl,mask_all] at he
  rw [he]
  exact (Summable.of_nonneg_of_le h₁ h₂ hs).tsum_le_tsum h₂ hs

lemma Layer.limit (h : Layer p A W V) (hp : p.Prime) (ha : PrimeData A p)
    (hv : Linear V) {t : ℕ → ℝ} (ht : ∀ j, HasMean (mask (ascend p j P) V) (t j)) :
    HasMean (mask P W) (∑' j, localW p A j*t j) := by
  obtain ⟨C,hc,hh⟩ := hv.bd
  have hp' := hp.pos
  rw [HasMean,funext (h.expand hp P)]
  refine tendsto_tsum_of_dominated_convergence (ha.2.mul_right C) ?_ ?_
  · intro j
    exact ((show Tendsto _ _ _ from
      (show Tendsto (normSum (mask (ascend p j P) V)) atTop (𝓝 (t j)) from ht j).comp
      (tendsto_id.atTop_div_const (by positivity : 0 < (↑(p^j:ℕ):ℝ))))).const_mul _
  filter_upwards [eventually_gt_atTop 0] with X hx j
  have hx' : 0 < X/↑(p^j:ℕ) := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (ha.1 j)
    (normSum_nn (hv.mask_nn _) _ hx'.le))]
  exact mul_le_mul_of_nonneg_left ((hv.mask_le _ hx'.le).trans (hh _ hx')) (ha.1 j)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}


structure Linked (W V : ℕ → ℝ) (d : ℕ) (t : ℝ) : Prop where
  left : Linear W
  right : Linear V
  law : ∀ P : ℕ → Prop, Cycle d P → ∃ m : ℝ, HasMean (mask P W) (t*m) ∧ HasMean (mask P V) m

variable {A : ℕ → ℝ}

lemma Linked.back (h : Linked V G d t) (hp : p.Prime) (ha : PrimeData A p)
    (h₁ : Layer p A W V) (h₂ : Layer p A F G)
    (hw : ∀ n, 0 ≤ W n) (hf : ∀ n, 0 ≤ F n) :
    Linked W F d t := by
  refine ⟨h₁.linear hp ha h.left hw,h₂.linear hp ha h.right hf,fun P hP => ?_⟩
  choose m hm hm' using fun j => h.law _ (hP.asc p j)
  refine ⟨_,?_,h₂.limit hp ha h.right hm'⟩
  have he := h₁.limit hp ha h.left hm
  simp only [mul_left_comm _ t,tsum_mul_left] at he
  exact he

lemma Linked.residue (h : Linked W V d t) (b : ℕ) : masses W d b = t*masses V d b := by
  obtain ⟨m,hw,hv⟩ := h.law _ (cycle_res d b)
  rw [masses,masses,part_res,part_res,hw.id,hv.id]

lemma Linked.total (h : Linked W V d t) : mean W = t*mean V := by
  obtain ⟨m,hw,hv⟩ := h.law (fun _ => True) (fun _ _ _ => rfl)
  rw [mask_all] at hw hv
  rw [hw.id,hv.id]

def UnitSupport (d : ℕ) (W : ℕ → ℝ) := ∀ n : ℕ, ¬ n.Coprime d → W n = 0

def reduced (d : ℕ) := (range d).filter (fun n => n.Coprime d)

lemma reduced_pos (hd : 0 < d) : 0 < (reduced d).card := by
  have he := coprime_of_eq (Nat.mod_modEq 1 d) (Nat.coprime_one_left _)
  exact card_pos.mpr ⟨1 % d,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),he⟩⟩

lemma UnitSupport.zero (h : UnitSupport d W) (hb : ¬ b.Coprime d) : masses W d b = 0 := by
  have hz : part W d b = fun _ => 0 := by
    funext n
    rw [part,select]
    split
    next he => exact h n fun h' => hb (coprime_of_eq he.symm h')
    rfl
  rw [masses,hz]
  apply HasMean.id
  rw [HasMean,show normSum (fun _ => 0) = (fun _ => 0) by funext; simp [normSum]]
  exact tendsto_const_nhds

lemma Regular.unit (h : Regular W) (hd : 0 < d) (hb : b.Coprime d) :
    masses W d b = masses W d 1 := by simpa only [one_mul] using (h.inv d hd b hb 1).symm

lemma Regular.unit_total (h : Regular W) (hd : 0 < d) (hw : UnitSupport d W) :
    mean W = (reduced d).card * masses W d 1 := by
  have hp : Cycle d (fun n => n.Coprime d) :=
    fun _ _ he => propext ⟨coprime_of_eq he.symm,coprime_of_eq he⟩
  have he : mask (fun n => n.Coprime d) W = W := by
    funext n
    rw [mask];split
    · rfl
    next h => exact (hw n h).symm
  have ha := (h.ev.mask_limit hd hp).id
  rw [he] at ha
  refine ha.trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr (by ext;simp [reduced]) fun b hb => h.unit hd (mem_filter.mp hb).2

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}


def PrimeSet (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p

def avoid (S : Finset ℕ) (n : ℕ) := ∀ p ∈ S, ¬ p ∣ n

def without (S : Finset ℕ) (W : ℕ → ℝ) := mask (avoid S) W

lemma PrimeSet.sub (hs : PrimeSet S) (ht : T ⊆ S) : PrimeSet T :=
  fun _ h => hs _ (ht h)

lemma without_empty (W : ℕ → ℝ) : without ∅ W = W := by
  funext n
  simp [without,mask,avoid]

lemma avoid_insert (S : Finset ℕ) (p n : ℕ) :
    avoid (insert p S) n ↔ ¬ p ∣ n ∧ avoid S n := by simp [avoid]

lemma avoid_mul (hs : PrimeSet S) (m n : ℕ) :
    avoid S (m*n) ↔ avoid S m ∧ avoid S n := by
  refine ⟨fun h => ⟨fun p hp h' => h p hp (dvd_mul_of_dvd_left h' _),
    fun p hp h' => h p hp (dvd_mul_of_dvd_right h' _)⟩,?_⟩
  exact fun h p hp h' => ((hs p hp).dvd_mul.mp h').elim (h.1 p hp) (h.2 p hp)

lemma avoid_pow (hs : PrimeSet S) (hp : p.Prime) (h : p ∉ S) (j : ℕ) :
    avoid S (p^j) := by
  intro q hq h'
  have hqp := (hs q hq).dvd_of_dvd_pow h'
  exact h ((Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp hqp ▸ hq)

lemma without_insert (S : Finset ℕ) (p : ℕ) (W : ℕ → ℝ) :
    without (insert p S) W = OGP.cut p (without S W) := by
  funext n
  rw [OGP.cut,without,without,mask,mask]
  by_cases h : p ∣ n <;> simp [avoid_insert,h]

lemma Regular.without (h : Regular W) (hs : PrimeSet S) : Regular (without S W) := by
  induction S using Finset.induction_on with
  | empty => rwa [without_empty]
  | @insert p S hp ih =>
    rw [without_insert]
    exact (ih (hs.sub (subset_insert _ _))).remove (hs _ (mem_insert_self _ _)).pos

lemma Linear.without (h : Linear W) (S : Finset ℕ) : Linear (without S W) := h.restrict _

lemma without_layer (hs : PrimeSet S) (hp : p.Prime) (h : p ∉ S)
    (hw : ∀ (m n : ℕ), m.Coprime n → W (m*n) = W m * W n) :
    Layer p W (without S W) (without (insert p S) W) := by
  intro j n
  rw [without_insert,OGP.cut]
  by_cases hn : p ∣ n
  · simp [hn]
  simp only [hn,ite_false,without,mask,avoid_mul hs,avoid_pow hs hp h,true_and,
    hw _ _ ((hp.coprime_iff_not_dvd.mpr hn).pow_left _)]
  split <;> simp

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}


lemma base_linked (hd : 0 < d) (h : Regular W) (g : Regular V)
    (hW : Linear W) (hV : Linear V) (hw : UnitSupport d W) (hv : UnitSupport d V)
    (he : mean W = t*mean V) : Linked W V d t := by
  have hu : masses W d 1 = t*masses V d 1 := by
    apply mul_left_cancel₀ (show (↑(reduced d).card:ℝ) ≠ 0 by
      exact_mod_cast (reduced_pos hd).ne')
    rw [← h.unit_total hd hw,he,g.unit_total hd hv,mul_left_comm]
  refine ⟨hW,hV,fun P hp => ⟨_,?_,g.ev.mask_limit hd hp⟩⟩
  rw [mul_sum]
  have eq : (∑ b ∈ (range d).filter P, t*masses V d b) =
      ∑ b ∈ (range d).filter P, masses W d b := by
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b.Coprime d
    · rw [h.unit hd hb,g.unit hd hb,hu]
    rw [hv.zero hb,hw.zero hb,mul_zero]
  rw [eq]
  exact h.ev.mask_limit hd hp

lemma seriesAt_pos (h₁ : W 1 = 1) (h : PrimeData W p) : 1 ≤ seriesAt p W := by
  have ha := h.2.sum_le_tsum {0} (fun j _ => h.1 j)
  simpa only [seriesAt,sum_singleton,localW,pow_zero,h₁,div_one] using ha

theorem remove_one (h : Regular W) (hW : Linear W) (h₁ : W 1 = 1)
    (hm : ∀ (m n : ℕ), m.Coprime n → W (m*n) = W m * W n)
    (hs : PrimeSet S) (hp : p.Prime) (ha : PrimeData W p) (h' : p ∉ S) :
    mean (without (insert p S) W) = mean (without S W) * (seriesAt p W)⁻¹ := by
  have H := without_layer hs hp h' hm
  have hv := hW.without (insert p S)
  have hx := (h.without (hs:=show PrimeSet (insert p S) by
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact hp
    exact hs _ hq)).ev.base
  have he := H.limit (P:=fun _ => True) hp ha hv (t:=fun _ => mean (without (insert p S) W))
    (fun j => by rw [show ascend p j (fun _ => True) = fun _ => True by rfl,mask_all];exact hx)
  rw [mask_all,tsum_mul_right] at he
  have hpos := zero_lt_one.trans_le (seriesAt_pos h₁ ha)
  rw [he.id,mul_comm (∑' j, localW p W j),mul_assoc]
  change _ = _ * (seriesAt p W * (seriesAt p W)⁻¹)
  rw [mul_inv_cancel₀ hpos.ne',mul_one]

theorem remove_many (h : Regular W) (hW : Linear W) (h₁ : W 1 = 1)
    (hm : ∀ (m n : ℕ), m.Coprime n → W (m*n) = W m * W n)
    (ha : ∀ p : ℕ, p.Prime → PrimeData W p) (hs : PrimeSet S) :
    mean (without S W) = mean W * ∏ p ∈ S, (seriesAt p W)⁻¹ := by
  induction S using Finset.induction_on with
  | empty => rw [without_empty,prod_empty,mul_one]
  | @insert p S hp ih =>
    have ht := hs.sub (subset_insert p S)
    have hpr := hs _ (mem_insert_self _ _)
    rw [remove_one h hW h₁ hm ht hpr (ha p hpr) hp,ih ht,prod_insert hp]
    ring

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}


def localF (W : ℕ → ℝ) (p : ℕ) := (1-1/(p:ℝ))*seriesAt p W

def adjust (W : ℕ → ℝ) (S : Finset ℕ) := mean W * ∏ p ∈ S, (localF W p)⁻¹

def ratioAt (W : ℕ → ℝ) (S T : Finset ℕ) :=
  adjust W S * ∏ p ∈ T, (seriesAt p W)⁻¹

lemma inv_small (hp : p.Prime) : 1/(p:ℝ) < 1 :=
  (div_lt_one (by have := hp.pos;positivity)).mpr (by exact_mod_cast hp.one_lt)

lemma plain_sum (hp : p.Prime) :
    HasSum (localW p plain) (1-1/(p:ℝ))⁻¹ := by
  have h := hasSum_geometric_of_lt_one (by positivity) (inv_small hp)
  exact h.congr_fun fun j => by rw [localW,plain,div_pow,one_pow]

lemma plain_data (p : ℕ) (hp : p.Prime) : PrimeData plain p :=
  ⟨fun j => div_nonneg zero_le_one (by positivity),(plain_sum hp).summable⟩

lemma plain_removed (hs : PrimeSet S) :
    mean (without S plain) = ∏ p ∈ S, (1-1/(p:ℝ)) := by
  rw [remove_many plain_regular plain_linear rfl (fun _ _ _ => (one_mul _).symm)
    plain_data hs,mean_plain,one_mul]
  exact prod_congr rfl fun p hp => by rw [seriesAt,(plain_sum (hs p hp)).tsum_eq,inv_inv]

lemma scalar (hs : PrimeSet S) (ht : PrimeSet T) (hst : Disjoint S T)
    (h : Regular W) (hw : Weight W) (ha : ∀ p : ℕ, p.Prime → PrimeData W p) :
    mean (without (S ∪ T) W) = ratioAt W S T * mean (without S plain) := by
  have hu : PrimeSet (S ∪ T) := fun p hp => (mem_union.mp hp).elim (hs p) (ht p)
  rw [plain_removed hs,remove_many h (linear hw) hw.one hw.mul ha hu,prod_union hst,
    ratioAt,adjust]
  have he : (∏ p ∈ S, (localF W p)⁻¹) * (∏ p ∈ S, (1-1/(p:ℝ))) =
      ∏ p ∈ S, (seriesAt p W)⁻¹ := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h₁ := sub_pos.mpr (inv_small (hs p hp))
    rw [localF,mul_inv_rev,mul_assoc,inv_mul_cancel₀ h₁.ne',mul_one]
  rw [← he]
  ring

lemma without_union (S T : Finset ℕ) (W : ℕ → ℝ) :
    without S (without T W) = without (S ∪ T) W := by
  rw [without,without,without,mask_and]
  congr 1
  ext n
  simp only [avoid,Finset.forall_mem_union]

lemma unit_support (hd : 0 < d) (hs : d.primeFactors ⊆ S) (W : ℕ → ℝ) :
    UnitSupport d (without S W) := by
  intro n hn
  rw [without,mask]
  apply ite_eq_right
  intro h
  exact hn (Nat.coprime_of_dvd fun p hp hpn hpd =>
    h p (hs (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne'⟩)) hpn)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}


def primes (w : ℝ) := (Icc 2 ⌊w⌋₊).filter Nat.Prime

def small (S : Finset ℕ) (n : ℕ) := ∏ p ∈ S, p^(n.factorization p)
def model (S : Finset ℕ) (W : ℕ → ℝ) (n : ℕ) := W (small S n)

lemma primeSet_primes (w : ℝ) : PrimeSet (primes w) := fun _ h => (mem_filter.mp h).2

lemma mem_primes (hw : 0 ≤ X) : p ∈ primes X ↔ p.Prime ∧ (p:ℝ) ≤ X := by
  rw [primes,mem_filter,mem_Icc,Nat.le_floor_iff hw]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.two_le,h.2⟩,h.1⟩⟩

lemma cover (hd : (d:ℝ) ≤ X) : d.primeFactors ⊆ primes X := by
  intro p hp
  exact (mem_primes ((Nat.cast_nonneg _).trans hd)).mpr ⟨(Nat.mem_primeFactors.mp hp).1,
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
      (Nat.mem_primeFactors.mp hp).2.1)).trans hd⟩

lemma small_primes (hw : 0 ≤ X) (n : ℕ) : small (primes X) n =
    ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ X), p^(n.factorization p) := by
  symm
  refine prod_subset (fun p hp => (mem_primes hw).mpr ⟨(Nat.mem_primeFactors.mp
    (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩) ?_
  intro p hp h
  have ht : p ∉ n.primeFactors := fun he => h (mem_filter.mpr ⟨he,((mem_primes hw).mp hp).2⟩)
  have he : n.factorization p = 0 := by
    by_contra hn
    exact ht (by rwa [← Nat.support_factorization,Finsupp.mem_support_iff])
  rw [he,pow_zero]

lemma small_avoid (h : avoid S n) : small S n = 1 := by
  refine prod_eq_one fun p hp => ?_
  rw [Nat.factorization_eq_zero_of_not_dvd (h p hp),pow_zero]

lemma small_mul (S : Finset ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    small S (m*n) = small S m * small S n := by
  simp only [small,Nat.factorization_mul hm hn,Finsupp.add_apply,pow_add,prod_mul_distrib]

lemma small_pow (hs : PrimeSet S) (hp : p ∈ S) (j : ℕ) : small S (p^j) = p^j := by
  rw [small,prod_eq_single_of_mem p hp, Nat.factorization_pow_self (hs p hp)]
  intro q hq hne
  have hh := (Nat.coprime_primes (hs q hq) (hs p hp)).mpr hne
  rw [Nat.factorization_eq_zero_of_not_dvd
    ((hs q hq).coprime_iff_not_dvd.mp (hh.pow_right j)),pow_zero]

lemma small_pos (hs : PrimeSet S) (n : ℕ) : 0 < small S n :=
  prod_pos fun p hp => pow_pos (hs p hp).pos _

lemma small_coprime (hs : PrimeSet S) (hp : p.Prime) (hn : ¬p ∣ n) :
    p.Coprime (small S n) := by
  refine Nat.coprime_prod_right_iff.mpr ?_
  intro q hq
  rcases eq_or_ne p q with rfl|hne
  · rw [Nat.factorization_eq_zero_of_not_dvd hn,pow_zero]
    exact Nat.coprime_one_right _
  exact ((Nat.coprime_primes hp (hs q hq)).mpr hne).pow_right _

lemma model_prime (hw : Weight W) (hs : PrimeSet S) (hp : p ∈ S)
    (j : ℕ) (hn : ¬p ∣ n) :
    model S W (p^j*n) = W (p^j) * model S W n := by
  have h := hs p hp
  have hn' : n ≠ 0 := fun he => hn (he ▸ dvd_zero p)
  rw [model,model,small_mul _ (pow_ne_zero _ h.ne_zero) hn',small_pow hs hp,
    hw.mul _ _ ((small_coprime hs h hn).pow_left _)]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}


def Agrees (A W : ℕ → ℝ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, ∀ j n, ¬p ∣ n → W (p^j*n) = A (p^j)*W n

variable {A : ℕ → ℝ}

lemma Agrees.layer (h : Agrees A W (insert p S)) (hp : p.Prime) (hs : PrimeSet S)
    (hp' : p ∉ S) : Layer p A (without S W) (without (insert p S) W) := by
  intro j n
  rw [without_insert,OGP.cut]
  by_cases hn : p ∣ n
  · simp [hn]
  simp only [hn,ite_false,without,mask,avoid_mul hs,avoid_pow hs hp hp',true_and,
    h p (mem_insert_self _ _) j n hn]
  split <;> simp

lemma Agrees.sub (h : Agrees A W S) (ht : T ⊆ S) : Agrees A W T :=
  fun _ hp => h _ (ht hp)

lemma agrees_model (hw : Weight W) (hs : PrimeSet S) : Agrees W (model S W) S :=
  fun _ hp j _ hn => model_prime hw hs hp j hn

lemma agrees_without (hw : Weight W) (hs : PrimeSet S) (ht : PrimeSet T) (hst : Disjoint S T) :
    Agrees W (without T W) S := by
  intro p hp j n hn
  have he := avoid_pow ht (hs p hp) (Finset.disjoint_left.mp hst hp) j
  rw [without,mask,mask,avoid_mul ht,hw.mul _ _
    (((hs p hp).coprime_iff_not_dvd.mpr hn).pow_left _)]
  simp [he]

lemma off_model (hw : Weight W) (S : Finset ℕ) : without S (model S W) = without S plain := by
  funext n
  rw [without,without,mask,mask]
  split
  next h => rw [model,small_avoid h,hw.one,plain]
  rfl

lemma restore (ha : ∀ p : ℕ, p.Prime → PrimeData A p)
    (hw : ∀ n, 0 ≤ W n) (hv : ∀ n, 0 ≤ V n)
    (hs : PrimeSet S) (h₁ : Agrees A W S) (h₂ : Agrees A V S)
    (h : Linked (without S W) (without S V) d t) : Linked W V d t := by
  induction S using Finset.induction_on with
  | empty => rwa [without_empty,without_empty] at h
  | @insert p S hp ih =>
    have h' := hs.sub (subset_insert _ _)
    have hp' := hs p (mem_insert_self _ _)
    have ho {F : ℕ → ℝ} (hf : ∀ n, 0 ≤ F n) (n : ℕ) : 0 ≤ without S F n := by
      rw [without,mask]
      split
      · exact hf n
      exact le_rfl
    exact ih h' (h₁.sub (subset_insert _ _)) (h₂.sub (subset_insert _ _))
      (h.back hp' (ha p hp') (h₁.layer hp' h' hp) (h₂.layer hp' h' hp) (ho hw) (ho hv))

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}


theorem model_linked (f : Form N k χ a) (hn : ¬ CM a)
    (hs : PrimeSet S) (ht : PrimeSet T) (hst : Disjoint S T)
    (hd : 0 < d) (hcov : d.primeFactors ⊆ S) :
    Linked (without T (wt k a)) (model S (wt k a)) d (ratioAt (wt k a) S T) := by
  have hw := f.weights
  have hW := linear hw
  have h := regular f hn
  have ha : ∀ p : ℕ, p.Prime → PrimeData (wt k a) p := fun _ hp => form_data f hp
  have hu : PrimeSet (S ∪ T) := fun p hp => (mem_union.mp hp).elim (hs p) (ht p)
  refine restore ha (hW.without _).nn (fun _ => hw.pos _) hs (agrees_without hw hs ht hst)
    (agrees_model hw hs) ?_
  rw [without_union,off_model hw]
  exact base_linked hd (h.without hu) (plain_regular.without hs) (hW.without _)
    (plain_linear.without _) (unit_support hd (hcov.trans subset_union_left) _)
    (unit_support hd hcov _) (scalar hs ht hst h hw ha)

lemma model_mean (f : Form N k χ a) (hn : ¬ CM a) (hs : PrimeSet S) :
    mean (wt k a) = adjust (wt k a) S * mean (model S (wt k a)) := by
  have ht : PrimeSet ∅ := by intro p hp;simp at hp
  have h := (model_linked f hn hs ht (disjoint_empty_right _) one_pos
    (by simp : Nat.primeFactors 1 ⊆ S)).total
  simpa only [without_empty,ratioAt,prod_empty,mul_one] using h

theorem local_match (f : Form N k χ a) (hn : ¬ CM a) (ht : PrimeSet T)
    (hX : 0 ≤ X) (hT : ∀ p ∈ T, X < (p:ℝ)) (hd : 0 < d) (hcov : (d:ℝ) ≤ X)
    (b : ℕ) :
    masses (without T (wt k a)) d b =
      ratioAt (wt k a) (primes X) T * masses (model (primes X) (wt k a)) d b := by
  have hst : Disjoint (primes X) T := disjoint_left.mpr
    (fun _ hp ht => not_lt_of_ge ((mem_primes hX).mp hp).2 (hT _ ht))
  exact (model_linked f hn (primeSet_primes X) ht hst hd (cover hcov)).residue b

end OGP.Model
end
end
