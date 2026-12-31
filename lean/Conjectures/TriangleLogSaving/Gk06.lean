import Mathlib
import Conjectures.TriangleLogSaving.Gc07

namespace ShiftRoad

def hit (P : Finset ℕ) (z : ℤ) := ∃ i ∈ P, z = (i:ℤ)
noncomputable def bit (P : Finset ℕ) (z : ℤ) : ℤ := by
  classical
  exact if hit P z then 1 else 0

def trans (P Q : Finset ℕ) (s : ℤ) := ∀ z : ℤ, hit P (z-s) ↔ hit Q z
def inside (n : ℕ) (P : Finset ℕ) := ∀ x ∈ P, 2*x < n
noncomputable def err (w : ℕ → ℝ) (x : ℕ) := |w x - (round (w x):ℝ)|
noncomputable def coeff (P Q : Finset ℕ) (d : ℤ) (x : ℕ) :=
  bit P ((x:ℤ)-d) - bit Q ((x:ℤ)+d)
noncomputable def corr (P Q E : Finset ℕ) (w : ℕ → ℝ) (d : ℤ) :=
  ∑ x ∈ E, (coeff P Q d x:ℝ)*w x

theorem bit_sum (P : Finset ℕ) (z : ℤ) :
    (bit P z:ℝ) = ∑ i ∈ P, if z = (i:ℤ) then (1:ℝ) else 0 := by
  classical
  by_cases m : hit P z
  · unfold bit
    rw [if_pos m]
    obtain ⟨i,hi,rfl⟩ := m
    simp [hi]
  unfold bit
  rw [if_neg m,Int.cast_zero]
  exact (Finset.sum_eq_zero fun i hi => ite_eq_right fun e => (m ⟨_,hi,e⟩).elim).symm

theorem count (P : Finset ℕ) (x : ℕ) (d : ℤ) (hd : d ≠ 0) :
    ((P.filter fun i => Nat.dist i x = d.natAbs).card:ℝ) =
      (bit P ((x:ℤ)-d):ℝ) + bit P ((x:ℤ)+d) := by
  rw [bit_sum,bit_sum,← Finset.sum_add_distrib,← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  have eq : Nat.dist i x = d.natAbs ↔ (x:ℤ)-d = i ∨ (x:ℤ)+d = i := by
    unfold Nat.dist
    omega
  have := eq
  split_ifs <;> first | omega | norm_num

theorem integral (P Q E : Finset ℕ) (n : ℕ) (hp : inside n P) (hq : inside n Q)
    (he : inside n E) (dp : Disjoint E P) (dq : Disjoint E Q) (s : ℤ) (hs : s ≠ 0)
    (tr : trans P Q s) (w : ℕ → ℝ)
    (hh : ∀ d ∈ Finset.Icc 1 n, ∃ z : ℤ,
      (∑ x ∈ E, (((P.filter fun i => Nat.dist i x = d).card:ℝ) -
        ((Q.filter fun i => Nat.dist i x = d).card:ℝ)) * w x) = z) :
    ∀ d, ∃ z : ℤ, corr P Q E w d = z := by
  classical
  have zero (d : ℤ) (h : d = 0 ∨ (n:ℤ) < d.natAbs) : corr P Q E w d = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have a := he x hx
    have h1 : ¬ hit P ((x:ℤ)-d) := by
      rintro ⟨i,hi,e⟩
      have := hp i hi
      have : x ≠ i := fun f => Finset.disjoint_left.mp dp hx (f.symm ▸ hi)
      omega
    have h2 : ¬ hit Q ((x:ℤ)+d) := by
      rintro ⟨i,hi,e⟩
      have := hq i hi
      have : x ≠ i := fun f => Finset.disjoint_left.mp dq hx (f.symm ▸ hi)
      omega
    simp [coeff,bit,h1,h2]
  have shift (d : ℤ) : corr P Q E w (d+s) = -corr P Q E w (-d) := by
    have bt (i : ℤ) : bit P (i-s) = bit Q i := by simp [bit,tr i]
    unfold corr
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    unfold coeff
    rw [← sub_sub,bt,← bt ((x:ℤ)+(d+s)),show (x:ℤ)+(d+s)-s=x+d by omega,
      sub_neg_eq_add,← sub_eq_add_neg _ d]
    push_cast
    ring
  have step (d : ℤ) : ∃ z : ℤ, corr P Q E w d - corr P Q E w (d+s) = z := by
    rw [shift,sub_neg_eq_add]
    by_cases m : d.natAbs ∈ Finset.Icc 1 n
    · obtain ⟨z,e⟩ := hh _ m
      have ne : d ≠ 0 := by have := Finset.mem_Icc.mp m; omega
      refine ⟨z,?_⟩
      rw [← e]
      unfold corr
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [count P x d ne,count Q x d ne]
      unfold coeff
      rw [sub_neg_eq_add,← sub_eq_add_neg _ d]
      push_cast
      ring
    simp only [Finset.mem_Icc] at m
    exact ⟨0,by rw [zero d (by omega),zero (-d) (by omega)];simp⟩
  intro d
  let k := n + d.natAbs + 1
  have far : (n:ℤ) < (d + k*s).natAbs := by
    have hk : (k:ℤ) = n + (d.natAbs:ℤ) + 1 := by unfold k;push_cast;rfl
    have hk0 : (0:ℤ) ≤ k := by positivity
    rcases lt_or_gt_of_ne hs with a|a
    · have := mul_le_mul_of_nonneg_left (show s ≤ -1 by omega) hk0
      omega
    have := mul_le_mul_of_nonneg_left (show 1 ≤ s by omega) hk0
    omega
  have aux (j : ℕ) : ∃ z : ℤ, corr P Q E w d - corr P Q E w (d+j*s) = z := by
    induction j with
    | zero => exact ⟨0,by simp⟩
    | succ j ih =>
      obtain ⟨z,hz⟩ := ih
      obtain ⟨y,hy⟩ := step (d+j*s)
      refine ⟨z+y,?_⟩
      rw [Int.cast_add (R:=ℝ),← hz,← hy, show d+((j.succ:ℕ):ℤ)*s = d+j*s+s by push_cast;ring]
      ring
  obtain ⟨z,e⟩ := aux k
  rw [zero _ (Or.inr far),sub_zero] at e
  exact ⟨z,e⟩

noncomputable local instance (P : Finset ℕ) (z : ℤ) : Decidable (hit P z) := Classical.propDecidable _
theorem running (P Q E : Finset ℕ) (w : ℕ → ℝ) (x : ℕ) (hx : x ∈ E)
    (p : ℕ) (hp : p ∈ P) (z : ℤ) (hz : corr P Q E w ((x:ℤ)-p) = z) :
    err w x ≤ ∑ y ∈ E, ((if y ≠ x ∧ hit P ((y:ℤ)-((x:ℤ)-p)) then (1:ℝ) else 0) +
      (if hit Q ((y:ℤ)+((x:ℤ)-p)) then 1 else 0))*err w y := by
  classical
  let a := fun y : ℕ => (if y=x then (1:ℤ) else 0) - coeff P Q ((x:ℤ)-p) y
  let k := z + ∑ y ∈ E, a y * round (w y)
  have e : w x - (k:ℝ) = ∑ y ∈ E, (a y:ℝ)*(w y - (round (w y):ℝ)) := by
    simp only [mul_sub,Finset.sum_sub_distrib,k,Int.cast_add,Int.cast_sum,Int.cast_mul]
    rw [← hz, ← sub_sub]
    congr 1
    simp [a,sub_mul,Finset.sum_sub_distrib,ite_mul,hx,corr]
  apply (round_le (w x) k).trans
  rw [e]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro y _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  by_cases hy : y=x
  · subst y
    have h : hit P (p:ℤ) := ⟨_,hp,by omega⟩
    simp [a,coeff,bit,h]
    split_ifs <;> norm_num
  simp [a,coeff,bit,hy]
  split_ifs <;> norm_num
def rough (n : ℕ) (U : Finset ℕ) := ∀ x ∈ U, 2*x < n ∧
  Real.sqrt (Real.log n) < Real.log (n-x).minFac

def eligible (n : ℕ) (X : Finset ℕ) := ∀ x ∈ X, n ≤ 4*x ∧ 2*x < n ∧ x.Prime
theorem large {n : ℕ} {δ c : ℝ} (hn : 0 < n) (hL : 1 ≤ Real.log n) (hc : 0 < c)
    (hw : 3/c < Real.log n^δ) (x : ℝ)
    (hx : c * ((n:ℝ)^2 / ((Real.log n)^2 * (Nat.totient n:ℝ))) ≤ x) :
    3*(n:ℝ) < x * Real.log n ^ ((2:ℝ)+δ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hφ : (0:ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.mpr hn
  have hl : 0 < Real.log n := by linarith
  have ht : (Nat.totient n:ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
  have e : c * n ≤ x * Real.log n ^ 2 := by
    apply le_of_mul_le_mul_right _ hφ
    rw [mul_assoc x]
    apply le_trans _ ((div_le_iff₀ (by positivity : 0 < (Real.log n)^2 * (Nat.totient n:ℝ))).mp
      (by rw [mul_div_assoc]; exact hx : c * (n:ℝ)^2 / ((Real.log n)^2 * (Nat.totient n:ℝ)) ≤ x))
    rw [mul_assoc,pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hp.le) hc.le
  rw [Real.rpow_add hl,Real.rpow_two,← mul_assoc]
  exact lt_of_lt_of_le (by nlinarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hw) hp])
    (mul_le_mul_of_nonneg_right e (by positivity))


def sieve (n : ℕ) (δ : ℝ) :=
  ∀ U X : Finset ℕ, rough n U → eligible n X →
    ∀ H : Finset ℤ, H.card = 4 → 0 ∉ H →
    (∀ x ∈ X, ∀ a ∈ H, ∃ y ∈ U, ((x:ℤ)+a).natAbs = n-y) →
      (X.card:ℝ)*(Real.log n)^((3:ℝ)-δ) ≤ n

theorem getSieve (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, sieve n δ := by
  filter_upwards [DualSieve319.uniform 1 4 (by decide) δ hδ] with n hn
  intro U X hu hx H hh h0 hs
  rcases X.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · simp
  have ha : (insert (0:ℤ) H).card = 1+4 := by
    rw [Finset.card_insert_of_notMem h0,hh]
  have h1 (x) (h : x ∈ X) : DualSieve319.strong n ((x:ℤ)+0) := by
    simp [DualSieve319.strong,(hx _ h).2.2,(hx _ h).1]
  have hb (a) (ha : a ∈ insert (0:ℤ) H) : |a| ≤ 2*(n:ℤ) := by
    rcases Finset.mem_insert.mp ha with rfl|h
    · simp
    obtain ⟨b,hb,e⟩ := hs y hy a h
    have := (hx _ hy).2.1
    exact abs_le.mpr (by omega)
  have hr := hn _ {0} (by simp) ha (by simp) hb X (by
    intro x h
    refine ⟨by have := (hx _ h).2.1; omega,?_,by simpa using h1 x h⟩
    intro a m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact Or.inl (h1 _ h)
    obtain ⟨w,hw,e⟩ := hs x h a m
    right
    unfold DualSieve319.weak
    rw [e]
    exact (hu w hw).2)
  norm_num at hr
  exact hr

theorem four (a b c d : ℤ) (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    ({a,b,c,d}:Finset ℤ).card = 4 := by
  simp [Finset.card_insert_of_notMem,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]

theorem pair {n : ℕ} {δ : ℝ} (sv : sieve n δ) (U P Q X : Finset ℕ)
    (hu : rough n U) (hp : P ⊆ U) (hq : Q ⊆ U) (hd : Disjoint P Q)
    (s : ℤ) (hs : s ≠ 0) (tr : trans P Q s) (hx : eligible n X) (xp : X ⊆ P)
    (t : ℤ) (neg : Bool)
    (test : ∀ p ∈ X, if neg then hit Q (t-p) else t ≠ 0 ∧ hit P (p+t)) :
    (X.card:ℝ)*(Real.log n)^((3:ℝ)-δ) ≤ n := by
  rcases X.eq_empty_or_nonempty with rfl|⟨p,m⟩
  · simp
  have step (i) (hi : i ∈ P) : ∃ j ∈ Q, (i:ℤ)+s=j :=
    (tr _).mp ⟨_,hi,by omega⟩
  have base (i) (hi : i ∈ X) : ∃ j ∈ U, (i:ℤ)+s=j := by
    obtain ⟨j,hj,e⟩ := step i (xp hi)
    exact ⟨_,hq hj,e⟩
  have a := (hx p m).2.1
  obtain ⟨q,hq',eq⟩ := base p m
  have b := (hu q hq').1
  let u := if neg then (n:ℤ)-t else t-n
  have ne : u ≠ 0 ∧ u+s ≠ 0 ∧ u ≠ -(n:ℤ) ∧ u ≠ s-n ∧ u+s ≠ -(n:ℤ) := by
    have h := test p m
    unfold u
    split at h
    · rename_i he
      rw [if_pos he]
      obtain ⟨i,hi,e⟩ := h
      obtain ⟨j,hj,f⟩ := (tr _).mpr ⟨_,hi,e⟩
      have := (hu i (hq hi)).1
      have := (hu j (hp hj)).1
      omega
    rename_i he
    rw [if_neg he]
    obtain ⟨ht,i,hi,e⟩ := h
    obtain ⟨j,hj,f⟩ := step i hi
    have := (hu i (hp hi)).1
    have := (hu j (hq hj)).1
    obtain ⟨k,hk,g⟩ := step p (xp m)
    have : i ≠ k := fun h => Finset.disjoint_left.mp hd hi (h.symm ▸ hk)
    have : p ≠ j := fun h => Finset.disjoint_left.mp hd (xp m) (h.symm ▸ hj)
    omega
  apply sv U X hu hx {-(n:ℤ),s-n,u,u+s} (four _ _ _ _ (by omega)) (by simp;omega)
  intro i hi v hv
  have ai := (hx i hi).2.1
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|h
  · exact ⟨_,hp (xp hi),by omega⟩
  · obtain ⟨j,hj,e⟩ := base i hi
    have := (hu j hj).1
    exact ⟨_,hj,by omega⟩
  have z := test i hi
  unfold u at h
  split at z
  · rename_i he
    simp only [if_pos he] at h
    obtain ⟨k,hk,e⟩ := z
    obtain ⟨j,hj,f⟩ := (tr _).mpr ⟨_,hk,e⟩
    have := (hu k (hq hk)).1
    have := (hu j (hp hj)).1
    rcases h with rfl|rfl
    · exact ⟨_,hq hk,by omega⟩
    exact ⟨_,hp hj,by omega⟩
  rename_i he
  simp only [if_neg he] at h
  obtain ⟨_,k,hk,e⟩ := z
  obtain ⟨j,hj,f⟩ := step k hk
  have := (hu k (hp hk)).1
  have := (hu j (hq hj)).1
  rcases h with rfl|rfl
  · exact ⟨_,hp hk,by omega⟩
  exact ⟨_,hq hj,by omega⟩

theorem avg {n : ℕ} {δ : ℝ} (hn : 1 ≤ n) (sv : sieve n δ) (U P Q X E : Finset ℕ)
    (hu : rough n U) (hp : P ⊆ U) (hq : Q ⊆ U) (hd : Disjoint P Q)
    (s : ℤ) (hs : s ≠ 0) (tr : trans P Q s) (hx : eligible n X) (xp : X ⊆ P)
    (w : ℕ → ℝ) (hw : ∀ d, ∃ z : ℤ, corr P Q E w d = z) (x : ℕ) (m : x ∈ E) :
    (X.card:ℝ)*err w x * (Real.log n)^((3:ℝ)-δ) ≤ 2*n * ∑ y ∈ E, err w y := by
  classical
  let D := fun (y p : ℕ) => y ≠ x ∧ hit P ((y:ℤ)-((x:ℤ)-p))
  let R := fun (y p : ℕ) => hit Q ((y:ℤ)+((x:ℤ)-p))
  let T := (Real.log n)^((3:ℝ)-δ)
  have h (p) (a : p ∈ X) : err w x ≤ ∑ y ∈ E,
      ((if D y p then (1:ℝ) else 0) + (if R y p then 1 else 0))*err w y := by
    obtain ⟨z,hz⟩ := hw ((x:ℤ)-p)
    exact running P Q E w x m p (xp a) z hz
  have e := Finset.sum_le_sum h
  rw [Finset.sum_comm,Finset.sum_const,nsmul_eq_mul] at e
  have ht : 0 ≤ T := Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hn)) _
  apply (mul_le_mul_of_nonneg_right e ht).trans
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole,mul_right_comm,add_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have aux (Y : Finset ℕ) (hy : Y ⊆ X) := pair sv U P Q Y hu hp hq hd s hs tr
    (fun i hi => hx i (hy hi)) (hy.trans xp)
  have a := aux (X.filter (D y)) (Finset.filter_subset _ _) ((y:ℤ)-x) false (by
    intro p h
    obtain ⟨_,ne,q,hq,e⟩ := Finset.mem_filter.mp h
    simp only [Bool.false_eq_true,↓reduceIte]
    exact ⟨by omega,q,hq,by omega⟩)
  have b := aux (X.filter (R y)) (Finset.filter_subset _ _) ((y:ℤ)+x) true (by
    intro p h
    obtain ⟨_,q,hq,e⟩ := Finset.mem_filter.mp h
    exact ⟨q,hq,by omega⟩)
  rw [two_mul]
  exact add_le_add a b
end ShiftRoad


theorem Conjectures.TriangleLogSaving.Gk06 : (open scoped Classical in
∀ c ε : ℝ, 0 < c → 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let Y := (n:ℝ)^2 / (L^2 * (Nat.totient n : ℝ))
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P ∪ Q ⊆ U → Disjoint P Q → Disjoint Q A →
 (∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
 c*Y ≤ ((P ∩ A).card:ℝ) →
let E := U \ (A ∪ P ∪ Q)
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let distZ := fun t : ℝ => |t - (round t:ℝ)|
∀ w : ℕ → ℝ, (∀ d ∈ J, ∃ z : ℤ, ∑ x ∈ E, M d x * w x = (z:ℝ)) →
  ∀ x ∈ E, L^((1:ℝ)-ε) * distZ (w x) ≤ ∑ y ∈ E, distZ (w y)) := by
  classical
  intro c ε hc he
  let δ := ε/2
  have hd : 0 < δ := by positivity
  have hl : Filter.Tendsto (fun n : ℕ => Real.log (n:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply Filter.eventually_atTop.mp
  filter_upwards [ShiftRoad.getSieve δ hd,
    hl.eventually (Filter.eventually_ge_atTop 1),
    ((tendsto_rpow_atTop hd).comp hl).eventually (Filter.eventually_gt_atTop (3/c))] with
    n sv hl' hb
  intro hn _ L Y I A U P Q sub dp _ ⟨s,hs,tr⟩ big E M J distZ w hw x m
  have hL : 1 ≤ L := hl'
  have hu : ShiftRoad.rough n U := by
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact ⟨(Finset.mem_filter.mp a).2.2,b⟩
  have hx : ShiftRoad.eligible n (P ∩ A) := by
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hi).2
    exact ⟨(Finset.mem_filter.mp a).2.1,(Finset.mem_filter.mp a).2.2,b⟩
  have hp : P ⊆ U := fun i hi => sub (Finset.mem_union_left _ hi)
  have hq : Q ⊆ U := fun i hi => sub (Finset.mem_union_right _ hi)
  have ht : ShiftRoad.trans P Q s := by
    intro z
    rw [ShiftRoad.hit,ShiftRoad.hit,← tr]
    exact exists_congr fun p => and_congr_right fun _ => by omega
  have hi := ShiftRoad.integral P Q E n (fun i h => (hu i (hp h)).1)
    (fun i h => (hu i (hq h)).1) (fun i h => (hu i (Finset.mem_sdiff.mp h).1).1)
    (Finset.disjoint_left.mpr fun i h a => (Finset.mem_sdiff.mp h).2
      (Finset.mem_union_left _ (Finset.mem_union_right _ a)))
    (Finset.disjoint_left.mpr fun i h a => (Finset.mem_sdiff.mp h).2
      (Finset.mem_union_right _ a)) s hs ht w hw
  have a := ShiftRoad.avg (by omega) sv U P Q (P ∩ A) E hu hp hq dp s hs ht hx
    Finset.inter_subset_left w hi x m
  have b := ShiftRoad.large (n := n) (δ := δ) (by omega) hL hc hb _ big
  have hl0 : 0 < L := by linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*n)
  apply le_trans _ a
  change 2*(n:ℝ)*(L^((1:ℝ)-ε)*ShiftRoad.err w x) ≤ _ * L^((3:ℝ)-δ)
  rw [show (3:ℝ)-δ = (2+δ)+(1-ε) by unfold δ;ring, Real.rpow_add hl0]
  have h := mul_le_mul_of_nonneg_right (show 2*(n:ℝ) ≤ ((P ∩ A).card:ℝ)*L^((2:ℝ)+δ) by
    exact le_trans (by linarith : 2*(n:ℝ) ≤ 3*n) b.le)
    (show 0 ≤ L^((1:ℝ)-ε)*ShiftRoad.err w x by unfold ShiftRoad.err;positivity)
  exact h.trans_eq (by ring)
