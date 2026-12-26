import Mathlib
import Conjectures.Collatz.CensusMarkedTime

open Finset LingzeTime LingzeDelay
namespace LingzeMixed

/- Peeling off the first odd step gives a positive finite numerator.
   The nested periods then allow reconstruction by forward differences. -/

def q (i : ℕ) := if i=0 then 1 else 2*3^(i-1)
def w (V : Finset ℕ) := ∑ i ∈ V,q i

lemma qp (i : ℕ) : 0 < q i := by unfold q;split <;> positivity

lemma qd {i j : ℕ} (le : i ≤ j) : q i ∣ q j := by
  by_cases h : i=0
  · simp [h,q]
  simp only [q,ite_eq_right h,ite_eq_right (show j ≠ 0 by omega)]
  exact Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 (by omega))

variable {𝕜 : Type} [CommRing 𝕜]

def delay (a : ℕ) (f : ℕ → 𝕜) (m : ℕ) := if a ≤ m then f (m-a) else 0
def back (V : Finset ℕ) (f : ℕ → 𝕜) (n : ℕ) :=
  ∑ A ∈ V.powerset, (-1:𝕜)^A.card * delay (w A) f n

lemma wi {i : ℕ} {V : Finset ℕ} (hi : i ∉ V) : w (insert i V)=q i+w V :=
  sum_insert hi
lemma wm {V A : Finset ℕ} (h : A ∈ V.powerset) : w A ≤ w V :=
  sum_le_sum_of_subset (mem_powerset.mp h)
lemma delay2 (a b : ℕ) (f : ℕ → 𝕜) (n : ℕ) :
    delay (a+b) f n = delay a (delay b f) n := by
  unfold delay
  rw [Nat.sub_sub]
  split_ifs <;> first | rfl | omega

lemma backS (V : Finset ℕ) (f g : ℕ → 𝕜) :
    back V (fun m => f m-g m) = fun m => back V f m-back V g m := by
  funext n
  unfold back
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  unfold delay
  split <;> simp [mul_sub]

lemma backSum (V : Finset ℕ) (f : ℕ → ℕ → 𝕜) (Q : ℕ) :
    back V (fun m => ∑ r ∈ range Q,f r m) = fun m => ∑ r ∈ range Q,back V (f r) m := by
  funext n
  unfold back
  rw [sum_comm (s:=range Q)]
  refine sum_congr rfl fun A _ => ?_
  unfold delay
  split <;> simp [mul_sum]

lemma backD (V : Finset ℕ) (f : ℕ → 𝕜) (r : ℕ) :
    back V (delay r f) = delay r (back V f) := by
  funext n
  unfold back
  simp only [← delay2]
  by_cases h : r ≤ n
  · rw [delay,ite_eq_left h]
    refine sum_congr rfl fun A _ => ?_
    rw [add_comm (w A) r,delay2]
    simp only [delay,h,ite_true]
  · rw [delay,ite_eq_right h]
    refine sum_eq_zero fun A _ => ?_
    simp [delay,show ¬w A+r ≤ n by omega]

lemma backI {i : ℕ} {V : Finset ℕ} (hi : i ∉ V) (f : ℕ → 𝕜) :
    back (insert i V) f = back V (fun m => f m - delay (q i) f m) := by
  funext n
  simp only [backS]
  unfold back
  rw [sum_powerset_insert hi,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl ?_
  intro A hA
  have e : i ∉ A := fun u => hi (mem_powerset.mp hA u)
  rw [card_insert_of_notMem e,wi e,pow_succ,add_comm (q i),delay2]
  ring

lemma backNil (f : ℕ → 𝕜) : back ∅ f=f := by
  funext m
  simp [back,w,delay]

lemma delay_mass (f : ℕ → ℤ) (a b n : ℕ) (le : a+b ≤ n) (stop : ∀ i, b ≤ i → f i=0) :
    ∑ i ∈ range n,delay a f i = ∑ i ∈ range b,f i := by
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le le
  rw [e,add_assoc,sum_range_add]
  have h : ∑ i ∈ range a,delay a f i=0 := sum_eq_zero fun i u => by
    simp [delay,(mem_range.mp u).not_ge]
  rw [h,zero_add,sum_range_add,show ∑ i ∈ range t, delay a f (a+(b+i))=0 from
    sum_eq_zero fun i _ => by simp [delay,stop (b+i) (by omega)],add_zero]
  simp [delay]

def H (l B y m : ℕ) : ℤ := N l B m y

lemma per (l : ℕ) : 2^(q l) ≡ 1 [MOD 3^l] := by
  cases l with
  | zero => exact Nat.modEq_one
  | succ l => simpa [q] using tick l

lemma branchPeriod (l B i : ℕ) : R l B (q l+i) = R l B i := by
  have h := req l B (q l+i)
  rw [add_assoc,pow_add 2 (q l) (i+1),mul_assoc,pow_add 2 (q l) i] at h
  have e : 2^(q l)*(3*B) ≡ 3*B [MOD 3^(l+1)] := by
    rw [mul_left_comm,pow_succ' 3]
    simpa using ((per l).mul_right B).mul_left' 3
  have a := (Nat.ModEq.refl (2^(q l)*2^i)).add e
  rw [← mul_add] at a
  have b := Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow (l+1) (q l) (show Nat.Coprime 3 2 by decide)) (a.trans h)
  have g := Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow (l+1) (i+1) (show Nat.Coprime 3 2 by decide)) (b.symm.trans (req l B i))
  unfold Nat.ModEq at g
  rwa [Nat.mod_eq_of_lt (rlt _ _ _),Nat.mod_eq_of_lt (rlt _ _ _)] at g

lemma unitR (l B i : ℕ) : R l B i % 3 ≠ 0 := by
  intro eq
  have h := (req l B i).of_dvd (dvd_pow_self 3 (by omega))
  unfold Nat.ModEq at h
  rw [Nat.add_mul_mod_self_left,Nat.mul_mod,eq,mul_zero,Nat.zero_mod] at h
  exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr h))

lemma recursion (l B k y : ℕ) (bl : B<3^l) (lt : l<k) (g : Good k y) :
    (fun m => H l B y m-delay (q l) (H l B y) m) =
    fun m => ∑ i ∈ range (q l), delay (i+1) (H (l+1) (R l B i) y) m := by
  funext m
  have aux (n : ℕ) : H l B y n =
      ∑ i ∈ range n,delay (i+1) (H (l+1) (R l B i) y) n := by
    unfold H
    rw [sumN l B n k y bl lt g,Nat.cast_sum]
    refine sum_congr rfl ?_
    intro i hi
    rw [delay,ite_eq_left (show i+1 ≤ n from mem_range.mp hi)]
    rfl
  rw [aux]
  by_cases hm : q l ≤ m
  · rw [delay,ite_eq_left hm,aux]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left,sum_range_add]
    have tmp (i : ℕ) : delay (q l+i+1) (H (l+1) (R l B (q l+i)) y) (q l+r) =
        delay (i+1) (H (l+1) (R l B i) y) r := by
      rw [branchPeriod]
      simp [delay,add_assoc,show q l+r-(q l+(i+1))=r-(i+1) by omega]
    simp_rw [tmp]
    exact add_sub_cancel_right _ _
  · rw [delay,ite_eq_right hm,sub_zero]
    apply sum_subset (range_mono (le_of_not_ge hm))
    intro i _ h
    simp only [mem_range] at h
    simp [delay,show ¬i+1 ≤ m by omega]

lemma single (k B y : ℕ) (hk : 0<k) (u : B % 3 ≠ 0) (g : Good k y) :
    ∃ i < q k, ∀ r < q k, B ≡ 2^r*y [MOD 3^k] ↔ r=i := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have a (x : ℕ) (hx : x % 3 ≠ 0) : ∃ i < q (l+1), 2^i ≡ x [MOD 3^(l+1)] := by
    obtain ⟨i,hi,e⟩ := unitturn (x:ℤ) (by omega) l
    refine ⟨i,by simpa [q] using hi,?_⟩
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact e
  obtain ⟨i,hi,b⟩ := a B u
  obtain ⟨j,hj,c⟩ := a y g.2.2
  let v := i+q (l+1)-j
  let r := v % q (l+1)
  have hr : r < q (l+1) := Nat.mod_lt _ (qp _)
  have e : B ≡ 2^r*y [MOD 3^(l+1)] := by
    have t : 2^v ≡ 2^r [MOD 3^(l+1)] := by simpa [r,q] using reduce l v
    apply Nat.ModEq.trans _ (t.mul c)
    rw [← pow_add,show v+j=i+q (l+1) by unfold v;omega,pow_add 2 i]
    exact b.symm.trans (by simpa using (per (l+1)).symm.mul_left (2^i))
  refine ⟨r,hr,fun w hw => ⟨fun t => ?_,by rintro rfl;exact e⟩⟩
  have cp : Nat.Coprime 3 y := Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun h => g.2.2 (Nat.dvd_iff_mod_eq_zero.mp h))
  apply LingzeDelay.unique l _ _ (by simpa [q] using hw) (by simpa [q] using hr)
  exact Nat.ModEq.cancel_right_of_coprime (cp.pow_left (l+1)) (t.symm.trans e)

def Nice (V : Finset ℕ) (f : ℕ → ℤ) (A : ℕ) :=
  (∀ n, 0 ≤ back V f n ∧ (w V ≤ n → back V f n=0)) ∧
  ∑ n ∈ range (w V),back V f n = (A:ℤ)

lemma endcase (k B y : ℕ) (hk : 0<k) (bl : B<3^k) (u : B % 3 ≠ 0) (g : Good k y) :
    Nice {k} (H k B y) 1 := by
  have eq (m : ℕ) : H k B y m = if B ≡ 2^m*y [MOD 3^k] then 1 else 0 := by
    unfold H;rw [noN _ _ _ _ bl g];split <;> simp
  have term (m : ℕ) :
      back {k} (H k B y) m = if m<q k then H k B y m else 0 := by
    rw [show ({k}:Finset ℕ)=insert k ∅ from rfl,backI (notMem_empty k),backNil]
    by_cases h : m<q k
    · simp [delay,h,h.not_ge]
    · have le : q k ≤ m := by omega
      have e : 2^m*y ≡ 2^(m-q k)*y [MOD 3^k] := by
        have z := (per k).mul_right (2^(m-q k)*y)
        rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le le,one_mul] at z
      have a : B ≡ 2^m*y [MOD 3^k] ↔ B ≡ 2^(m-q k)*y [MOD 3^k] :=
        ⟨fun t => t.trans e,fun t => t.trans e.symm⟩
      simp only [delay,ite_eq_left le,ite_eq_right h,eq,a,sub_self]
  obtain ⟨i,hi,spec⟩ := single _ _ _ hk u g
  have ew : w {k}=q k := by simp [w]
  unfold Nice
  rw [ew]
  constructor
  · intro n
    rw [term]
    unfold H
    split
    next h => exact ⟨by positivity,fun le => False.elim (h.not_ge le)⟩
    next => simp
  · calc
      _ = ∑ r ∈ range (q k), if r=i then (1:ℤ) else 0 := by
        apply sum_congr rfl
        intro r hr
        have h := mem_range.mp hr
        rw [term,ite_eq_left h,eq]
        simp only [spec r h]
      _ = _ := by simp [hi]

lemma carry (V : Finset ℕ) (f : ℕ → ℤ) (i A : ℕ) (g : ℕ → ℕ → ℤ)
    (hi : i ∉ V)
    (recf : (fun n => f n-delay (q i) f n) =
      fun n => ∑ j ∈ range (q i),delay (j+1) (g j) n)
    (good : ∀ j, Nice V (g j) A) :
    Nice (insert i V) f (q i*A) := by
  have h (n : ℕ) :
      back (insert i V) f n = ∑ j ∈ range (q i),delay (j+1) (back V (g j)) n := by
    rw [backI hi,recf]
    have t := backSum V (fun j => delay (j+1) (g j)) (q i)
    simp only [backD] at t
    exact congrFun t n
  unfold Nice
  simp_rw [h,wi hi]
  constructor
  · intro n
    constructor
    · apply sum_nonneg
      intro j _
      unfold delay
      split
      · exact ((good j).1 _).1
      · exact le_rfl
    · intro hn
      apply sum_eq_zero
      intro j hj
      have := mem_range.mp hj
      unfold delay
      split
      · exact ((good j).1 _).2 (by omega)
      · rfl
  · rw [sum_comm]
    calc
      _ = ∑ _j ∈ range (q i), (A:ℤ) := by
        refine sum_congr rfl ?_
        intro j hj
        have t := mem_range.mp hj
        rw [delay_mass _ _ (w V) _ (by omega) (fun m => ((good j).1 m).2)]
        exact (good j).2
      _ = _ := by simp

lemma compressed (k y : ℕ) (hk : 0<k) (g : Good k y) (d : ℕ) :
    ∀ l B, l+d=k → B < 3^l → (l=k → B % 3 ≠ 0) →
      Nice (Icc l k) (H l B y) (∏ i ∈ Ico l k,q i) := by
  induction d with
  | zero =>
    intro l B e bl u
    rw [add_zero] at e
    subst l
    simpa using endcase k B y hk bl (u rfl) g
  | succ d ih =>
    intro l B e bl _
    have lt : l<k := by omega
    rw [← insert_Icc_add_one_left_eq_Icc lt.le,← insert_Ico_add_one_left_eq_Ico lt,
      prod_insert (by simp)]
    exact carry _ _ _ _ (fun j => H (l+1) (R l B j) y) (by simp) (recursion _ _ _ _ bl lt g)
      (fun j => ih _ _ (by omega) (rlt _ _ _) (fun _ => unitR _ _ _))

/-- The forward operator shifted into the nonnegative half-line. -/
def D (V : Finset ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  ∑ A ∈ V.powerset, (-1:ℂ)^A.card * f (n + (w V-w A))

lemma backToD (V : Finset ℕ) (f : ℕ → ℂ) (n : ℕ) :
    back V f (n+w V) = D V f n := by
  refine sum_congr rfl ?_
  intro A h
  have := wm h
  rw [delay,ite_eq_left (by omega),show n+w V-w A=n+(w V-w A) by omega]

lemma annihilate (V : Finset ℕ) (f : ℕ → ℤ) (A : ℕ) (h : Nice V f A) (n : ℕ) :
    D V (fun m => (f m : ℂ)) n = 0 := by
  rw [← backToD]
  have e := congrArg (fun t : ℤ => (t:ℂ)) ((h.1 (n+w V)).2 (by omega))
  simpa [back,delay,apply_ite (Int.cast : ℤ → ℂ)] using e

lemma dins (V : Finset ℕ) (i : ℕ) (hi : i ∉ V) (f : ℕ → ℂ) (n : ℕ) :
    D (insert i V) f n = D V f (n+q i) - D V f n := by
  rw [← backToD,backI hi,backS,wi hi,← add_assoc]
  simp only [backD]
  rw [delay,ite_eq_left (by omega),show n+q i+w V-q i=n+w V by omega,backToD,backToD]

lemma dsub (V : Finset ℕ) (f g : ℕ → ℂ) (n : ℕ) :
    D V (fun m => f m-g m) n = D V f n - D V g n := by
  simp [D,mul_sub,sum_sub_distrib]

lemma dstep (V : Finset ℕ) (i : ℕ) (hi : i ∉ V) (f : ℕ → ℂ) (n : ℕ) :
    D (insert i V) f n = D V (fun m => f (m+q i)-f m) n := by
  rw [dins V i hi,dsub]
  simp [D,add_right_comm n (q i)]

lemma dcomb (V : Finset ℕ) (p : ℕ → ℂ) (m n : ℕ) :
    D V (fun t => ∑ j ∈ range m,p j*(t:ℂ)^j) n =
      ∑ j ∈ range m,p j*D V (fun t => (t:ℂ)^j) n := by
  unfold D
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun A _ => ?_
  ring

lemma dperiod (V : Finset ℕ) (l : ℕ) (g f : ℕ → ℂ) (n : ℕ)
    (low : ∀ i ∈ V,l ≤ i) (per : ∀ t,g (t+q l)=g t) :
    D V (fun t => g t*f t) n = g n*D V f n := by
  have dvd (A : Finset ℕ) (h : A ⊆ V) : q l ∣ w A :=
    dvd_sum (fun i hi => qd (low _ (h hi)))
  have loop : Function.Periodic g (q l) := per
  unfold D
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro A h
  obtain ⟨k,e⟩ := Nat.dvd_sub (dvd V (Subset.refl _)) (dvd A (mem_powerset.mp h))
  have eq : g (n+(w V-w A)) = g n := by
    rw [e,mul_comm]
    simpa using loop.nat_mul k n
  simp only [eq]
  ring

lemma powerStep (j r t : ℕ) :
    ((↑(t+r) : ℂ)^j - (t:ℂ)^j) =
      ∑ u ∈ range j, ((r:ℂ)^(j-u)*j.choose u)*(t:ℂ)^u := by
  rw [Nat.cast_add,add_pow,sum_range_succ]
  simp only [Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,add_sub_cancel_right]
  exact sum_congr rfl fun i _ => by ring

lemma dmon (V : Finset ℕ) (i : ℕ) (hi : i ∉ V) (j n : ℕ) :
    D (insert i V) (fun t => (t:ℂ)^j) n =
      ∑ u ∈ range j, ((q i:ℂ)^(j-u)*j.choose u)*D V (fun t => (t:ℂ)^u) n := by
  rw [dstep V i hi]
  simp_rw [powerStep]
  exact dcomb _ (fun u => (q i:ℂ)^(j-u)*j.choose u) _ _

lemma degree (V : Finset ℕ) :
    (∀ j<V.card,∀ n,D V (fun t => (t:ℂ)^j) n=0) ∧
    ∃ c : ℂ,c ≠ 0 ∧ ∀ n,D V (fun t => (t:ℂ)^V.card) n=c := by
  induction V using Finset.induction_on with
  | empty => exact ⟨by simp,1,by simp,by simp [D]⟩
  | @insert i V hi ih =>
    obtain ⟨h,c,hc,hV⟩ := ih
    rw [card_insert_of_notMem hi]
    constructor
    · intro j hj n
      rw [dmon V i hi]
      apply sum_eq_zero
      intro u hu
      rw [h u (by have := mem_range.mp hu;omega),mul_zero]
    · refine ⟨(q i:ℂ)*(V.card+1:ℂ)*c,?_,?_⟩
      · have := qp i
        exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (qp i).ne') (by exact_mod_cast (Nat.succ_ne_zero V.card))) hc
      · intro n
        rw [dmon V i hi,sum_range_succ]
        have z : ∑ u ∈ range V.card, ((q i:ℂ)^(V.card+1-u)*(V.card+1).choose u)*
            D V (fun t => (t:ℂ)^u) n = 0 := by
          refine sum_eq_zero fun j hj => ?_
          rw [h j (mem_range.mp hj),mul_zero]
        rw [z,hV]
        simp

lemma expansion (k d : ℕ) :
    ∀ (l : ℕ) (f : ℕ → ℂ), l+d=k → (∀ n,D (Icc l k) f n=0) →
      ∃ a : ℕ → ℕ → ℂ,
        (∀ i m, i ≤ d → a i (m+q (k-i))=a i m) ∧
        ∀ m,f m=∑ i ∈ range (d+1),a i m*(m:ℂ)^i := by
  induction d with
  | zero =>
    intro l f e h
    rw [add_zero] at e
    subst l
    refine ⟨fun _ => f,?_,by simp⟩
    intro i m hi
    have u := h m
    rw [Icc_self,show ({k}:Finset ℕ)=insert k ∅ from rfl,dins _ _ (notMem_empty _)] at u
    have ex (n : ℕ) : D ∅ f n = f n := by simp [D,w]
    rw [ex,ex] at u
    rw [show i=0 by omega,Nat.sub_zero]
    exact sub_eq_zero.mp u
  | succ d ih =>
    intro l f e h
    let V := Icc (l+1) k
    have le : l ≤ k := by omega
    have card : V.card=d+1 := by unfold V;rw [Nat.card_Icc];omega
    obtain ⟨c,hc,ce⟩ := (degree V).2
    rw [card] at ce
    let g (n : ℕ) := D V f n / c
    have loop (n : ℕ) : g (n+q l)=g n := by
      have a := h n
      rw [← insert_Icc_add_one_left_eq_Icc le,dins _ _ (by simp)] at a
      unfold g V
      rw [sub_eq_zero.mp a]
    let F (n : ℕ) := f n - g n*(n:ℂ)^(d+1)
    have dz (n : ℕ) : D V F n=0 := by
      unfold F
      rw [dsub,dperiod V l g (fun t => (t:ℂ)^(d+1)) n (fun i hi =>
        Nat.le_of_succ_le (mem_Icc.mp hi).1) loop,ce]
      unfold g
      rw [div_mul_cancel₀ _ hc,sub_self]
    obtain ⟨a,ha,all⟩ := ih (l+1) F (by omega) dz
    let b (i : ℕ) := if i=d+1 then g else a i
    refine ⟨b,?_,?_⟩
    · intro i m hi
      unfold b
      split
      next he => rw [show k-i=l by omega];exact loop m
      next => exact ha i m (by omega)
    · intro m
      rw [sum_range_succ]
      have key : ∑ i ∈ range (d+1), b i m*(m:ℂ)^i=F m := by
        rw [all m]
        refine sum_congr rfl fun i hi => ?_
        unfold b
        rw [ite_eq_right (mem_range.mp hi).ne]
      rw [key,show b (d+1)=g by simp [b]]
      exact (sub_add_cancel _ _).symm

end LingzeMixed
open LingzeMixed


theorem Conjectures.Collatz.CensusMixedPeriods : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun h b m y => ((I (h + m)).filter (fun x => x % (2 ^ h) = b ∧ Tn (h + m) x = y)).card; let U : ℕ → ℕ → Prop := fun k y => 3 ^ k < y ∧ y < 2 * 3 ^ k ∧ y % 3 ≠ 0; let q : ℕ → ℕ := fun j => if j = 0 then 1 else 2 * 3 ^ (j - 1); ∀ h b k y : ℕ, b < 2 ^ h → K h b < k → U k y → (let l := K h b; let d := k - l; let V := Finset.Icc l k; let N := ∑ j ∈ V, q j; let P : ℕ → ℤ := fun n => ∑ A ∈ V.powerset, (let w := ∑ j ∈ A, q j; if w ≤ n then (-1 : ℤ) ^ A.card * (C h b (n - w) y : ℤ) else 0); (∀ n : ℕ, 0 ≤ P n ∧ (N ≤ n → P n = 0)) ∧ (∑ n ∈ Finset.range N, P n) = ((∏ j ∈ Finset.Ico l k, q j : ℕ) : ℤ) ∧ (∃ a : ℕ → ℕ → ℂ, (∀ i m : ℕ, i ≤ d → a i (m + q (k - i)) = a i m) ∧ (∀ m : ℕ, (C h b m y : ℂ) = ∑ i ∈ Finset.range (d + 1), a i m * (m : ℂ) ^ i))))) := by
  intro t0 u0 i0 w0 k0 C g0 q0 h b k y hb hk good l d V width p
  change K h b < k at hk
  have le : l < k := hk
  have e : l+d=k := Nat.add_sub_of_le le.le
  have bl : U h b < 3^l := by
    change U h b < 3^K h b
    simpa using (block h b 1).2 (by simpa using hb)
  have ok := compressed k y (by omega) good d l _ e bl (fun h => False.elim (le.ne h))
  have matchC (m : ℕ) : C h b m y = LingzeTime.N l (U h b) m y :=
    reindex _ _ _ _ _ hb rfl
  have pe : p = back V (H l (U h b) y) := by
    funext n
    unfold p back
    refine sum_congr rfl ?_
    intro A _
    change (if w A ≤ n then (-1:ℤ)^A.card*(C h b (n-w A) y:ℤ) else 0) = _
    rw [matchC,delay,H]
    split <;> simp
  rw [pe]
  refine ⟨ok.1,ok.2,?_⟩
  obtain ⟨a,ha,ea⟩ := expansion k d l _ e (annihilate _ _ _ ok)
  refine ⟨a,ha,fun m => ?_⟩
  simpa only [matchC,H,Int.cast_natCast] using ea m
