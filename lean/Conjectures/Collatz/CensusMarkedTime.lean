import Mathlib
import Conjectures.Collatz.CensusPrefixDelay

open Finset LingzeDelay
namespace LingzeTime

/- Split at the first odd step in the suffix. Over one full period, all
   old branches match, with a uniform translation of each marked time. -/

def cost (n x : ℕ) := ∑ i ∈ W n x, i
def N (l B m y : ℕ) := (P l B m y).card
def M (l B m y : ℕ) := ∑ z ∈ P l B m y, cost m (B+3^l*z)
def period (k : ℕ) := 2*3^(k-1)

lemma costS (n x : ℕ) : cost (n+1) x = cost n x + (if U n x % 2 = 1 then n else 0) := by
  unfold cost
  have ni : n ∉ W n x := by simp [W]
  rw [ws]
  split <;> simp [ni,add_comm]

lemma cost_split (i j x : ℕ) :
    cost (i+j) x = cost i x + cost j (U i x) + i*K j (U i x) := by
  induction j with
  | zero => simp [K,W,cost]
  | succ j ih =>
    rw [← add_assoc,costS,costS j,ks,ih,LingzeDelay.join]
    split <;> ring

lemma timeFirst (r x v : ℕ) (e : 3*x+2^r=2^(r+1)*v) :
    cost (r+1) x = r ∧ U (r+1) x = v ∧ K (r+1) x = 1 := by
  induction r generalizing x with
  | zero =>
    norm_num at e
    have odd : x % 2=1 := by omega
    rw [costS 0,ks 0,us 0,uz]
    simp [cost,W,K,T,odd]
    omega
  | succ r ih =>
    rw [pow_succ' 2 (r+1),mul_assoc,pow_succ' 2 r] at e
    have even : x % 2=0 := by omega
    have h : 3*T x+2^r=2^(r+1)*v := by unfold T;rw [ite_eq_left even,pow_succ' 2 r];omega
    obtain ⟨co,u,k⟩ := ih _ h
    rw [show r+1+1=1+(r+1) by omega,cost_split,LingzeDelay.join]
    have key (n : ℕ) : K (1+n) x = K n (T x) := by
      induction n with
      | zero => simp [even,K,W]
      | succ n hi => rw [← add_assoc,ks,ks n,hi,LingzeDelay.join];rfl
    rw [key,show U 1 x=T x by rfl,u,k,co]
    rw [costS 0]
    simp [cost,W,even]

lemma actual (l B m k y z : ℕ) (bl : B < 3^l) (good : Good k y) (hz : z ∈ P l B m y) :
    l + K m (B+3^l*z) = k := by
  obtain ⟨h,eq⟩ := mem_filter.mp hz
  obtain ⟨lo,hi⟩ := window _ _ _ _ bl h
  let x := B + 3^l*z
  have p := (block m x (3^l)).1 (by rw [mul_comm];exact lo)
  have d := (block m x (2*3^l)).2 (by rw [← mul_assoc,← pow_succ,mul_comm];exact hi)
  have a : 3^(l+K m x) ≤ y := by rw [pow_add,mul_comm,← eq];exact p
  have b : y < 2*3^(l+K m x) := by rw [pow_add,mul_comm (3^l),← eq,mul_left_comm];exact d
  change l+K m x=k
  rcases lt_trichotomy (l+K m x) k with t|t|t
  · have j := Nat.pow_le_pow_right (by decide : 0 < 3) (show l+K m x+1 ≤ k from t)
    rw [pow_succ] at j
    have u := good.1
    omega
  · exact t
  · have j := Nat.pow_le_pow_right (by decide : 0 < 3) (show k+1 ≤ l+K m x from t)
    rw [pow_succ] at j
    have u := good.2.1
    omega

def R (l B r : ℕ) : ℕ :=
  (((3^(l+1)+1)/2)^(r+1)*(2^r+3*B)) % 3^(l+1)

lemma rlt (l B r : ℕ) : R l B r < 3^(l+1) := Nat.mod_lt _ (by positivity)

lemma req (l B r : ℕ) : 2^r+3*B ≡ 2^(r+1)*R l B r [MOD 3^(l+1)] := by
  let u := (3^(l+1)+1)/2
  have odd : 3^(l+1) % 2 = 1 := by
    simpa [Nat.ModEq] using (show 3 ≡ 1 [MOD 2] by decide).pow (l+1)
  have inv : 2*u ≡ 1 [MOD 3^(l+1)] := by
    rw [show 2*u = 1+3^(l+1) by unfold u;omega]
    exact Nat.add_mod_right _ _
  have a := (inv.pow (r+1)).mul_right (2^r+3*B)
  rw [one_pow,one_mul,mul_pow,mul_assoc] at a
  exact a.symm.trans (Nat.ModEq.mul_left _ (Nat.mod_mod _ _).symm)

lemma rpc (l B r Q : ℕ) (t : 2^Q ≡ 1 [MOD 3^(l+1)]) :
    R l B (Q+r) = R l B r := by
  have a := req l B (Q+r)
  have b := req l B r
  rw [add_assoc,pow_add 2 Q (r+1),mul_assoc,pow_add 2 Q r] at a
  have e := ((t.mul_right (2^r)).add_right (3*B)).symm.trans
    (a.trans (t.mul_right _))
  rw [one_mul,one_mul] at e
  have cp : Nat.Coprime (3^(l+1)) (2^(r+1)) := Nat.Coprime.pow _ _ (by decide)
  have z := Nat.ModEq.cancel_left_of_coprime cp (e.symm.trans b)
  unfold Nat.ModEq at z
  rwa [Nat.mod_eq_of_lt (rlt _ _ _),Nat.mod_eq_of_lt (rlt _ _ _)] at z

def remn (m r : ℕ) := m-(r+1)
def parts (l B m y r : ℕ) := P (l+1) (R l B r) (remn m r) y
def link (l B z r u : ℕ) :=
  3*(B+3^l*z)+2^r = 2^(r+1)*(R l B r+3^(l+1)*u)

lemma splitPoint (l B m k y z : ℕ) (bl : B < 3^l) (lt : l < k) (good : Good k y)
    (hz : z ∈ P l B m y) :
    ∃ p : (Σ _ : ℕ, ℕ), p ∈ (range m).sigma (parts l B m y) ∧ link l B z p.1 p.2 := by
  obtain ⟨a,b⟩ := mem_filter.mp hz
  obtain ⟨lo,hi⟩ := window _ _ _ _ bl a
  rcases first m (B+3^l*z) with e | ⟨r,hr,v,hv,done⟩
  · rw [b] at e
    have le : 2*3^l ≤ y := by
      have h := Nat.pow_le_pow_right (by decide : 0<3) (show l+1≤k from lt)
      rw [pow_succ] at h
      exact le_trans (by omega) good.1.le
    have h := Nat.mul_le_mul_left (2^m) le
    rw [show 2^m*(2*3^l)=3^l*2^(m+1) by rw [pow_succ];ring] at h
    omega
  have res : v ≡ R l B r [MOD 3^(l+1)] := by
    apply Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow _ _ (show Nat.Coprime 3 2 by decide))
    rw [← hv]
    exact (congrB l B z r).symm.trans (req l B r)
  have ev : R l B r + 3^(l+1)*(v/3^(l+1)) = v := by
    unfold Nat.ModEq at res
    rw [Nat.mod_eq_of_lt (rlt _ _ _)] at res
    rw [← res,Nat.mod_add_div]
  obtain ⟨low,up⟩ := middle _ _ _ _ _ hr lo hi hv
  refine ⟨⟨r,v/3^(l+1)⟩,mem_sigma.mpr ⟨mem_range.mpr hr,mem_filter.mpr ⟨?_,?_⟩⟩,?_⟩
  · apply mem_Ico.mpr
    unfold remn
    exact ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm];exact low.le),
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm];exact up)⟩
  · simp only [ev,remn]
    exact done.trans b
  · unfold link
    simp only [ev,hv]

lemma unsplit (l B m y r u : ℕ) (bl : B < 3^l) (hr : r < m) (hu : u ∈ parts l B m y r) :
    ∃ z ∈ P l B m y, link l B z r u := by
  obtain ⟨a,b⟩ := mem_filter.mp hu
  let v := R l B r+3^(l+1)*u
  have e : 2^r+3*B ≡ 2^(r+1)*v [MOD 3^(l+1)] := by
    apply (req _ _ _).trans
    exact Nat.ModEq.mul_left _ (by unfold Nat.ModEq v;rw [Nat.add_mul_mod_self_left])
  obtain ⟨lo,hi⟩ := window _ _ _ _ (rlt _ _ _) a
  have pv : 0 < v := lt_of_lt_of_le (by positivity) lo
  obtain ⟨z,hz⟩ := extract l B v (r+1) 0 r (by omega) bl pv e
  have strict : 3^(l+1)*2^(m-(r+1)) < v := by
    apply lt_of_le_of_ne lo
    intro eq
    have h := avoid _ _ _ hz
    exact h (by unfold v;rw [← eq];exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)
  have hg := gapBound l B v 0 (r+1) m r z (by omega) (by omega) (by simpa using hz) bl strict hi
  rw [add_zero] at hg
  refine ⟨z,mem_filter.mpr ⟨mem_Ico.mpr hg,?_⟩,hz⟩
  obtain ⟨_,tr,_⟩ := timeFirst r _ v hz
  rw [show m = r+1+remn m r by unfold remn;omega,LingzeDelay.join,tr]
  exact b

lemma sumFirst (l B m k y : ℕ) (bl : B < 3^l) (lt : l < k) (good : Good k y)
    (F : ℕ → ℕ) (G : ℕ → ℕ → ℕ)
    (respect : ∀ z r u, u ∈ parts l B m y r → r < m → link l B z r u → F z = G r u) :
    ∑ z ∈ P l B m y, F z = ∑ r ∈ range m, ∑ u ∈ parts l B m y r, G r u := by
  classical
  choose p hp rel using (fun z hz => splitPoint l B m k y z bl lt good hz)
  let g : (Σ _ : ℕ, ℕ) → ℕ := fun a => G a.1 a.2
  rw [← show ∑ a ∈ (range m).sigma (parts l B m y), g a =
      ∑ r ∈ range m, ∑ u ∈ parts l B m y r, G r u from sum_sigma _ _ g]
  refine sum_bij p hp ?_ ?_ ?_
  · intro a ha b hb e
    have t := rel a ha
    rw [e] at t
    have v := t.trans (rel b hb).symm
    exact Nat.mul_left_cancel (by positivity : 0 < 3^l) (Nat.add_left_cancel
      (Nat.mul_left_cancel (by decide : 0 < 3) (Nat.add_right_cancel v)))
  · rintro ⟨r,u⟩ h
    obtain ⟨hr,hu⟩ := mem_sigma.mp h
    obtain ⟨z,hz,ln⟩ := unsplit l B m y r u bl (mem_range.mp hr) hu
    refine ⟨z,hz,?_⟩
    have t := rel z hz
    generalize p z hz = w at t ⊢
    obtain ⟨i,v⟩ := w
    have e : i = r := exactTime t ln
    subst i
    have eq := Nat.mul_left_cancel (show 0 < 2^(r+1) by positivity) (t.symm.trans ln)
    have vu : v=u := Nat.mul_left_cancel (show 0 < 3^(l+1) by positivity) (Nat.add_left_cancel eq)
    rw [vu]
  · intro z hz
    obtain ⟨hr,hu⟩ := mem_sigma.mp (hp z hz)
    exact respect _ _ _ hu (mem_range.mp hr) (rel z hz)

def wt (d r : ℕ) := r+(r+1)*d

lemma sumN (l B m k y : ℕ) (bl : B < 3^l) (lt : l < k) (good : Good k y) :
    N l B m y = ∑ r ∈ range m, N (l+1) (R l B r) (remn m r) y := by
  simpa [N,parts] using (sumFirst l B m k y bl lt good (fun _ => 1) (fun _ _ => 1)
    (by intros; rfl))

lemma sumM (l B m k y d : ℕ) (bl : B < 3^l) (hd : k=l+1+d) (good : Good k y) :
    M l B m y = ∑ r ∈ range m, (M (l+1) (R l B r) (remn m r) y +
      wt d r * N (l+1) (R l B r) (remn m r) y) := by
  let f (z : ℕ) := cost m (B+3^l*z)
  let g (r u : ℕ) := cost (remn m r) (R l B r+3^(l+1)*u) + wt d r
  have val : ∀ z r u, u ∈ parts l B m y r → r < m → link l B z r u → f z = g r u := by
    intro z r u hu hr e
    obtain ⟨co,v,_⟩ := timeFirst r _ _ e
    have a := actual _ _ _ _ _ _ (rlt _ _ _) good hu
    have h : K (remn m r) (R l B r+3^(l+1)*u)=d := Nat.add_left_cancel (a.trans hd)
    unfold f g
    conv_lhs => rw [show m=r+1+remn m r by unfold remn;omega,cost_split,co,v,h]
    unfold wt
    omega
  have aux := sumFirst _ _ _ _ _ bl (show l < k by omega) good f g val
  unfold M
  rw [show (∑ z ∈ P l B m y, cost m (B+3^l*z)) = _ from aux]
  refine sum_congr rfl fun r _ => ?_
  unfold g parts N
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm _ (wt d r)]

lemma stepN (l B m k y Q : ℕ) (bl : B < 3^l) (lt : l < k) (good : Good k y)
    (per : 2^Q ≡ 1 [MOD 3^(l+1)]) :
    N l B (m+Q) y = N l B m y +
      ∑ r ∈ range Q, N (l+1) (R l B r) (remn (m+Q) r) y := by
  rw [sumN l B _ k y bl lt good,add_comm m Q,sum_range_add,add_comm (∑ i ∈ range Q, _),
      sumN l B m k y bl lt good]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  rw [rpc l B i Q per,show remn (Q+m) (Q+i)=remn m i by unfold remn; omega]

lemma stepM (l B m k y Q d : ℕ) (bl : B < 3^l) (hd : k=l+1+d) (good : Good k y)
    (per : 2^Q ≡ 1 [MOD 3^(l+1)]) :
    M l B (m+Q) y = M l B m y + (Q*(d+1)*N l B m y +
      ∑ r ∈ range Q, (M (l+1) (R l B r) (remn (m+Q) r) y +
      wt d r * N (l+1) (R l B r) (remn (m+Q) r) y)) := by
  rw [sumM l B _ k y d bl hd good,add_comm m Q,sum_range_add,add_comm (∑ i ∈ range Q, _),
    ← add_assoc,sumM l B m k y d bl hd good,sumN l B m k y bl (by omega) good,mul_sum,← sum_add_distrib]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  rw [rpc l B i Q per,show remn (Q+m) (Q+i)=remn m i by unfold remn; omega]
  unfold wt
  ring

lemma noN (k B m y : ℕ) (bl : B < 3^k) (g : Good k y) :
    N k B m y = if B ≡ 2^m*y [MOD 3^k] then 1 else 0 := by
  have hx (z : ℕ) (hz : z ∈ P k B m y) : B+3^k*z=2^m*y := by
    have h := actual _ _ _ _ _ _ bl g hz
    have e := ifNo m (B+3^k*z) (by omega)
    rwa [(mem_filter.mp hz).2] at e
  unfold N
  split
  next a =>
    let v := 2^m*y
    have hv : B+3^k*(v/3^k) = v := by
      rw [show B = v % 3^k from (Nat.mod_eq_of_lt bl).symm.trans a]
      exact Nat.mod_add_div _ _
    rw [card_eq_one]
    refine ⟨v/3^k,?_⟩
    ext z
    rw [mem_singleton]
    constructor
    · intro h
      exact Nat.mul_left_cancel (show 0 < 3^k by positivity)
        (Nat.add_left_cancel ((hx z h).trans hv.symm))
    · rintro rfl
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,?_⟩
      · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (Nat.mul_le_mul_left _ g.1.le)
      · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        rw [pow_succ,mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left g.2.1 (by positivity)
      · rw [hv]
        exact zeros m y
  next a =>
    rw [card_eq_zero]
    refine eq_empty_of_forall_notMem fun z hz => a ?_
    rw [← hx z hz]
    exact (Nat.add_mul_mod_self_left _ _ _).symm

lemma noM (k B m y : ℕ) (bl : B < 3^k) (g : Good k y) : M k B m y = 0 := by
  apply sum_eq_zero
  intro z hz
  have h := actual _ _ _ _ _ _ bl g hz
  have e : (W m (B+3^k*z)).card = 0 := show K m (B+3^k*z)=0 by omega
  rw [cost,card_eq_zero.mp e,sum_empty]

lemma leadingSingle (l B m y r Q : ℕ) (hr : r<Q) (good : Good (l+1) y)
    (per : 2^Q ≡ 1 [MOD 3^(l+1)]) :
    N (l+1) (R l B r) (remn (m+Q) r) y =
      if 2^r+3*B ≡ 2^m*y [MOD 3^(l+1)] then 1 else 0 := by
  rw [noN _ _ _ _ (rlt _ _ _) good]
  have v : 2^(r+1)*(2^remn (m+Q) r*y) ≡ 2^m*y [MOD 3^(l+1)] := by
    rw [← mul_assoc,← pow_add,show r+1+remn (m+Q) r=m+Q by unfold remn;omega,pow_add 2 m Q]
    simpa using (per.mul_left (2^m)).mul_right y
  have equiv : R l B r ≡ 2^remn (m+Q) r*y [MOD 3^(l+1)] ↔ 2^r+3*B ≡ 2^m*y [MOD 3^(l+1)] := by
    refine ⟨fun h => (req _ _ _).trans ((h.mul_left _).trans v),fun h => ?_⟩
    apply Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow (l+1) (r+1) (show Nat.Coprime 3 2 by decide))
    exact (req _ _ _).symm.trans (h.trans v.symm)
  simp only [equiv]

/-- A sequence in the nonnegative Newton basis, with its leading coefficient specified. -/
def Rep (d a : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ b : ℕ → ℕ, b d=a ∧ ∀ t, f t = ∑ i ∈ range (d+1), b i * Nat.choose t i

lemma rconst (a : ℕ) : Rep 0 a (fun _ => a) := by
  exact ⟨fun _ => a,rfl,by simp⟩

lemma radd {d a b : ℕ} {f g : ℕ → ℕ} (u : Rep d a f) (v : Rep d b g) :
    Rep d (a+b) (fun t => f t+g t) := by
  obtain ⟨p,hp,f⟩ := u
  obtain ⟨q,hq,g⟩ := v
  refine ⟨fun i => p i+q i,by simp [hp,hq],fun t => ?_⟩
  simp only [f,g,add_mul,sum_add_distrib]

lemma rscale {d a : ℕ} {f : ℕ → ℕ} (c : ℕ) (u : Rep d a f) :
    Rep d (c*a) (fun t => c*f t) := by
  obtain ⟨p,hp,e⟩ := u
  refine ⟨fun i => c*p i,by simp [hp],fun t => ?_⟩
  simp only [e,mul_sum,mul_assoc]

lemma rpad {d a : ℕ} {f : ℕ → ℕ} (u : Rep d a f) :
    Rep (d+1) 0 f := by
  obtain ⟨p,_,e⟩ := u
  refine ⟨fun i => if i=d+1 then 0 else p i,by simp,fun t => ?_⟩
  rw [sum_range_succ,e]
  simp only [ite_true,zero_mul,add_zero]
  refine sum_congr rfl ?_
  intro i hi
  rw [ite_eq_right (mem_range.mp hi).ne]

lemma rsum {d a Q : ℕ} {f : ℕ → ℕ → ℕ} (u : ∀ r<Q, Rep d a (f r)) :
    Rep d (Q*a) (fun t => ∑ i ∈ range Q, f i t) := by
  induction Q with
  | zero => exact ⟨fun _ => 0,by simp,by simp⟩
  | succ Q ih =>
    rw [Nat.succ_mul]
    simp only [sum_range_succ]
    exact radd (ih fun i h => u i (by omega)) (u Q (by omega))

lemma rstep {d a : ℕ} {f g : ℕ → ℕ} (u : Rep d a g) (e : ∀ t, f (t+1)=f t+g t) :
    Rep (d+1) a f := by
  obtain ⟨p,hp,hg⟩ := u
  let b : ℕ → ℕ := fun n => Nat.casesOn n (f 0) p
  have b0 : b 0=f 0 := rfl
  have bs (i : ℕ) : b (i+1)=p i := rfl
  refine ⟨b,hp,fun t => ?_⟩
  rw [sum_range_succ']
  induction t with
  | zero => simp [b0]
  | succ t ih =>
    rw [e,ih,hg]
    simp only [bs,Nat.choose_succ_succ,mul_add,sum_add_distrib,Nat.choose_zero_right]
    simp only [Nat.succ_eq_add_one]
    ac_rfl

lemma periodic (l k : ℕ) (lt : l < k) : 2^period k ≡ 1 [MOD 3^(l+1)] :=
  (tick (k-1)).of_dvd (pow_dvd_pow 3 (by omega))

lemma hit (l B s y : ℕ) (good : Good (l+1) y) :
    ∃ i < period (l+1), ∀ r < period (l+1), 2^r+3*B ≡ 2^s*y [MOD 3^(l+1)] ↔ r=i := by
  have yn : ¬3 ∣ y := fun h => good.2.2 (Nat.dvd_iff_mod_eq_zero.mp h)
  have n : ¬3 ∣ 2^s*y := fun h => (Nat.prime_three.dvd_mul.mp h).elim
    (fun a => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow a)) yn
  have u : ((↑(2^s*y : ℕ) : ℤ) - 3*B) % 3 ≠ 0 := by omega
  obtain ⟨i,hi,e⟩ := unitturn _ u l
  have val : 2^i+3*B ≡ 2^s*y [MOD 3^(l+1)] := by
    apply Int.natCast_modEq_iff.mp
    simpa only [sub_add_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using
      (e.add_right (3*(B:ℤ)))
  refine ⟨i,hi,fun r hr => ⟨fun h => ?_,by rintro rfl;exact val⟩⟩
  exact LingzeDelay.unique l r i hr hi (Nat.ModEq.add_right_cancel (Nat.ModEq.refl (3*B)) (h.trans val.symm))

def result (k l B s y d : ℕ) : Prop :=
  Rep (d+1) (period k ^ d) (fun t => N l B (s+t*period k) y) ∧
  Rep (d+2) (Nat.choose (d+2) 2 * period k ^ (d+1))
    (fun t => M l B (s+t*period k) y)

lemma lone (l B s y : ℕ) (bl : B < 3^l) (good : Good (l+1) y) :
    result (l+1) l B s y 0 := by
  let Q := period (l+1)
  have per : 2^Q ≡ 1 [MOD 3^(l+1)] := tick l
  obtain ⟨i,hi,spec⟩ := hit l B s y good
  have delta (t r : ℕ) (hr : r < Q) :
      N (l+1) (R l B r) (remn (s+t*Q+Q) r) y = if r=i then 1 else 0 := by
    have f : 2^(s+t*Q)*y ≡ 2^s*y [MOD 3^(l+1)] := by
      rw [mul_comm t Q,pow_add 2 s,pow_mul]
      simpa using ((per.pow t).mul_left (2^s)).mul_right y
    rw [leadingSingle l B _ y r Q hr good per]
    have h : 2^r + 3*B ≡ 2^(s+t*Q)*y [MOD 3^(l+1)] ↔ r=i := by
      rw [← spec r hr]
      exact ⟨fun a => a.trans f,fun a => a.trans f.symm⟩
    simp only [h]
  have count : Rep 1 1 (fun t => N l B (s+t*Q) y) := by
    apply rstep (rconst 1)
    intro t
    rw [Nat.succ_mul,← add_assoc,stepN l B _ _ _ Q bl (by omega) good per]
    congr 1
    rw [sum_congr rfl (fun r hr => delta t r (mem_range.mp hr))]
    simp [show i<Q from hi]
  unfold result
  refine ⟨by simpa using count,?_⟩
  have u := radd (rscale Q count) (rpad (rconst i))
  have val : Nat.choose (0+2) 2 * period (l+1) ^ (0+1) = Q*1+0 := by simp [Q]
  rw [val]
  apply rstep u
  intro t
  rw [Nat.succ_mul,← add_assoc,stepM l B _ _ _ _ 0 bl (by omega) good per]
  simp only [Nat.zero_add,mul_one]
  congr 1
  congr 1
  calc
    _ = ∑ r ∈ range Q, (if r=i then r else 0) := by
      apply sum_congr rfl
      intro r hr
      rw [noM _ _ _ _ (rlt _ _ _) good,delta t r (mem_range.mp hr)]
      simp [wt]
    _ = i := by simp [show i<Q from hi]

lemma allRows (k y d : ℕ) (g : Good k y) :
    ∀ l B s, B < 3^l → k=l+1+d → result k l B s y d := by
  induction d with
  | zero =>
    intro l B s bl e
    subst k
    exact lone l B s y bl g
  | succ d ih =>
    intro l B s bl e
    let Q := period k
    have per := periodic l k (by omega)
    have shift (t r : ℕ) (hr : r < Q) :
        remn (s+t*Q+Q) r = remn (s+Q) r + t*Q := by unfold remn;omega
    let A (r t : ℕ) := N (l+1) (R l B r) (remn (s+Q) r+t*Q) y
    let F (r t : ℕ) := M (l+1) (R l B r) (remn (s+Q) r+t*Q) y
    have rows (r : ℕ) := ih (l+1) (R l B r) (remn (s+Q) r) (rlt _ _ _) (by omega)
    have c (r : ℕ) : Rep (d+1) (Q^d) (A r) := (rows r).1
    have w (r : ℕ) : Rep (d+2) (Nat.choose (d+2) 2*Q^(d+1)) (F r) := (rows r).2
    have count : Rep (d+2) (Q^(d+1)) (fun t => N l B (s+t*Q) y) := by
      rw [pow_succ']
      apply rstep (rsum (Q:=Q) (f:=A) (fun i _ => c i))
      intro t
      rw [Nat.succ_mul,← add_assoc,stepN l B _ k _ Q bl (by omega) g per]
      congr 1
      refine sum_congr rfl (fun r hr => ?_)
      rw [shift t r (mem_range.mp hr)]
    refine ⟨count,?_⟩
    let H (r t : ℕ) := F r t + wt (d+1) r * A r t
    have a := radd (rscale (Q*(d+2)) count) (rsum (Q:=Q) (f:=H) fun i _ =>
      radd (w i) (rpad (rscale (wt (d+1) i) (c i))))
    have coeff : Nat.choose (d+1+2) 2 * period k ^ (d+1+1) =
        Q*(d+2)*Q^(d+1) + Q*(Nat.choose (d+2) 2*Q^(d+1)+0) := by
      change (d+2+1).choose (1+1) * Q ^ (d+1+1) = _
      rw [Nat.choose_succ_succ,Nat.choose_one_right,pow_succ Q (d+1)]
      ring
    rw [coeff]
    apply rstep a
    intro t
    rw [Nat.succ_mul,← add_assoc,stepM l B _ k y Q (d+1) bl e g per]
    congr 1
    congr 1
    apply sum_congr rfl
    intro r hr
    rw [shift t r (mem_range.mp hr)]

lemma reindexM (h b l m y : ℕ) (hb : b < 2^h) (e : K h b=l) :
    (∑ x ∈ (I (h+m)).filter (fun x => x % 2^h=b ∧ U (h+m) x=y), cost m (U h x)) =
      M l (U h b) m y := by
  symm
  unfold M
  apply Finset.sum_bij (fun z _ => b+2^h*z)
  · intro z hz
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_,?_⟩,?_,?_⟩
    · rw [pow_add]
      exact (Nat.mul_le_mul_left _ lo).trans (Nat.le_add_left _ _)
    · rw [add_assoc,pow_add]
      have le := Nat.mul_le_mul_left (2^h) (Nat.succ_le_of_lt up)
      rw [Nat.mul_succ] at le
      omega
    · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
    · rw [join,shift,e,he]
  · intro z _ w _ eq
    exact Nat.mul_left_cancel (by positivity) (Nat.add_left_cancel eq)
  · intro x hx
    obtain ⟨hin,hm,he⟩ := Finset.mem_filter.mp hx
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hin
    let z := x / 2^h
    have eq : b+2^h*z=x := by rw [← hm];exact Nat.mod_add_div _ _
    rw [pow_add] at lo
    rw [add_assoc,pow_add] at up
    refine ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_,?_⟩,?_⟩,eq⟩
    · by_contra! lt
      have le := Nat.mul_le_mul_left (2^h) (Nat.succ_le_of_lt lt)
      rw [Nat.mul_succ] at le
      omega
    · by_contra! lt
      have le := Nat.mul_le_mul_left (2^h) lt
      omega
    · rw [← eq,join,shift,e] at he
      exact he
  · intro z _
    rw [shift,e]

end LingzeTime



theorem Conjectures.Collatz.CensusMarkedTime : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let U : ℕ → ℕ → Prop := fun k y => 3 ^ k < y ∧ y < 2 * 3 ^ k ∧ y % 3 ≠ 0; let q : ℕ → ℕ := fun j => if j = 0 then 1 else 2 * 3 ^ (j - 1); ∀ h b k y : ℕ, b < 2 ^ h → K h b < k → U k y → ∀ s : ℕ, s < q k → (let d := k - K h b; let M : ℕ → ℕ := fun m => ∑ x ∈ (I (h + m)).filter (fun x => x % (2 ^ h) = b ∧ Tn (h + m) x = y), (∑ i ∈ W m (Tn h x), i); ∃ a : ℕ → ℕ, a (d + 1) = Nat.choose (d + 1) 2 * q k ^ d ∧ ∀ t : ℕ, M (s + t * q k) = ∑ i ∈ Finset.range (d + 2), a i * Nat.choose t i))) := by
  intro t0 u0 i0 w0 k0 good0 q h b k y hb hk good s _hs
  change K h b < k at hk
  have hq : q k = LingzeTime.period k := by
    change (if k = 0 then 1 else 2*3^(k-1)) = _
    rw [ite_eq_right (by omega)]
    rfl
  have bound : U h b < 3^K h b := by
    simpa using (block h b 1).2 (by simpa using hb)
  let d := k - K h b - 1
  have row := (LingzeTime.allRows k y d good (K h b) (U h b) s bound (by unfold d;omega)).2
  have val : k-K h b = d+1 := by unfold d;omega
  change LingzeTime.Rep (k-K h b+1) ((k-K h b+1).choose 2 * q k^(k-K h b))
    (fun t => ∑ x ∈ (I (h+(s+t*q k))).filter (fun x => x % 2^h=b ∧ U (h+(s+t*q k)) x=y),
        LingzeTime.cost (s+t*q k) (U h x))
  rw [hq,val]
  simp_rw [LingzeTime.reindexM h b (K h b) _ _ hb rfl]
  exact row
