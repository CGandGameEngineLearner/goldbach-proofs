import Mathlib
namespace LingzeDelay

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def U (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
def I (n : ℕ) := Finset.Ico (2^n) (2^(n+1))
def W (n x : ℕ) := (Finset.range n).filter fun i => U i x % 2 = 1
def K (n x : ℕ) := (W n x).card

/-- A full turn of the unit residues lifts by a factor of three. -/
lemma turn (l : ℕ) :
    ∃ c : ℤ, (2:ℤ)^(2*3^l) = 1 + 3^(l+1)*(1+3*c) := by
  induction l with
  | zero => exact ⟨0, by norm_num⟩
  | succ l ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨c + 3^l*(1+3*c)^2 + (3^l)^2*(1+3*c)^3, ?_⟩
    rw [show 2*3^(l+1) = 2*3^l*3 from by ring, pow_mul, h, pow_succ (3:ℤ) (l+1),
      pow_succ (3:ℤ) l]
    ring

lemma unitturn (u : ℤ) (hu : u % 3 ≠ 0) (l : ℕ) :
    ∃ i : ℕ, i < 2*3^l ∧ (2:ℤ)^i ≡ u [ZMOD 3^(l+1)] := by
  induction l with
  | zero =>
    by_cases hv : u % 3 = 1
    · refine ⟨0, by decide, ?_⟩
      change (2:ℤ)^0 % (3^1) = u % (3^1)
      norm_num [hv]
    · refine ⟨1, by decide, ?_⟩
      change (2:ℤ)^1 % (3^1) = u % (3^1)
      norm_num
      omega
  | succ l ih =>
    obtain ⟨i, hi, e⟩ := ih
    obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp e
    obtain ⟨c,hc⟩ := turn l
    let a := 1+3*c
    let M := (3:ℤ)^(l+1)
    let v := (2:ℤ)^i
    change u - v = M * d at hd
    change (2:ℤ)^(2*3^l) = 1 + M * a at hc
    have hv : v % 3 ≠ 0 := by
      have dv : 3 ∣ u - v := ⟨3^l*d, by rw [hd]; unfold M;ring⟩
      omega
    have cases' : 3 ∣ d ∨ 3 ∣ d-v ∨ 3 ∣ d-2*v := by
      have dd : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      have vv : v % 3 = 1 ∨ v % 3 = 2 := by omega
      simp only [Int.dvd_iff_emod_eq_zero]
      rw [Int.sub_emod d v 3, Int.sub_emod d (2*v) 3, Int.mul_emod 2 v 3]
      rcases dd with h|h|h <;> rcases vv with g|g <;> norm_num [h,g]
    rw [pow_succ (3:ℕ) l, ← mul_assoc, pow_succ (3:ℤ) (l+1)]
    rcases cases' with h | h | h
    · obtain ⟨w,hw⟩ := h
      exact ⟨i,by omega,Int.modEq_iff_dvd.mpr ⟨w, by rw [show (2:ℤ)^i = v from rfl,hd,hw];ring⟩⟩
    · obtain ⟨w,hw⟩ := h
      refine ⟨i + 2*3^l,by omega,Int.modEq_iff_dvd.mpr ⟨w - v*c,?_⟩⟩
      rw [pow_add,hc]
      change u - v * (1+M*a) = M*3*_
      unfold a
      linear_combination hd + M * hw
    · obtain ⟨w,hw⟩ := h
      refine ⟨i + 2*3^l*2,by omega,Int.modEq_iff_dvd.mpr
        ⟨w - 2*v*c - v*3^l*a^2,?_⟩⟩
      rw [pow_add, pow_mul (2:ℤ) (2*3^l) 2,hc]
      change u - v * (1+M*a)^2 = M*3*_
      unfold a
      have hM : M = 3^l*3 := pow_succ _ _
      rw [hM] at hd ⊢
      linear_combination hd + 3^l*3 * hw

@[simp] lemma uz (x : ℕ) : U 0 x = x := rfl
lemma us (i x : ℕ) : U (i+1) x = T (U i x) := rfl
lemma join (i j x : ℕ) : U (i+j) x = U j (U i x) := by
  induction j with
  | zero => rfl
  | succ j h => rw [← Nat.add_assoc,us,us j,h]

lemma ws (i x : ℕ) : W (i+1) x =
    if U i x % 2 = 1 then insert i (W i x) else W i x := by
  unfold W
  rw [Finset.range_add_one,Finset.filter_insert]
lemma ks (i x : ℕ) : K (i+1) x = if U i x % 2 = 1 then K i x + 1 else K i x := by
  have h : i ∉ W i x := by simp [W]
  unfold K
  rw [ws]
  split <;> simp only [Finset.card_insert_of_notMem h]

lemma tp (x z : ℕ) : T (x+2*z) = T x + (if x % 2=1 then 3*z else z) := by
  unfold T
  split_ifs <;> omega

lemma shift (i x q : ℕ) : U i (x + 2^i*q) = U i x + 3^(K i x)*q := by
  induction i generalizing q with
  | zero => simp [K,W]
  | succ i ih =>
    rw [us,us i x,ks,pow_succ 2, mul_assoc,ih,mul_left_comm (3^K i x) 2 q,tp]
    split <;> ring

/-- Lower and upper bounds for a dyadic block, with its actual odd count. -/
lemma block (i x v : ℕ) :
    (2^i*v ≤ x → 3^K i x*v ≤ U i x) ∧ (x < 2^i*v → U i x < 3^K i x*v) := by
  induction i generalizing v with
  | zero => simp [K,W]
  | succ i ih =>
    rw [us,ks,pow_succ 2,mul_assoc]
    obtain ⟨lo,hi⟩ := ih (2*v)
    rw [show 3^K i x * (2*v) = 2 * (3^K i x * v) by ring] at lo hi
    by_cases parity : U i x % 2 = 1
    · rw [ite_eq_left parity, pow_succ 3, show 3^K i x * 3 * v = 3 * (3^K i x * v) by ring]
      unfold T
      rw [ite_eq_right (by omega)]
      constructor <;> intro h
      · specialize lo h; omega
      · specialize hi h; omega
    · rw [ite_eq_right parity]
      unfold T
      rw [ite_eq_left (by omega)]
      constructor <;> intro h
      · specialize lo h; omega
      · specialize hi h; omega

lemma zeros (j a : ℕ) : U j (2^j * a) = a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' 2 j,mul_assoc, Nat.add_comm j 1,join]
    change U j (T (2*(2^j*a))) = a
    have aux (n : ℕ) : T (2*n) = n := by unfold T; simp
    rw [aux,ih]

lemma oneOdd (i j s a : ℕ) (e : 3*s + 2^i = 2^(i+1+j)*a) :
    U (i+1+j) s = a := by
  induction i generalizing s with
  | zero =>
    rw [pow_zero,zero_add,pow_add,pow_one,mul_assoc] at e
    have ts : T s = 2^j*a := by unfold T; split <;> omega
    rw [zero_add,join,us,uz,ts,zeros]
  | succ i ih =>
    rw [show i+1+1+j = 1+(i+1+j) by omega,pow_add 2 1 (i+1+j),pow_one,mul_assoc,pow_succ' 2 i] at e
    have se : s % 2 = 0 := by omega
    rw [show i+1+1+j=1+(i+1+j) by omega, join,us,uz]
    apply ih
    unfold T
    rw [ite_eq_left se]
    omega

lemma gapBound (l c a k t n i q : ℕ) (ht : t ≤ n) (hi : i < k+t)
    (e : 3*(c + 3^l*q) + 2^i = 2^(k+t)*a)
    (hc : c < 3^l)
    (lo : 3^(l+1)*2^(n-t) < a)
    (up : a < 3^(l+1)*2^(n-t+1)) :
    2^(n+k) ≤ q ∧ q < 2^(n+k+1) := by
  have eq : 3*c + 3^(l+1)*q + 2^i = 2^(k+t)*a := by
    rw [pow_succ' 3, mul_assoc,← mul_add,e]
  have lower := Nat.mul_le_mul_left (2^(k+t)) (Nat.succ_le_of_lt lo)
  have upper := Nat.mul_lt_mul_of_pos_left up (by positivity : 0 < 2^(k+t))
  rw [Nat.mul_succ, mul_left_comm,← pow_add,show k+t+(n-t)=n+k by omega] at lower
  rw [mul_left_comm,← pow_add,show k+t+(n-t+1)=n+k+1 by omega] at upper
  have ep := Nat.pow_lt_pow_right (by decide : 1 < 2) (show i < k+t by omega)
  constructor
  · by_contra! h
    have h' := Nat.mul_le_mul_left (3^(l+1)) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at h'
    have mc : 3*c < 3^(l+1) := by rw [pow_succ' 3]; omega
    omega
  · by_contra! h
    have h' := Nat.mul_le_mul_left (3^(l+1)) h
    rw [← eq] at upper
    exact (not_lt_of_ge (h'.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))) upper


def P (l B m y : ℕ) := (I m).filter fun z => U m (B+3^l*z)=y
def Good (k y : ℕ) := 3^k < y ∧ y < 2*3^k ∧ y % 3 ≠ 0
def pos (l B C D r a : ℕ) : Prop :=
  2^a+3*C ≡ 2^D*(2^r+3*B) [MOD 3^(l+1)]

lemma first (m s : ℕ) :
    s = 2^m * U m s ∨ ∃ r < m, ∃ v, 3*s+2^r=2^(r+1)*v ∧ U (m-(r+1)) v = U m s := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [show U (m+1) s = U m (T s) by rw [Nat.add_comm,join,us,uz]]
    by_cases e : s % 2 = 0
    · have eq : s=2*T s := by unfold T;rw [ite_eq_left e];omega
      rcases ih (T s) with h|⟨r,hr,v,h,g⟩
      · left
        rw [pow_succ' 2,mul_assoc,← h,← eq]
      · right
        refine ⟨r+1,by omega,v,?_,?_⟩
        · rw [pow_succ' 2 (r+1),pow_succ' 2 r,mul_assoc 2 (2*2^r)]
          rw [pow_succ' 2 r] at h
          omega
        · rwa [show m+1-(r+1+1)=m-(r+1) by omega]
    · right
      refine ⟨0,by omega,T s,by unfold T;norm_num;split <;> omega,by simp⟩

lemma window (l B m z : ℕ) (hB : B < 3^l) (hz : z ∈ I m) :
    3^l*2^m ≤ B+3^l*z ∧ B+3^l*z < 3^l*2^(m+1) := by
  obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hz
  have h := Nat.mul_le_mul_left (3^l) (Nat.succ_le_of_lt up)
  rw [Nat.mul_succ] at h
  exact ⟨(Nat.mul_le_mul_left _ lo).trans (Nat.le_add_left _ _),by omega⟩

lemma avoid (s r v : ℕ) (e : 3*s+2^r=2^(r+1)*v) : ¬3 ∣ v := by
  intro h
  have f := dvd_mul_of_dvd_right h (2^(r+1))
  have g : 3 ∣ 2^r := by omega
  exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow g)

lemma middle (l m s r v : ℕ) (hr : r < m)
    (lo : 3^l*2^m ≤ s) (up : s < 3^l*2^(m+1)) (e : 3*s+2^r=2^(r+1)*v) :
    3^(l+1)*2^(m-(r+1)) < v ∧ v < 3^(l+1)*2^(m-(r+1)+1) := by
  have left := Nat.mul_le_mul_left 3 lo
  have right := Nat.mul_le_mul_left 3 (Nat.succ_le_of_lt up)
  have p : 0 < 2^r := by positivity
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=2^(r+1))
    rw [mul_left_comm,← pow_add,Nat.add_sub_of_le hr,pow_succ' 3,← e]
    linarith
  · by_contra! h
    have lt := lt_of_le_of_ne h (by
      intro eq
      apply avoid _ _ _ e
      rw [← eq,pow_succ' 3,mul_assoc]
      exact dvd_mul_right _ _)
    have hh := Nat.mul_le_mul_left (2^(r+1)) (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ,mul_left_comm,← pow_add,show r+1+(m-(r+1)+1)=m+1 by omega,
      pow_succ' 3,← e,pow_succ 2 r] at hh
    linarith

lemma tick (l : ℕ) : 2^(2*3^l) ≡ 1 [MOD 3^(l+1)] := by
  obtain ⟨c,h⟩ := turn l
  apply Int.natCast_modEq_iff.mp
  push_cast
  exact Int.modEq_iff_dvd.mpr ⟨-(1+3*c),by rw [h]; ring⟩

lemma reduce (l r : ℕ) : 2^r ≡ 2^(r % (2*3^l)) [MOD 3^(l+1)] := by
  let t := 2*3^l
  have eq := ((tick l).pow (r/t)).mul_left (2^(r % t))
  change 2^(r % t)*(2^t)^(r/t) ≡ _ [MOD _] at eq
  rw [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] at eq
  exact eq

lemma unique (l i j : ℕ) (hi : i < 2*3^l) (hj : j < 2*3^l)
    (h : 2^i ≡ 2^j [MOD 3^(l+1)]) : i=j := by
  let S := Finset.range (2*3^l)
  let f (a : ℕ) := 2^a % 3^(l+1)
  let z (a : ℕ) := 3*(a/2)+a % 2+1
  have inj : Set.InjOn z S := by
    intro a ha b hb e
    unfold z at e
    omega
  have sub : S.image z ⊆ S.image f := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    have lt := Finset.mem_range.mp ha
    have hz : z a < 3^(l+1) := by unfold z;rw [pow_succ 3]; omega
    have ne : (↑(z a):ℤ) % 3 ≠ 0 := by unfold z; omega
    obtain ⟨u,hu,he⟩ := unitturn _ ne l
    have e : 2^u ≡ z a [MOD 3^(l+1)] := by
      apply Int.natCast_modEq_iff.mp
      push_cast
      exact he
    exact Finset.mem_image.mpr ⟨u,Finset.mem_range.mpr hu,
      (show f u = z a % 3^(l+1) from e).trans (Nat.mod_eq_of_lt hz)⟩
  have cnt := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj] at cnt
  have fi : Set.InjOn f S := Finset.card_image_iff.mp (le_antisymm Finset.card_image_le cnt)
  exact fi (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) h

def Chosen (l B C D r a : ℕ) :=
  pos l B C D r a ∧ a ≤ r+D ∧ a / (2*3^l) = r / (2*3^l)
def Ready (l B C D : ℕ) :=
  ∀ r < 2*3^l, ∃ a < 2*3^l, a ≤ r+D ∧ pos l B C D r a

lemma tile (l B C D r : ℕ) (hr : Ready l B C D) : ∃ a, Chosen l B C D r a := by
  let t := 2*3^l
  have hp : 0 < t := by unfold t;positivity
  obtain ⟨a,ha,le,h⟩ := hr (r % t) (Nat.mod_lt _ hp)
  refine ⟨a+t*(r/t),?_,?_,?_⟩
  · have u := reduce l (a+t*(r/t))
    change 2^(a+t*(r/t)) ≡ 2^((a+t*(r/t)) % t) [MOD _] at u
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha] at u
    exact ((u.add_right (3*C)).trans h).trans (((reduce l r).symm.add_right (3*B)).mul_left (2^D))
  · have := Nat.mod_add_div r t
    omega
  · change (a+t*(r/t))/t=r/t
    rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt ha,zero_add]

lemma recover {l B C D r a r' : ℕ} (h : Chosen l B C D r a) (g : Chosen l B C D r' a) : r=r' := by
  let t := 2*3^l
  have ht : 0 < t := by unfold t;positivity
  have eq : 2^D*(2^r+3*B) ≡ 2^D*(2^r'+3*B) [MOD 3^(l+1)] := (show
    2^a+3*C ≡ 2^D*(2^r+3*B) [MOD _] from h.1).symm.trans g.1
  have cop := Nat.Coprime.pow (l+1) D (show (3:ℕ).Coprime 2 by decide)
  have e := Nat.ModEq.add_right_cancel (Nat.ModEq.refl (3*B)) (Nat.ModEq.cancel_left_of_coprime cop eq)
  have em := unique l _ _ (Nat.mod_lt r ht) (Nat.mod_lt r' ht)
    (((reduce l r).symm.trans e).trans (reduce l r'))
  have dm : r/t=r'/t := h.2.2.symm.trans g.2.2
  exact (Nat.mod_add_div r t).symm.trans (by rw [em,dm,Nat.mod_add_div])

lemma exactTime {s r v i w : ℕ} (h : 3*s+2^r=2^(r+1)*v)
    (f : 3*s+2^i=2^(i+1)*w) : r=i := by
  have smaller (a b y z : ℕ) (lt : a < b) (e : 3*s+2^a=2^(a+1)*y)
      (e' : 3*s+2^b=2^(b+1)*z) : False := by
    have dv : 2^(a+1) ∣ 3*s := (Nat.dvd_add_iff_left (pow_dvd_pow 2 lt)).mpr
      (e'.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) z)
    have dd : 2^(a+1) ∣ 2^a := (Nat.dvd_add_iff_right dv).mpr (e.symm ▸ dvd_mul_right _ _)
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self a)).not_ge
      (Nat.le_of_dvd (by positivity) dd)
  exact le_antisymm (le_of_not_gt (fun lt => smaller _ _ _ _ lt f h))
    (le_of_not_gt (fun lt => smaller _ _ _ _ lt h f))

lemma congrB (l B z r : ℕ) : (2^r+3*B) ≡ 3*(B+3^l*z)+2^r [MOD 3^(l+1)] := by
  have e : 3*(B+3^l*z)+2^r = (2^r+3*B)+3^(l+1)*z := by ring
  rw [e]
  exact (Nat.add_mul_mod_self_left _ _ _).symm

lemma extract (l c a k t i : ℕ) (hi : i < k+t) (hc : c < 3^l) (pos : 0 < a)
    (hm : 2^i+3*c ≡ 2^(k+t)*a [MOD 3^(l+1)]) :
    ∃ q, 3*(c+3^l*q)+2^i=2^(k+t)*a := by
  let D := 2^(k+t)*a
  have ule : 2^i ≤ D :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ k+t by omega)).trans
      (Nat.le_mul_of_pos_right _ pos)
  have m : 3*c ≡ D - 2^i [MOD 3^(l+1)] := by
    simpa using (Nat.ModEq.sub_right (Nat.le_add_right (2^i) (3*c)) ule hm)
  have he : (D-2^i) % 3^(l+1) = 3*c := by
    exact (show (D-2^i) % 3^(l+1) = (3*c) % 3^(l+1) from m.symm).trans
      (Nat.mod_eq_of_lt (by rw [pow_succ' 3];omega))
  let q := (D-2^i) / 3^(l+1)
  have hg : 3*c + (3*3^l)*q = D-2^i := by
    unfold q
    conv_lhs => lhs; rw [← he]
    rw [← pow_succ' 3, Nat.mod_add_div]
  refine ⟨q,?_⟩
  change _ = D
  rw [mul_add,← mul_assoc,hg,Nat.sub_add_cancel ule]

lemma move (l B C D m y z : ℕ) (hb : B < 3^l) (hc : C < 3^l)
    (h : Ready l B C D) (hy : 2*3^l ≤ y) (hz : z ∈ P l B m y) :
    ∃ w ∈ P l C (m+D) y, ∃ r a v, Chosen l B C D r a ∧
      3*(B+3^l*z)+2^r=2^(r+1)*v ∧ 3*(C+3^l*w)+2^a=2^(D+(r+1))*v := by
  obtain ⟨hi,e⟩ := Finset.mem_filter.mp hz
  obtain ⟨lo,up⟩ := window _ _ _ _ hb hi
  rcases first m (B+3^l*z) with f|⟨r,hr,v,eq,back⟩
  · rw [e] at f
    have u := Nat.mul_le_mul_left (2^m) hy
    rw [pow_succ] at up
    nlinarith only [f,u,up]
  obtain ⟨vl,vu⟩ := middle _ _ _ _ _ hr lo up eq
  obtain ⟨a,ha⟩ := tile _ _ _ _ r h
  have bound : a < D+(r+1) := by have := ha.2.1;omega
  have me : 2^a+3*C ≡ 2^(D+(r+1))*v [MOD 3^(l+1)] := by
    rw [pow_add 2 D (r+1),mul_assoc,← eq]
    exact Nat.ModEq.trans ha.1 ((congrB _ _ z _).mul_left _)
  obtain ⟨w,hw⟩ := extract _ _ _ _ _ _ bound hc ((Nat.zero_le _).trans_lt vl) me
  have value : U (D+(r+1)) (C+3^l*w)=v := by
    let j := D+(r+1)-(a+1)
    have t : D+(r+1) = a+1+j := by unfold j; omega
    rw [t] at hw ⊢
    exact oneOdd _ _ _ _ hw
  have limits := gapBound l C v D (r+1) m a w hr bound hw hc vl vu
  refine ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr limits,?_⟩,r,a,v,ha,eq,hw⟩
  rw [show m+D=D+(r+1)+(m-(r+1)) by omega,join,value,back,e]

lemma increase (l B C D m y : ℕ) (hb : B < 3^l) (hc : C < 3^l)
    (h : Ready l B C D) (hy : 2*3^l ≤ y) :
    (P l B m y).card ≤ (P l C (m+D) y).card := by
  have aux (z : ℕ) (hz : z ∈ P l B m y) : ∃ w r a v, w ∈ P l C (m+D) y ∧ Chosen l B C D r a ∧
      3*(B+3^l*z)+2^r=2^(r+1)*v ∧ 3*(C+3^l*w)+2^a=2^(D+(r+1))*v := by
    obtain ⟨w,hw,r,a,v,b⟩ := move l B C D m y z hb hc h hy hz
    exact ⟨w,r,a,v,hw,b⟩
  choose! w r a v hw cond f g using aux
  apply Finset.card_le_card_of_injOn w (fun z hz => hw z hz)
  intro z hz z' hz' eq
  have f₁ := g z hz
  rw [eq] at f₁
  have e : a z = a z' := by
    apply exactTime (s:=C+3^l*w z') (v:=2^(D+(r z+1)-(a z+1))*v z)
      (w:=2^(D+(r z'+1)-(a z'+1))*v z')
    · rw [f₁,← mul_assoc (2^(a z+1)) (2^_) _,← pow_add,Nat.add_sub_of_le (by have := (cond z hz).2.1;omega)]
    · rw [g z' hz',← mul_assoc (2^(a z'+1)) (2^_) _,← pow_add,Nat.add_sub_of_le (by have := (cond z' hz').2.1;omega)]
  have h₁ := cond z hz
  rw [e] at h₁ f₁
  have re := recover h₁ (cond z' hz')
  rw [re] at f₁
  have ve : v z = v z' := Nat.mul_left_cancel (by positivity) (f₁.symm.trans (g z' hz'))
  have f₂ := f z hz
  rw [re,ve] at f₂
  have q : 3*(B+3^l*z)+2^r z' = 3*(B+3^l*z')+2^r z' := f₂.trans (f z' hz').symm
  exact Nat.mul_left_cancel (by positivity : 0<3^l) (by omega)

lemma ifNo (m x : ℕ) (h : K m x = 0) : x=2^m*U m x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ks] at h
    split at h
    · omega
    · rename_i odd
      have g : 2 * T (U m x) = U m x := by unfold T;split <;>omega
      rw [us,pow_succ,mul_assoc,g,← ih h]

lemma onlyOdd (l m s y : ℕ) (lo : 3^l*2^m ≤ s) (up : s < 3^l*2^(m+1))
    (good : Good (l+1) y) (h : U m s=y) : ∃ r < m, 3*s+2^r=2^m*y := by
  obtain ⟨yl,yu,yn⟩ := good
  rw [pow_succ 3] at yl
  rcases first m s with e|⟨r,hr,v,he,hv⟩
  · rw [h] at e
    rw [pow_succ 2] at up
    have lt := Nat.mul_lt_mul_of_pos_left yl (by positivity : 0 < 2^m)
    nlinarith only [lt,e,up,Nat.zero_le (3^l*2^m)]
  have vl := (middle _ _ _ _ _ hr lo up he).1
  let t := m-(r+1)
  have fin : U t v=y := hv.trans h
  have z : K t v = 0 := by
    have below := (block t v (3^(l+1))).1 (by rw [mul_comm];exact vl.le)
    rw [fin] at below
    by_contra! ne
    have three : 3 ≤ 3^(K t v) := Nat.le_pow (Nat.pos_of_ne_zero ne)
    have p : 0 < 3^(l+1) := by positivity
    linarith only [below,yu,p,Nat.mul_le_mul_right (3^(l+1)) three]
  have mul := ifNo t v z
  rw [fin] at mul
  exact ⟨r,hr,by rw [he,mul,← mul_assoc,← pow_add,Nat.add_sub_of_le hr]⟩

lemma trial (l B r : ℕ) (hb : B < 3^l) :
    ∃ z y, z ∈ P l B (r+1) y ∧ Good (l+1) y ∧
      3*(B+3^l*z)+2^r=2^(r+1)*y := by
  obtain ⟨t,ht,he⟩ := Nat.chineseRemainder
    (Nat.Coprime.pow l (r+1) (show (3:ℕ).Coprime 2 by decide)) B (2^r)
  let M := 2^(r+1)
  let z := t / 3^l % M + M
  have pm : 0 < M := by unfold M;positivity
  have lo : z ∈ I (r+1) := by
    apply Finset.mem_Ico.mpr
    rw [pow_succ 2 (r+1)]
    have lt := Nat.mod_lt (t/3^l) pm
    change M ≤ z ∧ z < M*2
    unfold z
    omega
  have eq : B+3^l*(t/3^l)=t := by
    have em : t % 3^l = B := (show t % 3^l = B % 3^l from ht).trans (Nat.mod_eq_of_lt hb)
    conv_lhs => lhs; rw [← em]
    exact Nat.mod_add_div _ _
  have zm : z ≡ t/3^l [MOD M] := by
    change (t/3^l % M + M) % M = t/3^l % M
    rw [Nat.add_mod_right,Nat.mod_mod]
  have congr := ((zm.mul_left (3^l)).add_left B)
  rw [eq] at congr
  have rem : (B+3^l*z) % M = 2^r :=
    (show (B+3^l*z) % M = 2^r % M from congr.trans he).trans
      (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self r)))
  let v := (B+3^l*z)/M
  have f : 2^r+2^(r+1)*v=B+3^l*z := by
    conv_lhs => lhs;rw [← rem]
    exact Nat.mod_add_div _ _
  let y := 2+3*v
  have e : 3*(B+3^l*z)+2^r = 2^(r+1)*y := by
    unfold y
    rw [← f,pow_succ 2 r]
    ring
  have u := window _ _ _ _ hb lo
  have mid := middle _ _ _ _ _ (Nat.lt_succ_self r) u.1 u.2 e
  simp only [Nat.sub_self,pow_zero,mul_one,zero_add,pow_one] at mid
  have out : U (r+1) (B+3^l*z) = y := oneOdd r 0 _ _ e
  exact ⟨z,y,Finset.mem_filter.mpr ⟨lo,out⟩,⟨mid.1,by omega,by unfold y;omega⟩,e⟩

lemma criterion (l B C D : ℕ) (hb : B < 3^l) (hc : C < 3^l) :
    (∀ m k y, l < k → Good k y → (P l B m y).card ≤ (P l C (m+D) y).card) ↔ Ready l B C D := by
  constructor
  · intro h r _
    obtain ⟨z,y,hz,hy,eq⟩ := trial l B r hb
    have cnt := h (r+1) (l+1) y (by omega) hy
    obtain ⟨w,hw⟩ := Finset.card_pos.mp ((Finset.card_pos.mpr ⟨z,hz⟩).trans_le cnt)
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hw
    obtain ⟨lo,up⟩ := window _ _ _ _ hc hi
    obtain ⟨i,lt,ie⟩ := onlyOdd l _ _ y lo up hy he
    have me : pos l B C D r i := by
      have e := congrB l C w i
      have f := congrB l B z r
      rw [ie,show r+1+D=D+(r+1) by omega,pow_add 2 D,mul_assoc] at e
      rw [eq] at f
      exact e.trans (f.symm.mul_left _)
    have b := Nat.mod_le i (2*3^l)
    refine ⟨_,Nat.mod_lt i (by positivity : 0 < 2*3^l),by omega,?_⟩
    exact ((reduce l i).symm.add_right (3*C)).trans me
  · intro h m k y hk hy
    have p := Nat.pow_le_pow_right (by decide : 0<3) (show l+1 ≤ k from hk)
    rw [pow_succ 3 l] at p
    apply increase _ _ _ _ _ _ hb hc h
    exact le_trans (by have := Nat.zero_le (3^l);omega : 2*3^l ≤ 3^k) hy.1.le

def cnt (h b m y : ℕ) :=
  ((I (h+m)).filter (fun x => x % (2^h)=b ∧ U (h+m) x = y)).card

lemma reindex (h b l m y : ℕ) (hb : b < 2^h) (e : K h b=l) :
    cnt h b m y = (P l (U h b) m y).card := by
  symm
  apply Finset.card_bij (fun z _ => b+2^h*z)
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

lemma solve (h b j c D : ℕ) (hb : b < 2^h) (hc : c < 2^j) (e : K h b=K j c) :
    (∀ m k y, K h b < k → Good k y → cnt h b m y ≤ cnt j c (m+D) y) ↔
    Ready (K h b) (U h b) (U j c) D := by
  have bl : U h b < 3^K h b := by simpa using (block h b 1).2 (by simpa using hb)
  have cl : U j c < 3^K h b := by rw [e];simpa using (block j c 1).2 (by simpa using hc)
  simp_rw [reindex h b (K h b) _ _ hb rfl,reindex j c (K h b) _ _ hc e.symm]
  exact criterion _ _ _ _ bl cl

end LingzeDelay

theorem Conjectures.Collatz.CensusPrefixDelay : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun h b m y => ((I (h + m)).filter (fun x => x % (2 ^ h) = b ∧ Tn (h + m) x = y)).card; let U : ℕ → ℕ → Prop := fun k y => 3 ^ k < y ∧ y < 2 * 3 ^ k ∧ y % 3 ≠ 0; ∀ h b j c D : ℕ, b < 2 ^ h → c < 2 ^ j → K h b = K j c → (let l := K h b; let q := 2 * 3 ^ l; ((∀ m k y : ℕ, l < k → U k y → C h b m y ≤ C j c (m + D) y) ↔ (∀ r : ℕ, r < q → ∃ a : ℕ, a < q ∧ a ≤ r + D ∧ Nat.ModEq (3 ^ (l + 1)) (2 ^ a + 3 * Tn j c) (2 ^ D * (2 ^ r + 3 * Tn h b))))))) := by
  intro T' U' I' W' K' C' Good' h b j c D hb hc eq
  exact LingzeDelay.solve h b j c D hb hc eq
