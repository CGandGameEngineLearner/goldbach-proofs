import Mathlib
namespace LingzeCensus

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

lemma locate (n x l : ℕ) (h : l < K n x) :
    ∃ i < n, K i x = l ∧ U i x % 2 = 1 := by
  induction n with
  | zero => simp [K,W] at h
  | succ n ih =>
    by_cases early : l < K n x
    · obtain ⟨i,h1,h2,h3⟩ := ih early
      exact ⟨i, by omega, h2, h3⟩
    rw [ks] at h
    split at h
    · exact ⟨n, by omega,by omega,by assumption⟩
    · omega

lemma invert (x y i : ℕ) (e : U i x = U i y)
    (same : ∀ j < i, U j x % 2 = 1 ↔ U j y % 2 = 1) : x=y := by
  induction i with
  | zero => exact e
  | succ i ih =>
    apply ih _ (fun j h => same j (by omega))
    have := same i (by omega)
    rw [us,us] at e
    unfold T at e
    split_ifs at e <;> omega

lemma reconnect (x y i j : ℕ) (hi : U i x % 2 = 1) (hj : U j y % 2 = 1)
    (e : W (i+1) x = W (j+1) y) (f : i=j → U (i+1) x = U (j+1) y) : x=y := by
  have mi : i ∈ W (i+1) x := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hi⟩
  have mj : j ∈ W (j+1) y := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hj⟩
  rw [e] at mi
  rw [← e] at mj
  have a := Finset.mem_range.mp (Finset.mem_filter.mp mi).1
  have b := Finset.mem_range.mp (Finset.mem_filter.mp mj).1
  have ij : i=j := by omega
  subst j
  apply invert _ _ _ (f rfl)
  intro k hk
  have z : k ∈ W (i+1) x ↔ k ∈ W (i+1) y := by rw [e]
  simpa only [W,Finset.mem_filter,Finset.mem_range,hk,true_and] using z

lemma sizes (n x i l : ℕ) (hin : x ∈ I n) (hin' : i < n)
    (hl : K i x = l) (hi : U i x % 2 = 1) :
    ¬ 3 ∣ U (i+1) x ∧
    3^(l+1)*2^(n-(i+1)) < U (i+1) x ∧
    U (i+1) x < 3^(l+1)*2^(n-(i+1)+1) := by
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hin
  have hu : ¬ 3 ∣ U (i+1) x := by
    rw [us]
    unfold T
    rw [ite_eq_right (by omega)]
    omega
  have ke : K (i+1) x = l+1 := by rw [ks,hl,ite_eq_left hi]
  have lo := (block (i+1) x (2^(n-(i+1)))).1 (by rw [← pow_add,show i+1+(n-(i+1))=n by omega]; exact h1)
  have up := (block (i+1) x (2^(n-(i+1)+1))).2
    (by rw [← pow_add,show i+1+(n-(i+1)+1)=n+1 by omega]; exact h2)
  rw [ke] at up lo
  refine ⟨hu,lt_of_le_of_ne lo ?_,up⟩
  intro e
  apply hu
  rw [← e,pow_succ' 3,mul_assoc]
  exact dvd_mul_right _ _

/-- Find the position of the single odd step and solve for the higher binary digits. -/
lemma adjust (l c a k t : ℕ) (hk : k = 2*3^l) (hc : c < 3^l) (ha : ¬ 3 ∣ a)
    (pos : 0 < a) :
    ∃ i q : ℕ, i < k ∧ 3*(c+3^l*q) + 2^i = 2^(k+t)*a := by
  let D := 2^(k+t)*a
  have hd : ¬ 3 ∣ D := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with u|u
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow u)
    · exact ha u
  have hv : ((D:ℤ)-3*c) % 3 ≠ 0 := by omega
  obtain ⟨i,hi,hw⟩ := unitturn _ hv l
  rw [← hk] at hi
  have hm : 2^i+3*c ≡ D [MOD 3^(l+1)] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    simpa using hw.add_right (3*(c:ℤ))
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
  refine ⟨i,q,hi,?_⟩
  change _ = D
  rw [mul_add,← mul_assoc,hg,Nat.sub_add_cancel ule]

lemma gapBound (l c a k t n i q : ℕ) (ht : t ≤ n) (hi : i < k)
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

lemma splice (n h b x i l k : ℕ) (hb : b < 2^h) (hx : x ∈ I n)
    (hi : i < n) (hl : K i x = l) (ho : U i x % 2 = 1)
    (he : K h b = l) (hk : k = 2 * 3^l) :
    ∃ z ∈ I (n+h+k), z % (2^h) = b ∧ U (h+(k+(i+1))) z = U (i+1) x := by
  let c := U h b
  have hc : c < 3^l := by
    have tmp := (block h b 1).2 (by simpa using hb)
    simpa only [c,he,mul_one] using tmp
  obtain ⟨hu,lo,up⟩ := sizes n x i l hx hi hl ho
  obtain ⟨j,q,hj,e⟩ := adjust l c (U (i+1) x) k (i+1) hk hc hu (by omega)
  obtain ⟨ql,qu⟩ := gapBound l c _ k (i+1) n j q hi hj e hc lo up
  refine ⟨b+2^h*q,Finset.mem_Ico.mpr ⟨?_,?_⟩,?_,?_⟩
  · rw [show n+h+k=h+(n+k) by omega,pow_add]
    exact (Nat.mul_le_mul_left _ ql).trans (Nat.le_add_left _ _)
  · rw [show n+h+k+1=h+(n+k+1) by omega,pow_add]
    calc
      _ < 2^h*(q+1) := by rw [Nat.mul_succ];omega
      _ ≤ _ := Nat.mul_le_mul_left _ qu
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · rw [join,shift,he]
    let r := k+(i+1)-(j+1)
    have sp : k+(i+1) = j+1+r := by unfold r; omega
    rw [sp] at e ⊢
    exact oneOdd j r _ _ e

lemma transfer (n h b : ℕ) (hb : b < 2^h) (w : ℕ → ℕ) :
    let l := K h b
    let N := n+h+2*3^l
    (∑ x ∈ (I n).filter (fun x => l < K n x), w (U n x)) ≤
      Nat.choose n (l+1) * (∑ z ∈ (I N).filter (fun z => z % (2^h) = b), w (U N z)) := by
  classical
  intro l N
  let k := 2*3^l
  let A := (I n).filter (fun x => l < K n x)
  let B := (I N).filter (fun z => z % (2^h) = b)
  let S := (Finset.range n).powersetCard (l+1)
  have step (x : ℕ) (hx : x ∈ A) :
      ∃ i z, i < n ∧ K i x = l ∧ U i x % 2 = 1 ∧ z ∈ B ∧ U (h+(k+(i+1))) z = U (i+1) x := by
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,hi,he,ho⟩ := locate n x l hl
    obtain ⟨z,hz,hb',hf⟩ := splice n h b x i l k hb hm hi he ho rfl rfl
    exact ⟨i,z,hi,he,ho,Finset.mem_filter.mpr ⟨hz,hb'⟩,hf⟩
  choose! i z hs using step
  let encode (x : ℕ) := (W (i x+1) x, z x)
  let eval (p : Finset ℕ × ℕ) := w (U N p.2)
  have inj : Set.InjOn encode A := by
    intro x hx y hy e
    obtain ⟨h1,h2⟩ : W (i x+1) x = W (i y+1) y ∧ z x = z y := Prod.mk.inj e
    obtain ⟨_,_,hox,_,fx⟩ := hs x hx
    obtain ⟨_,_,hoy,_,fy⟩ := hs y hy
    apply reconnect x y _ _ hox hoy h1
    intro hij
    rw [← fx,← fy,hij,h2]
  have sub : A.image encode ⊆ S ×ˢ B := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hi,he,ho,hz,_⟩ := hs x hx
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,hz⟩
    · exact (Finset.filter_subset _ _).trans (Finset.range_mono hi)
    · change K (i x+1) x = l+1
      rw [ks,he,ite_eq_left ho]
  change (∑ x ∈ A, w (U n x)) ≤ Nat.choose n (l+1) * (∑ z ∈ B, w (U N z))
  calc
    _ = ∑ p ∈ A.image encode, eval p := by
      rw [Finset.sum_image inj]
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨hi,_,_,_,he⟩ := hs x hx
      change w (U n x) = w (U N (z x))
      let r := n-(i x+1)
      have a : N = h+(k+(i x+1))+r := by change n+h+k=_;unfold r;omega
      have t : i x+1+r = n := by unfold r;omega
      rw [a,join,he,← join,t]
    _ ≤ ∑ p ∈ S ×ˢ B, eval p := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros;omega)
    _ = _ := by
      rw [Finset.sum_product]
      simp only [eval,Finset.sum_const,S,Finset.card_powersetCard,Finset.card_range,smul_eq_mul]

end LingzeCensus

theorem Conjectures.Collatz.CensusPrefixTransfer : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; ∀ n h b : ℕ, b < 2 ^ h → ∀ w : ℕ → ℕ, let l := K h b; let N := n + h + 2 * 3 ^ l; (∑ x ∈ (I n).filter (fun x => l < K n x), w (Tn n x)) ≤ Nat.choose n (l + 1) * (∑ z ∈ (I N).filter (fun z => z % (2 ^ h) = b), w (Tn N z)))) := by
  exact LingzeCensus.transfer
