import Conjectures.TriangleLogSaving.Gz02.Bounds

namespace GZ02
open Finset

def sat (n : ℕ) (a b u v : ℕ → ℕ) (k : ℕ) :=
  if cv n n a b k = cv n n u v k then 1 else 0

def mark (n : ℕ) (s a : ℕ → ℕ) (k : ℕ) :=
  if cv n (n+n) a s (n+k) = 0 then 0 else 1

def hit (n : ℕ) (s a l : ℕ → ℕ) (k : ℕ) :=
  Nat.lor (l k) (Nat.land (a k) (mark n s a k))

def miss (n : ℕ) (t l : ℕ → ℕ) (k : ℕ) :=
  Nat.land (1-l k) (mark n t l k)

variable {n m k : ℕ} {a b u v l w s t p q : ℕ → ℕ}

lemma sat_bits (n : ℕ) (a b u v : ℕ → ℕ) : Bits (n+n) (sat n a b u v) := by
  intro i _
  unfold sat; split <;> decide

lemma mark_bits (n : ℕ) (s a : ℕ → ℕ) : Bits n (mark n s a) := by
  intro i _
  unfold mark; split <;> decide

lemma sat_symm (n : ℕ) (a b u v : ℕ → ℕ) : sat n b a v u = sat n a b u v := by
  funext i
  unfold sat
  rw [cv_comm n n b a, cv_comm n n v u]

lemma Rev.conv (ha : Rev n a b) (hc : Rev m u v) :
    Rev (n+m) (cv n m a u) (cv n m b v) := by
  intro k hk
  unfold cv
  apply sum_bij' (fun i _ => n-i) (fun i _ => n-i)
  · intro i hi; simp only [mem_range] at *; omega
  · intro i hi; simp only [mem_range] at *; omega
  · intro i hi; rw [mem_range] at hi; omega
  · intro i hi; rw [mem_range] at hi; omega
  · intro i hi
    rw [mem_range] at hi
    rw [ha.symm i (by omega)]
    split
    · next h =>
      rw [ite_eq_left (by omega), show k-(n-i)=m-(n+m-k-i) by omega, hc.symm _ h.2]
    · rw [ite_eq_right (by omega)]

lemma Rev.sat (ha : Rev n a b) (hu : Rev n u v) :
    Rev (n+n) (sat n a b u v) (sat n a b u v) := by
  intro k hk
  unfold GZ02.sat
  rw [cv_comm n n a b (n+n-k), cv_comm n n u v (n+n-k),
    (ha.conv ha.symm) k hk, (hu.conv hu.symm) k hk]

lemma Rev.mark (ha : Rev n a b) (hs : Rev (n+n) s s) : Rev n (mark n s a) (mark n s b) := by
  intro k hk
  unfold GZ02.mark
  rw [show n+(n-k)=n+(n+n)-(n+k) by omega, ha.conv hs _ (by omega)]

lemma Rev.hit (ha : Rev n a b) (hl : Rev n l w) (hs : Rev (n+n) s s) :
    Rev n (hit n s a l) (hit n s b w) := by
  intro k hk
  unfold GZ02.hit
  rw [hl _ hk, ha _ hk, ha.mark hs _ hk]

lemma Rev.miss (hl : Rev n l w) (hs : Rev (n+n) s s) :
    Rev n (miss n s l) (miss n s w) := by
  intro k hk
  unfold GZ02.miss
  rw [hl _ hk, hl.mark hs _ hk]

lemma mark_witness (hk : k≤n) (ha : Bits n a) (e : mark n (sat n p q u v) a k = 1) :
    ∃ j ≤ n, a j = 1 ∧ cv n n p q (k+(n-j)) = cv n n u v (k+(n-j)) := by
  have h : 0 < cv n (n+n) a (sat n p q u v) (n+k) := by
    unfold mark at e
    split at e <;> omega
  obtain ⟨j,hj,r,_,hjr,haj,hs⟩ := cv_pos h
  have := ha _ hj
  refine ⟨j,hj, by omega,?_⟩
  rw [show k+(n-j)=r by omega]
  unfold sat at hs
  split at hs
  · assumption
  · omega

lemma hit_bits (ha : Bits n a) (hl : Bits n l) (s : ℕ → ℕ) : Bits n (hit n s a l) := by
  intro k hk
  have h := (land_le (a k) (mark n s a k)).trans (ha _ hk)
  exact Nat.le_of_lt_succ (lor_lt (i:=1) (Nat.lt_succ_of_le (hl _ hk)) (Nat.lt_succ_of_le h))

lemma miss_bits (n : ℕ) (s l : ℕ → ℕ) : Bits n (miss n s l) :=
  fun _ _ => (land_le _ _).trans (Nat.sub_le _ _)

lemma hit_safe (ha : Bits n a) (hb : Bits n b) (hr : Rev n a b)
    (hl : LE n l p) (hp : LE n p a) (hq : LE n q b)
    (hlo : ∀ d, cv n n u v d ≤ cv n n p q d) :
    LE n (hit n (sat n a b u v) a l) p := by
  intro k hk
  have h1 := hl k hk
  have h2 := hp k hk
  have h3 := ha k hk
  unfold hit
  by_cases hm : mark n (sat n a b u v) a k = 1
  · obtain ⟨j,hj,haj,he⟩ := mark_witness hk ha hm
    have hd := hq (n-j) (by omega)
    have hbj : b (n-j) = 1 := (hr j hj).trans haj
    have he' := cv_tight hp hq (le_antisymm (cv_mono hp hq _) (he.le.trans (hlo _)))
      hk (show n-j ≤ n by omega) rfl
    rw [hbj, mul_one] at he'
    have hlk : l k ≤ 1 := by omega
    show Nat.lor _ _ ≤ _
    rw [hm]
    have ha' : a k ≤ p k := he'.ge.trans (by
      simpa using Nat.mul_le_mul_left (p k) (show q (n-j) ≤ 1 by omega))
    interval_cases a k <;> interval_cases l k <;> norm_num <;> omega
  · have := mark_bits n (sat n a b u v) a k hk
    rw [show mark n (sat n a b u v) a k = 0 by omega]
    simpa using h1

lemma miss_safe (hu : Bits n u) (hr : Rev n u v) (hp : LE n u p) (hq : LE n v q)
    (hhi : ∀ d, cv n n p q d ≤ cv n n a b d) (hk : k≤n)
    (he : miss n (sat n a b u v) u k = 1) : p k = 0 := by
  have h1 := land_le (1-u k) (mark n (sat n a b u v) u k)
  have h2 := land_le' (1-u k) (mark n (sat n a b u v) u k)
  unfold miss at he
  have hm := mark_bits n (sat n a b u v) u k hk
  obtain ⟨j,hj,huj,hj'⟩ := mark_witness hk hu (show mark n (sat n a b u v) u k = 1 by omega)
  have hd := hq (n-j) (by omega)
  have hvj : v (n-j) = 1 := (hr j hj).trans huj
  have eq := cv_tight hp hq (le_antisymm (cv_mono hp hq _) ((hhi _).trans hj'.le))
    hk (show n-j ≤ n by omega) rfl
  rw [show u k=0 by omega, zero_mul] at eq
  have hmul := Nat.mul_le_mul_left (p k) (show 1≤q (n-j) by omega)
  omega

end GZ02

namespace GZ02

def budget (n : ℕ) (a b u v : ℕ → ℕ) :=
  slack (unit (n+n)) (pack n a) (pack n b) (pack n u) (pack n v)

def maskAt (n : ℕ) (s t a l : ℕ → ℕ) (f g : ℕ) :=
  bans (unit n) (17*n) (pack (n+n) s) (pack (n+n) t) (pack n a) (pack n l) f g

variable {n m x i k r f g f' g' : ℕ} {a b u v l w s t p q : ℕ → ℕ}

lemma budget_ok (hn : n≤120) (ha : Bits n a) (hb : Bits n b)
    (he : ∀ d, cv n n u v d ≤ cv n n a b d) :
    Nat.beq (Nat.land (budget n a b u v) (Nat.mul (unit (n+n)) 65536))
      (Nat.mul (unit (n+n)) 65536) = true ∧
    tight (unit (n+n)) (budget n a b u v) = pack (n+n) (sat n a b u v) := by
  let F := fun d => 65536 + cv n n a b d - cv n n u v d
  have flo (d : ℕ) : 65536 ≤ F d := by unfold F; have := he d; omega
  have fhi (d : ℕ) : F d < B := by
    have := cv_le ha hb d
    unfold F B
    omega
  have ef : budget n a b u v = pack (n+n) F := by
    change unit (n+n)*65536 + pack n a * pack n b - pack n u * pack n v = _
    rw [unit_mul, pack_mul, pack_mul, pack_add, pack_sub (fun d _ => by have := he d; omega)]
  rw [ef]
  constructor
  · rw [Nat.beq_eq]
    change Nat.land _ (unit (n+n)*65536) = unit (n+n)*65536
    rw [unit_mul, pack_land (fun d _ => fhi d) (fun _ _ => by decide)]
    exact pack_eq (fun d _ => land_hi _ (flo d) (fhi d))
  · change unit (n+n) - Nat.land (unit (n+n)) (Nat.shiftRight (pack _ F - unit _) 16) = _
    rw [hiBit]
    have aux : pack (n+n) F - unit (n+n) = pack (n+n) (fun d => F d-1) := by
      rw [unit_pack, pack_sub (fun d _ => by have := flo d; omega)]
    rw [aux, unit_pack]
    have hval (d : ℕ) (hd : d ≤ n+n) :
        dig (pack (n+n) (fun j => F j-1)) d = F d-1 :=
      dig_pack (fun j _ => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (fhi j)) hd
    rw [pack_sub (fun j hj => by
      rw [hval j hj]
      have := fhi j
      unfold B at this
      omega)]
    apply pack_eq
    intro d hd
    rw [hval d hd]
    unfold sat F
    have := he d
    have := cv_le ha hb d
    split <;> omega

lemma mask_lit (hb : Bits n a) (hf : f ≤ 65535) (hk : k≤n) (r : ℕ) :
    Has (pack n a * f) k r ↔ a k=1 ∧ f.testBit r=true := by
  have hh : Fits n (fun j => a j * f) := by
    intro j hj
    have := Nat.mul_le_mul (hb j hj) hf
    dsimp only
    unfold B
    omega
  rw [Has, pack_scale, dig_pack hh hk]
  have := hb k hk
  interval_cases a k <;> simp

lemma maskAt_eq (hn : n≤120) (hs : Bits (n+n) s) (ht : Bits (n+n) t)
    (ha : Bits n a) (hl : Bits n l) (f g : ℕ) :
    maskAt n s t a l f g =
    Nat.lor (pack n (hit n s a l) * f) (pack n (miss n t l) * g) := by
  unfold maskAt bans
  rw [touch_pack hn ha hs, touch_pack hn hl ht]
  change Nat.lor (Nat.lor (pack n l) (Nat.land (pack n a) (pack n (mark n s a))) * f)
    (Nat.land (unit n - pack n l) (pack n (mark n t l)) * g) = _
  have h1 : Fits n (fun k => Nat.land (a k) (mark n s a k)) :=
    fun j hj => lt_of_le_of_lt (land_le _ _) (ha.fit _ hj)
  rw [unit_pack, pack_sub hl, pack_land ha.fit (mark_bits _ _ _).fit,
    pack_lor hl.fit h1, pack_land (fun j _ => by unfold B; omega) (mark_bits _ _ _).fit]
  rfl

lemma has_maskAt (hn : n≤120) (hs : Bits (n+n) s) (ht : Bits (n+n) t)
    (ha : Bits n a) (hl : Bits n l) (hf : f ≤ 65535) (hg : g ≤ 65535)
    (hk : k ≤ n) (r : ℕ) :
    Has (maskAt n s t a l f g) k r ↔
    hit n s a l k=1 ∧ f.testBit r=true ∨ miss n t l k=1 ∧ g.testBit r=true := by
  rw [maskAt_eq hn hs ht ha hl, has_lor, mask_lit (hit_bits ha hl s) hf hk,
    mask_lit (miss_bits n t l) hg hk]

lemma maskAt_flip (hn : n≤120) (hs : Bits (n+n) s) (ht : Bits (n+n) t)
    (ha : Bits n a) (hl : Bits n l) (hb : Bits n b) (hw : Bits n w)
    (rs : Rev (n+n) s s) (rt : Rev (n+n) t t)
    (ra : Rev n a b) (rl : Rev n l w)
    (hf : f ≤ 65535) (hg : g ≤ 65535) (hf' : f' ≤ 65535) (hg' : g' ≤ 65535)
    (tf : Twin f f') (tg : Twin g g') (hk : k ≤ n) (hr : r<16) :
    Has (maskAt n s t a l f g) k r ↔ Has (maskAt n s t b w f' g') (n-k) (flip r) := by
  rw [has_maskAt hn hs ht ha hl hf hg hk,
    has_maskAt hn hs ht hb hw hf' hg' (by omega : n-k≤n), ra.hit rl rs k hk,
    rl.miss rt k hk, tf r hr, tg r hr]

lemma maskAt_excludes (hn : n≤120) (hs : Bits (n+n) s) (ht : Bits (n+n) t)
    (ha : Bits n a) (hl : Bits n l) (hf : f ≤ 65535) (hg : g ≤ 65535)
    (neg : NegPair g f) (h1 : LE n (hit n s a l) (col g ∘ p))
    (h2 : ∀ k≤n, miss n t l k = 1 → col g (p k) = 0)
    (hk : k≤n) (hr : p k<16) : ¬Has (maskAt n s t a l f g) k (p k) := by
  rw [has_maskAt hn hs ht ha hl hf hg hk]
  rintro (⟨h,he⟩|⟨h,he⟩)
  · have hq := h1 k hk
    rw [neg _ hr] at he
    cases e : g.testBit (p k) <;> simp [e, col, h] at hq he
  · have hq := h2 k hk h
    simp [col, he] at hq

end GZ02

namespace GZ02

structure Without (n : ℕ) (z : ℕ → ℕ) (y : ℕ) : Prop where
  symm : ∀ i ≤ n, ∀ t < 16, Has y i t ↔ Has y (n-i) (flip t)
  clear : ∀ i ≤ n, ¬ Has y i (z i)

structure Red (n : ℕ) (z : ℕ → ℕ) (x y : ℕ) : Prop where
  grid : Grid n y
  keeps : Keeps n y z
  sub : Sub n y x

variable {n m x y y' f g f' g' : ℕ} {z a b u v l w s t : ℕ → ℕ}

lemma Without.join (h : Without n z y) (h' : Without n z y') :
    Without n z (Nat.lor y y') where
  symm i hi t ht := by rw [has_lor, has_lor, h.symm i hi t ht, h'.symm i hi t ht]
  clear i hi := by rw [has_lor]; exact not_or.mpr ⟨h.clear i hi,h'.clear i hi⟩

lemma Without.reduce (h : Without n z y) (hx : Grid n x) (hk : Keeps n x z) :
    Red n z x (cut x y) where
  grid := hx.cut_ok h.symm
  keeps i hi := (has_cut _ _ _ _).mpr ⟨hk i hi,h.clear i hi⟩
  sub _ _ _ _ e := ((has_cut _ _ _ _).mp e).1

lemma pair_ok (h : Trace n m z)
    (ha : Bits n a) (hb : Bits n b) (hl : Bits n l) (hw : Bits n w)
    (ra : Rev n a b) (rl : Rev n l w) (ru : Rev n u v) (rs : Rev n s t)
    (hla : LE n l (col g ∘ z)) (hlb : LE n w (col g' ∘ z))
    (hha : LE n (col g ∘ z) a) (hhb : LE n (col g' ∘ z) b)
    (hlo : ∀ d, cv n n s t d ≤ cv n n (col g ∘ z) (col g' ∘ z) d)
    (hhi : ∀ d, cv n n (col g ∘ z) (col g' ∘ z) d ≤ cv n n u v d)
    (hf : f ≤ 65535) (hg : g ≤ 65535) (hf' : f' ≤ 65535) (hg' : g' ≤ 65535)
    (tf : Twin f f') (tg : Twin g g') (neg : NegPair g f) (neg' : NegPair g' f') :
    Without n z (Nat.lor
      (maskAt n (sat n a b s t) (sat n u v l w) a l f g)
      (maskAt n (sat n a b s t) (sat n u v l w) b w f' g')) := by
  have hsa := sat_bits n a b s t
  have hsu := sat_bits n u v l w
  have ha1 := hit_safe ha hb ra hla hha hhb hlo
  have ha2 (k : ℕ) := miss_safe (k:=k) hl rl hla hlb hhi
  have hlo' (d) : cv n n t s d ≤ cv n n (col g' ∘ z) (col g ∘ z) d := by
    rw [cv_comm n n t s, cv_comm n n (col g' ∘ z)]; exact hlo _
  have hhi' (d) : cv n n (col g' ∘ z) (col g ∘ z) d ≤ cv n n v u d := by
    rw [cv_comm n n v u, cv_comm n n (col g' ∘ z)]; exact hhi _
  have hb1 := hit_safe hb ha ra.symm hlb hhb hha hlo'
  have hb2 (k : ℕ) := miss_safe (k:=k) hw rl.symm hlb hla hhi'
  rw [sat_symm n a b s t] at hb1
  rw [sat_symm n u v l w] at hb2
  constructor
  · intro i hi r hr
    rw [has_lor, has_lor,
      maskAt_flip h.small hsa hsu ha hl hb hw (ra.sat rs) (ru.sat rl) ra rl hf hg hf' hg' tf tg hi hr,
      maskAt_flip h.small hsa hsu hb hw ha hl (ra.sat rs) (ru.sat rl) ra.symm rl.symm
        hf' hg' hf hg tf.rev tg.rev hi hr, or_comm]
  · intro i hi
    rw [has_lor]
    exact not_or.mpr ⟨maskAt_excludes h.small hsa hsu ha hl hf hg neg ha1 ha2 hi (h.bound _ hi),
      maskAt_excludes h.small hsa hsu hb hw hf' hg' neg' hb1 hb2 hi (h.bound _ hi)⟩

lemma Grid.nz (g : Grid n x) (k : Keeps n x z) : GZ02.nz (unit n) x = unit n := by
  have he := nz_pack (fun i hi => Nat.le_of_lt_succ (g.small i hi))
  rw [g.packed] at he
  rw [he, unit_pack]
  apply pack_eq
  intro i hi
  have hu := k i hi
  have hne : dig x i ≠ 0 := by
    intro e
    simp [Has, e] at hu
  exact ite_eq_right hne

set_option maxHeartbeats 2000000 in
lemma sieve_ok (h : Trace n m z) (gx : Grid n x) (kx : Keeps n x z) :
    Red n z x (sieve n m x) := by
  let a := high x 0xff00
  let b := high x 0xf0f0
  let u := high x 0xcccc
  let v := high x 0xaaaa
  let aa := lower n m x 0xff00 0xff
  let bb := lower n m x 0xf0f0 0xf0f
  let uu := lower n m x 0xcccc 0x3333
  let vv := lower n m x 0xaaaa 0x5555
  have ha : Bits n a := high_bit _ _ _
  have hb : Bits n b := high_bit _ _ _
  have hu : Bits n u := high_bit _ _ _
  have hv : Bits n v := high_bit _ _ _
  have la : Bits n aa := lower_bit _ _ _ _ _
  have lb : Bits n bb := lower_bit _ _ _ _ _
  have lu : Bits n uu := lower_bit _ _ _ _ _
  have lv : Bits n vv := lower_bit _ _ _ _ _
  have ra : Rev n a b := gx.high_rev twinA
  have ru : Rev n u v := gx.high_rev twinU
  have rla : Rev n aa bb := gx.lower_rev twinA twinNA _
  have rlu : Rev n uu vv := gx.lower_rev twinU twinNU _
  have ka := kx.hi 0xff00
  have kb := kx.hi 0xf0f0
  have ku := kx.hi 0xcccc
  have kv := kx.hi 0xaaaa
  have da := kx.lo h negA h.cardA
  have db := kx.lo h negD h.cardD
  have du := kx.lo h negU h.cardU
  have dv := kx.lo h negV h.cardV
  have loS (d) : cv n n uu vv d ≤ cv n n (A ∘ z) (D ∘ z) d :=
    (cv_mono du dv d).trans (h.corr d).ge
  have loT (d) : cv n n aa bb d ≤ cv n n (U ∘ z) (V ∘ z) d :=
    (cv_mono da db d).trans (h.corr d).le
  have hiS (d) : cv n n (A ∘ z) (D ∘ z) d ≤ cv n n u v d :=
    (h.corr d).le.trans (cv_mono ku kv d)
  have hiT (d) : cv n n (U ∘ z) (V ∘ z) d ≤ cv n n a b d :=
    (h.corr d).ge.trans (cv_mono ka kb d)
  have s := pair_ok h ha hb la lb ra rla ru rlu da db ka kb loS hiS
    (by decide : 0xff ≤ 65535) (by decide) (by decide : 0xf0f ≤ 65535) (by decide)
    twinNA twinA negA negD
  have t := pair_ok h hu hv lu lv ru rlu ra rla du dv ku kv loT hiT
    (by decide : 0x3333 ≤ 65535) (by decide) (by decide : 0x5555 ≤ 65535) (by decide)
    twinNU twinU negU negV
  have out := (s.join t).reduce gx kx
  have h1 := budget_ok h.small ha hb (u:=uu) (v:=vv)
    (fun d => (loS d).trans (cv_mono ka kb d))
  have h2 := budget_ok h.small hu hv (u:=aa) (v:=bb)
    (fun d => (loT d).trans (cv_mono ku kv d))
  have failA : Nat.blt (Nat.mod (pack n a) 131071) m = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq, Nat.blt_eq]
    change ¬ pack n a % 131071 < m
    rw [ha.mod_eq h.small]
    exact Nat.not_lt.mpr (h.cardA.trans ka.size_le)
  have failU : Nat.blt (Nat.mod (pack n u) 131071) m = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq, Nat.blt_eq]
    change ¬ pack n u % 131071 < m
    rw [hu.mod_eq h.small]
    exact Nat.not_lt.mpr (h.cardU.trans ku.size_le)
  have nzo := out.grid.nz out.keeps
  unfold sieve
  try dsimp only
  rw [gx.high_pack (by decide : 0xff00 ≤ 65535), failA, gx.high_pack (by decide : 0xf0f0 ≤ 65535),
    gx.high_pack (by decide : 0xcccc ≤ 65535), failU, gx.high_pack (by decide : 0xaaaa ≤ 65535)]
  try dsimp only
  rw [gx.low_pack h.small m _ (by decide : 0x3333 ≤ 65535),
    gx.low_pack h.small m _ (by decide : 0x5555 ≤ 65535)]
  unfold budget at h1 h2
  erw [h1.1]
  try dsimp only
  erw [gx.low_pack h.small m _ (by decide : 0xff ≤ 65535),
    gx.low_pack h.small m _ (by decide : 0xf0f ≤ 65535), h2.1]
  try dsimp only
  erw [h1.2,h2.2]
  unfold maskAt at nzo
  erw [nzo]
  rw [show Nat.beq (unit n) (unit n) = true from Nat.beq_eq.mpr rfl]
  exact out

end GZ02

namespace GZ02
open Finset

def interB (a u : ℕ → ℕ) (i : ℕ) := Nat.land (a i) (u i)
def unionB (a u : ℕ → ℕ) (i : ℕ) := Nat.lor (a i) (u i)
def diffB (a u : ℕ → ℕ) (i : ℕ) := a i-u i
def invB (u : ℕ → ℕ) (i : ℕ) := 1-u i

abbrev permitted (a u p x y : ℕ) : Prop :=
  x≤a ∧ u≤y ∧ p≤a ∧ (p=1→u=0) ∧ (x=1→y=0→p=1)

abbrev maximal (a b u v p q x d y e : ℕ) :=
  x*d+u*v+(a-p)*(b-q) = y*e+a*b+Nat.land a u*Nat.land b v

abbrev consequence (a b u v p q x y : ℕ) : Prop :=
  ((p=1 ∧ b=1) ∨ (a=1 ∧ q=1) ∨ (Nat.land a u=1 ∧ Nat.land b v=1) → x=1) ∧
  ((u=0 ∧ ((a=0 ∧ v=1) ∨ v-Nat.land b v=1)) ∨ (p=1 ∧ b-q=1) → y=0)

instance (a u p x y : ℕ) : Decidable (permitted a u p x y) := by
  unfold permitted; infer_instance
instance (a b u v p q x d y e : ℕ) : Decidable (maximal a b u v p q x d y e) := by
  unfold maximal; infer_instance
instance (a b u v p q x y : ℕ) : Decidable (consequence a b u v p q x y) := by
  unfold consequence; infer_instance

set_option maxHeartbeats 2000000 in
lemma pair_table : ∀ a b u v p q x d y e : Fin 2,
    permitted a u p x y → permitted b v q d e →
    (x.val*d.val+u.val*v.val+(a.val-p.val)*(b.val-q.val) ≤
      y.val*e.val+a.val*b.val+Nat.land a u*Nat.land b v) ∧
    (maximal a b u v p q x d y e → consequence a b u v p q x y) := by
  decide +kernel

structure Side (n : ℕ) (a u p x y : ℕ → ℕ) : Prop where
  ba : Bits n a
  bu : Bits n u
  bp : Bits n p
  bx : Bits n x
  by' : Bits n y
  ok : ∀ i≤n, permitted (a i) (u i) (p i) (x i) (y i)

variable {n m i j k r : ℕ} {a b u v p q x d y e f g s t : ℕ → ℕ}

lemma Side.le (w : Side n a u p x y) : LE n p a :=
  fun i hi => (w.ok _ hi).2.2.1

lemma Side.implies (w : Side n a u p x y) (h : Side n b v q d e) (hi : i≤n) (hj : j≤n) :
    (x i*d j+u i*v j+(a i-p i)*(b j-q j) ≤
      y i*e j+a i*b j+Nat.land (a i) (u i)*Nat.land (b j) (v j)) ∧
    (maximal (a i) (b j) (u i) (v j) (p i) (q j) (x i) (d j) (y i) (e j) →
      consequence (a i) (b j) (u i) (v j) (p i) (q j) (x i) (y i)) :=
  pair_table ⟨a i,Nat.lt_succ_of_le (w.ba _ hi)⟩ ⟨b j,Nat.lt_succ_of_le (h.ba _ hj)⟩
    ⟨u i,Nat.lt_succ_of_le (w.bu _ hi)⟩ ⟨v j,Nat.lt_succ_of_le (h.bu _ hj)⟩
    ⟨p i,Nat.lt_succ_of_le (w.bp _ hi)⟩ ⟨q j,Nat.lt_succ_of_le (h.bp _ hj)⟩
    ⟨x i,Nat.lt_succ_of_le (w.bx _ hi)⟩ ⟨d j,Nat.lt_succ_of_le (h.bx _ hj)⟩
    ⟨y i,Nat.lt_succ_of_le (w.by' _ hi)⟩ ⟨e j,Nat.lt_succ_of_le (h.by' _ hj)⟩
    (w.ok _ hi) (h.ok _ hj)

def upperC (n : ℕ) (a b u v : ℕ→ℕ) (k : ℕ) :=
  cv n n a b k + cv n n (interB a u) (interB b v) k

def lowerC (n : ℕ) (a b u v p q : ℕ→ℕ) (k : ℕ) :=
  cv n n u v k + cv n n (diffB a p) (diffB b q) k

def exactC (n : ℕ) (a b u v p q : ℕ→ℕ) (k : ℕ) :=
  if upperC n a b u v k = lowerC n a b u v p q k then 1 else 0

lemma Side.force (w : Side n a u p x y) (h : Side n b v q d e)
    (hc : ∀ k, cv n n x d k=cv n n y e k) (k : ℕ) :
    lowerC n a b u v p q k ≤ upperC n a b u v k ∧
    (exactC n a b u v p q k = 1 → ∀ i≤n, ∀ j≤n, i+j=k →
      consequence (a i) (b j) (u i) (v j) (p i) (q j) (x i) (y i)) := by
  let L := fun i => if i≤k ∧ k-i≤n then
    x i*d (k-i)+u i*v (k-i)+(a i-p i)*(b (k-i)-q (k-i)) else 0
  let R := fun i => if i≤k ∧ k-i≤n then
    y i*e (k-i)+a i*b (k-i)+Nat.land (a i) (u i)*Nat.land (b (k-i)) (v (k-i)) else 0
  have lsum : size n L = cv n n x d k + lowerC n a b u v p q k := by
    unfold size L lowerC cv diffB
    rw [←add_assoc,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi; split <;> simp
  have rsum : size n R = cv n n y e k + upperC n a b u v k := by
    unfold size R upperC cv interB
    rw [←add_assoc,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi; split <;> simp
  have lr : LE n L R := by
    intro i hi
    unfold L R
    split
    · next he => exact (w.implies h hi he.2).1
    · exact le_rfl
  rw [hc] at lsum
  refine ⟨by have := lr.size_le; omega,?_⟩
  intro he i hi j hj hij
  have eq : upperC n a b u v k=lowerC n a b u v p q k := by
    unfold exactC at he
    split at he <;> simp_all only [zero_ne_one]
  apply (w.implies h hi hj).2
  have hh := lr.eq_of_size (by omega) hi
  unfold L R at hh
  rw [ite_eq_left (show i≤k ∧ k-i≤n by omega),ite_eq_left (show i≤k ∧ k-i≤n by omega),
    show k-i=j by omega] at hh
  exact hh

lemma Bits.interB (h : Bits n a) (b : ℕ→ℕ) : Bits n (interB a b) :=
  fun _ hi => (land_le _ _).trans (h _ hi)

lemma Bits.unionB (h : Bits n a) (h' : Bits n b) : Bits n (unionB a b) := by
  intro i hi
  exact Nat.le_of_lt_succ (lor_lt (i:=1) (Nat.lt_succ_of_le (h i hi)) (Nat.lt_succ_of_le (h' i hi)))

lemma Bits.diffB (h : Bits n a) (b : ℕ→ℕ) : Bits n (diffB a b) :=
  fun _ hi => (Nat.sub_le _ _).trans (h _ hi)

lemma inv_bit (n : ℕ) (a : ℕ→ℕ) : Bits n (invB a) := fun _ _ => Nat.sub_le _ _

lemma Rev.interB (ra : Rev n a b) (ru : Rev n u v) :
    Rev n (interB a u) (interB b v) := fun i hi => by simp only [GZ02.interB,ra _ hi,ru _ hi]
lemma Rev.unionB (ra : Rev n a b) (ru : Rev n u v) :
    Rev n (unionB a u) (unionB b v) := fun i hi => by simp only [GZ02.unionB,ra _ hi,ru _ hi]
lemma Rev.diffB (ra : Rev n a b) (ru : Rev n u v) :
    Rev n (diffB a u) (diffB b v) := fun i hi => by simp only [GZ02.diffB,ra _ hi,ru _ hi]
lemma Rev.invB (ra : Rev n a b) :
    Rev n (invB a) (invB b) := fun i hi => by simp only [GZ02.invB,ra _ hi]

lemma exactC_bit (n : ℕ) (a b u v p q : ℕ→ℕ) : Bits (n+n) (exactC n a b u v p q) := by
  intro i _
  unfold exactC; split <;> decide

lemma exactC_comm (n : ℕ) (a b u v p q : ℕ→ℕ) :
    exactC n b a v u q p=exactC n a b u v p q := by
  funext i
  unfold exactC upperC lowerC
  rw [cv_comm n n b a,cv_comm n n v u,cv_comm n n (interB b v),cv_comm n n (diffB b q)]

lemma Rev.exactC (ra : Rev n a b) (ru : Rev n u v) (rp : Rev n p q) :
    Rev (n+n) (exactC n a b u v p q) (exactC n a b u v p q) := by
  intro k hk
  rw [←exactC_comm _ a b u v p q]
  unfold GZ02.exactC upperC lowerC
  rw [(ra.conv ra.symm) k hk,(ru.conv ru.symm) k hk,
    ((ra.interB ru).conv (ra.interB ru).symm) k hk,
    ((ra.diffB rp).conv (ra.diffB rp).symm) k hk]
  rw [cv_comm n n b a,cv_comm n n v u,cv_comm n n (GZ02.interB b v),cv_comm n n (GZ02.diffB b q)]

end GZ02

namespace GZ02

def onFlag (n : ℕ) (s a u p l : ℕ→ℕ) :=
  let r := interB a u
  unionB l (unionB (interB p (mark n s (diffB a p)))
    (unionB (interB a (mark n s p)) (interB r (mark n s r))))

def offFlag (n : ℕ) (s a u p : ℕ→ℕ) :=
  let r := interB a u
  unionB (interB (invB u)
    (unionB (interB (invB a) (mark n s r)) (mark n s (diffB u r))))
    (interB p (mark n s (diffB a p)))

variable {n m i j k r : ℕ} {a b u v p q x d y e f g s t l w : ℕ → ℕ}

lemma on_bit (ha : Bits n a) (hp : Bits n p) (hl : Bits n l) (s u) :
    Bits n (onFlag n s a u p l) :=
  hl.unionB ((hp.interB _).unionB ((ha.interB _).unionB ((ha.interB u).interB _)))

lemma off_bit (hp : Bits n p) (s a u) : Bits n (offFlag n s a u p) :=
  ((inv_bit _ _).interB _).unionB (hp.interB _)

lemma Rev.onFlag (rs : Rev (n+n) s s) (ra : Rev n a b) (ru : Rev n u v) (rp : Rev n p q)
    (rl : Rev n l w) : Rev n (onFlag n s a u p l) (onFlag n s b v q w) :=
  rl.unionB ((rp.interB ((ra.diffB rp).mark rs)).unionB
    ((ra.interB (rp.mark rs)).unionB ((ra.interB ru).interB ((ra.interB ru).mark rs))))

lemma Rev.offFlag (rs : Rev (n+n) s s) (ra : Rev n a b) (ru : Rev n u v) (rp : Rev n p q) :
    Rev n (offFlag n s a u p) (offFlag n s b v q) :=
  (ru.invB.interB ((ra.invB.interB ((ra.interB ru).mark rs)).unionB
    ((ru.diffB (ra.interB ru)).mark rs))).unionB (rp.interB ((ra.diffB rp).mark rs))

lemma inter_one (ha : Bits n a) (hu : Bits n u) (hi : i≤n) :
    interB a u i=1 ↔ a i=1 ∧ u i=1 := by
  have := ha i hi
  have := hu i hi
  unfold interB
  interval_cases a i <;> interval_cases u i <;> decide

lemma union_one (ha : Bits n a) (hu : Bits n u) (hi : i≤n) :
    unionB a u i=1 ↔ a i=1 ∨ u i=1 := by
  have := ha i hi
  have := hu i hi
  unfold unionB
  interval_cases a i <;> interval_cases u i <;> decide

lemma on_witness (ha : Bits n a) (hu : Bits n u) (hp : Bits n p) (hl : Bits n l)
    (hi : i≤n) (h : onFlag n s a u p l i = 1) :
    l i=1 ∨ p i=1 ∧ mark n s (diffB a p) i=1 ∨ a i=1 ∧ mark n s p i=1 ∨
      interB a u i=1 ∧ mark n s (interB a u) i=1 := by
  have hr := ha.interB u
  have h1 := hp.interB (mark n s (diffB a p))
  have h2 := ha.interB (mark n s p)
  have h3 := hr.interB (mark n s (interB a u))
  unfold onFlag at h
  rw [union_one hl (h1.unionB (h2.unionB h3)) hi,union_one h1 (h2.unionB h3) hi,
    union_one h2 h3 hi,inter_one hp (mark_bits _ _ _) hi,
    inter_one ha (mark_bits _ _ _) hi,inter_one hr (mark_bits _ _ _) hi] at h
  exact h

lemma off_witness (hp : Bits n p) (hi : i≤n) (h : offFlag n s a u p i = 1) :
    (u i=0 ∧ ((a i=0 ∧ mark n s (interB a u) i=1) ∨ mark n s (diffB u (interB a u)) i=1)) ∨
      (p i=1 ∧ mark n s (diffB a p) i=1) := by
  have h1 := (inv_bit n a).interB (mark n s (interB a u))
  have h2 := mark_bits n s (diffB u (interB a u))
  have h3 := hp.interB (mark n s (diffB a p))
  unfold offFlag at h
  rw [union_one ((inv_bit n u).interB _) h3 hi,
    inter_one (inv_bit n u) (h1.unionB h2) hi,union_one h1 h2 hi,
    inter_one (inv_bit n a) (mark_bits _ _ _) hi,inter_one hp (mark_bits _ _ _) hi] at h
  have inv (w : ℕ→ℕ) : invB w i=1 ↔ w i=0 := by unfold invB; omega
  rwa [inv,inv] at h

lemma mark_point (hi : i≤n) (ha : Bits n a) (hr : Rev n a b) (he : mark n (exactC n u v p q x y) a i=1) :
    ∃ j≤n, b j=1 ∧ exactC n u v p q x y (i+j)=1 := by
  have h : 0<cv n (n+n) a (exactC n u v p q x y) (n+i) := by
    unfold mark at he
    split at he <;> omega
  obtain ⟨k,hk,r,hr',hkr,hak,hs⟩ := cv_pos h
  have := ha _ hk
  refine ⟨n-k,by omega,(hr _ hk).trans (by omega),?_⟩
  rw [show i+(n-k)=r by omega]
  have := exactC_bit n u v p q x y _ hr'
  omega

lemma Side.flags (left : Side n a u p x y) (right : Side n b v q d e)
    (ra : Rev n a b) (ru : Rev n u v) (rp : Rev n p q) (hl : Bits n l)
    (lo : LE n l x) (hc : ∀ k, cv n n x d k=cv n n y e k)
    (hs : s=exactC n a b u v p q) (hi : i≤n) :
    (onFlag n s a u p l i=1 → x i=1) ∧ (offFlag n s a u p i=1 → y i=0) := by
  subst s
  have f {j : ℕ} (hj : j≤n) (he : exactC n a b u v p q (i+j)=1) :=
    (left.force right hc _).2 he i hi j hj rfl
  constructor
  · intro h
    rcases on_witness left.ba left.bu left.bp hl hi h with h|⟨h,t⟩|⟨h,t⟩|⟨h,t⟩
    · exact le_antisymm (left.bx _ hi) (h ▸ lo _ hi)
    · obtain ⟨j,hj,hb,he⟩ := mark_point hi (left.ba.diffB _) (ra.diffB rp) t
      have bj : b j = 1 := by
        have := right.ba j hj
        unfold diffB at hb
        omega
      exact (f hj he).1 (Or.inl ⟨h,bj⟩)
    · obtain ⟨j,hj,hb,he⟩ := mark_point hi left.bp rp t
      exact (f hj he).1 (Or.inr (Or.inl ⟨h,hb⟩))
    · obtain ⟨j,hj,hb,he⟩ := mark_point hi (left.ba.interB u) (ra.interB ru) t
      exact (f hj he).1 (Or.inr (Or.inr ⟨h,hb⟩))
  · intro h
    rcases off_witness left.bp hi h with ⟨h',⟨h,t⟩|t⟩|⟨h,t⟩
    · obtain ⟨j,hj,hb,he⟩ := mark_point hi (left.ba.interB _) (ra.interB ru) t
      have vj := ((inter_one right.ba right.bu hj).mp hb).2
      exact (f hj he).2 (Or.inl ⟨h',Or.inl ⟨h,vj⟩⟩)
    · obtain ⟨j,hj,hb,he⟩ := mark_point hi (left.bu.diffB _) (ru.diffB (ra.interB ru)) t
      exact (f hj he).2 (Or.inl ⟨h',Or.inr hb⟩)
    · obtain ⟨j,hj,hb,he⟩ := mark_point hi (left.ba.diffB _) (ra.diffB rp) t
      exact (f hj he).2 (Or.inr ⟨h,hb⟩)

end GZ02

namespace GZ02

def mixedBudget (n : ℕ) (a b u v p q : ℕ→ℕ) :=
  mixedGap (unit (n+n)) (pack n a) (pack n b) (pack n u) (pack n v) (pack n p) (pack n q)

def mixedMask (n : ℕ) (s a u p l : ℕ→ℕ) (f g : ℕ) :=
  mixedBan (unit n) (17*n) (pack (n+n) s) (pack n a) (pack n u) (pack n p) (pack n l) f g

structure Word (n : ℕ) (a : ℕ→ℕ) (r : ℕ) : Prop where
  bits : Bits n a
  val : r = pack n a

variable {n i j k m r t f g f' g' : ℕ} {a b u v p q x d y e s l w : ℕ → ℕ}

lemma Word.of (h : Bits n a) : Word n a (pack n a) := ⟨h,rfl⟩

lemma Word.inter (h : Word n a r) (h' : Word n u t) :
    Word n (interB a u) (Nat.land r t) :=
  ⟨h.bits.interB u,by rw [h.val,h'.val,pack_land h.bits.fit h'.bits.fit]; rfl⟩

lemma Word.union (h : Word n a r) (h' : Word n u t) :
    Word n (unionB a u) (Nat.lor r t) :=
  ⟨h.bits.unionB h'.bits,by rw [h.val,h'.val,pack_lor h.bits.fit h'.bits.fit]; rfl⟩

lemma Word.diff (h : Word n a r) (h' : Word n u t) (le : LE n u a) :
    Word n (diffB a u) (Nat.sub r t) :=
  ⟨h.bits.diffB u,by change r-t=_; rw [h.val,h'.val,pack_sub le]; rfl⟩

lemma Word.inv (h : Word n a r) : Word n (invB a) (Nat.sub (unit n) r) :=
  ⟨inv_bit _ _,by change unit n-r=_; rw [h.val,unit_pack,pack_sub h.bits]; rfl⟩

lemma Word.touching (h : Word n a r) (hn : n≤120) (hs : Bits (n+n) s) :
    Word n (mark n s a) (touch (unit n) (17*n) (pack (n+n) s) r) :=
  ⟨mark_bits _ _ _,by rw [h.val]; exact touch_pack hn h.bits hs⟩

lemma interB_le (n : ℕ) (a u) : LE n (interB a u) u := fun _ _ => land_le' _ _

lemma mixedMask_eq (hn : n≤120) (hs : Bits (n+n) s)
    (ha : Bits n a) (hu : Bits n u) (hp : Bits n p) (hl : Bits n l) (hle : LE n p a) (f g) :
    mixedMask n s a u p l f g =
    Nat.lor (pack n (onFlag n s a u p l)*f) (pack n (offFlag n s a u p)*g) := by
  have wa := Word.of ha
  have wu := Word.of hu
  have wp := Word.of hp
  have wl := Word.of hl
  have wr := wa.inter wu
  have h1 := wl.union ((wp.inter ((wa.diff wp hle).touching hn hs)).union
    ((wa.inter (wp.touching hn hs)).union (wr.inter (wr.touching hn hs))))
  have h2 := (wu.inv.inter ((wa.inv.inter (wr.touching hn hs)).union
    ((wu.diff wr (interB_le n a u)).touching hn hs))).union
    (wp.inter ((wa.diff wp hle).touching hn hs))
  unfold mixedMask mixedBan
  try dsimp only
  rw [h1.val,h2.val]
  rfl

lemma mixedMask_read (hn : n≤120) (hs : Bits (n+n) s)
    (ha : Bits n a) (hu : Bits n u) (hp : Bits n p) (hl : Bits n l) (hle : LE n p a)
    (hf : f≤65535) (hg : g≤65535) (hi : i≤n) (t) :
    Has (mixedMask n s a u p l f g) i t ↔
    onFlag n s a u p l i=1 ∧ f.testBit t=true ∨ offFlag n s a u p i=1 ∧ g.testBit t=true := by
  rw [mixedMask_eq hn hs ha hu hp hl hle,has_lor,mask_lit (on_bit ha hp hl s u) hf hi,
    mask_lit (off_bit hp s a u) hg hi]

lemma mixedMask_flip (hn : n≤120) (hs : Bits (n+n) s)
    (left : Side n a u p x y) (right : Side n b v q d e)
    (hl : Bits n l) (hw : Bits n w) (rs : Rev (n+n) s s)
    (ra : Rev n a b) (ru : Rev n u v) (rp : Rev n p q) (rl : Rev n l w)
    (hf : f≤65535) (hg : g≤65535) (hf' : f'≤65535) (hg' : g'≤65535)
    (tf : Twin f f') (tg : Twin g g') (hi : i≤n) (ht : t<16) :
    Has (mixedMask n s a u p l f g) i t ↔ Has (mixedMask n s b v q w f' g') (n-i) (flip t) := by
  rw [mixedMask_read hn hs left.ba left.bu left.bp hl left.le hf hg hi,
    mixedMask_read hn hs right.ba right.bu right.bp hw right.le hf' hg' (by omega : n-i≤n),
    rs.onFlag ra ru rp rl i hi,rs.offFlag ra ru rp i hi,tf t ht,tg t ht]

lemma mixedBudget_ok (hn : n≤120)
    (left : Side n a u p x y) (right : Side n b v q d e)
    (hc : ∀ k, cv n n x d k=cv n n y e k) :
    Nat.beq (Nat.land (mixedBudget n a b u v p q) (Nat.mul (unit (n+n)) 65536))
      (Nat.mul (unit (n+n)) 65536) = true ∧
    tight (unit (n+n)) (mixedBudget n a b u v p q) = pack (n+n) (exactC n a b u v p q) := by
  let F := fun k => 65536 + upperC n a b u v k - lowerC n a b u v p q k
  have he (k) := (left.force right hc k).1
  have flo (k) : 65536≤F k := by unfold F; have := he k; omega
  have hi (k) : upperC n a b u v k≤242 := by
    have h1 := cv_le left.ba right.ba k
    have h2 := cv_le (left.ba.interB u) (right.ba.interB v) k
    unfold upperC; omega
  have fhi (k) : F k<B := by unfold F B; have := hi k; omega
  have ef : mixedBudget n a b u v p q = pack (n+n) F := by
    have ap := (Word.of left.ba).diff (Word.of left.bp) left.le
    have bq := (Word.of right.ba).diff (Word.of right.bp) right.le
    have au := (Word.of left.ba).inter (Word.of left.bu)
    have bv := (Word.of right.ba).inter (Word.of right.bu)
    unfold mixedBudget mixedGap
    try dsimp only
    rw [ap.val,bq.val,au.val,bv.val]
    change unit (n+n)*65536 +
      (pack n a*pack n b + pack n (interB a u)*pack n (interB b v)) -
      (pack n u*pack n v + pack n (diffB a p)*pack n (diffB b q)) = _
    rw [unit_mul,pack_mul,pack_mul,pack_mul,pack_mul,pack_add,pack_add,pack_add]
    exact pack_sub (fun k _ => (he k).trans (Nat.le_add_left _ _))
  rw [ef]
  constructor
  · rw [Nat.beq_eq]
    change Nat.land _ (unit (n+n)*65536) = unit (n+n)*65536
    rw [unit_mul, pack_land (fun k _ => fhi k) (fun _ _ => by decide)]
    exact pack_eq (fun k _ => land_hi _ (flo k) (fhi k))
  · change unit (n+n) - Nat.land (unit (n+n)) (Nat.shiftRight (pack _ F - unit _) 16) = _
    rw [hiBit]
    have aux : pack (n+n) F - unit (n+n) = pack (n+n) (fun k => F k-1) := by
      rw [unit_pack, pack_sub (fun k _ => by have := flo k; omega)]
    rw [aux, unit_pack]
    have hval (k : ℕ) (hk : k ≤ n+n) :
        dig (pack (n+n) (fun j => F j-1)) k = F k-1 :=
      dig_pack (fun j _ => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (fhi j)) hk
    rw [pack_sub (fun j hj => by
      rw [hval j hj]
      have := fhi j
      unfold B at this
      omega)]
    apply pack_eq
    intro k hk
    rw [hval k hk]
    unfold exactC F
    have := he k
    have := hi k
    split <;> omega

end GZ02

namespace GZ02

def exc (x f : ℕ) (u : ℕ→ℕ) := interB (high x f) (invB u)
def Positive (f g t : ℕ) := ∀ i<16, t.testBit i=true ↔ col f i=1 ∧ col g i=0

lemma posAU : Positive 0xff00 0xcccc 0x3300 := by intro i hi; interval_cases i <;> decide
lemma posDV : Positive 0xf0f0 0xaaaa 0x5050 := by intro i hi; interval_cases i <;> decide
lemma posUA : Positive 0xcccc 0xff00 0xcc := by intro i hi; interval_cases i <;> decide
lemma posVD : Positive 0xaaaa 0xf0f0 0xa0a := by intro i hi; interval_cases i <;> decide
lemma twinAU : Twin 0x3300 0x5050 := by intro i hi; interval_cases i <;> decide
lemma twinUA : Twin 0xcc 0xa0a := by intro i hi; interval_cases i <;> decide

variable {n m i j k r f g f' g' t x c c' : ℕ} {a b u v p q s l w z : ℕ → ℕ}

lemma exc_packed (hu : Bits n u) (x f) :
    Nat.land (pack n (high x f)) (Nat.sub (unit n) (pack n u)) = pack n (exc x f u) :=
  ((Word.of (high_bit n x f)).inter (Word.of hu).inv).val

lemma Grid.side (gx : Grid n x) (kx : Keeps n x z) (tr : Trace n m z)
    (hu : Bits n u) (lo : LE n u (col g ∘ z)) (pos : Positive f g t) :
    Side n (high x f) u (exc x t u) (col f ∘ z) (col g ∘ z) := by
  have h := high_bit n x t
  refine ⟨high_bit _ _ _,hu,h.interB _,fun _ _ => col_le _ _,fun _ _ => col_le _ _,?_⟩
  intro i hi
  have e : exc x t u i=1 ↔ high x t i=1 ∧ u i=0 := by
    unfold exc
    rw [inter_one h (inv_bit n u) hi]
    unfold invB
    omega
  have hi' := kx.hi f i hi
  have lo' := lo i hi
  refine ⟨hi',lo',?_,fun he => (e.mp he).2,?_⟩
  · by_cases he : exc x t u i=1
    · obtain ⟨r,hr,hb⟩ := (high_iff _ _ _).mp (e.mp he).1
      have q := ((pos _ (gx.has_bound hi hr)).mp hb).1
      have hf : f.testBit r = true := by unfold col at q; split at q <;> simp_all
      exact he.le.trans ((high_iff _ _ _).mpr ⟨_,hr,hf⟩).ge
    · have := (h.interB (invB u)) i hi
      change exc x t u i ≤ 1 at this
      omega
  · intro e1 e2
    exact e.mpr ⟨(high_iff _ _ _).mpr ⟨_,kx i hi,(pos _ (tr.bound i hi)).mpr ⟨e1,e2⟩⟩,by omega⟩

lemma mixedMask_clear (tr : Trace n m z) (hs : Bits (n+n) s)
    (ha : Bits n a) (hu : Bits n u) (hp : Bits n p) (hl : Bits n l) (hle : LE n p a)
    (hf : f≤65535) (hg : g≤65535) (neg : NegPair c f) (hi : i≤n)
    (flags : (onFlag n s a u p l i=1 → col c (z i)=1) ∧
      (offFlag n s a u p i=1 → col g (z i)=0)) :
    ¬Has (mixedMask n s a u p l f g) i (z i) := by
  rw [mixedMask_read tr.small hs ha hu hp hl hle hf hg hi]
  rintro (⟨h,he⟩|⟨h,he⟩)
  · have hq := flags.1 h
    rw [neg _ (tr.bound _ hi)] at he
    cases e : c.testBit (z i) <;> simp [e,col] at hq he
  · have hq := flags.2 h
    simp [col,he] at hq

lemma mixed_clean (tr : Trace n m z)
    (left : Side n a u p (col c ∘ z) (col g ∘ z))
    (right : Side n b v q (col c' ∘ z) (col g' ∘ z))
    (hl : Bits n l) (hw : Bits n w) (ra : Rev n a b) (ru : Rev n u v)
    (rp : Rev n p q) (rl : Rev n l w)
    (lo : LE n l (col c ∘ z)) (lo' : LE n w (col c' ∘ z))
    (hc : ∀ k, cv n n (col c ∘ z) (col c' ∘ z) k=cv n n (col g ∘ z) (col g' ∘ z) k)
    (hf : f≤65535) (hg : g≤65535) (hf' : f'≤65535) (hg' : g'≤65535)
    (tf : Twin f f') (tg : Twin g g') (neg : NegPair c f) (neg' : NegPair c' f') :
    Without n z (Nat.lor
      (mixedMask n (exactC n a b u v p q) a u p l f g)
      (mixedMask n (exactC n a b u v p q) b v q w f' g')) := by
  have hs := exactC_bit n a b u v p q
  have rs := ra.exactC ru rp
  constructor
  · intro i hi t ht
    rw [has_lor,has_lor,mixedMask_flip tr.small hs left right hl hw rs ra ru rp rl
      hf hg hf' hg' tf tg hi ht,
      mixedMask_flip tr.small hs right left hw hl rs ra.symm ru.symm rp.symm rl.symm
      hf' hg' hf hg tf.rev tg.rev hi ht,or_comm]
  · intro i hi
    have hc' (k) : cv n n (col c' ∘ z) (col c ∘ z) k=cv n n (col g' ∘ z) (col g ∘ z) k := by
      rw [cv_comm n n (col c' ∘ z),cv_comm n n (col g' ∘ z),hc]
    rw [has_lor]
    exact not_or.mpr ⟨mixedMask_clear tr hs left.ba left.bu left.bp hl left.le hf hg neg hi
        (left.flags right ra ru rp hl lo hc rfl hi),
      mixedMask_clear tr hs right.ba right.bu right.bp hw right.le hf' hg' neg' hi
        (right.flags left ra.symm ru.symm rp.symm hw lo' hc' (exactC_comm _ _ _ _ _ _ _).symm hi)⟩

end GZ02

namespace GZ02

/-- The two reflected masks occupy bits 0 and 8 of each 17-bit digit. -/
def duo (a b : ℕ → ℕ) (i : ℕ) := a i + b i * 256

structure Duo (n : ℕ) (a b : ℕ → ℕ) (x : ℕ) : Prop where
  left : Bits n a
  right : Bits n b
  eq : x = pack n (duo a b)

section
variable {n x y : ℕ} {a b u v p q l w s : ℕ → ℕ}

lemma Duo.fits (h : Duo n a b x) : Fits n (duo a b) := by
  intro i hi
  have := h.left i hi
  have := h.right i hi
  unfold duo B
  omega

lemma Duo.of (ha : Bits n a) (hb : Bits n b) :
    Duo n a b (joint (pack n a) (pack n b)) := by
  refine ⟨ha,hb,?_⟩
  change pack n a + pack n b * 256=_
  rw [pack_scale,pack_add]
  rfl

lemma Duo.inter (h : Duo n a b x) (g : Duo n u v y) :
    Duo n (interB a u) (interB b v) (Nat.land x y) := by
  refine ⟨h.left.interB _, h.right.interB _,?_⟩
  rw [h.eq,g.eq,pack_land h.fits g.fits]
  apply pack_eq
  intro i hi
  have := h.left i hi
  have := h.right i hi
  have := g.left i hi
  have := g.right i hi
  unfold duo interB
  interval_cases a i <;> interval_cases b i <;> interval_cases u i <;> interval_cases v i <;> decide

lemma Duo.union (h : Duo n a b x) (g : Duo n u v y) :
    Duo n (unionB a u) (unionB b v) (Nat.lor x y) := by
  refine ⟨h.left.unionB g.left,h.right.unionB g.right,?_⟩
  rw [h.eq,g.eq,pack_lor h.fits g.fits]
  apply pack_eq
  intro i hi
  have := h.left i hi
  have := h.right i hi
  have := g.left i hi
  have := g.right i hi
  unfold duo unionB
  interval_cases a i <;> interval_cases b i <;> interval_cases u i <;> interval_cases v i <;> decide

lemma Duo.diff (h : Duo n a b x) (g : Duo n u v y) (hu : LE n u a) (hv : LE n v b) :
    Duo n (diffB a u) (diffB b v) (Nat.sub x y) := by
  refine ⟨h.left.diffB _,h.right.diffB _,?_⟩
  change x-y=_
  rw [h.eq,g.eq,pack_sub (fun i hi => by
    have := hu i hi; have := hv i hi; unfold duo; omega)]
  apply pack_eq
  intro i hi
  have := hu i hi
  have := hv i hi
  unfold duo diffB
  omega

lemma Duo.inv (h : Duo n a b x) :
    Duo n (invB a) (invB b) (Nat.sub (Nat.mul (unit n) 257) x) := by
  have one : Duo n (fun _ => 1) (fun _ => 1) (Nat.mul (unit n) 257) :=
    ⟨fun _ _ => le_rfl, fun _ _ => le_rfl,by
      change unit n * 257 = _
      rw [unit_mul]; apply pack_eq; intro i _; simp [duo]⟩
  exact one.diff h h.left h.right

lemma Duo.mask (h : Duo n a b x) (f g : ℕ) :
    jointMask (unit n) x f g = Nat.lor (pack n a * f) (pack n b * g) := by
  have h1 : Nat.land (unit n) x = pack n a := by
    rw [unit_pack,h.eq,pack_land (fun _ _ => by decide) h.fits]
    apply pack_eq
    intro i hi
    have := h.left i hi
    have := h.right i hi
    unfold duo
    interval_cases a i <;> interval_cases b i <;> decide
  have h2 : Nat.land (Nat.mul (unit n) 256) x = pack n b * 256 := by
    change Nat.land (unit n * 256) _ = _
    rw [unit_mul,h.eq,pack_land (fun _ _ => by decide) h.fits,pack_scale]
    apply pack_eq
    intro i hi
    have := h.left i hi
    have := h.right i hi
    unfold duo
    interval_cases a i <;> interval_cases b i <;> decide
  unfold jointMask
  rw [h1,h2]
  have : Nat.shiftRight (pack n b * 256) 8 = pack n b := by
    change (pack n b * 256) >>> 8 = _
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel _ (by decide : 0<256)
  rw [this]
  rfl

lemma offset_mask (x n i : ℕ) :
    Nat.land 257 (dig (Nat.shiftRight x (17*n+7)) i) =
      Nat.land 257 (dig x (n+i) / 128) := by
  have trim (x : ℕ) : Nat.land 257 (x % 1024) = Nat.land 257 x := by
    change 257 &&& (x % 2^10) = _
    rw [← Nat.and_two_pow_sub_one_eq_mod,Nat.and_comm x,← Nat.and_assoc]
    rfl
  rw [← trim (dig _ _)]
  congr 1
  change dig (x >>> (17*n+7)) i % 1024 = _
  rw [dig, dig, Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (by decide : 1024 ∣ B),
    Nat.div_div_eq_div_mul, pow_add (2 : ℕ), ← powB, show (2:ℕ)^7 = 128 by rfl,
    mul_right_comm, ← pow_add, ← Nat.div_div_eq_div_mul]
  exact (Nat.mod_mul_right_div_self (x/B^(n+i)) 128 1024).symm

lemma offset_bits (a b : ℕ) (ha : a≤121) (hb : b≤121) :
    Nat.land 257 ((a+b*256+32639)/128) =
    (if a=0 then 0 else 1) + (if b=0 then 0 else 1)*256 := by
  change (2^0 ||| 2^8) &&& _ = _
  rw [Nat.and_or_distrib_right,Nat.and_comm (2^0),Nat.and_comm (2^8),
    Nat.and_two_pow,Nat.and_two_pow]
  have ha' : ((a+b*256+32639)/128).testBit 0 = decide (a≠0) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,pow_zero,Nat.div_one]
    omega
  have hb' : ((a+b*256+32639)/128).testBit 8 = decide (b≠0) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,show (2:ℕ)^8 = 256 by decide]
    omega
  rw [ha',hb']
  by_cases a0 : a=0 <;> by_cases b0 : b=0 <;> simp [a0,b0]

lemma Duo.touching (h : Duo n a b x) (hn : n ≤ 120) (hs : Bits (n+n) s) :
    Duo n (mark n s a) (mark n s b)
      (together (unit n) (17*n+7) (unit (n+(n+n))*32639) (pack (n+n) s) x) := by
  refine ⟨mark_bits _ _ _,mark_bits _ _ _,?_⟩
  let F := cv n (n+n) a s
  let G := cv n (n+n) b s
  let H := fun i => F i + G i * 256 + 32639
  have hf (i) : F i ≤ 121 := by
    have := cv_le h.left hs i
    unfold F
    omega
  have hg (i) : G i ≤ 121 := by
    have := cv_le h.right hs i
    unfold G
    omega
  have hh : Fits (n+(n+n)) H := by
    intro i _
    have := hf i
    have := hg i
    unfold H B
    omega
  have ep : x*pack (n+n) s + unit (n+(n+n))*32639 = pack (n+(n+n)) H := by
    have hx : x = pack n a + pack n b * 256 := by
      rw [h.eq,pack_scale,pack_add]; rfl
    rw [hx,add_mul,mul_right_comm (pack n b),pack_mul,pack_mul,pack_scale,
      unit_mul,pack_add,pack_add]
  change Nat.land (unit n * 257)
    (Nat.shiftRight (x*pack (n+n) s + unit (n+(n+n))*32639) _) = _
  rw [ep,unit_mul,pack_land_any (fun _ _ => by decide)]
  apply pack_eq
  intro i hi
  rw [offset_mask,dig_pack hh (by omega)]
  exact offset_bits _ _ (hf _) (hg _)

end

set_option maxHeartbeats 1800000 in
lemma togetherBan_eq {n : ℕ} {s a b u v p q l w x d y e : ℕ → ℕ}
    (hn : n ≤ 120) (hs : Bits (n+n) s)
    (left : Side n a u p x y) (right : Side n b v q d e)
    (hl : Bits n l) (hw : Bits n w) (f g f' g' : ℕ) :
    togetherBan (unit n) (17*n + 7) (unit (n+(n+n))*32639)
      (pack (n+n) s) (pack n a) (pack n b) (pack n u) (pack n v)
      (pack n p) (pack n q) (pack n l) (pack n w) f g f' g' =
    Nat.lor (mixedMask n s a u p l f g) (mixedMask n s b v q w f' g') := by
  have wa := Duo.of left.ba right.ba
  have wu := Duo.of left.bu right.bu
  have wp := Duo.of left.bp right.bp
  have wl := Duo.of hl hw
  have wr := wa.inter wu
  have h := wp.inter ((wa.diff wp left.le right.le).touching hn hs)
  have h1 := wl.union (h.union
    ((wa.inter (wp.touching hn hs)).union (wr.inter (wr.touching hn hs))))
  have h2 := (wu.inv.inter ((wa.inv.inter (wr.touching hn hs)).union
    ((wu.diff wr (interB_le n a u) (interB_le n b v)).touching hn hs))).union h
  rw [mixedMask_eq hn hs left.ba left.bu left.bp hl left.le,
      mixedMask_eq hn hs right.ba right.bu right.bp hw right.le]
  unfold togetherBan
  try dsimp only
  rw [h1.mask,h2.mask]
  have perm (a b c d : ℕ) :
      Nat.lor (Nat.lor a b) (Nat.lor c d) = Nat.lor (Nat.lor a c) (Nat.lor b d) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [bit_lor]
    ac_rfl
  exact perm _ _ _ _


variable {n m x y t f g g' : ℕ} {z a b : ℕ → ℕ}

/-- A position is compulsory if it has no alternative carrying the complementary bit. -/
lemma Grid.flatSide (gx : Grid n x) (kx : Keeps n x z) (tr : Trace n m z)
    (ng : NegPair g g') (pos : Positive f g t) :
    Side n (high x f) (invB (high x g')) (high x t) (col f ∘ z) (col g ∘ z) := by
  refine ⟨high_bit _ _ _,inv_bit _ _,high_bit _ _ _,fun _ _ => col_le _ _,fun _ _ => col_le _ _,?_⟩
  intro i hi
  have yes {r : ℕ} (hr : Has x i r) (h0 : col g r=0) : invB (high x g') i=0 := by
    have hn : g'.testBit r = true := by
      rw [ng _ (gx.has_bound hi hr)]
      unfold col at h0
      cases h : g.testBit r <;> simp [h] at h0 ⊢
    unfold invB
    rw [(high_iff _ _ _).mpr ⟨r,hr,hn⟩]
  have ht (h : high x t i=1) : high x f i=1 ∧ invB (high x g') i=0 := by
    obtain ⟨r,hr,hb⟩ := (high_iff _ _ _).mp h
    obtain ⟨hf,hg⟩ := (pos _ (gx.has_bound hi hr)).mp hb
    refine ⟨(high_iff _ _ _).mpr ⟨r,hr,?_⟩,yes hr hg⟩
    unfold col at hf
    cases h : f.testBit r <;> simp [h] at hf ⊢
  refine ⟨kx.hi f i hi,?_,?_,fun h => (ht h).2,?_⟩
  · by_cases he : col g (z i)=0
    · rw [yes (kx _ hi) he]; exact Nat.zero_le _
    · have := inv_bit n (high x g') i hi
      change _ ≤ col g (z i)
      omega
  · have := high_bit n x t i hi
    by_cases e : high x t i=1
    · rw [e,(ht e).1]
    · omega
  · intro e1 e2
    exact (high_iff _ _ _).mpr ⟨_,kx i hi,(pos _ (tr.bound i hi)).mpr ⟨e1,e2⟩⟩

def requireAll (n m : ℕ) (a : ℕ → ℕ) := if size n a=m then a else (fun _ => 0)

lemma require_bit (ha : Bits n a) (m) : Bits n (requireAll n m a) := by
  unfold requireAll
  split
  · exact ha
  · exact fun _ _ => Nat.zero_le _

lemma require_rev (hr : Rev n a b) (m) :
    Rev n (requireAll n m a) (requireAll n m b) := by
  unfold requireAll
  rw [hr.size_eq]
  split
  · exact hr
  · exact fun _ _ => rfl

lemma require_le {c : ℕ → ℕ} (ha : LE n c a) (hc : m ≤ size n c) :
    LE n (requireAll n m a) c := by
  unfold requireAll
  split
  · next e => exact fun _ hi => (ha.eq_of_size (e.le.trans hc) hi).ge
  · exact fun _ _ => Nat.zero_le _

lemma pack_nil (n) : pack n (fun _ => 0) = 0 := by simp [pack]

lemma require_pack (hn : n≤120) (ha : Bits n a) (m) :
    (bif Nat.beq (Nat.mod (pack n a) 131071) m then pack n a else 0) =
      pack n (requireAll n m a) := by
  change (bif Nat.beq (pack n a % 131071) m then _ else _) = _
  rw [ha.mod_eq hn]
  unfold requireAll
  split
  · next he => rw [Nat.beq_eq.mpr he]; rfl
  · next he =>
    rw [show Nat.beq (size n a) m = false from
      Bool.eq_false_iff.mpr fun h => he (Nat.beq_eq.mp h), pack_nil]
    rfl

set_option maxHeartbeats 2000000 in
lemma frontier_ok (h : Trace n m z) (gx : Grid n x) (kx : Keeps n x z) :
    Red n z x (frontier n m x) := by
  have left := gx.flatSide kx h negU posAU
  have right := gx.flatSide kx h negV posDV
  have sc := mixed_clean h left right (require_bit left.ba m) (require_bit right.ba m)
    (gx.high_rev twinA) (gx.high_rev twinNU).invB (gx.high_rev twinAU)
    (require_rev (gx.high_rev twinA) m) (require_le (kx.hi _) h.cardA)
    (require_le (kx.hi _) h.cardD) h.corr (by decide : 0xff≤65535) (by decide)
    (by decide : 0xf0f≤65535) (by decide) twinNA twinU negA negD
  have out := sc.reduce gx kx
  have h1 := mixedBudget_ok h.small left right h.corr
  have failA : Nat.blt (Nat.mod (pack n (high x 0xff00)) 131071) m = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq, Nat.blt_eq]
    change ¬ pack n (high x 0xff00) % 131071 < m
    rw [left.ba.mod_eq h.small]
    exact Nat.not_lt.mpr (h.cardA.trans (kx.hi _).size_le)
  have nzo := out.grid.nz out.keeps
  unfold frontier
  try dsimp only
  rw [gx.high_pack (by decide : 0xff00 ≤ 65535), failA, gx.high_pack (by decide : 0xf0f0 ≤ 65535),
    gx.high_pack (by decide : 0x3333 ≤ 65535), gx.high_pack (by decide : 0x5555 ≤ 65535),
    gx.high_pack (by decide : 0x3300 ≤ 65535), gx.high_pack (by decide : 0x5050 ≤ 65535)]
  rw [((Word.of (high_bit n x 0x3333)).inv).val, ((Word.of (high_bit n x 0x5555)).inv).val]
  unfold mixedBudget at h1
  erw [h1.1]
  try dsimp only
  erw [h1.2, require_pack h.small left.ba m, require_pack h.small right.ba m]
  erw [togetherBan_eq h.small (exactC_bit _ _ _ _ _ _ _) left right
    (require_bit left.ba m) (require_bit right.ba m)]
  erw [nzo]
  rw [show Nat.beq (unit n) (unit n) = true from Nat.beq_eq.mpr rfl]
  exact out

set_option maxHeartbeats 2000000 in
lemma rear_ok (h : Trace n m z) (gx : Grid n x) (kx : Keeps n x z) :
    Red n z x (rear n m x) := by
  have left := gx.flatSide kx h negA posUA
  have right := gx.flatSide kx h negD posVD
  have nil : Bits n (fun _ => 0) := fun _ _ => Nat.zero_le _
  have sc := mixed_clean h left right nil nil
    (gx.high_rev twinU) (gx.high_rev twinNA).invB (gx.high_rev twinUA)
    (fun _ _ => rfl) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    (fun k => (h.corr k).symm) (by decide : 0x3333≤65535) (by decide)
    (by decide : 0x5555≤65535) (by decide) twinNU twinA negU negV
  have out := sc.reduce gx kx
  have h1 := mixedBudget_ok h.small left right (fun k => (h.corr k).symm)
  have nzo := out.grid.nz out.keeps
  unfold rear
  try dsimp only
  rw [gx.high_pack (by decide : 0xcccc ≤ 65535), gx.high_pack (by decide : 0xaaaa ≤ 65535),
    gx.high_pack (by decide : 0xff ≤ 65535), gx.high_pack (by decide : 0xf0f ≤ 65535),
    gx.high_pack (by decide : 0xcc ≤ 65535), gx.high_pack (by decide : 0xa0a ≤ 65535)]
  rw [((Word.of (high_bit n x 0xff)).inv).val, ((Word.of (high_bit n x 0xf0f)).inv).val]
  unfold mixedBudget at h1
  erw [h1.1]
  try dsimp only
  erw [h1.2]
  have side := togetherBan_eq h.small
    (exactC_bit n (high x 0xcccc) (high x 0xaaaa) (invB (high x 0xff)) (invB (high x 0xf0f))
      (high x 0xcc) (high x 0xa0a)) left right nil nil 0x3333 0xff00 0x5555 0xf0f0
  rw [pack_nil] at side
  erw [side,nzo]
  rw [show Nat.beq (unit n) (unit n) = true from Nat.beq_eq.mpr rfl]
  exact out

lemma Red.before {u} (r : Red n z x y) (s : Red n z y u) : Red n z x u :=
  ⟨s.grid,s.keeps,fun i hi t ht h => r.sub i hi t ht (s.sub i hi t ht h)⟩

lemma Red.nonzero (r : Red n z x y) : Nat.beq y 0 = false :=
  Bool.eq_false_iff.mpr fun e => r.keeps.ne (Nat.beq_eq.mp e)

lemma fastSieve_ok (h : Trace n m z) (gx : Grid n x) (kx : Keeps n x z) :
    Red n z x (fastSieve n m x) := by
  have r := frontier_ok h gx kx
  have s := r.before (rear_ok h r.grid r.keeps)
  unfold fastSieve
  rw [sweepA_eq,sweepU_eq]
  try dsimp only
  simp only [r.nonzero,s.nonzero,Bool.cond_false,Bool.cond_eq_ite,Bool.false_eq_true,ite_false]
  split
  · exact r
  · have t := s.before (frontier_ok h s.grid s.keeps)
    simp only [t.nonzero,Bool.false_eq_true,ite_false]
    split
    · exact s
    · exact t.before (rear_ok h t.grid t.keeps)

end GZ02
