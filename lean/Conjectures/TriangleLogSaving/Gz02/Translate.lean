import Conjectures.TriangleLogSaving.Gz02.WalkSound
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace GZ02

def offer (d k : ℕ) := dig globalL (d+k)

variable {n m i j d t x y f g : ℕ} {z : ℕ → ℕ}

lemma data : ∀ i : Fin 121, dig globalL i ≤ 1 ∧
    dig globalR (120-i.val) = dig globalL i ∧ (dig globalL i = 1 → allowed i = true) := by
  decide +kernel

lemma offer_bit (hd : d+n≤120) : Bits n (offer d) := by
  intro i hi
  exact (data ⟨d+i, by omega⟩).1

lemma offer_allowed (hd : d≤120) (h : dig globalL d=1) : allowed d=true :=
  (data ⟨d,by omega⟩).2.2 h

lemma crop_eq {u : ℕ → ℕ} (hb : Bits n u)
    (he : ∀ k≤n, dig x (d+k)=u k) : crop n d x = pack n u := by
  change Nat.land (unit n) (Nat.shiftRight x (17*d)) = _
  rw [unit_pack, pack_land_any (fun _ _ => by decide)]
  apply pack_eq
  intro k hk
  rw [dig_shr, he _ hk]
  rcases Nat.eq_zero_or_pos (u k) with h|h
  · rw [h]; rfl
  · rw [show u k=1 by have := hb _ hk; omega]; rfl

lemma leftB_eq (hd : d+n≤120) : leftB n d = pack n (offer d) :=
  crop_eq (offer_bit hd) fun _ _ => rfl

lemma rightB_eq (hd : d+n≤120) : rightB n d = pack n (rev n (offer d)) := by
  apply crop_eq (u:=rev n (offer d)) (fun k _ => offer_bit hd (n-k) (by omega))
  intro k hk
  change dig globalR (120-(n+d)+k) = dig globalL (d+(n-k))
  rw [show 120-(n+d)+k = 120-(d+(n-k)) by omega]
  exact (data ⟨d+(n-k),by omega⟩).2.1

lemma all_true (ht : t<16) : (65535:ℕ).testBit t=true :=
  (Nat.testBit_two_pow_sub_one 16 t).trans (decide_eq_true ht)

lemma all_grid (n : ℕ) : Grid n (unit n * 65535) := by
  rw [unit_mul]
  have hb : Fits n (fun _ => 65535) := fun _ _ => by exact (show 65535<B by decide)
  refine ⟨pack_lt hb,?_,?_⟩
  · intro i hi
    rw [dig_pack hb hi]
    decide
  · intro i hi t ht
    rw [dig_pack hb hi, dig_pack hb (by omega : n-i≤n), all_true ht, all_true (flip_lt ht)]

lemma region_ok (w : Trace n m z) (hd : d+n≤120) (hs : LE n (A ∘ z) (offer d)) :
    Red n z (unit n * 65535) (region n d) := by
  let p := fun k => 1-offer d k
  let q := rev n p
  have bp : Bits n p := by intro i _; unfold p; omega
  have bq : Bits n q := fun i _ => bp (n-i) (by omega)
  have hp : unit n - leftB n d = pack n p := by
    rw [unit_pack,leftB_eq hd,pack_sub (offer_bit hd)]
  have hq : unit n - rightB n d = pack n q := by
    rw [unit_pack,rightB_eq hd,
      pack_sub (g:=rev n (offer d)) (fun i _ => offer_bit hd (n-i) (by omega) : LE n (rev n (offer d)) (fun _=>1))]
    rfl
  have hy : Without n z (Nat.lor (pack n p * 0xff00) (pack n q * 0xf0f0)) := by
    constructor
    · intro i hi t ht
      rw [has_lor, has_lor, mask_lit bp (by decide) hi, mask_lit bq (by decide) hi,
        mask_lit bp (by decide) (by omega : n-i≤n), mask_lit bq (by decide) (by omega : n-i≤n),
        twinA _ ht, twinA.rev _ ht, show q (n-i)=p i by simp [q,rev,Nat.sub_sub_self hi]]
      exact or_comm
    · intro i hi
      rw [has_lor,mask_lit bp (by decide) hi,mask_lit bq (by decide) hi]
      rintro (⟨h,h'⟩|⟨h,h'⟩)
      · have t := hs _ hi
        simp only [Function.comp_apply, A,col,h', ↓reduceIte] at t
        unfold p at h; omega
      · have t := hs (n-i) (by omega)
        simp only [Function.comp_apply,w.symm _ hi,A_flip (w.bound _ hi),D,col,h',↓reduceIte] at t
        unfold q rev p at h; omega
  change Red _ _ _ (cut (unit n*65535)
    (Nat.lor ((unit n-leftB n d)*0xff00) ((unit n-rightB n d)*0xf0f0)))
  rw [hp,hq]
  exact hy.reduce (all_grid n)
    (fun i hi => (has_unit_mul hi (by decide)).mpr (all_true (w.bound _ hi)))

lemma anchors_ok (w : Trace n m z) (hd : d+n≤120) (hs : LE n (A ∘ z) (offer d))
    (h0 : z 0=15) :
    Grid n (anchors n d) ∧ Keeps n (anchors n d) z ∧ Knows n (anchors n d) z 1 Iu := by
  have rg := region_ok w hd hs
  have tw : Twin 0x8000 0x8000 := by intro t ht; interval_cases t <;> decide
  have g : Grid n (pin n 0 (region n d) 0x8000 0x8000) :=
    rg.grid.clip_ok (Nat.zero_le _) (by decide) (by decide) tw
  have k : Keeps n (pin n 0 (region n d) 0x8000 0x8000) z :=
    keep_clip rg.keeps w.bound w.symm (Nat.zero_le _) (by decide) (by decide) tw (by rw [h0]; decide)
  have kn : Knows n (pin n 0 (region n d) 0x8000 0x8000) z 1 Iu := by
    intro i hi hin t ht e
    have h := ((has_land _ _ _ _).mp e).2
    have h' := ((has_clip (Nat.zero_le _) hin ht (by decide) (by decide)).mp h).1 (by omega)
    rw [show i=0 by omega,h0]
    interval_cases t <;> first | rfl | contradiction
  unfold anchors
  cases he : Nat.beq (Nat.mod n 2) 0 with
  | false => exact ⟨g,k,kn⟩
  | true =>
    have hmid : n % 2 = 0 := Nat.beq_eq.mp he
    have tw' : Twin 0x9009 0x9009 := by intro t ht; interval_cases t <;> decide
    have hm : n/2≤n := by omega
    have h0' : (0x9009:ℕ).testBit (z (n/2))=true := by
      have ht := w.bound _ hm
      have h := w.symm _ hm
      rw [show n-n/2=n/2 by omega] at h
      generalize z (n/2) = t at *
      interval_cases t <;> first | rfl | contradiction
    exact ⟨g.clip_ok hm (by decide) (by decide) tw',
      keep_clip k w.bound w.symm hm (by decide) (by decide) tw' h0',
      kn.sub (fun i _ t _ h => ((has_land _ _ _ _).mp h).1)⟩

end GZ02

namespace GZ02

variable {n m i j k d t x y f g u v a b e : ℕ} {z : ℕ → ℕ} {F : ℕ → ℤ}

lemma strip_bit (hk : 0<k) (hf : f<65536) (ht : t<16) :
    Has (unit (k-1) * Nat.xor 65535 f) i t ↔ i<k ∧ ¬f.testBit t=true := by
  by_cases hi : i<k
  · rw [has_unit_mul (show i≤k-1 by omega)
      ((comp_mask hf).trans (by decide : 65536<B))]
    change (65535 ^^^ f).testBit t = _ ↔ _
    rw [Nat.testBit_xor, all_true ht]
    cases f.testBit t <;> simp [hi]
  · rw [Has,unit_mul,dig_large (fun _ _ => (comp_mask hf).trans (by decide : 65536<B))
      (show k-1<i by omega)]
    simp [hi]

lemma strip_rev (hk : 0<k) (hk' : k≤n) (hf : f<65536) (ht : t<16) (hi : i≤n) :
    Has (Nat.shiftLeft (unit (k-1) * Nat.xor 65535 f) (17*(n+1-k))) i t ↔
      n-i<k ∧ ¬f.testBit t=true := by
  rw [Has.abs (by omega)]
  change (_ <<< (17*(n+1-k))).testBit _ = _ ↔ _
  rw [Nat.testBit_shiftLeft]
  by_cases hh : n-i<k
  · rw [show t+17*i-17*(n+1-k) = t+17*(i-(n+1-k)) by omega]
    simp only [show t+17*i≥17*(n+1-k) by omega,decide_true,Bool.true_and,
      ←Has.abs (by omega : t<17),strip_bit hk hf ht,hh,show i-(n+1-k)<k by omega]
  · simp [show ¬ t+17*i≥17*(n+1-k) by omega,hh]

lemma has_lock (hk : 0<k) (hk' : k≤n) (hf : f<65536) (hg : g<65536)
    (ht : t<16) (hi : i≤n) :
    Has (lock n x k f g) i t ↔ Has x i t ∧
      (i<k → f.testBit t=true) ∧ (n-i<k → g.testBit t=true) := by
  change Has (cut x (Nat.lor (unit (k-1)*Nat.xor 65535 f)
    (Nat.shiftLeft (unit (k-1)*Nat.xor 65535 g) (17*(n+1-k))))) i t ↔ _
  rw [has_cut,has_lor,strip_bit hk hf ht,strip_rev hk hk' hg ht hi,not_or]
  grind

lemma fixed (w : Trace n m z) (gx : Grid n x) (kx : Keeps n x z)
    (hk : 0<k) (hk' : k≤n) (h0 : ∀ i<k, F (z i)=0)
    (s : Selects f g F 0) (p : Selects u v F (F (z k))) :
    Red n z x (fixAt n x k f g u v) ∧ Knows n (fixAt n x k f g u v) z (k+1) F := by
  have gl : Grid n (lock n x k f g) := by
    apply gx.tighten (y:=lock n x k f g) (cut_le _ _) (fun i _ => by unfold lock; rw [dig_cut]; exact cut_le _ _)
    intro i hi t ht
    rw [has_lock hk hk' s.bound s.bound' ht hi,
      has_lock hk hk' s.bound s.bound' (flip_lt ht) (by omega : n-i≤n),
      gx.has_flip hi ht,s.twins _ ht,s.twins.rev _ ht,Nat.sub_sub_self hi]
    exact and_congr_right' and_comm
  have kl : Keeps n (lock n x k f g) z := by
    intro i hi
    rw [has_lock hk hk' s.bound s.bound' (w.bound _ hi) hi]
    refine ⟨kx i hi,fun h => (s.read _ (w.bound _ hi)).mpr (h0 i h), fun h => ?_⟩
    rw [s.twins.rev _ (w.bound _ hi),←w.symm i hi]
    exact (s.read _ (w.bound _ (by omega))).mpr (h0 _ h)
  have kn : Knows n (lock n x k f g) z k F := by
    intro i hi hin t ht h
    rw [h0 _ hi]
    exact (s.read t ht).mp (((has_lock hk hk' s.bound s.bound' ht hin).mp h).2.1 hi)
  have rd := p.filter w hk' gl kl
  exact ⟨⟨rd.grid,rd.keeps,rd.sub.trans (fun i _ t _ h => ((has_cut _ _ _ _).mp h).1)⟩,
    kn.more hk' p⟩

lemma initial (par : Params n m i j a b e z) (hd : d+n≤120)
    (hs : LE n (A ∘ z) (offer d)) (h0 : z 0=15) :
    Window n i j 1 (init n d i j a b e) z := by
  have w := par.tr
  have h := par.hd
  obtain ⟨g,k,kn⟩ := anchors_ok w hd hs h0
  have sp : Selects (pd 1) (pr 1) P 0 := selP (by decide : 1≤2)
  have sq : Selects (qd 1) (qr 1) Q 0 := selQ (by decide : 1≤2)
  have sc : Selects (cd 2) (cd 2) C 0 := selC (by decide : 2≤4)
  have pc := par.codeP
  have qc := par.codeQ
  have ec : 3-e=cval (z (i+j)) := by
    have := par.codeE
    have := cval_int (z (i+j))
    omega
  unfold init
  rw [pc,qc]
  have ee : Nat.sub 3 e = cval (z (i+j)) := ec
  rw [ee]
  obtain ⟨rp,kp⟩ := fixed w g k h.posI h.limI h.initP sp (selP_at (z i))
  obtain ⟨rq,kq⟩ := fixed w rp.grid rp.keeps h.posJ h.limJ h.initQ sq (selQ_at (z j))
  have ij := (h.atC w).1
  obtain ⟨rc,kc⟩ := fixed w rq.grid rq.keeps (by have := h.posI; omega : 0<i+j) ij
    (fun a ha => h.early w (by omega) ha) sc (selC_at (z (i+j)))
  exact ⟨rc.grid,rc.keeps,kn.sub ((rc.sub.trans rq.sub).trans rp.sub),
    kp.sub (rc.sub.trans rq.sub),kq.sub rc.sub,kc⟩

lemma signs_ok (h : Head n z i j) (w : Trace n m z) :
    ∃ p<2, ∃ q<2, Params n m i j (2*p) (2*q) (cross (2*p) (2*q)) z := by
  have hp : ∃ p<2, 2*p=pval (z i) := by
    have h1 := h.pi
    have h2 := pval_int (z i)
    have h3 := pval_le (z i)
    by_cases hh : pval (z i)=0
    · exact ⟨0,by decide,by omega⟩
    · exact ⟨1,by decide,by omega⟩
  have hq : ∃ q<2, 2*q=qval (z j) := by
    have h1 := h.qj
    have h2 := qval_int (z j)
    have h3 := qval_le (z j)
    by_cases hh : qval (z j)=0
    · exact ⟨0,by decide,by omega⟩
    · exact ⟨1,by decide,by omega⟩
  obtain ⟨p,hp,ep⟩ := hp
  obtain ⟨q,hq,eq⟩ := hq
  refine ⟨p,hp,q,hq,w,h,ep,eq,?_⟩
  rw [(h.atC w).2,show P (z i)=2*(p:ℤ)-1 by have := pval_int (z i); omega,
    show Q (z j)=2*(q:ℤ)-1 by have := qval_int (z j); omega]
  interval_cases p <;> interval_cases q <;> decide

end GZ02

namespace GZ02

def Falls (bits : ℕ) (p : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∃ idx < 2^bits, ∀ code lo hi, lo≤idx → idx<hi → p code lo hi = true → False

variable {n i j a b k d x y r s bits : ℕ} {z : ℕ → ℕ}
    {p q : ℕ → ℕ → Bool} {job : ℕ → ℕ → ℕ → ℕ → Bool}

lemma each_ok {g : ℕ → Bool} (h : each g n = true) (hk : k<n) : g k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [each,Bool.and_eq_true] at h
    by_cases he : k=n
    · exact he ▸ h.1
    · exact ih h.2 (by omega)

lemma falls_scan (hk : k<s) (hr : k<2^r) (f : Falls bits (fun code => job code k)) :
    Falls (bits+r) (fun code l h => scan s bits l h (job code)) := by
  obtain ⟨idx,hidx,bad⟩ := f
  let base := k*2^bits
  have he : base+2^bits=(k+1)*2^bits := by rw [Nat.succ_mul]
  refine ⟨base+idx,?_,?_⟩
  · rw [pow_add,mul_comm]
    exact lt_of_lt_of_le ((Nat.add_lt_add_left hidx base).trans_eq he) (Nat.mul_le_mul_right _ hr)
  · intro code lo hi hlo hhi h
    have hv : skip bits k lo hi (job code k)=true := each_ok h hk
    have e1 : Nat.shiftLeft k bits = base := Nat.shiftLeft_eq _ _
    have e2 : Nat.shiftLeft 1 bits = 2^bits := by
      change 1 <<< bits = _
      rw [Nat.shiftLeft_eq,one_mul]
    have e3 : Nat.ble hi base = false := Bool.eq_false_iff.mpr fun e => by
      have := Nat.ble_eq.mp e; omega
    have e4 : Nat.ble (Nat.add base (2^bits)) lo = false := Bool.eq_false_iff.mpr fun e => by
      have : base+2^bits≤lo := Nat.ble_eq.mp e; omega
    unfold skip at hv
    dsimp only at hv
    rw [e1,e2,e3,e4] at hv
    exact bad code (lo-base) (hi-base) (by omega) (by omega) hv

lemma falls_trial (w : Params n (demand i) i j a b (cross a b) z)
    (hd : d+n≤120) (hs : LE n (A ∘ z) (offer d)) (h0 : z 0=15) :
    Falls 600 (fun code => trial code n d i j a b) := by
  have W := initial w hd hs h0
  have ij := (w.hd.atC w.tr).1
  obtain ⟨idx,hidx,_,bad⟩ :=
    W.path w (by decide) (d:=n-(i+j)) (by omega)
  have nz' := Nat.beq_eq.mpr (W.grid.nz W.keeps)
  change idx < 1 <<< 600 at hidx
  rw [Nat.shiftLeft_eq,one_mul] at hidx
  refine ⟨idx,hidx,?_⟩
  intro code lo hi hl hh h
  unfold trial at h
  try dsimp only at h
  rw [nz'] at h
  exact bad code lo hi hl hh h

lemma falls_signs (w : Trace n (demand i) z) (h : Head n z i j)
    (hd : d+n≤120) (hs : LE n (A ∘ z) (offer d)) (h0 : z 0=15) :
    Falls 602 (fun code => signs code n d i j) := by
  obtain ⟨p,hp,q,hq,par⟩ := signs_ok h w
  unfold signs
  refine falls_scan (r:=1) hp hp ?_
  exact falls_scan (r:=1) hq hq (falls_trial par hd hs h0)

lemma falls_depths (w : Trace n (demand i) z) (h : Head n z i j)
    (hd : d+n≤120) (hs : LE n (A ∘ z) (offer d)) (h0 : z 0=15) (hij : j<i) :
    Falls 614 (fun code => depths code n d) := by
  have h1 := h.posJ
  have h2 := h.half w
  have n1 : Nat.ble i 1=false := Bool.eq_false_iff.mpr fun e => by
    have := Nat.ble_eq.mp e; omega
  have n2 : Nat.ble n (Nat.mul 2 i)=false := Bool.eq_false_iff.mpr fun e => by
    have : n≤2*i := Nat.ble_eq.mp e; omega
  have n3 : Nat.beq j 0=false := Bool.eq_false_iff.mpr fun e => by
    have := Nat.beq_eq.mp e; omega
  have n4 : Nat.blt n (Nat.mul 2 (Nat.add i j))=false := Bool.eq_false_iff.mpr fun e => by
    have : n<2*(i+j) := Nat.blt_eq.mp e; omega
  unfold depths
  refine falls_scan (k:=i) (r:=6) (by omega) (by omega) ?_
  simp only [n1,n2,Bool.false_or,Bool.cond_false]
  refine falls_scan (r:=6) hij (by omega) ?_
  simp only [n3,n4,Bool.false_or,Bool.cond_false]
  exact falls_signs w h hd hs h0

lemma allowed_ends (w : Trace n (demand i) z) (hd : d+n≤120)
    (hs : LE n (A ∘ z) (offer d)) (h0 : z 0=15) :
    allowed d=true ∧ allowed (d+n)=true := by
  have h := hs 0 (by omega)
  have h' := hs n (by omega)
  have hz := w.symm 0 (by omega)
  rw [Nat.sub_zero,h0] at hz
  change A (z 0) ≤ dig globalL d at h
  change A (z n) ≤ dig globalL (d+n) at h'
  rw [h0] at h
  rw [hz] at h'
  exact ⟨offer_allowed (by omega) (le_antisymm (offer_bit hd 0 (by omega)) h),
    offer_allowed hd (le_antisymm (offer_bit hd n (by omega)) h')⟩

lemma demand_le (i : ℕ) : 22 ≤ demand i := le_rfl

lemma falls_check (w : Trace n (demand i) z) (h : Head n z i j)
    (hd : d+n≤120) (hs : LE n (A ∘ z) (offer d)) (h0 : z 0=15) (hij : j<i) :
    Falls 628 check := by
  obtain ⟨ad,an⟩ := allowed_ends w hd hs h0
  have hp := h.posI
  have hl := h.limI
  have ng : Nat.ble (d+n) d = false := Bool.eq_false_iff.mpr fun e => by
    have := Nat.ble_eq.mp e; omega
  have nm : Nat.blt (Nat.mod (leftB n d) 131071) 22 = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,Nat.blt_eq]
    change ¬leftB n d % 131071 < 22
    rw [leftB_eq hd, Bits.mod_eq w.small (offer_bit hd)]
    exact Nat.not_lt.mpr ((demand_le i).trans (w.cardA.trans hs.size_le))
  unfold check
  refine falls_scan (k:=d) (r:=7) (by omega) (by omega) ?_
  simp only [ad,Bool.cond_true]
  refine falls_scan (k:=d+n) (r:=7) (by omega) (by omega) ?_
  simp only [an,ng,Bool.not_true,Bool.false_or,Bool.cond_false,
    show Nat.sub (d+n) d=n from Nat.add_sub_cancel_left _ _,nm]
  exact falls_depths w h hd hs h0 hij

lemma impossible (closed : Closed 0 (2^628)) (w : Trace n (demand i) z) (h : Head n z i j)
    (hd : d+n≤120) (hs : LE n (A ∘ z) (offer d)) (h0 : z 0=15) (hij : j<i) : False := by
  obtain ⟨idx,hl,bad⟩ := falls_check w h hd hs h0 hij
  exact closed idx bad (Nat.zero_le _) hl

end GZ02

namespace GZ02
open Finset

def Here (x : ℕ) : Prop := 263≤x ∧ x≤503 ∧ x % 2=1 ∧ dig globalL ((x-263)/2)=1

instance (x : ℕ) : Decidable (Here x) := by unfold Here; infer_instance

lemma eligible_table : ∀ i j : Fin 16,
    let x := 256 + 16*i.val + j.val
    Here x ∨ ∃ t : Fin 24, (1024-x) % (t.val+2) = 0 := by
  decide +kernel

lemma eligible (x : ℕ) (hx : x ∈ (Ico 256 512).filter fun y : ℕ => (1024-y).Prime) :
    Here x := by
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  rw [mem_Ico] at hx
  have h := eligible_table ⟨(x-256)/16,by omega⟩ ⟨(x-256) % 16,by omega⟩
  dsimp only at h
  rw [show 256+16*((x-256)/16)+(x-256) % 16=x by omega] at h
  rcases h with h|⟨t,ht⟩
  · exact h
  · have := hp.eq_one_or_self_of_dvd (t.val+2) (Nat.dvd_of_mod_eq_zero ht)
    omega

def readout (S : Finset ℕ) (k : ℕ) := (S.filter fun x => x+k∈S).card

variable {n a h i k d : ℕ} {S T : Finset ℕ}

lemma odd_transfer (hs : ∀ x∈S, Here x) (at' : a∈T) (ha : a % 2=1)
    (hh : h-a≤255) (ht : T ⊆ Icc a h)
    (hr : ∀ r ∈ Icc 1 255, readout S r = readout T r) :
    ∀ x∈T, x % 2=1 := by
  intro x hx
  have he := mem_Icc.mp (ht hx)
  by_cases eq : x=a
  · exact eq.symm ▸ ha
  have hp : 0 < readout S (x-a) := by
    rw [hr _ (mem_Icc.mpr (by omega))]
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨at', by rw [Nat.add_sub_of_le he.1]; exact hx⟩⟩
  obtain ⟨y,hy⟩ := card_pos.mp hp
  have hy' := mem_filter.mp hy
  have h1 := (hs y hy'.1).2.2.1
  have h2 := (hs _ hy'.2).2.2.1
  omega

end GZ02

namespace GZ02
open Finset

def line (a n : ℕ) (S : Finset ℕ) := ∀ x∈S, ∃ k≤n, a+2*k=x
def indicator (a : ℕ) (S : Finset ℕ) (i : ℕ) := if a+2*i∈S then 1 else 0

variable {n a h i j k d : ℕ} {S T : Finset ℕ}

lemma line_of_odd (ha : a % 2=1) (hh : a+2*n=h) (ho : ∀ x∈S, x % 2=1)
    (hs : S ⊆ Icc a h) : line a n S := by
  intro x hx
  have h1 := mem_Icc.mp (hs hx)
  have h2 := ho x hx
  exact ⟨(x-a)/2,by omega,by omega⟩

lemma line.reflected (hs : line a n S) (hh : a+2*n=h) :
    line a n (S.image (fun x => a+h-x)) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨k,hk,rfl⟩ := hs y hy
  exact ⟨n-k,by omega,by omega⟩

lemma line.ieq (hs : line a n S) (hh : a+2*n=h) (hi : i≤n) :
    indicator a (S.image (fun x => a+h-x)) i = indicator a S (n-i) := by
  have hm : a+2*i∈S.image (fun x => a+h-x) ↔ a+2*(n-i)∈S := by
    rw [mem_image]
    constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨k,hk,eq⟩ := hs y hy
      rw [show a+2*(n-i)=y by omega]
      exact hy
    · exact fun h => ⟨_,h,by omega⟩
  simp only [indicator,hm]

lemma indicator_inj (hs : line a n S) (ht : line a n T)
    (he : ∀ i≤n, indicator a S i = indicator a T i) : S=T := by
  have hh (i) (hi : i≤n) : a+2*i∈S ↔ a+2*i∈T := by
    specialize he _ hi
    unfold indicator at he
    split at he <;> split at he <;> simp_all
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := hs _ hx
    exact (hh i hi).mp hx
  · intro hx
    obtain ⟨i,hi,rfl⟩ := ht _ hx
    exact (hh i hi).mpr hx

lemma indicator_bit (a : ℕ) (S : Finset ℕ) (i : ℕ) : indicator a S i≤1 := by
  unfold indicator; split <;> decide

lemma size_indicator (hs : line a n S) : size n (indicator a S) = S.card := by
  unfold size indicator
  rw [sum_boole,Nat.cast_id]
  apply card_bij (fun i _ => a+2*i)
  · exact fun i hi => (mem_filter.mp hi).2
  · intro i _ j _ e; omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := hs _ hx
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hx⟩,rfl⟩

lemma cv_indicator (hs : line a n S) (hk : k≤n) :
    cv n n (indicator a S) (rev n (indicator a S)) k = readout S (2*(n-k)) := by
  let p := fun i => i≤k ∧ a+2*i∈S ∧ a+2*i+2*(n-k)∈S
  have e : cv n n (indicator a S) (rev n (indicator a S)) k =
      ∑ i ∈ range (n+1), if p i then 1 else 0 := by
    apply sum_congr rfl
    intro i hi
    by_cases h : i≤k
    · rw [ite_eq_left (show i≤k ∧ k-i≤n by omega)]
      unfold rev indicator p
      rw [show a+2*(n-(k-i))=a+2*i+2*(n-k) by omega]
      by_cases h1 : a+2*i∈S <;> simp [h1,h]
    · rw [ite_eq_right (show ¬(i≤k ∧ k-i≤n) by omega),ite_eq_right (fun he : p i => h he.1)]
  rw [e,sum_boole,Nat.cast_id]
  apply card_bij (fun i _ => a+2*i)
  · exact fun i hi => mem_filter.mpr (mem_filter.mp hi).2.2
  · intro i _ j _ e; omega
  · intro x hx
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := hs _ hx1
    obtain ⟨j,hj,he⟩ := hs _ hx2
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hx1,hx2⟩,rfl⟩

lemma cv_mirror {f g : ℕ → ℕ} (rv : Rev n f g) (hk : n≤k) (hk' : k≤n+n) :
    cv n n f g k = cv n n f g (n+n-k) := by
  rw [←(rv.conv rv.symm) k hk',cv_comm n n g f]

lemma cv_far (n k : ℕ) (f g : ℕ → ℕ) (hk : n+n<k) : cv n n f g k=0 := by
  by_contra! he
  obtain ⟨i,hi,j,hj,e,_⟩ := cv_pos (Nat.pos_of_ne_zero he)
  omega

lemma readout_zero (S : Finset ℕ) : readout S 0=S.card := by
  simp [readout]

lemma correlate (hn : n≤120) (hs : line a n S) (ht : line a n T) (hc : S.card=T.card)
    (hr : ∀ r ∈ Icc 1 255, readout S r = readout T r) (k : ℕ) :
    cv n n (indicator a S) (rev n (indicator a S)) k =
    cv n n (indicator a T) (rev n (indicator a T)) k := by
  have aux (k : ℕ) (hk : k≤n) :
      cv n n (indicator a S) (rev n (indicator a S)) k =
      cv n n (indicator a T) (rev n (indicator a T)) k := by
    rw [cv_indicator hs hk, cv_indicator ht hk]
    by_cases e : k=n
    · simp only [e,Nat.sub_self,mul_zero,readout_zero,hc]
    · exact hr _ (mem_Icc.mpr (by omega))
  have rv (f : ℕ→ℕ) : Rev n f (rev n f) := fun i hi => by simp [rev,Nat.sub_sub_self hi]
  by_cases hk : k≤n
  · exact aux k hk
  by_cases hk' : k≤n+n
  · rw [cv_mirror (rv _) (le_of_not_ge hk) hk',cv_mirror (rv (indicator a T)) (le_of_not_ge hk) hk']
    exact aux _ (by omega)
  · rw [cv_far _ _ _ _ (by omega), cv_far _ _ _ _ (by omega)]

end GZ02

namespace GZ02
open Finset

def quad (a b u v : ℕ) := 8*a+4*b+2*u+v
def build (n a : ℕ) (S T : Finset ℕ) (k : ℕ) :=
  quad (indicator a S k) (indicator a S (n-k)) (indicator a T k) (indicator a T (n-k))

variable {n a h i j k d m x y u v : ℕ} {S T : Finset ℕ} {z : ℕ → ℕ}

lemma quad_valid (hx : x≤1) (hy : y≤1) (hu : u≤1) (hv : v≤1) :
    quad x y u v <16 ∧ A (quad x y u v)=x ∧ D (quad x y u v)=y ∧
    U (quad x y u v)=u ∧ V (quad x y u v)=v := by
  interval_cases x <;> interval_cases y <;> interval_cases u <;> interval_cases v <;> decide

lemma build_valid (n a : ℕ) (S T : Finset ℕ) (k : ℕ) :
    build n a S T k<16 ∧ A (build n a S T k)=indicator a S k ∧
    D (build n a S T k)=indicator a S (n-k) ∧ U (build n a S T k)=indicator a T k ∧
    V (build n a S T k)=indicator a T (n-k) :=
  quad_valid (indicator_bit _ _ _) (indicator_bit _ _ _) (indicator_bit _ _ _) (indicator_bit _ _ _)

lemma buildA : A ∘ build n a S T=indicator a S :=
  funext fun k => (build_valid n a S T k).2.1

lemma buildD : D ∘ build n a S T=rev n (indicator a S) :=
  funext fun k => (build_valid n a S T k).2.2.1

lemma buildU : U ∘ build n a S T=indicator a T :=
  funext fun k => (build_valid n a S T k).2.2.2.1

lemma buildV : V ∘ build n a S T=rev n (indicator a T) :=
  funext fun k => (build_valid n a S T k).2.2.2.2

lemma build_trace (hn : n≤120) (hs : line a n S) (ht : line a n T) (hc : S.card=T.card)
    (hr : ∀ r ∈ Icc 1 255, readout S r = readout T r) :
    Trace n S.card (build n a S T) where
  small := hn
  bound i _ := (build_valid n a S T i).1
  symm i hi := by
    have e := build_valid n a S T i
    rw [flip,e.2.2.1,e.2.1,e.2.2.2.2,e.2.2.2.1,build, Nat.sub_sub_self hi]
    rfl
  cardA := by rw [buildA,size_indicator hs]
  cardU := by rw [buildU,size_indicator ht,hc]
  corr k := by rw [buildA,buildD,buildU,buildV]; exact correlate hn hs ht hc hr k

lemma build_start (hh : a+2*n=h) (sa : a∈S) (sh : h∈S) (ta : a∈T) (th : h∈T) :
    build n a S T 0 = 15 := by
  simp [build,indicator,hh,sa,sh,ta,th,quad]

lemma offer_support (hc : ∀ x∈S, Here x) (ha : a=263+2*d) :
    LE n (A ∘ build n a S T) (offer d) := by
  rw [buildA]
  intro i _
  unfold indicator
  split
  · next he =>
    have h1 := (hc _ he).2.2.2
    rw [show (a+2*i-263)/2=d+i by omega] at h1
    exact h1.ge
  · exact Nat.zero_le _

lemma has_head (hh : a+2*n=h) (hs : line a n S) (ht : line a n T)
    (eq : S≠T) (eq' : T≠S.image (fun x => a+h-x)) (h0 : build n a S T 0=15) :
    ∃ i j, Head n (build n a S T) i j := by
  let z := build n a S T
  have hp : ∃ i, i≤n ∧ P (z i)≠0 := by
    by_contra! he
    apply eq (indicator_inj hs ht _)
    intro i hi
    have e := build_valid n a S T i
    have h := he i hi
    unfold P z at h
    rw [e.2.1,e.2.2.2.1] at h
    omega
  have hq : ∃ j, j≤n ∧ Q (z j)≠0 := by
    by_contra! he
    apply eq' (indicator_inj ht (hs.reflected hh) _)
    intro i hi
    rw [hs.ieq hh hi]
    have e := build_valid n a S T i
    have h := he i hi
    unfold Q z at h
    rw [e.2.2.1,e.2.2.2.1] at h
    omega
  obtain ⟨hi,pi⟩ := Nat.find_spec hp
  obtain ⟨hj,qj⟩ := Nat.find_spec hq
  refine ⟨Nat.find hp,Nat.find hq,by rw [h0]; decide,?_,?_,hi,hj,pi,qj,?_,?_⟩
  · apply Nat.pos_of_ne_zero
    intro e
    exact pi (by unfold z; rw [e,h0]; decide)
  · apply Nat.pos_of_ne_zero
    intro e
    exact qj (by unfold z; rw [e,h0]; decide)
  · intro i hi'
    exact by_contradiction fun e => Nat.find_min hp hi' ⟨hi'.le.trans hi,e⟩
  · intro j hj'
    exact by_contradiction fun e => Nat.find_min hq hj' ⟨hj'.le.trans hj,e⟩

def turn (z : ℕ → ℕ) (k : ℕ) := quad (A (z k)) (D (z k)) (V (z k)) (U (z k))

lemma turn_valid (z : ℕ → ℕ) (k : ℕ) :
    turn z k<16 ∧ A (turn z k)=A (z k) ∧ D (turn z k)=D (z k) ∧
    U (turn z k)=V (z k) ∧ V (turn z k)=U (z k) :=
  quad_valid (col_le _ _) (col_le _ _) (col_le _ _) (col_le _ _)

lemma turnA : A ∘ turn z = A ∘ z := funext fun k => (turn_valid z k).2.1
lemma turnD : D ∘ turn z = D ∘ z := funext fun k => (turn_valid z k).2.2.1
lemma turnU : U ∘ turn z = V ∘ z := funext fun k => (turn_valid z k).2.2.2.1
lemma turnV : V ∘ turn z = U ∘ z := funext fun k => (turn_valid z k).2.2.2.2

lemma Trace.turned (w : Trace n m z) : Trace n m (turn z) where
  small := w.small
  bound i _ := (turn_valid z i).1
  symm i hi := by
    have e := turn_valid z i
    have h := w.bound _ hi
    rw [flip,e.2.2.1,e.2.1,e.2.2.2.2,e.2.2.2.1,turn,w.symm i hi,A_flip h,D_flip h,U_flip h,V_flip h]
    rfl
  cardA := by rw [turnA]; exact w.cardA
  cardU := by rw [turnU]; exact w.cardV
  corr k := by rw [turnA,turnD,turnU,turnV,cv_comm n n (V ∘ z),w.corr]

lemma turnP (z : ℕ → ℕ) (k) : P (turn z k) = C (z k)-Q (z k) := by
  have e := turn_valid z k
  rw [P,e.2.1,e.2.2.2.1,C,Q]
  omega

lemma turnQ (z : ℕ → ℕ) (k) : Q (turn z k) = C (z k)-P (z k) := by
  have e := turn_valid z k
  rw [Q,e.2.2.1,e.2.2.2.1,C,P]
  omega

lemma Head.turned (s : Head n z i j) (w : Trace n m z) (h0 : z 0=15) :
    Head n (turn z) j i where
  start := by rw [turn,h0]; decide
  posI := s.posJ
  posJ := s.posI
  limI := s.limJ
  limJ := s.limI
  pi := by rw [turnP,s.early w s.limJ (by have := s.posI; omega),zero_sub]; exact neg_ne_zero.mpr s.qj
  qj := by rw [turnQ,s.early w s.limI (by have := s.posJ; omega),zero_sub]; exact neg_ne_zero.mpr s.pi
  initP k hk := by
    rw [turnP,s.early w (hk.le.trans s.limJ) (by omega),s.initQ k hk,sub_zero]
  initQ k hk := by
    rw [turnQ,s.early w (hk.le.trans s.limI) (by omega),s.initP k hk,sub_zero]

end GZ02

namespace GZ02
open Finset

variable {n a h i j k d m : ℕ} {S T F : Finset ℕ} {z : ℕ → ℕ}

lemma Trace.weaken (w : Trace n m z) (h : k≤m) : Trace n k z :=
  ⟨w.small,w.bound,w.symm,h.trans w.cardA,h.trans w.cardU,w.corr⟩

lemma necessary (closed : Closed 0 (2^628)) (w : Trace n m z) (s : Head n z i j)
    (hd : d+n≤120) (hs : LE n (A ∘ z) (offer d)) (h0 : z 0=15) (hm : 22≤m) : False := by
  rcases lt_or_gt_of_ne (s.ne w) with h|h
  · have he : turn z 0=15 := by rw [turn,h0]; decide
    exact impossible closed (w.turned.weaken (show demand j≤m from hm)) (s.turned w h0)
      hd (turnA.symm ▸ hs) he h
  · exact impossible closed (w.weaken (show demand i≤m from hm)) s hd hs h0 h

lemma conclude (closed : Closed 0 (2^628)) (ah : a<h)
    (sb : S ⊆ (Ico 256 512).filter (fun x : ℕ => (1024-x).Prime))
    (st : S∪T ⊆ Icc a h) (sa : a∈S) (sh : h∈S) (ta : a∈T) (th : h∈T)
    (hm : 22≤S.card) (hc : S.card=T.card)
    (eq : S≠T) (eq' : T≠S.image (fun x => a+h-x))
    (hr : ∀ r ∈ Icc 1 255, readout S r = readout T r) :
    False := by
  have hs : S ⊆ Icc a h := fun _ hx => st (mem_union_left _ hx)
  have ht : T ⊆ Icc a h := fun _ hx => st (mem_union_right _ hx)
  have elig : ∀ x∈S, Here x := fun _ hx => eligible _ (sb hx)
  obtain ⟨l1,r1,o1,_⟩ := elig _ sa
  obtain ⟨l2,r2,o2,_⟩ := elig _ sh
  have ot := odd_transfer elig ta o1 (by omega) ht hr
  let d := (a-263)/2
  let n := (h-a)/2
  have hd : d+n≤120 := by unfold d n; omega
  have h1 : a=263+2*d := by unfold d; omega
  have h2 : a+2*n=h := by unfold n; omega
  have ls := line_of_odd o1 h2 (fun x hx => (elig x hx).2.2.1) hs
  have lt' := line_of_odd o1 h2 ot ht
  have w := build_trace (by omega) ls lt' hc hr
  have h0 := build_start h2 sa sh ta th
  obtain ⟨i,j,s⟩ := has_head h2 ls lt' eq eq' h0
  exact necessary closed w s hd (offer_support elig h1) h0 hm

end GZ02

namespace GZ02
open Finset

structure Span (S : Finset ℕ) (a h : ℕ) : Prop where
  lo : a∈S
  hi : h∈S
  bound : S ⊆ Icc a h
  lt : a<h
  size : h-a≤255

def slide (a b : ℕ) (T : Finset ℕ) := T.image fun x => a + (x-b)

def congruent (S T : Finset ℕ) :=
  ∃ a : ℤ, ∃ s : ℤ, (s=1 ∨ s= -1) ∧
    (∀ x : ℤ, (∃ y ∈ S, x = a+s*(y:ℤ)) ↔ ∃ z ∈ T, x = (z:ℤ))

variable {S T : Finset ℕ} {a h b c d : ℕ}

lemma choose_span (hs : S ⊆ Ico 256 512) (hc : 22≤S.card) :
    ∃ a h, Span S a h := by
  have ne := card_pos.mp (show 0<S.card by omega)
  let i := S.min' ne
  let j := S.max' ne
  have hi : i∈S := S.min'_mem ne
  have hj : j∈S := S.max'_mem ne
  have bnd : S ⊆ Icc i j := fun x hx => mem_Icc.mpr ⟨S.min'_le x hx,S.le_max' x hx⟩
  have bi := mem_Ico.mp (hs hi)
  have bj := mem_Ico.mp (hs hj)
  refine ⟨i,j,hi,hj,bnd,?_,by omega⟩
  by_contra! he
  have h1 : S.card≤1 := card_le_one.mpr fun x hx y hy => by
    have bx := mem_Icc.mp (bnd hx)
    have by' := mem_Icc.mp (bnd hy)
    omega
  omega

lemma Span.width_le (hs : Span S a h) (ht : Span T b c)
    (hr : ∀ d ∈ Icc 1 255, readout S d=readout T d) : h-a≤c-b := by
  have ha := hs.lt
  have hp : 0<readout S (h-a) :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨hs.lo,by rw [Nat.add_sub_of_le ha.le]; exact hs.hi⟩⟩
  rw [hr _ (mem_Icc.mpr ⟨by omega,hs.size⟩)] at hp
  obtain ⟨x,hx⟩ := card_pos.mp hp
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  have hx1 := mem_Icc.mp (ht.bound hx)
  have hx2 := mem_Icc.mp (ht.bound hx')
  omega

lemma Span.slid (ht : Span T b c) (hs : Span S a h) (hw : h-a=c-b) :
    Span (slide a b T) a h := by
  have ha := hs.lt
  have hb := ht.lt
  refine ⟨mem_image.mpr ⟨b,ht.lo,by simp⟩,mem_image.mpr ⟨c,ht.hi,by omega⟩,?_,ha,hs.size⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have h := mem_Icc.mp (ht.bound hy)
  exact mem_Icc.mpr (by omega)

lemma Span.slide_card (ht : Span T b c) (a) : (slide a b T).card=T.card := by
  apply card_image_of_injOn
  intro x hx y hy h
  have h1 := mem_Icc.mp (ht.bound hx)
  have h2 := mem_Icc.mp (ht.bound hy)
  dsimp only at h
  omega

lemma Span.slide_read (ht : Span T b c) (a d) :
    readout T d = readout (slide a b T) d := by
  apply card_bij (fun x _ => a+(x-b))
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have hb := mem_Icc.mp (ht.bound hx)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨_,hx,rfl⟩,mem_image.mpr ⟨_,hx',by omega⟩⟩
  · intro x hx y hy he
    have hb := mem_Icc.mp (ht.bound (mem_filter.mp hx).1)
    have hb' := mem_Icc.mp (ht.bound (mem_filter.mp hy).1)
    omega
  · intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,eq⟩ := mem_image.mp hz'
    have hb := mem_Icc.mp (ht.bound hx)
    have hb' := mem_Icc.mp (ht.bound hy)
    refine ⟨x,mem_filter.mpr ⟨hx,?_⟩,rfl⟩
    rw [show x+d=y by omega]
    exact hy

lemma Span.unslide (ht : Span T b c) (hs : Span S a h)
    (he : S=slide a b T ∨ slide a b T=S.image (fun y => a+h-y)) : congruent S T := by
  rcases he with eq|eq
  · refine ⟨(b:ℤ)-a,1,Or.inl rfl,?_⟩
    intro x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [eq] at hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      have h1 := mem_Icc.mp (ht.bound hz)
      exact ⟨z,hz,by omega⟩
    · rintro ⟨z,hz,rfl⟩
      have h1 := mem_Icc.mp (ht.bound hz)
      exact ⟨a+(z-b),by rw [eq]; exact mem_image.mpr ⟨_,hz,rfl⟩,by omega⟩
  · refine ⟨(b:ℤ)+h,-1,Or.inr rfl,?_⟩
    intro x
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hq : a+h-y∈slide a b T := by rw [eq]; exact mem_image.mpr ⟨_,hy,rfl⟩
      obtain ⟨z,hz,hz'⟩ := mem_image.mp hq
      have h1 := mem_Icc.mp (ht.bound hz)
      have h2 := mem_Icc.mp (hs.bound hy)
      exact ⟨z,hz,by omega⟩
    · rintro ⟨z,hz,rfl⟩
      have hq : a+(z-b)∈slide a b T := mem_image.mpr ⟨_,hz,rfl⟩
      rw [eq] at hq
      obtain ⟨y,hy,hy'⟩ := mem_image.mp hq
      have h1 := mem_Icc.mp (ht.bound hz)
      have h2 := mem_Icc.mp (hs.bound hy)
      exact ⟨y,hy,by omega⟩

lemma solve (closed : Closed 0 (2^628))
    (sb : S ⊆ (Ico 256 512).filter (fun x : ℕ => (1024-x).Prime))
    (ti : T ⊆ Ico 256 512)
    (hm : 22≤S.card) (hc : S.card=T.card)
    (hr : ∀ d ∈ Icc 1 255, readout S d = readout T d) : congruent S T := by
  obtain ⟨a,h,hs⟩ := choose_span (sb.trans (filter_subset _ _)) hm
  obtain ⟨b,c,ht⟩ := choose_span ti (hm.trans hc.le)
  have hw := le_antisymm (hs.width_le ht hr) (ht.width_le hs (fun d hd => (hr _ hd).symm))
  have hu := ht.slid hs hw
  apply ht.unslide hs
  by_contra! he
  exact conclude closed hs.lt sb (union_subset hs.bound hu.bound)
    hs.lo hs.hi hu.lo hu.hi hm (hc.trans (ht.slide_card a).symm) he.1 he.2
    (fun d hd => (hr _ hd).trans (ht.slide_read a d))

end GZ02
