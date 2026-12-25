import Mathlib
import Conjectures.GaussianBeal.SeventeenTwice.STInner
namespace ST.Cb

structure VecD where
  x : D
  y : D
  z : D

def VecD.g (w : VecD) (e f : G) : Cb e f := ⟨w.x.g,w.y.g,w.z.g⟩

def mulV (e f : D) (a b : VecD) : VecD :=
  ⟨pl (tm a.x b.x) (tm (tm e f) (pl (tm a.y b.z) (tm a.z b.y))),
   pl (pl (tm a.x b.y) (tm a.y b.x)) (tm (tm e a.z) b.z),
   pl (pl (tm a.x b.z) (tm a.z b.x)) (tm (tm f a.y) b.y)⟩

def valV (e f : D) (a : VecD) : D :=
  pl (cubD a.x) (tm (tm e f) (mi (pl (tm f (cubD a.y)) (tm e (cubD a.z)))
    (tm threeD (tm a.x (tm a.y a.z)))))

def shortV (q : ℕ) (a : D) : Bool :=
  let n := dn a
  n != 0 && decide (n < q*q)

def unV (n : ℕ) : VecD :=
  ⟨⟨n % 32,0,n/32 % 32,0⟩,⟨n/1024 % 8,4,n/8192 % 8,4⟩,⟨n/65536 % 8,4,n/524288 % 8,4⟩⟩

def oneV (e f p : D) (a : VecD) : Bool :=
  let q := dn p
  let m := valV e f a
  q == 3*(q/3)+2 && shortV q m && divD p m && !divD p (mi (tm f (tm a.y a.y)) (tm a.x a.z))

def threeV (e f p : D) (a b c : VecD) : Bool :=
  let q := dn p
  let w := mulV e f (mulV e f a b) c
  shortV q (valV e f a) && shortV q (valV e f b) && shortV q (valV e f c) &&
    divD p w.x && divD p w.y && divD p w.z

-- Each prime within range consumes one record. The low bits select its length.
def checkV (e f m d : D) (B : ℕ) (l : Deck) (h v : ℕ) : Bool :=
  if B < dn (pole h) then true
  else if v % 4 == 1 then oneV e f (pole h) (unV (v/4 % 4194304))
  else if v % 4 == 2 then
    threeV e f (pole h) (unV (v/4 % 4194304)) (unV (v/16777216 % 4194304))
      (unV (v/70368744177664 % 4194304))
  else point m d B l h (if v % 4 == 3 then 2*(v/4 % 65536+1) else v/4 % 1099511627776)

def tailV (B h v : ℕ) : ℕ :=
  if B < dn (pole h) then v
  else v >>> (if v % 4 == 1 then 24 else if v % 4 == 2 then 68 else if v % 4 == 3 then 18 else 42)

def marchV (e f m d : D) (B : ℕ) (l : Deck) : List ℕ → ℕ → Bool
  | [],_ => true
  | h::hs,v => checkV e f m d B l h v && marchV e f m d B l hs (tailV B h v)

def Sweep (e f : G) (l : Deck) (ps : List ℕ) : Prop :=
  ∀ h ∈ ps, ∃ v, checkV (enc e) (enc f) (enc (3*e*f)) (enc (e*f^2)) (7*(e*f).norm.natAbs) l h v

lemma sweep {e f : G} {l : Deck} {ps : List ℕ} (v : ℕ)
    (h : marchV (enc e) (enc f) (enc (3*e*f)) (enc (e*f^2)) (7*(e*f).norm.natAbs) l ps v) :
    Sweep e f l ps := by
  induction ps generalizing v with
  | nil => simp [Sweep]
  | cons p ps ih =>
    rw [marchV,Bool.and_eq_true] at h
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact ⟨v,h.1⟩
    · exact ih _ h.2 _ hw

lemma Sweep.join {e f : G} {l : Deck} {ps qs : List ℕ} (h : Sweep e f l ps) (k : Sweep e f l qs) :
    Sweep e f l (ps++qs) := fun w hw => (List.mem_append.mp hw).elim (h w) (k w)

lemma mulV_g (e f : G) (a b : VecD) :
    (mulV (enc e) (enc f) a b).g e f=a.g e f*b.g e f := by
  simp only [VecD.g,mulV,pl_g,tm_g,enc_g,times]

lemma valV_g (e f : G) (w : VecD) : (valV (enc e) (enc f) w).g=nm (w.g e f) := by
  simp only [VecD.g,valV,pl_g,tm_g,cub_g,enc_g,mi_g,nm,show threeD.g=3 from rfl]
  ring

def light {e f : G} (p : G) (w : Cb e f) : Prop :=
  0 < (nm w).norm.natAbs ∧ (nm w).norm.natAbs < p.norm.natAbs^2

lemma shortV_g {e f : G} {p : D} {w : VecD}
    (h : shortV (dn p) (valV (enc e) (enc f) w)) : light p.g (w.g e f) := by
  simp only [shortV,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,dn_g,valV_g] at h
  exact ⟨Nat.pos_of_ne_zero h.1,by rw [sq];exact h.2⟩

def brief (e f p : G) : Prop :=
  (∃ w : Cb e f, p.norm.natAbs=3*(p.norm.natAbs/3)+2 ∧ light p w ∧
    p ∣ nm w ∧ ¬ p ∣ (adj w).z) ∨
  (∃ a b c : Cb e f, light p a ∧ light p b ∧ light p c ∧
    p ∣ (a*b*c).x ∧ p ∣ (a*b*c).y ∧ p ∣ (a*b*c).z)

lemma oneV_g {e f : G} {p : D} (hp : p.g ≠ 0) (a : VecD)
    (h : oneV (enc e) (enc f) p a) : brief e f p.g := by
  simp only [oneV,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hq,hs⟩,hn⟩,hz⟩ := h
  rw [dn_g] at hq
  rw [div_g,valV_g] at hn
  rw [div_g,mi_g,tm_g,tm_g,tm_g,enc_g] at hz
  refine .inl ⟨a.g e f,hq,shortV_g hs,dvd_of _ _ hp hn,?_⟩
  intro he
  have eq := dv_true he
  simp only [adj,VecD.g,sq] at eq
  exact Bool.noConfusion (eq.symm.trans hz)

lemma threeV_g {e f : G} {p : D} (hp : p.g ≠ 0) (a b c : VecD)
    (h : threeV (enc e) (enc f) p a b c) : brief e f p.g := by
  simp only [threeV,Bool.and_eq_true,div_g] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hx⟩,hy⟩,hz⟩ := h
  refine .inr ⟨a.g e f,b.g e f,c.g e f,shortV_g ha,shortV_g hb,shortV_g hc,?_⟩
  rw [← mulV_g,← mulV_g]
  exact ⟨dvd_of _ _ hp hx,dvd_of _ _ hp hy,dvd_of _ _ hp hz⟩
end ST.Cb
