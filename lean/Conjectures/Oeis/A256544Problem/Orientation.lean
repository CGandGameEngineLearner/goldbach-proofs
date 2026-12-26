import Mathlib

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

/-! Integral rotations of triples by quaternion conjugation. -/
namespace Triad

structure V where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def V.mass (v : V) := v.x^2+v.y^2+v.z^2

def Div (p : ℕ) (v : V) : Prop := (p:ℤ) ∣ v.x ∧ (p:ℤ) ∣ v.y ∧ (p:ℤ) ∣ v.z

def Free (v : V) : Prop := ∀ p : ℕ, p.Prime → ¬Div p v

def sc (a : ℤ) (v : V) : V := ⟨a*v.x,a*v.y,a*v.z⟩

@[simp] theorem mass_sc (a : ℤ) (v : V) : (sc a v).mass = a^2*v.mass := by
  unfold V.mass sc
  dsimp
  ring

def lin (a b c : ℤ) (v : V) := a*v.x+b*v.y+c*v.z

theorem Div.lin_dvd {p : ℕ} {v : V} (h : Div p v) (a b c : ℤ) : (p:ℤ) ∣ lin a b c v :=
  dvd_add (dvd_add (dvd_mul_of_dvd_right h.1 a) (dvd_mul_of_dvd_right h.2.1 b))
    (dvd_mul_of_dvd_right h.2.2 c)

def act (a b c d : ℤ) (v : V) : V :=
  ⟨lin (a^2+b^2-c^2-d^2) (2*(b*c-a*d)) (2*(b*d+a*c)) v,
   lin (2*(b*c+a*d)) (a^2-b^2+c^2-d^2) (2*(c*d-a*b)) v,
   lin (2*(b*d-a*c)) (2*(c*d+a*b)) (a^2-b^2-c^2+d^2) v⟩

theorem Div.act_dvd (a b c d : ℤ) {p : ℕ} {v : V} (h : Div p v) :
    Div p (act a b c d v) :=
  ⟨h.lin_dvd _ _ _,h.lin_dvd _ _ _,h.lin_dvd _ _ _⟩

theorem mass_act (a b c d : ℤ) (v : V) :
    (act a b c d v).mass = (a^2+b^2+c^2+d^2)^2*v.mass := by
  simp only [V.mass,act,lin]
  ring

theorem unact (a b c d : ℤ) (v : V) :
    act a (-b) (-c) (-d) (act a b c d v) = sc ((a^2+b^2+c^2+d^2)^2) v := by
  simp only [act,lin,sc]
  congr 1 <;> ring

theorem dvd_natAbs_iff {p : ℕ} {x : ℤ} : p ∣ x.natAbs ↔ (p:ℤ) ∣ x := by
  simpa using (Int.natAbs_dvd_natAbs (a:=(p:ℤ)) (b:=x))

theorem prime_mul {p : ℕ} (hp : p.Prime) {x y : ℤ} :
    (p:ℤ) ∣ x*y ↔ (p:ℤ) ∣ x ∨ (p:ℤ) ∣ y := by
  simp only [←dvd_natAbs_iff,Int.natAbs_mul,hp.dvd_mul]

theorem Div.cancel {p : ℕ} (hp : p.Prime) {x : ℤ} {v : V} (h : Div p (sc x v))
    (hx : ¬(p:ℤ) ∣ x) : Div p v :=
  ⟨((prime_mul hp).mp h.1).resolve_left hx, ((prime_mul hp).mp h.2.1).resolve_left hx,
    ((prime_mul hp).mp h.2.2).resolve_left hx⟩

theorem Free.act {p : ℕ} {a b c d : ℤ} {v : V} (h : Free v) (hp : p.Prime)
    (hn : a^2+b^2+c^2+d^2=(p:ℤ)) (hd : ¬Div p (Triad.act a b c d v)) :
    Free (Triad.act a b c d v) := by
  intro q hq hh
  have ht := Div.act_dvd a (-b) (-c) (-d) hh
  rw [unact,hn] at ht
  by_cases he : q=p
  · exact hd (he ▸ hh)
  have hj : ¬ q ∣ p^2 := fun hz =>
    he ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hz) |>.resolve_left hq.ne_one)
  exact h q hq (ht.cancel hq (by exact_mod_cast hj))

end Triad

/-! A primitive representation can be multiplied by an odd square
while preserving primitivity. -/
namespace Triad
variable {p : ℕ} {v : V}

theorem prime_rotor (hp : p.Prime) (ho : 2 < p) :
    ∃ a b c d : ℤ, a^2+b^2+c^2+d^2=(p:ℤ) ∧ ¬(p:ℤ) ∣ a^2+b^2-c^2-d^2 := by
  have hs (x : ℕ) : x^2 ≠ p := fun h =>
    Nat.Prime.not_prime_pow (show 2≤2 by omega) (x:=x) (h.symm ▸ hp)
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares p
  obtain ⟨a,b,c,d,h,hl,hu⟩ : ∃ a b c d : ℕ, a^2+b^2+c^2+d^2=p ∧
      0<a^2+b^2 ∧ a^2+b^2<p := by
    by_cases he : 0<a^2+b^2 ∧ a^2+b^2<p
    · exact ⟨a,b,c,d,h,he⟩
    have := hs a
    have := hs b
    have := hs c
    have := hs d
    exact ⟨a,c,b,d,by omega,by omega,by omega⟩
  refine ⟨a,b,c,d,by exact_mod_cast h,?_⟩
  intro hd
  have hh : (a:ℤ)^2+b^2+c^2+d^2=(p:ℤ) := by exact_mod_cast h
  have h2 : (p:ℤ) ∣ 2*((a:ℤ)^2+b^2) := by
    rw [show (2:ℤ)*((a:ℤ)^2+b^2)=((a:ℤ)^2+b^2-c^2-d^2)+p by linarith]
    exact dvd_add hd (dvd_refl _)
  have ht : p ∣ 2*(a^2+b^2) := by exact_mod_cast h2
  rcases hp.dvd_mul.mp ht with ht|ht
  · exact ho.not_ge (Nat.le_of_dvd (by decide) ht)
  exact hu.not_ge (Nat.le_of_dvd hl ht)

theorem Free.pivot (hv : Free v) (hp : p.Prime) :
    ∃ w : V, Free w ∧ w.mass=v.mass ∧ ¬(p:ℤ) ∣ w.x := by
  have hd := hv p hp
  by_cases hx : (p:ℤ) ∣ v.x
  · by_cases hy : (p:ℤ) ∣ v.y
    · refine ⟨⟨v.z,v.x,v.y⟩,?_,by simp [V.mass];ring,fun hz => hd ⟨hx,hy,hz⟩⟩
      exact fun q hq e => hv q hq ⟨e.2.1,e.2.2,e.1⟩
    refine ⟨⟨v.y,v.z,v.x⟩,?_,by simp [V.mass];ring,hy⟩
    exact fun q hq e => hv q hq ⟨e.2.2,e.1,e.2.1⟩
  exact ⟨v,hv,rfl,hx⟩

theorem Free.grow (hv : Free v) (hp : p.Prime) (ho : 2 < p) :
    ∃ w : V, Free w ∧ w.mass=(p:ℤ)^2*v.mass := by
  obtain ⟨a,b,c,d,h,hn⟩ := prime_rotor hp ho
  obtain ⟨w,hw,hm,hx⟩ := hv.pivot hp
  by_cases hd : Div p (Triad.act a b c d w)
  · let z : V := ⟨-w.x,w.y,w.z⟩
    have hz : Free z := fun q hq e => hw q hq ⟨dvd_neg.mp e.1,e.2⟩
    have hnz : ¬Div p (Triad.act a b c d z) := by
      intro hd'
      have hh := dvd_sub hd.1 hd'.1
      have he : ((Triad.act a b c d w).x-(Triad.act a b c d z).x) = 2*((a^2+b^2-c^2-d^2)*w.x) := by
        simp [Triad.act,z,lin];ring
      rw [he] at hh
      have h2 : ¬(p:ℤ) ∣ 2 := by
        have : ¬p ∣ 2 := fun e => ho.not_ge (Nat.le_of_dvd (by decide) e)
        exact_mod_cast this
      exact hx ((prime_mul hp).mp (((prime_mul hp).mp hh).resolve_left h2) |>.resolve_left hn)
    refine ⟨Triad.act a b c d z,hz.act hp h hnz,?_⟩
    rw [mass_act,h,←hm]
    simp [V.mass,z]
  exact ⟨Triad.act a b c d w,hw.act hp h hd,by rw [mass_act,h,hm]⟩

theorem free_seed (v : V) (hp : 0 < v.mass) (ho : ¬(2:ℤ) ∣ v.mass) :
    ∃ w : V, Free w ∧ w.mass = v.mass := by
  by_cases hf : Free v
  · exact ⟨v,hf,rfl⟩
  unfold Free at hf
  push Not at hf
  obtain ⟨p,hr,ha,hb,hc⟩ := hf
  obtain ⟨a,ea⟩ := ha
  obtain ⟨b,eb⟩ := hb
  obtain ⟨c,ec⟩ := hc
  let u : V := ⟨a,b,c⟩
  have he : v=sc p u := by cases v; simp_all [sc,u]
  have hm : v.mass = (p:ℤ)^2*u.mass := by rw [he,mass_sc]
  have ht : 2 < p := by
    have h2 := hr.two_le
    by_contra! hq
    have hh : p=2 := by omega
    rw [hm,hh] at ho
    exact ho (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
  have hu : 0 < u.mass := pos_of_mul_pos_right (hm ▸ hp : 0 < (p:ℤ)^2*u.mass) (sq_nonneg _)
  have hu' : ¬(2:ℤ) ∣ u.mass := fun e => ho (hm ▸ dvd_mul_of_dvd_right e ((p:ℤ)^2))
  have hlt : u.mass < v.mass := by
    rw [hm]
    exact lt_mul_of_one_lt_left hu (by nlinarith [show (2:ℤ)<p by exact_mod_cast ht])
  obtain ⟨w,hw,hw'⟩ := free_seed u hu hu'
  obtain ⟨z,hz,hz'⟩ := hw.grow hr ht
  exact ⟨z,hz,by rw [hz',hw',←hm]⟩
termination_by v.mass.toNat
decreasing_by exact (Int.toNat_lt_toNat hp).mpr hlt

end Triad

/-! The integral part of the rotation graph at the prime three. -/
namespace Triad

def Sign (s : ℤ) : Prop := s=1 ∨ s= -1

theorem Sign.sq {s : ℤ} (hs : Sign s) : s^2=1 := by
  rcases hs with rfl | rfl <;> norm_num

def V.flip (s t : ℤ) (v : V) : V := ⟨v.x,s*v.y,t*v.z⟩

def V.bend (v : V) : V :=
  ⟨v.x-2*v.y-2*v.z,v.y-2*v.x-2*v.z,v.z-2*v.x-2*v.y⟩

def swing (s t : ℤ) (v : V) : V :=
  (v.flip s t).bend.flip s t

variable {s t : ℤ} {v w : V}

theorem self_flip (hs : Sign s) (ht : Sign t) (v : V) : (v.flip s t).flip s t = v := by
  cases v
  simp only [V.flip,← mul_assoc,←sq,hs.sq,ht.sq,one_mul]

theorem self_bend (v : V) : v.bend.bend=sc 9 v := by
  simp only [V.bend,sc]
  congr 1 <;> ring

theorem mass_flip (hs : Sign s) (ht : Sign t) (v : V) : (v.flip s t).mass=v.mass := by
  simp only [V.flip,V.mass,mul_pow,hs.sq,ht.sq,one_mul]

theorem mass_bend (v : V) : v.bend.mass=9*v.mass := by
  simp only [V.mass,V.bend]
  ring

theorem mass_swing (hs : Sign s) (ht : Sign t) (v : V) :
    (swing s t v).mass = 9*v.mass := by
  rw [swing,mass_flip hs ht,mass_bend,mass_flip hs ht]

theorem self_swing (hs : Sign s) (ht : Sign t) (v : V) :
    swing s t (swing s t v)=sc 9 v := by
  have e : ∀ a : ℤ, ∀ u : V, (sc a u).flip s t=sc a (u.flip s t) := by
    intro a u; simp only [V.flip,sc];congr 1 <;> ring
  rw [swing,swing,self_flip hs ht,self_bend,e,self_flip hs ht]

theorem swing_sc (s t a : ℤ) (v : V) :
    swing s t (sc a v)=sc a (swing s t v) := by
  simp only [swing,V.flip,V.bend,sc]
  congr 1 <;> ring

theorem Div.swing {p : ℕ} (h : Div p v) (s t : ℤ) : Div p (Triad.swing s t v) := by
  have hf (u : V) (hu : Div p u) : Div p (u.flip s t) :=
    ⟨hu.1,dvd_mul_of_dvd_right hu.2.1 _,dvd_mul_of_dvd_right hu.2.2 _⟩
  apply hf
  have hi := hf v h
  exact ⟨dvd_sub (dvd_sub hi.1 (dvd_mul_of_dvd_right hi.2.1 _)) (dvd_mul_of_dvd_right hi.2.2 _),
    dvd_sub (dvd_sub hi.2.1 (dvd_mul_of_dvd_right hi.1 _)) (dvd_mul_of_dvd_right hi.2.2 _),
    dvd_sub (dvd_sub hi.2.2 (dvd_mul_of_dvd_right hi.1 _)) (dvd_mul_of_dvd_right hi.2.1 _)⟩

def Live (s t : ℤ) (v : V) := (3:ℤ) ∣ v.x+s*v.y+t*v.z

theorem Live.next (h : Live s t v) : ∃ w, swing s t v=sc 3 w := by
  obtain ⟨k,hk⟩ := h
  refine ⟨⟨v.x-2*k,s*(s*v.y-2*k),t*(t*v.z-2*k)⟩,?_⟩
  simp only [swing,V.flip,V.bend,sc]
  congr 1
  · linarith
  · linear_combination -2*s*hk
  · linear_combination -2*t*hk

theorem next_mass (hs : Sign s) (ht : Sign t) (e : swing s t v=sc 3 w) :
    w.mass=v.mass := by
  have hm := mass_swing hs ht v
  rw [e,mass_sc] at hm
  linarith

theorem next_free (hs : Sign s) (ht : Sign t) (h : Free v) (hL : v.mass % 3=2)
    (e : swing s t v=sc 3 w) : Free w := by
  intro p hp hd
  have hi : Div p (swing s t v) := by
    rw [e];exact ⟨dvd_mul_of_dvd_right hd.1 _,dvd_mul_of_dvd_right hd.2.1 _,
      dvd_mul_of_dvd_right hd.2.2 _⟩
  have hh := hi.swing s t
  rw [self_swing hs ht] at hh
  by_cases he : (p:ℤ) ∣ 9
  · have he' : p ∣ 3^2 := by exact_mod_cast (show (p:ℤ)∣3^2 by norm_num;exact he)
    have he'' := (Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow he')
    obtain rfl : p=3 := he''.resolve_left hp.ne_one
    have hz : (3:ℤ) ∣ w.mass :=
      dvd_add (dvd_add (hd.1.trans (dvd_pow_self _ (by decide)))
        (hd.2.1.trans (dvd_pow_self _ (by decide)))) (hd.2.2.trans (dvd_pow_self _ (by decide)))
    rw [next_mass hs ht e] at hz
    omega
  exact h p hp (hh.cancel hp he)

end Triad

end A256544ProblemProof
