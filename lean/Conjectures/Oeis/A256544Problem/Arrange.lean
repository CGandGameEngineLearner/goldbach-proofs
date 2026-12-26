import Conjectures.Oeis.A256544Problem.Residue
import Conjectures.Oeis.A256544Problem.Local
import Conjectures.Oeis.A256544Problem.Block
import Conjectures.Oeis.A256544Problem.Floor

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad.Local
structure Same (v w : V) : Prop where
  mass : w.mass=v.mass
  free : Free v → Free w
  back : ∀ m k, Regular m k w → Regular m k v

variable {v w u : V} {m d n i j k : ℕ}

theorem Same.refl (v : V) : Same v v := ⟨rfl,id,fun _ _ => id⟩
theorem Same.trans (a : Same v w) (b : Same w u) : Same v u :=
  ⟨b.mass.trans a.mass,b.free ∘ a.free,fun m k => a.back m k ∘ b.back m k⟩

private theorem same_of (f : V → V) (mass : ∀ v, (f v).mass=v.mass)
    (inj : Function.Injective f) (div : ∀ p v, Div p (f v) → Div p v)
    (scale : ∀ v, f (sc 3 v)=sc 3 (f v))
    (sh : ∀ m k v, shrink m k (f v)=f (shrink m k v))
    (move : ∀ s t, Sign s → Sign t → ∃ a b, Sign a ∧ Sign b ∧
      ∀ v, f (swing s t v)=swing a b (f v)) (v : V) : Same v (f v) := by
  refine ⟨mass v,fun h p hp hd => h p hp (div p v hd),?_⟩
  intro m k hr
  constructor
  · simpa only [sh,mass] using hr.1
  intro s t hs ht w e
  obtain ⟨a,b,ha,hb,he⟩ := move s t hs ht
  have hg := congrArg f e
  rw [he,scale] at hg
  apply inj
  rw [he,scale,←sh,←sh]
  exact hr.2 a b ha hb _ hg

theorem Same.spin (v : V) : Same v v.spin := by
  refine same_of V.spin mass_spin ?_ (fun _ _ h => ⟨h.2.2,h.1,h.2.1⟩)
    (fun _ => rfl) (fun _ _ _ => rfl) ?_ v
  · intro u w h
    exact congrArg (fun q => q.spin.spin) h
  intro s t hs ht
  refine ⟨s*t,s,?_,hs,?_⟩
  · rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> norm_num [Sign]
  intro u
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    simp only [V.spin,swing,V.flip,V.bend] <;> congr 1 <;> ring

theorem Same.exchange (v : V) : Same v v.exchange := by
  refine same_of V.exchange mass_exchange ?_ (fun _ _ h => ⟨h.2.1,h.1,h.2.2⟩)
    (fun _ => rfl) (fun _ _ _ => rfl) ?_ v
  · intro u w h
    exact congrArg V.exchange h
  intro s t hs ht
  refine ⟨s,s*t,hs,?_,?_⟩
  · rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> norm_num [Sign]
  intro u
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    simp only [V.exchange,swing,V.flip,V.bend] <;> congr 1 <;> ring

theorem Same.negX (v : V) : Same v v.negX := by
  refine same_of V.negX mass_negX ?_ ?_ ?_ ?_ ?_ v
  · intro u w h
    cases u; cases w; simpa [V.negX] using h
  · intro _ _ h
    exact ⟨dvd_neg.mp h.1,h.2⟩
  · intro u
    simp [sc,V.negX]
  · intro m k u
    simp [V.negX,shrink,centered_neg]
  intro s t hs ht
  refine ⟨-s,-t,?_,?_,?_⟩
  · rcases hs with rfl|rfl <;> norm_num [Sign]
  · rcases ht with rfl|rfl <;> norm_num [Sign]
  intro u
  simp only [V.negX,swing,V.flip,V.bend]
  congr 1 <;> ring

theorem Pitch.turn (p : Pitch m d) (hn : d ≤ 4*n) (hv : v.x % 2=1) :
    ∃ w : V, ∃ i < n, Same v w ∧ w.y=v.y ∧ w.z=v.z ∧
      w.x ≡ (oddNum i:ℤ) [ZMOD d] ∧ 0 < oddNum i ∧ oddNum i < d := by
  have hd : (0:ℤ)<d := by exact_mod_cast p.bound.1
  have hl := Int.emod_nonneg v.x hd.ne'
  have hr := Int.emod_lt_of_pos v.x hd
  have he : (v.x % d) % 2=1 := by rw [Int.emod_emod_of_dvd _ p.two,hv]
  have get {u : ℤ} (h : 0 < u) (h' : 2*u≤d) (hu : u % 2=1) :
      ∃ i < n, (oddNum i:ℤ)=u ∧ 0 < oddNum i ∧ oddNum i < d := by
    refine ⟨u.toNat/2,by omega,?_⟩
    change ((2*(u.toNat/2)+1:ℕ):ℤ)=u ∧ 0 < 2*(u.toNat/2)+1 ∧ 2*(u.toNat/2)+1<d
    omega
  by_cases hh : 2*(v.x % d)≤d
  · obtain ⟨i,hi,heq,h₁,h₂⟩ := get (by omega) hh he
    exact ⟨v,i,hi,Same.refl _,rfl,rfl,by rw [heq];simp [Int.ModEq],h₁,h₂⟩
  have he' : (d:ℤ) % 2=0 := Int.emod_eq_zero_of_dvd p.two
  obtain ⟨i,hi,heq,h₁,h₂⟩ := get (u:=(d:ℤ)-v.x % d) (by omega) (by omega) (by omega)
  refine ⟨v.negX,i,hi,Same.negX v,rfl,rfl,?_,h₁,h₂⟩
  rw [heq]
  have hq : v.x ≡ v.x % d [ZMOD d] := by simp [Int.ModEq]
  simpa [V.negX] using (Int.modEq_zero_iff_dvd.mpr (dvd_refl (d:ℤ))).symm.sub hq

structure Tile (d n : ℕ) (v : V) (i j k : ℕ) : Prop where
  mark : Mark d v (oddNum i) (oddNum j) (oddNum k)
  hi : i<n
  hj : j<n
  hk : k<n

theorem Pitch.tile (p : Pitch m d) (hn : d≤4*n) (hv : v.mass % 8=3) :
    ∃ w i j k, Same v w ∧ Tile d n w i j k := by
  obtain ⟨ha,hb,hc⟩ := odd_coordinates hv
  obtain ⟨a,i,hi,fa,ay,az,h₁,b₁⟩ := p.turn hn ha
  obtain ⟨b,j,hj,fb,by',bz,h₂,b₂⟩ := p.turn hn (v:=a.spin) (by simpa [V.spin,ay] using hb)
  obtain ⟨c,k,hk,fc,cy,cz,h₃,b₃⟩ := p.turn hn (v:=b.spin) (by simpa [V.spin,by',az] using hc)
  refine ⟨c.spin,i,j,k,fa.trans ((Same.spin _).trans (fb.trans ((Same.spin _).trans
    (fc.trans (Same.spin _))))),⟨⟨⟨?_,?_,h₃⟩,b₁,b₂,b₃⟩,hi,hj,hk⟩⟩
  · change c.y ≡ _ [ZMOD d]
    rw [cy]
    change b.z ≡ _ [ZMOD d]
    rw [bz];exact h₁
  change c.z ≡ _ [ZMOD d]
  rw [cz]
  exact h₂

theorem Tile.spin (h : Tile d n v i j k) : Tile d n v.spin j k i :=
  ⟨⟨h.mark.toFits.spin,h.mark.by',h.mark.bz,h.mark.bx⟩,h.hj,h.hk,h.hi⟩
theorem Tile.exchange (h : Tile d n v i j k) : Tile d n v.exchange j i k :=
  ⟨⟨⟨h.mark.hy,h.mark.hx,h.mark.hz⟩,h.mark.by',h.mark.bx,h.mark.bz⟩,h.hj,h.hi,h.hk⟩

end Triad.Local

namespace Triad.Local

variable {m n i j k a d s b r u x y z w : ℕ} {L : ℤ} {v : V}

theorem rt_odd (m i : ℕ) : rt m (oddNum i) = tri m i := by
  change (2*i+1)*(2*i+1)/8 % m=i*(i+1)/2 % m
  rw [show (2*i+1)*(2*i+1)=4*(i*(i+1))+1 by ring]
  congr 1
  omega

theorem rt_scaled (m i : ℕ) : rt m (5*oddNum i) = tri m (5*i+2) := by
  rw [show 5*oddNum i=oddNum (5*i+2) by unfold oddNum;change 5*(2*i+1)=2*(5*i+2)+1;ring,rt_odd]

theorem Tile.phase (h : Case m n L s b r) (p : Pitch m d) (hv : v.mass=L)
    (t : Tile d u v i j k) : key m i j k=r := by
  have he := h.phase p t.mark.toFits hv
  change (rt m (oddNum i)+rt m (oddNum j)+rt m (oddNum k)) % m=r at he
  rw [rt_odd,rt_odd,rt_odd] at he
  exact he

theorem Case.balance (h : Case m n L s b r) (p : Pitch m d) (hb : m≤b)
    (hu : b<2*m) (hv : v.mass=(s:ℤ)^2*L) (e : Fits d v x y z) :
    sum m x y z+m=b ∨ sum m x y z=b+m := by
  have ht : v.mass % 8=3 := by rw [hv,h.total];omega
  have hm : (0:ℤ) < m := by exact_mod_cast h.pos
  have he := e.total p ht
  rw [hv,h.total] at he
  have hw : Window (8*m) n v.mass := by
    rw [hv,h.total]
    unfold Window
    constructor <;> linarith
  have hh : hit (8*m) v≠n := fun h' => h.no (hit_rep ht h')
  rcases hw.miss (by omega) hh with hz|hz
  · rw [hz] at he
    left
    exact_mod_cast (show ((sum m x y z:ℕ):ℤ)+m=b by linarith)
  rw [hz] at he
  right
  exact_mod_cast (show ((sum m x y z:ℕ):ℤ)=b+(m:ℤ) by linarith)

theorem Tile.balance5 (t : Tile d u v i j k) (h : Case m n L 5 b r) (p : Pitch m d)
    (hb : m≤b) (hu : b<2*m) (hv : v.mass=L) :
    height m 0 i j k+m=b ∨ height m 0 i j k=b+m := by
  have hf : Fits d (sc 5 v) (5*oddNum i) (5*oddNum j) (5*oddNum k) := by
    constructor
    · simpa [sc] using t.mark.hx.mul_left 5
    · simpa [sc] using t.mark.hy.mul_left 5
    · simpa [sc] using t.mark.hz.mul_left 5
  have hq := h.balance p hb hu (v:=sc 5 v) (by rw [mass_sc,hv];norm_num) hf
  let g := tri m (5*i+2)+tri m (5*j+2)+tri m (5*k+2)
  have he : sum m (5*oddNum i) (5*oddNum j) (5*oddNum k)=g := by
    change rt m (5*oddNum i)+rt m (5*oddNum j)+rt m (5*oddNum k)=g
    rw [rt_scaled,rt_scaled,rt_scaled]
  rw [he] at hq
  exact hq

theorem Tile.fifth (t : Tile d u v i j k) (h : Case m n L 5 b r) (p : Pitch m d)
    (hb : m≤b) (hu : b<2*m) (hv : v.mass=L) (s : ℕ) {q w : ℕ} {a : V}
    (ha : a.mass=25*L) (hf : Fits d a (5*oddNum k) (oddNum q) w) :
    side m s (tri m q) ≤ measure m s i+measure m s j := by
  have hg := t.balance5 h p hb hu hv
  have hr := h.balance p hb hu (v:=a) (by rw [ha];norm_num) hf
  have hq : sum m (5*oddNum k) (oddNum q) w = tri m (5*k+2)+tri m q+rt m w := by
    change rt m (5*oddNum k)+rt m (oddNum q)+rt m w=_
    rw [rt_scaled,rt_odd]
  rw [hq] at hr
  have := rt_lt h.pos w
  have := tri_lt h.pos q
  have := tri_lt h.pos (5*i+2)
  have := tri_lt h.pos (5*j+2)
  change tri m (5*i+2)+tri m (5*j+2)+tri m (5*k+2)+m=b ∨
    tri m (5*i+2)+tri m (5*j+2)+tri m (5*k+2)=b+m at hg
  change side m s (tri m q) ≤ side m s (tri m (5*i+2))+side m s (tri m (5*j+2))
  unfold side
  simp only [Nat.sub_eq]
  split <;> omega

theorem Tile.paired (t : Tile d u v i j k) (hn : u ≤ m) (h : Case m n L 5 b r) (p : Pitch m d)
    (hb : m≤b) (hu : b<2*m) (hv : v.mass=L) (s : ℕ) :
    Paired m s i j := by
  let f := v.spin.spin
  have hm : f.mass=L := by rw [show f=v.spin.spin from rfl,mass_spin,mass_spin,hv]
  have h₁ : (wheel 1 f).mass=25*L := by rw [mass_wheel (Or.inl rfl),hm]
  have h₂ : (wheel (-1) f).mass=25*L := by rw [mass_wheel (Or.inr rfl),hm]
  have ha : (0:ℤ) ≡ 8*m [ZMOD d] := by
    rw [Int.modEq_iff_dvd,sub_zero]
    exact p.four.trans ⟨2,by ring⟩
  have hx := t.mark.hx
  have hy := t.mark.hy
  have hz := t.mark.hz
  change v.x ≡ ((2*i+1:ℕ):ℤ) [ZMOD d] at hx
  change v.y ≡ ((2*j+1:ℕ):ℤ) [ZMOD d] at hy
  push_cast at hx hy
  have hi := t.mark.bx.2
  have := t.hi
  have hj := t.mark.by'.2
  have := p.bound.2
  change 2*i+1<d at hi
  change 2*j+1<d at hj
  constructor
  · refine t.fifth h p hb hu hv s (w:=32*m+4*(2*i+1)-3*(2*j+1)) h₁ ?_
    constructor
    · simpa [f,wheel,V.spin] using hz.mul_left 5
    · change 3*v.x+4*1*v.y ≡ ((2*(4*j+(3*i+3))+1:ℕ):ℤ) [ZMOD d]
      push_cast
      rw [show 2*(4*(j:ℤ)+(3*i+3))+1=3*(2*i+1)+4*(2*j+1) by ring]
      exact (hx.mul_left 3).add (hy.mul_left 4)
    rw [Int.natCast_sub (by omega)]
    simpa [f,wheel,V.spin] using (p.pad.add (hx.mul_left 4)).sub (hy.mul_left 3)
  let a := ((wheel (-1) f).exchange.negX).exchange
  have hw : a.mass=25*L := by unfold a;rw [mass_exchange,mass_negX,mass_exchange,h₂]
  refine t.fifth h p hb hu hv s (w:=4*(2*i+1)+3*(2*j+1)) hw ?_
  constructor
  · simpa [a,f,wheel,V.spin,V.exchange,V.negX] using hz.mul_left 5
  · change -(3*v.x+4*(-1)*v.y) ≡ ((2*(4*j+(4*m-3*i))+1:ℕ):ℤ) [ZMOD d]
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_add,Int.natCast_sub (by omega)]
    push_cast
    rw [show 2*(4*(j:ℤ)+(4*m-3*i))+1=8*m+(4*(2*j+1)-3*(2*i+1)) by ring,
        show -(3*v.x+ -4*v.y)=0+(4*v.y-3*v.x) by ring]
    exact ha.add ((hy.mul_left 4).sub (hx.mul_left 3))
  simpa [a,f,wheel,V.spin,V.exchange,V.negX,sub_eq_add_neg] using (hx.mul_left 4).add (hy.mul_left 3)

end Triad.Local

namespace Triad.Local
variable {m n d b r k i j l u s fuel lo hi code : ℕ} {L : ℤ} {v : V}

theorem Tile.sort (h : Tile d u v i j l) (f : ℕ → ℕ) :
    ∃ w x y z, Same v w ∧ Tile d u w x y z ∧ f x ≤ f y ∧ f y ≤ f z ∧
      f x+f y+f z=f i+f j+f l := by
  by_cases a : f i≤f j
  · by_cases b : f j≤f l
    · exact ⟨v,i,j,l,Same.refl _,h,a,b,rfl⟩
    by_cases c : f i≤f l
    · exact ⟨_,_,_,_,(Same.spin _).trans ((Same.spin _).trans (Same.exchange _)),
        h.spin.spin.exchange,c,by omega,by omega⟩
    exact ⟨_,_,_,_,(Same.spin _).trans (Same.spin _),h.spin.spin,by omega,a,by omega⟩
  by_cases b : f i≤f l
  · exact ⟨_,_,_,_,Same.exchange _,h.exchange,by omega,b,by omega⟩
  by_cases c : f j≤f l
  · exact ⟨_,_,_,_,Same.spin _,h.spin,c,by omega,by omega⟩
  exact ⟨_,_,_,_,(Same.spin _).trans (Same.exchange _),h.spin.exchange,by omega,by omega,by omega⟩

def Band (m b lo hi : ℕ) : Prop :=
  m≤b ∧ b<2*m ∧ lo≤b-m ∧ b-m≤hi ∧ lo≤2*m-3-b ∧ 2*m-3-b≤hi

theorem Tile.range (t : Tile d u v i j l) (h : Case m n L 5 b r) (hp : Pitch m d)
    (hv : v.mass=L) (hb : Band m b lo hi) :
    ∃ s, (s=0 ∨ s=1) ∧ lo≤height m s i j l ∧ height m s i j l≤hi := by
  obtain ⟨hb,h₀,h₁,h₂,h₃,h₄⟩ := hb
  rcases t.balance5 h hp hb h₀ hv with he|he
  · exact ⟨0,Or.inl rfl,by omega,by omega⟩
  have gt (x : ℕ) : measure m 1 x+measure m 0 x+1=m := by
    change m-1-tri m (5*x+2)+tri m (5*x+2)+1=m
    have := tri_lt h.pos (5*x+2)
    omega
  refine ⟨1,Or.inr rfl,?_⟩
  unfold height at *
  have := gt i
  have := gt j
  have := gt l
  omega

theorem Tile.shape (t : Tile d u v i j l) (hm : u ≤ m)
    (h : Case m n L 5 b r) (hp : Pitch m d) (hv : v.mass=L) (hb : Band m b lo hi) :
    ∃ w x y z s, Same v w ∧ Tile d u w x y z ∧ (s=0 ∨ s=1) ∧ Shape m s lo hi x y z := by
  obtain ⟨s,hs,hl,hr⟩ := t.range h hp hv hb
  obtain ⟨w,x,y,z,hw,ht,h₁,h₂,he⟩ := t.sort (measure m s)
  have hq := hw.mass.trans hv
  have hg := (mass_spin w).trans hq
  have ho := (mass_exchange _).trans ((mass_spin _).trans hg)
  change height m s x y z=height m s i j l at he
  exact ⟨w,x,y,z,s,hw,ht,hs,h₁,h₂,he ▸ hl,he ▸ hr,
    ht.paired hm h hp hb.1 hb.2.1 hq s,
    ht.spin.spin.exchange.paired hm h hp hb.1 hb.2.1 ho s,
    ht.spin.paired hm h hp hb.1 hb.2.1 hg s⟩

theorem fee_eq (_hm : 0 < m) (hb : Band m b lo hi) (he : b % m=(25*r+9) % m) :
    fee m r=b := by
  change m+(25*r+9) % m=b
  rw [←he,Nat.mod_eq_sub_mod hb.1,Nat.mod_eq_of_lt (show b-m < m by have := hb.2.1;omega)]
  exact Nat.add_sub_of_le hb.1

theorem Job.sieve (h : Job m n d 5 b r k fuel L) (hl : 12*(m:ℤ)^2<L)
    (hm : Sizes m u) (hh : hi < m) (hu : d≤4*u) (hb : Band m b lo hi)
    (he : fee m r=b) (hc : pick code r=k+1)
    (hs : sieve5 m d u lo hi code fuel=true) : False := by
  apply h.finish hl
  intro v hv hf
  obtain ⟨w,i,j,l,hw,ht⟩ := h.pitch.tile hu (v:=v) (by rw [hv];exact h.odd)
  obtain ⟨q,x,y,z,s,hq,t,h₁,h₂⟩ := ht.shape hm.sub h.toCase h.pitch (hw.mass.trans hv) hb
  have hf' := (hw.trans hq).free hf
  have hv' := (hw.trans hq).mass.trans hv
  have hk := t.phase h.toCase h.pitch hv'
  have h₃ := h₂.check hm hh t.hi t.hj t.hk h₁ hs (by rw [hk,hc];omega)
  rw [hk,he,hc,Nat.add_sub_cancel] at h₃
  exact (hw.trans hq).back _ _ (h.regular hv' hf' t.mark h₃)

end Triad.Local

namespace Triad.Local

variable {m n d s b r k u v L fuel lo hi code opts i t : ℕ}

theorem assemble (hp : Pitch m d) (hs : s=1 ∨ s=3 ∨ s=5)
    (hper : d*k % (4*m)=0) (he : s^2*(8*t+3)=8*(m*(n % (3*s^2))+b)+3)
    (h3 : t % 3=1 ∨ k=0 ∧ fuel=0)
    (hbig : 38*m≤n) (hno : ¬Rep m n) :
    ∃ F : ℤ, Job m n d s b (t % m) k fuel F ∧ 12*(m:ℤ)^2<F := by
  let a := n/(3*s^2)
  let g := t+3*m*a
  let F := 8*(g:ℤ)+3
  have hpos := hp.pos
  have per : (4:ℤ)*m ∣ (d:ℤ)*k := by exact_mod_cast Nat.dvd_of_mod_eq_zero hper
  have ht : (s:ℤ)^2*F = 8*((n:ℤ)*m+b)+3 := by
    have hm : n % (3*s^2)+3*s^2*a=n := Nat.mod_add_div n _
    have hh : s^2*(8*g+3)=8*(n*m+b)+3 := by
      unfold g
      linear_combination he + 8*m*hm
    unfold F
    exact_mod_cast hh
  have ho : F % 8=3 := by unfold F;omega
  have hnorm : F % (8*m)=8*((t % m:ℕ):ℤ)+3 := by
    have ht : 8*g+3 = 8*(t % m)+3+8*m*(t/m+3*a) := by
      dsimp only [g]
      linear_combination 8*(Nat.mod_add_div t m).symm
    have hh : F = 8*((t % m:ℕ):ℤ)+3+8*m*((t/m+3*a:ℕ):ℤ) := by
      dsimp only [F]
      exact_mod_cast ht
    rw [hh,Int.add_mul_emod_self_left,Int.emod_eq_of_lt]
    · positivity
    have := Nat.mod_lt t hpos
    omega
  have hdiag : F % 3=2 ∨ k=0 ∧ fuel=0 := by
    rcases h3 with ht|hk
    · left
      dsimp only [F,g]
      push_cast
      rw [mul_assoc (3:ℤ) (m:ℤ) (a:ℤ)]
      omega
    exact Or.inr hk
  refine ⟨F,⟨⟨hp.pos,ho,ht,hnorm,hs,hno⟩,hp,per,hdiag⟩,?_⟩
  have hmn : 38*(m:ℤ)≤n := by exact_mod_cast hbig
  have he := mul_le_mul_of_nonneg_right hmn (Int.natCast_nonneg m)
  have hb := Int.natCast_nonneg b
  rcases hs with rfl|rfl|rfl <;> norm_num at ht <;> nlinarith [sq_nonneg (m:ℤ)]

theorem roster_at {count : ℕ} (hs : roster m d lo hi code opts count=true)
    (hix : i<count) : slot m d lo hi code opts i=true := by
  induction count with
  | zero => omega
  | succ u ih =>
    rw [roster,Bool.and_eq_true] at hs
    by_cases hu : i=u
    · exact hu ▸ hs.1
    exact ih hs.2 (by omega)

theorem slot_lemma (hs : slot m d lo hi code opts i=true) :
    ∃ t b k, 25*t+9=m*i+b ∧ t % 3=1 ∧ Band m b lo hi ∧ pick code (t % m)=k+1 ∧ d*k % (4*m)=0 := by
  simp only [slot,decide_eq_true_eq] at hs
  obtain ⟨he,ht,h₁,h₂,h₃,h₄,h₅,h₆,hw,hk⟩ := hs
  exact ⟨_,_,_,he,ht,⟨h₁,h₂,h₃,h₄,h₅,h₆⟩,by omega,hk⟩

theorem Book.represent (h : Book m) (hn : 38*m≤n) : Rep m n := by
  cases h with
  | make d u lo hi code fuel opts hsize selected sieve =>
    obtain ⟨hm,hh,hd,hu,hsub,_,hhi⟩ := hsize
    have p : Pitch m d := ⟨by omega,hd⟩
    obtain ⟨t,b,k,he,h₃,hb,hc,hk⟩ := slot_lemma (roster_at selected (i:=n % 75) (by omega))
    have hg : 5^2*(8*t+3)=8*(m*(n % (3*5^2))+b)+3 := by
      change 5^2*(8*t+3)=8*(m*(n % 75)+b)+3
      omega
    by_contra hno
    obtain ⟨F,hj,hl⟩ := assemble p (Or.inr (Or.inr rfl)) hk hg (fuel:=fuel) (Or.inl h₃) hn hno
    have hm' : b % m=(25*(t % m)+9) % m := by
      have hmod := congrArg (fun v => v % m) he
      simp only [Nat.mul_add_mod] at hmod
      exact hmod.symm.trans (by simp [Nat.add_mod,Nat.mul_mod])
    exact hj.sieve hl ⟨p.pos,hsub,hh⟩ hhi hu hb (fee_eq p.pos hb hm') hc sieve

theorem Books.represent (h : Books u v) (hm : u ≤ m) (hh : m<v) (hn : 38*m≤n) : Rep m n := by
  induction h with
  | one h =>
    obtain rfl : m=_ := Nat.eq_of_le_of_lt_succ hm hh
    exact h.represent hn
  | @join a b c _ _ ih₁ ih₂ =>
    by_cases h : m<b
    · exact ih₁ hm h
    exact ih₂ (by omega) hh

end Triad.Local

namespace Triad.Local
variable {m n i j l r k a u v b d s z w code opts : ℕ}

theorem allAt {p : ℕ → Bool} (h : allUp p m=true) (hi : i < m) : p i=true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [allUp,Bool.and_eq_true] at h
    by_cases e : i=m
    · exact e ▸ h.1
    exact ih h.2 (by omega)

theorem lowRun_at (h : lowRun m i j l r z w=true) (ha : a<z) :
    lowPass m i j l r (lowWord w a)=true := by
  induction z generalizing a w with
  | zero => omega
  | succ z ih =>
    rw [lowRun,Bool.or_eq_true,Nat.beq_eq,Bool.and_eq_true] at h
    rcases h with rfl|⟨h₁,h₂⟩
    · have he : lowWord 0 a=0 := by
        change 0x3fffff &&& (0 >>> (22*a))=0
        simp
      simp [lowPass,he]
    cases a with
    | zero => exact h₁
    | succ a =>
      have he : lowWord w (a+1)=lowWord (Nat.shiftRight w 22) a := by
        change 0x3fffff &&& (w >>> (22*(a+1)))=0x3fffff &&& ((w >>> 22) >>> (22*a))
        rw [show 22*(a+1)=22+22*a by omega,Nat.shiftRight_add]
      rw [he]
      exact ih h₂ (by omega)

theorem lowSpec (hc : allUp (lowSlot m code opts) 27=true) (n : ℕ) :
    ∃ s b t a, let q := lowWord (lowRow code (t % m)) a
      (s=1 ∨ s=3) ∧ a<4 ∧ multL q=s ∧ costL q=b ∧
      s^2*(8*t+3)=8*(m*(n % (3*s^2))+b)+3 ∧ (t % 3=1 ∨ shL q=0 ∧ depL q=0) := by
  have h := allAt hc (i:=n % 27) (by omega)
  simp only [lowSlot,decide_eq_true_eq] at h
  obtain ⟨hs,ha,h₁,h₂,hg,h₃⟩ := h
  refine ⟨_,_,_,_,hs,ha,h₁,h₂,?_,h₃⟩
  have he (x : ℕ) (hx : x=1 ∨ x=3) : n % (3*x^2)=n % 27 % (3*x^2) := by
    symm
    apply Nat.mod_mod_of_dvd
    rcases hx with rfl|rfl <;> decide
  exact hg.trans (by conv_rhs => rw [he _ hs])

theorem lowDone (hm : 0 < m) (hh : allUp (lowSlot m code opts) 27=true)
    (ht : lowTest m code=true) (hn : 38*m≤n) : Rep m n := by
  obtain ⟨s,b,t,a,hs,ha,h₁,h₂,hg,h₃⟩ := lowSpec hh n
  let q := lowWord (lowRow code (t % m)) a
  have hq : q≠0 := by
    intro he
    have he' : multL q=s := h₁
    rw [he,show multL 0=0 from rfl] at he'
    omega
  have p : Pitch m (4*m) := ⟨hm,Or.inl rfl⟩
  have hs' : s=1 ∨ s=3 ∨ s=5 := by omega
  by_contra hno
  obtain ⟨L,hj,hl⟩ := assemble p hs' (by simp) hg h₃ hn hno
  apply hj.finish hl
  intro x hx hf
  obtain ⟨y,i,j,l,hy,hy'⟩ := p.tile (n:=m) le_rfl (v:=x) (by rw [hx];exact hj.odd)
  obtain ⟨v,e,f,g,hv,t,hij,hjk,_⟩ := hy'.sort id
  have hxy := hy.trans hv
  have hv' := hxy.mass.trans hx
  have hk := t.phase hj.toCase p hv'
  change lowTest m code=true at ht
  unfold lowTest at ht
  change e≤f at hij
  change f≤g at hjk
  have he₁ := allAt ht t.hk
  have he₂ := allAt he₁ (i:=f) (Nat.lt_succ_of_le hjk)
  have he := allAt he₂ (i:=e) (Nat.lt_succ_of_le hij)
  rw [lowEnd,force_eq,hk] at he
  have hc := lowRun_at he ha
  simp only [lowPass,Bool.or_eq_true,Nat.beq_eq,h₁,h₂] at hc
  exact hxy.back _ _ (hj.regular hv' (hxy.free hf) t.mark (hc.resolve_left hq))

theorem Low.represent (h : Low m) (hn : 38*m≤n) : Rep m n := by
  cases h with
  | rotate he =>
    rcases he with rfl|rfl
    · exact modTwo n
    exact modEighteen n
  | make code opts hm selected sieved => exact lowDone hm.1 selected sieved hn
  | rotor d u lo hi code fuel opts hsize selected sieve =>
    obtain ⟨hm,hh,hd,hu,hsub,_,hhi⟩ := hsize
    have p : Pitch m d := ⟨by omega,hd⟩
    obtain ⟨t,b,k,he,h₃,hb,hc,hk⟩ := slot_lemma (roster_at selected (i:=n % 75) (by omega))
    have hg : 5^2*(8*t+3)=8*(m*(n % (3*5^2))+b)+3 := by
      change 5^2*(8*t+3)=8*(m*(n % 75)+b)+3
      omega
    by_contra hno
    obtain ⟨F,hj,hl⟩ := assemble p (Or.inr (Or.inr rfl)) hk hg (fuel:=fuel) (Or.inl h₃) hn hno
    have hm' : b % m=(25*(t % m)+9) % m := by
      have hmod := congrArg (fun v => v % m) he
      simp only [Nat.mul_add_mod] at hmod
      exact hmod.symm.trans (by simp [Nat.add_mod,Nat.mul_mod])
    exact hj.sieve hl ⟨p.pos,hsub,hh⟩ hhi hu hb (fee_eq p.pos hb hm') hc sieve

theorem Lows.represent (h : Lows u v) (hm : u ≤ m) (hh : m<v) (hn : 38*m≤n) : Rep m n := by
  induction h with
  | one h =>
    obtain rfl : m=_ := Nat.eq_of_le_of_lt_succ hm hh
    exact h.represent hn
  | @join a b c _ _ ih₁ ih₂ =>
    by_cases h : m<b
    · exact ih₁ hm h
    exact ih₂ (by omega) hh

end Triad.Local

end A256544ProblemProof
