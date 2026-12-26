import Conjectures.Oeis.A256544Problem.Balance
import Conjectures.Oeis.A256544Problem.Ranges
import Conjectures.Oeis.A256544Problem.Ruling

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad.Grid
variable {i j k T c s l w u v tbl caps r : ℕ} {E : Vec} {M : ℤ}
variable {Q : ℕ → ℕ} {p : Box} {q : ℕ → ℤ} {dict : ℕ → ℕ}

def Lists (tbl l s : ℕ) (Q : ℕ → ℕ) :=
  ∃ i<length tbl l, polarity (entry tbl l i)=s ∧
    ∀ j<15, take15 (data (entry tbl l i)) j=Q j

theorem Covers.lists (h : Covers Q p) (he : p.listed s tbl l i=true) : Lists tbl l s Q := by
  simp only [Box.listed,force_eq,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,nadd] at he
  refine ⟨i,by omega,he.2.1,?_⟩
  intro j hj
  have ha := all_at he.2.2 hj
  simp only [Bool.and_eq_true,Nat.beq_eq] at ha
  have hh := h _ hj
  unfold Held at hh
  omega

theorem Covers.safe (h : Covers Q p) (hm : 0<M) (hc : InCell c E M)
    (hs : s<8) (hq : Meets s (fun j => (Q j:ℤ)-16384) E M) (i : ℕ) (_ : i<64) :
    Safe E M (boundedRow c s p i) := by
  simp only [boundedRow,force_eq,Nat.ble_eq]
  split
  · exact hc.safe_root (by omega)
  split
  · rename_i hg
    let j := Nat.mod (Nat.sub i 17) 15
    have hj : j<15 := Nat.mod_lt _ (by decide)
    change p.hi j≤32767 at hg
    have hd := h j hj
    have ha : 0≤(normal s j).dot E+((p.hi j:ℤ)-16384)*M := by
      have : Q j≤p.hi j := hd.2.2.1
      exact (hq j hj).trans (add_le_add_right (mul_le_mul_of_nonneg_right (by dsimp;omega) hm.le) _)
    have he := safe_of (normal_abs hs hj) (b:=(p.hi j:ℤ)-16384) (by omega) (by omega) ha
    change Safe E M (row s p.hi j)
    simpa only [row,force_eq,vecCodes,codeOf,sub_add_cancel,Int.toNat_natCast] using he
  exact hc.safe_root (by decide)

theorem walk_sound (hm : 0<M) (hc : InCell c E M) (hs : s<8)
    (hq : Meets s (fun j => (Q j:ℤ)-16384) E M) (ht : Totals Q (goal s))
    (h : Covers Q p) (hw : walk dict c l s tbl k u p r=true) : Lists tbl l s Q := by
  induction u generalizing p r with
  | zero => contradiction
  | succ u ih =>
    have htight := h.tight ht
    have haxis := h.axes ht
    rw [walk] at hw
    simp only [Nat.ble_eq,Nat.beq_eq] at hw
    split_ifs at hw
    · rw [no_gap (h r (by omega))] at hw;contradiction
    · rw [no_fail (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) ht.diag] at hw
      contradiction
    · have e := ht.leg (r-16) (by omega)
      simp only [nsub,ndiv,nadd] at hw
      rw [no_fail (h _ (by omega)) (h _ (by omega)) (h _ (by omega)) e] at hw
      contradiction
    · rw [nsub] at hw
      rw [no_gap (haxis (r-22) (by omega))] at hw;contradiction
    · rw [no_fail (haxis 0 (by decide)) (haxis 1 (by decide)) (haxis 2 (by decide)) ht.diag] at hw
      contradiction
    · exact htight.lists hw
    · exact (conflict_sound hm (htight.safe hm hc hs hq) hw).elim
    simp only [force_eq,Bool.and_eq_true,nadd,nsub,nmul,ndiv,nmod] at hw
    rcases htight.split (i:=(r-4096) % 9) (by omega) with he|he
    · exact ih he hw.1
    exact ih he hw.2

def Fits (s : ℕ) (q : ℕ → ℤ) (E : Vec) (M : ℤ) :=
  ∀ i<15, 0≤(normal s i).dot E+q i*M ∧ (normal s i).dot E+q i*M≤1674*M

def MatchMod (c l s w : ℕ) (q : ℕ → ℤ) :=
  ∀ i<15, q i % 2700=(res c l s w i:ℤ) % 2700

def liftQ (q : ℕ → ℤ) (i : ℕ) := (q i+16384).toNat

theorem res_small : res c l s w i≤5398 := by
  simp only [res,force_eq,nadd,baseResidue,stepResidue]
  omega

theorem opp (h : s=0 ∨ s=4) (j : ℕ) (v : Vec) :
    (normal (4-s) j).dot v= -(normal s j).dot v := by
  rw [normal_apply,normal_apply]
  rcases h with rfl|rfl <;> norm_num [sign,Vec.mirror]

theorem Caps.bound (hb : Caps caps E M) (hm : 0<M) (hs : s=0 ∨ s=4)
    (hq : Fits s q E M) (hj : j<15) :
    32768-(take15 caps (s/4*15+j):ℤ)≤q j+16384 ∧
    q j+16384≤(take15 caps ((4-s)/4*15+j):ℤ)+1674 := by
  have h₁ := hb s hs j hj
  have h₂ := hb (4-s) (by omega) j hj
  rw [opp hs] at h₂
  have ⟨ha,hb⟩ := hq j hj
  unfold read15 at h₁ h₂
  have he : 0<((take15 caps (s/4*15+j):ℤ)-16384+1+q j)*M := by
    linarith only [ha,h₁]
  have he' : 0<((take15 caps ((4-s)/4*15+j):ℤ)-16384+1+1674-q j)*M := by
    linarith only [hb,h₂]
  have := pos_of_mul_pos_left he hm.le
  have := pos_of_mul_pos_left he' hm.le
  omega

theorem Caps.lift (hb : Caps caps E M) (hm : 0<M) (hs : s=0 ∨ s=4)
    (hq : Fits s q E M) (hj : j<15) : (liftQ q j:ℤ)=q j+16384 := by
  have := (hb.bound hm hs hq hj).1
  have := take15_lim caps (s/4*15+j)
  exact Int.toNat_of_nonneg (by omega)

theorem Caps.begin (hb : Caps caps E M) (hm : 0<M) (hs : s=0 ∨ s=4)
    (hq : Fits s q E M) (he : MatchMod c l s w q) :
    Covers (liftQ q) (beginBox c l caps s w) := by
  intro j hj
  have hr := hb.lift hm hs hq hj
  have ha := hb.bound hm hs hq hj
  have hw := he j hj
  simp only [beginBox,force_eq,Nat.beq_eq,nadd,nsub,nmod]
  rw [show (if s=0 then (0:ℕ) else 15)=s/4*15 by split <;> omega,
      show (if s=0 then (15:ℕ) else 0)=(4-s)/4*15 by split <;> omega]
  exact align (take15_lim _ _) res_small (by omega) (by omega) (by omega)

end Triad.Grid

namespace Triad.Grid
variable {i j k T c s l w u v tbl caps r N book d b t : ℕ} {E : Vec} {M : ℤ}
variable {q : ℕ → ℤ} {dict : ℕ → ℕ}

def totalZ (s : ℕ) : ℤ := if s=0 then 0 else 2700
structure Query (c l s : ℕ) (q : ℕ → ℤ) (E : Vec) (M : ℤ) : Prop where
  branch : l<36
  pole : s=0 ∨ s=4
  fits : Fits s q E M
  modEq : ∃ w<27, MatchMod c l s w q
  diag : q 0+q 1+q 2=totalZ s
  side : ∀ j<6, q (j/2)+q (j+3)+q (j+9)=totalZ s

theorem Query.total (h : Query c l s q E M) (hm : 0<M) (hb : Caps caps E M) :
    Totals (liftQ q) (goal s) := by
  have ha {j : ℕ} (hj : j<15) := hb.lift hm h.pole h.fits hj
  have e : (goal s:ℤ)=totalZ s+49152 := by
    rcases h.pole with rfl|rfl <;> decide
  constructor
  · have := ha (j:=0) (by decide)
    have := ha (j:=1) (by decide)
    have := ha (j:=2) (by decide)
    have := h.diag
    omega
  intro j hj
  have := ha (j:=j/2) (by omega)
  have := ha (j:=j+3) (by omega)
  have := ha (j:=j+9) (by omega)
  have := h.side j hj
  omega

def Represents (e s : ℕ) (q : ℕ → ℤ) :=
  polarity e=s ∧ ∀ j<15, read15 (data e) j=q j

theorem Recorded.read (hr : Recorded c tbl) (hm : 0<M) (hc : InCell c E M)
    (hq : Query c l s q E M) :
    ∃ i<length tbl l, Represents (entry tbl l i) s q := by
  obtain ⟨dict,caps,certs,roots,kids,hs,hw⟩ := hr
  have hb := hc.bounds hm hs
  have hl := all_at hw hq.branch
  simp only [force_eq] at hl
  obtain ⟨w,hw,hd⟩ := hq.modEq
  have hg : w*2+s/4<54 := by have := hq.pole;omega
  have hk := all_at hl hg
  simp only [force_eq,nmul,ndiv,nmod] at hk
  rw [show 4*((w*2+s/4) % 2)=s by have := hq.pole;omega,
      show (w*2+s/4)/2=w by have := hq.pole;omega] at hk
  have hi : Meets s (fun j => (liftQ q j:ℤ)-16384) E M := by
    intro j hj
    dsimp
    rw [hb.lift hm hq.pole hq.fits hj,add_sub_cancel_right]
    exact (hq.fits _ hj).1
  obtain ⟨i,ha,he,hv⟩ := walk_sound hm hc (by have := hq.pole;omega) hi
    (hq.total hm hb) (hb.begin hm hq.pole hq.fits hd) hk
  refine ⟨i,ha,he,?_⟩
  intro j hj
  rw [read15,hv j hj,hb.lift hm hq.pole hq.fits hj,add_sub_cancel_right]

theorem Matched.select (h : Matched c tbl N book) (hm : 0<M) (hc : InCell c E M)
    (hl : l<36) (hd : d<9) (hb : altD c l d=b)
    (hi : i<length tbl l) (hj : j<length tbl b) (ho : l<b ∨ l=b ∧ i≤j)
    (hs : polarity (entry tbl l i)<8)
    (ht : axisD d+polarity (entry tbl b j)<8)
    (ha : Meets (polarity (entry tbl l i)) (read15 (data (entry tbl l i))) E M)
    (hz : Meets (axisD d+polarity (entry tbl b j)) (read15 (data (entry tbl b j))) E M) :
    ∃ idx<N, matchesAt (mark book idx) l d i j=true := by
  obtain ⟨dict,mix,hx⟩ := h
  have hw := all_at hx hl
  simp only [Bool.or_eq_true,Nat.beq_eq] at hw
  have hw' := all_at (hw.resolve_left (by omega)) hd
  simp only [matchClass,force_eq,hb,Bool.or_eq_true,Nat.ble_eq,nadd] at hw'
  have hw'' := all_at (hw'.resolve_left (by omega)) hi
  have hk := all_at hw'' hj
  simp only [Bool.or_eq_true,Bool.and_eq_true,force_eq,Nat.beq_eq,Nat.ble_eq,nadd] at hk
  have hq := hk.resolve_left (by omega)
  unfold certify at hq
  split at hq
  · simp only [force_eq,Bool.and_eq_true,Nat.ble_eq,nadd] at hq
    exact ⟨_,hq.1,hq.2⟩
  simp only [force_eq,nadd] at hq
  exact (hc.pair_contra hm ha hz hs ht hq).elim

end Triad.Grid

namespace Triad.Grid

def payCost (d : Trio) (j : ℕ) : ℤ :=
  if j<3 then 0 else if j<9 then 6*d.nth ((j-3)/2) else
  if j<15 then -6*d.nth ((j-9)/2) else if j=15 then -114 else 186

def Room (M : ℤ) (E : Vec) (d : Trio) : Prop :=
  ∀ i<17, 0≤obs E i+payCost d i*M

def advance (M : ℤ) (E : Vec) (e : Arrow) : Vec :=
  ((E.rotate e.t).add (e.D.sc M)).sc e.s

structure Permitted (M : ℤ) (E : Vec) (Z : Tile) : Prop where
  root : Room M E Z.c
  first : Room (9*M) (advance M E Z.u) Z.u.dst
  second : Room (9*M) (advance M E Z.v) Z.v.dst

def Vec.five (v : Vec) : Vec :=
  ⟨25*v.a,9*v.b+16*v.c+6*v.x,16*v.b+9*v.c-6*v.x,48*(v.b-v.c)+7*v.x,
    5*(4*v.z-3*v.y),5*(3*v.z+4*v.y)⟩

def joint (X Y : Tile) : Vec :=
  let a := uv false X.c.a X.u X.u.t
  let b := uv true Y.c.a Y.u (transport Y.u.t)
  ⟨0,18*X.c.a,-18*X.c.a,3*(7*X.c.a-25*Y.c.a),a.1-b.1,a.2-b.2⟩

def Lay (M : ℤ) (E F : Vec) (X Y : Tile) :=
  (E.five.sc 3).add ((joint X Y).sc M)=F.sc 75

theorem Permitted.swap {M : ℤ} {E : Vec} {Z : Tile}
    (h : Permitted M E Z) : Permitted M E Z.swap := ⟨h.root,h.second,h.first⟩

theorem Permitted.order {M : ℤ} {E : Vec} {Z : Tile}
    (h : Permitted M E Z) (post : Bool) : Permitted M E (Z.order post) := by
  unfold Tile.order
  split
  · exact h
  exact h.swap

end Triad.Grid

namespace Triad.Grid
variable {M : ℤ} {E : Vec} {c l i j k a b u t s n N book dataX tbl db d : ℕ}
variable {q : ℕ → ℤ}

theorem Archive.get (h : Archive db a b) (hi : a ≤ i) (hj : i < b) : Sheet (page db i) := by
  induction h with
  | leaf x c0 he hx =>
    rw [show i=x by omega,he]
    exact hx
  | @join x y z _ _ ih ig =>
    by_cases e : i < y
    · exact ih hi e
    exact ig (by omega) hj

theorem Rows.get (h : Rows db a b) (hi : a ≤ i) (hj : i < b) :
    ∃ r, rowCheck db i r=true := by
  induction h with
  | one x data hx =>
    rw [show i=x by omega]
    exact ⟨data,hx⟩
  | @join x y z _ _ ih ig =>
    by_cases e : i < y
    · exact ih hi e
    exact ig (by omega) hj

def Catalogue (db : ℕ) := Rows db 0 39 ∧ Archive db 0 409

theorem Catalogue.exists_sheet (h : Catalogue db) (w : Trio)
    (ha : |w.a|≤19) (hb : |w.b|≤19) (hc : |w.c|≤19) (hr : (w.a+w.b+w.c) % 25=0) :
    ∃ p<6, ∃ z, Sheet z ∧ w.turn p=rootTrio z := by
  rw [abs_le] at ha hb hc
  let x := (w.a+19).toNat
  let y := (w.b+19).toNat
  let v := ((w.a+w.b+w.c)/25+2).toNat
  have hx : x<39 := by dsimp only [x];omega
  have hy : y<39 := by dsimp only [y];omega
  have hv : v<5 := by dsimp only [v];omega
  have he : raw x y v=w := by
    cases w
    simp only [raw,Trio.mk.injEq,x,y,v] at *
    omega
  obtain ⟨r,hd⟩ := h.1.get (Nat.zero_le _) hx
  have hw := all_at hd hy
  have hk := all_at hw hv
  simp only [force_eq,directs,he,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,Nat.ble_eq] at hk
  obtain ⟨hk₁,hk₂⟩ := hk.resolve_left (by omega)
  exact ⟨_,Nat.mod_lt _ (by decide : 0<6),_,h.2.get (Nat.zero_le _) (by omega),hk₂⟩

theorem Sheet.reach (h : Sheet c) (hm : 0<M) (hc : InCell c E M) :
    ∃ tbl N book, Recorded c tbl ∧ Matched c tbl N book ∧ Rated c tbl book 0 N := by
  cases h with
  | empty z hf => exact (conflict_sound hm hc.safe hf).elim
  | full hu hv hw => exact ⟨_,_,_,hu,hv,hw⟩

theorem Rated.get (h : Rated c tbl book a b) (hi : a ≤ i) (hj : i < b) :
    ∃ code, item c tbl (mark book i) code=true := by
  induction h with
  | make l n gs hv =>
    have hb := all_at hv (by omega : i-l < n)
    simp only [force_eq,nadd,Nat.add_sub_of_le hi] at hb
    exact ⟨_,hb⟩
  | @join x y z _ _ ih ig =>
    by_cases e : i < y
    · exact ih hi e
    exact ig (by omega) hj

theorem normal_alt (E : Vec) (j : ℕ) (ht : t<4) (hs : s=0 ∨ s=4) :
    (normal (t+s) j).dot E=(normal s j).dot (E.mirror t) := by
  rw [normal_apply,normal_apply]
  interval_cases t <;> rcases hs with rfl|rfl <;> norm_num [Vec.mirror,sign]

theorem Represents.meets (h : Represents u s q) (hf : Fits s q (E.mirror t) M)
    (ht : t<4) (hs : s=0 ∨ s=4) :
    Meets (t+polarity u) (read15 (data u)) E M := by
  intro j hj
  rw [h.1,normal_alt _ _ ht hs,h.2 _ hj]
  exact (hf j hj).1

def arrowOf (t s : ℕ) (q : ℕ → ℤ) : Arrow :=
  ⟨t,sign s,fromVec q t (sign s),fromCost q⟩

theorem Represents.edge (h : Represents u s q) (t : ℕ) :
    edge t u=arrowOf t s q := by
  have hv (i : ℕ) (hi : i<9) := h.2 i (by omega)
  simp only [Grid.edge,arrowOf,fromVec,fromCost,moveCost,h.1]
  norm_num [hv]

def Governed (h : Trio) (Z : Tile) : Prop := ∃ r b, rule r b h Z=true

theorem Matched.extract (hv : Matched c tbl N book) (hw : Rated c tbl book 0 N)
    (hm : 0<M) (hc : InCell c E M) (hl : l<36) (hd : d<9)
    (hb : altD c l d=b)
    (hi : i < length tbl l) (hj : j < length tbl b) (ho : l < b ∨ l=b ∧ i ≤ j)
    (hs : polarity (entry tbl l i)<8)
    (ht : axisD d+polarity (entry tbl b j)<8)
    (ha : Meets (polarity (entry tbl l i)) (read15 (data (entry tbl l i))) E M)
    (hz : Meets (axisD d+polarity (entry tbl b j)) (read15 (data (entry tbl b j))) E M) :
    Governed (startMod c l (d % 3))
      ⟨rootTrio c,edge 0 (entry tbl l i),edge (axisD d) (entry tbl b j)⟩ := by
  obtain ⟨idx,hle,hz⟩ := hv.select hm hc hl hd hb hi hj ho hs ht ha hz
  obtain ⟨code,hk⟩ := hw.get (Nat.zero_le _) hle
  simp only [matchesAt,Bool.and_eq_true,Nat.beq_eq] at hz
  obtain ⟨⟨⟨hl',hd'⟩,hi'⟩,hj'⟩ := hz
  simp only [item,takePair,force_eq,hl',hd',hi',hj',hb,nmod] at hk
  exact ⟨_,_,hk⟩

end Triad.Grid

end A256544ProblemProof
