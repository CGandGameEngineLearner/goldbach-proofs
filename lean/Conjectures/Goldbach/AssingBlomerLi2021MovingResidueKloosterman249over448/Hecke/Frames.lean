import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Chart
-- SPDX-License-Identifier: Apache-2.0

/-! ### FiniteLocal -/

/-! The local decomposition of Selberg's identity, with both signs and all prime powers. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory
open scoped Classical ComplexConjugate

variable {p w s k d j u v : ℕ} {m n : ℤ}

def outside (w p : ℕ) (m n : ℤ) : ℂ :=
  ∑ d ∈ (den w m n).divisors.filter (fun d => ¬ p ∣ d),
    red 1 (w/d) (m/d*(n/d)) 1

def inside (w p : ℕ) (m n : ℤ) : ℂ :=
  if p ∣ w ∧ (p:ℤ) ∣ m ∧ (p:ℤ) ∣ n then red 1 (w/p) (m/p) (n/p) else 0

lemma split_local (hw : 0 < w) (hp : 0 < p) (m n : ℤ) :
    red 1 w m n = inside w p m n + outside w p m n := by
  rw [selberg hw (Nat.coprime_one_left _) m n,inside,outside,
    ←sum_filter_add_sum_filter_not _ (fun d => p ∣ d)]
  congr 1
  split
  next h =>
    obtain ⟨hd,hm,hn⟩ := h
    have hw' := Nat.div_pos (Nat.le_of_dvd hw hd) hp
    rw [selberg hw' (Nat.coprime_one_left _)]
    symm
    refine sum_bij (fun d _ => p*d) ?_ (fun d _ e _ he => Nat.mul_left_cancel hp he) ?_ ?_
    · intro d h
      obtain ⟨hd',hm',hn'⟩ := (mem_den hw').mp h
      rw [mem_filter,mem_den hw,Nat.cast_mul]
      exact ⟨⟨(Nat.dvd_div_iff_mul_dvd hd).mp hd',(Int.dvd_ediv_iff_mul_dvd hm).mp hm',
        (Int.dvd_ediv_iff_mul_dvd hn).mp hn'⟩,dvd_mul_right ..⟩
    · intro d h
      obtain ⟨h,⟨e,rfl⟩⟩ := mem_filter.mp h
      rw [mem_den hw,Nat.cast_mul,←Nat.dvd_div_iff_mul_dvd hd,
        ←Int.dvd_ediv_iff_mul_dvd hm,←Int.dvd_ediv_iff_mul_dvd hn] at h
      exact ⟨e,(mem_den hw').mpr h,rfl⟩
    intro d _
    simp only [Nat.div_div_eq_div_mul,Nat.cast_mul,Int.ediv_ediv_of_nonneg (Int.natCast_nonneg p)]
  next h =>
    apply sum_eq_zero
    intro d hd
    obtain ⟨hd,hp⟩ := mem_filter.mp hd
    obtain ⟨hdw,hdm,hdn⟩ := (mem_den hw).mp hd
    have hh : (p:ℤ) ∣ d := by exact_mod_cast hp
    exact False.elim (h ⟨hp.trans hdw,hh.trans hdm,hh.trans hdn⟩)

lemma prime_cancel (hp : p.Prime) (hd : ¬ p ∣ d) (j : ℕ) (m : ℤ) :
    (d:ℤ) ∣ (↑(p^j : ℕ):ℤ)*m ↔ (d:ℤ) ∣ m := by
  rw [Int.natCast_dvd,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast]
  exact ⟨((hp.coprime_iff_not_dvd.mpr hd).symm.pow_right j).dvd_of_dvd_mul_left,
    fun h => dvd_mul_of_dvd_right h _⟩

lemma outside_shift (hw : 0 < w) (hp : p.Prime) (j : ℕ) (m n : ℤ) :
    outside w p m ((p^j:ℕ)*n) = outside w p ((p^j:ℕ)*m) n := by
  unfold outside
  refine sum_congr ?_ ?_
  · ext d
    rw [mem_filter,mem_den hw,mem_filter,mem_den hw]
    by_cases h : p ∣ d
    · simp [h]
    rw [prime_cancel hp h,prime_cancel hp h]
  intro d hd
  obtain ⟨hd,hp'⟩ := mem_filter.mp hd
  obtain ⟨hdw,hdm,hdn⟩ := (mem_den hw).mp hd
  rw [prime_cancel hp hp'] at hdm
  rw [Int.mul_ediv_assoc _ hdn,Int.mul_ediv_assoc _ hdm,mul_left_comm,←mul_assoc]

end MovingPlane.Hecke
end

/-! ### FiniteShift -/

/-! Prime-power commutation with the correction from nonprimitive frequencies. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate

variable {p w s k d j u v : ℕ} {m n : ℤ}

lemma shift_simple (hw : 0 < w) (hp : p.Prime) (hd : ¬p ∣ w) (j : ℕ) (m n : ℤ) :
    red 1 w m ((p^j:ℕ)*n) = red 1 w ((p^j:ℕ)*m) n := by
  rw [split_local hw hp.pos m,split_local hw hp.pos ((p^j:ℕ)*m),
    outside_shift hw hp j,inside,inside,ite_eq_right (fun h => hd h.1),ite_eq_right (fun h => hd h.1)]

lemma shift_compound (hw : 0 < w) (hp : p.Prime) (j : ℕ) (m n : ℤ) :
    red 1 (p*w) (p*m) ((p^(j+1):ℕ)*n) =
      red 1 (p*w) ((p^(j+1):ℕ)*(p*m)) n +
      red 1 w m ((p^j:ℕ)*n) -
      (if (p:ℤ) ∣ n then red 1 w ((p^j:ℕ)*(p*m)) (n/p) else 0) := by
  have hp' : (p:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hw' := Nat.mul_pos hp.pos hw
  rw [split_local hw' hp.pos (p*m),split_local hw' hp.pos ((p^(j+1):ℕ)*(p*m)),
    outside_shift hw' hp (j+1),pow_succ',Nat.cast_mul,inside,inside]
  simp only [mul_assoc (p:ℤ),Nat.mul_div_cancel_left _ hp.pos,Int.mul_ediv_cancel_left _ hp',
    dvd_mul_right,true_and,ite_true]
  ring

end MovingPlane.Hecke
end

/-! ### FiniteTag -/

/-! A residue in the diagonal column, in Fourier coordinates. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate

variable {p w s k d j u v : ℕ} {m n : ℤ}

open Goldbach.Dyadic2k.HighModulus

def sel (J : Column) (s : ℕ) :=
  univ.filter (fun x : (ZMod J.n)ˣ => (s:ZMod J.k)*J.proj x = 1)
def tag (J : Column) (s : ℕ) (m n : ℤ) :=
  ∑ x ∈ sel J s, J.arithmetic m n x
def normK (k w s : ℕ) (m n : ℤ) := tag (col k w) s m n / (w:ℂ)
def jump (k w s t : ℕ) := (s:ℤ)*(↑(w/k:ℕ):ℤ)*t

lemma tag_one (J : Column) (m n : ℤ) : tag J 1 m n = J.kloosterman m n := by
  simp [tag,sel,Column.kloosterman,Column.residues]

lemma tagged_filter [NeZero k] [NeZero w] (hk : k ∣ w) (s : ℕ) (x : ZMod w) :
    (∑ z : ZMod k, ZMod.stdAddChar (-z) *
      ZMod.stdAddChar ((jump k w s z.val:ZMod w) * x)) =
      if (s:ZMod k)* ZMod.castHom hk (ZMod k) x = 1 then (k:ℂ) else 0 := by
  have h := char_filter hk (s*x)
  rw [map_mul,map_natCast] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro z _
  simp only [jump,Int.cast_mul,Int.cast_natCast]
  congr 2
  ring

lemma tag_expand [NeZero k] (hw : 0 < w) (hd : k ∣ w) (s : ℕ) (m n : ℤ) :
    (k:ℂ)*normK k w s m n = ∑ z : ZMod k, ZMod.stdAddChar (-z) *
      red 1 w (m+jump k w s z.val) n := by
  have : NeZero w := ⟨hw.ne'⟩
  rw [normK,←mul_div_assoc]
  simp only [red,←mul_div_assoc,←sum_div]
  congr 1
  rw [tag,sel,col,dite_eq_left (show 0 < w ∧ k ∣ w from ⟨hw,hd⟩),sum_filter,mul_sum]
  simp only [kl_eq,kloostermanSum,Nat.cast_one,ZMod.inv_one,mul_one,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have he (z : ZMod k) : ((↑(m+jump k w s z.val):ZMod w)*(x:ZMod w) +
      (n:ZMod w)*(↑x⁻¹:ZMod w)) = (jump k w s z.val:ZMod w)*(x:ZMod w) + 
      ((m:ZMod w)*(x:ZMod w)+(n:ZMod w)*(↑x⁻¹:ZMod w)) := by rw [Int.cast_add]; ring
  simp_rw [he,AddChar.map_add_eq_mul,←mul_assoc,←sum_mul]
  rw [tagged_filter hd]
  simp only [Column.proj,Column.arithmetic,Column.top,Nat.cast_one,ZMod.inv_one,one_mul]
  rw [mul_ite,ite_mul,mul_zero,zero_mul]
  rw [AddChar.map_add_eq_mul,ite_mul,zero_mul,mul_assoc]

end MovingPlane.Hecke
end

/-! ### FiniteMove -/

/-! Local Hecke relation at a prime away from the fixed progression modulus. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate

variable {p w s k d j u v : ℕ} {m n : ℤ}

lemma tag_simple (hw : 0 < w) (hk : k ∣ w) (hp : p.Prime) (hd : ¬p ∣ w) (j : ℕ) (m n : ℤ) :
    normK k w 1 ((p^j:ℕ)*m) ((p^j:ℕ)*n) =
    normK k w (p^j) ((p^j:ℕ)*((p^j:ℕ)*m)) n := by
  have : NeZero k := ⟨(Nat.pos_of_dvd_of_pos hk hw).ne'⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne k) : (k:ℂ) ≠ 0)
  rw [tag_expand hw hk,tag_expand hw hk]
  refine sum_congr rfl fun z _ => ?_
  rw [shift_simple hw hp hd j,show (↑(p^j:ℕ):ℤ)*((p^j:ℕ)*m+jump k w 1 z.val) =
      (p^j:ℕ)*((p^j:ℕ)*m)+jump k w (p^j) z.val by unfold jump; push_cast; ring]

lemma tag_compound (hw : 0 < w) (hk : k ∣ w) (hp : p.Prime) (j : ℕ) (m n : ℤ) :
    normK k (p*w) 1 ((p^(j+1):ℕ)*m) ((p^(j+1):ℕ)*n) =
    normK k (p*w) (p^(j+1)) ((p^(j+1):ℕ)*((p^(j+1):ℕ)*m)) n +
      normK k w 1 ((p^j:ℕ)*m) ((p^j:ℕ)*n) -
      if (p:ℤ) ∣ n then normK k w (p^(j+1)) ((p^j:ℕ)*((p^(j+1):ℕ)*m)) (n/p) else 0 := by
  have : NeZero k := ⟨(Nat.pos_of_dvd_of_pos hk hw).ne'⟩
  have hw' := Nat.mul_pos hp.pos hw
  have hk' := hk.trans (dvd_mul_left w p)
  have h₂ (t : ℕ) : (↑(p^(j+1):ℕ):ℤ)*m+jump k (p*w) 1 t =
      p*((p^j:ℕ)*m+jump k w 1 t) := by
    rw [jump,jump,Nat.mul_div_assoc p hk,pow_succ']
    push_cast
    ring
  have h₃ (t : ℕ) : (↑(p^(j+1):ℕ):ℤ)*(p*((p^j:ℕ)*m+jump k w 1 t)) =
      (p^(j+1):ℕ)*((p^(j+1):ℕ)*m)+jump k (p*w) (p^(j+1)) t := by
    rw [←h₂]
    unfold jump
    push_cast
    ring
  have h₄ (t : ℕ) : (↑(p^j:ℕ):ℤ)*(p*((p^j:ℕ)*m+jump k w 1 t)) =
      (p^j:ℕ)*((p^(j+1):ℕ)*m)+jump k w (p^(j+1)) t := by
    rw [←h₂,jump,jump,Nat.mul_div_assoc p hk]
    push_cast
    ring
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne k) : (k:ℂ) ≠ 0)
  rw [mul_sub,mul_add,mul_ite,mul_zero,tag_expand hw' hk',tag_expand hw' hk',
    tag_expand hw hk,tag_expand hw hk]
  simp_rw [h₂,shift_compound hw hp j,h₃,h₄,mul_sub,mul_add,mul_ite,mul_zero,sum_sub_distrib,
    sum_add_distrib,sum_ite_irrel,sum_const_zero]

end MovingPlane.Hecke
end

/-! ### FiniteChannel -/

/-! The two copies of the congruence action and the change of residue between them. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate

variable {p w s k d j u v : ℕ} {m n : ℤ}

open Motion
variable {L : Level} {t : ℕ} {x y : Motion}

def channel (L : Level) (s : ℕ) : Set Motion := {x | ∃ a b c d : ℤ, 
  Level.coord 1 x a b c d ∧ (L.q:ℤ) ∣ c ∧ (s:ZMod L.k)*d = 1}

lemma channel_form {a b c d : ℤ} (h : Level.coord 1 x a b c d) (hc : (L.q:ℤ) ∣ c)
    (hs : (s:ZMod L.k)*d = 1) : (a:ZMod L.k)=s := by
  have ha := congrArg (fun z : ℤ => (z:ZMod L.k)) (Level.straight_det h)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_one,L.zero_res hc,mul_zero,sub_zero] at ha
  exact ((mul_one _).symm.trans ((congrArg ((a:ZMod L.k)*·) hs.symm).trans
    ((mul_left_comm ..).trans (by rw [ha,mul_one]))))

lemma channel_one (L : Level) : channel L 1 = L.straight := by
  ext x
  constructor
  · rintro ⟨a,b,c,d,h,hc,hd⟩
    exact ⟨a,b,c,d,h,hc,by simpa using channel_form h hc hd,by simpa using hd⟩
  rintro ⟨a,b,c,d,h,hc,ha,hd⟩
  exact ⟨a,b,c,d,h,hc,by simp [hd]⟩

lemma channel_inv (hst : (t:ZMod L.k)*s=1) (hx : x ∈ channel L s) :
    x⁻¹ ∈ channel L t := by
  obtain ⟨a,b,c,d,h,hc,hd⟩ := hx
  have ha := channel_form h hc hd
  obtain ⟨ha',hb',hc',hd'⟩ := h
  exact ⟨d,-b,-c,a,by simp [Level.coord,inv_a,inv_b,inv_c,inv_d,ha',hb',hc',hd'],
    dvd_neg.mpr hc,ha.symm ▸ hst⟩

lemma channel_mul {r : ℕ} (hst : (r:ZMod L.k)=s*t)
    (hx : x ∈ channel L s) (hy : y ∈ channel L t) : x*y ∈ channel L r := by
  obtain ⟨a,b,c,d,⟨ha,hb,hc,hd⟩,hz,hu⟩ := hx
  obtain ⟨e,f,g,h,⟨he,hf,hg,hh⟩,hz',hu'⟩ := hy
  exact ⟨a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h,
    by simp [Level.coord,mul_a,mul_b,mul_c,mul_d,ha,hb,hc,hd,he,hf,hg,hh],
    dvd_add (dvd_mul_of_dvd_left hz _) (dvd_mul_of_dvd_right hz' _),
    by rw [hst,Int.cast_add,Int.cast_mul,Int.cast_mul,L.zero_res hz,zero_mul,zero_add,
      mul_mul_mul_comm,hu,hu',one_mul]⟩

def relay (s t : ℕ) (a b : Bool) := if a=b then 1 else if a then t else s

def system (L : Level) (s t : ℕ) (h : (s:ZMod L.k)*t=1) : ChartGroup where
  link a b := channel L (relay s t a b)
  id i := by rw [relay,ite_eq_left rfl,channel_one]; exact L.straight_one
  inv := by
    intro i j x hx
    apply channel_inv _ hx
    cases i <;> cases j <;> simp [relay,h,mul_comm (t:ZMod L.k)]
  comp := by
    intro i j k x y hx hy
    apply channel_mul _ hx hy
    cases i <;> cases j <;> cases k <;> simp [relay,h,mul_comm (t:ZMod L.k)]

def room (L : Level) (s t : ℕ) (h : (s:ZMod L.k)*t=1) (B : ℝ) : Room (system L s t h) where
  box := slab B
  meas := slab_meas B
  finite := slab_finite B
  hits _ _ := (finite_coords one_pos B).subset fun _ hx =>
    let ⟨a,b,c,d,hc,_⟩ := hx.1
    ⟨⟨a,b,c,d,hc⟩,hx.2⟩

end MovingPlane.Hecke
end

/-! ### FiniteSelect -/

/-! Identifying the arithmetic column of a general residue. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate

variable {p w s k d j u v : ℕ} {m n : ℤ}

variable {G : ChartGroup} {J : Column} {i b : Bool} {L : Level}

def Selects (J : Column) (s : ℕ) (G : ChartGroup) (i b : Bool) :=
  ∀ x : Motion, x ∈ G.link i b ∧ x.c = J.c ↔ ∃ a ∈ sel J s, J.rep a x

lemma select_form {x : Motion} {a c d : ℤ} (h : Level.coord J.T x a c J.n d)
    (hs : (s:ZMod J.k)*d=1) : ∃ u ∈ sel J s, J.rep u x := by
  have he : (J.R:ZMod J.n)*a*d = 1 := by
    have hh := congrArg (fun z : ℤ => (z:ZMod J.n)) (Column.coord_det h)
    simpa using hh
  let u : (ZMod J.n)ˣ := ⟨d,J.R*(a:ZMod J.n),by rw [mul_comm]; exact he,he⟩
  refine ⟨u,mem_filter.mpr ⟨mem_univ _,?_⟩,a,c,d,h,J.top_unique u _ he,rfl⟩
  change (s:ZMod J.k)*J.proj (d:ZMod J.n)=1
  rw [map_intCast,hs]

lemma select_channel (hw : 0 < w) (hd : L.q ∣ w) (hg : G.link i b = channel L s) :
    Selects (col L.k w) s G i b := by
  rw [col_eq L hw hd]
  let J := L.diagonal hw hd
  have ht : J.T=1 := by simp [J,Column.T,Level.diagonal]
  intro x
  rw [hg,Level.diagonal_c]
  constructor
  · rintro ⟨⟨a,c,f,d,h,_,hv⟩,he⟩
    have eq : f = w := by exact_mod_cast (((Level.straight_coord ..).mp h).2.2.1.symm.trans he)
    subst f
    rw [←ht] at h
    exact select_form (J:=J) h hv
  rintro ⟨z,hz,a,c,d,h,ha,hd'⟩
  change Level.coord J.T x a c w d at h
  rw [ht] at h
  have hz' : (s:ZMod J.k)*J.proj (z:ZMod J.n)=1 := (mem_filter.mp hz).2
  change (d:ZMod J.n)=(z:ZMod J.n) at hd'
  rw [←hd',map_intCast] at hz'
  exact ⟨⟨a,c,w,d,h,by exact_mod_cast hd,hz'⟩,by simpa using ((Level.straight_coord ..).mp h).2.2.1⟩

end MovingPlane.Hecke
end

/-! ### FiniteSlice -/

/-! The fibre formula for the two orientations of a tagged congruence action. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate

variable {p w s k d j u v : ℕ} {m n : ℤ}

open Motion Column
variable {G : ChartGroup} {E : Room G} {J : Column} {i j r l : Bool} {F H : Amplitude}
  {x : (ZMod J.n)ˣ}

lemma active_rep (hs : Selects J s G r l) (hf : Packet E (mode i m F)) (hh : Packet E (mode j n H))
    {p : Motion} (hp : J.rep x p) (hx : x ∈ sel J s) {y : Chart} (hy : value i j m n F H y p ≠ 0) :
    p ∈ E.fibre r l J.c := by
  have hv : p.restore y ∈ E.box := by
    by_contra h
    exact left_ne_zero_of_mul hy (hf.outside _ h)
  have hw : p.move (p.restore y) ∈ E.box := by
    by_contra h
    exact right_ne_zero_of_mul hy (by rw [hh.outside _ h,map_zero])
  exact mem_filter.mpr ⟨E.mem_active.mpr ⟨((hs p).mpr ⟨x,hx,hp⟩).1,p.restore y,hv,hw⟩,hp.pc⟩

set_option maxHeartbeats 700000 in
theorem sum_tag (hs : Selects J s G r l) (hF : OnAxis i F) (hH : OnAxis j H)
    (hf : Packet E (mode i m F)) (hh : Packet E (mode j n H)) (y : Chart) :
    (∑ p ∈ E.fibre r l J.c, value i j m n F H y p) =
      tag J s m n * J.smooth i j m n F H y := by
  have hv (p : Motion) (h : p ∈ E.fibre r l J.c) : ∃ u ∈ sel J s, J.rep u p := by
    obtain ⟨hl,hc⟩ := mem_filter.mp h
    exact (hs p).mp ⟨(E.mem_active.mp hl).1,hc⟩
  choose! x hx hr using hv
  have hu (p : Motion) (hp : p ∈ E.fibre r l J.c) (ha : value i j m n F H y p ≠ 0) :=
    value_active hF hH (show p.c ≠ 0 by rw [(hr p hp).pc]; exact J.cp.ne') ha
  rw [tag,sum_mul]
  refine sum_bij_ne_zero (fun p _ _ => x p) (fun p hp _ => hx p hp) ?_ ?_ ?_
  · intro p hp ha q hq hb he
    have hp' := hr p hp
    rw [he] at hp'
    obtain ⟨h₁,h₂,h₃⟩ := hu p hp ha
    exact lift_unique hp' (hr q hq) h₁ h₂ h₃ (hu q hq hb).2.2
  · intro u h₀ h
    obtain ⟨hi,hj⟩ := smooth_active hF hH (right_ne_zero_of_mul h)
    obtain ⟨p,hp,hy⟩ := J.lift u hi hj
    have h' : value i j m n F H y p ≠ 0 := (hp.phase hi hj hy m n F H).symm ▸ h
    have hl := active_rep hs hf hh hp h₀ h'
    exact ⟨p,hl,h',(hr p hl).unique hp⟩
  intro p hp h
  obtain ⟨hi,hj,hv⟩ := hu p hp h
  exact (hr p hp).phase hi hj hv m n F H

theorem tagged_slice (hs : Selects J s G r l) (hF : OnAxis i F) (hH : OnAxis j H)
    (hf : Packet E (mode i m F)) (hh : Packet E (mode j n H)) :
    E.slice r l J.c (mode i m F) (mode j n H) =
      (((J.c^2)⁻¹:ℝ):ℂ) * (tag J s m n * ∫ y, J.smooth i j m n F H y) := by
  rw [Room.slice_integral J.cp.ne' hf hh.toRegular]
  congr 1
  rw [←integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => sum_tag hs hF hH hf hh y)


end MovingPlane.Hecke
end

/-! ### FiniteZero -/

/-! Cauchy for the zero column, without any assumption on overlap of the supports. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
variable {L : Level} {s t : ℕ} {B W D : ℝ} {U V : Strip} {i j r l : Bool}
    {a : Batch U i} {b : Batch V j} {h : (s:ZMod L.k)*t=1}

open Motion

variable {G : ChartGroup} {E : Room G} {f g : Chart → ℂ}

def parallel (G : ChartGroup) : ChartGroup where
  link i j := {x | x ∈ G.link i j ∧ x.c=0}
  id i := ⟨G.id i,one_c⟩
  inv h := ⟨G.inv h.1,by rw [inv_c,h.2,neg_zero]⟩
  comp h g := ⟨G.comp h.1 g.1,by rw [mul_c,h.2,g.2,zero_mul,mul_zero,add_zero]⟩

def floorRoom (E : Room G) : Room (parallel G) where
  box := E.box
  meas := E.meas
  finite := E.finite
  hits i j := (E.hits i j).subset fun _ h => ⟨h.1.1,h.2⟩

lemma floor_packet (hf : Packet E f) : Packet (floorRoom E) f :=
  ⟨hf.toRegular,hf.outside⟩

lemma floor_corr (hf : Packet E f) (hg : Regular g) (i j : Bool) :
    (floorRoom E).corr i j f g = E.slice i j 0 f g := by
  have he : (floorRoom E).active i j = E.fibre i j 0 := by
    ext x
    rw [Room.fibre,mem_filter,Room.mem_active,Room.mem_active]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rw [Room.corr_eq (floor_packet hf) hg,Room.slice,he]

lemma floor_cs (hf : Packet E f) (hg : Packet E g) (i j : Bool) :
    ‖E.slice i j 0 f g‖ ≤
      Real.sqrt ‖E.slice i i 0 f f‖ * Real.sqrt ‖E.slice j j 0 g g‖ := by
  rw [←floor_corr hf hg.toRegular,←floor_corr hf hf.toRegular,←floor_corr hg hg.toRegular]
  exact Room.cauchy (floor_packet hf) (floor_packet hg) i j

lemma internal_link (h : (s:ZMod L.k)*t=1) (r : Bool) :
    (system L s t h).link r r = L.straight := by
  change channel L (relay s t r r) = _
  rw [relay,ite_eq_left rfl,channel_one]

lemma internal_active (h : (s:ZMod L.k)*t=1) (B : ℝ) (r i : Bool) :
    (room L s t h B).active r r = (flat L B).active i i := by
  ext x
  rw [Room.mem_active,Room.mem_active,internal_link]
  rfl

lemma internal_corr (h : (s:ZMod L.k)*t=1) (B : ℝ) (r i : Bool) (f : Chart → ℂ) :
    (room L s t h B).corr r r f f = (flat L B).corr i i f f := by
  simp only [Room.corr,Room.orbit,internal_active h B r i]

lemma internal_zero (h : (s:ZMod L.k)*t=1) (B : ℝ) (r : Bool) (a : Batch U i) :
    (room L s t h B).slice r r 0 a.signal a.signal = zero a L B := by
  simp only [zero,Room.slice,Room.fibre,internal_active h B r i]

end MovingPlane.Hecke
end
