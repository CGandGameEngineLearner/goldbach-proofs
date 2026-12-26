import Conjectures.Oeis.A256544Problem.Grid
import Mathlib
import Conjectures.Oeis.A256544Problem.Ranges

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad.Grid

variable {M : ℤ} {u v E : Vec} {w z k i p : ℕ}

@[simp] theorem force_eq {α : Sort _} (v : ℕ) (f : ℕ → α) : force v f=f v := by
  cases v <;> rfl

theorem Vec.num_add (u v : Vec) : (u.add v).num=u.num+v.num := by
  simp only [num,add];ring
theorem Vec.num_sc (u : Vec) (a : ℤ) : (u.sc a).num=a*u.num := by
  simp only [num,sc];ring
theorem Vec.dot_add (u v E : Vec) : (u.add v).dot E=u.dot E+v.dot E := by
  simp only [dot,add];ring
theorem Vec.dot_sc (u E : Vec) (a : ℤ) : (u.sc a).dot E=a*u.dot E := by
  simp only [dot,sc];ring
theorem Vec.at_add (u v : Vec) (i : ℕ) :
    (u.add v).atN i=u.atN i+v.atN i := by
  unfold atN;split <;> rfl
theorem Vec.at_sc (u : Vec) (i : ℕ) (a : ℤ) :
    (u.sc a).atN i=a*u.atN i := by
  unfold atN;split <;> rfl

theorem Vec.num_zero (h : v.num=0) (hs : ∀ j, |v.atN j| < 281474976710656) : v=Vec.nn := by
  have step (a b : ℤ) (ha : |a|<281474976710656) (he : a+281474976710656*b=0) :
      a=0 ∧ b=0 := by rw [abs_lt] at ha;omega
  have h₀ := step _ _ (hs 0) h
  have h₁ := step _ _ (hs 1) h₀.2
  have h₂ := step _ _ (hs 2) h₁.2
  have h₃ := step _ _ (hs 3) h₂.2
  have h₄ := step _ _ (hs 4) h₃.2
  cases v
  rw [Vec.nn,Vec.mk.injEq]
  exact ⟨h₀.1,h₁.1,h₂.1,h₃.1,h₄.1,h₄.2⟩

def Units (E : Vec) (M : ℤ) (z k : ℕ) : Prop :=
  ∃ (v : Vec) (b w : ℤ),
    0≤w ∧ w≤k ∧ (∀ i, |v.atN i|≤1024*w) ∧ -16384*w≤b ∧ b≤16383*w ∧
    v.dot E+b*M≥0 ∧
    (z:ℤ)=b+16384*w+281474976710656*w+79228162514264337593543950336*(v.num+padding*w)

def Safe (E : Vec) (M : ℤ) (z : ℕ) := Units E M z 1

theorem safe_of {b : ℤ} (hv : ∀ i, |v.atN i|≤1024) (hb : -16384≤b) (hb' : b≤16383)
    (h : 0≤v.dot E+b*M) : Safe E M (codeOf v b) := by
  have he : 0≤v.num+padding := by
    have h₀ : |v.a|≤1024 := hv 0
    have h₁ : |v.b|≤1024 := hv 1
    have h₂ : |v.c|≤1024 := hv 2
    have h₃ : |v.x|≤1024 := hv 3
    have h₄ : |v.y|≤1024 := hv 4
    have h₅ : |v.z|≤1024 := hv 5
    norm_num [Vec.num,padding]
    simp only [abs_le] at h₀ h₁ h₂ h₃ h₄ h₅
    omega
  refine ⟨v,b,1,by decide,by decide,by simpa using hv,by simpa,by simpa,h,?_⟩
  change ((e48+e96*(v.num+padding).toNat+(b+16384).toNat:ℕ):ℤ)=_
  push_cast
  rw [Int.toNat_of_nonneg he,Int.toNat_of_nonneg (by omega : 0≤b+16384)]
  norm_num [e48,e96]
  ring

theorem units_zero (E : Vec) (M : ℤ) : Units E M 0 0 := by
  refine ⟨Vec.nn,0,0,by decide,by decide,?_,by decide,by decide,?_,?_⟩
  · intro j;unfold Vec.atN;split <;> decide
  · simp [Vec.nn,Vec.dot]
  simp [Vec.nn,Vec.num]

theorem Units.plus {z' k' : ℕ} (h : Units E M z k) (h' : Units E M z' k') :
    Units E M (z+z') (k+k') := by
  obtain ⟨v,b,t,ht,ht',hv,h₁,h₂,hh,he⟩ := h
  obtain ⟨u,c,r,hr,hr',hu,h₃,h₄,hg,hf⟩ := h'
  refine ⟨v.add u,b+c,t+r,by omega,by omega,?_,by omega,by omega,?_,?_⟩
  · intro j
    rw [Vec.at_add]
    exact (abs_add_le _ _).trans (by linarith only [hv j,hu j])
  · rw [Vec.dot_add];linarith only [hh,hg]
  rw [Nat.cast_add,he,hf,Vec.num_add]
  ring

theorem Safe.scale (h : Safe E M z) (hi : i≤1073741823) : Units E M (i*z) 1073741823 := by
  obtain ⟨v,b,t,ht,ht',hv,h₁,h₂,hh,he⟩ := h
  have hn := Int.natCast_nonneg i
  refine ⟨v.sc i,i*b,i*t,mul_nonneg hn ht,?_,?_,?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left ht' hn).trans (by simpa using hi)
  · intro j
    rw [Vec.at_sc,abs_mul,abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_left (hv j) hn).trans_eq (by ring)
  · linarith only [mul_le_mul_of_nonneg_left h₁ hn]
  · linarith only [mul_le_mul_of_nonneg_left h₂ hn]
  · rw [Vec.dot_sc];linarith only [mul_nonneg hn hh]
  rw [Nat.cast_mul,he,Vec.num_sc]
  ring

theorem Units.ban (hm : 0<M) (hk : k≤8*1073741823) (h : Units E M z k)
    (he : test z=true) : False := by
  obtain ⟨v,b,t,ht,ht',hv,h₁,h₂,hh,hg⟩ := h
  have h₃ : 0 ≤ b+16384*t ∧ b+16384*t<281474976710656 := by omega
  have h₄ : (z:ℤ)/281474976710656 =
      t+281474976710656*(v.num+padding*t) := by omega
  have h₅ : ((z:ℤ)/281474976710656) % 281474976710656=t := by omega
  have h₆ : (z:ℤ) % 281474976710656=b+16384*t := by omega
  have h₇ : (z:ℤ)/79228162514264337593543950336=v.num+padding*t := by omega
  simp only [test,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at he
  change z/79228162514264337593543950336=padding*(z/281474976710656 % 281474976710656)
    ∧ z % 281474976710656+1≤16384*(z/281474976710656 % 281474976710656) at he
  obtain ⟨ha,hb⟩ := he
  have ha' : (z:ℤ)/79228162514264337593543950336=
      padding*((z:ℤ)/281474976710656 % 281474976710656) := by exact_mod_cast ha
  rw [h₅,h₇] at ha'
  have hg' : v=Vec.nn := Vec.num_zero (by omega) (by intro i;have := hv i;omega)
  rw [hg'] at hh
  simp only [Vec.nn,Vec.dot,zero_mul,zero_add] at hh
  have hb' : (z:ℤ) % 281474976710656+1≤16384*((z:ℤ)/281474976710656 % 281474976710656) :=
    by exact_mod_cast hb
  rw [h₅,h₆] at hb'
  exact (mul_neg_of_neg_of_pos (by omega : b<0) hm).not_ge hh

theorem collect_units {f : ℕ → ℕ} (hf : ∀ j<64, Safe E M (f j)) (i p : ℕ) :
    Units E M (collect f i p) (i*1073741823) := by
  induction i generalizing p with
  | zero => exact units_zero E M
  | succ i ih =>
    rw [collect,Nat.succ_mul,Nat.add_comm (i*1073741823)]
    exact ((hf _ (Nat.lt_succ_of_le (show index p≤63 from Nat.and_le_left))).scale
      (show weight p≤1073741823 from Nat.and_le_left)).plus (ih _)

theorem conflict_sound {f : ℕ → ℕ} (hm : 0<M) (hf : ∀ j<64, Safe E M (f j))
    (h : conflict f p=true) : False := by
  simp only [conflict,force_eq] at h
  exact (collect_units hf 7 p).ban hm (by decide) h

theorem upper_sound {f : ℕ → ℕ} {n : Vec} {b : ℤ}
    (hm : 0<M) (hf : ∀ j<64, Safe E M (f j))
    (hn : ∀ i, |n.atN i|≤1024) (hb : -16384≤b) (hb' : b≤16383)
    (h : upper f p (codeOf n (-b-1))=true) : n.dot E<(b+1)*M := by
  simp only [upper,force_eq] at h
  by_contra! he
  have he' := safe_of hn (b:=-b-1) (by omega) (by omega) (E:=E) (M:=M) (by linarith)
  exact ((collect_units hf 6 p).plus (he'.scale (i:=Nat.land (Nat.shiftRight p 216)
    1073741823) Nat.and_le_right)).ban hm (by decide) h

end Triad.Grid

namespace Triad.Grid
variable {s t c j u p q caps certs : ℕ} {M : ℤ} {E : Vec}

theorem all_at {f : ℕ → Bool} (h : all f u=true) (hj : j<u) : f j=true := by
  induction u with
  | zero => omega
  | succ x ih =>
    rw [all,Bool.and_eq_true] at h
    by_cases e : j=x
    · exact e ▸ h.1
    exact ih h.2 (by omega)

theorem Vec.dot_mirror (a b : Vec) (s : ℕ) :
    (a.mirror s).dot b=a.dot (b.mirror s) := by
  simp only [Vec.dot,Vec.mirror];ring

theorem Vec.dot_pull (a b : Vec) : a.pull.dot b=a.dot b.act := by
  simp only [Vec.dot,Vec.pull,Vec.act];ring

theorem normal_apply (s i : ℕ) (E : Vec) :
    (normal s i).dot E=sign s*obs (E.mirror s).act i := by
  rw [normal,Vec.dot_sc,Vec.dot_mirror,Vec.dot_pull];rfl

theorem center_abs (c i : ℕ) : |center c i|≤32 := by
  have h : field c i ≤ 63 := Nat.and_le_left
  rw [center,abs_le];omega

theorem root_abs (c j : ℕ) : |rootCost c j|≤192 := by
  have ha := center_abs c ((j-3)/2)
  have hb := center_abs c ((j-9)/2)
  simp only [rootCost,abs_le] at *
  split_ifs <;> omega

theorem coeff_abs (hj : j<17) (i : ℕ) : |(coeff j).atN i| ≤ 1024 := by
  have e : ∀ a : Fin 17, ∀ b : Fin 6, |(coeff a.val).atN b.val|≤1024 := by decide +kernel
  by_cases hi : i<6
  · exact e ⟨_,hj⟩ ⟨_,hi⟩
  rw [show i=5+(i-5) by omega,add_comm]
  exact e ⟨_,hj⟩ 5

private theorem small_normal : ∀ a : Fin 8, ∀ b : Fin 15, ∀ i : Fin 6,
    |(normal a.val b.val).atN i.val| ≤ 1024 := by decide +kernel

theorem normal_abs (hs : s<8) (hj : j<15) (i : ℕ) :
    |(normal s j).atN i| ≤ 1024 := by
  by_cases hi : i<6
  · exact small_normal ⟨_,hs⟩ ⟨_,hj⟩ ⟨_,hi⟩
  rw [show i=i-5+5 by omega]
  exact small_normal ⟨_,hs⟩ ⟨_,hj⟩ 5

theorem take15_lim (p i : ℕ) : take15 p i ≤ 32767 := Nat.and_le_left
theorem read15_lim (p i : ℕ) : -16384≤read15 p i ∧ read15 p i≤16383 := by
  have := take15_lim p i
  unfold read15;omega

def InCell (c : ℕ) (E : Vec) (M : ℤ) : Prop :=
  ∀ j<17, 0 ≤ obs E j + rootCost c j*M

def Meets (s : ℕ) (cost : ℕ → ℤ) (E : Vec) (M : ℤ) : Prop :=
  ∀ j<15, 0 ≤ (normal s j).dot E + cost j*M

def Caps (caps : ℕ) (E : Vec) (M : ℤ) : Prop :=
  ∀ s : ℕ, (s=0 ∨ s=4) → ∀ j<15, (normal s j).dot E < (read15 caps (s/4*15+j)+1)*M

theorem InCell.safe_root (h : InCell c E M) (hj : j<17) : Safe E M (rootCode c j) := by
  have hb := abs_le.mp (root_abs c j)
  exact safe_of (coeff_abs hj) (by omega) (by omega) (h j hj)

theorem InCell.safe (h : InCell c E M) (j : ℕ) (_ : j<64) : Safe E M (rootRow c j) := by
  rw [rootRow,force_eq]
  exact h.safe_root (Nat.mod_lt _ (by decide : 0<17))

theorem InCell.bounds (h : InCell c E M) (hm : 0<M) (ht : supports c caps certs=true) : Caps caps E M := by
  intro s hs j hj
  have hk : s/4*15+j<30 := by omega
  have hu := all_at ht hk
  change upper _ _ (codeOf (normal (if s/4*15+j<15 then 0 else 4) ((s/4*15+j) % 15))
    (- read15 caps (s/4*15+j)-1))=true at hu
  rw [show (if s/4*15+j<15 then 0 else 4)=s by split <;> omega,show (s/4*15+j) % 15=j by omega] at hu
  obtain ⟨h₁,h₂⟩ := read15_lim caps (s/4*15+j)
  exact upper_sound hm h.safe (normal_abs (by omega) hj) h₁ h₂ hu

theorem safe_row {f : ℕ → ℕ} (h : Meets s (fun j => (f j:ℤ)-16384) E M)
    (hs : s<8) (hf : ∀ i<15, f i≤32767) (hj : j<15) :
    Safe E M (row s f j) := by
  have := hf j hj
  have he := safe_of (normal_abs hs hj) (b:=(f j:ℤ)-16384) (by omega) (by omega) (h j hj)
  simpa only [row,force_eq,vecCodes,codeOf,sub_add_cancel,Int.toNat_natCast] using he

theorem InCell.single_contra {f : ℕ → ℕ} (h : InCell c E M) (hm : 0<M)
    (h₁ : Meets s (fun j => (f j:ℤ)-16384) E M)
    (hs : s<8) (hf : ∀ i<15, f i≤32767)
    (hv : conflict (single c s f) p=true) : False := by
  refine conflict_sound (E:=E) hm ?_ hv
  intro i _
  simp only [single,Nat.ble_eq,force_eq]
  split
  · exact h.safe_root (by omega)
  exact safe_row h₁ hs hf (Nat.mod_lt _ (by decide : 0<15))

theorem InCell.pair_contra {v : ℕ} (h : InCell c E M) (hm : 0<M)
    (h₁ : Meets s (read15 p) E M) (h₂ : Meets t (read15 q) E M)
    (hs : s<8) (ht : t<8) (hv : conflict (pairRow c s p t q) v=true) : False := by
  refine conflict_sound (E:=E) hm ?_ hv
  intro i _
  simp only [pairRow,single,Nat.ble_eq,force_eq]
  split
  · split
    · exact h.safe_root (by omega)
    exact safe_row h₁ hs (fun j _ => take15_lim p j) (Nat.mod_lt _ (by decide : 0<15))
  exact safe_row h₂ ht (fun j _ => take15_lim q j) (Nat.mod_lt _ (by decide : 0<15))

end Triad.Grid

namespace Triad.Grid

def Held (x a b : ℕ) : Prop :=
  0<a ∧ a≤x ∧ x≤b ∧ a % 2700=x % 2700 ∧ b % 2700=x % 2700

def Covers (Q : ℕ → ℕ) (b : Box) := ∀ i<15, Held (Q i) (b.lo i) (b.hi i)
def Core (Q : ℕ → ℕ) (b : Box) := ∀ i<3, Held (Q i) (b.lo i) (b.hi i)
structure Totals (Q : ℕ → ℕ) (T : ℕ) : Prop where
  diag : Q 0+Q 1+Q 2=T
  leg : ∀ j<6, Q (j/2)+Q (j+3)+Q (j+9)=T

variable {i j k T x y z a b c d r s l w u v tbl : ℕ}
variable {Q : ℕ → ℕ} {p : Box}

theorem nadd (x y : ℕ) : Nat.add x y=x+y := rfl
theorem nsub (x y : ℕ) : Nat.sub x y=x-y := rfl
theorem nmul (x y : ℕ) : Nat.mul x y=x*y := rfl
theorem nmod (x y : ℕ) : Nat.mod x y=x % y := rfl
theorem ndiv (x y : ℕ) : Nat.div x y=x/y := rfl
theorem Held.adjust (h : Held x a b) (h₁ : Held y c d) (h₂ : Held z u v) (e : x+y+z=T) :
    Held x (Nat.max a (T-(d+v))) (Nat.min b (T-(c+u))) := by
  change Held x (max a (T-(d+v))) (min b (T-(c+u)))
  unfold Held at *
  simp only [max_def,min_def]
  split_ifs <;> omega

theorem Totals.main (h : Totals Q T) (hi : i<3) :
    Q i+Q ((i+1) % 3)+Q ((i+2) % 3)=T := by
  interval_cases i <;> norm_num <;> have := h.diag <;> omega

theorem Totals.side (h : Totals Q T) (hj : 3≤j) (hj' : j<15) :
    Grid.leg j<3 ∧ other j<15 ∧ Q j+Q (Grid.leg j)+Q (other j)=T := by
  have h₀ := h.leg 0 (by decide)
  have h₁ := h.leg 1 (by decide)
  have h₂ := h.leg 2 (by decide)
  have h₃ := h.leg 3 (by decide)
  have h₄ := h.leg 4 (by decide)
  have h₅ := h.leg 5 (by decide)
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅
  interval_cases j <;> norm_num [Grid.leg,other,Nat.ble_eq,ndiv,nmod,
    nsub,nadd] <;> omega

theorem Covers.axes (h : Covers Q p) (ht : Totals Q T) : Core Q (axes p T) := by
  intro i hi
  have h₁ := ht.leg (2*i) (by omega)
  have h₂ := ht.leg (2*i+1) (by omega)
  rw [show 2*i/2=i by omega,show 2*i+9=2*i+3+6 by omega] at h₁
  rw [show (2*i+1)/2=i by omega,show 2*i+1+3=2*i+3+1 by omega,
      show 2*i+1+9=2*i+3+7 by omega] at h₂
  have f := ((h i (by omega)).adjust (h _ (by omega : 2*i+3 <15))
    (h _ (by omega : 2*i+3+6<15)) h₁).adjust
    (h _ (by omega : 2*i+3+1<15)) (h _ (by omega : 2*i+3+7<15)) h₂
  simp only [Grid.axes,force_eq,lowerAxis,upperAxis,Box.above,Box.below]
  change Held _ (max _ (max _ _)) (min _ (min _ _))
  rw [←max_assoc,←min_assoc]
  exact f

theorem Core.center (h : Core Q p) (ht : Totals Q T) : Core Q (centerBox p T) := by
  intro i hi
  simp only [centerBox,force_eq,Box.above,Box.below]
  exact (h i hi).adjust (h _ (Nat.mod_lt (i+1) (by decide : 0<3)))
    (h _ (Nat.mod_lt (i+2) (by decide : 0<3))) (ht.main hi)

theorem Covers.tight (h : Covers Q p) (ht : Totals Q T) : Covers Q (tight p T) := by
  have hc := (h.axes ht).center ht
  intro j hj
  simp only [Grid.tight,closeBox,force_eq,Nat.ble_eq]
  split
  · exact hc j (by omega)
  obtain ⟨ha,hb,he⟩ := ht.side (by omega) hj
  exact (h j hj).adjust (hc _ ha) (h _ hb) he

theorem Covers.split (h : Covers Q p) (hi : i<15) : Covers Q (p.fix i) ∨ Covers Q (p.raise i) := by
  by_cases e : Q i=p.lo i
  · left
    intro j hj
    have hh := h j hj
    simp only [Box.fix,force_eq,Nat.beq_eq]
    split
    · subst j;unfold Held at *;omega
    exact hh
  right
  intro j hj
  have hh := h j hj
  simp only [Box.raise,force_eq,Nat.beq_eq,nadd]
  split
  · subst j;unfold Held at *;have : p.lo i < Q i := lt_of_le_of_ne hh.2.1 (Ne.symm e); omega
  exact hh

theorem no_gap (h : Held (Q i) (p.lo i) (p.hi i)) : p.gap i=false := by
  simp only [Box.gap,Bool.not_eq_false',Nat.ble_eq];exact h.2.1.trans h.2.2.1

theorem no_fail (ha : Held (Q i) (p.lo i) (p.hi i)) (hb : Held (Q j) (p.lo j) (p.hi j))
    (hc : Held (Q k) (p.lo k) (p.hi k)) (ht : Q i+Q j+Q k=T) : p.fails T i j k=false := by
  simp only [Box.fails,plus,nadd,Bool.not_eq_false',Bool.and_eq_true,Nat.ble_eq]
  unfold Held at *
  omega

theorem align (hu : u≤32767) (hr : r≤5398)
    (hx : 32768-u≤x) (hx' : x≤v+1674) (he : x % 2700=(r+16384) % 2700) :
    Held x (32768-u+(u+2516+r) % 2700) (1674+v-(6890+v-r) % 2700) := by
  unfold Held
  omega

end Triad.Grid

end A256544ProblemProof
