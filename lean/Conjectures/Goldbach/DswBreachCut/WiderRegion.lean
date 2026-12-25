import Conjectures.Goldbach.DswBreachCut.WiderMain

noncomputable section
namespace DswBreach.Refined
open DswBreach.Switch
open DswBreach.Zone (Interval Region)
variable {n u v g t H δ k M z Y c b w l E x : ℕ} {e : ℝ}

structure Span (n t g H δ E : ℕ) extends Interval n t g E where
  high : H ≤ t+E
  low : t ≤ H
  lower : 2*g ≤ 3*δ+20000*E
  upper : 2*δ ≤ t+g+10000*E

def length (δ g : ℕ) := min (2*δ/3) (2*g/3)

def saving (n H δ k E : ℕ) :=
  min (n-(4*H+3*δ+2000*E)) ((n-(4*H+2*δ+3*k+5000*E))/2)

structure Width (δ g k : ℕ) : Prop where
  high : 3*k ≤ 2*δ
  small : 3*k ≤ 2*g
  main : 2*δ ≤ 3*k+2 ∨ 2*g ≤ 3*k+2

theorem width (δ g : ℕ) : Width δ g (length δ g) := by
  unfold length
  constructor <;> omega

structure Target (n H δ k E M : ℕ) : Prop where
  left : M+4*H+3*δ+2000*E ≤ n
  right : 2*M+4*H+2*δ+3*k+5000*E ≤ n
  near : n ≤ M+4*H+3*δ+2000*E ∨ n ≤ 2*M+4*H+2*δ+3*k+5000*E+1

theorem target (ha : Span n t g H δ E) (hw : Width δ g k) :
    Target n H δ k E (saving n H δ k E) := by
  obtain ⟨⟨h1,h2,h3,h4⟩,h5,h6,h7,h8⟩ := ha
  obtain ⟨h9,h10,h11⟩ := hw
  unfold saving
  constructor <;> omega

variable (ha : Span n t g H δ E) (hw : Width δ g k) (hm : Target n H δ k E M)
include ha hw hm

theorem spread (hx : x+k ≤ g+E) : 4*x ≤ δ+M := by
  obtain ⟨⟨h1,h2,h3,h4⟩,h5,h6,h7,h8⟩ := ha
  obtain ⟨h9,h10,h11⟩ := hw
  obtain ⟨_,_,h12⟩ := hm
  omega

theorem first (hx : x+k ≤ g+E) : 12*x+δ ≤ 2*H+3*M := by
  obtain ⟨⟨h1,h2,h3,h4⟩,h5,h6,h7,h8⟩ := ha
  obtain ⟨h9,h10,h11⟩ := hw
  obtain ⟨_,_,h12⟩ := hm
  omega

theorem second (hx : x+k ≤ g+E) : 14*x+3*δ ≤ 4*H+3*M := by
  obtain ⟨⟨h1,h2,h3,h4⟩,h5,h6,h7,h8⟩ := ha
  obtain ⟨h9,h10,h11⟩ := hw
  obtain ⟨_,_,h12⟩ := hm
  omega

theorem point (hx : x+k ≤ g+E) : 5*x ≤ δ+2*M := by
  obtain ⟨⟨h1,h2,h3,h4⟩,h5,h6,h7,h8⟩ := ha
  obtain ⟨h9,h10,h11⟩ := hw
  obtain ⟨_,_,h12⟩ := hm
  omega

theorem size (hx : x+k ≤ g+E) : δ+x ≤ H+M := by
  obtain ⟨⟨h1,h2,h3,h4⟩,h5,h6,h7,h8⟩ := ha
  obtain ⟨h9,h10,h11⟩ := hw
  obtain ⟨_,_,h12⟩ := hm
  omega

theorem layout (hx : x+k ≤ g+E) : Ledger.Layout H δ x M := by
  refine ⟨spread ha hw hm hx,first ha hw hm hx,second ha hw hm hx,point ha hw hm hx,?_⟩
  have := ha.low
  have := ha.span
  omega


omit ha hw hm

structure Raw (n z Y H c v w b k M E : ℕ) : Prop where
  short : H < z
  pos : 0 < H
  dual : b+k+1+v = 2*z+Y+w
  relation : z+Y+w+v = n+H
  freq : b ≤ Y
  cap : H+b ≤ 2*z
  fit : Low.Fit z H b M
  small : 2*k+1 ≤ z
  low : b ≤ H+z
  order : c ≤ v
  wide : H ≤ v+(k+1)
  diagonal : z+Y+(v+(k+1))+H+1000*E ≤ 2*z+Y+c
  zero : 2*z+2*H+Y+w+1000*E ≤ b+2*z+Y+c
  margin : M+z+3*H+n+1000*E ≤ 2*Y+2*c
  margin' : 2*M+n+1+3*k+6*H+2*n+2000*E ≤ 4*Y+4*c+2*z
  extra : 2*H+k+1000*E ≤ c
  shift : v+w+H+k+1+1000*E ≤ z+c

lemma Raw.sector (a : Raw n z Y H c v w b k M E) (he : e ≤ E) :
    Sector n z Y H c v w b k M e := by
  refine ⟨a.short,a.pos,a.dual,a.relation,a.freq,a.cap,a.fit,a.small,a.low,a.order,a.wide,
    ?_,?_,?_,?_,?_⟩
  · have h := Nat.cast_le (α := ℝ) |>.mpr a.diagonal
    push_cast at h
    linarith only [h,he]
  · have h := Nat.cast_le (α := ℝ) |>.mpr a.zero
    push_cast at h
    linarith only [h,he]
  · rw [← le_sub_iff_add_le,← le_sub_iff_add_le',max_le_iff]
    have h := Nat.cast_le (α := ℝ) |>.mpr a.margin
    have h' := Nat.cast_le (α := ℝ) |>.mpr a.margin'
    push_cast at h h'
    constructor <;> linarith only [h,h',he]
  · have h := Nat.cast_le (α := ℝ) |>.mpr a.extra
    push_cast at h
    linarith only [h,he]
  have h := Nat.cast_le (α := ℝ) |>.mpr a.shift
  push_cast at h
  linarith only [h,he]

structure Slot (n u v z Y H c w E : ℕ) : Prop where
  region : Region n u v E
  left : w ≤ E
  right : v+c ≤ n ∧ n ≤ v+c+E
  phase : z+Y+w+(n-v) = n+H
  scale : z+Y = n-u ∧ 3*n ≤ 3*z+5*u+v+10000*E ∧
      2*z+4*u+2*v ≤ 3*n+10000*E

theorem Slot.span (a : Slot n u v z Y H c w E) :
    ∃ t g δ, u+t+v = n ∧ v = u+g ∧ z = H+δ ∧ Span n t g H δ E := by
  obtain ⟨t,g,hs,hg,ha⟩ := a.region.interval
  obtain ⟨h1,h2,h3,h4⟩ := ha
  obtain ⟨_,hw,hc,h5,h6⟩ := a
  refine ⟨t,g,z-H,hs,hg,by omega,⟨h1,h2,h3,h4⟩,?_,?_,?_,?_⟩ <;> omega


theorem raw_of_lengths {V : ℕ} (hu : u+t+v = n) (hv : v = u+g) (hz : z = H+δ)
    (hA : Span n t g H δ E) (hw : Width δ g k) (hm : Target n H δ k E M)
    (h0 : w ≤ E) (hp : z+Y+w+V = n+H) (hV : V+v = n) (hr : c ≤ V ∧ V ≤ c+E) :
    ∃ b, Raw n z Y H c V w b k M E := by
  have h1 := hA.span
  have h2 := hA.room
  have h3 := hA.lower
  have h4 := hA.upper
  have h5 := hA.high
  have h6 := hA.low
  have h7 := hw.high
  have h8 := hw.small
  have h15 : 1000000*E ≤ k := by have := hw.main;have := hA.gap;omega
  have h9 := hA.gap
  have h16 : g+E ≤ δ+k := by have := hw.main;omega
  have h10 := hA.pos
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (by omega : k+1+V ≤ 2*z+Y+w)
  have he : b+k+1+V = 2*z+Y+w := by omega
  clear hb
  have hx : b-z+k ≤ g+E := by omega
  have h11 := size hA hw hm hx
  have h12 := hm.left
  have h13 := hm.right
  have h14 := layout hA hw hm hx
  rw [show δ = z-H by omega] at h14
  refine ⟨b,?_,?_,he,hp,?_,?_,⟨?_,?_,?_,h14⟩,?_,?_,hr.1,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega


open DswBreach.Overlap (Extra threshold)

theorem choose (a : Slot n u v z Y H c w E) :
    ∃ b k M, Raw n z Y H c (n-v) w b k M E ∧
      Extra z H b k (threshold n v E) ∧ z ≤ threshold n v E+H ∧ z+H ≤ n-v+(k+1) := by
  obtain ⟨t,g,δ,hu,hv,hz,hA⟩ := a.span
  have hr := a.right
  obtain ⟨b,hb⟩ := raw_of_lengths (c := c) hu hv hz hA (width δ g) (target hA (width δ g)) a.left
    a.phase (by omega) (by omega)
  refine ⟨b,_,_,hb,?_⟩
  have h1 := hA.span
  have h2 := hA.room
  have h3 := hA.lower
  have h4 := hA.upper
  have h5 := hA.high
  have h6 := hA.low
  have h7 := (width δ g).small
  have h8 := hA.gap
  have h9 := hA.pos
  have h10 := hb.dual
  have h11 := a.phase
  have h12 := a.left
  have h13 := a.scale
  unfold threshold
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;> omega

end DswBreach.Refined
