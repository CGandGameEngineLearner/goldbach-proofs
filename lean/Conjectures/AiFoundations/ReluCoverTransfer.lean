import Mathlib
import Conjectures.AiFoundations.ReluQuadraticPairs

/- Vertex covers and exact maximum representations.

Goldbach AI Foundations, L-ai-foundations-relu-pair-feature-barrier.
Uses StarBound from L-ai-foundations-relu-quadratic-pairs for zero-mass
restriction, vertex covers, incidence and two-stage midpoint sampling.
Independent proof via two tests on five coordinates, a weighted moment
estimate and counting all small restrictions. Context on diagonal slopes
and ties includes J. P. Zimmermann, https://arxiv.org/abs/2610.26795 . -/

namespace StarSwitch

open Filter Finset

noncomputable section

abbrev J := ℝ × ℝ × ℝ × ℝ

abbrev Params := ℝ × ℝ × ℝ

def scaleFilter : Filter Params := atTop.curry (atTop.curry atTop)

def readJ (t : Params) : J →ₗ[ℝ] ℝ where
  toFun x := x.1*t.2.2 + (x.2.1*t.2.1 + (x.2.2.1*t.1 + x.2.2.2))
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

theorem nested (p : Params → Prop) :
    (∀ᶠ t in scaleFilter, p t) ↔
    (∀ᶠ a in atTop, ∀ᶠ b in atTop, ∀ᶠ c in atTop, p (a,b,c)) := Iff.rfl

def above (x : J) : Prop :=
   0 < x.1 ∨ x.1 = 0 ∧ (0 < x.2.1 ∨ x.2.1 = 0 ∧
     (0 < x.2.2.1 ∨ x.2.2.1 = 0 ∧ 0 < x.2.2.2))

open scoped Classical in

def positive (x : J) : J := if above x then x else 0

theorem line_event {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ∀ᶠ t : ℝ in atTop, 0 < x*t+y := by
  filter_upwards [eventually_gt_atTop (-y/x)] with t ht
  linarith [(div_lt_iff₀ hx).mp ht]

theorem read_pos {x : J} (hx : above x) : ∀ᶠ t in scaleFilter, 0 < readJ t x := by
  rw [nested]
  change ∀ᶠ a : ℝ in atTop, ∀ᶠ b : ℝ in atTop, ∀ᶠ c : ℝ in atTop,
    0 < x.1*c+(x.2.1*b+(x.2.2.1*a+x.2.2.2))
  rcases hx with ha | ⟨e,hb | ⟨f,hc | ⟨g,hd⟩⟩⟩
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => line_event ha _
  · simp only [e,zero_mul,zero_add]
    exact Eventually.of_forall fun _ => (line_event hb _).mono fun _ h => Eventually.of_forall fun _ => h
  · simp only [e,f,zero_mul,zero_add]
    exact (line_event hc _).mono fun _ h =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => h
  · simp [e,f,g,hd]

theorem above_cases (x : J) : above x ∨ above (-x) ∨ x = 0 := by
  simp only [above, Prod.fst_neg, Prod.snd_neg, neg_pos, neg_eq_zero]
  by_cases e : x.1 = 0
  · by_cases f : x.2.1 = 0
    · by_cases g : x.2.2.1 = 0
      · by_cases k : x.2.2.2 = 0
        · exact Or.inr (Or.inr (Prod.ext e (Prod.ext f (Prod.ext g k))))
        · simp [e,f,g]; grind
      · simp [e,f]; grind
    · simp [e]; grind
  · grind

theorem read_zero {x : J} (e : ∀ᶠ t in scaleFilter, readJ t x = 0) : x = 0 := by
  rcases above_cases x with h|h|h
  · have a := (e.and (read_pos h))
    rw [nested] at a
    obtain ⟨_,u⟩ := a.exists
    obtain ⟨_,v⟩ := u.exists
    obtain ⟨_,r,s⟩ := v.exists
    exact (s.ne' r).elim
  · have a := (e.and (read_pos h))
    rw [nested] at a
    obtain ⟨_,u⟩ := a.exists
    obtain ⟨_,v⟩ := u.exists
    obtain ⟨_,r,s⟩ := v.exists
    rw [map_neg,r,neg_zero] at s
    exact s.false.elim
  · exact h

theorem read_eq {x y : J} (e : ∀ᶠ t in scaleFilter, readJ t x = readJ t y) : x = y :=
  sub_eq_zero.mp (read_zero (e.mono fun _ h => by rw [map_sub,h,sub_self]))

theorem read_positive (x : J) :
    ∀ᶠ t in scaleFilter, readJ t (positive x) = max 0 (readJ t x) := by
  classical
  by_cases h : above x
  · filter_upwards [read_pos h] with t ht
    rw [positive,ite_eq_left h,max_eq_right ht.le]
  rw [positive,ite_eq_right h]
  rcases (above_cases x).resolve_left h with he|he
  · filter_upwards [read_pos he] with t ht
    rw [map_neg,neg_pos] at ht
    rw [map_zero,max_eq_left ht.le]
  · simp [he]

theorem positive_of {x : J} (h : above x) : positive x = x :=
  ite_eq_left h

theorem positive_neg_of {x : J} (h : above x) : positive (-x) = 0 := by
  apply read_zero
  filter_upwards [read_pos h,read_positive (-x)] with t e f
  rw [f,map_neg,max_eq_left (neg_nonpos.mpr e.le)]

theorem positive_of_neg {x : J} (h : above (-x)) : positive x = 0 := by
  simpa using positive_neg_of h

@[simp] theorem positive_zero : positive 0 = 0 := by simp [positive]

def tailJ : J →ₗ[ℝ] ℝ where
  toFun x := x.2.2.2
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

theorem tail_pos (a b c d : ℝ) :
    tailJ (positive (a,b,c,d)) =
      if 0 < a then d else if a < 0 then 0 else
      if 0 < b then d else if b < 0 then 0 else
      if 0 < c then d else if c < 0 then 0 else max 0 d := by
  change (positive (a,b,c,d)).2.2.2 = _
  by_cases h : above (a,b,c,d)
  · rw [positive_of h]
    simp only [above] at h
    change d = _
    grind
  · rw [positive,ite_eq_right h]
    simp only [above] at h
    change (0:ℝ) = _
    grind

theorem tail_pair (a b c d : ℝ) :
    tailJ (positive (a,b,c,d)) + tailJ (positive (a,b,c,-d)) =
      if a = 0 ∧ b = 0 ∧ c = 0 then |d| else 0 := by
  simp only [tail_pos]
  split_ifs <;> first | ring1 | grind [abs_eq_max_neg]

end

end StarSwitch

namespace StarSwitch

noncomputable section

def opp (a b : ℝ) : ℝ := if a+b = 0 then 1 else 0

def ratio (x a : ℝ) : ℝ :=
  if a = 0 then 0 else if x+a = 0 then 5/4 else 1+a/(x+a)

def charge (x a b : ℝ) : ℝ :=
  -(x+a+b)*ratio x (a+b) + (x+a+3*b)*ratio x a + (x+b+3*a)*ratio x b

def triangle (x a b : ℝ) : ℝ :=
  (if x+a+b = 0 then 0 else -x) + 7*(x+a+b) +
   x*(opp x a+opp x b-opp a b) - 2*charge x a b

variable {x a b c d : ℝ}

theorem opp_sym (a b : ℝ) : opp a b = opp b a := by
  simp only [opp,add_comm a b]

theorem opp_balance (a b : ℝ) : (a+b)*opp a b = 0 := by
  unfold opp
  split <;> simp_all

theorem opp_scale {t : ℝ} (ht : t ≠ 0) (a b : ℝ) :
    opp (t*a) (t*b) = opp a b := by
  simp only [opp, ← mul_add, mul_eq_zero, ht, false_or]

theorem ratio_scale {t : ℝ} (ht : t ≠ 0) (x a : ℝ) :
    ratio (t*x) (t*a) = ratio x a := by
  simp only [ratio, ← mul_add, mul_eq_zero, ht, false_or,mul_div_mul_left _ _ ht]

theorem ratio_pair (hx : x ≠ 0) (ha : a ≠ 0) :
    ratio x a + ratio a x = 3 - opp x a / 2 := by
  simp only [ratio,opp,hx,ha,ite_false,add_comm a x]
  split
  · norm_num
  · field_simp
    ring1

theorem ratio_total (x a : ℝ) (h : x+a ≠ 0) :
    (x+a)*ratio x a = x+2*a-x*opp a 0 := by
  by_cases e : a = 0
  · simp [e,ratio,opp]
  simp only [opp,add_zero,ratio,e,h,ite_false]
  field_simp
  ring1

theorem ratio_split (x a b : ℝ) (h : x+a+b = 0) :
    b * ratio x a + a * ratio x b = 0 := by
  by_cases ha : a = 0
  · simp [ha,ratio]
  by_cases hb : b = 0
  · simp [hb,ratio]
  have h1 : x+a = -b := by linarith
  have h2 : x+b = -a := by linarith
  simp only [ratio,ha,hb,h1,h2,neg_eq_zero,ite_false]
  field_simp
  ring1

theorem charge_sym (x a b : ℝ) : charge x a b = charge x b a := by
  unfold charge
  rw [add_comm a b]
  ring1

theorem charge_zero (x a : ℝ) : charge x a 0 = 0 := by
  unfold charge
  simp only [show ratio x 0 = 0 by simp [ratio],add_zero]
  ring1

theorem triangle_sym (x a b : ℝ) : triangle x a b = triangle x b a := by
  unfold triangle
  rw [show x+a+b=x+b+a by ring,charge_sym x a b,opp_sym a b]
  ring1

theorem triangle_zero (h : x+a+b = 0) (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    triangle x a b = 0 := by
  have p : x+a ≠ 0 := by intro e; apply hb; linarith
  have q : x+b ≠ 0 := by intro e; apply ha; linarith
  have r : a+b ≠ 0 := by intro e; apply hx; linarith
  simp only [triangle,opp,charge,h,p,q,r,ite_true,ite_false]
  linear_combination -4 * ratio_split x a b h - 2 * (ratio x a + ratio x b) * h

theorem triangle_scale {t : ℝ} (ht : t ≠ 0) (x a b : ℝ) :
    triangle (t*x) (t*a) (t*b) = t * triangle x a b := by
  simp only [triangle,charge,← mul_add,mul_eq_zero,ht,false_or,ratio_scale ht,opp_scale ht]
  split <;> ring

theorem charge_piece (h : x+a+b ≠ 0) :
    charge x a b = -(x+2*(a+b)-x*opp a b) +
        (x+a+3*b)*ratio x a + (x+b+3*a)*ratio x b := by
  unfold charge
  have p := ratio_total x (a+b) (by rw [← add_assoc];exact h)
  rw [show opp (a+b) 0 = opp a b by simp [opp]] at p
  linear_combination -p

theorem triangle_cycle (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    triangle x a b + triangle a b x + triangle b x a = 0 := by
  by_cases h : x+a+b=0
  · rw [triangle_zero h hx ha hb,
        triangle_zero (show a+b+x=0 by linarith) ha hb hx,
        triangle_zero (show b+x+a=0 by linarith) hb hx ha]
    norm_num
  have p : a+b+x ≠ 0 := by rwa [add_comm (a+b),← add_assoc]
  have q : b+x+a ≠ 0 := by rwa [add_assoc,add_comm b]
  simp only [triangle,h,p,q,ite_false,charge_piece h,charge_piece p,charge_piece q,
    opp_sym a x,opp_sym b a,opp_sym x b]
  linear_combination -2*(x+a+3*b) * ratio_pair hx ha -
     2*(a+b+3*x) * ratio_pair ha hb - 2*(b+x+3*a) * ratio_pair hb hx +
    2*(opp_balance x a) + 2*(opp_balance a b) + 2*(opp_balance b x)

def reward (x a b c : ℝ) :=
  3*x-a-b-c+x*(opp x a+opp x b+opp x c)

theorem charge_six (h : x+a+b+c+d = 0) :
    charge x a b + charge x a c + charge x a d + charge x b c +
      charge x b d + charge x c d = 0 := by
  unfold charge
  linear_combination ratio_split x (a+b) (c+d) (by linarith) +
    ratio_split x (a+c) (b+d) (by linarith) +
    ratio_split x (a+d) (b+c) (by linarith) +
    (3*(ratio x a + ratio x b + ratio x c + ratio x d) -
      (ratio x (a+b) + ratio x (a+c) + ratio x (a+d) +
       ratio x (b+c) + ratio x (b+d) + ratio x (c+d))) * h

theorem opp_mate (h : x+a+b+c=0) : opp x a = opp b c := by
  unfold opp
  simp only [show x+a = 0 ↔ b+c = 0 by constructor <;> intro <;> linarith]

theorem triangle_three (h : x+a+b+c=0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    triangle x a b + triangle x a c + triangle x b c = reward x a b c := by
  have t := charge_six (d:=0) (by simpa using h : x+a+b+c+0=0)
  simp only [charge_zero, add_zero] at t
  simp only [triangle,reward,show x+a+b ≠ 0 by intro; apply hc; linarith,
    show x+a+c ≠ 0 by intro; apply hb; linarith,
    show x+b+c ≠ 0 by intro; apply ha; linarith,ite_false,
    ← opp_mate h,
    ← opp_mate (show x+b+a+c=0 by linarith),
    ← opp_mate (show x+c+a+b=0 by linarith)]
  linear_combination -2*t + 15*h

theorem mate_split (h : x+a+b+c+d = 0) :
    (if x+a+b = 0 then (0:ℝ) else -x) = -x + x*opp c d := by
  unfold opp
  simp only [show x+a+b = 0 ↔ c+d = 0 by constructor <;> intro <;> linarith]
  split <;> ring

theorem triangle_six (h : x+a+b+c+d=0) :
    triangle x a b + triangle x a c + triangle x a d + triangle x b c +
      triangle x b d + triangle x c d =
        reward x a b c + reward x a b d + reward x a c d + reward x b c d := by
  simp only [triangle,reward,mate_split h,
    mate_split (show x+a+c+b+d=0 by linarith),
    mate_split (show x+a+d+b+c=0 by linarith),
    mate_split (show x+b+c+a+d=0 by linarith),
    mate_split (show x+b+d+a+c=0 by linarith),
    mate_split (show x+c+d+a+b=0 by linarith)]
  linear_combination -2*charge_six h + 24*h

end

end StarSwitch

namespace StarSwitch

noncomputable section

variable {x a b c d : ℝ}

def residue (x a b c : ℝ) := reward x a b c -
    (triangle x a b + triangle x a c + triangle x b c) / 2

theorem residue_left (x a b c : ℝ) : residue x a b c = residue x b a c := by
  unfold residue reward
  rw [triangle_sym x a b]
  ring

theorem residue_right (x a b c : ℝ) : residue x a b c = residue x a c b := by
  unfold residue reward
  rw [triangle_sym x b c]
  ring

theorem residue_row (h : x+a+b+c+d = 0) :
    residue x a b c + residue x a b d + residue x a c d + residue x b c d = 0 := by
  unfold residue
  linear_combination -triangle_six h

theorem residue_column (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    residue x a b c + residue a x b c + residue b x a c + residue c x a b = 0 := by
  unfold residue reward
  have e := triangle_cycle hx ha hb
  have f := triangle_cycle hx ha hc
  have g := triangle_cycle hx hb hc
  have i := triangle_cycle ha hb hc
  simp only [triangle_sym,opp_sym] at e f g i ⊢
  have p := opp_balance x a
  have q := opp_balance x b
  have r := opp_balance x c
  have j := opp_balance a b
  have k := opp_balance a c
  have l := opp_balance b c
  linear_combination -e/2 - f/2 - g/2 - i/2 + p + q + r + j + k + l

def cell (x d a b c : ℝ) := (11*residue x a b c - residue d a b c)/120

theorem cell_left (x d a b c : ℝ) : cell x d a b c = cell x d b a c := by
  simp only [cell,residue_left]

theorem cell_right (x d a b c : ℝ) : cell x d a b c = cell x d a c b := by
  simp only [cell,residue_right]

theorem cell_row (h : x+a+b+c+d=0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    cell x d a b c + cell x c a b d + cell x b a c d + cell x a b c d = 0 := by
  unfold cell
  linear_combination (11*residue_row h - residue_column ha hb hc hd)/120

theorem cell_column (h : x+a+b+c+d=0) (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    cell x d a b c + cell a d x b c + cell b d x a c + cell c d x a b = 0 := by
  unfold cell
  linear_combination (11*residue_column hx ha hb hc -
    residue_row (show d+x+a+b+c=0 by linarith))/120

def square (x a b c d : ℝ) :=
   cell x d a b c - cell a d x b c - cell x c a b d + cell a c x b d

theorem square_front (x a b c d : ℝ) : square a x b c d = -square x a b c d := by
  unfold square
  ring

theorem square_back (x a b c d : ℝ) : square x a b d c = -square x a b c d := by
  unfold square
  ring

theorem square_six (h : x+a+b+c+d=0)
    (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    square x a b c d + square x b a c d + square x a c b d +
    square x c a b d + square x b c a d + square x c b a d = residue x a b c := by
  have ex := cell_row h ha hb hc hd
  have ea := cell_row (show a+x+b+c+d=0 by linarith) hx hb hc hd
  have eb := cell_row (show b+x+a+c+d=0 by linarith) hx ha hc hd
  have ec := cell_row (show c+x+a+b+d=0 by linarith) hx ha hb hd
  have cd := cell_column h hx ha hb hc
  have cx := cell_column (show d+a+b+c+x=0 by linarith) hd ha hb hc
  have e : 11*cell x d a b c + cell d x a b c = residue x a b c := by
    unfold cell
    ring
  unfold square
  simp only [cell_left,cell_right] at ex ea eb ec cd cx e ⊢
  linear_combination e -3*cd -2*ex +ea+eb+ec-cx

theorem residue_scale {t : ℝ} (ht : t ≠ 0) (x a b c : ℝ) :
    residue (t*x) (t*a) (t*b) (t*c) = t * residue x a b c := by
  simp only [residue,triangle_scale ht,reward,opp_scale ht]
  ring

theorem square_scale {t : ℝ} (ht : t ≠ 0) (x a b c d : ℝ) :
    square (t*x) (t*a) (t*b) (t*c) (t*d) = t * square x a b c d := by
  simp only [square,cell,residue_scale ht]
  ring

def wedge (x a b : ℝ) := (triangle x a b - triangle a x b)/3

theorem wedge_pair (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    wedge x a b + wedge x b a = triangle x a b := by
  unfold wedge
  rw [triangle_sym x b a,triangle_sym a x b]
  linear_combination -triangle_cycle hx ha hb / 3

theorem wedge_scale {t : ℝ} (ht : t ≠ 0) (x a b : ℝ) :
    wedge (t*x) (t*a) (t*b) = t * wedge x a b := by
  simp only [wedge,triangle_scale ht]
  ring

def aux (x a b c d : ℝ) :=
  if x=0 ∨ a=0 ∨ b=0 then 0
  else if c=0 then (if d=0 then 0 else -wedge x a b/2)
  else if d=0 then wedge x a b/2 else square x a b c d

def test (x a b c : ℝ) := aux x a b c (-(x+a+b+c))

def cost (x a b c : ℝ) := test x a b c - test x a b 0

theorem aux_front (x a b c d : ℝ) : aux a x b c d = -aux x a b c d := by
  have e : (a=0 ∨ x=0 ∨ b=0) ↔ (x=0 ∨ a=0 ∨ b=0) := by tauto
  simp only [aux,e,square_front x a b c d]
  unfold wedge
  split_ifs <;> ring

theorem aux_back (x a b c d : ℝ) : aux x a b d c = -aux x a b c d := by
  simp only [aux,square_back x a b c d]
  split_ifs <;> ring

theorem test_back (x a b c : ℝ) :
    test x a b (-(x+a+b+c)) = -test x a b c := by
  unfold test
  rw [show -(x+a+b+ -(x+a+b+c))=c by ring,aux_back]

theorem cost_front (x a b c : ℝ) :
    cost a x b c = -cost x a b c := by
  unfold cost test
  rw [add_comm a x,aux_front x a,aux_front x a]
  ring

theorem test_scale {t : ℝ} (ht : t ≠ 0) (x a b c : ℝ) :
    test (t*x) (t*a) (t*b) (t*c) = t * test x a b c := by
  unfold test
  rw [show -(t*x+t*a+t*b+t*c)=t* (-(x+a+b+c)) by ring]
  simp only [aux,mul_eq_zero,ht,false_or,wedge_scale ht,square_scale ht]
  split_ifs <;> ring

theorem test_zero (h : x=0 ∨ a=0 ∨ b=0) (c : ℝ) : test x a b c = 0 := by
  simp [test,aux,h]

theorem test_base (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    test x a b 0 = -wedge x a b/2 := by
  simp only [test,aux,hx,ha,hb,add_zero,false_or,ite_false,ite_true,neg_eq_zero]
  split
  · rename_i h
    unfold wedge
    rw [triangle_zero h hx ha hb, triangle_zero (show a+x+b=0 by linarith) ha hx hb]
    ring
  · rfl

theorem cost_value (h : x+a+b+c+d=0)
    (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    cost x a b c =
      if d=0 then wedge x a b else square x a b c d + wedge x a b/2 := by
  unfold cost
  rw [test_base hx ha hb]
  unfold test
  rw [show -(x+a+b+c) = d by linarith]
  simp only [aux,hx,ha,hb,hc,false_or,ite_false]
  split <;> ring

theorem cost_six (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    cost x a b c + cost x b a c + cost x a c b +
    cost x c a b + cost x b c a + cost x c b a = reward x a b c := by
  let d := -(x+a+b+c)
  have h : x+a+b+c+d=0 := by unfold d;ring
  rw [cost_value h hx ha hb hc,
    cost_value (show x+b+a+c+d=0 by linarith) hx hb ha hc,
    cost_value (show x+a+c+b+d=0 by linarith) hx ha hc hb,
    cost_value (show x+c+a+b+d=0 by linarith) hx hc ha hb,
    cost_value (show x+b+c+a+d=0 by linarith) hx hb hc ha,
    cost_value (show x+c+b+a+d=0 by linarith) hx hc hb ha]
  split
  · rename_i hd
    linear_combination wedge_pair hx ha hb + wedge_pair hx ha hc +
      wedge_pair hx hb hc + triangle_three (show x+a+b+c=0 by linarith) ha hb hc
  · rename_i hd
    have e := square_six h hx ha hb hc hd
    unfold residue at e
    linear_combination e + (wedge_pair hx ha hb + wedge_pair hx ha hc + wedge_pair hx hb hc)/2

end

end StarSwitch

namespace StarSwitch

open Filter Finset

noncomputable section

def sgn (e : Bool) : ℝ := if e then 1 else -1

@[simp] theorem sgn_ne (e : Bool) : sgn e ≠ 0 := by cases e <;> norm_num [sgn]

@[simp] theorem sgn_sq (e : Bool) : sgn e * sgn e = 1 := by cases e <;> norm_num [sgn]

structure Leaf where
  side : Bool
  p : ℝ

def Leaf.s (l : Leaf) : ℝ := sgn l.side

def Leaf.w (l : Leaf) : ℝ := l.s * l.p

def Leaf.on (l : Leaf) : ℝ := if 0 < l.w then 1 else 0

def Leaf.live (l : Leaf) : ℝ := if l.p = 0 then 0 else l.s

def arc (l : Leaf) (t : ℝ) : ℝ := l.w * max 0 (l.s * t)

def arm (l : Leaf) (u : J) : J := l.w • positive (l.s • u)

theorem read_arm (l : Leaf) (u : J) :
    ∀ᶠ t in scaleFilter, readJ t (arm l u) = arc l (readJ t u) := by
  filter_upwards [read_positive (l.s • u)] with t ht
  rw [arm, map_smul, ht, map_smul]
  rfl

theorem arm_pos (l : Leaf) {u : J} (e : above u) :
    arm l u = if l.side then l.p • u else 0 := by
  obtain ⟨s,p⟩ := l
  cases s
  · simp only [arm,Leaf.w,Leaf.s,sgn,Bool.false_eq_true,ite_false,neg_one_smul,
      positive_neg_of e,smul_zero]
  · simp [arm,Leaf.w,Leaf.s,sgn,positive_of e]

theorem arm_neg (l : Leaf) {u : J} (e : above (-u)) :
    arm l u = if l.side then 0 else l.p • u := by
  obtain ⟨s,p⟩ := l
  cases s
  · simp [arm,Leaf.w,Leaf.s,sgn,positive_of e]
  · simp [arm,Leaf.w,Leaf.s,sgn,positive_of_neg e]

def gate (i j k b c : J) (x y z d : Leaf) : J :=
  positive (arm x (i-c) + arm y (j-c) + arm z (k-c) + arm d (b-c))

abbrev Kern := Leaf → Leaf → Leaf → Leaf → ℝ

abbrev Sample := Leaf × Leaf × Leaf × Leaf

def sample (v : Sample) (g : Kern) := g v.1 v.2.1 v.2.2.1 v.2.2.2

structure Ensemble where
  E : Kern →ₗ[ℝ] ℝ
  finite : ∃ S : Finset Sample, ∀ g, (∀ v ∈ S, sample v g = 0) → E g = 0
  front : ∀ g, E (fun x y z d => g y x z d) = E g
  middle : ∀ g, E (fun x y z d => g x z y d) = E g
  back : ∀ g, E (fun x y z d => g x y d z) = E g

def probe (i j k b c : J) : Kern :=
  fun x y z d => tailJ (gate i j k b c x y z d)

def full (i j k b c : J) : Kern :=
  probe i j k b c + probe i j k c b + probe i j b c k +
  probe i k b c j + probe j k b c i

def peak (i j k b c : ℝ) := max (max i j) (max k (max b c))

def Holds (M : Ensemble) : Prop :=
  ∀ (i j k b c p : J), (∀ᶠ t in scaleFilter,
    peak (readJ t i) (readJ t j) (readJ t k) (readJ t b) (readJ t c) = readJ t p) →
    M.E (full i j k b c) = tailJ p -
      (tailJ i + tailJ j + tailJ k + tailJ b + tailJ c) / 5

def coeff (x y z d : Leaf) :=
  x.live*y.live*z.live*d.live*(x.on-y.on)

def switchPay (x y z d : Leaf) := coeff x y z d * cost x.p y.p z.p d.p

def flagPay (x y z d : Leaf) := coeff x y z d * x.p * (2+opp x.p y.p)

def share (x y z d : Leaf) := x.live*y.live*z.live*d.live*x.on *
  ((x.p-y.p)*(2+opp x.p y.p)-4*cost x.p y.p z.p d.p)

def avg6 (g : Kern) : Kern := fun x y z d =>
  g x y z d + g x z y d + g x y d z +
  g x d y z + g x z d y + g x d z y

theorem share_zero : avg6 share = 0 := by
  funext x y z d
  by_cases hx : x.p = 0
  · simp [avg6,share,Leaf.live,hx]
  by_cases hy : y.p = 0
  · simp [avg6,share,Leaf.live,hy]
  by_cases hz : z.p = 0
  · simp [avg6,share,Leaf.live,hz]
  by_cases hd : d.p = 0
  · simp [avg6,share,Leaf.live,hd]
  have e := cost_six hx hy hz hd
  unfold reward at e
  simp only [avg6,share,Pi.zero_apply]
  linear_combination (x.live*y.live*z.live*d.live*x.on) *
    (-4*e-2*opp_balance x.p y.p-2*opp_balance x.p z.p-2*opp_balance x.p d.p)

theorem expect6 (M : Ensemble) (g : Kern) : M.E (avg6 g) = 6*M.E g := by
  let s : Kern → Kern := fun f x y z d => f x z y d
  let t : Kern → Kern := fun f x y z d => f x y d z
  have es (f : Kern) : M.E (s f) = M.E f := M.middle f
  have et (f : Kern) : M.E (t f) = M.E f := M.back f
  change M.E (g+s g+t g+t (s g)+s (t g)+s (t (s g))) = _
  simp only [map_add,es,et]
  ring

theorem ensemble_balance (M : Ensemble) : M.E flagPay = 2*M.E switchPay := by
  let flip : Kern → Kern := fun f x y z d => f y x z d
  have ef (f : Kern) : M.E (flip f) = M.E f := M.front f
  have hn : flagPay + flip flagPay - (2:ℝ) • (switchPay + flip switchPay) =
      share + flip share := by
    funext x y z d
    simp only [flagPay,share,switchPay,flip,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,coeff,cost_front x.p y.p,opp_sym y.p x.p]
    ring
  have h := congrArg M.E hn
  simp only [map_add,map_sub,map_smul,smul_eq_mul,ef] at h
  have e := expect6 M share
  rw [share_zero,map_zero] at e
  linarith

end

end StarSwitch

namespace StarSwitch

open Filter

noncomputable section

def slope (l : Leaf) (a b : ℝ) :=
  if (0 < a ∨ a = 0 ∧ 0 < b) then (if l.side then l.p else 0)
  else (if l.side then 0 else l.p)

theorem arm_fixed (l : Leaf) {a b : ℝ} (c d : ℝ) (sep : a ≠ 0 ∨ b ≠ 0) :
    arm l (a,b,c,d) = slope l a b • (a,b,c,d) := by
  unfold slope
  split
  · rename_i h
    rw [arm_pos l (by simp only [above];tauto)]
    split <;> simp
  · rename_i h
    rw [arm_neg l (by simp only [above,Prod.fst_neg,Prod.snd_neg];grind)]
    split <;> simp

def line (p : J) (v h : ℝ) : J := (p.1,p.2.1,p.2.2.1*v,p.2.2.2*h)

def Apart (p q : J) : Prop := p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1

theorem line_sub (p q : J) (v h : ℝ) :
    line p v h - line q v h = line (p-q) v h := by
  simp only [line,Prod.fst_sub,Prod.snd_sub,Prod.mk_sub_mk,sub_mul]

theorem line_add (p q : J) (v h : ℝ) :
    line p v h + line q v h = line (p+q) v h := by
  simp only [line,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,add_mul]

theorem line_smul (a : ℝ) (p : J) (v h : ℝ) :
    a • line p v h = line (a • p) v h := by
  ext <;> simp [line,mul_assoc]

def activeRay (l : Leaf) (p q : J) :=
  slope l (p.1-q.1) (p.2.1-q.2.1) • (p-q)

theorem arm_line (l : Leaf) {p q : J} (sep : Apart p q) (v h : ℝ) :
    arm l (line p v h - line q v h) = line (activeRay l p q) v h := by
  rw [line_sub,activeRay,← line_smul]
  exact arm_fixed _ _ _ (by simpa only [Apart,Prod.fst_sub,Prod.snd_sub,sub_ne_zero] using sep)

def jump (i j k b c : J) (v : ℝ) : Kern :=
  probe (line i v 1) (line j v 1) (line k v 1) (line b v 1) (line c v 1) +
  probe (line i v (-1)) (line j v (-1)) (line k v (-1)) (line b v (-1)) (line c v (-1))

theorem jump_line (p : J) (v : ℝ) :
    tailJ (positive (line p v 1)) + tailJ (positive (line p v (-1))) =
    if p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2.1*v = 0 then |p.2.2.2| else 0 := by
  simp only [line,mul_one,mul_neg,tail_pair]

theorem jump_fixed {i j k b c : J}
    (hi : Apart i c) (hj : Apart j c) (hk : Apart k c) (hb : Apart b c) :
    jump i j k b c 1 = jump i j k b c (-1) := by
  funext x y z d
  simp only [jump,Pi.add_apply,probe,gate,arm_line x hi,arm_line y hj,arm_line z hk,
    arm_line d hb,line_add,jump_line,mul_neg,mul_one,neg_eq_zero]

theorem read_max {x y : J} (h : above (x-y)) :
    ∀ᶠ t in scaleFilter, max (readJ t x) (readJ t y) = readJ t x := by
  filter_upwards [read_pos h] with t ht
  rw [map_sub, sub_pos] at ht
  exact max_eq_left ht.le

def head4 (p : J) (h : ℝ) : J := (p.1,p.2.1,p.2.2.1,h)

theorem max_offset {p q : J} (sep : Apart p q) (a b : ℝ) :
    ∃ r ∈ ({p,q} : Set J), ∃ h : ℝ, ∀ ε : ℝ, ∀ᶠ t in scaleFilter,
      max (readJ t (head4 p (a*ε))) (readJ t (head4 q (b*ε))) =
        readJ t (head4 r (h*ε)) := by
  unfold Apart at sep
  by_cases e : q.1 < p.1 ∨ p.1=q.1 ∧ q.2.1<p.2.1
  · refine ⟨p,by simp,a,fun ε => read_max ?_⟩
    simp only [above,head4,Prod.fst_sub,Prod.snd_sub,sub_pos,sub_eq_zero]
    tauto
  · refine ⟨q,by simp,b,fun ε => ?_⟩
    suffices h : above (head4 q (b*ε) - head4 p (a*ε)) by
      filter_upwards [read_max h] with t ht
      rw [max_comm,ht]

    simp only [above,head4,Prod.fst_sub,Prod.snd_sub,sub_pos,sub_eq_zero]
    grind

def far (r u w : ℝ) : J := (r,u,w,1)

def top (a : ℝ) : J := (a,0,0,0)

def mid (a : ℝ) : J := (0,a,0,0)

def near : J := (0,0,1,0)

theorem max_far {r u j k v : ℝ} (hr : r ≠ 0) (hu : u ≠ 0)
    (hj : j ≠ 0) (hk : k ≠ 0) (hv : v ≠ 0) (w : ℝ) :
    ∃ (p : J) (b : ℝ), ∀ ε : ℝ, ∀ᶠ t in scaleFilter,
      peak (readJ t (line (far r u w) v ε)) (readJ t (line (top j) v ε))
        (readJ t (line (mid k) v ε)) (readJ t (line near v ε)) (readJ t (line 0 v ε)) =
        readJ t (head4 p (b*ε)) := by
  obtain ⟨y,hy,a,e⟩ := max_offset (p:=(r,u,w*v,0)) (q:=top j)
    (by simp [Apart,top,hu]) 1 0
  let d : J := (0,0,max v 0,0)
  have nearEq (ε : ℝ) : ∀ᶠ t in scaleFilter,
      max (readJ t (line near v ε)) (readJ t (line 0 v ε)) =
        readJ t (head4 d (0*ε)) := by
    rcases hv.lt_or_gt with hn|hp
    · have w' := read_max (x:=line 0 v ε) (y:=line near v ε)
        (by simp [above,line,near,hn])
      rw [show head4 d (0*ε)=line 0 v ε by simp [d,line,head4,max_eq_right hn.le]]
      simpa only [max_comm] using w'
    · rw [show head4 d (0*ε)=line near v ε by simp [d,line,head4,near,max_eq_left hp.le]]
      exact read_max (by simp [above,line,near,hp])
  obtain ⟨z,hz,b,f⟩ := max_offset (p:=mid k) (q:=d) (by simp [Apart,d,mid,hk]) 0 0
  have yz : Apart y z := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy hz
    rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> simp [Apart,mid,top,d,hr,hj]
  obtain ⟨s,_,c,g⟩ := max_offset yz a b
  refine ⟨s,c,fun ε => ?_⟩
  filter_upwards [e ε,nearEq ε,f ε,g ε] with t e₁ e₂ e₃ e₄
  rw [peak,e₂,show line (mid k) v ε = head4 (mid k) (0*ε) by simp [line,mid,head4],e₃,← e₄,← e₁]
  simp [line,far,top,head4]

def two (i j k : J) (v : ℝ) : Kern :=
  jump i j k near 0 v + jump i j k 0 near v

theorem two_eq {M : Ensemble} (hm : Holds M) {r u j k : ℝ}
    (hr : r ≠ 0) (hu : u ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (w : ℝ) :
    M.E (two (far r u w) (top j) (mid k) 1) =
    M.E (two (far r u w) (top j) (mid k) (-1)) := by
  let i := far r u w
  let b := top j
  let c := mid k
  have eq (v : ℝ) (hv : v ≠ 0) :
      M.E (two i b c v) + M.E (jump i b near 0 c v) +
      M.E (jump i c near 0 b v) + M.E (jump b c near 0 i v) = 0 := by
    obtain ⟨p,a,e⟩ := max_far hr hu hj hk hv w
    have e₁ := hm _ _ _ _ _ _ (e 1)
    have e₂ := hm _ _ _ _ _ _ (e (-1))
    unfold full at e₁ e₂
    simp only [map_add] at e₁ e₂
    simp only [two,jump,map_add,i,b,c]
    simp only [line,tailJ,LinearMap.coe_mk,AddHom.coe_mk,head4] at e₁ e₂ ⊢
    linear_combination e₁ + e₂
  have ec : jump i b near 0 c 1 = jump i b near 0 c (-1) :=
    jump_fixed (by simp [i,c,far,mid,Apart,hr]) (by simp [b,c,top,mid,Apart,hj])
      (by simp [c,near,mid,Apart,hk.symm]) (by simp [c,mid,Apart,hk.symm])
  have eb : jump i c near 0 b 1 = jump i c near 0 b (-1) :=
    jump_fixed (by simp [i,b,top,far,Apart,hu]) (by simp [b,c,top,mid,Apart,hj.symm])
      (by simp [b,near,top,Apart,hj.symm]) (by simp [b,top,Apart,hj.symm])
  have ei : jump b c near 0 i 1 = jump b c near 0 i (-1) :=
    jump_fixed (by simp [i,b,top,far,Apart,hu.symm]) (by simp [i,c,far,mid,Apart,hr.symm])
      (by simp [i,near,far,Apart,hr.symm]) (by simp [i,far,Apart,hr.symm])
  have e := eq 1 one_ne_zero
  rw [ec,eb,ei] at e
  change M.E (two i b c 1) = M.E (two i b c (-1))
  linear_combination e - eq (-1) (by norm_num)

end

end StarSwitch

namespace StarSwitch

noncomputable section

def pick (x : Leaf) (r : ℝ) := if 0 < x.s*r then x.p else 0

def step (p : ℝ) : J := (0,0,p,0)

theorem arm_pick (l : Leaf) {a b c : ℝ} (d : ℝ)
    (ha : a ≠ 0) : arm l (a,b,c,d) = pick l a • (a,b,c,d) := by
  rw [arm_fixed _ _ _ (.inl ha)]
  rcases ha.lt_or_gt with h|h <;> obtain ⟨e,p⟩ := l <;> cases e <;>
    simp [pick,slope,Leaf.s,sgn,h,h.ne,h.ne',h.not_gt]

theorem arm_second (l : Leaf) {b : ℝ} (c d : ℝ)
    (hb : b ≠ 0) : arm l (0,b,c,d) = pick l b • ((0,b,c,d):J) := by
  rw [arm_fixed _ _ _ (.inr hb)]
  rcases hb.lt_or_gt with h|h <;> obtain ⟨e,p⟩ := l <;> cases e <;>
    simp [pick,slope,Leaf.s,sgn,h,h.not_gt]

theorem arm_third (l : Leaf) {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    arm l (0,0,c,d) = pick l c • ((0,0,c,d):J) := by
  rcases hc.lt_or_gt with h|h
  · rw [arm_neg l (by simp [above,h])]
    obtain ⟨e,p⟩ := l
    cases e <;> simp [pick,Leaf.s,sgn,h,h.not_gt]
  · rw [arm_pos l (by simp [above,h])]
    obtain ⟨e,p⟩ := l
    cases e <;> simp [pick,Leaf.s,sgn,h,h.not_gt]

def detect (a b c X Y Z D : ℝ) :=
  if Y = X*a ∧ Z = X*b ∧ D = X*c then |X| else 0

variable {a b c j k v t r : ℝ}

theorem ray_linear (ha : a ≠ 0) (_hb : b ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hv : v ≠ 0) (ht : t ≠ r) (c ε : ℝ) (x y z d : Leaf) :
    let X := pick x (-j*a)
    let Y := pick y j
    let Z := pick z k
    let D := pick d ((t-r)*v)
    gate (line (far (-j*a) (-k*b) (-c)) v ε) (line (top j) v ε)
       (line (mid k) v ε) (line (step t) v ε) (line (step r) v ε) x y z d =
      positive ((Y-X*a)*j,(Z-X*b)*k,
        (D*(t-r)-(X+Y+Z)*r-X*c)*v,X*ε) := by
  dsimp only
  simp only [gate,line,far,top,step,mid,Prod.mk_sub_mk,sub_zero,zero_mul,one_mul]
  rw [arm_pick x _ (mul_ne_zero (neg_ne_zero.mpr hj) ha),arm_pick y _ hj,
    arm_second z _ _ hk,← sub_mul t r,arm_third d (mul_ne_zero (sub_ne_zero.mpr ht) hv)]
  congr 1
  ext <;> simp <;> ring

theorem ray_jump (ha : a ≠ 0) (hb : b ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hv : v ≠ 0) (ht : t ≠ r) (c : ℝ) (x y z d : Leaf) :
    let X := pick x (-j*a)
    let Y := pick y j
    let Z := pick z k
    let D := pick d ((t-r)*v)
    jump (far (-j*a) (-k*b) (-c)) (top j) (mid k) (step t) (step r) v x y z d =
      detect a b c X Y Z (D*(t-r)-(X+Y+Z)*r) := by
  simp only [jump,Pi.add_apply,probe,ray_linear ha hb hj hk hv ht,
     mul_one,mul_neg_one,tail_pair,detect,mul_eq_zero,hv,hj,hk,or_false,sub_eq_zero]

def response (a b c X Y Z : ℝ) (d : Leaf) :=
  d.s * (detect a b c X Y Z d.p - detect a b c X Y Z 0 -
    (detect a b c X Y Z (-(X+Y+Z+d.p)) - detect a b c X Y Z (-(X+Y+Z))))

theorem two_value (ha : a ≠ 0) (hb : b ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (c : ℝ) (x y z d : Leaf) :
    two (far (-j*a) (-k*b) (-c)) (top j) (mid k) 1 x y z d -
    two (far (-j*a) (-k*b) (-c)) (top j) (mid k) (-1) x y z d =
      response a b c (pick x (-j*a)) (pick y j) (pick z k) d := by
  have e (v : ℝ) (hv : v ≠ 0) :
      two (far (-j*a) (-k*b) (-c)) (top j) (mid k) v x y z d =
      detect a b c (pick x (-j*a)) (pick y j) (pick z k) (pick d v) +
      detect a b c (pick x (-j*a)) (pick y j) (pick z k)
        (-((pick x (-j*a)+pick y j+pick z k)+pick d (-v))) := by
    have e₁ := ray_jump ha hb hj hk hv one_ne_zero c x y z d
    have e₂ := ray_jump ha hb hj hk hv zero_ne_one c x y z d
    change jump _ _ _ (step 1) (step 0) v _ _ _ _ +
      jump _ _ _ (step 0) (step 1) v _ _ _ _ = _
    rw [e₁,e₂]
    simp only [sub_zero,mul_one,one_mul,mul_zero,zero_sub,mul_neg_one,neg_one_mul]
    congr 2
    ring
  rw [e 1 one_ne_zero,e (-1) (by norm_num)]
  obtain ⟨s,p⟩ := d
  cases s <;> norm_num [pick,Leaf.s,sgn,response] <;> ring

theorem response_zero {M : Ensemble} (hm : Holds M) (ha : a ≠ 0) (hb : b ≠ 0)
    (hj : j ≠ 0) (hk : k ≠ 0) (c : ℝ) :
    M.E (fun x y z d => response a b c (pick x (-j*a)) (pick y j) (pick z k) d) = 0 := by
  have e := two_eq hm (mul_ne_zero (neg_ne_zero.mpr hj) ha)
    (mul_ne_zero (neg_ne_zero.mpr hk) hb) hj hk (-c)
  rw [show (fun x y z d => response a b c (pick x (-j*a)) (pick y j) (pick z k) d) =
    two (far (-j*a) (-k*b) (-c)) (top j) (mid k) 1 -
    two (far (-j*a) (-k*b) (-c)) (top j) (mid k) (-1) from
    funext fun x => funext fun y => funext fun z =>
      funext fun d => (two_value ha hb hj hk c x y z d).symm]
  rw [map_sub,e,sub_self]

def normal (x y z : Leaf) (w : ℝ) : Params := (y.p/x.p,z.p/x.p,w/x.p)

def raySign (x y : Leaf) := x.s*(x.on-y.on)

theorem sign_weight (x y : Leaf) (hx : x.p ≠ 0) (hy : y.p ≠ 0) :
    (if 0 < x.s * (-y.s*(y.p/x.p)) then |x.p| else 0) =
      raySign x y * x.p := by
  have eq : x.s * (-y.s*(y.p/x.p)) = -y.w / x.w := by
    rw [Leaf.w,Leaf.w]
    have hs : x.s ≠ 0 := sgn_ne _
    field_simp
    have h := sgn_sq x.side
    change x.s * x.s = 1 at h
    linear_combination -y.s * h
  have rx : |x.p| = |x.w| := by
    rw [Leaf.w,abs_mul]
    have : |x.s|=1 := by unfold Leaf.s;cases x.side <;> norm_num [sgn]
    rw [this,one_mul]
  have ex : x.w ≠ 0 := mul_ne_zero (sgn_ne _) hx
  have ey : y.w ≠ 0 := mul_ne_zero (sgn_ne _) hy
  rw [eq,rx,raySign,mul_right_comm x.s _ x.p,← Leaf.w]
  unfold Leaf.on
  rcases ex.lt_or_gt with e|e <;> rcases ey.lt_or_gt with u|u
  · have h := div_neg_of_pos_of_neg (neg_pos.mpr u) e
    simp [h.not_gt,e.not_gt,u.not_gt]
  · have h := div_pos_of_neg_of_neg (neg_neg_of_pos u) e
    simp [h,e.not_gt,u,abs_of_neg e]
  · have h := div_pos (neg_pos.mpr u) e
    simp [h,e,u.not_gt,abs_of_pos e]
  · have h := div_neg_of_neg_of_pos (neg_neg_of_pos u) e
    simp [h.not_gt,e,u]

theorem pick_eq (x : Leaf) (e : Bool) :
    pick x (sgn e) = if e = x.side then x.p else 0 := by
  obtain ⟨t,p⟩ := x
  cases t <;> cases e <;> norm_num [pick,sgn,Leaf.s]

theorem hit_key (x y z : Leaf) (w a b c : ℝ) (hx : x.p ≠ 0) :
    (y.p = x.p*a ∧ z.p = x.p*b ∧ w = x.p*c) ↔
      (a,b,c) = normal x y z w := by
  simp only [normal,Prod.mk.injEq,eq_div_iff hx]
  rw [mul_comm x.p a,mul_comm x.p b,mul_comm x.p c]
  tauto

theorem weighted_hit (x y z : Leaf) (w : ℝ → ℝ → ℝ → ℝ)
    (a b c : ℝ) (u v : Bool) :
    let X := pick x (-sgn u*a)
    let Y := pick y (sgn u)
    let Z := pick z (sgn v)
    test 1 a b c * detect a b c X Y Z (w X Y Z) =
      if u = y.side ∧ v = z.side ∧ (a,b,c) = normal x y z (w x.p y.p z.p)
      then raySign x y * test x.p y.p z.p (w x.p y.p z.p) else 0 := by
  dsimp only
  by_cases e : x.p = 0 ∨ y.p = 0 ∨ z.p = 0
  · rw [test_zero e]
    simp only [mul_zero,ite_self]
    rcases e with e|e|e
    · simp [pick,e,detect]
    · rw [show pick y (sgn u) = 0 by simp [pick,e]]
      by_cases h : a=0
      · rw [test_zero (.inr (.inl h)),zero_mul]
      unfold detect
      split
      · rename_i h'
        have m := (mul_eq_zero.mp h'.1.symm).resolve_right h
        rw [m,abs_zero,mul_zero]
      · ring
    · rw [show pick z (sgn v) = 0 by simp [pick,e]]
      by_cases h : b=0
      · rw [test_zero (.inr (.inr h)),zero_mul]
      unfold detect
      split
      · rename_i h'
        have m := (mul_eq_zero.mp h'.2.1.symm).resolve_right h
        rw [m,abs_zero,mul_zero]
      · ring
  push Not at e
  obtain ⟨hx,hy,hz⟩ := e
  rw [pick_eq,pick_eq]
  by_cases hu : u = y.side
  · subst u
    by_cases hv : v = z.side
    · subst v
      simp only [ite_true,true_and,detect,pick]
      by_cases hp : (a,b,c) = normal x y z (w x.p y.p z.p)
      · have h := (hit_key x y z _ _ _ _ hx).2 hp
        rw [ite_eq_left hp]
        have wt := sign_weight x y hx hy
        have he := congrArg Prod.fst hp
        change a = y.p/x.p at he
        rw [← he] at wt
        have ef := test_scale hx 1 a b c
        rw [mul_one,← h.1,← h.2.1,← h.2.2] at ef
        rw [ef]
        unfold Leaf.s at wt
        by_cases s : 0 < sgn x.side * (-sgn y.side*a)
        · simp only [Leaf.s,s,ite_true] at wt ⊢
          rw [ite_eq_left h,wt];ring
        · simp only [Leaf.s,s,ite_false,abs_zero,ite_self] at wt ⊢
          linear_combination test 1 a b c * wt
      · simp only [ite_eq_right hp]
        unfold Leaf.s
        split
        · rw [ite_eq_right (mt (hit_key x y z _ _ _ _ hx).1 hp),mul_zero]
        · simp
    · simp only [hv,ite_false,ite_true,true_and,false_and]
      unfold detect
      split
      · rename_i h
        rcases mul_eq_zero.mp h.2.1.symm with e|e
        · rw [e,abs_zero,mul_zero]
        · rw [test_zero (.inr (.inr e)),zero_mul]
      · ring
  · simp only [hu,ite_false,false_and]
    by_cases h : pick x (-sgn u*a) = 0
    · simp only [detect,h,abs_zero,ite_self,mul_zero]
    by_cases t : a = 0
    · rw [test_zero (.inr (.inl t)),zero_mul]
    simp only [detect,(mul_ne_zero h t).symm,false_and,ite_false,mul_zero]

end

end StarSwitch

namespace StarSwitch

open Finset

noncomputable section

def kernel (u v : Bool) (m : Params) : Kern :=
  (test 1 m.1 m.2.1 m.2.2) • fun x y z d =>
    response m.1 m.2.1 m.2.2 (pick x (-sgn u*m.1)) (pick y (sgn u)) (pick z (sgn v)) d

theorem kernel_zero {M : Ensemble} (hm : Holds M) (u v : Bool) (m : Params) :
    M.E (kernel u v m) = 0 := by
  unfold kernel
  rw [map_smul,smul_eq_mul]
  by_cases e : m.1 = 0 ∨ m.2.1 = 0
  · rw [test_zero (.inr e),zero_mul]
  push Not at e
  rw [response_zero hm e.1 e.2 (sgn_ne _) (sgn_ne _),mul_zero]

def mark (x y z : Leaf) (u v : Bool) (f : ℝ → ℝ → ℝ → ℝ) (m : Params) :=
  test 1 m.1 m.2.1 m.2.2 *
    detect m.1 m.2.1 m.2.2 (pick x (-sgn u*m.1)) (pick y (sgn u)) (pick z (sgn v))
      (f (pick x (-sgn u*m.1)) (pick y (sgn u)) (pick z (sgn v)))

theorem mark_sum {T : Finset Params} {x y z : Leaf}
    (u v : Bool) (f : ℝ → ℝ → ℝ → ℝ)
    (h : normal x y z (f x.p y.p z.p) ∈ T) :
    ∑ m ∈ T, mark x y z u v f m =
      if u = y.side ∧ v = z.side then raySign x y * test x.p y.p z.p (f x.p y.p z.p)
      else 0 := by
  unfold mark
  simp only [weighted_hit,Prod.mk.eta]
  by_cases e : u=y.side ∧ v=z.side
  · simp [e.1,e.2,h]
  · simp only [← and_assoc,e,false_and,ite_false,sum_const_zero]

def directions (x y z d : Leaf) : Finset Params := by
  classical
  exact {normal x y z d.p, normal x y z 0,
    normal x y z (-(x.p+y.p+z.p+d.p)), normal x y z (-(x.p+y.p+z.p))}

theorem kernel_sum {T : Finset Params} {x y z d : Leaf}
    (h : directions x y z d ⊆ T) (u v : Bool) :
    ∑ m ∈ T, kernel u v m x y z d =
    if u=y.side ∧ v=z.side then 2*d.s*raySign x y * cost x.p y.p z.p d.p else 0 := by
  classical
  have h₁ := mark_sum (x:=x) (y:=y) (z:=z) u v (fun _ _ _ => d.p) (h (by simp [directions]))
  have h₂ := mark_sum (x:=x) (y:=y) (z:=z) u v (fun _ _ _ => 0) (h (by simp [directions]))
  have h₃ := mark_sum (x:=x) (y:=y) (z:=z) u v (fun a b c => -(a+b+c+d.p)) (h (by simp [directions]))
  have h₄ := mark_sum (x:=x) (y:=y) (z:=z) u v (fun a b c => -(a+b+c)) (h (by simp [directions]))
  have e (m : Params) : kernel u v m x y z d =
      d.s * ((mark x y z u v (fun _ _ _ => d.p) m - mark x y z u v (fun _ _ _ => 0) m) -
        (mark x y z u v (fun a b c => -(a+b+c+d.p)) m -
          mark x y z u v (fun a b c => -(a+b+c)) m)) := by
    simp only [kernel,Pi.smul_apply,smul_eq_mul,mark,response]
    ring
  simp_rw [e,← mul_sum,sum_sub_distrib]
  rw [h₁,h₂,h₃,h₄]
  have e₀ := test_back x.p y.p z.p 0
  rw [add_zero] at e₀
  rw [e₀,test_back,cost]
  split <;> ring

theorem cost_live (x y z d : Leaf) :
    y.s*z.s*(2*d.s*raySign x y*cost x.p y.p z.p d.p) = 2*switchPay x y z d := by
  unfold switchPay coeff raySign
  by_cases e : x.p=0 ∨ y.p=0 ∨ z.p=0
  · rw [cost,test_zero e,test_zero e];ring
  by_cases h : d.p=0
  · rw [cost,h];ring
  push Not at e
  simp only [Leaf.live,e.1,e.2.1,e.2.2,h,ite_false]
  ring

def collect (T : Finset Params) : Kern :=
  ∑ u : Bool, ∑ v : Bool, (sgn u * sgn v) • ∑ m ∈ T, kernel u v m

theorem collect_eq {T : Finset Params} {x y z d : Leaf} (h : directions x y z d ⊆ T) :
    collect T x y z d = 2 * switchPay x y z d := by
  simp only [collect,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,kernel_sum h]
  simp only [ite_and,mul_ite,mul_zero,sum_ite_irrel,sum_const_zero]
  simp only [sum_ite_eq',mem_univ,ite_true]
  exact cost_live x y z d

theorem switch_zero {M : Ensemble} (h : Holds M) : M.E switchPay = 0 := by
  classical
  obtain ⟨S,hS⟩ := M.finite
  let T := S.biUnion (fun v => directions v.1 v.2.1 v.2.2.1 v.2.2.2)
  have h₀ : M.E (collect T) = 0 := by
    simp only [collect,map_sum,map_smul,kernel_zero h,sum_const_zero,smul_zero]
  have e : M.E (collect T - (2:ℝ) • switchPay) = 0 := by
    apply hS
    rintro ⟨x,y,z,d⟩ hmem
    change collect T x y z d - 2 * switchPay x y z d = 0
    apply sub_eq_zero.mpr
    exact collect_eq fun m hm => mem_biUnion.mpr ⟨(x,y,z,d),hmem,hm⟩
  rw [map_sub,map_smul,smul_eq_mul,h₀] at e
  linarith

theorem switch_bound {M : Ensemble} (h : Holds M) : M.E flagPay = 0 := by
  rw [ensemble_balance,switch_zero h,mul_zero]

end

end StarSwitch

namespace StarSwitch

noncomputable section

def idle (x : Leaf) (v : ℝ) : ℝ := if pick x v = 0 then 1 else 0

def awake (x : Leaf) (v : ℝ) : ℝ := if 0 < pick x v * v then 1 else 0

theorem idle_diff (x : Leaf) : idle x (-1) - idle x 1 = x.live := by
  obtain ⟨e,p⟩ := x
  cases e <;> by_cases h : p=0 <;> norm_num [idle,pick,Leaf.live,Leaf.s,sgn,h]

theorem awake_diff (x : Leaf) : awake x (-1) - awake x 1 = -x.live*x.on := by
  obtain ⟨e,p⟩ := x
  cases e <;> by_cases h : p=0 <;>
    norm_num [awake,pick,Leaf.live,Leaf.on,Leaf.w,Leaf.s,sgn,h]
  split <;> norm_num

theorem pick_sum (x : Leaf) : pick x 1 - pick x (-1) = x.w := by
  obtain ⟨e,p⟩ := x
  cases e <;> norm_num [pick,Leaf.w,Leaf.s,sgn]

theorem pick_sign (x : Leaf) : max 0 (pick x 1) + max 0 (-pick x (-1)) = x.w*x.on := by
  obtain ⟨e,p⟩ := x
  cases e <;> norm_num [pick,Leaf.w,Leaf.s,Leaf.on,sgn] <;>
    split_ifs <;> grind

theorem live_mul (x : Leaf) : x.w = x.live*x.p := by
  by_cases h : x.p=0 <;> simp [Leaf.w,Leaf.live,h]

def ray2 (x y : Leaf) (t : ℝ) :=
  if pick x (-t) + pick y (-t) = 0 then |pick x (-t)| else 0

theorem double_live (x y : Leaf) :
    ray2 x y (-1) - ray2 x y 1 =
      x.live*y.live*(x.on-y.on)*x.p*opp x.p y.p := by
  obtain ⟨s,p⟩ := x
  obtain ⟨t,q⟩ := y
  by_cases hp : p = 0
  · simp [ray2,pick,hp]
  by_cases hq : q = 0
  · cases s <;> norm_num [ray2,pick,hq,hp,Leaf.s,sgn,Leaf.live]
  by_cases h : p+q=0
  · have h' : q = -p := by linarith
    subst q
    rcases (show p ≠ 0 from hp).lt_or_gt with u|u <;> cases s <;> cases t <;>
      norm_num [ray2,pick,Leaf.s,sgn,Leaf.on,Leaf.w,Leaf.live,hp,opp,u,u.not_gt,
        abs_of_neg,abs_of_pos]
  · cases s <;> cases t <;> norm_num [ray2,pick,Leaf.s,sgn,hp,hq,h,opp]

def out (a b c u : ℝ) := tailJ (positive (a,b,c,u))

theorem out_first (u b c : ℝ) (x : Leaf) (v : ℝ) (hv : v ≠ 0) :
    out (pick x v * v) b c u = awake x v*u + idle x v * out 0 b c u := by
  unfold out
  by_cases h : pick x v = 0
  · simp [awake,idle,h]
  rcases (mul_ne_zero h hv).lt_or_gt with e|e <;>
    simp [tail_pos,awake,idle,e,e.not_gt,h]

theorem out_second (u c : ℝ) (x : Leaf) (v : ℝ) (hv : v ≠ 0) :
    out 0 (pick x v * v) c u = awake x v*u + idle x v * out 0 0 c u := by
  unfold out
  by_cases h : pick x v = 0
  · simp [awake,idle,h]
  rcases (mul_ne_zero h hv).lt_or_gt with e|e <;>
    simp [tail_pos,awake,idle,e,e.not_gt,h]

theorem out_third (u : ℝ) (x : Leaf) (v : ℝ) (hv : v ≠ 0) :
    out 0 0 (pick x v * v) u = awake x v*u + idle x v * max 0 u := by
  unfold out
  by_cases h : pick x v = 0
  · simp [tail_pos,awake,idle,h]
  rcases (mul_ne_zero h hv).lt_or_gt with e|e <;>
    simp [tail_pos,awake,idle,e,e.not_gt,h]

def lastValue (x y z d : Leaf) (t u v : ℝ) :=
  x.w * (awake d v + idle d v * (awake z u + idle z u *
    (awake y t + idle y t * x.on)))

def tailEnd (x y z d : Leaf) (t u v f h : ℝ) :=
  out (pick d v * v) (pick z u * u) (pick y t * t)
    (pick x (f*h)*(f*h) + h*(pick y t+pick z u+pick d v)*((f-1)/2))

theorem tailEnd_pair (x y z d : Leaf) {t u v : ℝ}
    (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (f : ℝ) (hf : f=1 ∨ f= -1) :
    tailEnd x y z d t u v f 1 + tailEnd x y z d t u v f (-1) = lastValue x y z d t u v := by
  let g (h : ℝ) := pick x (f*h)*(f*h) + h*(pick y t+pick z u+pick d v)*((f-1)/2)
  have a : g 1 + g (-1) = x.w := by
    rcases hf with rfl|rfl <;> norm_num [g] <;> linear_combination pick_sum x
  have b : idle d v * idle z u * idle y t * (max 0 (g 1) + max 0 (g (-1))) =
       idle d v * idle z u * idle y t * (x.w*x.on) := by
    by_cases hd : pick d v = 0
    · by_cases hz : pick z u = 0
      · by_cases hy : pick y t = 0
        · congr 1
          rcases hf with rfl|rfl <;> norm_num [g,hd,hz,hy] <;>
            rw [← pick_sign x]
          ring
        · simp [idle,hy]
      · simp [idle,hz]
    · simp [idle,hd]
  unfold tailEnd lastValue
  simp only [out_first _ _ _ d v hv,out_second _ _ z u hu,out_third _ y t ht]
  unfold g at a b
  linear_combination (awake d v+idle d v*(awake z u+idle z u*awake y t))*a+b

theorem last_diff (x y z d : Leaf) (u v : ℝ) :
    lastValue x y z d (-1) u v - lastValue x y z d 1 u v =
      idle d v * idle z u * (x.live*y.live*(x.on-y.on)*x.p) := by
  unfold lastValue
  rw [live_mul]
  linear_combination x.live*x.p*idle d v*idle z u*(awake_diff y + x.on*idle_diff y)

end

end StarSwitch

namespace StarSwitch

noncomputable section

def endPt (h : ℝ) : J := (0,0,0,h)

variable {h t u v : ℝ}

theorem arm_end (x : Leaf) (hh : h ≠ 0) :
    arm x (0,0,0,h) = pick x h • ((0,0,0,h):J) := by
  rcases hh.lt_or_gt with e|e
  · rw [arm_neg x (by simp [above,e])]
    obtain ⟨s,p⟩ := x
    cases s <;> simp [pick,Leaf.s,sgn,e,e.not_gt]
  · rw [arm_pos x (by simp [above,e])]
    obtain ⟨s,p⟩ := x
    cases s <;> simp [pick,Leaf.s,sgn,e,e.not_gt]

theorem survive_zero (hh : h ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (x y z d : Leaf) :
    probe (endPt h) (step t) (mid u) (top v) 0 x y z d = tailEnd x y z d t u v 1 h := by
  simp only [probe,gate,endPt,step,top,mid,sub_zero,arm_end x hh,arm_third y ht,
    arm_second z _ _ hu,arm_pick d _ hv]
  unfold tailEnd out
  congr 2
  ext <;> simp

theorem survive_offset (hh : h ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (x y z d : Leaf) :
    probe 0 (step t) (mid u) (top v) (endPt h) x y z d =
      tailEnd x y z d t u v (-1) h := by
  simp only [probe,gate,endPt,step,top,mid,zero_sub,Prod.mk_sub_mk,Prod.neg_mk,neg_zero,
    sub_zero,arm_end x (neg_ne_zero.mpr hh),arm_third y ht,
    arm_second z _ _ hu,arm_pick d _ hv]
  unfold tailEnd out
  congr 2
  ext <;> simp
  ring

theorem gone_first (hv : v ≠ 0) (h t u : ℝ) (x y z d : Leaf) :
    let X := pick x (-v)
    let Y := pick y (-v)
    let Z := pick z (-v)
    let D := pick d (-v)
    probe (endPt h) 0 (step t) (mid u) (top v) x y z d =
      out (-(X+Y+Z+D)*v) (D*u) (Z*t) (X*h) := by
  simp only [probe,gate,endPt,step,top,mid,zero_sub,Prod.mk_sub_mk,Prod.neg_mk,neg_zero,
    sub_zero,arm_pick x _ (neg_ne_zero.mpr hv),arm_pick y _ (neg_ne_zero.mpr hv),
    arm_pick z _ (neg_ne_zero.mpr hv),arm_pick d _ (neg_ne_zero.mpr hv)]
  unfold out
  congr 2
  ext <;> simp
  ring

theorem gone_second (hu : u ≠ 0) (hv : v ≠ 0) (h t : ℝ) (x y z d : Leaf) :
    let X := pick x (-u)
    let Y := pick y (-u)
    let Z := pick z (-u)
    let D := pick d v
    probe (endPt h) 0 (step t) (top v) (mid u) x y z d =
      out (D*v) (-(X+Y+Z+D)*u) (Z*t) (X*h) := by
  simp only [probe,gate,endPt,step,top,mid,zero_sub,Prod.mk_sub_mk,Prod.neg_mk,neg_zero,
    sub_zero,arm_second x _ _ (neg_ne_zero.mpr hu),arm_second y _ _ (neg_ne_zero.mpr hu),
    arm_second z _ _ (neg_ne_zero.mpr hu),arm_pick d _ hv]
  unfold out
  congr 2
  ext <;> simp
  ring

theorem gone_third (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (h : ℝ) (x y z d : Leaf) :
    let X := pick x (-t)
    let Y := pick y (-t)
    let Z := pick z u
    let D := pick d v
    probe (endPt h) 0 (mid u) (top v) (step t) x y z d =
      out (D*v) (Z*u) (-(X+Y+Z+D)*t) (X*h) := by
  simp only [probe,gate,endPt,step,top,mid,zero_sub,Prod.mk_sub_mk,Prod.neg_mk,neg_zero,
    sub_zero,arm_third x (neg_ne_zero.mpr ht),arm_third y (neg_ne_zero.mpr ht),
    arm_second z _ _ hu,arm_pick d _ hv]
  unfold out
  congr 2
  ext <;> simp
  ring

theorem negUnit : (-1:ℝ) ≠ 0 := by norm_num

def pairEnd (t u v : ℝ) : Kern :=
  full (endPt 1) 0 (step t) (mid u) (top v) +
  full (endPt (-1)) 0 (step t) (mid u) (top v)

def fixedEnd (x y z d : Leaf) (u v : ℝ) :=
  (if pick x (-v)+pick y (-v)+pick z (-v)+pick d (-v)=0 ∧
       pick d (-v)=0 ∧ pick z (-v)=0 then |pick x (-v)| else 0) +
  (if pick d v=0 ∧ pick x (-u)+pick y (-u)+pick z (-u)+pick d v=0 ∧
       pick z (-u)=0 then |pick x (-u)| else 0)

theorem third_end (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (x y z d : Leaf) :
    probe (endPt 1) 0 (mid u) (top v) (step t) x y z d +
      probe (endPt (-1)) 0 (mid u) (top v) (step t) x y z d =
    idle d v * idle z u * ray2 x y t := by
  simp only [gone_third ht hu hv,out,mul_one,mul_neg_one,tail_pair,
    mul_eq_zero,ht,hu,hv,or_false,neg_eq_zero,idle,ray2]
  by_cases hd : pick d v = 0 <;> by_cases hz : pick z u = 0 <;> simp [hd,hz]

theorem pairEnd_eq (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (x y z d : Leaf) :
    pairEnd t u v x y z d = fixedEnd x y z d u v +
      idle d v * idle z u * ray2 x y t + 2*lastValue x y z d t u v := by
  have r :
    probe (endPt 1) 0 (step t) (mid u) (top v) x y z d +
    probe (endPt (-1)) 0 (step t) (mid u) (top v) x y z d +
    (probe (endPt 1) 0 (step t) (top v) (mid u) x y z d +
    probe (endPt (-1)) 0 (step t) (top v) (mid u) x y z d) =
    fixedEnd x y z d u v := by
    simp only [gone_first hv,gone_second hu hv,out,mul_one,mul_neg_one,tail_pair,
      mul_eq_zero,ht,hu,hv,or_false,neg_eq_zero,fixedEnd]
  simp only [pairEnd,full,Pi.add_apply,survive_zero one_ne_zero ht hu hv,
    survive_zero negUnit ht hu hv,survive_offset one_ne_zero ht hu hv,
    survive_offset negUnit ht hu hv]
  linear_combination r + third_end ht hu hv x y z d +
    tailEnd_pair x y z d ht hu hv 1 (.inl rfl) +
    tailEnd_pair x y z d ht hu hv (-1) (.inr rfl)

def diffEnd (u v : ℝ) := pairEnd (-1) u v - pairEnd 1 u v

theorem diffEnd_eval (hu : u ≠ 0) (hv : v ≠ 0) (x y z d : Leaf) :
    diffEnd u v x y z d =
      idle d v * idle z u * (x.live*y.live*(x.on-y.on)*x.p*(2+opp x.p y.p)) := by
  simp only [diffEnd,Pi.sub_apply,pairEnd_eq one_ne_zero hu hv,
    pairEnd_eq negUnit hu hv]
  linear_combination idle d v*idle z u*double_live x y + 2*last_diff x y z d u v

theorem flag_identity :
    diffEnd (-1) (-1) - diffEnd 1 (-1) - (diffEnd (-1) 1 - diffEnd 1 1) = flagPay := by
  funext x y z d
  simp only [Pi.sub_apply,flagPay,coeff,diffEnd_eval one_ne_zero one_ne_zero,
    diffEnd_eval one_ne_zero negUnit,diffEnd_eval negUnit one_ne_zero,
    diffEnd_eval negUnit negUnit,← idle_diff z,← idle_diff d]
  ring

open Filter

def endPeak (h t u v : ℝ) : J :=
  if 0 < v then top v else if 0 < u then mid u else if 0 < t then step t else endPt (max h 0)

theorem read_endPeak (h t u v : ℝ) :
    ∀ᶠ p in scaleFilter, peak (readJ p (endPt h)) (readJ p 0) (readJ p (step t))
      (readJ p (mid u)) (readJ p (top v)) = readJ p (endPeak h t u v) := by
  rw [nested]
  by_cases hv : 0 < v
  · refine Eventually.of_forall fun a => Eventually.of_forall fun b => ?_
    filter_upwards [line_event hv (-max (max h 0) (max (t*a) (u*b)))] with c hc
    simp only [endPeak,hv,ite_true,peak,readJ,endPt,step,mid,top,LinearMap.coe_mk,AddHom.coe_mk,
      Prod.fst_zero,Prod.snd_zero,zero_mul,zero_add,add_zero]
    grind
  by_cases hu : 0 < u
  · refine Eventually.of_forall fun a => ?_
    filter_upwards [line_event hu (-max (max h 0) (t*a))] with b hb
    filter_upwards [eventually_ge_atTop (0:ℝ)] with c hc
    have vc := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hv) hc
    simp only [endPeak,hv,hu,ite_false,ite_true,peak,readJ,endPt,step,mid,top,LinearMap.coe_mk,
      AddHom.coe_mk,Prod.fst_zero,Prod.snd_zero,zero_mul,zero_add,add_zero]
    grind
  by_cases ht : 0 < t
  · filter_upwards [line_event ht (-max h 0)] with a ha
    filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
    filter_upwards [eventually_ge_atTop (0:ℝ)] with c hc
    have vc := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hv) hc
    have ub := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hu) hb
    simp only [endPeak,hv,hu,ht,ite_false,ite_true,peak,readJ,endPt,step,mid,top,LinearMap.coe_mk,
      AddHom.coe_mk,Prod.fst_zero,Prod.snd_zero,zero_mul,zero_add,add_zero]
    grind
  filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  filter_upwards [eventually_ge_atTop (0:ℝ)] with c hc
  have vc := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hv) hc
  have ub := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hu) hb
  have ta := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ht) ha
  simp only [endPeak,hv,hu,ht,ite_false,peak,readJ,endPt,step,mid,top,LinearMap.coe_mk,
    AddHom.coe_mk,Prod.fst_zero,Prod.snd_zero,zero_mul,zero_add,add_zero]
  grind

theorem ensemble_impossible (M : Ensemble) (h : Holds M) : False := by
  have e (t u v : ℝ) : M.E (pairEnd t u v) =
      if 0 < v then 0 else if 0 < u then 0 else if 0 < t then 0 else 1 := by
    unfold pairEnd
    rw [map_add,h _ _ _ _ _ _ (read_endPeak 1 t u v),h _ _ _ _ _ _ (read_endPeak (-1) t u v)]
    unfold endPeak
    split_ifs <;> norm_num [tailJ,endPt,top,mid,step]
  have bad := switch_bound h
  rw [← flag_identity] at bad
  norm_num [diffEnd,map_sub,e] at bad

end

end StarSwitch

namespace StarSwitch

open Filter Finset Equiv

noncomputable section

def blank : Ensemble where
  E := 0
  finite := ⟨∅,fun _ _ => rfl⟩
  front := fun _ => rfl
  middle := fun _ => rfl
  back := fun _ => rfl

def Ensemble.plus (M N : Ensemble) : Ensemble where
  E := M.E + N.E
  finite := by
    classical
    obtain ⟨S,hS⟩ := M.finite
    obtain ⟨T,hT⟩ := N.finite
    refine ⟨S ∪ T,fun g hg => ?_⟩
    rw [LinearMap.add_apply,hS g (fun i hi => hg i (mem_union_left _ hi)),
      hT g (fun i hi => hg i (mem_union_right _ hi)),zero_add]
  front := fun g => by simp only [LinearMap.add_apply,M.front g,N.front g]
  middle := fun g => by simp only [LinearMap.add_apply,M.middle g,N.middle g]
  back := fun g => by simp only [LinearMap.add_apply,M.back g,N.back g]

def Ensemble.times (M : Ensemble) (r : ℝ) : Ensemble where
  E := r • M.E
  finite := by
    obtain ⟨S,hS⟩ := M.finite
    exact ⟨S,fun g hg => by rw [LinearMap.smul_apply,hS g hg,smul_zero]⟩
  front := fun g => by simp only [LinearMap.smul_apply,M.front g]
  middle := fun g => by simp only [LinearMap.smul_apply,M.middle g]
  back := fun g => by simp only [LinearMap.smul_apply,M.back g]

abbrev V := Fin 5 → ℝ

abbrev Packet := Fin 5 → J

abbrev Group5 := Perm (Fin 5)

def Supports (f : V → ℝ) : Prop :=
  ∃ (M : Ensemble) (a : ℝ), ∀ X : Packet, ∃ p : J,
    (∀ᶠ t in scaleFilter, readJ t p =
      ∑ σ : Group5, f (fun i => readJ t (X (σ i)))) ∧
    tailJ p = a*(∑ i, tailJ (X i)) + M.E (full (X 0) (X 1) (X 2) (X 3) (X 4))

def span5 : Submodule ℝ (V → ℝ) :=
  ⟨⟨⟨{f | Supports f}, by
    rintro f g ⟨M,a,h⟩ ⟨N,b,k⟩
    refine ⟨M.plus N,a+b,fun X => ?_⟩
    obtain ⟨p,hp,ep⟩ := h X
    obtain ⟨q,hq,eq⟩ := k X
    refine ⟨p+q,?_,?_⟩
    · filter_upwards [hp,hq] with t u v
      simp only [map_add,u,v,Pi.add_apply,sum_add_distrib]
    · rw [map_add,ep,eq,Ensemble.plus,LinearMap.add_apply]
      ring⟩, ⟨blank,0,fun _ => ⟨0,by simp,by simp [blank]⟩⟩⟩, by
    rintro r f ⟨M,a,h⟩
    refine ⟨M.times r,r*a,fun X => ?_⟩
    obtain ⟨p,hp,e⟩ := h X
    refine ⟨r • p,?_,?_⟩
    · filter_upwards [hp] with t u
      simp only [map_smul,u,Pi.smul_apply,smul_eq_mul,mul_sum]
    · rw [map_smul,e,Ensemble.times,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
      ring⟩

theorem coord_sum (f : Fin 5 → ℝ) (c : Fin 5) :
    ∑ σ : Group5, f (σ c) = 24 * ∑ i, f i := by
  have e (i : Fin 5) : ∑ σ : Group5, f (σ c) = ∑ σ : Group5, f (σ i) := by
    refine Fintype.sum_equiv (Equiv.mulRight (swap i c)) _ _ ?_
    intro σ
    simp
  have h : (∑ _ : Fin 5, (∑ σ : Group5, f (σ c))) =
      ∑ σ : Group5, (∑ i, f (σ i)) := by
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun σ : Group5 => fun i => f (σ i))]
    exact sum_congr rfl fun i _ => e i
  simp only [sum_const,card_univ, Fintype.card_fin,nsmul_eq_mul,Group5,
    Fintype.card_perm,Equiv.sum_comp] at h
  norm_num [Nat.factorial] at h
  linarith

theorem coordinate (c : Fin 5) : (fun x : V => x c) ∈ span5 := by
  change Supports (fun x : V => x c)
  refine ⟨blank,24,fun X => ⟨∑ σ : Group5, X (σ c),?_,?_⟩⟩
  · exact Eventually.of_forall fun t => map_sum (readJ t) _ _
  · rw [map_sum,coord_sum (fun i => tailJ (X i)) c]
    simp [blank]

def Maximal5 (f : V → ℝ) := ∀ x, ∃ i, (∀ j, x j ≤ x i) ∧ f x = x i

theorem peak_correct {f : V → ℝ} (h : Maximal5 f) (x : V) (σ : Group5) :
    f (fun i => x (σ i)) = peak (x 0) (x 1) (x 2) (x 3) (x 4) := by
  obtain ⟨i,hv,e⟩ := h (fun i => x (σ i))
  have b (j : Fin 5) : x j ≤ x (σ i) := by simpa using hv (σ.symm j)
  rw [e]
  apply le_antisymm
  · generalize σ i = m
    unfold peak
    fin_cases m <;> simp
  · simp only [peak,max_le_iff,b,and_self]

theorem no_peak {f : V → ℝ} (h : Maximal5 f) (hf : f ∈ span5) : False := by
  have h' : Supports f := hf
  obtain ⟨M,a,t⟩ := h'
  have sat (X : Packet) (p : J)
      (hp : ∀ᶠ r in scaleFilter, peak (readJ r (X 0)) (readJ r (X 1)) (readJ r (X 2))
         (readJ r (X 3)) (readJ r (X 4)) = readJ r p) :
      120*tailJ p = a*(∑ i, tailJ (X i)) + M.E (full (X 0) (X 1) (X 2) (X 3) (X 4)) := by
    obtain ⟨q,hq,e⟩ := t X
    have v : q = (120:ℝ) • p := by
      apply read_eq
      filter_upwards [hq,hp] with r h₁ h₂
      rw [h₁,map_smul,smul_eq_mul,← h₂]
      simp only [peak_correct h (fun i => readJ r (X i)),sum_const,card_univ,Group5,
        Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      norm_num [Nat.factorial]
    rwa [v,map_smul,smul_eq_mul] at e
  have ea : a = 24 := by
    have e := sat (fun _ => endPt 1) (endPt 1) (by simp [peak])
    have ef : full (endPt 1) (endPt 1) (endPt 1) (endPt 1) (endPt 1) = 0 := by
      funext x y z d
      simp [full,probe,gate,arm]
    rw [ef,map_zero] at e
    norm_num [tailJ,endPt] at e
    linarith
  apply ensemble_impossible (M.times (1/120))
  intro i j k b c p ep
  have w := sat ![i,j,k,b,c] p ep
  rw [Fin.sum_univ_five,ea] at w
  change 120*tailJ p = 24*(tailJ i + tailJ j + tailJ k + tailJ b + tailJ c) +
    M.E (full i j k b c) at w
  rw [Ensemble.times,LinearMap.smul_apply,smul_eq_mul]
  linear_combination -w/120

end

end StarSwitch

namespace StarSwitch

open Filter Finset Equiv

noncomputable section

abbrev Labels := Fin 5 → Leaf

def moveLabel (l : Labels) (σ : Group5) : Labels := fun i => l (σ.symm i)

def four (l : Labels) : Sample := (l 0,l 1,l 2,l 3)

def fiber (c : Fin 5) (g : Labels → ℝ) (l : Labels) :=
  ∑ σ : Group5, if σ c = 4 then g (moveLabel l σ) else 0

theorem fiber_perm (c : Fin 5) (l : Labels) (g : Labels → ℝ) (π : Group5) (h : π 4 = 4) :
    fiber c (fun t => g (fun i => t (π i))) l = fiber c g l := by
  refine Fintype.sum_equiv (Equiv.mulLeft π.symm) _ _ ?_
  intro σ
  change (if σ c = 4 then g (fun i => l (σ.symm (π i))) else 0) =
    if π.symm (σ c) = 4 then g (fun i => l (σ.symm (π i))) else 0
  simp only [Equiv.symm_apply_eq,h]

def rowE (c : Fin 5) (l : Labels) : Kern →ₗ[ℝ] ℝ where
  toFun g := fiber c (fun t => sample (four t) g) l
  map_add' := by
    intro f g
    unfold fiber
    rw [←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp [sample]
  map_smul' := by
    intro r f
    simp only [fiber,smul_eq_mul,RingHom.id_apply,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp [sample]

def rowM (c : Fin 5) (l : Labels) : Ensemble where
  E := rowE c l
  finite := by
    classical
    refine ⟨univ.image (fun σ : Group5 => four (moveLabel l σ)),fun g hg => ?_⟩
    change (∑ σ : Group5, if σ c=4 then sample (four (moveLabel l σ)) g else 0) = 0
    exact sum_eq_zero fun σ _ => by
      split
      · exact hg _ (mem_image_of_mem _ (mem_univ σ))
      · rfl
  front := fun g => fiber_perm c l (fun t => sample (four t) g) (swap 0 1) (by decide)
  middle := fun g => fiber_perm c l (fun t => sample (four t) g) (swap 1 2) (by decide)
  back := fun g => fiber_perm c l (fun t => sample (four t) g) (swap 2 3) (by decide)

def liftJ (c : Fin 5) (l : Labels) (X : Packet) :=
  positive (∑ i, arm (l i) (X i-X c))

def star5 (c : Fin 5) (l : Labels) (u : V) :=
  max 0 (∑ i, arc (l i) (u i-u c))

theorem row_probe (c : Fin 5) (l : Labels) (X : Packet) :
    (rowM c l).E (probe (X 0) (X 1) (X 2) (X 3) (X 4)) =
    ∑ σ : Group5, if σ c = 4 then tailJ (liftJ c l (X ∘ σ)) else 0 := by
  unfold rowM rowE fiber
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  refine sum_congr rfl fun σ _ => ?_
  split
  · rename_i h
    have w : (∑ i, arm (l i) (X (σ i)-X (σ c))) =
        ∑ i, arm (moveLabel l σ i) (X i-X 4) :=
      Fintype.sum_equiv σ _ _ (by intro i;simp [moveLabel,h])
    simp only [liftJ,Function.comp_apply,w]
    simp only [Fin.sum_univ_five,sub_self,sample,four,probe,gate,
      arm,smul_zero,positive_zero,add_zero]
  · rfl

theorem row_shift (c : Fin 5) (l : Labels) (X : Packet) (π : Group5) :
    (rowM c l).E (probe (X (π 0)) (X (π 1)) (X (π 2)) (X (π 3)) (X (π 4))) =
    ∑ σ : Group5, if σ c = π 4 then tailJ (liftJ c l (X ∘ σ)) else 0 := by
  refine (row_probe c l (X ∘ π)).trans (Fintype.sum_equiv (Equiv.mulLeft π) _ _ ?_)
  intro σ
  change (if σ c = 4 then tailJ (liftJ c l ((X ∘ π) ∘ σ)) else 0) =
    if π (σ c) = π 4 then tailJ (liftJ c l ((X ∘ π) ∘ σ)) else 0
  simp only [π.injective.eq_iff]

theorem row_tot (c : Fin 5) (l : Labels) (X : Packet) :
    (rowM c l).E (full (X 0) (X 1) (X 2) (X 3) (X 4)) =
    ∑ σ : Group5, tailJ (liftJ c l (X ∘ σ)) := by
  let f (i : Fin 5) := ∑ σ : Group5, if σ c = i then tailJ (liftJ c l (X ∘ σ)) else 0
  have a : (rowM c l).E (probe (X 0) (X 1) (X 2) (X 4) (X 3)) = f 3 :=
    row_shift c l X (swap 3 4)
  have b : (rowM c l).E (probe (X 0) (X 1) (X 3) (X 4) (X 2)) = f 2 :=
    row_shift c l X ((swap 2 3).trans (swap 2 4))
  have d : (rowM c l).E (probe (X 0) (X 2) (X 3) (X 4) (X 1)) = f 1 :=
    row_shift c l X ((swap 1 2).trans ((swap 1 3).trans (swap 1 4)))
  have e : (rowM c l).E (probe (X 1) (X 2) (X 3) (X 4) (X 0)) = f 0 :=
    row_shift c l X ((swap 0 1).trans ((swap 0 2).trans ((swap 0 3).trans (swap 0 4))))
  have h : ∑ i, f i = ∑ σ : Group5, tailJ (liftJ c l (X ∘ σ)) := by
    unfold f
    rw [sum_comm]
    simp
  have f4 : (rowM c l).E (probe (X 0) (X 1) (X 2) (X 3) (X 4)) = f 4 := row_probe c l X
  simp only [full,map_add,f4,a,b,d,e,← h,Fin.sum_univ_five]
  ring

theorem row_span (c : Fin 5) (l : Labels) : star5 c l ∈ span5 := by
  change Supports (star5 c l)
  refine ⟨rowM c l,0,fun X => ⟨∑ σ : Group5, liftJ c l (X ∘ σ),?_,?_⟩⟩
  · have e (σ : Group5) : ∀ᶠ t in scaleFilter, readJ t (liftJ c l (X ∘ σ)) =
        star5 c l (fun i => readJ t (X (σ i))) := by
      filter_upwards [read_positive (∑ i, arm (l i) (X (σ i)-X (σ c))),
        eventually_all.mpr (fun i => read_arm (l i) (X (σ i)-X (σ c)))] with t h u
      simp only [liftJ,Function.comp_apply,h,map_sum,u,map_sub,star5]
    filter_upwards [eventually_all.mpr e] with t ht
    rw [map_sum]
    exact sum_congr rfl fun i _ => ht i
  · rw [map_sum,zero_mul,zero_add,row_tot]

end

end StarSwitch

namespace StarSwitch

open Finset

noncomputable section

def joined (c : Fin 5) (a b : V) (S : Finset (Fin 5)) (l : Labels) (x : V) :=
  max 0 (∑ i, if i ∈ S then a i * max 0 (x i-x c) + b i * max 0 (x c-x i)
    else arc (l i) (x i-x c))

theorem joined_step {i : Fin 5} (c : Fin 5) (a b : V) {S : Finset (Fin 5)} (hi : i ∉ S)
    (l : Labels) :
    joined c a b (insert i S) l =
    joined c a b S (Function.update l i ⟨true,a i⟩) +
    joined c a b S (Function.update l i ⟨false,-b i⟩) -
    joined c a b S (Function.update l i ⟨true,0⟩) := by
  funext x
  let m := ∑ j ∈ (univ.erase i), if j ∈ S then
    a j * max 0 (x j-x c) + b j * max 0 (x c-x j) else arc (l j) (x j-x c)
  have h (w : Leaf) : joined c a b S (Function.update l i w) x =
      max 0 (arc w (x i-x c)+m) := by
    unfold joined
    rw [← add_sum_erase _ _ (mem_univ i),ite_eq_right hi,Function.update_self]
    congr 2
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  have h' : joined c a b (insert i S) l x =
      max 0 (a i * max 0 (x i-x c) + b i * max 0 (x c-x i)+m) := by
    unfold joined
    rw [← add_sum_erase _ _ (mem_univ i),ite_eq_left (mem_insert_self ..)]
    congr 2
    exact sum_congr rfl fun j hj => by simp only [mem_insert,(mem_erase.mp hj).1,false_or]
  simp only [Pi.sub_apply,Pi.add_apply,h,h',arc,Leaf.w,Leaf.s,sgn,
    Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul,neg_neg,zero_mul,zero_add,neg_sub]
  rcases le_total (x i) (x c) with e|e
  · rw [max_eq_left (sub_nonpos.mpr e)]
    simp
  · rw [max_eq_left (sub_nonpos.mpr e)]
    simp

theorem joined_span (c : Fin 5) (a b : V) (S : Finset (Fin 5)) (l : Labels) :
    joined c a b S l ∈ span5 := by
  induction S using Finset.induction_on generalizing l with
  | empty =>
    rw [show joined c a b ∅ l = star5 c l by funext x;simp [joined,star5]]
    exact row_span c l
  | @insert i U h ih =>
    rw [joined_step c a b h l]
    exact span5.sub_mem (span5.add_mem (ih _) (ih _)) (ih _)

theorem general_star (c : Fin 5) (a b : V) :
    (fun x : V => max 0 (∑ i, (a i * max 0 (x i-x c) + b i * max 0 (x c-x i)))) ∈ span5 := by
  have h := joined_span c a b univ (fun _ => ⟨true,0⟩)
  unfold joined at h
  simpa only [mem_univ,ite_true] using h

def dip (i j : Fin 5) (x : V) := max 0 (x i-x j)

def diff (i j : Fin 5) (x : V) := x i - x j

def rectify (g : V → ℝ) (x : V) := max 0 (g x)

def cone (c : Fin 5) : Submodule ℝ (V → ℝ) :=
  ⟨⟨⟨{g | ∃ a b : V, ∀ x, g x =
    ∑ i, (a i*dip i c x + b i*dip c i x)}, by
    rintro f g ⟨a,b,h⟩ ⟨d,e,k⟩
    refine ⟨a+d,b+e,fun x => ?_⟩
    simp only [Pi.add_apply,h,k,←sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)⟩, ⟨0,0,fun x => by simp⟩⟩, by
    rintro r f ⟨a,b,h⟩
    refine ⟨r • a,r • b,fun x => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,h,mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)⟩

theorem left_dip (c i : Fin 5) : dip i c ∈ cone c := by
  exact ⟨(fun j => if j=i then 1 else 0),0,fun x => by simp [ite_mul]⟩

theorem right_dip (c i : Fin 5) : dip c i ∈ cone c := by
  exact ⟨0,(fun j => if j=i then 1 else 0),fun x => by simp [ite_mul]⟩

theorem dip_diff (i j : Fin 5) : dip i j - dip j i = diff i j := by
  funext x
  simp only [Pi.sub_apply,dip,diff]
  grind

theorem diff_in (c i j : Fin 5) : diff i j ∈ cone c := by
  rw [show diff i j = diff i c - diff j c by funext x;simp [diff]]
  rw [← dip_diff,← dip_diff]
  exact (cone c).sub_mem ((cone c).sub_mem (left_dip c i) (right_dip c i))
    ((cone c).sub_mem (left_dip c j) (right_dip c j))

theorem rect_in {g : V → ℝ} {c : Fin 5} (h : g ∈ cone c) : rectify g ∈ span5 := by
  obtain ⟨a,b,e⟩ := h
  unfold rectify
  simp_rw [e]
  exact general_star c a b

theorem dip_in (i j : Fin 5) : dip i j ∈ span5 := rect_in (diff_in i i j)

theorem min_in (i j : Fin 5) : (fun x : V => min (x i) (x j)) ∈ span5 := by
  rw [show (fun x : V => min (x i) (x j)) = (fun x : V => x i) - dip i j by
    funext x;simp only [Pi.sub_apply,dip];grind]
  exact span5.sub_mem (coordinate i) (dip_in i j)

def triple (i j k : Fin 5) : Submodule ℝ (V → ℝ) :=
  ⟨⟨⟨{g | ∃ (h : V → ℝ) (a b d : ℝ), (∀ c, h ∈ cone c) ∧
     g = h + a • dip i j + b • dip j k + d • dip k i}, by
    rintro _ _ ⟨f,a,b,d,h,rfl⟩ ⟨g,p,q,r,t,rfl⟩
    exact ⟨f+g,a+p,b+q,d+r,fun c => (cone c).add_mem (h c) (t c),by
      simp only [add_smul];abel⟩⟩, ⟨0,0,0,0,fun _ => Submodule.zero_mem _,by simp⟩⟩, by
    rintro s _ ⟨f,a,b,d,h,rfl⟩
    exact ⟨s • f,s*a,s*b,s*d,fun c => (cone c).smul_mem s (h c),by
      simp only [smul_add,smul_smul]⟩⟩

theorem triple_linear (i j k p q : Fin 5) : diff p q ∈ triple i j k :=
  ⟨diff p q,0,0,0,fun c => diff_in c _ _,by simp⟩

theorem triple_dip (i j k p q : Fin 5)
    (hp : p=i ∨ p=j ∨ p=k) (hq : q=i ∨ q=j ∨ q=k) :
    dip p q ∈ triple i j k := by
  have h₁ : dip i j ∈ triple i j k :=
    ⟨0,1,0,0,fun _ => Submodule.zero_mem _,by simp⟩
  have h₂ : dip j k ∈ triple i j k :=
    ⟨0,0,1,0,fun _ => Submodule.zero_mem _,by simp⟩
  have h₃ : dip k i ∈ triple i j k :=
    ⟨0,0,0,1,fun _ => Submodule.zero_mem _,by simp⟩
  have rev (u v : Fin 5) (h : dip u v ∈ triple i j k) : dip v u ∈ triple i j k := by
    have e := (triple i j k).sub_mem h (triple_linear i j k u v)
    rwa [←dip_diff,sub_sub_cancel] at e
  have diag (u : Fin 5) : dip u u ∈ triple i j k := by
    rw [show dip u u = 0 by funext x;simp [dip]]
    exact Submodule.zero_mem _
  rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> first
    | exact diag _
    | assumption
    | exact rev _ _ h₁
    | exact rev _ _ h₂
    | exact rev _ _ h₃

theorem break_cycle (g A B C : V → ℝ) (h : ∀ x, A x=0 ∨ B x=0 ∨ C x=0) :
    rectify (g+A+B+C) = rectify (g+A+B) + rectify (g+A+C) + rectify (g+B+C) -
    (rectify (g+A) + rectify (g+B) + rectify (g+C)) + rectify g := by
  funext x
  simp only [rectify,Pi.sub_apply,Pi.add_apply]
  rcases h x with e|e|e <;> simp only [e,add_zero] <;> ring

theorem triple_in {g : V → ℝ} {i j k : Fin 5} (h : g ∈ triple i j k) : rectify g ∈ span5 := by
  obtain ⟨f,a,b,d,t,rfl⟩ := h
  have u (x : V) : (a • dip i j) x = 0 ∨ (b • dip j k) x = 0 ∨ (d • dip k i) x = 0 := by
    have e : x i ≤ x j ∨ x j ≤ x k ∨ x k ≤ x i := by grind
    simp only [Pi.smul_apply,smul_eq_mul,dip]
    rcases e with e|e|e
    · exact Or.inl (by rw [max_eq_left (sub_nonpos.mpr e),mul_zero])
    · exact Or.inr (Or.inl (by rw [max_eq_left (sub_nonpos.mpr e),mul_zero]))
    · exact Or.inr (Or.inr (by rw [max_eq_left (sub_nonpos.mpr e),mul_zero]))
  rw [break_cycle _ _ _ _ u]
  have a₁ := (cone i).add_mem (t i) ((cone i).smul_mem a (right_dip i j))
  have a₂ := (cone j).add_mem (t j) ((cone j).smul_mem a (left_dip j i))
  have b₁ := (cone k).add_mem (t k) ((cone k).smul_mem b (left_dip k j))
  have d₁ := (cone i).smul_mem d (left_dip i k)
  exact span5.add_mem (span5.sub_mem (span5.add_mem (span5.add_mem
    (rect_in ((cone j).add_mem a₂ ((cone j).smul_mem b (right_dip j k))))
    (rect_in ((cone i).add_mem a₁ d₁)))
    (rect_in ((cone k).add_mem b₁ ((cone k).smul_mem d (right_dip k i)))))
    (span5.add_mem (span5.add_mem (rect_in a₁) (rect_in b₁))
      (rect_in ((cone i).add_mem (t i) d₁)))) (rect_in (t i))

end

end StarSwitch

namespace StarSwitch

open Finset StarBound

noncomputable section

variable {ι κ : Type} {T R : Finset ι} {g : Row ι}

def DoubleEdge (g : Row ι) (T : Finset ι) :=
  ∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, ∃ l ∈ T,
    g.b i j ≠ 0 ∧ g.b k l ≠ 0 ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l

theorem DoubleEdge.mono (h : DoubleEdge g T) (sub : T ⊆ R) : DoubleEdge g R := by
  obtain ⟨i,hi,j,hj,k,hk,l,hl,t⟩ := h
  exact ⟨i,sub hi,j,sub hj,k,sub hk,l,sub hl,t⟩

theorem shape (h : ¬DoubleEdge g T) (ht : T.Nonempty) :
    (∃ i ∈ T, ∀ a ∈ T, ∀ b ∈ T, g.b a b ≠ 0 → a=i ∨ b=i) ∨
    (∃ i j k : ι, ∀ a ∈ T, ∀ b ∈ T, g.b a b ≠ 0 →
      (a=i ∨ a=j ∨ a=k) ∧ (b=i ∨ b=j ∨ b=k)) := by
  have hit {i j a b : ι} (hi : i ∈ T) (hj : j ∈ T) (ha : a ∈ T) (hb : b ∈ T)
      (hij : g.b i j ≠ 0) (hab : g.b a b ≠ 0) :
      i=a ∨ i=b ∨ j=a ∨ j=b := by
    by_contra! h'
    exact h ⟨i,hi,j,hj,a,ha,b,hb,hij,hab,h'⟩
  by_cases hc : ∃ i ∈ T, ∀ a ∈ T, ∀ b ∈ T, g.b a b ≠ 0 → a=i ∨ b=i
  · exact Or.inl hc
  right
  push Not at hc
  obtain ⟨t,ht⟩ := ht
  obtain ⟨i,hi,j,hj,eij,_,_⟩ := hc t ht
  have ij : i ≠ j := by rintro rfl;exact eij (g.diag _)
  have avoid {u v : ι} (hu : u ∈ T) (hv : v ∈ T) (e : g.b u v ≠ 0) :
      ∃ k ∈ T, k ≠ u ∧ k ≠ v ∧ g.b v k ≠ 0 := by
    obtain ⟨a,ha,b,hb,hab,ea,eb⟩ := hc u hu
    have ab : a ≠ b := by rintro rfl;exact hab (g.diag _)
    rcases hit hu hv ha hb e hab with hu'|hu'|rfl|rfl
    · exact (ea hu'.symm).elim
    · exact (eb hu'.symm).elim
    · exact ⟨b,hb,eb,ab.symm,hab⟩
    · exact ⟨a,ha,ea,ab,by rwa [g.symm]⟩
  obtain ⟨k,hk,ki,kj,ejk⟩ := avoid hi hj eij
  obtain ⟨l,hl,lj,li,eil⟩ := avoid hj hi (by rwa [g.symm])
  have kl := hit hj hk hi hl ejk eil
  have : k=l := by grind
  subst l
  refine ⟨i,j,k,fun a ha b hb e => ?_⟩
  have p := hit hi hj ha hb eij e
  have q := hit hj hk ha hb ejk e
  have r := hit hi hk ha hb eil e
  grind

theorem sum_in {α : Type} (M : Submodule ℝ (V → ℝ)) (S : Finset α)
    (f : α → V → ℝ) (hf : ∀ i ∈ S, f i ∈ M) :
    (fun x => ∑ i ∈ S, f i x) ∈ M := by
  simpa only [show (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, f i by funext x;rw [Finset.sum_apply]]
    using M.sum_mem hf

theorem raw (m : ι → Fin 5) (T : Finset ι) (g : Row ι) :
    (fun x : V => g.val T (fun i => x (m i))) ∈ span5 := by
  unfold Row.val
  refine sum_in _ _ _ fun i _ => span5.add_mem
    (span5.smul_mem (g.a i) (coordinate (m i))) ?_
  exact sum_in _ _ _ fun j _ => span5.smul_mem (g.b i j) (min_in (m i) (m j))

theorem balanced (m : ι → Fin 5) (hm : g.mass T = 0)
    (M : Submodule ℝ (V → ℝ))
    (hd : ∀ i j, diff i j ∈ M)
    (he : ∀ i ∈ T, ∀ j ∈ T, g.b i j ≠ 0 → dip (m i) (m j) ∈ M) :
    (fun x : V => g.val T (fun i => x (m i))) ∈ M := by
  have e : (fun x : V => g.val T (fun i => x (m i))) =
      (fun x => g.val T (fun i => x (m i) - x 0)) := by
    funext x
    simp only [sub_eq_add_neg,g.val_shift T (fun i => x (m i)),hm,mul_zero,add_zero]
  rw [e]
  unfold Row.val
  refine sum_in _ _ _ fun i hi => M.add_mem (M.smul_mem (g.a i) (hd (m i) 0)) ?_
  refine sum_in _ _ _ fun j hj => ?_
  by_cases b : g.b i j=0
  · simp only [b,zero_mul]
    exact M.zero_mem
  have t := M.smul_mem (g.b i j) (M.sub_mem (hd (m i) 0) (he i hi j hj b))
  convert t using 1
  funext x
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,diff,dip,min_sub_sub_right]
  congr 1
  grind

theorem cheap (m : ι → Fin 5) (hm : g.mass T = 0) (ht : T.Nonempty)
    (h : ¬DoubleEdge g T) :
    (fun x : V => max 0 (g.val T (fun i => x (m i)))) ∈ span5 := by
  rcases shape h ht with ⟨c,_,e⟩|⟨i,j,k,e⟩
  · apply rect_in (c:=m c)
    refine balanced m hm _ (diff_in _) fun i hi j hj hn => ?_
    rcases e i hi j hj hn with rfl|rfl
    · exact right_dip _ _
    · exact left_dip _ _
  · apply triple_in (i:=m i) (j:=m j) (k:=m k)
    refine balanced m hm _ (triple_linear _ _ _) fun a ha b hb hn => ?_
    obtain ⟨p,q⟩ := e a ha b hb hn
    apply triple_dip <;> grind

variable [Fintype κ] {p : κ → Row ι} {v : κ → ℝ} {K : Finset κ}

theorem double_required (rep : Reps p v T K) (hn : #T = 5) :
    ∃ k ∈ K, DoubleEdge (p k) T := by
  classical
  have ht := card_pos.mp (by omega : 0 < #T)
  let e : T ≃ Fin 5 := Fintype.equivFinOfCardEq (by simpa using hn)
  let m := fun i : ι => if h : i ∈ T then e ⟨i,h⟩ else 0
  by_contra! cheapRows
  obtain ⟨hm,a,ha⟩ := rep
  let f := fun x : V => Mix p a v T K (fun i => x (m i))
  have hf : Maximal5 f := by
    intro x
    obtain ⟨i,hi,t,eq⟩ := ha (fun i => x (m i))
    refine ⟨m i,fun j => ?_,eq⟩
    obtain ⟨⟨k,hk⟩,rfl⟩ := e.surjective j
    exact (congrArg x (show e ⟨k,hk⟩ = m k by simp [m,hk])).le.trans (t k hk)
  apply no_peak hf
  unfold f Mix
  refine span5.add_mem ?_ ?_
  · exact sum_in _ _ _ fun k _ => span5.smul_mem (a k) (raw m T (p k))
  · exact sum_in _ _ _ fun k hk =>
      span5.smul_mem (v k) (cheap m (hm k hk) ht (cheapRows k hk))

variable [DecidableEq ι]

theorem double_local (rep : Reps p v R K) (ht : T ⊆ R) (hn : #T = 5) :
    ∃ k ∈ K, (p k).mass T = 0 ∧ DoubleEdge (p k) T := by
  classical
  obtain ⟨k,hk,he⟩ := double_required
    (rep.restrict ht (card_pos.mp (by omega))) hn
  exact ⟨k,(keep_mem.mp hk).1,(keep_mem.mp hk).2,he⟩

end

end StarSwitch

namespace StarSwitch

open StarBound Finset

open scoped BigOperators

noncomputable section

variable {ι κ : Type} {r : ℕ} {w : κ → ℝ}

def coverMoment (p : κ → Row ι) (w : κ → ℝ) (r : ℕ) (S : Finset ι) (K : Finset κ) :=
  ∑ k ∈ K, w k * ((p k).rank S : ℝ)^r

theorem coverMoment_nonneg (p : κ → Row ι) (hw : ∀ k, 0 ≤ w k) (r : ℕ)
    (S : Finset ι) (K : Finset κ) : 0 ≤ coverMoment p w r S K :=
  sum_nonneg fun k _ => mul_nonneg (hw k) (by positivity)

variable {d : ℕ} [NeZero d]

theorem next_coverMoment (p : κ → Row ι) (hw : ∀ k, 0 ≤ w k)
    (r : ℕ) (S : Finset ι) (K : Finset κ) (ω : ι → Fin d) (β : ι → Bool) :
    coverMoment p w r (rest S ω) (nextRows p S K ω β) ≤
      ∑ k ∈ K, w k * ((p k).checkMid S ω β * ((p k).rank S : ℝ)^r) := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (next_subset p S K ω β)
    (fun k _ _ => mul_nonneg (hw k) ?_))
  · refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hw k)
    have he := (keep_mem.mp (keep_mem.mp hk).1).2
    rw [Row.checkMid,ite_eq_left he,one_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (p k).rank_mono (show rest S ω ⊆ S from filter_subset _ _)) _
  · unfold Row.checkMid
    split <;> positivity

variable [Fintype ι] [DecidableEq ι]

theorem moment_loss (g : Row ι) (S : Finset ι) (r : ℕ) :
    (𝔼 ω : ι → Fin d, 𝔼 β, g.checkMid S ω β * (g.rank S : ℝ)^r) ≤
      7/8 * (g.rank S : ℝ)^r + (2*(d:ℝ)^2)^r / 8 := by
  simp_rw [← expect_mul]
  by_cases hr : 2*d^2 ≤ g.rank S
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (g.mid_large S hr) (by positivity)) (by positivity)
  have h : (g.rank S:ℝ) ≤ 2 * (d:ℝ)^2 := by exact_mod_cast (le_of_not_ge hr)
  have e : (𝔼 ω : ι → Fin d, 𝔼 β, g.checkMid S ω β) ≤ 1 :=
    expect_le univ_nonempty fun ω _ =>
      expect_le univ_nonempty fun β _ => by unfold Row.checkMid; split <;> norm_num
  apply le_trans (mul_le_of_le_one_left (by positivity) e)
  linarith [pow_le_pow_left₀ (by positivity) h r]

theorem coverMoment_mean (p : κ → Row ι) (hw : ∀ k, 0 ≤ w k)
    (r : ℕ) (S : Finset ι) (K : Finset κ) :
    (𝔼 ω : ι → Fin d, 𝔼 β, coverMoment p w r (rest S ω) (nextRows p S K ω β)) ≤
      7/8 * coverMoment p w r S K + (2*(d:ℝ)^2)^r / 8 * (∑ k ∈ K, w k) := by
  have h := expect_le_expect (s:=univ) (fun ω _ =>
    expect_le_expect (s:=univ) (fun β _ => next_coverMoment p hw r S K (d:=d) ω β))
  simp_rw [expect_sum_comm,← mul_expect] at h
  refine le_trans h ?_
  unfold coverMoment
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ =>
    (mul_le_mul_of_nonneg_left (moment_loss (p k) S r) (hw k)).trans ?_
  exact le_of_eq (by ring)

theorem select_step (p : κ → Row ι) (hw : ∀ k, 0 ≤ w k)
    (r : ℕ) (S : Finset ι) (K : Finset κ) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (d : ℕ)
    [NeZero d] :
    ∃ (ω : ι → Fin d) (β : ι → Bool),
      a * (#S * (1 - 1 / (d:ℝ))) -
        b * (7/8 * coverMoment p w r S K + (2*(d:ℝ)^2)^r / 8 * (∑ k ∈ K, w k)) ≤
      a * #(rest S ω) - b * coverMoment p w r (rest S ω) (nextRows p S K ω β) := by
  have e : a * (#S * (1 - 1 / (d:ℝ))) -
        b * (7/8 * coverMoment p w r S K + (2*(d:ℝ)^2)^r / 8 * (∑ k ∈ K, w k)) ≤
      𝔼 ω : ι → Fin d, 𝔼 β, (a * #(rest S ω) - b * coverMoment p w r (rest S ω)
        (nextRows p S K ω β)) := by
    simp_rw [expect_sub_distrib,Fintype.expect_const,← mul_expect,rest_mean]
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (coverMoment_mean p hw r S K) hb)
  obtain ⟨ω,_,h⟩ := exists_le_of_le_expect univ_nonempty e
  obtain ⟨β,_,hh⟩ := exists_le_of_le_expect univ_nonempty h
  exact ⟨ω,β,hh⟩

end

end StarSwitch

namespace StarSwitch

noncomputable section

def rateBase (r : ℕ) : ℝ := 8 * (2*(r:ℝ)+1)

def decay (r : ℕ) : ℝ := 1 - 1 / rateBase r

def quota (r : ℕ) : ℝ := (2*(2*rateBase r+1)^2)^r * rateBase r / 8

theorem base_ge (r : ℕ) : 8 ≤ rateBase r := by
  unfold rateBase
  linarith [Nat.cast_nonneg (α:=ℝ) r]

theorem quota_pos (r : ℕ) : 0 < quota r := by
  have h : 0 < rateBase r := by linarith [base_ge r]
  unfold quota
  positivity

theorem decay_bounds (r : ℕ) : 0 < decay r ∧ decay r < 1 := by
  have h : 0 < rateBase r := by linarith [base_ge r]
  unfold decay
  exact ⟨sub_pos.mpr ((div_lt_one h).mpr (by linarith [base_ge r])),sub_lt_self _ (by positivity)⟩

theorem decay_power (r : ℕ) : 7/8 ≤ decay r^(2*r+1) := by
  have h : 0 < rateBase r := by linarith [base_ge r]
  have hl : -2 ≤ -(1/rateBase r) := by
    linarith [(div_lt_one h).mpr (show 1 < rateBase r by linarith [base_ge r])]
  unfold decay
  rw [sub_eq_add_neg]
  apply le_trans _ (one_add_mul_le_pow hl _)
  push_cast
  field_simp
  unfold rateBase
  linarith

theorem colors (B t : ℝ) (hB : 8 ≤ B) (ht : 0 < t) (hu : t ≤ 1) :
    ∃ d : ℕ, 0 < d ∧ 2*B ≤ (d:ℝ)*t ∧ (d:ℝ)*t ≤ 2*B + 1 := by
  let d := ⌈2*B/t⌉₊
  have hp : 0 < B := by linarith
  have hd : 0 < d := Nat.ceil_pos.mpr (by positivity)
  refine ⟨d,hd,(div_le_iff₀ ht).mp (Nat.le_ceil _),?_⟩
  have e := mul_lt_mul_of_pos_right
    (Nat.ceil_lt_add_one (show 0 ≤ 2*B/t by positivity)) ht
  rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul] at e
  change (d:ℝ)*t < 2*B + t at e
  linarith

def retain (r j : ℕ) : ℝ := (1+decay r^j)/2

theorem one_round (r j : ℕ) :
    ∃ d : ℕ, 0 < d ∧ retain r (j+1) ≤ retain r j * (1-1/(d:ℝ)) ∧
      ((7:ℝ)/8)^j * ((2*(d:ℝ)^2)^r / 8) ≤ (decay r^j - decay r^(j+1)) * quota r := by
  have h := base_ge r
  have b : 0 < rateBase r := by linarith
  obtain ⟨hp,hl⟩ := decay_bounds r
  have ht : 0 < decay r^j := by positivity
  have hu := pow_le_one₀ hp.le hl.le (n:=j)
  obtain ⟨d,hd,lo,hi⟩ := colors (rateBase r) (decay r^j) h ht hu
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨d,hd,?_,?_⟩
  · have hs : 1/(d:ℝ) ≤ decay r^j / (2*rateBase r) := by
      rw [div_le_div_iff₀ hd' (by positivity)]
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left hs _)
      (show 0 ≤ retain r j by unfold retain;positivity))
    unfold retain
    rw [pow_succ (decay r) j,show decay r^j*decay r = decay r^j * (1-1/rateBase r) from rfl]
    field_simp
    nlinarith
  rw [← mul_div_assoc]
  calc
    _ ≤ (decay r^(2*r+1))^j * (2*(d:ℝ)^2)^r / 8 := by
      gcongr
      exact decay_power r
    _ = decay r^j * (2*((d:ℝ)*decay r^j)^2)^r / 8 := by
      rw [← pow_mul,Nat.mul_comm _ j,pow_mul,pow_add,pow_one,pow_mul]
      simp only [mul_pow]
      ring
    _ ≤ decay r^j * (2*(2*rateBase r+1)^2)^r / 8 := by gcongr
    _ = _ := by
      rw [pow_succ (decay r) j,show decay r^j*decay r = decay r^j * (1-1/rateBase r) from rfl]
      unfold quota
      field_simp
      ring

end

end StarSwitch

namespace StarSwitch

open StarBound Finset

noncomputable section

def guarantee (r j : ℕ) (a N E Q : ℝ) : ℝ :=
  retain r j * N - a * ((7/8)^j * E + (1 - decay r^j) * quota r * Q)

theorem guarantee_step {r j d : ℕ} {a N E W Q M F : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ N)
    (hw : 0 ≤ W) (hq : W ≤ Q)
    (h₁ : retain r (j+1) ≤ retain r j * (1-1/(d:ℝ)))
    (h₂ : ((7:ℝ)/8)^j * ((2*(d:ℝ)^2)^r / 8) ≤ (decay r^j - decay r^(j+1)) * quota r)
    (he : retain r j * (N * (1 - 1 / (d:ℝ))) -
        a * ((7:ℝ)/8)^j * (7/8 * E + ((2*(d:ℝ)^2)^r / 8) * W) ≤
      retain r j * M - a * ((7:ℝ)/8)^j * F) :
    guarantee r (j+1) a N E Q ≤ guarantee r j a M F Q := by
  have e₁ := mul_le_mul_of_nonneg_right h₁ hn
  have e₂ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hq
      (show 0 ≤ ((7:ℝ)/8)^j * ((2*(d:ℝ)^2)^r / 8) by positivity)).trans
    (mul_le_mul_of_nonneg_right h₂ (hw.trans hq))) ha
  unfold guarantee
  rw [pow_succ (7/8:ℝ) j]
  linear_combination e₁ + e₂ + he

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {p : κ → Row ι} {w v : κ → ℝ} {K : Finset κ} {S : Finset ι}

theorem descent (r j : ℕ) {a Q : ℝ} (ha : 0 ≤ a) (hw : ∀ k, 0 ≤ w k)
    (hq : (∑ k ∈ K, w k) ≤ Q) (rep : S.Nonempty → Reps p v S K) :
    ∃ T ⊆ S, ∃ L ⊆ K, (T.Nonempty → Reps p v T L) ∧
      guarantee r j a #S (coverMoment p w r S K) Q ≤
        (#T:ℝ) - a * coverMoment p w r T L := by
  induction j generalizing S K with
  | zero =>
    refine ⟨S,Subset.rfl,K,Subset.rfl,rep,?_⟩
    simp [guarantee,retain]
  | succ j ih =>
    obtain ⟨d,hd,h₁,h₂⟩ := one_round r j
    have : NeZero d := ⟨hd.ne'⟩
    obtain ⟨ω,β,h⟩ := select_step p hw r S K (retain r j)
      (show 0 ≤ a * ((7:ℝ)/8)^j by positivity) d
    have hs : rest S ω ⊆ S := filter_subset _ _
    have hk := next_subset p S K ω β
    have hm := rest_mid S ω β
    have hr : (rest S ω).Nonempty → Reps p v (rest S ω) (nextRows p S K ω β) :=
      fun hp => ((rep (hp.mono hs)).restrict (filter_subset _ _) (hp.mono hm)).restrict hm hp
    have hq' := (sum_le_sum_of_subset_of_nonneg hk (fun k _ _ => hw k)).trans hq
    obtain ⟨T,ht,L,hl,htl,he⟩ := ih hq' hr
    exact ⟨T,ht.trans hs,L,hl.trans hk,htl,
      (guarantee_step ha (by positivity) (sum_nonneg (fun k _ => hw k)) hq h₁ h₂ h).trans he⟩

theorem large_round (r : ℕ) {N E W : ℝ} (hn : 0 < N) (hw : 0 < W) (he : 0 ≤ E) :
    ∃ a : ℝ, 0 < a ∧ a * (6 * quota r * W) = 3 * N / 4 ∧
      ∃ j, N/4 ≤ guarantee r j a N E W := by
  have hq := quota_pos r
  let a := N / (8 * quota r * W)
  have ha : 0 < a := by unfold a; positivity
  have eq : a * (6 * quota r * W) = 3 * N / 4 := by unfold a; field_simp; norm_num
  refine ⟨a,ha,eq,?_⟩
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one
    (show 0 < quota r * W / (E + 1) by positivity) (show (7:ℝ)/8 < 1 by norm_num)
  have hx := (lt_div_iff₀ (by positivity : 0 < E + 1)).mp hj
  have hp := (decay_bounds r).1
  have h : ((7:ℝ)/8)^j * E + (1 - decay r^j)*quota r*W ≤ 2*quota r*W := by
    linarith [show 0 < ((7:ℝ)/8)^j by positivity,
      show 0 < decay r^j * quota r * W by positivity]
  refine ⟨j,?_⟩
  unfold guarantee retain
  linarith [mul_le_mul_of_nonneg_left h ha.le,show 0 < decay r^j * N by positivity]

theorem thin (r : ℕ) (hw : ∀ k, 0 ≤ w k) (hs : S.Nonempty) (rep : Reps p v S K) :
    ∃ T ⊆ S, ∃ L ⊆ K, Reps p v T L ∧ #S ≤ 4 * #T ∧
      coverMoment p w r T L ≤ 8 * quota r * (∑ k ∈ K, w k) := by
  have hn : (0:ℝ) < #S := by exact_mod_cast card_pos.mpr hs
  rcases (sum_nonneg (s:=K) (fun k _ => hw k)).eq_or_lt with hz|hp
  · refine ⟨S,Subset.rfl,K,Subset.rfl,rep,by omega,?_⟩
    have h := (sum_eq_zero_iff_of_nonneg (s:=K) (fun k _ => hw k)).mp hz.symm
    rw [← hz,mul_zero,coverMoment,sum_eq_zero (fun k hk => by rw [h k hk,zero_mul])]
  obtain ⟨a,ha,eq,j,hj⟩ := large_round r hn hp (coverMoment_nonneg p hw r S K)
  obtain ⟨T,ht,L,hl,hr,he⟩ := descent r j ha.le hw le_rfl (fun _ => rep)
  have h := hj.trans he
  have hsize : #S ≤ 4 * #T := by
    have et := mul_nonneg ha.le (coverMoment_nonneg p hw r T L)
    exact_mod_cast (show (#S:ℝ) ≤ 4 * #T by linarith)
  have ht' : T.Nonempty := card_pos.mp (by have := card_pos.mpr hs;omega)
  refine ⟨T,ht,L,hl,hr ht',hsize,le_of_mul_le_mul_left ?_ ha⟩
  have e : (#T:ℝ) ≤ #S := by exact_mod_cast card_le_card ht
  linarith [show 0 < a * quota r * (∑ k ∈ K, w k) by have := quota_pos r; positivity]

end

end StarSwitch

namespace StarSwitch

open StarBound Finset

noncomputable section

variable {m n r : ℕ}

theorem choose_ratio (hr : r ≤ m) (hm : m ≤ n) :
    n^r * m.choose r ≤ m^r * n.choose r := by
  have h : n^r * m.descFactorial r ≤ m^r * n.descFactorial r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have h₁ : n*(m-r) ≤ m*(n-r) := by
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm n m]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hm) _
      rw [pow_succ,pow_succ,Nat.descFactorial_succ,Nat.descFactorial_succ]
      convert Nat.mul_le_mul h₁ (ih (by omega)) using 1 <;> ring
  simp only [Nat.descFactorial_eq_factorial_mul_choose,← mul_assoc,mul_right_comm _ r.factorial] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.factorial_pos _)

variable {ι κ : Type} [DecidableEq ι] {S : Finset ι} {K : Finset κ}

theorem shadow_count (F : κ → Finset (Finset ι))
    (hr : r ≤ m) (hm : m ≤ #S)
    (hf : ∀ k ∈ K, ∀ A ∈ F k, #A = r)
    (hit : ∀ T ⊆ S, #T = m → ∃ k ∈ K, ∃ A ∈ F k, A ⊆ T) :
    (#S)^r ≤ m^r * ∑ k ∈ K, #(F k) := by
  let G := fun A : Finset ι => (S.powersetCard m).filter (A ⊆ ·)
  have cover : S.powersetCard m ⊆ K.biUnion (fun k => (F k).biUnion G) := by
    intro T ht
    obtain ⟨hs,hn⟩ := mem_powersetCard.mp ht
    obtain ⟨k,hk,A,ha,e⟩ := hit T hs hn
    exact mem_biUnion.mpr ⟨k,hk,mem_biUnion.mpr ⟨A,ha,mem_filter.mpr ⟨ht,e⟩⟩⟩
  have hc : (#S).choose m ≤ (∑ k ∈ K, #(F k)) * (#S-r).choose (m-r) := by
    rw [← card_powersetCard,sum_mul]
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    refine sum_le_sum fun k hk => card_biUnion_le.trans ?_
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun A ha => ?_
    by_cases hs : A ⊆ S
    · unfold G
      rw [upper_count hs ((hf k hk A ha).le.trans hr),hf k hk A ha]
    have hz : G A = ∅ := filter_eq_empty_iff.mpr fun T ht e =>
      hs (e.trans (mem_powersetCard.mp ht).1)
    simp [hz]
  have h : (#S).choose r ≤ (∑ k ∈ K, #(F k)) * m.choose r := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show m-r ≤ #S-r by omega))
    rw [← Nat.choose_mul hr,mul_right_comm _ (m.choose r)]
    exact Nat.mul_le_mul_right _ hc
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hr)
  rw [mul_assoc]
  exact (choose_ratio hr hm).trans (Nat.mul_le_mul_left _ h)

variable {g : Row ι} {T : Finset ι}

theorem cover_trace {C : Finset ι} (hc : g.Covers C S) (ht : T ⊆ S) :
    g.rank T ≤ #(C ∩ T) :=
  Row.rank_le fun i hi ni j hj nj => hc i (ht hi) (fun e => ni (mem_inter.mpr ⟨e,hi⟩))
    j (ht hj) (fun e => nj (mem_inter.mpr ⟨e,hj⟩))

theorem cover_count (p : κ → Row ι) (hr : r ≤ m) (hm : m ≤ #S)
    (hit : ∀ T ⊆ S, #T = m → ∃ k ∈ K, r ≤ (p k).rank T) :
    (#S)^r ≤ m^r * ∑ k ∈ K, ((p k).rank S)^r := by
  choose C hc he using fun k => (p k).least_cover S
  have h : ∀ T ⊆ S, #T = m → ∃ k ∈ K, ∃ A ∈ (C k).powersetCard r, A ⊆ T := by
    intro T ht hn
    obtain ⟨k,hk,hb⟩ := hit T ht hn
    obtain ⟨A,ha,hs⟩ := exists_subset_card_eq (hb.trans (cover_trace (hc k) ht))
    exact ⟨k,hk,A,mem_powersetCard.mpr ⟨ha.trans inter_subset_left,hs⟩,ha.trans inter_subset_right⟩
  apply (shadow_count (fun k => (C k).powersetCard r) hr hm
    (fun _ _ _ ha => (mem_powersetCard.mp ha).2) h).trans
  refine Nat.mul_le_mul_left _ (sum_le_sum fun k _ => ?_)
  rw [card_powersetCard,he]
  exact Nat.choose_le_pow _ _

end

end StarSwitch

namespace StarSwitch

open StarBound Finset

noncomputable section

def scale (r m : ℕ) : ℕ :=
  let B := 8*(2*r+1)
  B * (8*m*(2*B+1)^2)^r

theorem scale_eq (r m : ℕ) :
    (scale r m:ℝ) = (4*m:ℝ)^r * (8 * quota r) := by
  simp only [scale,quota,rateBase]
  push_cast
  rw [show 8*(m:ℝ) = (4*m:ℝ)*2 by ring, mul_assoc (4*m:ℝ), mul_pow]
  ring

theorem scale_ge (r m : ℕ) : (4*m)^r ≤ scale r m := by
  unfold scale
  dsimp only
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))
  apply Nat.pow_le_pow_left
  exact (show 4*m ≤ 8*m by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {S : Finset ι} {K B : Finset κ} {p : κ → Row ι} {v : κ → ℝ}

variable {m r : ℕ}

theorem transfer (rep : Reps p v S K) (hm : m ≤ #S) (hm' : 0 < m) (hr : r ≤ m)
    (hit : ∀ T ⊆ S, #T = m → ∀ L ⊆ K, Reps p v T L →
      ∃ k ∈ L, k ∈ B ∧ r ≤ (p k).rank T) :
    (#S)^r ≤ scale r m * #B := by
  by_cases hN : #S ≤ 4*m
  · obtain ⟨T,ht,hn⟩ := exists_subset_card_eq hm
    obtain ⟨k,_,hk,_⟩ := hit T ht hn _ (filter_subset _ _)
      (rep.restrict ht (card_pos.mp (by omega)))
    exact ((Nat.pow_le_pow_left hN r).trans (scale_ge ..)).trans
      (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨k,hk⟩))
  let w : κ → ℝ := fun k => if k ∈ B then 1 else 0
  have hw : ∀ k, 0 ≤ w k := by intro k;unfold w;split <;> norm_num
  obtain ⟨T,ht,L,hl,hrep,large,low⟩ := thin r hw (card_pos.mp (by omega)) rep
  have h : (#T)^r ≤ m^r * ∑ k ∈ L ∩ B, ((p k).rank T)^r := by
    apply cover_count p hr (by omega)
    intro A ha hn
    obtain ⟨k,hk,hb,hr'⟩ := hit A (ha.trans ht) hn _ ((filter_subset _ _).trans hl)
      (hrep.restrict ha (card_pos.mp (by omega)))
    exact ⟨k,mem_inter.mpr ⟨(keep_mem.mp hk).1,hb⟩,hr'⟩
  have e : ((∑ k ∈ L ∩ B, ((p k).rank T)^r : ℕ):ℝ) = coverMoment p w r T L := by
    simp [coverMoment,w,ite_mul]
  have q : (∑ k ∈ K, w k) ≤ (#B:ℝ) := by
    simp only [w,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast card_le_card (show K.filter (· ∈ B) ⊆ B from fun _ hk => (mem_filter.mp hk).2)
  have hu := low.trans (mul_le_mul_of_nonneg_left q
    (show 0 ≤ 8*quota r by have := quota_pos r;positivity))
  have result : (#S:ℝ)^r ≤ (scale r m:ℝ) * #B := by
    have h₁ : (#S:ℝ)^r ≤ (4*#T:ℝ)^r := by exact_mod_cast Nat.pow_le_pow_left large r
    have h₂ : (#T:ℝ)^r ≤ (m:ℝ)^r * coverMoment p w r T L := by
      rw [← e]
      exact_mod_cast h
    rw [scale_eq,mul_pow,mul_assoc,mul_assoc]
    rw [mul_pow] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (h₂.trans (mul_le_mul_of_nonneg_left hu (by positivity))) (by positivity))
  exact_mod_cast result

omit [Fintype ι] [DecidableEq κ] in

theorem double_on (rep : Reps p v S K) (h : 5 ≤ #S) :
    ∃ k ∈ K, DoubleEdge (p k) S := by
  obtain ⟨T,ht,hn⟩ := exists_subset_card_eq h
  obtain ⟨k,hk,_,he⟩ := double_local rep ht hn
  exact ⟨k,hk,he.mono ht⟩

omit [Fintype ι] [DecidableEq ι] in

theorem DoubleEdge.two {g : Row ι} (h : DoubleEdge g S) : 2 ≤ g.rank S := by
  obtain ⟨C,hc,he⟩ := g.least_cover S
  obtain ⟨i,hi,j,hj,k,hk,l,hl,e,f,dis⟩ := h
  have p : i ∈ C ∨ j ∈ C := or_iff_not_imp_left.mpr fun ni =>
    by_contra fun nj => e (hc i hi ni j hj nj)
  have q : k ∈ C ∨ l ∈ C := or_iff_not_imp_left.mpr fun nk =>
    by_contra fun nl => f (hc k hk nk l hl nl)
  rw [← he]
  change 1 < #C
  rw [one_lt_card]
  grind

omit [Fintype ι] in

theorem few_edges {g : Row ι} (hs : S.Nonempty) (h : ¬DoubleEdge g S) :
    g.rank S ≤ 2 := by
  rcases shape h hs with ⟨c,_,hc⟩|⟨i,j,k,he⟩
  · have cov : g.Covers {c} S := by
      intro a ha na b hb nb
      by_contra e
      rcases hc a ha b hb e with rfl|rfl <;> simp_all only [mem_singleton,not_true_eq_false]
    exact (Row.rank_le cov).trans (by simp)
  · have cov : g.Covers {i,j} S := by
      intro a ha na b hb nb
      by_contra e
      have z := he a ha b hb e
      have hab : a ≠ b := by rintro rfl;exact e (g.diag _)
      grind
    have h₂ := card_insert_le i {j}
    exact (Row.rank_le cov).trans (by simpa using h₂)

theorem reduce_cover (rep : Reps p v S K) (hm : m ≤ #S) (hm' : 5 ≤ m)
    (hr : r ≤ m) (hB : ∀ k ∈ K, DoubleEdge (p k) S → r ≤ (p k).rank S → k ∈ B)
    (h : scale r m * #B < (#S)^r) :
    ∃ T ⊆ S, #T = m ∧ ∃ L ⊆ K, Reps p v T L ∧
      (∀ k ∈ L, (p k).rank T < r) ∧ (∃ k ∈ L, DoubleEdge (p k) T) := by
  by_contra! fail
  apply h.not_ge
  apply transfer rep hm (by omega) hr
  intro T ht hn L hl rep'
  obtain ⟨u,hu,hd⟩ := double_on rep' (by omega)
  suffices ∃ k ∈ L, DoubleEdge (p k) T ∧ r ≤ (p k).rank T by
    obtain ⟨k,hk,hx,he⟩ := this
    exact ⟨k,hk,hB k (hl hk) (hx.mono ht) (he.trans ((p k).rank_mono ht)),he⟩
  by_cases hr' : r ≤ 2
  · exact ⟨u,hu,hd,hr'.trans hd.two⟩
  by_contra! low
  have hf : ∀ k ∈ L, (p k).rank T < r := by
    intro k hk
    by_cases e : DoubleEdge (p k) T
    · exact low k hk e
    have := few_edges (card_pos.mp (by omega)) e
    omega
  exact fail T ht hn L hl rep' hf u hu hd

end

end StarSwitch

namespace StarSwitch

open Finset StarBound

noncomputable section

variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]

def tracePair (W : MatrixRow ι) (T : Finset ι) (x : ι → ℝ) :=
  ∑ i ∈ T, ∑ j, if j ∈ T then W i j * max (x i) (x j) else (W i j + W j i) * x i

theorem trace_value (W : MatrixRow ι) (T : Finset ι) (x : ι → ℝ) :
    (fromPair W).val T x = tracePair W T x := by
  let h := fun i j => W j i * (x i - min (x i) (x j) / 2)
  have hz : ∑ i ∈ T, ∑ j ∈ T, (h i j - h j i) = 0 := by
    simp_rw [sum_sub_distrib]
    rw [sum_comm (f:=h),sub_self]
  rw [← sub_eq_zero,← hz]
  unfold tracePair Row.val
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hs (f : ι → ℝ) : ∑ j ∈ T, f j = ∑ j, if j ∈ T then f j else 0 := by
    rw [← sum_filter]
    simp
  simp only [fromPair]
  rw [sum_mul,hs,hs (fun j => h i j - h j i),← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · subst j
    simp [hi]
  simp only [ite_eq_right he]
  by_cases hj : j ∈ T
  · simp only [ite_eq_left hj,h,min_comm (x j),show max (x i) (x j) = x i + x j -
        min (x i) (x j) by linarith [min_add_max (x i) (x j)]]
    ring
  simp [hj]

theorem edge_iff (W : MatrixRow ι) (i j : ι) :
    (fromPair W).b i j ≠ 0 ↔ i ≠ j ∧ W i j + W j i ≠ 0 := by
  by_cases h : i = j <;> simp [fromPair,h]
  constructor <;> intro h e <;> apply h <;> linarith

theorem cheap_iff (W : MatrixRow ι) (T : Finset ι) (r : ℕ) :
    (fromPair W).rank T < r ↔
    ∃ C : Finset ι, #C < r ∧ ∀ i ∈ T, ∀ j ∈ T,
      (i ≠ j ∧ W i j + W j i ≠ 0) → i ∈ C ∨ j ∈ C := by
  constructor
  · intro e
    obtain ⟨C,hc,he⟩ := (fromPair W).least_cover T
    refine ⟨C,by omega,fun i hi j hj h => ?_⟩
    by_contra! ne
    exact (edge_iff W i j).mpr h (hc i hi ne.1 j hj ne.2)
  · rintro ⟨C,hn,hc⟩
    apply lt_of_le_of_lt _ hn
    apply Row.rank_le
    intro i hi ni j hj nj
    by_contra h
    exact (hc i hi j hj ((edge_iff W i j).mp h)).elim ni nj

theorem double_iff (W : MatrixRow ι) (T : Finset ι) :
    DoubleEdge (fromPair W) T ↔
    ∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, ∃ l ∈ T,
      (i ≠ j ∧ W i j + W j i ≠ 0) ∧ (k ≠ l ∧ W k l + W l k ≠ 0) ∧
      i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
  simp only [DoubleEdge,edge_iff]

def active (W : MatrixRow ι) (v : ℝ) := v ≠ 0 ∧ (∑ i, ∑ j, W i j) = 0

theorem initial_rows (hn : 0 < Fintype.card ι) (U : κ → MatrixRow ι)
    (v a : κ → ℝ)
    (h : ∀ x, ∃ i, (∀ j, x j ≤ x i) ∧
        (∑ k, a k * pair (U k) x) + (∑ k, v k * max 0 (pair (U k) x)) = x i) :
    Reps (fun k => fromPair (U k)) v (univ : Finset ι)
      (keep (fun k => fromPair (U k)) (univ.filter (fun k => v k ≠ 0)) univ) := by
  apply initial (a:=a) (card_pos.mp (by simpa using hn))
  intro x
  obtain ⟨i,hi,hx⟩ := h x
  refine ⟨i,mem_univ _,fun j _ => hi j,?_⟩
  simp only [Mix,pair_value]
  refine Eq.trans ?_ hx
  congr 1
  refine sum_subset (filter_subset _ _) fun k hk hn => ?_
  have hz : v k = 0 := by simpa [hk] using hn
  rw [hz,zero_mul]

open scoped Classical in

theorem face (n m r : ℕ) (hn : Fintype.card ι = n) (hm : m ≤ n) (h5 : 5 ≤ m)
    (hr : r ≤ m) (U : κ → MatrixRow ι) (v a : κ → ℝ)
    (h : ∀ x, ∃ i, (∀ j, x j ≤ x i) ∧
        (∑ k, a k * pair (U k) x) + (∑ k, v k * max 0 (pair (U k) x)) = x i)
    (low : scale r m * #(univ.filter (fun k =>
      active (U k) (v k) ∧ DoubleEdge (fromPair (U k)) univ ∧
        ¬(fromPair (U k)).rank univ < r)) < n^r) :
    2 < r ∧ ∃ T : Finset ι, #T = m ∧ ∃ L : Finset κ,
      (∀ k ∈ L, active (U k) (v k) ∧ tracePair (U k) T (fun _ => 1) = 0 ∧
        (fromPair (U k)).rank T < r) ∧
      ∃ b : κ → ℝ, ∀ x : ι → ℝ, ∃ i ∈ T, (∀ j ∈ T, x j ≤ x i) ∧
        (∑ k, b k * tracePair (U k) T x) +
        (∑ k ∈ L, v k * max 0 (tracePair (U k) T x)) = x i := by
  let P := fun k => fromPair (U k)
  let K := keep P (univ.filter (fun k => v k ≠ 0)) univ
  have ha : ∀ k ∈ K, active (U k) (v k) := by
    intro k hk
    obtain ⟨e,em⟩ := keep_mem.mp hk
    exact ⟨(mem_filter.mp e).2,(pair_slope _).symm.trans em⟩
  have rep := initial_rows (by omega : 0 < Fintype.card ι) U v a h
  have sz : #(univ : Finset ι) = n := by rw [card_univ,hn]
  rw [← sz] at low
  obtain ⟨T,_,ht,L,hl,hrep,hh,k,hk,he⟩ := reduce_cover rep (by omega : m ≤ #(univ : Finset ι))
    h5 hr (fun k hke hd hg => mem_filter.mpr ⟨mem_univ _,ha k hke,hd,hg.not_gt⟩) low
  obtain ⟨hz,b,hb⟩ := hrep
  refine ⟨he.two.trans_lt (hh k hk),T,ht,L,fun k hk => ⟨ha k (hl hk),?_,hh k hk⟩,b,?_⟩
  · rw [← trace_value,Row.val_const,one_mul]
    exact hz k hk
  · simpa only [StarBound.IsTop,Mix,trace_value] using hb

end

end StarSwitch

theorem StarSwitch.face_transfer : (by
  classical
  exact
    ∀ n q m r : ℕ, 5 ≤ m → m ≤ n → 2 ≤ r → r ≤ m →
    ∀ (U : Fin q → Fin n → Fin n → ℝ) (v a : Fin q → ℝ),
      let P := fun (k : Fin q) (x : Fin n → ℝ) =>
        ∑ i, ∑ j, U k i j * max (x i) (x j)
      let F := fun (k : Fin q) (T : Finset (Fin n)) (x : Fin n → ℝ) =>
        ∑ i ∈ T, ∑ j, if j ∈ T then U k i j * max (x i) (x j)
          else (U k i j + U k j i) * x i
      let E := fun k i j => i ≠ j ∧ U k i j + U k j i ≠ 0
      let D := fun k => ∃ i ∈ Finset.univ, ∃ j ∈ Finset.univ, ∃ s ∈ Finset.univ, ∃ t ∈ Finset.univ,
        E k i j ∧ E k s t ∧
        i ≠ s ∧ i ≠ t ∧ j ≠ s ∧ j ≠ t
      let H := fun k (T : Finset (Fin n)) => ∃ C : Finset (Fin n), C.card < r ∧
        ∀ i ∈ T, ∀ j ∈ T, E k i j → i ∈ C ∨ j ∈ C
      let A := fun k => v k ≠ 0 ∧ (∑ i, ∑ j, U k i j) = 0
      let Q := (Finset.univ.filter (fun k => A k ∧ D k ∧ ¬H k Finset.univ)).card
      let B := 8*(2*r+1)
      (∀ x, ∃ i, (∀ j, x j ≤ x i) ∧
        (∑ k, a k * P k x) + (∑ k, v k * max 0 (P k x)) = x i) →
      B * (8*m*(2*B+1)^2)^r * Q < n^r →
      2 < r ∧ ∃ T : Finset (Fin n), T.card = m ∧ ∃ L : Finset (Fin q),
        (∀ k ∈ L, A k ∧ F k T (fun _ => 1) = 0 ∧ H k T) ∧
        ∃ b : Fin q → ℝ, ∀ x, ∃ i ∈ T, (∀ j ∈ T, x j ≤ x i) ∧
          (∑ k, b k * F k T x) + (∑ k ∈ L, v k * max 0 (F k T x)) = x i) := by
  classical
  intro n q m r h5 hm _ hr U v a
  dsimp only
  simpa only [StarSwitch.scale,StarSwitch.active,StarSwitch.cheap_iff,StarSwitch.double_iff,
    StarBound.pair,StarSwitch.tracePair] using
    (StarSwitch.face n m r (Fintype.card_fin n) hm h5 hr U v a)

theorem Conjectures.AiFoundations.ReluCoverTransfer : (by
  classical
  exact
    ∀ n q m r : ℕ, 5 ≤ m → m ≤ n → 2 ≤ r → r ≤ m →
    ∀ (U : Fin q → Fin n → Fin n → ℝ) (v a : Fin q → ℝ),
      let P := fun (k : Fin q) (x : Fin n → ℝ) =>
        ∑ i, ∑ j, U k i j * max (x i) (x j)
      let F := fun (k : Fin q) (T : Finset (Fin n)) (x : Fin n → ℝ) =>
        ∑ i ∈ T, ∑ j, if j ∈ T then U k i j * max (x i) (x j)
          else (U k i j + U k j i) * x i
      let E := fun k i j => i ≠ j ∧ U k i j + U k j i ≠ 0
      let D := fun k => ∃ i ∈ Finset.univ, ∃ j ∈ Finset.univ, ∃ s ∈ Finset.univ, ∃ t ∈ Finset.univ,
        E k i j ∧ E k s t ∧
        i ≠ s ∧ i ≠ t ∧ j ≠ s ∧ j ≠ t
      let H := fun k (T : Finset (Fin n)) => ∃ C : Finset (Fin n), C.card < r ∧
        ∀ i ∈ T, ∀ j ∈ T, E k i j → i ∈ C ∨ j ∈ C
      let A := fun k => v k ≠ 0 ∧ (∑ i, ∑ j, U k i j) = 0
      let Q := (Finset.univ.filter (fun k => A k ∧ D k ∧ ¬H k Finset.univ)).card
      let B := 8*(2*r+1)
      (∀ x, ∃ i, (∀ j, x j ≤ x i) ∧
        (∑ k, a k * P k x) + (∑ k, v k * max 0 (P k x)) = x i) →
      B * (8*m*(2*B+1)^2)^r * Q < n^r →
      2 < r ∧ ∃ T : Finset (Fin n), T.card = m ∧ ∃ L : Finset (Fin q),
        (∀ k ∈ L, A k ∧ F k T (fun _ => 1) = 0 ∧ H k T) ∧
        ∃ b : Fin q → ℝ, ∀ x, ∃ i ∈ T, (∀ j ∈ T, x j ≤ x i) ∧
          (∑ k, b k * F k T x) + (∑ k ∈ L, v k * max 0 (F k T x)) = x i) := by
  exact StarSwitch.face_transfer
