import Conjectures.Goldbach.DswBreachCut.DeviationBudget

/- FullBox -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}


open DswBreach.Duplicates

lemma one_per (hp : P ∈ M F z) (hc : IsCoprime P D) (A x : F[X]) :
    (∑ t : V F z, if P ∣ A+D*t.val-x then (1:ℝ) else 0) = 1 := by
  obtain ⟨R,h⟩ := move_class hc.symm (A-x)
  simp_rw [← sub_add_eq_add_sub,h]
  rw [sum_boole,residue_exact hp.1 hp.2.le,hp.2,Nat.sub_self,pow_zero,Nat.cast_one]

lemma two_per (hp : P ∈ M F z) (hc : IsCoprime P D) (A R x y : F[X]) :
    (∑ t : V F z, ∑ u : V F z,
      if P ∣ A+D*t.val-x ∧ P ∣ R+D*u.val-y then (1:ℝ) else 0) = 1 := by
  refine Eq.trans ?_ (show (∑ t : V F z, if P ∣ A+D*t.val-x then (1:ℝ) else 0) *
      (∑ u : V F z, if P ∣ R+D*u.val-y then (1:ℝ) else 0) = 1 by
        rw [one_per hp hc,one_per hp hc,one_mul])
  rw [sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun u _ => by by_cases h : P ∣ A+D*t.val-x <;> simp [h]

lemma full_counts (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hg : g.det = 1) (A R a b : F[X]) :
    (∑ t : V F z, ∑ u : V F z, counts T g a b (A+D*t.val) (R+D*u.val)) =
      counts T g 0 0 0 0 := by
  have ht' (P : F[X]) (hP : P ∈ T) := (ht P hP).1
  simp_rw [counts_eq ht' hg,← sum_boole]
  simp_rw [sum_comm (s := univ) (t := events z T g)]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨hp,hc⟩ := ht _ (event_info he).1
  rw [two_per hp hc]
  simp

def long (F : Type) [Field F] [Fintype F] (z : ℕ) (f I W : F[X]) : ℝ :=
  (fiber (monics F z) f I W).card

def sieve (D : F[X]) (z : ℕ) (c : ℕ → F[X] → F[X] → F[X] → ℝ)
    (f I W : F[X]) : ℝ :=
  if IsCoprime f D then
    ∑ G ∈ monicDivisors D, (moebius F G:ℝ) * c z (G*f) I W else 0

lemma sieve_long (hd : D.Monic) (z : ℕ) (f I W : F[X]) :
    sieve D z (long F) f I W = ((fiber (free D z) f I W).card:ℝ) := by
  unfold sieve long
  split
  · rename_i h
    exact (split_card hd h I W z).symm
  · rename_i h
    symm
    rw [Nat.cast_eq_zero,card_eq_zero]
    exact eq_empty_of_forall_notMem fun P hP =>
      h ((free_spec (mem_filter.mp hP).1).2.of_isCoprime_of_dvd_left (mem_filter.mp hP).2.1)


abbrev Kernel (F : Type) [Field F] := ℕ → F[X] → F[X] → F[X] → ℝ

def entry (D : F[X]) (z : ℕ) (c : Kernel F) (L : Form F[X]) (a b x y : F[X]) :=
  ∑ w ∈ (layers a b).filter (accepts L a b x y),
    sieve D z c (factor w) w.2.1 (L.value a b x y) * price w

lemma long_eq (hd : D.Monic) (hg : g.det = 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (z : ℕ) (x y : F[X]) :
    counts (free D z) g a b x y = entry D z (long F) (asForm g hg) a b x (-y) := by
  rw [atMod_eq hg,combine_layers (fun _ h => (free_spec h).1.1) ha hb,entry]
  simp_rw [sieve_long hd]

def pairSum (D : F[X]) (z n H : ℕ) (c : Kernel F) (L : Form F[X]) (a b A R : F[X]) :=
  ∑ t : V F n, ∑ u : V F n,
    entry D z c L a b (A+D*t.val) (-(R+D*u.val)) * (Fintype.card F:ℝ)^(H+H)

lemma pair_long (hd : D.Monic) (hg : g.det = 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (z : ℕ) (A R : F[X]) :
    pairSum D z z 0 (long F) (asForm g hg) a b A R = counts (free D z) g 0 0 0 0 := by
  rw [pairSum]
  simp only [← long_eq hd hg ha hb,Nat.add_zero,pow_zero,mul_one]
  exact full_counts (fun _ h => free_spec h) hg A R a b

def localTest (c : Kernel F) (L : Form F[X]) (z : ℕ) (a b x y : F[X]) (w : Cut F) (G : F[X]) :=
  if accepts L a b x y w then c z (G*factor w) w.2.1 (L.value a b x y) else 0

def partSum (D : F[X]) (z n H : ℕ) (c : Kernel F) (L : Form F[X]) (a b A R : F[X])
    (w : Cut F) (G : F[X]) :=
  ∑ t : V F n, ∑ u : V F n,
    localTest c L z a b (A+D*t.val) (-(R+D*u.val)) w G * (Fintype.card F:ℝ)^(H+H)

def goodCuts (D a b : F[X]) :=
  (layers a b).filter fun w => IsCoprime (factor w) D

lemma entry_sum (D : F[X]) (z : ℕ) (c : Kernel F) (L : Form F[X]) (a b x y : F[X]) :
    entry D z c L a b x y =
      ∑ w ∈ goodCuts D a b, ∑ G ∈ monicDivisors D,
        price w * (moebius F G:ℝ) * localTest c L z a b x y w G := by
  rw [entry,goodCuts,sum_filter,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : IsCoprime (factor w) D
  · by_cases he : accepts L a b x y w
    · simp only [sieve,localTest,h,he,ite_true,sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    simp [he,localTest]
  simp [sieve,h]


lemma part_sum (D : F[X]) (z n H : ℕ) (c : Kernel F) (L : Form F[X]) (a b A R : F[X]) :
    pairSum D z n H c L a b A R =
      ∑ w ∈ goodCuts D a b, ∑ G ∈ monicDivisors D,
        price w * (moebius F G:ℝ) * partSum D z n H c L a b A R w G := by
  simp only [pairSum,entry_sum,partSum,sum_mul,mul_sum,mul_assoc]
  simp_rw [sum_comm (s := univ) (t := goodCuts D a b)]
  simp_rw [sum_comm (s := univ) (t := monicDivisors D)]

def difference (D : F[X]) (z l H : ℕ) (L : Form F[X]) (a b A R : F[X]) (w : Cut F) (G : F[X]) :=
  partSum D z l H flipped L a b A R w G - partSum D z z 0 (long F) L a b A R w G

lemma difference_eq (hd : D.Monic) (hg : g.det = 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (z l H : ℕ) (A R : F[X]) :
    area D z l H (asForm g hg) a b A R - counts (free D z) g 0 0 0 0 =
      ∑ w ∈ goodCuts D a b, ∑ G ∈ monicDivisors D,
        price w * (moebius F G:ℝ) * difference D z l H (asForm g hg) a b A R w G := by
  change pairSum D z l H flipped (asForm g hg) a b A R - _ = _
  rw [← pair_long hd hg ha hb z A R,part_sum,part_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by simp only [difference,mul_sub,sum_sub_distrib]

lemma deviation_eq {W : F[X]} (hd : D.Monic) (p : Frame W k) (u v : Tag F m r)
    (ha : u.1.val ≠ 0) (hb : v.1.val ≠ 0) (z l H d : ℕ) :
    deviation D z l H d p u v =
      ∑ w ∈ goodCuts D u.1.val v.1.val, ∑ G ∈ monicDivisors D,
        price w * (moebius F G:ℝ) * difference D z l H (asForm p.2.val p.2.2.1)
          u.1.val v.1.val (center D u.1.val u.2.val p.1.1 d)
          (center D v.1.val v.2.val p.1.2 d) w G :=
  difference_eq hd p.2.2.1 ha hb z l H _ _

end DswBreach.Switch
end
end

/- Normal -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}




variable {w : Cut F} {U : F[X]}

structure Split (L : Form F[X]) (a b : F[X]) (w : Cut F) where
  U : F[X]
  C : F[X]
  u : F[X]
  v : F[X]
  adj : Form.Change L U w.1 C
  bm : w.1.Monic
  im : w.2.1.Monic
  um : U.Monic
  cm : C.Monic
  bs : IsCoprime w.1 L.S
  cs : IsCoprime C adj.N.S
  cw : w.2.2 = U*C
  au : a = w.2.1*U*C*u
  bv : b = w.2.1*U*w.1*v

def Live (L : Form F[X]) (a b : F[X]) (w : Cut F) := ∃ x y, accepts L a b x y w

lemma extract (hc : C.Monic) (S : F[X]) :
    ∃ U E s : F[X], U.Monic ∧ E.Monic ∧ C = U*E ∧ S = U*s ∧ IsCoprime E s := by
  let U := common C S 0
  have hu := common_mem hc S 0
  obtain ⟨hm,he,_⟩ := div_monic_of_mem_monicDivisors hc (mem_filter.mp hu).1
  obtain ⟨um,_,hd,_⟩ := (mem_divisors3 hc.ne_zero).mp hu
  obtain ⟨x,y,z,h⟩ := (primitive_quot hc hu).mpr rfl
  refine ⟨U,C/U,S/U,um,hm,he.symm,(EuclideanDomain.mul_div_cancel' um.ne_zero hd).symm,z,x,?_⟩
  simpa [U,add_comm] using h

lemma split_exists (ha : a ≠ 0) (hb : b ≠ 0) (hw : w ∈ layers a b)
    (h : Live L a b w) : Nonempty (Split L a b w) := by
  obtain ⟨hB,hI,hC⟩ := (show w.1.Monic ∧ w.2.1.Monic ∧ w.2.2.Monic from by
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hw
    obtain ⟨h₂,h₃⟩ := mem_sigma.mp h₂
    exact ⟨((mem_monicDivisors_iff hb).mp h₁).1,((mem_monicDivisors_iff ha).mp h₂).1,
      ((mem_monicDivisors_iff ha).mp h₃).1⟩)
  obtain ⟨U,C,s,hu,hc,hw',hs,hcs⟩ := extract hC L.S
  obtain ⟨x,y,hbs,hx,hy,hb',_,_,hiy⟩ := h
  obtain ⟨adj⟩ := Form.change_exists hs (hbs.of_isCoprime_of_dvd_right
    (show s ∣ L.S from ⟨U,by rw [hs,mul_comm]⟩)) hcs
  have hsu : U ∣ L.S := ⟨_,hs⟩
  have he : adj.N.S = s := mul_left_cancel₀ hu.ne_zero (adj.base.symm.trans hs)
  rw [hw'] at hx hy
  obtain ⟨v,hv⟩ := L.second_factor hsu hiy hb' hy
    (hbs.of_isCoprime_of_dvd_right hsu) hI.ne_zero
  rw [← mul_assoc] at hx
  obtain ⟨u,hu'⟩ := hx
  exact ⟨⟨U,C,u,v,adj,hB,hI,hu,hc,hbs,he.symm ▸ hcs,hw',hu',hv⟩⟩


namespace Split

variable (h : Split L a b w)

def left (_ : Split L a b w) := w.2.1*w.1
def right := w.2.1*h.C
def point := w.2.1*(h.adj.α*h.u)
def other := w.2.1*(h.adj.β*h.v)
def row (x : F[X]) := h.point + h.left*x
def col (y : F[X]) := h.other + h.right*y

lemma left_monic : h.left.Monic := h.im.mul h.bm
lemma right_monic : h.right.Monic := h.im.mul h.cm
include h in
lemma factor_monic : (factor w).Monic := by
  rw [factor,h.cw]
  exact (h.bm.mul h.im).mul (h.um.mul h.cm)

lemma left_dvd : h.left ∣ factor w := by
  rw [factor,mul_comm w.1]
  exact dvd_mul_right _ _

lemma right_dvd : h.right ∣ factor w := by
  rw [factor,h.cw]
  exact ⟨w.1*h.U,by unfold right;ring⟩

lemma row_eq (x : F[X]) : h.row x = w.2.1*(h.adj.α*h.u+w.1*x) := by
  unfold row point left
  ring

lemma col_eq (y : F[X]) : h.col y = w.2.1*(h.adj.β*h.v+h.C*y) := by
  unfold col other right
  ring

lemma admits_iff (x y : F[X]) :
    accepts L a b x y w ↔ h.left ∣ x-h.point ∧ h.right ∣ y-h.other := by
  have hu : h.U ∣ L.S := ⟨_,h.adj.base⟩
  have hs : h.adj.N.S ∣ L.S := ⟨_,h.adj.base.trans (mul_comm _ _)⟩
  have hx : (w.1*w.2.1 ∣ L.u*a+L.S*x ∧ w.2.1 ∣ x) ↔ h.left ∣ x-h.point := by
    conv_lhs => rw [h.au]
    rw [h.adj.first_iff h.im.ne_zero (h.bs.of_isCoprime_of_dvd_right hu)
      (h.bs.of_isCoprime_of_dvd_right hs)]
    exact ⟨fun ⟨t,ht⟩ => ⟨t,by rw [← h.row_eq] at ht;rw [ht,row,add_sub_cancel_left]⟩,
      fun ⟨t,ht⟩ => ⟨t,by rw [← h.row_eq,row,add_comm];exact sub_eq_iff_eq_add.mp ht⟩⟩
  have hy : (w.2.1*w.2.2 ∣ L.v*b+L.S*y ∧ w.2.1 ∣ y) ↔ h.right ∣ y-h.other := by
    conv_lhs => rw [h.bv,h.cw]
    rw [h.adj.second_iff h.im.ne_zero h.um.ne_zero h.cs]
    exact ⟨fun ⟨t,ht⟩ => ⟨t,by rw [← h.col_eq] at ht;rw [ht,col,add_sub_cancel_left]⟩,
      fun ⟨t,ht⟩ => ⟨t,by rw [← h.col_eq,col,add_comm];exact sub_eq_iff_eq_add.mp ht⟩⟩
  have ha : w.2.1*w.2.2 ∣ a := ⟨h.u,by rw [h.cw,← mul_assoc];exact h.au⟩
  have hb : w.1*w.2.1 ∣ b := ⟨h.U*h.v,h.bv.trans (by ring)⟩
  rw [← hx,← hy]
  exact ⟨fun e => ⟨⟨e.2.2.2.2.1,e.2.2.2.2.2.1⟩,e.2.2.1,e.2.2.2.2.2.2⟩,
    fun e => ⟨h.bs,ha,e.2.1,hb,e.1.1,e.1.2,e.2.2⟩⟩

lemma scale (hs : L.S ≠ 0) (x y : F[X]) :
    L.value a b (h.row x) (h.col y) =
      w.2.1*factor w*h.adj.N.value h.u h.v x y := by
  refine Eq.trans (congrArg₂ (fun c d => L.value c d (h.row x) (h.col y)) h.au h.bv) ?_
  rw [h.row_eq,h.col_eq]
  rw [h.adj.scale hs,factor,h.cw]
  ring

end Split

end DswBreach.Switch
end
end

/- Parameter -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}


variable {Q p : F[X]} {w : Cut F}

def Affine (Q D A p E : F[X]) :=
  ∀ (n l : ℕ), n = l+Q.natDegree → ∀ f : F[X] → ℝ,
    (∑ t : V F n, if Q ∣ A+D*t.val-p then f (A+D*t.val) else 0) =
      ∑ x : V F l, f (p+Q*(E+D*x.val))

lemma parameter (hq : Q.Monic) (hc : IsCoprime D Q) (A p : F[X]) :
    ∃ E : F[X], Affine Q D A p E := by
  obtain ⟨R,h⟩ := move_class hc (A-p)
  have hh := (h (Polynomial.modByMonic R Q)).mpr (dvd_modByMonic_sub _ _)
  obtain ⟨E,he⟩ := hh
  refine ⟨E,fun n l hn f => ?_⟩
  have h' (t : V F n) : Q ∣ A+D*t.val-p ↔ Q ∣ t.val-R := by
    rw [← sub_add_eq_add_sub,h]
  simp only [h']
  rw [← sum_filter,← digits_image hq hn,sum_image (digit_inj ..).injOn]
  refine sum_congr rfl fun x _ => congrArg f ?_
  change A+D*(Polynomial.modByMonic R Q+Q*x.val) = _
  linear_combination he

structure Parameters (h : Split L a b w) (D A R : F[X]) where
  E : F[X]
  Y : F[X]
  e : Affine h.left D A h.point E
  y : Affine h.right (-D) (-R) h.other Y

lemma parameters (h : Split L a b w) (hc : IsCoprime (factor w) D) (A R : F[X]) :
    Nonempty (Parameters h D A R) := by
  obtain ⟨E,he⟩ := parameter h.left_monic (hc.symm.of_isCoprime_of_dvd_right h.left_dvd) A h.point
  obtain ⟨Y,hy⟩ := parameter h.right_monic
    (hc.symm.of_isCoprime_of_dvd_right h.right_dvd).neg_left (-R) h.other
  exact ⟨⟨E,Y,he,hy⟩⟩

variable {h : Split L a b w}

def Coordinates (p : Parameters h D A R) (x y : F[X]) :=
  h.adj.N.value h.u h.v (p.E+D*x) (p.Y+ -D*y)

lemma affine_change (p : Parameters h D A R) (hs : L.S ≠ 0)
    (hn : n = i+h.left.natDegree) (hn' : n = j+h.right.natDegree)
    (f : F[X] → ℝ) :
    (∑ t : V F n, ∑ u : V F n, if accepts L a b (A+D*t.val) (-(R+D*u.val)) w then
      f (L.value a b (A+D*t.val) (-(R+D*u.val))) else 0) =
    ∑ x : V F i, ∑ y : V F j, f (w.2.1*factor w*Coordinates p x.val y.val) := by
  have h1 (v : F[X]) :
      (∑ u : V F n, if accepts L a b v (-(R+D*u.val)) w then
        f (L.value a b v (-(R+D*u.val))) else 0) =
      if h.left ∣ v-h.point then
        ∑ y : V F j, f (L.value a b v (h.col (p.Y+ -D*y.val))) else 0 := by
    simp only [h.admits_iff,neg_add,← neg_mul]
    split
    · rename_i hx
      simp only [hx,true_and]
      exact p.y n j hn' (fun Y => f (L.value a b v Y))
    · rename_i hx
      simp [hx]
  simp_rw [h1]
  rw [p.e n i hn (fun X => ∑ y : V F j, f (L.value a b X (h.col (p.Y+ -D*y.val))))]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    congrArg f (h.scale hs _ _)

lemma part_change (p : Parameters h D A R) (hs : L.S ≠ 0)
    (hn : n = i+h.left.natDegree) (hn' : n = j+h.right.natDegree)
    (c : Kernel F) (z H : ℕ) (G : F[X]) :
    partSum D z n H c L a b A R w G =
      (∑ x : V F i, ∑ y : V F j, c z (G*factor w) w.2.1
        (w.2.1*factor w*Coordinates p x.val y.val)) * (Fintype.card F:ℝ)^(H+H) := by
  simp only [partSum,localTest,← sum_mul]
  rw [affine_change p hs hn hn' (c z (G*factor w) w.2.1)]

end DswBreach.Switch
end
end

/- BothKernels -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}


open DswBreach.Duplicates
variable {f : F[X]}

def indicators (G : F[X]) (j : ℕ) (Z : F[X]) : ℝ :=
  ∑ J : M F j, if G*J.val ∣ Z then (1:ℝ) else 0

lemma indic_sum (G : F[X]) (j : ℕ) (Z : F[X]) :
    indicators G j Z = ∑ J ∈ monics F j, if G*J ∣ Z then (1:ℝ) else 0 := by
  rw [monics,sum_image Subtype.val_injective.injOn,indicators]

omit [Fintype F] in
lemma scaled_iff (hi : I.Monic) (hf : f.Monic) (G J Z : F[X]) :
    G*f*J*I ∣ I*f*Z ↔ G*J ∣ Z := by
  rw [show G*f*J*I=I*f*(G*J) by ring,mul_dvd_mul_iff_left (hi.mul hf).ne_zero]

lemma direct_kernel (hi : I.Monic) (hf : f.Monic) (hg : G.Monic)
    (hj : z = (G*f).natDegree+j) (Z : F[X]) :
    long F z (G*f) I (I*f*Z) = indicators G j Z := by
  have hm := hg.mul hf
  rw [long,indic_sum,sum_boole]
  apply congrArg (Nat.cast : ℕ → ℝ)
  symm
  refine card_bij' (fun J _ => G*f*J) (fun P _ => P/(G*f)) ?_ ?_ ?_ ?_
  · intro J hJ
    obtain ⟨hm',hd⟩ := mem_filter.mp hJ
    obtain ⟨hj',he⟩ := mem_monics.mp hm'
    exact mem_filter.mpr ⟨mem_monics.mpr ⟨hm.mul hj',by rw [hm.natDegree_mul hj',he,hj]⟩,
      dvd_mul_right _ _,(scaled_iff hi hf G J Z).mpr hd⟩
  · intro P hp
    obtain ⟨hp,hf',hd⟩ := mem_filter.mp hp
    obtain ⟨hm',he⟩ := mem_monics.mp hp
    obtain ⟨hq,hp',_⟩ := div_monic_of_mem_monicDivisors hm'
      ((mem_monicDivisors_iff hm'.ne_zero).mpr ⟨hm,hf'⟩)
    have hn := congrArg natDegree hp'
    rw [hm.natDegree_mul hq,he,hj] at hn
    exact mem_filter.mpr ⟨mem_monics.mpr ⟨hq,Nat.add_left_cancel hn⟩,
      (scaled_iff hi hf _ _ _).mp (by rw [hp'];exact hd)⟩
  · intro J hJ
    exact mul_left_cancel₀ hm.ne_zero (EuclideanDomain.mul_div_cancel' hm.ne_zero
      (dvd_mul_right _ _))
  exact fun P hp => EuclideanDomain.mul_div_cancel' hm.ne_zero (mem_filter.mp hp).2.1

lemma direct_large (hz : z < (G*f).natDegree) (I Z : F[X]) :
    long F z (G*f) I (I*f*Z) = 0 := by
  rw [long,Nat.cast_eq_zero,card_eq_zero]
  refine eq_empty_of_forall_notMem fun P hp => ?_
  obtain ⟨hp,hf',_⟩ := mem_filter.mp hp
  obtain ⟨hm,he⟩ := mem_monics.mp hp
  exact not_le.mpr hz (he ▸ natDegree_le_of_dvd hf' hm.ne_zero)

lemma indirect_kernel (hi : I.Monic) (hf : f.Monic) (G Z : F[X]) (z : ℕ) :
    flipped z (G*f) I (I*f*Z) =
      if z ≤ f.natDegree+Z.natDegree ∧ Z ≠ 0 then
        indicators G (f.natDegree+Z.natDegree-z) Z else 0 := by
  by_cases hz : Z = 0
  · simp [hz,flipped]
  have ht := mul_ne_zero (hi.mul hf).ne_zero hz
  unfold flipped
  rw [natDegree_mul (hi.mul hf).ne_zero hz,hi.natDegree_mul hf]
  have he : z+I.natDegree ≤ I.natDegree+f.natDegree+Z.natDegree ↔
      z ≤ f.natDegree+Z.natDegree := by omega
  simp only [he,ht,hz,ne_eq,not_false_eq_true,and_true]
  split
  · rw [show I.natDegree+f.natDegree+Z.natDegree-(z+I.natDegree) =
      f.natDegree+Z.natDegree-z by omega,indic_sum,sum_boole]
    apply congrArg (Nat.cast : ℕ → ℝ)
    apply congrArg Finset.card
    unfold short
    refine filter_congr fun J _ => ?_
    rw [show J*(I*(G*f))=G*f*J*I by ring,scaled_iff hi hf]
  rfl


variable {w : Cut F} {h : Split L a b w}

def shorter (G f : F[X]) (z : ℕ) (Z : F[X]) :=
  if z ≤ f.natDegree+Z.natDegree ∧ Z ≠ 0 then
    indicators G (f.natDegree+Z.natDegree-z) Z else 0

lemma part_long (p : Parameters h D A R) (hs : L.S ≠ 0)
    (hn : z = i+h.left.natDegree) (hn' : z = j+h.right.natDegree)
    (hg : G.Monic) (hl : z = (G*factor w).natDegree+l) :
    partSum D z z 0 (long F) L a b A R w G =
      ∑ x : V F i, ∑ y : V F j, indicators G l (Coordinates p x.val y.val) := by
  rw [part_change p hs hn hn']
  simp only [direct_kernel h.im h.factor_monic hg hl,Nat.add_zero,pow_zero,mul_one]

lemma part_short (p : Parameters h D A R) (hs : L.S ≠ 0)
    (hn : n = i+h.left.natDegree) (hn' : n = j+h.right.natDegree) (G : F[X]) (z H : ℕ) :
    partSum D z n H flipped L a b A R w G =
    (∑ x : V F i, ∑ y : V F j, shorter G (factor w) z (Coordinates p x.val y.val)) *
      (Fintype.card F:ℝ)^(H+H) := by
  rw [part_change p hs hn hn']
  simp only [indirect_kernel h.im h.factor_monic,shorter]

end DswBreach.Switch
end
end

/- QuadMean -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}


structure Quad (F : Type) [Field F] where
  S : F[X]
  U : F[X]
  V' : F[X]
  T : F[X]

namespace Quad
variable (Q : Quad F)

def det := Q.U*Q.V'-Q.S*Q.T
def eval (x y : F[X]) := Q.T+Q.V'*x+(Q.U+Q.S*x)*y
def hit (P x y : F[X]) : ℝ := if P ∣ Q.eval x y then 1 else 0
def mass (P : F[X]) := density P Q.S Q.U Q.V' Q.T
def bias (G : F[X]) (l : ℕ) := densityMean G Q.S Q.U Q.V' Q.T l / (Fintype.card F:ℝ)^G.natDegree
def raw (G : F[X]) (l : ℕ) (x y : F[X]) := indicators G l (Q.eval x y)
def boxSum (G : F[X]) (l i j : ℕ) :=
  ∑ x : V F i, ∑ y : V F j, Q.raw G l x.val y.val

omit [Fintype F] in
lemma transport (P x y s t : F[X]) (hx : P ∣ x-s) (hy : P ∣ y-t) :
    Q.hit P x y = Q.hit P s t := by
  have hd : P ∣ Q.eval x y - Q.eval s t := by
    rw [show Q.eval x y - Q.eval s t =
      (Q.V'+Q.S*y)*(x-s)+(Q.U+Q.S*s)*(y-t) by unfold eval;ring]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)
  have he : P ∣ Q.eval x y ↔ P ∣ Q.eval s t :=
    ⟨fun h => by simpa using dvd_sub h hd, fun h => by simpa using dvd_add hd h⟩
  simp only [hit,he]

lemma line_eq (P x : F[X]) :
    (∑ y : V F P.natDegree, Q.hit P x y.val) = linCount P (Q.U+Q.S*x) (-(Q.T+Q.V'*x)) := by
  rw [linCount,← sum_boole]
  refine sum_congr rfl fun y _ => ?_
  rw [show -(Q.T+Q.V'*x)-(Q.U+Q.S*x)*y.val = -Q.eval x y.val by unfold eval;ring]
  simp only [hit,dvd_neg]

lemma mass_mean (P : F[X]) :
    mean P.natDegree (fun x => mean P.natDegree (Q.hit P x)) =
      Q.mass P / (Fintype.card F:ℝ)^P.natDegree := by
  simp only [mass,density,mean,Q.line_eq,← sum_div]

lemma local_mean (hp : P.Monic) (hi : P.natDegree ≤ i) (hj : P.natDegree ≤ j) :
    (∑ x : V F i, ∑ y : V F j, Q.hit P x.val y.val) / (Fintype.card F:ℝ)^(i+j) =
      Q.mass P / (Fintype.card F:ℝ)^P.natDegree := by
  have he (x : F[X]) : mean j (Q.hit P x) = mean P.natDegree (Q.hit P x) :=
    periodic_mean hp hj (fun y t h => Q.transport P x y x t (by simp) h)
  have hh : Periodic P (fun x => mean P.natDegree (Q.hit P x)) := by
    intro x s hx
    exact congrArg (mean P.natDegree) (funext fun y => Q.transport P x y s y hx (by simp))
  rw [← Q.mass_mean,← periodic_mean hp hi hh]
  simp_rw [← he]
  simp only [mean,← sum_div,pow_add]
  ring

lemma box_mean (hg : G.Monic) (hi : G.natDegree+l ≤ i) (hj : G.natDegree+l ≤ j) :
    Q.boxSum G l i j / (Fintype.card F:ℝ)^(i+j) = Q.bias G l := by
  have h (J : M F l) := hg.natDegree_mul J.property.1 |>.trans
    (congrArg (G.natDegree+·) J.property.2)
  simp only [boxSum,raw,indicators,bias,densityMean]
  simp_rw [sum_comm (s := univ) (t := (univ : Finset (M F l)))]
  rw [sum_div,sum_div (s := (univ : Finset (M F l))),sum_div]
  refine sum_congr rfl fun J _ => ?_
  have he := Q.local_mean (hg.mul J.property.1) ((h J).le.trans hi) ((h J).le.trans hj)
  rw [h J,pow_add _ G.natDegree] at he
  exact he.trans (by unfold mass; ring)


lemma box_scaled (hg : G.Monic) (hi : G.natDegree+l ≤ i) (hj : G.natDegree+l ≤ j) :
    Q.boxSum G l i j = (Fintype.card F:ℝ)^(i+j) * Q.bias G l := by
  rw [mul_comm]
  exact (div_eq_iff (by positivity)).mp (Q.box_mean hg hi hj)

lemma bias_stable (hg : G.Monic) (hd : Q.det ≠ 0) (hij : i ≤ j)
    (hr : R ≠ 0) (hs : ∀ A, A ∣ Q.S → A ∣ Q.U → A ∣ R) :
    |Q.bias G i - Q.bias G j| ≤
      ((monicDivisors Q.det).card:ℝ) * (Fintype.card F:ℝ)^R.natDegree *
      (((G.natDegree+j:ℕ):ℝ)+1) / (Fintype.card F:ℝ)^(G.natDegree+i) := by
  rw [bias,bias,← sub_div,abs_div,abs_of_nonneg (by positivity :
    0 ≤ (Fintype.card F:ℝ)^G.natDegree)]
  refine (div_le_div_of_nonneg_right (densityMean_change hg hd hij hr hs) (by positivity)).trans_eq ?_
  rw [pow_add]
  unfold det
  ring

def shift (A B : F[X]) : Quad F where
  S := Q.S
  U := Q.U+Q.S*A
  V' := Q.V'+Q.S*B
  T := Q.eval A B

omit [Fintype F] in
lemma shift_eval (A B x y : F[X]) : (Q.shift A B).eval x y = Q.eval (A+x) (B+y) := by
  unfold shift eval
  ring



lemma shift_mass (hp : P.Monic) (A B : F[X]) :
    (Q.shift A B).mass P = Q.mass P := by
  have he (x : F[X]) : mean P.natDegree ((Q.shift A B).hit P x) =
      mean P.natDegree (Q.hit P (A+x)) := by
    have h := local_sum hp isCoprime_one_right (f := Q.hit P (A+x))
      (fun y t h => Q.transport P _ _ _ _ (by simp) h) B
    simpa only [mean,hit,shift_eval,one_mul] using
      congrArg (· / (Fintype.card F:ℝ)^P.natDegree) h
  have hf := local_sum hp isCoprime_one_right (f := fun x => mean P.natDegree (Q.hit P x))
    (fun x s h => congrArg (mean P.natDegree)
      (funext fun y => Q.transport P x y s y h (by simp))) A
  have hg : mean P.natDegree (fun x => mean P.natDegree ((Q.shift A B).hit P x)) =
      mean P.natDegree (fun x => mean P.natDegree (Q.hit P x)) := by
    simp_rw [he]
    simpa only [one_mul,mean] using congrArg (· / (Fintype.card F:ℝ)^P.natDegree) hf
  rw [mass_mean,mass_mean] at hg
  exact (div_left_inj₀ (by positivity : (Fintype.card F:ℝ)^P.natDegree ≠ 0)).mp hg

lemma shift_bias (hg : G.Monic) (A B : F[X]) (l : ℕ) :
    (Q.shift A B).bias G l = Q.bias G l := by
  unfold bias densityMean
  apply congrArg (· / (Fintype.card F:ℝ)^G.natDegree)
  apply congrArg (· / (Fintype.card F:ℝ)^l)
  exact sum_congr rfl fun J _ => Q.shift_mass (hg.mul J.property.1) A B

end Quad
end DswBreach.Switch
end
end

/- Transform -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Parameters
variable (p : Parameters h D A R)

def quad : Quad F where
  S := -D^2 * h.adj.N.S
  U := -D*(h.adj.N.u*h.u+h.adj.N.S*p.E)
  V' := D*(h.adj.N.v*h.v+h.adj.N.S*p.Y)
  T := h.adj.N.value h.u h.v p.E p.Y

lemma value (x y : F[X]) : p.quad.eval x y = Coordinates p x y := by
  unfold quad Quad.eval Coordinates Form.value
  ring

lemma determinant : p.quad.det = -D^2*h.u*h.v := by
  have he := h.adj.N.product h.u h.v p.E p.Y
  unfold quad Quad.det
  dsimp
  linear_combination -D^2*he

lemma det_ne (hd : D.Monic) (ha : a ≠ 0) (hb : b ≠ 0) : p.quad.det ≠ 0 := by
  rw [p.determinant]
  refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hd.ne_zero)) ?_) ?_
  · exact fun h' => ha (h.au.trans (by rw [h',mul_zero]))
  exact fun h' => hb (h.bv.trans (by rw [h',mul_zero]))

lemma full (hs : L.S ≠ 0) (hg : G.Monic)
    (hl : z = (G*factor w).natDegree+l) :
    partSum D z z 0 (long F) L a b A R w G =
      (Fintype.card F:ℝ)^((z-h.left.natDegree)+(z-h.right.natDegree))*p.quad.bias G l := by
  have h1 := natDegree_le_of_dvd h.left_dvd h.factor_monic.ne_zero
  have h2 := natDegree_le_of_dvd h.right_dvd h.factor_monic.ne_zero
  have h3 := hl
  rw [hg.natDegree_mul h.factor_monic] at h3
  rw [part_long p hs (Nat.sub_add_cancel (by omega : h.left.natDegree ≤ z)).symm
    (Nat.sub_add_cancel (by omega : h.right.natDegree ≤ z)).symm hg hl]
  rw [← Quad.box_scaled (i := z-h.left.natDegree) (j := z-h.right.natDegree) p.quad hg
    (by omega) (by omega)]
  simp only [Quad.boxSum,Quad.raw,value]

def sumShort (G : F[X]) (z i j : ℕ) :=
  ∑ x : V F i, ∑ y : V F j, shorter G (factor w) z (p.quad.eval x.val y.val)

lemma variance (hs : L.S ≠ 0) (hg : G.Monic)
    (hl : z = (G*factor w).natDegree+l) (hn : n+H = z)
    (hi : n = i+h.left.natDegree) (hj : n = j+h.right.natDegree) :
    difference D z n H L a b A R w G =
      (p.sumShort G z i j - (Fintype.card F:ℝ)^(i+j)*p.quad.bias G l) *
        (Fintype.card F:ℝ)^(H+H) := by
  rw [difference,part_short p hs hi hj,p.full hs hg hl]
  rw [show (z-h.left.natDegree)+(z-h.right.natDegree) = i+j+(H+H) by omega,
      pow_add _ (i+j)]
  simp only [sumShort,value]
  ring

end Parameters
end DswBreach.Switch
end
end

/- DegreeFiber -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Quad
variable (Q : Quad F)

lemma span_bound (T : Finset (V F i)) (h : ∀ x ∈ T, ∀ y ∈ T, x.val-y.val ∈ V F d) :
    T.card ≤ Fintype.card F^d := by
  rcases T.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  rw [← card_V,← card_univ]
  refine card_le_card_of_injOn (fun y => if hy : y ∈ T then
    (⟨y.val-x.val,h y hy x hx⟩ : V F d) else 0) (fun _ _ => mem_univ _) ?_
  intro y hy z hz he
  change y ∈ T at hy
  change z ∈ T at hz
  simp only [dite_eq_left hy,dite_eq_left hz] at he
  exact Subtype.ext (sub_left_injective (congrArg Subtype.val he))

lemma linear_bound (hs : S ≠ 0) (A : F[X]) (i d : ℕ) :
    ((univ : Finset (V F i)).filter (fun x => A+S*x.val ∈ V F d)).card ≤
      Fintype.card F^(d-S.natDegree) := by
  refine span_bound _ fun x hx y hy => (mul_short_iff hs _ d).mp ?_
  have hh := (V F d).sub_mem (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rwa [add_sub_add_left_eq_sub,← mul_sub] at hh

def rank (i : ℕ) (x : F[X]) :=
  if Q.U+Q.S*x = 0 then 0 else min i ((Q.U+Q.S*x).natDegree+1-Q.S.natDegree)

omit [Fintype F] in
lemma rank_le (i : ℕ) (x : F[X]) : Q.rank i x ≤ i := by
  unfold rank
  split <;> omega

omit [Fintype F] in
lemma rank_pos {x : F[X]} (hx : 0 < Q.rank i x) :
    Q.U+Q.S*x ≠ 0 ∧ Q.S.natDegree+Q.rank i x ≤ (Q.U+Q.S*x).natDegree+1 := by
  unfold rank at hx ⊢
  split <;> simp_all
  omega

omit [Fintype F] in
lemma rank_small {x : F[X]} (hx : Q.rank i x < i) :
    Q.U+Q.S*x ∈ V F (Q.S.natDegree+Q.rank i x) := by
  unfold rank at hx ⊢
  split
  · rename_i he
    rw [he]
    exact Submodule.zero_mem _
  · rename_i he
    rw [ite_eq_right he] at hx
    rw [mem_lt_iff he]
    omega

def group (i r : ℕ) := (univ : Finset (V F i)).filter fun x => Q.rank i x.val = r

lemma group_bound (hs : Q.S ≠ 0) (i r : ℕ) :
    (Q.group i r).card ≤ Fintype.card F^r := by
  by_cases hr : r < i
  · apply le_trans _ ((linear_bound hs Q.U i (Q.S.natDegree+r)).trans_eq
      (by rw [Nat.add_sub_cancel_left]))
    apply card_le_card
    intro x hx
    have h := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← h]
    exact Q.rank_small (h ▸ hr)
  exact (card_le_univ _).trans (by rw [card_V];exact Nat.pow_le_pow_right Fintype.card_pos (by omega))

def low (j d : ℕ) (x : F[X]) :=
  (univ : Finset (V F j)).filter fun y => Q.eval x y.val ∈ V F d

lemma low_bound (x : F[X]) (i j d : ℕ) :
    (Q.low j d x).card ≤ Fintype.card F^(max i (max j (d+1-Q.S.natDegree))-Q.rank i x) := by
  by_cases he : Q.rank i x = 0
  · rw [he,Nat.sub_zero]
    exact (card_le_univ _).trans (by rw [card_V];exact Nat.pow_le_pow_right Fintype.card_pos (by omega))
  obtain ⟨hn,hp⟩ := Q.rank_pos (Nat.pos_of_ne_zero he)
  exact (linear_bound hn (Q.T+Q.V'*x) j d).trans
    (Nat.pow_le_pow_right Fintype.card_pos (by omega))


def lows (i j d : ℕ) := (univ : Finset (V F i × V F j)).filter
  (fun e => Q.eval e.1.val e.2.val ∈ V F d)

lemma lows_eq (i j d : ℕ) :
    (Q.lows i j d).card = ∑ x : V F i, (Q.low j d x.val).card := by
  rw [← Nat.cast_inj (R := ℝ),Nat.cast_sum]
  simp only [lows,low,← sum_boole,Fintype.sum_prod_type]

lemma low_degree (hs : Q.S ≠ 0) (i j d : ℕ) :
    (Q.lows i j d).card ≤ (i+1)*Fintype.card F^(max i (max j (d+1-Q.S.natDegree))) := by
  let n := max i (max j (d+1-Q.S.natDegree))
  have h : Set.MapsTo (fun x : V F i => Q.rank i x.val)
      (univ : Finset (V F i)) (range (i+1)) :=
    fun x _ => mem_range.mpr (Nat.lt_succ_of_le (Q.rank_le _ _))
  rw [lows_eq,← sum_fiberwise_of_maps_to h]
  refine le_trans (sum_le_card_nsmul _ _ (Fintype.card F^n) ?_) (by
    rw [card_range,smul_eq_mul])
  intro r hr
  have h1 : r ≤ n := (Nat.le_of_lt_succ (mem_range.mp hr)).trans (le_max_left ..)
  have h2 := Q.group_bound hs i r
  refine le_trans (sum_le_card_nsmul _ _ (Fintype.card F^(n-r)) ?_) ?_
  · intro x hx
    exact (Q.low_bound x.val i j d).trans_eq (by rw [(mem_filter.mp hx).2])
  rw [smul_eq_mul]
  exact (Nat.mul_le_mul_right _ h2).trans_eq (by rw [← pow_add,Nat.add_sub_of_le h1])

end Quad
end DswBreach.Switch
end
end

/- BiasBound -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}

namespace Quad
variable (Q : Quad F)


lemma raw_zero (G x y : F[X]) : Q.raw G 0 x y ∈ Set.Icc (0:ℝ) 1 := by
  unfold raw indicators
  refine ⟨sum_nonneg fun _ _ => by split <;> simp,?_⟩
  refine (sum_le_card_nsmul _ _ (1:ℝ) (fun _ _ => by split <;> simp)).trans ?_
  rw [card_univ,card_M,pow_zero,one_smul]

lemma first_bias (hg : G.Monic) : |Q.bias G 0| ≤ 1 := by
  have hi : G.natDegree+0 ≤ G.natDegree := by omega
  rw [← Q.box_mean hg hi hi,abs_div,abs_of_nonneg (by positivity :
    0 ≤ (Fintype.card F:ℝ)^(G.natDegree+G.natDegree))]
  refine (div_le_iff₀ (by positivity)).mpr ?_
  unfold boxSum
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply le_trans (b := ∑ _ : V F G.natDegree, ∑ _ : V F G.natDegree, (1:ℝ))
  · refine sum_le_sum fun x _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => ?_)
    have h := Q.raw_zero G x.val y.val
    rw [abs_of_nonneg h.1]
    exact h.2
  simp [card_V,pow_add]

def allowance (G R : F[X]) (n : ℕ) :=
  ((monicDivisors Q.det).card:ℝ) * (Fintype.card F:ℝ)^R.natDegree *
    (((G.natDegree+n:ℕ):ℝ)+1) + 1

lemma allowance_pos (G R : F[X]) (n : ℕ) : 0 < Q.allowance G R n := by
  unfold allowance
  positivity

lemma bias_regular (hg : G.Monic) (hd : Q.det ≠ 0) (hr : R ≠ 0)
    (hs : ∀ A, A ∣ Q.S → A ∣ Q.U → A ∣ R) (hi : i ≤ n) (hj : j ≤ n) :
    |Q.bias G i-Q.bias G j| ≤ Q.allowance G R n / (Fintype.card F:ℝ)^(min i j) := by
  wlog h : i ≤ j generalizing i j
  · rw [abs_sub_comm,min_comm]
    exact this hj hi (by omega)
  have hq : 1 ≤ (Fintype.card F:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  rw [min_eq_left h]
  refine (Q.bias_stable hg hd h hr hs).trans ?_
  unfold allowance
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hq (Nat.le_add_left i G.natDegree)))
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (Nat.cast_le.mpr (Nat.add_le_add_left hj _)) _) (by positivity)

lemma bias_bound (hg : G.Monic) (hd : Q.det ≠ 0) (hr : R ≠ 0)
    (hs : ∀ A, A ∣ Q.S → A ∣ Q.U → A ∣ R) (hi : i ≤ n) :
    |Q.bias G i| ≤ Q.allowance G R n := by
  have hq : 1 ≤ (Fintype.card F:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  rw [allowance]
  apply le_trans (b := |Q.bias G i-Q.bias G 0| + |Q.bias G 0|)
  · simpa using abs_add_le (Q.bias G i-Q.bias G 0) (Q.bias G 0)
  rw [abs_sub_comm]
  apply add_le_add _ (Q.first_bias hg)
  refine (Q.bias_stable hg hd (Nat.zero_le i) hr hs).trans ?_
  apply le_trans (div_le_self (by positivity) (one_le_pow₀ hq))
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (Nat.cast_le.mpr (Nat.add_le_add_left hi _)) _) (by positivity)

end Quad
end DswBreach.Switch
end
end

/- HeightSlices -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}

namespace Quad
variable (Q : Quad F)


abbrev Point (F : Type) [Field F] (i j : ℕ) := V F i × V F j

def atPoint (e : Point F i j) := Q.eval e.1.val e.2.val

def band (i j d : ℕ) :=
  (univ : Finset (Point F i j)).filter fun e =>
    Q.atPoint e ≠ 0 ∧ (Q.atPoint e).natDegree = d

def height (i j d n : ℕ) := ∀ e : Point F i j, Q.atPoint e ∈ V F (d+n+1)

lemma band_sub (i j d : ℕ) : Q.band i j d ⊆ Q.lows i j (d+1) := by
  intro e he
  obtain ⟨hm,hn,h⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hm,(mem_lt_iff hn).mpr (by rw [h];omega)⟩

lemma band_fiber (h : Q.height i j d n) (f : Point F i j → ℝ) :
    (∑ e, f e) = (∑ e ∈ Q.lows i j d, f e) +
      ∑ t ∈ range (n+1), ∑ e ∈ Q.band i j (d+t), f e := by
  have hh (e : Point F i j) (he : ¬ Q.atPoint e ∈ V F d) :
      Q.atPoint e ≠ 0 ∧ d ≤ (Q.atPoint e).natDegree ∧ (Q.atPoint e).natDegree ≤ d+n := by
    have hn : Q.atPoint e ≠ 0 := fun he' => he (he'.symm ▸ (V F d).zero_mem)
    exact ⟨hn,le_of_not_gt fun h' => he ((mem_lt_iff hn).mpr h'),
      Nat.le_of_lt_succ ((mem_lt_iff hn).mp (h e))⟩
  rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun e => Q.atPoint e ∈ V F d) f]
  apply congrArg (_ + ·)
  let S := (univ : Finset (Point F i j)).filter fun e => Q.atPoint e ∉ V F d
  have hm : Set.MapsTo (fun e : Point F i j => (Q.atPoint e).natDegree-d) S
      (range (n+1)) := by
    intro e he
    have h' := hh e (mem_filter.mp he).2
    exact mem_range.mpr (by dsimp;omega)
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun t _ => sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [S,band,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨he,ht⟩ => ⟨(hh e he).1,by have := hh e he;omega⟩,
    fun ⟨he,ht⟩ => ⟨fun h' => by have := (mem_lt_iff he).mp h';omega,by omega⟩⟩

def deviationAt (G : F[X]) (d l : ℕ) (e : Point F i j) :=
  (if d ≤ (Q.atPoint e).natDegree ∧ Q.atPoint e ≠ 0 then
    Q.raw G ((Q.atPoint e).natDegree-d) e.1.val e.2.val else 0) - Q.bias G l

lemma dev_low (G : F[X]) (l : ℕ) {e : Point F i j} (he : e ∈ Q.lows i j d) :
    Q.deviationAt G d l e = -Q.bias G l := by
  have hn : ¬ (d ≤ (Q.atPoint e).natDegree ∧ Q.atPoint e ≠ 0) :=
    fun h => (not_lt_of_ge h.1) ((mem_lt_iff h.2).mp (mem_filter.mp he).2)
  rw [deviationAt,ite_eq_right hn,zero_sub]

lemma dev_band (G : F[X]) (l : ℕ) {e : Point F i j} (he : e ∈ Q.band i j (d+k)) :
    Q.deviationAt G d l e = Q.raw G k e.1.val e.2.val - Q.bias G k +
      (Q.bias G k - Q.bias G l) := by
  obtain ⟨_,hn,ht⟩ := mem_filter.mp he
  rw [deviationAt,ite_eq_left ⟨ht.symm ▸ Nat.le_add_right _ _,hn⟩,ht,
    Nat.add_sub_cancel_left]
  ring


def osc (G : F[X]) (i j d t : ℕ) :=
  ∑ e ∈ Q.band i j (d+t), (Q.raw G t e.1.val e.2.val - Q.bias G t)

def high (G : F[X]) (i j d n : ℕ) :=
  ∑ t ∈ range (n+1), Q.osc G i j d t

def central (G : F[X]) (i j d l n : ℕ) :=
  (Q.lows i j d).card * (-Q.bias G l) +
    ∑ t ∈ range (n+1), ((Q.band i j (d+t)).card:ℝ) * (Q.bias G t-Q.bias G l)

lemma break_sum (h : Q.height i j d n) (G : F[X]) (l : ℕ) :
    (∑ e : Point F i j, Q.deviationAt G d l e) =
      Q.high G i j d n + Q.central G i j d l n := by
  rw [band_fiber Q h,central,high,add_left_comm,← sum_add_distrib]
  apply congrArg₂ (· + ·)
  · rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun _ he => Q.dev_low G l he
  refine sum_congr rfl fun t _ => ?_
  rw [osc,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  exact sum_congr rfl fun _ he => Q.dev_band G l he

lemma dev_sum (h : Q.height i j d n) (G f : F[X]) (hz : z = f.natDegree+d) (l : ℕ) :
    (∑ x : V F i, ∑ y : V F j, shorter G f z (Q.eval x.val y.val)) -
    (Fintype.card F:ℝ)^(i+j)*Q.bias G l = Q.high G i j d n + Q.central G i j d l n := by
  rw [← Q.break_sum h]
  simp only [deviationAt,atPoint,sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_prod,card_V,← pow_add,Nat.cast_pow]
  apply congrArg (· - _)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [shorter,raw,hz,Nat.add_le_add_iff_left,Nat.add_sub_add_left]
  split <;> rename_i h' <;> simp [h']

end Quad
end DswBreach.Switch
end
end

/- Central -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}

namespace Quad
variable (Q : Quad F)


variable {η t : ℕ}

lemma low_cap (hs : Q.S ≠ 0) (hi : η ≤ i) (hj : η ≤ j)
    (hk : d+1+η ≤ Q.S.natDegree+i+j) :
    ((Q.lows i j d).card:ℝ) ≤ ((i:ℝ)+1)*(Fintype.card F:ℝ)^(i+j-η) := by
  exact_mod_cast (Q.low_degree hs i j d).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos (by omega :
      max i (max j (d+1-Q.S.natDegree)) ≤ i+j-η)))

lemma band_cap (hs : Q.S ≠ 0) (hi : η ≤ i) (hj : η ≤ j) (hl : η ≤ l)
    (hk : d+2+η ≤ Q.S.natDegree+i+j) (t : ℕ) :
    ((Q.band i j (d+t)).card:ℝ) ≤
      ((i:ℝ)+1)*(Fintype.card F:ℝ)^(i+j-η+min t l) := by
  by_cases ht : t < η
  · have hn := Q.low_cap (η := η-t) (i := i) (j := j) (d := d+t+1)
      hs (by omega) (by omega) (by omega)
    rw [show i+j-(η-t)=i+j-η+min t l by omega] at hn
    exact le_trans (Nat.cast_le.mpr (card_le_card (Q.band_sub ..))) hn
  have h : (Q.band i j (d+t)).card ≤ Fintype.card F^(i+j) := by
    simpa [Point,card_V,pow_add] using card_le_univ (Q.band i j (d+t))
  have hq : 1 ≤ (Fintype.card F:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  exact le_trans (show ((Q.band i j (d+t)).card:ℝ) ≤ (Fintype.card F:ℝ)^(i+j) by exact_mod_cast h)
    ((pow_le_pow_right₀ hq (by omega : i+j ≤ i+j-η+min t l)).trans
      (le_mul_of_one_le_left (by positivity) (by simp)))

lemma band_main (hs : Q.S ≠ 0) (hi : η ≤ i) (hj : η ≤ j) (hl : η ≤ l)
    (hk : d+2+η ≤ Q.S.natDegree+i+j) (hg : G.Monic) (hd : Q.det ≠ 0)
    (hr : R ≠ 0) (hc : ∀ A, A ∣ Q.S → A ∣ Q.U → A ∣ R) (ht : t ≤ n) (hn : l ≤ n) :
    |((Q.band i j (d+t)).card:ℝ)*(Q.bias G t-Q.bias G l)| ≤
      ((i:ℝ)+1)*(Fintype.card F:ℝ)^(i+j-η)*Q.allowance G R n := by
  rw [abs_mul,Nat.abs_cast]
  apply le_trans (mul_le_mul (Q.band_cap hs hi hj hl hk t) (Q.bias_regular hg hd hr hc ht hn)
    (abs_nonneg _) (by positivity))
  rw [pow_add _ (i+j-η)]
  exact le_of_eq (by field_simp)

theorem central_le (hs : Q.S ≠ 0) (hi : η ≤ i) (hj : η ≤ j) (hl : η ≤ l)
    (hk : d+2+η ≤ Q.S.natDegree+i+j) (hg : G.Monic) (hd : Q.det ≠ 0)
    (hr : R ≠ 0) (hc : ∀ A, A ∣ Q.S → A ∣ Q.U → A ∣ R) (hn : l ≤ n) :
    |Q.central G i j d l n| ≤ ((n:ℝ)+2)*
      (((i:ℝ)+1)*(Fintype.card F:ℝ)^(i+j-η)*Q.allowance G R n) := by
  let c := ((i:ℝ)+1)*(Fintype.card F:ℝ)^(i+j-η)*Q.allowance G R n
  rw [central]
  apply le_trans (b := c+((n:ℝ)+1)*c) _ (le_of_eq (by unfold c;ring))
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,Nat.abs_cast,abs_neg]
    exact mul_le_mul (Q.low_cap hs hi hj (by omega)) (Q.bias_bound hg hd hr hc hn)
      (abs_nonneg _) (by positivity)
  refine (abs_sum_le_sum_abs ..).trans ?_
  exact (sum_le_card_nsmul _ _ c (fun t ht => Q.band_main hs hi hj hl hk hg hd hr hc
    (Nat.le_of_lt_succ (mem_range.mp ht)) hn)).trans_eq (by simp)

end Quad
end DswBreach.Switch
end
end

/- Stationary -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}

namespace Quad
variable (Q : Quad F)


variable {a₀ b₀ t : ℕ}

def Stable (i j a₀ b₀ d : ℕ) :=
  ∀ (x : V F i) (y : V F j) (u : V F a₀) (v : V F b₀),
    Q.eval (x.val+u.val) (y.val+v.val) - Q.eval x.val y.val ∈ V F d

omit [Fintype F] in
lemma stable (ha : a₀ ≤ i) (ht : a₀+m ≤ d) (hu : b₀+k ≤ d)
    (hU : Q.U ∈ V F (k+1)) (hV : Q.V' ∈ V F (m+1))
    (hS : Q.S.natDegree+j ≤ m+1) (hT : Q.S.natDegree+i ≤ k+1) :
    Q.Stable i j a₀ b₀ d := by
  intro x y u v
  have hs : Q.S ∈ V F (Q.S.natDegree+1) := by
    by_cases h : Q.S = 0
    · rw [h];exact (V F _).zero_mem
    exact (mem_lt_iff h).mpr (by omega)
  have hm : Q.V'+Q.S*y.val ∈ V F (m+1) :=
    (V F _).add_mem hV (LT_mono hS (mul_mem_LT _ _ _ _ hs y.property))
  have hn : Q.U+Q.S*(x.val+u.val) ∈ V F (k+1) :=
    (V F _).add_mem hU (LT_mono hT (mul_mem_LT _ _ _ _ hs
      ((V F i).add_mem x.property (LT_mono ha u.property))))
  have he : Q.eval (x.val+u.val) (y.val+v.val) - Q.eval x.val y.val =
      (Q.V'+Q.S*y.val)*u.val + (Q.U+Q.S*(x.val+u.val))*v.val := by unfold eval;ring
  rw [he]
  exact (V F _).add_mem (LT_mono (by omega) (mul_mem_LT _ _ _ _ hm u.property))
    (LT_mono (by omega) (mul_mem_LT _ _ _ _ hn v.property))

omit [Fintype F] in
lemma same_height {Y Z : F[X]} (he : Y-Z ∈ V F d) :
    (Y ≠ 0 ∧ Y.natDegree=d) ↔ (Z ≠ 0 ∧ Z.natDegree=d) := by
  have h (Z : F[X]) : (Z ≠ 0 ∧ Z.natDegree=d) ↔ Z ∈ V F (d+1) ∧ Z ∉ V F d := by
    by_cases hn : Z = 0
    · simp [hn]
    rw [mem_lt_iff hn,mem_lt_iff hn]
    exact ⟨fun h => by omega,fun h => ⟨hn,by omega⟩⟩
  have e (d : ℕ) (h : Y-Z ∈ V F d) : Y ∈ V F d ↔ Z ∈ V F d :=
    ⟨fun hy => by simpa using (V F d).sub_mem hy h,
      fun hz => by simpa using (V F d).add_mem h hz⟩
  simp only [h,e d he,e (d+1) (LT_mono d.le_succ he)]

def move (ha : a₀ ≤ i) (hb : b₀ ≤ j) (u : V F a₀) (v : V F b₀)
    (e : Point F i j) : Point F i j :=
  (e.1+⟨u.val,LT_mono ha u.property⟩,e.2+⟨v.val,LT_mono hb v.property⟩)

lemma move_image (ha : a₀ ≤ i) (hb : b₀ ≤ j) (h : Q.Stable i j a₀ b₀ d)
    (u : V F a₀) (v : V F b₀) :
    (Q.band i j d).image (move ha hb u v) = Q.band i j d := by
  have hi : Function.Injective (move ha hb u v) :=
    fun _ _ e => Prod.ext (add_right_cancel (Prod.mk.inj e).1) (add_right_cancel (Prod.mk.inj e).2)
  refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_)
    (card_image_of_injective _ hi).ge
  intro e he
  exact mem_filter.mpr ⟨mem_univ _,(same_height (h e.1 e.2 u v)).mpr (mem_filter.mp he).2⟩

lemma move_sum (ha : a₀ ≤ i) (hb : b₀ ≤ j) (h : Q.Stable i j a₀ b₀ d)
    (u : V F a₀) (v : V F b₀) (f : F[X] → F[X] → ℝ) :
    (∑ e ∈ Q.band i j d, f (e.1.val+u.val) (e.2.val+v.val)) =
      ∑ e ∈ Q.band i j d, f e.1.val e.2.val := by
  have hi : Function.Injective (move ha hb u v) :=
    fun _ _ e => Prod.ext (add_right_cancel (Prod.mk.inj e).1) (add_right_cancel (Prod.mk.inj e).2)
  conv_rhs => rw [← Q.move_image ha hb h u v,sum_image hi.injOn]
  rfl


def fluct (G : F[X]) (l i j : ℕ) :=
  Q.boxSum G l i j - (Fintype.card F:ℝ)^(i+j)*Q.bias G l

lemma shift_fluct (hg : G.Monic) (A R : F[X]) (l i j : ℕ) :
    (Q.shift A R).fluct G l i j =
      ∑ x : V F i, ∑ y : V F j, (Q.raw G l (A+x.val) (R+y.val)-Q.bias G l) := by
  rw [fluct,shift_bias Q hg]
  simp only [boxSum,raw,shift_eval,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
    card_V,Nat.cast_pow,pow_add,mul_assoc]

theorem osc_change (hg : G.Monic) (ha : a₀ ≤ i) (hb : b₀ ≤ j)
    (h : Q.Stable i j a₀ b₀ (d+t)) :
    (Fintype.card F:ℝ)^(a₀+b₀) * Q.osc G i j d t =
      ∑ e ∈ Q.band i j (d+t), (Q.shift e.1.val e.2.val).fluct G t a₀ b₀ := by
  simp_rw [shift_fluct _ hg]
  rw [sum_comm]
  simp_rw [sum_comm (s := Q.band i j (d+t)) (t := univ)]
  have he (u : V F a₀) (v : V F b₀) :
      (∑ e ∈ Q.band i j (d+t), (Q.raw G t (e.1.val+u.val) (e.2.val+v.val) - Q.bias G t)) =
      Q.osc G i j d t := Q.move_sum ha hb h u v (fun x y => Q.raw G t x y - Q.bias G t)
  simp only [he,sum_const,nsmul_eq_mul,card_univ,card_V,Nat.cast_pow,pow_add,mul_assoc]

lemma osc_zero (hg : G.Monic) (ha : G.natDegree+t ≤ i) (hb : G.natDegree+t ≤ j)
    (h : Q.Stable i j (G.natDegree+t) (G.natDegree+t) (d+t)) :
    Q.osc G i j d t = 0 := by
  have he := Q.osc_change hg ha hb h
  rw [sum_eq_zero (fun e _ => by rw [fluct,box_scaled _ hg le_rfl le_rfl,sub_self])] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

lemma high_zero (hg : G.Monic) (hi : G.natDegree+n ≤ i) (hj : G.natDegree+n ≤ j)
    (hd : d = G.natDegree+m) (hU : Q.U ∈ V F (m+1)) (hV : Q.V' ∈ V F (m+1))
    (hs : Q.S.natDegree+j ≤ m+1) (hs' : Q.S.natDegree+i ≤ m+1) :
    Q.high G i j d n = 0 := by
  refine sum_eq_zero fun t ht => ?_
  have h := mem_range.mp ht
  exact Q.osc_zero hg (by omega) (by omega) (Q.stable (by omega) (by omega) (by omega)
    hU hV hs hs')

end Quad
end DswBreach.Switch
end
end

/- PeriodicShift -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}

namespace Quad
variable (Q : Quad F)


def step (G : F[X]) := G ∣ Q.S ∧ G ∣ Q.U ∧ G ∣ Q.V'

omit [Fintype F] in
lemma step_shift (h : Q.step G) (A B : F[X]) : (Q.shift A B).step G :=
  ⟨h.1,dvd_add h.2.1 (dvd_mul_of_dvd_left h.1 _),
    dvd_add h.2.2 (dvd_mul_of_dvd_left h.1 _)⟩

omit [Fintype F] in
lemma step_period (h : Q.step G) (J x y s t : F[X]) (hx : J ∣ x-s) (hy : J ∣ y-t) :
    Q.hit (G*J) x y = Q.hit (G*J) s t := by
  have hd : G*J ∣ Q.eval x y - Q.eval s t := by
    rw [show Q.eval x y - Q.eval s t =
      (Q.V'+Q.S*y)*(x-s)+(Q.U+Q.S*s)*(y-t) by unfold eval;ring]
    exact dvd_add (mul_dvd_mul (dvd_add h.2.2 (dvd_mul_of_dvd_left h.1 _)) hx)
      (mul_dvd_mul (dvd_add h.2.1 (dvd_mul_of_dvd_left h.1 _)) hy)
  have he : G*J ∣ Q.eval x y ↔ G*J ∣ Q.eval s t :=
    ⟨fun h => by simpa using dvd_sub h hd, fun h => by simpa using dvd_add hd h⟩
  simp only [hit,he]

lemma periodic_box (h : Q.step G) (hm : J.Monic) (hi : J.natDegree ≤ i)
    (hj : J.natDegree ≤ j) :
    (∑ x : V F i, ∑ y : V F j, Q.hit (G*J) x.val y.val) / (Fintype.card F:ℝ)^(i+j) =
      mean J.natDegree (fun x => mean J.natDegree (Q.hit (G*J) x)) := by
  have he (x : F[X]) : mean j (Q.hit (G*J) x) = mean J.natDegree (Q.hit (G*J) x) :=
    periodic_mean hm hj (fun y t hy => Q.step_period h J x y x t (by simp) hy)
  have hh : Periodic J (fun x => mean J.natDegree (Q.hit (G*J) x)) := by
    intro x s hx
    exact congrArg (mean J.natDegree) (funext fun y => Q.step_period h J x y s y hx (by simp))
  rw [← periodic_mean hm hi hh]
  simp_rw [← he]
  simp only [mean,← sum_div,pow_add]
  ring

lemma periodic_fluct (hg : G.Monic) (h : Q.step G) (hi : l ≤ i) (hj : l ≤ j) :
    Q.fluct G l i j = 0 := by
  rw [fluct,sub_eq_zero,mul_comm,← div_eq_iff (by positivity)]
  have h₀ := Nat.le_refl (G.natDegree+l)
  rw [← Q.box_mean hg h₀ h₀]
  simp only [boxSum,raw,indicators]
  simp_rw [sum_comm (s := univ) (t := (univ : Finset (M F l)))]
  rw [sum_div,sum_div]
  refine sum_congr rfl fun P _ => ?_
  exact (Q.periodic_box h P.property.1 (P.property.2.le.trans hi) (P.property.2.le.trans hj)).trans
    (Q.periodic_box h P.property.1 (P.property.2.le.trans (Nat.le_add_left ..))
      (P.property.2.le.trans (Nat.le_add_left ..))).symm

lemma vanish (hg : G.Monic) (h : Q.step G) (hi : l ≤ i) (hj : l ≤ j)
    (he : Q.Stable i j l l (d+l)) : Q.osc G i j d l = 0 := by
  have ha := Q.osc_change hg hi hj he
  rw [sum_eq_zero fun e _ => (Q.shift _ _).periodic_fluct hg (Q.step_shift h _ _) le_rfl le_rfl] at ha
  exact (mul_eq_zero.mp ha).resolve_left (by positivity)

structure Balanced (i j d : ℕ) : Prop where
  hu : Q.U ∈ V F (d+1)
  hv : Q.V' ∈ V F (d+1)
  si : Q.S.natDegree+i ≤ d+1
  sj : Q.S.natDegree+j ≤ d+1

omit [Fintype F] in
lemma height_mono (h : Q.height i j d k) (he : k ≤ n) : Q.height i j d n :=
  fun e => LT_mono (by omega) (h e)

lemma high_vanish (hg : G.Monic) (h : Q.step G) (hi : k ≤ i) (hj : k ≤ j)
    (he : Q.height i j d k) (hb : Q.Balanced i j d) (n : ℕ) :
    Q.high G i j d n = 0 := by
  refine sum_eq_zero fun t _ => ?_
  by_cases ht : t ≤ k
  · exact Q.vanish hg h (ht.trans hi) (ht.trans hj)
      (Q.stable (ht.trans hi) (by omega) (by omega) hb.hu hb.hv hb.sj hb.si)
  have hz : Q.band i j (d+t) = ∅ := by
    refine eq_empty_of_forall_notMem fun e hx => ?_
    obtain ⟨_,hm,hx⟩ := mem_filter.mp hx
    have := (mem_lt_iff hm).mp (he e)
    omega
  rw [osc,hz,sum_empty]

end Quad
end DswBreach.Switch
end
end

/- MainEstimate -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Parameters
variable (p : Parameters h D A R) {η : ℕ}

lemma step (hd : G ∣ D) : p.quad.step G :=
  ⟨dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_pow hd (by decide : (2:ℕ) ≠ 0))) _,
    dvd_mul_of_dvd_left (dvd_neg.mpr hd) _,dvd_mul_of_dvd_left hd _⟩

omit [Fintype F] in
lemma nonzero_s (h : Split L a b w) (hs : L.S ≠ 0) : h.adj.N.S ≠ 0 :=
  fun he => hs (h.adj.base.trans (by rw [he,mul_zero]))

def penalty (h : Split L a b w) (D : F[X]) := D^2 * EuclideanDomain.gcd h.adj.N.S h.u

omit [Fintype F] in
lemma penalty_ne (h : Split L a b w) (hd : D.Monic) (hs : L.S ≠ 0) :
    penalty h D ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero 2 hd.ne_zero)
  intro he
  have h' := EuclideanDomain.gcd_dvd_left h.adj.N.S h.u
  rw [he,zero_dvd_iff] at h'
  exact nonzero_s h hs h'

lemma penalty_dvd (X₀ : F[X]) (hs : X₀ ∣ p.quad.S) (hu : X₀ ∣ p.quad.U) :
    X₀ ∣ penalty h D := by
  change X₀ ∣ -D^2*h.adj.N.S at hs
  rw [neg_mul,dvd_neg] at hs
  have hv : X₀ ∣ D^2*h.u := by
    obtain ⟨x,hx⟩ := hs
    obtain ⟨y,hy⟩ := hu
    change -D*(h.adj.N.u*h.u+h.adj.N.S*p.E) = X₀*y at hy
    exact ⟨-D*h.adj.N.v*y-(h.adj.N.t*h.u+h.adj.N.v*p.E)*x,by
      linear_combination -D*h.adj.N.v*hy-(h.adj.N.t*h.u+h.adj.N.v*p.E)*hx
        -D^2*h.u*h.adj.N.det⟩
  rw [penalty,EuclideanDomain.gcd_eq_gcd_ab,mul_add,← mul_assoc,← mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_left hv _)

lemma s_ne (hd : D.Monic) (hs : L.S ≠ 0) : p.quad.S ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hd.ne_zero)) (nonzero_s h hs)

lemma decompose (hs : L.S ≠ 0) (hg : G.Monic)
    (hl : z = (G*factor w).natDegree+l) (hn : n+H = z)
    (hi : n = i+h.left.natDegree) (hj : n = j+h.right.natDegree)
    (hz : z = (factor w).natDegree+d) (he : p.quad.height i j d k) :
    difference D z n H L a b A R w G =
      (p.quad.high G i j d k + p.quad.central G i j d l k)*(Fintype.card F:ℝ)^(H+H) := by
  rw [p.variance hs hg hl hn hi hj,sumShort,p.quad.dev_sum he G _ hz]

theorem estimate (hd : D.Monic) (ha : a ≠ 0) (hb : b ≠ 0) (hs : L.S ≠ 0)
    (hg : G.Monic) (hG : G ∣ D)
    (hl : z = (G*factor w).natDegree+l) (hn : n+H = z)
    (hi : n = i+h.left.natDegree) (hj : n = j+h.right.natDegree)
    (hz : z = (factor w).natDegree+d) (he : p.quad.height i j d k)
    (hk : k ≤ i) (hk' : k ≤ j) (hB : p.quad.Balanced i j d)
    (h₁ : η ≤ i) (h₂ : η ≤ j) (h₃ : η ≤ l)
    (h₄ : d+2+η ≤ p.quad.S.natDegree+i+j) :
    |difference D z n H L a b A R w G| ≤
      (((max k l : ℕ):ℝ)+2)*(((i:ℝ)+1)*(Fintype.card F:ℝ)^(i+j-η)*
        p.quad.allowance G (penalty h D) (max k l))*(Fintype.card F:ℝ)^(H+H) := by
  rw [p.decompose hs hg hl hn hi hj hz (p.quad.height_mono he (le_max_left k l)),
    p.quad.high_vanish hg (p.step hG) hk hk' he hB,zero_add,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (Fintype.card F:ℝ)^(H+H))]
  exact mul_le_mul_of_nonneg_right (p.quad.central_le (p.s_ne hd hs) h₁ h₂ h₃ h₄ hg
    (p.det_ne hd ha hb) (penalty_ne h hd hs) p.penalty_dvd (le_max_right ..)) (by positivity)

end Parameters
end DswBreach.Switch
end
end
