import Conjectures.Goldbach.DswBreachCut.OffTotal
import Conjectures.Goldbach.DswBreachCut.TripleBound

/- AffineUnits -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}

def start (g : Mat F[X]) (x : F[X]) := g 0 0 + -g 1 0*x
def finish (g : Mat F[X]) (x : F[X]) := g 1 1*x-g 0 1

omit [Fintype F] in
lemma arrow_eq (P : F[X]) (g : Mat F[X]) (x y : F[X]) :
    Arrow P g x y ↔ P ∣ start g x*y-finish g x := by
  have e : path g x y = start g x*y-finish g x := by unfold path start finish; ring
  rw [Arrow,e]

omit [Fintype F] in
lemma unit_of_arrow (hg : g.det = 1) (h : Arrow P g x y) : IsCoprime (start g x) P := by
  obtain ⟨t,ht⟩ := h
  rw [Matrix.det_fin_two] at hg
  refine ⟨g 1 0*y+g 1 1,-g 1 0*t,?_⟩
  unfold start
  unfold path at ht
  linear_combination hg+g 1 0*ht

omit [Fintype F] in
lemma second_class (hg : g.det = 1) (h : Arrow P g x y) (B v : F[X]) :
    (P ∣ v-B*y) ↔ P ∣ g 0 1*B+g 0 0*v-(g 1 1*B+g 1 0*v)*x := by
  have e : g 0 1*B+g 0 0*v-(g 1 1*B+g 1 0*v)*x =
      start g x*(v-B*y)+B*path g x y := by
    unfold start path
    ring
  have he : P ∣ B*path g x y := dvd_mul_of_dvd_right h _
  rw [e,dvd_add_left he]
  exact ⟨fun h' => dvd_mul_of_dvd_right h' _,(unit_of_arrow hg h).symm.dvd_of_dvd_mul_left⟩

omit [Fintype F] in
lemma get_arrow (hp : P ∈ M F z) (hu : IsCoprime (start g x) P) :
    ∃ y : V F z, Arrow P g x y.val := by
  obtain ⟨m,n,h⟩ := hu
  let y : V F z := ⟨_,small_mod hp.1 hp.2 (m*finish g x)⟩
  have hr : P ∣ y.val-m*finish g x := dvd_modByMonic_sub _ _
  refine ⟨y,(arrow_eq ..).mpr ?_⟩
  obtain ⟨t,ht⟩ := hr
  exact ⟨start g x*t-n*finish g x,by linear_combination start g x*ht+finish g x*h⟩

def admits (P u v a B : F[X]) (g : Mat F[X]) (x : F[X]) :=
  IsCoprime (start g x) P ∧ P ∣ u-a*x ∧ P ∣ g 0 1*B+g 0 0*v-(g 1 1*B+g 1 0*v)*x

def supported (P u v a B : F[X]) (g : Mat F[X]) (x y : F[X]) :=
  Arrow P g x y ∧ P ∣ u-a*x ∧ P ∣ v-B*y

lemma location_units (hp : P ∈ M F z) (hg : g.det = 1) (u v a B : F[X]) :
    ((univ : Finset (V F z × V F z)).filter
      (fun w => supported P u v a B g w.1.val w.2.val)).card =
      ((univ : Finset (V F z)).filter fun x => admits P u v a B g x.val).card := by
  refine card_bij' (fun w _ => w.1) (fun x hx =>
    (x,(get_arrow hp (show IsCoprime (start g x.val) P from (mem_filter.mp hx).2.1)).choose))
    ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨h,hx,hy⟩ := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _,unit_of_arrow hg h,hx,(second_class hg h B v).mp hy⟩
  · intro x hx
    obtain ⟨h,hx,hy⟩ := (mem_filter.mp hx).2
    have he := (get_arrow hp h).choose_spec
    exact mem_filter.mpr ⟨mem_univ _,he,hx,(second_class hg he B v).mpr hy⟩
  · intro w hw
    have he := (mem_filter.mp hw).2.1
    exact Prod.ext rfl (transport_inj hp hg (get_arrow hp (unit_of_arrow hg he)).choose_spec he)
  exact fun _ _ => rfl


def counts (T : Finset F[X]) (g : Mat F[X]) (a B u v : F[X]) :=
  ∑ P ∈ T, unitsCount P (g 0 0) (-g 1 0) a (g 1 1*B+g 1 0*v) u (g 0 1*B+g 0 0*v)

lemma counts_eq (hT : ∀ P ∈ T, P ∈ M F z) (hg : g.det = 1) (a B u v : F[X]) :
    counts T g a B u v =
      (((events z T g).filter (fun e => e.1 ∣ u-a*e.2.1.val ∧ e.1 ∣ v-B*e.2.2.val)).card : ℝ) := by
  rw [events,filter_filter,← sum_boole,sum_product]
  unfold counts
  refine sum_congr rfl fun P hP => ?_
  have hp := hT P hP
  rw [sum_boole]
  have he := congrArg (Nat.cast : ℕ → ℝ) (location_units hp hg u v a B)
  unfold unitsCount
  rw [hp.2]
  refine Eq.trans ?_ (Eq.trans he.symm ?_)
  all_goals
    apply congrArg (Nat.cast : ℕ → ℝ)
    apply congrArg Finset.card
    apply same_filter
    exact fun _ => Iff.rfl


def whole (a : F[X]) (s : Fin k → F) (i : V F d) := offset a s i /ₘ X^k

variable {i j : V F d}
lemma whole_mul (hi : i ∈ choices D a μ s d) : whole a s i * X^k = offset a s i := by
  have he := dvd_trans (dvd_mul_left (X^k) D) (mem_filter.mp hi).2
  have hf : (X:F[X])^k ∣ offset a s i := (dvd_sub_left (dvd_mul_left _ _)).mp he
  rw [whole,mul_comm]
  simpa only [(modByMonic_eq_zero_iff_dvd (monic_X_pow k)).mpr hf,zero_add] using
    (offset a s i).modByMonic_add_div (X^k)

lemma reaches_whole (hc : IsCoprime P D) :
    Reaches P D a μ x s i ↔ i ∈ choices D a μ s d ∧ P ∣ whole a s i-a*x := by
  rw [reaches_iff hc,and_comm]
  have h : (D*X^k ∣ offset a s i-μ*X^k) ↔ i ∈ choices D a μ s d := by simp [choices]
  rw [h]
  refine and_congr_right fun hi => ?_
  rw [← whole_mul hi,← sub_mul]
  exact mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)


lemma cell_units (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D) (hg : g.det = 1)
    (a μ B ν : F[X]) (s t : Fin k → F) (i j : V F d) :
    ((cell z T D g a μ B ν s t i j).card : ℝ) =
      if i ∈ choices D a μ s d ∧ j ∈ choices D B ν t d then
        counts T g a B (whole a s i) (whole B t j) else 0 := by
  rw [counts_eq (fun P hp => (ht P hp).1) hg,cell]
  split
  · rename_i h
    congr 2
    ext e
    simp only [mem_filter]
    refine and_congr_right fun he => ?_
    have hc := (ht _ (mem_product.mp (mem_filter.mp he).1).1).2
    rw [reaches_whole hc,reaches_whole hc, and_iff_right h.1,and_iff_right h.2]
  · rename_i h
    rw [Nat.cast_eq_zero,card_eq_zero]
    exact eq_empty_of_forall_notMem fun e he => by
      obtain ⟨hs,h₁,h₂⟩ := mem_filter.mp he
      have hc := (ht _ (mem_product.mp (mem_filter.mp hs).1).1).2
      exact h ⟨((reaches_whole hc).mp h₁).1,((reaches_whole hc).mp h₂).1⟩


lemma line_units (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (π : Event F z → V F z) (a μ : F[X]) (s : Fin k → F) (i : V F d) :
    line z T D g π a μ s i = if i ∈ choices D a μ s d then
      (events z T g).filter (fun e => e.1 ∣ whole a s i-a*(π e).val) else ∅ := by
  unfold line
  split
  · rename_i hi
    refine filter_congr fun e he => ?_
    rw [reaches_whole (ht _ (event_info he).1).2,and_iff_right hi]
  · rename_i hi
    exact eq_empty_of_forall_notMem fun e he => hi (((reaches_whole
      (ht _ (event_info (mem_filter.mp he).1).1).2).mp (mem_filter.mp he).2).1)

lemma left_units (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D) (hg : g.det = 1)
    (l : Tag F b r) (s : Fin k → F) (H d : ℕ) :
    (∑ i : V F d, Table.marginal (events z T g) (obsL H D s l) i) =
      ∑ i ∈ choices D l.1.val l.2.val s d,
        counts T g l.1.val 0 (whole l.1.val s i) 0 * (Fintype.card F:ℝ)^H := by
  rw [choices,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  change Table.marginal _ (side D l.1.val l.2.val H (fun e : Event F z => e.2.1) s) i = _
  rw [marginal_card,line_units ht,counts_eq (fun P hp => (ht P hp).1) hg]
  simp [choices]
  split <;> simp

lemma right_units (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D) (hg : g.det = 1)
    (l : Tag F b r) (s : Fin k → F) (H d : ℕ) :
    (∑ i : V F d, Table.marginal (events z T g) (obsR H D s l) i) =
      ∑ i ∈ choices D l.1.val l.2.val s d,
        counts T g 0 l.1.val 0 (whole l.1.val s i) * (Fintype.card F:ℝ)^H := by
  rw [choices,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  change Table.marginal _ (side D l.1.val l.2.val H (fun e : Event F z => e.2.2) s) i = _
  rw [marginal_card,line_units ht,counts_eq (fun P hp => (ht P hp).1) hg]
  simp [choices]
  split <;> simp

lemma empty_units (ht : ∀ P ∈ T, P ∈ M F z) (hg : g.det = 1) :
    ((events z T g).card:ℝ) = counts T g 0 0 0 0 := by
  rw [counts_eq ht hg]
  simp

lemma obstruction_units (hg : g.det = 1) (hi : i ∈ choices D a μ s d)
    (hj : j ∈ choices D B ν t d) :
    obstruction g hg a B s t i j = 0 ↔
    (asForm g hg).value a B (whole a s i) (-whole B t j) = 0 := by
  have h : obstruction g hg a B s t i j =
      (asForm g hg).value a B (whole a s i) (-whole B t j) * X^(k+k) := by
    rw [obstruction,← whole_mul hi,← whole_mul hj,pow_add,Form.value,Form.value]
    ring
  rw [h,mul_eq_zero,or_iff_left (pow_ne_zero _ X_ne_zero)]

end DswBreach.Cells
end
end

/- Ordinary -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}


def outside (T : Finset F[X]) (g : Mat F[X]) (hg : g.det = 1) (a B u v : F[X]) :=
  if (asForm g hg).value a B u (-v) = 0 then (0:ℝ) else counts T g a B u v

def remainder (d H : ℕ) (T : Finset F[X]) (D : F[X]) (p : Frame L k)
    (l n : Tag F b r) :=
  (∑ i ∈ choices D l.1.val l.2.val p.1.1 d, ∑ j ∈ choices D n.1.val n.2.val p.1.2 d,
    outside T p.2.val p.2.2.1 l.1.val n.1.val (whole l.1.val p.1.1 i) (whole n.1.val p.1.2 j)
      * (Fintype.card F:ℝ)^(H+H)) -
  (∑ i ∈ choices D l.1.val l.2.val p.1.1 d,
    counts T p.2.val l.1.val 0 (whole l.1.val p.1.1 i) 0 * (Fintype.card F:ℝ)^H) -
  (∑ j ∈ choices D n.1.val n.2.val p.1.2 d,
    counts T p.2.val 0 n.1.val 0 (whole n.1.val p.1.2 j) * (Fintype.card F:ℝ)^H) +
  counts T p.2.val 0 0 0 0

lemma take_mass (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D) (H : ℕ)
    (p : Frame L k) (l n : Tag F b r) (i j : V F d) :
    board z H d T D p.2.val p.1.1 p.1.2 l n (some i) (some j) -
      mass z H T D l.1.val n.1.val p (l.2,n.2) i j =
    if i ∈ choices D l.1.val l.2.val p.1.1 d ∧ j ∈ choices D n.1.val n.2.val p.1.2 d then
      outside T p.2.val p.2.2.1 l.1.val n.1.val (whole l.1.val p.1.1 i) (whole n.1.val p.1.2 j)
        * (Fintype.card F:ℝ)^(H+H) else 0 := by
  rw [board_cell,mass]
  simp only [countAt,detAt,loc,cell_units ht p.2.2.1]
  split
  · rename_i he
    simp only [obstruction_units p.2.2.1 he.1 he.2,outside]
    split <;> simp
  simp

lemma restrict_pair {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (A : Finset I) (B : Finset J)
    (f : I → J → ℝ) :
    (∑ i, ∑ j, if i ∈ A ∧ j ∈ B then f i j else 0) = ∑ i ∈ A, ∑ j ∈ B, f i j := by
  have h : ∀ (I : Type) [Fintype I] [DecidableEq I] (A : Finset I) (f : I → ℝ),
      (∑ i, if i ∈ A then f i else 0) = ∑ i ∈ A, f i := by
    intros
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [← h I A]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · simp only [hi,true_and,ite_true]
    exact h _ _ _
  simp [hi]

lemma ordinary_exact (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D) (H d : ℕ)
    (p : Frame L k) (l n : Tag F b r) :
    board z H d T D p.2.val p.1.1 p.1.2 l n none none -
      Table.sumAll (mass (d := d) z H T D l.1.val n.1.val p (l.2,n.2)) =
    remainder d H T D p l n := by
  rw [board, Table.board_zero, left_units ht p.2.2.1,right_units ht p.2.2.1,
    empty_units (fun P hp => (ht P hp).1) p.2.2.1,remainder]
  rw [show ∀ a b c d e : ℝ, a-b-c+d-e = (a-e)-b-c+d by intros;ring]
  congr 3
  unfold Table.allBoth Table.sumAll
  simp only [← sum_sub_distrib]
  change (∑ i : V F d, ∑ j : V F d, (board z H d T D p.2.val p.1.1 p.1.2 l n
    (some i) (some j) - mass z H T D l.1.val n.1.val p (l.2,n.2) i j)) = _
  refine Eq.trans ?_ (restrict_pair (choices D l.1.val l.2.val p.1.1 d)
    (choices D n.1.val n.2.val p.1.2 d) (fun i j =>
      outside T p.2.val p.2.2.1 l.1.val n.1.val (whole l.1.val p.1.1 i) (whole n.1.val p.1.2 j)
        * (Fintype.card F:ℝ)^(H+H)))
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact take_mass ht H p l n i j

end DswBreach.Cells
end
end

/- UnitContent -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}


abbrev Cut (F : Type) [Field F] := Σ _ : F[X], Σ _ : F[X], F[X]

def inMod (P S a Y : F[X]) : Finset (Cut F) :=
  (excluded P S).sigma (fun B =>
    (divisors3 (P/B) a Y).sigma (fun I =>
      divisors3 (P/B/I) (a/I) (Y/I)))

def factor (w : Cut F) := w.1*w.2.1*w.2.2

def accepts (L : Form F[X]) (a b x y : F[X]) (w : Cut F) :=
  IsCoprime w.1 L.S ∧ w.2.1*w.2.2 ∣ a ∧ w.2.1*w.2.2 ∣ L.v*b+L.S*y ∧
    w.1*w.2.1 ∣ b ∧ w.1*w.2.1 ∣ L.u*a+L.S*x ∧ w.2.1 ∣ x ∧ w.2.1 ∣ y

def layers (a b : F[X]) : Finset (Cut F) :=
  (monicDivisors b).sigma (fun _ =>
    (monicDivisors a).sigma (fun _ => monicDivisors a))

lemma split_dvd (hi : I ≠ 0) (ha : I ∣ a) : C ∣ a/I ↔ I*C ∣ a := by
  have he := EuclideanDomain.mul_div_cancel' hi ha
  exact (mul_dvd_mul_iff_left hi).symm.trans (by rw [he])

lemma inMod_iff (hp : P.Monic) (S a Y B I C : F[X]) :
    (⟨B,I,C⟩ : Cut F) ∈ inMod P S a Y ↔
      B.Monic ∧ I.Monic ∧ C.Monic ∧ IsCoprime B S ∧ B*I*C ∣ P ∧
        I*C ∣ a ∧ I*C ∣ Y := by
  rw [inMod,mem_sigma,mem_sigma]
  constructor
  · rintro ⟨hb,hi,hc⟩
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    obtain ⟨hm,hbP⟩ := (mem_monicDivisors_iff hp.ne_zero).mp hb
    have hn := (div_monic_of_mem_monicDivisors hp hb).1
    have hn' := (div_monic_of_mem_monicDivisors hn (mem_filter.mp hi).1).1
    obtain ⟨hi',hiP,hia,hiy⟩ := (mem_divisors3 hn.ne_zero).mp hi
    obtain ⟨hc',hcP,hca,hcy⟩ := (mem_divisors3 hn'.ne_zero).mp hc
    exact ⟨hm,hi',hc',hb',by rw [mul_assoc]; exact (split_dvd hm.ne_zero hbP).mp ((split_dvd hi'.ne_zero hiP).mp hcP),
      (split_dvd hi'.ne_zero hia).mp hca,(split_dvd hi'.ne_zero hiy).mp hcy⟩
  · rintro ⟨hm,hi,hc,hbs,hp',ha,hy⟩
    rw [mul_assoc] at hp'
    have hbP := (dvd_mul_right _ _).trans hp'
    have hb := (mem_monicDivisors_iff hp.ne_zero).mpr ⟨hm,hbP⟩
    have hn := (div_monic_of_mem_monicDivisors hp hb).1
    have hiP := (split_dvd hm.ne_zero hbP).mpr hp'
    have hid := (dvd_mul_right _ _).trans hiP
    have hia := (dvd_mul_right _ _).trans ha
    have hiy := (dvd_mul_right _ _).trans hy
    have hi' := (mem_divisors3 hn.ne_zero).mpr ⟨hi,hid,hia,hiy⟩
    have hn' := (div_monic_of_mem_monicDivisors hn (mem_filter.mp hi').1).1
    exact ⟨mem_filter.mpr ⟨hb,hbs⟩,hi',(mem_divisors3 hn'.ne_zero).mpr
      ⟨hc,(split_dvd hi.ne_zero hid).mpr hiP,(split_dvd hi.ne_zero hia).mpr ha,
       (split_dvd hi.ne_zero hiy).mpr hy⟩⟩


lemma compatible_iff (L : Form F[X]) (ha : I*C ∣ L.v*b+L.S*y) (hb : I ∣ b)
    (P B a x : F[X]) :
    Compatible P B I L.u L.S a (L.v*b+L.S*y) x (L.secondRhs b y) ↔
      B*I ∣ L.u*a+L.S*x ∧ B*I ∣ b ∧ I ∣ x ∧ I ∣ y ∧ P*I ∣ L.value a b x y := by
  have h : (L.v*b+L.S*y)*x - a*L.secondRhs b y = L.value a b x y := by
    unfold Form.value Form.secondRhs
    ring
  rw [Compatible,mul_comm a L.u,L.rhs_pair,h,L.second_dvd hb ((dvd_mul_right _ _).trans ha)]

lemma joint_iff (hp : P.Monic) (ha : a ≠ 0) (hb : b ≠ 0)
    (L : Form F[X]) (x y : F[X]) (w : Cut F) :
    (w ∈ inMod P L.S a (L.v*b+L.S*y) ∧
      Compatible P w.1 w.2.1 L.u L.S a (L.v*b+L.S*y) x (L.secondRhs b y)) ↔
    (w ∈ layers a b ∧ accepts L a b x y w ∧ factor w ∣ P ∧ P*w.2.1 ∣ L.value a b x y) := by
  rcases w with ⟨B,I,C⟩
  rw [inMod_iff hp,layers,mem_sigma,mem_sigma,mem_monicDivisors_iff hb,
    mem_monicDivisors_iff ha,mem_monicDivisors_iff ha]
  change (_ ∧ Compatible P B I _ _ _ _ _ _) ↔
    (((B.Monic ∧ B ∣ b) ∧ (I.Monic ∧ I ∣ a) ∧ C.Monic ∧ C ∣ a) ∧ _ ∧ _ ∧ _)
  constructor
  · rintro ⟨⟨hB,hI,hC,hS,hP,hA,hY⟩,h⟩
    have hb' := h.2.1
    rw [L.rhs_pair] at hb'
    obtain ⟨hx,hb',hi,hj,hL⟩ := (compatible_iff L hY ((dvd_mul_left I B).trans hb') P B a x).mp h
    exact ⟨⟨⟨hB,(dvd_mul_right _ _).trans hb'⟩,⟨hI,(dvd_mul_right _ _).trans hA⟩,
      hC,(dvd_mul_left _ _).trans hA⟩,⟨hS,hA,hY,hb',hx,hi,hj⟩,hP,hL⟩
  · rintro ⟨⟨⟨hB,_⟩,⟨hI,_⟩,hC,_⟩,⟨hS,hA,hY,hb',hx,hi,hj⟩,hP,hL⟩
    exact ⟨⟨hB,hI,hC,hS,hP,hA,hY⟩,
      (compatible_iff L hY ((dvd_mul_left I B).trans hb') P B a x).mpr ⟨hx,hb',hi,hj,hL⟩⟩


variable [Fintype F]
def price (w : Cut F) := (moebius F w.1 : ℝ) * moebius F w.2.2 *
  (Fintype.card F:ℝ)^w.2.1.natDegree

def atMod (P : F[X]) (L : Form F[X]) (a b x y : F[X]) :=
  unitsCount P L.u L.S a (L.v*b+L.S*y) x (L.secondRhs b y)

lemma eval_inMod (hp : P.Monic) (L : Form F[X]) (a b x y : F[X]) :
    atMod P L a b x y =
      ∑ w ∈ (inMod P L.S a (L.v*b+L.S*y)).filter
        (fun w => Compatible P w.1 w.2.1 L.u L.S a (L.v*b+L.S*y) x (L.secondRhs b y)),
        price w := by
  have hc : IsCoprime L.u L.S := ⟨L.v,-L.t,by linear_combination L.det⟩
  rw [atMod,units_formula hp hc,inMod,sum_filter,sum_sigma]
  refine sum_congr rfl fun B _ => ?_
  rw [sum_sigma,mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun C _ => ?_
  simp only [price,rowTerm,mul_ite,mul_zero,mul_assoc]

lemma eval_layers (hp : P.Monic) (ha : a ≠ 0) (hb : b ≠ 0)
    (L : Form F[X]) (x y : F[X]) :
    atMod P L a b x y =
      ∑ w ∈ (layers a b).filter (accepts L a b x y),
        if factor w ∣ P ∧ P*w.2.1 ∣ L.value a b x y then price w else 0 := by
  rw [eval_inMod hp,← sum_filter,filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext w
  rw [mem_filter,mem_filter,joint_iff hp ha hb]

def fiber (T : Finset F[X]) (f I W : F[X]) :=
  T.filter fun P => f ∣ P ∧ P*I ∣ W

lemma combine_layers {T : Finset F[X]} (ht : ∀ P ∈ T, P.Monic) (ha : a ≠ 0) (hb : b ≠ 0)
    (L : Form F[X]) (x y : F[X]) :
    (∑ P ∈ T, atMod P L a b x y) =
      ∑ w ∈ (layers a b).filter (accepts L a b x y),
        ((fiber T (factor w) w.2.1 (L.value a b x y)).card:ℝ) * price w := by
  simp_rw [← nsmul_eq_mul,← sum_const,fiber,sum_filter]
  rw [← sum_filter,sum_comm (s := (layers a b).filter (accepts L a b x y))]
  exact sum_congr rfl fun P h => eval_layers (ht P h) ha hb L x y

lemma atMod_eq {g : Mat F[X]} (hg : g.det = 1) (a b x v : F[X]) (T : Finset F[X]) :
    counts T g a b x v = ∑ P ∈ T, atMod P (asForm g hg) a b x (-v) := by
  unfold counts atMod
  refine sum_congr rfl fun P _ => ?_
  simp only [asForm,Form.secondRhs,mul_neg,neg_mul,neg_add,neg_neg]

end DswBreach.Switch
end
end

/- Complement -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}


open DswBreach.Duplicates
variable [Fintype F] {N W f : F[X]}

lemma mem_monics : P ∈ monics F z ↔ P ∈ M F z := by
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact p.property
  exact fun h => mem_image.mpr ⟨⟨P,h⟩,mem_univ _,rfl⟩

omit [Fintype F] in
lemma adj_spec (hi : I.Monic) (hn : N.Monic) (hp : P ∈ M F z)
    (hs : N.natDegree = z+I.natDegree+j) (hd : P*I ∣ N) :
    N/(P*I) ∈ M F j ∧ N = P*I*(N/(P*I)) := by
  have hm := hp.1.mul hi
  obtain ⟨hq,he,_⟩ := div_monic_of_mem_monicDivisors hn
    ((mem_monicDivisors_iff hn.ne_zero).mpr ⟨hm,hd⟩)
  refine ⟨⟨hq,?_⟩,he.symm⟩
  have h := congrArg natDegree he
  rw [hm.natDegree_mul hq,hp.1.natDegree_mul hi,hp.2,hs] at h
  omega

omit [Fintype F] in
lemma turn (hi : I.Monic) (hn : N.Monic) (hp : P ∈ M F z)
    (hs : N.natDegree = z+I.natDegree+j) (hd : P*I ∣ N) :
    let J := N/(P*I)
    J ∈ M F j ∧ J*I ∣ N ∧ (J*I*f ∣ N ↔ f ∣ P) ∧ N/(J*I) = P := by
  intro J
  obtain ⟨hj,he⟩ := adj_spec hi hn hp hs hd
  have he' : N = J*I*P := by
    calc
      _ = P*I*J := he
      _ = _ := by ring
  have hm := (hj.1.mul hi).ne_zero
  refine ⟨hj,⟨P,he'⟩,?_,?_⟩
  · exact (mul_dvd_mul_iff_left hm).symm.trans (by rw [← he']) |>.symm
  apply mul_left_cancel₀ hm
  exact (EuclideanDomain.mul_div_cancel' hm ⟨P,he'⟩).trans he'

def short (F : Type) [Field F] [Fintype F] (j : ℕ) (A W : F[X]) :=
  (monics F j).filter fun J => J*A ∣ W

lemma flip_card (hi : I.Monic) (hn : N.Monic) (hs : N.natDegree = z+I.natDegree+j)
    (f : F[X]) :
    (fiber (monics F z) f I N).card = (short F j (I*f) N).card := by
  refine card_bij' (fun P _ => N/(P*I)) (fun J _ => N/(J*I)) ?_ ?_ ?_ ?_
  · intro P hp
    obtain ⟨hp,hf,hd⟩ := mem_filter.mp hp
    obtain ⟨hj,_,he,_⟩ := turn (f := f) hi hn (mem_monics.mp hp) hs hd
    exact mem_filter.mpr ⟨mem_monics.mpr hj,by rw [← mul_assoc]; exact he.mpr hf⟩
  · intro J hj
    obtain ⟨hj,hd⟩ := mem_filter.mp hj
    rw [← mul_assoc] at hd
    have hj' := mem_monics.mp hj
    have hd' := (dvd_mul_right _ _).trans hd
    have ht := turn (f := 1) (j := z) hi hn hj' (by omega) hd'
    have hf : f ∣ N/(J*I) := (split_dvd (hj'.1.mul hi).ne_zero hd').mpr hd
    exact mem_filter.mpr ⟨mem_monics.mpr ht.1,hf,ht.2.1⟩
  · intro P hp
    obtain ⟨hp,_,hd⟩ := mem_filter.mp hp
    exact (turn (f := 1) hi hn (mem_monics.mp hp) hs hd).2.2.2
  intro J hj
  obtain ⟨hj,hd⟩ := mem_filter.mp hj
  rw [← mul_assoc] at hd
  exact (turn (f := 1) (j := z) hi hn (mem_monics.mp hj) (by omega)
    ((dvd_mul_right _ _).trans hd)).2.2.2


def flipped (z : ℕ) (f I W : F[X]) : ℝ :=
  if z+I.natDegree ≤ W.natDegree ∧ W ≠ 0 then
    ((short F (W.natDegree-(z+I.natDegree)) (I*f) W).card:ℝ) else 0

lemma flip_all (hi : I.Monic) (z : ℕ) (f W : F[X]) :
    (if W = 0 then (0:ℝ) else (fiber (monics F z) f I W).card) = flipped z f I W := by
  by_cases hw : W = 0
  · simp [hw,flipped]
  simp only [ite_eq_right hw,flipped,and_iff_left hw]
  by_cases hs : z+I.natDegree ≤ W.natDegree
  · have hn := monic_normalize hw
    have he : ∀ x, x ∣ normalize W ↔ x ∣ W :=
      fun x => (normalize_associated W).dvd_iff_dvd_right
    have hm := flip_card (j := W.natDegree-(z+I.natDegree)) (z := z)
      hi hn (by rw [natDegree_normalize];omega) f
    simp only [fiber,short,he] at hm
    rw [ite_eq_left hs]
    exact congrArg (Nat.cast : ℕ → ℝ) hm
  · rw [ite_eq_right hs,Nat.cast_eq_zero,card_eq_zero]
    refine eq_empty_of_forall_notMem fun P hp => ?_
    obtain ⟨hp,_,h⟩ := mem_filter.mp hp
    have hm := mem_monics.mp hp
    exact hs (by simpa only [hm.1.natDegree_mul hi,hm.2] using natDegree_le_of_dvd h hw)

def free (D : F[X]) (z : ℕ) := (monics F z).filter (fun P => IsCoprime P D)

lemma free_spec (hp : P ∈ free D z) : P ∈ M F z ∧ IsCoprime P D :=
  ⟨mem_monics.mp (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

lemma split_card (hd : D.Monic) (hc : IsCoprime f D) (I W : F[X]) (z : ℕ) :
    ((fiber (free D z) f I W).card:ℝ) =
      ∑ G ∈ monicDivisors D, (moebius F G:ℝ) *
        ((fiber (monics F z) (G*f) I W).card:ℝ) := by
  rw [fiber,free,filter_filter,← sum_boole]
  simp_rw [fiber,← sum_boole,mul_sum]
  rw [sum_comm (s := monicDivisors D)]
  refine sum_congr rfl fun P hp => ?_
  have he := coprime_indicator_eq_sum_monicDivisors (R := ℝ) hd P
  have h (G : F[X]) (hg : G ∈ monicDivisors D) : G*f ∣ P ↔ G ∣ P ∧ f ∣ P := by
    have hG := hc.of_isCoprime_of_dvd_right ((mem_monicDivisors_iff hd.ne_zero).mp hg).2
    exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
      fun h => hG.symm.mul_dvd h.1 h.2⟩
  rw [show (if IsCoprime P D ∧ f ∣ P ∧ P*I ∣ W then (1:ℝ) else 0) =
      (if IsCoprime P D then 1 else 0)*(if f ∣ P ∧ P*I ∣ W then 1 else 0) by
        by_cases he : IsCoprime P D <;> simp [he],he,sum_mul]
  refine sum_congr rfl fun G hg => ?_
  rw [h G hg]
  by_cases hg' : G ∣ P <;> simp [hg']


def exchange (D : F[X]) (z : ℕ) (f I W : F[X]) : ℝ :=
  if IsCoprime f D then
    ∑ G ∈ monicDivisors D, (moebius F G:ℝ) * flipped z (G*f) I W else 0

lemma exchange_eq (hd : D.Monic) (hi : I.Monic) (z : ℕ) (f W : F[X]) :
    (if W = 0 then (0:ℝ) else (fiber (free D z) f I W).card) = exchange D z f I W := by
  rw [exchange]
  by_cases hc : IsCoprime f D
  · rw [ite_eq_left hc,split_card hd hc]
    simp_rw [← flip_all hi]
    split <;> simp_all
  rw [ite_eq_right hc]
  have he : fiber (free D z) f I W = ∅ := by
    refine eq_empty_of_forall_notMem fun P h => ?_
    obtain ⟨hp,hf,_⟩ := mem_filter.mp h
    exact hc ((free_spec hp).2.of_isCoprime_of_dvd_left hf)
  simp [he]

def switched (D : F[X]) (z : ℕ) (L : Form F[X]) (a b x y : F[X]) :=
  ∑ w ∈ (layers a b).filter (accepts L a b x y),
    exchange D z (factor w) w.2.1 (L.value a b x y) * price w

lemma outside_eq {g : Mat F[X]} (hg : g.det = 1) (hd : D.Monic) (ha : a ≠ 0)
    (hb : b ≠ 0) (z : ℕ) (x v : F[X]) :
    outside (free D z) g hg a b x v = switched D z (asForm g hg) a b x (-v) := by
  rw [outside,atMod_eq hg,combine_layers (fun P h => (free_spec h).1.1) ha hb,switched]
  rw [show ∀ (p : Prop) [Decidable p] (s : Finset (Cut F)) (f : Cut F → ℝ),
    (if p then 0 else ∑ w ∈ s, f w) = ∑ w ∈ s, if p then 0 else f w by
      intros;split <;> simp_all]
  refine sum_congr rfl fun w hw => ?_
  have hm := (mem_monicDivisors_iff ha).mp
    (mem_sigma.mp (mem_sigma.mp (mem_filter.mp hw).1).2).1
  rw [← exchange_eq hd hm.1]
  split <;> simp

end DswBreach.Switch
end
end

/- Digits -/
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


def digit (hd : D.Monic) (he : d = l+D.natDegree) (A : F[X]) (t : V F l) : V F d :=
  ⟨Polynomial.modByMonic A D + D*t.val, (V F d).add_mem
    (LT_mono (by omega) (small_mod hd rfl A)) (he.symm ▸ (mul_lt_iff hd.ne_zero _ l).mpr t.property)⟩

lemma digit_inj (hd : D.Monic) (he : d = l+D.natDegree) (A : F[X]) :
    Function.Injective (digit hd he A) := by
  intro t u h
  exact Subtype.ext (mul_left_cancel₀ hd.ne_zero (add_left_cancel
    (show Polynomial.modByMonic A D + D*t.val = Polynomial.modByMonic A D + D*u.val from congrArg Subtype.val h)))

lemma digit_dvd (hd : D.Monic) (he : d = l+D.natDegree) (A : F[X]) (t : V F l) :
    D ∣ (digit hd he A t).val - A := by
  change D ∣ Polynomial.modByMonic A D + D*t.val - A
  rw [add_sub_right_comm]
  exact dvd_add (dvd_modByMonic_sub _ _) (dvd_mul_right _ _)

variable [Fintype F]

lemma digits_image (hd : D.Monic) (he : d = l+D.natDegree) (A : F[X]) :
    univ.image (digit hd he A) =
    (univ : Finset (V F d)).filter (fun x => D ∣ x.val - A) := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr fun t _ =>
    mem_filter.mpr ⟨mem_univ _,digit_dvd hd he A t⟩) ?_
  rw [card_image_of_injective _ (digit_inj ..),card_univ,card_V]
  apply le_trans (same_res_card hd (by omega : D.natDegree ≤ d)
    id (Function.injective_id.injOn) ?_)
  · rw [show d-D.natDegree = l by omega]
  intro x hx y hy
  simpa using dvd_sub (mem_filter.mp hx).2 (mem_filter.mp hy).2

def cutLeft (a μ : F[X]) (s : Fin k → F) (d : ℕ) :=
  a*PP k 1 s + μ*X^k-X^d

lemma choices_filter (D a μ : F[X]) (s : Fin k → F) (d : ℕ) :
    choices D a μ s d =
    (univ : Finset (V F d)).filter (fun x => D*X^k ∣ x.val-cutLeft a μ s d) := by
  apply same_filter
  intro i
  have he : offset a s i-μ*X^k = i.val-cutLeft a μ s d := by unfold offset word cutLeft;ring
  rw [he]

def center (D a μ : F[X]) (s : Fin k → F) (d : ℕ) :=
  (X^d + Polynomial.modByMonic (cutLeft a μ s d) (D*X^k) - a*PP k 1 s) /ₘ X^k

lemma digit_whole (hd : D.Monic) (he : d = l+(D*X^k).natDegree)
    (a μ : F[X]) (s : Fin k → F) (t : V F l) :
    whole a s (digit (hd.mul (monic_X_pow k)) he (cutLeft a μ s d) t) =
      center D a μ s d + D*t.val := by
  let f := digit (hd.mul (monic_X_pow k)) he (cutLeft a μ s d)
  have h (u : V F l) : f u ∈ choices D a μ s d := by
    rw [choices_filter]
    exact mem_filter.mpr ⟨mem_univ _,digit_dvd ..⟩
  apply mul_right_cancel₀ (monic_X_pow k).ne_zero
  have h0 : center D a μ s d = whole a s (f 0) := by
    simp [f,digit,whole,center,offset,word]
  rw [h0,add_mul,whole_mul (h 0),whole_mul (h t)]
  simp only [f,offset,word,digit,Submodule.coe_zero]
  ring

lemma sum_choices {α : Type} [AddCommMonoid α] (hd : D.Monic) (he : d = l+r+k)
    (hr : D.natDegree = r) (a μ : F[X]) (s : Fin k → F) (f : F[X] → α) :
    (∑ i ∈ choices D a μ s d, f (whole a s i)) =
    ∑ t : V F l, f (center D a μ s d + D*t.val) := by
  have hn : d = l+(D*X^k).natDegree := by
    rw [hd.natDegree_mul (monic_X_pow k),natDegree_X_pow,hr]
    omega
  rw [choices_filter,← digits_image (hd.mul (monic_X_pow k)) hn,
    sum_image (digit_inj ..).injOn]
  exact sum_congr rfl fun t _ => congrArg f (digit_whole hd hn a μ s t)

end DswBreach.Switch
end
end

/- OneResidue -/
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


lemma one_shift (hc : IsCoprime S B) (ha : I ∣ a) (E : F[X]) :
    ∃ A : F[X], ∀ x : F[X], (B*I ∣ a*E+S*x ∧ I ∣ x) ↔ B*I ∣ x-A := by
  obtain ⟨σ,τ,h⟩ := hc
  refine ⟨-(σ*a*E),fun x => ?_⟩
  rw [sub_neg_eq_add]
  obtain ⟨u,rfl⟩ := ha
  constructor
  · rintro ⟨⟨v,hv⟩,⟨w,hw⟩⟩
    exact ⟨σ*v+τ*w,by linear_combination σ*hv - x*h + τ*B*hw⟩
  · rintro ⟨v,hv⟩
    exact ⟨⟨S*v+τ*u*E,by linear_combination S*hv - I*u*E*h⟩,
      ⟨B*v-σ*u*E,by linear_combination hv⟩⟩

lemma move_class (hc : IsCoprime D G) (A : F[X]) :
    ∃ R : F[X], ∀ x : F[X], G ∣ A+D*x ↔ G ∣ x-R := by
  obtain ⟨σ,τ,h⟩ := hc
  refine ⟨-(σ*A),fun x => ?_⟩
  rw [sub_neg_eq_add]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨σ*v+τ*x,by linear_combination σ*hv - x*h⟩
  · rintro ⟨v,hv⟩
    exact ⟨D*v+τ*A,by linear_combination D*hv - A*h⟩

variable [Fintype F]

lemma residue_exact (hg : G.Monic) (hl : G.natDegree ≤ l) (A : F[X]) :
    ((univ : Finset (V F l)).filter (fun t => G ∣ t.val-A)).card =
      Fintype.card F^(l-G.natDegree) := by
  have he : l = l-G.natDegree+G.natDegree := by omega
  rw [← digits_image hg he,card_image_of_injective _ (digit_inj ..),card_univ,card_V]

lemma residue_one (hg : G.Monic) (hl : l ≤ G.natDegree) (A : F[X]) :
    ((univ : Finset (V F l)).filter (fun t => G ∣ t.val-A)).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => ?_
  have hd := dvd_sub (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rw [sub_sub_sub_cancel_right] at hd
  exact Subtype.ext (sub_eq_zero.mp (short_zero_of_dvd hg.ne_zero rfl
    (LT_mono hl ((V F l).sub_mem x.property y.property)) hd))

lemma residue_bound (hg : G.Monic) (hz : G.natDegree ≤ z) (hl : l+H = z) (A : F[X]) :
    |(∑ t : V F l, if G ∣ t.val-A then (Fintype.card F:ℝ)^H else 0) -
      (Fintype.card F:ℝ)^(z-G.natDegree)| ≤ (Fintype.card F:ℝ)^H := by
  have hq : 1 ≤ (Fintype.card F:ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rcases le_total G.natDegree l with h|h
  · rw [residue_exact hg h,Nat.cast_pow,← pow_add,show l-G.natDegree+H=z-G.natDegree by omega,
      sub_self,abs_zero]
    positivity
  have h1 := residue_one hg h A
  have h2 : (Fintype.card F:ℝ)^(z-G.natDegree) ≤ (Fintype.card F:ℝ)^H :=
    pow_le_pow_right₀ hq (by omega)
  apply abs_sub_le_iff.mpr
  constructor
  · exact (sub_le_self _ (by positivity)).trans (mul_le_of_le_one_left
      (by positivity) (by exact_mod_cast h1))
  exact (sub_le_self _ (by positivity)).trans h2

end DswBreach.Switch
end
end

/- MarginalLift -/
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


variable [Fintype F]

lemma lift_zero (hp : P.Monic) (hb : B ∈ excluded P S) (E : F[X]) :
    liftCount P B E S 0 0 0 0 = (Fintype.card F:ℝ)^(P/B).natDegree := by
  have hn := (div_monic_of_mem_monicDivisors hp (mem_filter.mp hb).1).1
  have hg := (mem_divisors3 hn.ne_zero).mp (common_mem hn 0 0)
  have he : (common (P/B) 0 0).natDegree = (P/B).natDegree :=
    le_antisymm (natDegree_le_of_dvd hg.2.1 hn.ne_zero)
      (natDegree_le_of_dvd (dvd_common.mpr ⟨dvd_rfl,dvd_zero _,dvd_zero _⟩) hg.1.ne_zero)
  rw [count_at_content hp hb,rowTerm,he]
  simp [Compatible]

lemma one_lift (hp : P.Monic) (hb : B ∈ excluded P S) (E a : F[X]) :
    ∃ R : F[X], ∀ x : F[X], liftCount P B E S a 0 x 0 =
      if B*common (P/B) a 0 ∣ x-R then (Fintype.card F:ℝ)^(common (P/B) a 0).natDegree
      else 0 := by
  obtain ⟨hm,hc⟩ := mem_filter.mp hb
  have hn := (div_monic_of_mem_monicDivisors hp hm).1
  have hg := (mem_divisors3 hn.ne_zero).mp (common_mem hn a 0)
  obtain ⟨R,h⟩ := one_shift hc.symm hg.2.2.1 E
  refine ⟨R,fun x => ?_⟩
  rw [count_at_content hp hb,rowTerm]
  simp [Compatible,h]

lemma lift_error (hp : P ∈ M F z) (hc : IsCoprime P D) (hb : B ∈ excluded P S)
    (hl : l+H = z) (E a A : F[X]) :
    |(∑ x : V F l, liftCount P B E S a 0 (A+D*x.val) 0 * (Fintype.card F:ℝ)^H) -
      liftCount P B E S 0 0 0 0| ≤
        (Fintype.card F:ℝ)^H * (Fintype.card F:ℝ)^(common P a 0).natDegree := by
  obtain ⟨R,he⟩ := one_lift hp.1 hb E a
  obtain ⟨hm,hb'⟩ := mem_filter.mp hb
  obtain ⟨hn,hp',_⟩ := div_monic_of_mem_monicDivisors hp.1 hm
  have hB := ((mem_monicDivisors_iff hp.1.ne_zero).mp hm).1
  let I := common (P/B) a 0
  obtain ⟨hi,hd,ha,_⟩ := (mem_divisors3 hn.ne_zero).mp (common_mem hn a 0)
  have hd' : B*I ∣ P := hp' ▸ mul_dvd_mul (dvd_refl B) hd
  have hc' := hc.symm.of_isCoprime_of_dvd_right hd'
  obtain ⟨Y,hy⟩ := move_class hc' (A-R)
  have h1 : (B*I).natDegree ≤ z := hp.2 ▸ natDegree_le_of_dvd hd' hp.1.ne_zero
  have h2 : I.natDegree ≤ (common P a 0).natDegree :=
    natDegree_le_of_dvd (dvd_common.mpr
      ⟨(dvd_mul_left _ _).trans hd',ha,dvd_zero _⟩)
      ((mem_divisors3 hp.1.ne_zero).mp (common_mem hp.1 a 0)).1.ne_zero
  have hj : (P/B).natDegree = I.natDegree+(z-(B*I).natDegree) := by
    have h3 := congrArg natDegree hp'
    rw [hB.natDegree_mul hn,hp.2] at h3
    dsimp only [I] at h1 ⊢
    rw [hB.natDegree_mul hi] at h1 ⊢
    omega
  have hf (x : V F l) : liftCount P B E S a 0 (A+D*x.val) 0 * (Fintype.card F:ℝ)^H =
      (Fintype.card F:ℝ)^I.natDegree * (if B*I ∣ x.val-Y then (Fintype.card F:ℝ)^H else 0) := by
    rw [he]
    have h := hy x.val
    rw [sub_add_eq_add_sub] at h
    simp only [I] at h ⊢
    simp only [h,ite_mul,mul_ite,mul_zero,zero_mul]
  simp_rw [hf]
  rw [← mul_sum,lift_zero hp.1 hb,hj,pow_add,← mul_sub,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (Fintype.card F:ℝ)^I.natDegree),mul_comm]
  exact mul_le_mul (residue_bound (hB.mul hi) h1 hl Y)
    (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α := F)) h2)
    (by positivity) (by positivity)


lemma marginal_unit (hp : P ∈ M F z) (hc : IsCoprime P D) (he : IsCoprime E S)
    (hl : l+H = z) (a A : F[X]) :
    |(∑ x : V F l, unitsCount P E S a 0 (A+D*x.val) 0 * (Fintype.card F:ℝ)^H) -
      unitsCount P E S 0 0 0 0| ≤
        ((monicDivisors P).card:ℝ)*((Fintype.card F:ℝ)^H *
          (Fintype.card F:ℝ)^(common P a 0).natDegree) := by
  simp_rw [unit_inversion hp.1 he,sum_mul,mul_assoc]
  rw [sum_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _ ∈ excluded P S, (Fintype.card F:ℝ)^H *
    (Fintype.card F:ℝ)^(common P a 0).natDegree)
  · refine sum_le_sum fun B hb => ?_
    rw [← mul_sum,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (OddTwin.Char3Prop26Final.abs_moebius_le_one _)).trans (lift_error hp hc hb hl E a A)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (by positivity)

end DswBreach.Switch
end
end

/- MarginalError -/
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


lemma rev_counts (ht : ∀ P ∈ T, P ∈ M F z) (hg : g.det = 1) (a b x y : F[X]) :
    counts T g a b x y = counts T g.adjugate b a y x := by
  have hd : g.adjugate.det = 1 := by rw [Matrix.det_adjugate,hg,one_pow]
  rw [counts_eq ht hg,counts_eq ht hd]
  apply congrArg (Nat.cast : ℕ → ℝ)
  refine card_bij' (fun e _ => (e.1,e.2.2,e.2.1)) (fun e _ => (e.1,e.2.2,e.2.1))
    ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro e he
    obtain ⟨he,ha,hb⟩ := mem_filter.mp he
    obtain ⟨hp,he⟩ := event_info he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,mem_univ _⟩,he.rev⟩,hb,ha⟩
  intro e he
  obtain ⟨he,ha,hb⟩ := mem_filter.mp he
  obtain ⟨hp,he⟩ := event_info he
  have hr := he.rev
  rw [Matrix.adjugate_adjugate',hg,one_pow,one_smul] at hr
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,mem_univ _⟩,hr⟩,hb,ha⟩

lemma marginal_left (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D) (hg : g.det = 1)
    (hk : ∀ P ∈ T, (monicDivisors P).card ≤ K) (hd : D.Monic)
    (hr : D.natDegree = r) (hl : l+H = z) (he : d = l+r+k) (ha : a ≠ 0)
    (hτ : (monicDivisors (normalize a)).card ≤ K) (μ : F[X]) (s : Fin k → F) :
    |(∑ i ∈ choices D a μ s d, counts T g a 0 (whole a s i) 0 * (Fintype.card F:ℝ)^H) -
      counts T g 0 0 0 0| ≤
        (K:ℝ)^2 * (Fintype.card F:ℝ)^(z+H) := by
  have hc : IsCoprime (g 0 0) (-g 1 0) := by
    rw [Matrix.det_fin_two] at hg
    exact ⟨g 1 1,g 0 1,by linear_combination hg⟩
  rw [sum_choices hd he hr a μ s (fun x => counts T g a 0 x 0 * (Fintype.card F:ℝ)^H)]
  simp only [counts,mul_zero,add_zero,sum_mul]
  rw [sum_comm,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (b := ∑ P ∈ T, (K:ℝ)*((Fintype.card F:ℝ)^H *
    (Fintype.card F:ℝ)^(common P a 0).natDegree))
  · refine sum_le_sum fun P hp => ?_
    exact (marginal_unit (ht P hp).1 (ht P hp).2 hc hl a _).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk P hp) (by positivity))
  rw [← mul_sum,← mul_sum]
  have hb : (∑ P ∈ T, (Fintype.card F:ℝ)^(common P a 0).natDegree) ≤
      (K:ℝ)*(Fintype.card F:ℝ)^z := by
    exact_mod_cast (common_average (fun P hp => (ht P hp).1) ha 0).trans
      (Nat.mul_le_mul_right _ hτ)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (by positivity)) (by positivity))
  rw [pow_add]
  exact le_of_eq (by ring)

lemma marginal_right (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D) (hg : g.det = 1)
    (hk : ∀ P ∈ T, (monicDivisors P).card ≤ K) (hd : D.Monic)
    (hr : D.natDegree = r) (hl : l+H = z) (he : d = l+r+k) (ha : a ≠ 0)
    (hτ : (monicDivisors (normalize a)).card ≤ K) (μ : F[X]) (s : Fin k → F) :
    |(∑ i ∈ choices D a μ s d, counts T g 0 a 0 (whole a s i) * (Fintype.card F:ℝ)^H) -
      counts T g 0 0 0 0| ≤
        (K:ℝ)^2 * (Fintype.card F:ℝ)^(z+H) := by
  have h := fun P hp => (ht P hp).1
  have h' : g.adjugate.det = 1 := by rw [Matrix.det_adjugate,hg,one_pow]
  simp_rw [rev_counts h hg]
  exact marginal_left ht h' hk hd hr hl he ha hτ μ s

end DswBreach.Switch
end
end

/- Deviation -/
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


variable {t : Fin k → F} {W : F[X]}

def area (D : F[X]) (z l H : ℕ) (L : Form F[X]) (a b A R : F[X]) :=
  ∑ x : V F l, ∑ y : V F l,
    switched D z L a b (A+D*x.val) (-(R+D*y.val)) * (Fintype.card F:ℝ)^(H+H)

lemma area_eq (hd : D.Monic) (hr : D.natDegree = r) (he : d = l+r+k)
    (hg : g.det = 1) (ha : a ≠ 0) (hb : b ≠ 0) (μ ν : F[X]) (s t : Fin k → F) (z H : ℕ) :
    (∑ i ∈ choices D a μ s d, ∑ j ∈ choices D b ν t d,
      outside (free D z) g hg a b (whole a s i) (whole b t j) * (Fintype.card F:ℝ)^(H+H)) =
    area D z l H (asForm g hg) a b (center D a μ s d) (center D b ν t d) := by
  rw [sum_choices hd he hr a μ s (fun u => ∑ j ∈ choices D b ν t d,
    outside (free D z) g hg a b u (whole b t j) * (Fintype.card F:ℝ)^(H+H)),area]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_choices hd he hr b ν t (fun v => outside (free D z) g hg a b
    (center D a μ s d+D*x.val) v * (Fintype.card F:ℝ)^(H+H))]
  exact sum_congr rfl fun y _ => congrArg (· * (Fintype.card F:ℝ)^(H+H))
    (outside_eq hg hd ha hb z _ _)

def deviation (D : F[X]) (z l H d : ℕ) (p : Frame W k) (e f : Tag F m r) :=
  area D z l H (asForm p.2.val p.2.2.1) e.1.val f.1.val
    (center D e.1.val e.2.val p.1.1 d) (center D f.1.val f.2.val p.1.2 d) -
    counts (free D z) p.2.val 0 0 0 0

lemma center_abs {a b c d ε : ℝ} (h : |b-d| ≤ ε) (h' : |c-d| ≤ ε) :
    |a-b-c+d-(a-d)| ≤ 2*ε := by
  rw [show a-b-c+d-(a-d) = -((b-d)+(c-d)) by ring,abs_neg,two_mul]
  exact (abs_add_le _ _).trans (add_le_add h h')

lemma deviation_bound (hd : D.Monic) (hr : D.natDegree = r) (he : d = l+r+k)
    (hl : l+H = z) (hk : ∀ P ∈ free D z, (monicDivisors P).card ≤ K)
    (p : Frame W k) (e f : Tag F m r) (ha : e.1.val ≠ 0) (hb : f.1.val ≠ 0)
    (hta : (monicDivisors (normalize e.1.val)).card ≤ K)
    (htb : (monicDivisors (normalize f.1.val)).card ≤ K) :
    |remainder d H (free D z) D p e f - deviation D z l H d p e f| ≤
      2*((K:ℝ)^2 * (Fintype.card F:ℝ)^(z+H)) := by
  rw [remainder,deviation,area_eq hd hr he p.2.2.1 ha hb]
  exact center_abs
    (marginal_left (fun _ h => free_spec h) p.2.2.1 hk hd hr hl he ha hta _ _)
    (marginal_right (fun _ h => free_spec h) p.2.2.1 hk hd hr hl he hb htb _ _)

end DswBreach.Switch
end
end

/- DeviationRows -/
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


variable {W : F[X]}

lemma frame_size (W : F[X]) (k : ℕ) : (frameOff W k).card ≤ Fintype.card F^(2*k) := by
  have h : Fintype.card (V F k × (Fin k → F)) = Fintype.card F^(2*k) := by
    rw [Fintype.card_prod,card_V,Fintype.card_fun,Fintype.card_fin,two_mul,pow_add]
  rw [← h,← card_univ]
  refine card_le_card_of_injOn (fun p => (baseC p,p.1.1)) (fun _ _ => mem_univ _) ?_
  exact fun _ _ _ _ e => base_equal (Prod.mk.inj e).1 (Prod.mk.inj e).2

def marked (z d : ℕ) (T : Finset F[X]) (D : F[X]) (p : Frame W k) (u v : Tag F m r) : ℝ :=
  (selected z d T D u.1.val v.1.val p (u.2,v.2) id).card

lemma sum_mass (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (u v : Tag F m r) (ha : u.1.val ≠ 0)
    (hτ : (monicDivisors (normalize u.1.val)).card ≤ K) (p : Frame W k) (d H : ℕ) :
    Table.sumAll (mass (d := d) z H T D u.1.val v.1.val p (u.2,v.2)) ∈
      Set.Icc (0:ℝ) ((K:ℝ)*(Fintype.card F:ℝ)^(z+(H+H))*marked z d T D p u v) := by
  unfold Table.sumAll
  constructor
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => mass_nonneg _ _ _ _ _ _ _ _ i j
  rw [← Fintype.sum_prod_type' (fun i j => mass (d := d) z H T D u.1.val v.1.val p (u.2,v.2) i j)]
  let S := selected z d T D u.1.val v.1.val p (u.2,v.2) id
  rw [← sum_subset (subset_univ S) (fun x _ hx =>
    mass_support z H T D u.1.val v.1.val p (u.2,v.2) x.1 x.2 hx)]
  refine (sum_le_card_nsmul _ _ _ fun x _ => mass_bound ht ha hτ H _ p _ x.1 x.2).trans_eq ?_
  rw [nsmul_eq_mul,mul_comm]
  rfl

lemma scalar {a s b t e : ℝ} (hs : s ∈ Set.Icc 0 t) (h : |a-s-b| ≤ e) :
    a^2 - s^2 ≤ 2*b^2 + 2*|b| *t + 2*e^2 + 2*e*t := by
  have h1 : a-s ≤ |b|+e := by linarith [(abs_le.mp h).2,le_abs_self b]
  have h2 : (a-s-b)^2 ≤ e^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  have h3 := mul_le_mul h1 hs.2 hs.1 (add_nonneg (abs_nonneg _) ((abs_nonneg _).trans h))
  nlinarith [sq_nonneg (a-s-b-b)]

def bill (D : F[X]) (z l H d K : ℕ) (p : Frame W k) (u v : Tag F m r) :=
  2*(deviation D z l H d p u v)^2 + 2*|deviation D z l H d p u v| *
    ((K:ℝ)*(Fintype.card F:ℝ)^(z+(H+H))*marked z d (free D z) D p u v)

def noise (q K : ℝ) (z H : ℕ) := 2*(K^2*q^(z+H))

lemma single_row (hd : D.Monic) (hr : D.natDegree = r) (he : d = l+r+k)
    (hl : l+H = z) (hk : ∀ P ∈ free D z, (monicDivisors P).card ≤ K)
    (hu : ∀ a ∈ frequencies F (m-r), (monicDivisors (normalize a.val)).card ≤ K)
    (p : Frame W k) {u v : Tag F m r} (ha : u ∈ testSet F m r) (hb : v ∈ testSet F m r) :
    excess z H d (free D z) D p u v ≤
      bill D z l H d K p u v + 2*(noise (Fintype.card F) K z H)^2 +
      2*noise (Fintype.card F) K z H*((K:ℝ)*(Fintype.card F:ℝ)^(z+(H+H))) *
       marked z d (free D z) D p u v := by
  have ht (P : F[X]) (h : P ∈ free D z) := free_spec h
  have hu' := hu _ (mem_product.mp ha).1
  have hv' := hu _ (mem_product.mp hb).1
  have ha' := (mem_filter.mp (mem_product.mp ha).1).2
  have hb' := (mem_filter.mp (mem_product.mp hb).1).2
  have hi := deviation_bound hd hr he hl hk p u v ha' hb' hu' hv'
  rw [← ordinary_exact ht] at hi
  rw [excess,bill,mul_assoc (2*noise ..)]
  exact scalar (sum_mass ht u v ha' hu' p d H) hi

end DswBreach.Switch
end
end

/- DeviationBudget -/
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


variable {W : F[X]} {M₀ f : ℕ}
open FruitG1.Collapse

lemma const_rows (hr : r ≤ m) (W : F[X]) (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    overRows W k m r (fun _ _ _ => a) ≤ (Fintype.card F:ℝ)^(2*k+2*m)*a := by
  have h1 : ((frameOff W k).card:ℝ) ≤ (Fintype.card F:ℝ)^(2*k) := by exact_mod_cast frame_size W k
  have h2 : ((testSet F m r).card:ℝ) ≤ (Fintype.card F:ℝ)^m := by exact_mod_cast test_size F m r hr
  simp only [overRows,sum_const,nsmul_eq_mul,show 2*k+2*m=2*k+(m+m) by omega,pow_add,mul_assoc]
  exact mul_le_mul h1 (mul_le_mul h2 (mul_le_mul_of_nonneg_right h2 ha)
    (by positivity) (by positivity)) (by positivity) (by positivity)

def residue_cost (q K : ℝ) (z H k m r : ℕ) :=
  q^(2*k+2*m) * (2*(noise q K z H)^2) +
    2*noise q K z H*(K*q^(z+(H+H)))*(((m-r:ℕ):ℝ)*K^3*q^(2*(m-r)+k+2))

lemma residue_cost_le {q T₀ : ℝ} (hq : 1 ≤ q) (hK : 1 ≤ T₀)
    (hh : H ≤ z) (hr : r ≤ m)
    (he : f+2*r+1 = z+H+m) (hf : f = 2*z+k) (hm : k+m ≤ 2*z+M₀) :
    residue_cost q T₀ z H k m r ≤
      (8+4*((m-r:ℕ):ℝ))*T₀^7*q^(2*z+f+2*H+m+5+M₀) := by
  let u := ((m-r:ℕ):ℝ)
  let n := 2*z+f+2*H+m+5+M₀
  unfold residue_cost noise
  have h1 : T₀^4*q^((2*k+2*m)+2*(z+H)) ≤ T₀^7*q^n :=
    mul_le_mul (pow_le_pow_right₀ hK (by decide)) (pow_le_pow_right₀ hq
      (by unfold n;omega)) (by positivity) (by positivity)
  have h2 : T₀^6*q^((z+H)+(z+(H+H))+(2*(m-r)+k+2)) ≤ T₀^7*q^n :=
    mul_le_mul (pow_le_pow_right₀ hK (by decide)) (pow_le_pow_right₀ hq
      (by unfold n;omega)) (by positivity) (by positivity)
  calc
    _ = 8*(T₀^4*q^((2*k+2*m)+2*(z+H))) +
      4*u*(T₀^6*q^((z+H)+(z+(H+H))+(2*(m-r)+k+2))) := by
      unfold u
      simp only [pow_add,pow_mul]
      ring
    _ ≤ 8*(T₀^7*q^n)+4*u*(T₀^7*q^n) :=
      (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by unfold u;positivity)))
    _ = _ := by unfold u n;ring

lemma aggregate_rows (hd : D.Monic) (hr : D.natDegree = r) (he : d = l+r+k)
    (hl : l+H = z) (hm : m-r = d+1) (hτ : lossAt F (z+2*(d+k)) K) (W : F[X]) :
    need W z H m k r d (free D z) D ≤
      overRows W k m r (bill D z l H d K) + residue_cost (Fintype.card F) K z H k m r := by
  have ht (P : F[X]) (hP : P ∈ free D z) : (monicDivisors P).card ≤ K := by
    have hp := (free_spec hP).1
    exact hτ P hp.1.ne_zero (by rw [hp.2]; omega)
  have hu (a : V F (m-r)) (ha : a ∈ frequencies F (m-r)) :
      (monicDivisors (normalize a.val)).card ≤ K := by
    have hh := freq_degree ha
    exact hτ _ (monic_normalize (mem_filter.mp ha).2).ne_zero (by rw [natDegree_normalize];omega)
  let q : ℝ := Fintype.card F
  have h1 := const_rows (m := m) (r := r) (by omega) W k (by unfold noise q; positivity :
    0 ≤ 2*(noise q K z H)^2)
  have h2 := off_singles (z := z) (fun _ (h : _ ∈ free D z) => (free_spec h).2) hd hr hm W
    (k := k) (K := K) (fun a ha h => hτ a ha (by omega))
  have h3 := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by unfold noise q;positivity :
    0 ≤ 2*noise q K z H*((K:ℝ)*q^(z+(H+H)))))
  apply le_trans _ (add_le_add le_rfl h3)
  unfold need
  simp only [overRows,mul_sum,← sum_add_distrib,← add_assoc]
  refine sum_le_sum fun p _ => sum_le_sum fun _ hi => sum_le_sum fun _ hj => ?_
  simpa only [← add_assoc,marked,q] using single_row hd hr he hl ht hu p hi hj


theorem gram_estimate {ψ : AddChar F ℂ} (hd : D.Monic) (hr : D.natDegree = r)
    (hz : H ≤ z) (hK : 1 ≤ K) (hb : r < m)
    (he : f+2*r+1 = z+H+m) (hf : f = 2*z+k)
    (hτ : lossAt F (z+2*(k+(z+r+k-H+k))) K) (W : F[X])
    (hm : k+m ≤ 2*z+M₀) (hH : m ≤ 2*H+M₀) (hh : 0 < H) (hψ : ψ ≠ 1)
    (E : Finset (F[X] × F[X])) (hE : E ⊆ free D z ×ˢ free D z)
    (hc : ∀ p ∈ E, IsCoprime p.1 p.2) :
    (∑ p ∈ E, ‖leftGram (p.1*p.2*W) (effective ψ p.1 p.2 D z H m f)‖) ≤
      (((Fintype.card F:ℝ)^r)⁻¹)^2 *
      (overRows W k m r (bill D z (z-H) H (z+r+k-H) K) +
        (27+17*((m-r:ℕ):ℝ))*(K:ℝ)^7*(Fintype.card F:ℝ)^(2*z+f+2*H+m+5+M₀)) := by
  have hq : 1 ≤ (Fintype.card F:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hk : 1 ≤ (K:ℝ) := Nat.one_le_cast.mpr hK
  apply (corrected_reduction (fun _ h => free_spec h) hd hr hz hK hb he hf
    (fun a ha h => hτ a ha (by omega)) W hm hH hh hψ E hE hc).trans
  have h1 := aggregate_rows (d := z+r+k-H) (m := m) (k := k) (K := K)
    hd hr (by omega) (Nat.sub_add_cancel hz) (by omega) (fun a ha h => hτ a ha (by omega)) W
  have h2 := residue_cost_le hq hk hz hb.le he hf hm
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (add_le_add (h1.trans (add_le_add le_rfl h2)) le_rfl).trans_eq (by ring)

end DswBreach.Switch
end
end
