import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Polynomial continuation from ordered products to arbitrary words. -/
namespace PinWord
noncomputable section
open Filter
variable {k A I : Type} [Field k] [Group A]

def values (U : I → k → A) : Set A := {x | ∃ i a, x = U i a}
def family (U : I → k → A) := Subgroup.closure (values U)
def gens (D : Subgroup A) (U V : I → k → A) : Set A :=
  {x | x ∈ D ∨ x ∈ values U ∨ x ∈ values V}
def cell (D : Subgroup A) (U V : I → k → A) (x : A) :=
  ∃ l ∈ family V, ∃ d ∈ D, ∃ r ∈ family U, x = l*d*r

structure Rules (D : Subgroup A) (U V : I → k → A) : Prop where
  invU : ∀ i a, (U i a)⁻¹ = U i (-a)
  invV : ∀ i a, (V i a)⁻¹ = V i (-a)
  normU : ∀ d ∈ D, ∀ r ∈ family U, d⁻¹*r*d ∈ family U
  normV : ∀ d ∈ D, ∀ l ∈ family V, d*l*d⁻¹ ∈ family V
  exchange : ∀ i a j, ∃ b : k, ∀ t : k, 1+b*t ≠ 0 →
      ∃ d ∈ D, ∃ r ∈ family U, U i a * V j t = V j (t/(1+b*t))*d*r

variable {D : Subgroup A} {U V : I → k → A}

theorem mobius (b : k) {P : k → Prop} (hp : ∀ᶠ t in cofinite, P t) :
    ∀ᶠ t in cofinite, 1+b*t ≠ 0 ∧ P (t/(1+b*t)) := by
  have hi : Function.Injective (fun x : k => x⁻¹+b) :=
    fun _ _ h => inv_injective (add_right_cancel h)
  have ht := hi.tendsto_cofinite
  have ht' := (show Function.Injective (fun x : k => x⁻¹) from inv_injective).tendsto_cofinite.comp ht
  filter_upwards [eventually_cofinite_ne 0,ht.eventually (eventually_cofinite_ne 0),
    ht'.eventually hp] with t h0 h1 h2
  change t⁻¹+b ≠ 0 at h1
  change P ((t⁻¹+b)⁻¹) at h2
  have eq : 1+b*t = (t⁻¹+b)*t := by rw [add_mul,inv_mul_cancel₀ h0]
  rw [eq, mul_comm (t⁻¹+b), ← div_div, div_self h0, one_div]
  exact ⟨mul_ne_zero h0 h1,h2⟩


theorem cell_torus (h : Rules D U V) {x y : A} (hx : cell D U V x) (hy : y ∈ D) :
    cell D U V (x*y) := by
  obtain ⟨l,hl,d,hd,r,hr,rfl⟩ := hx
  refine ⟨l,hl,d*y,D.mul_mem hd hy,_,h.normU y hy r hr,?_⟩
  simp only [mul_assoc,mul_inv_cancel_left]

omit [Field k] in
theorem cell_pos {x y : A} (hx : cell D U V x) (hy : y ∈ family U) :
    cell D U V (x*y) := by
  obtain ⟨l,hl,d,hd,r,hr,rfl⟩ := hx
  exact ⟨l,hl,d,hd,r*y,(family U).mul_mem hr hy,mul_assoc _ _ _⟩

theorem push (h : Rules D U V) (j : I) {r : A} (hr : r ∈ family U) :
    ∀ᶠ t in cofinite, cell D U V (r * V j t) := by
  have step (x : A) (hx : ∀ᶠ t in cofinite, cell D U V (x*V j t))
      (i : I) (a : k) : ∀ᶠ t in cofinite, cell D U V (x*U i a*V j t) := by
    obtain ⟨b,hb⟩ := h.exchange i a j
    filter_upwards [mobius b hx] with t ht
    obtain ⟨d,hd,p,hp,hq⟩ := hb t ht.1
    rw [mul_assoc,hq,← mul_assoc,← mul_assoc]
    exact cell_pos (cell_torus h ht.2 hd) hp
  refine Subgroup.closure_induction_right (s := values U)
    (p := fun x _ => ∀ᶠ t in cofinite, cell D U V (x*V j t)) ?_ ?_ ?_ hr
  · exact Eventually.of_forall (fun t =>
      ⟨V j t,Subgroup.subset_closure ⟨j,t,rfl⟩,1,D.one_mem,1,(family U).one_mem,by simp⟩)
  · rintro x _ _ ⟨i,a,rfl⟩ hx
    exact step x hx i a
  · rintro x _ _ ⟨i,a,rfl⟩ hx
    rw [h.invU]
    exact step x hx i (-a)

theorem cell_neg (h : Rules D U V) {x : A} (hx : cell D U V x) (j : I) :
    ∀ᶠ t in cofinite, cell D U V (x * V j t) := by
  obtain ⟨l,hl,d,hd,r,hr,rfl⟩ := hx
  filter_upwards [push h j hr] with t ht
  obtain ⟨l',hl',d',hd',r',hr',he⟩ := ht
  refine ⟨_,(family V).mul_mem hl (h.normV d hd l' hl'),_,D.mul_mem hd hd',_,hr',?_⟩
  rw [mul_assoc,he]
  simp only [mul_assoc,inv_mul_cancel_left]


/-- Only polynomial dependence along translates of the negative curves is used. -/
def Regular (V : I → k → A) (P : A → k) : Prop :=
  ∀ x y : A, ∀ j, ∃ f : Polynomial k, ∀ t, P (x * V j t * y) = f.eval t

theorem dense [Infinite k] (h : Rules D U V) {P : A → k} (hp : Regular V P)
    (hz : ∀ x, cell D U V x → P x = 0) {w : A} (hw : w ∈ Subgroup.closure (gens D U V)) :
    P w = 0 := by
  let Z := fun y : A => ∀ x, cell D U V x → P (x*y) = 0
  have extend (y g : A) (hy : Z y) (hg : g ∈ gens D U V) : Z (g*y) := by
    intro x hx
    rw [← mul_assoc]
    rcases hg with hd|hu|⟨j,a,rfl⟩
    · exact hy _ (cell_torus h hx hd)
    · exact hy _ (cell_pos hx (Subgroup.subset_closure hu))
    obtain ⟨f,hf⟩ := hp x y j
    have hh : ∀ᶠ t in cofinite, f.eval t = (0 : Polynomial k).eval t := by
      filter_upwards [cell_neg h hx j] with t ht
      rw [← hf,hy _ ht,Polynomial.eval_zero]
    have eq := Polynomial.eq_of_infinite_eval_eq f 0 (frequently_cofinite_iff_infinite.mp hh.frequently)
    rw [hf,eq,Polynomial.eval_zero]
  have hinv (g : A) (hg : g ∈ gens D U V) : g⁻¹ ∈ gens D U V := by
    rcases hg with hd|⟨i,a,rfl⟩|⟨j,t,rfl⟩
    · exact Or.inl (D.inv_mem hd)
    · exact Or.inr (Or.inl ⟨i,-a,h.invU i a⟩)
    · exact Or.inr (Or.inr ⟨j,-t,h.invV j t⟩)
  have hw' : Z w := by
    refine Subgroup.closure_induction_left (s := gens D U V) (p := fun x _ => Z x)
      ?_ (fun g hg y _ hy => extend y g hy hg)
      (fun g hg y _ hy => extend y _ hy (hinv _ hg)) hw
    intro x hx
    rw [mul_one]
    exact hz x hx
  simpa only [one_mul] using hw' 1
    ⟨1,(family V).one_mem,1,D.one_mem,1,(family U).one_mem,by simp⟩

end
end PinWord


namespace PinWord
noncomputable section
open Finset
variable {k A I : Type} [Field k] [Group A] {n : ℕ}
variable {D : Subgroup A} {U V : I → k → A} {z : A}

theorem regular_const (V : I → k → A) (a : k) : Regular V (fun _ => a) :=
  fun _ _ _ => ⟨Polynomial.C a,fun _ => (Polynomial.eval_C).symm⟩

theorem Regular.mul {f g : A → k} (hf : Regular V f) (hg : Regular V g) :
    Regular V (fun a => f a * g a) := by
  intro x y j
  obtain ⟨p,hp⟩ := hf x y j
  obtain ⟨q,hq⟩ := hg x y j
  exact ⟨p*q,fun a => by simp only [hp,hq,Polynomial.eval_mul]⟩

theorem Regular.sub {f g : A → k} (hf : Regular V f) (hg : Regular V g) :
    Regular V (fun a => f a - g a) := by
  intro x y j
  obtain ⟨p,hp⟩ := hf x y j
  obtain ⟨q,hq⟩ := hg x y j
  exact ⟨p-q,fun a => by simp only [hp,hq,Polynomial.eval_sub]⟩

def Read (D : Subgroup A) (U V : I → k → A) (z : A) (c : A → k) :=
  ∃ P Q : A → k, Regular V P ∧ Regular V Q ∧ P z = 1 ∧ Q z = 1 ∧
    ∀ l ∈ family V, ∀ d ∈ D, ∀ r ∈ family U, P (l*d*r) = c d * Q (l*d*r)

theorem read_one : Read D U V z (fun _ => 1) :=
  ⟨_,_,regular_const V 1,regular_const V 1,rfl,rfl,fun _ _ _ _ _ _ => by simp⟩

theorem Read.mul {c e : A → k} (hc : Read D U V z c) (he : Read D U V z e) :
    Read D U V z (fun d => c d * e d) := by
  obtain ⟨f,g,hf,hg,h1,h2,h3⟩ := hc
  obtain ⟨p,q,hp,hq,h4,h5,h6⟩ := he
  refine ⟨_,_,hf.mul hp,hg.mul hq,by rw [h1,h4,one_mul],by rw [h2,h5,one_mul],?_⟩
  intro l hl d hd r hr
  rw [h3 l hl d hd r hr,h6 l hl d hd r hr]
  ring

theorem value [Infinite k] (h : Rules D U V) (hz : z ∈ Subgroup.closure (gens D U V))
    {c f : A → k} (hc : Read D U V z c) (hf : Regular V f)
    (he : ∀ l ∈ family V, ∀ d ∈ D, ∀ r ∈ family U, f (l*d*r) = c d) : f z = 1 := by
  obtain ⟨p,q,hp,hq,h1,h2,h3⟩ := hc
  have hh := dense h ((hf.mul hq).sub hp) (by
    rintro _ ⟨l,hl,d,hd,r,hr,rfl⟩
    rw [he l hl d hd r hr,h3 l hl d hd r hr,sub_self]) hz
  rwa [h1,h2,mul_one,sub_eq_zero] at hh

abbrev Arr (n : ℕ) (k : Type) := Fin n → Fin n → k
def tri (w : Fin n → ℤ) (L : Arr n k) :=
  (∀ i, L i i = 1) ∧ ∀ i j, i ≠ j → w i ≤ w j → L i j = 0

def form (S : Finset (Fin n)) (L R : Arr n k) (c : Fin n → k) (i j : Fin n) :=
  ∑ a ∈ S, L i a * c a * R j a
def dropAt (F : A → Arr n k) (i : Fin n) (x : A) (a b : Fin n) :=
  F x i i * F x a b - F x a i * F x i b

structure Stage (D : Subgroup A) (U V : I → k → A) (w : Fin n → ℤ)
    (c : A → Fin n → k) (S : Finset (Fin n)) (s : A → k) (F : A → Arr n k) : Prop where
  reg : ∀ i j, Regular V (fun a => F a i j)
  shape : ∀ l ∈ family V, ∀ d ∈ D, ∀ r ∈ family U,
    ∃ L R : Arr n k, tri w L ∧ tri w R ∧
      ∀ i j, F (l*d*r) i j = s d * form S L R (c d) i j

variable {w : Fin n → ℤ} {S : Finset (Fin n)} {s : A → k} {F : A → Arr n k}
  {c : A → Fin n → k} {i : Fin n}
def least (w : Fin n → ℤ) (S : Finset (Fin n)) (i : Fin n) :=
  i ∈ S ∧ ∀ j ∈ S, w i ≤ w j


theorem first_row {L R : Arr n k} (h : least w S i) (hl : tri w L)
    (b : Fin n → k) (j : Fin n) : form S L R b i j = b i * R j i := by
  unfold form
  rw [sum_eq_single_of_mem i h.1]
  · rw [hl.1,one_mul]
  intro a ha ne
  rw [hl.2 i a (Ne.symm ne) (h.2 a ha),zero_mul,zero_mul]

theorem first_col {L R : Arr n k} (h : least w S i) (hr : tri w R)
    (b : Fin n → k) (j : Fin n) : form S L R b j i = L j i * b i := by
  unfold form
  rw [sum_eq_single_of_mem i h.1]
  · rw [hr.1,mul_one]
  intro a ha ne
  rw [hr.2 i a (Ne.symm ne) (h.2 a ha),mul_zero]

theorem Stage.drop (hf : Stage D U V w c S s F) (hi : least w S i) :
    Stage D U V w c (S.erase i) (fun d => s d * s d * c d i) (dropAt F i) := by
  refine ⟨fun a b => ((hf.reg i i).mul (hf.reg a b)).sub ((hf.reg a i).mul (hf.reg i b)),?_⟩
  intro l hl d hd r hr
  obtain ⟨L,R,hL,hR,eq⟩ := hf.shape l hl d hd r hr
  refine ⟨L,R,hL,hR,?_⟩
  intro a b
  unfold dropAt
  rw [eq,eq,eq,eq,first_row hi hL,hR.1,first_col hi hR,first_row hi hL]
  have hsum : form S L R (c d) a b = L a i * c d i * R b i + form (S.erase i) L R (c d) a b :=
    (add_sum_erase S _ hi.1).symm
  rw [hsum]
  ring


theorem Stage.diag (hf : Stage D U V w c S s F) (hi : least w S i)
    (l) (hl : l ∈ family V) (d) (hd : d ∈ D) (r) (hr : r ∈ family U) :
    F (l*d*r) i i = s d * c d i := by
  obtain ⟨L,R,hL,hR,eq⟩ := hf.shape l hl d hd r hr
  rw [eq,first_row hi hL,hR.1,mul_one]

theorem Stage.read {S : Finset (Fin n)} {s : A → k} {F : A → Arr n k} (hf : Stage D U V w c S s F) (hs : Read D U V z s)
    (hI : ∀ i ∈ S, ∀ j ∈ S, F z i j = if i=j then 1 else 0)
    (j : Fin n) (hj : j ∈ S) : Read D U V z (fun d => c d j) := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image S w ⟨j,hj⟩
  have hm : least w S i := ⟨hi,hmin⟩
  have hci : Read D U V z (fun d => c d i) := by
    obtain ⟨p,q,hp,hq,h1,h2,h3⟩ := hs
    refine ⟨_,p,(hf.reg i i).mul hq,hp,?_,h1,?_⟩
    · simp [hI i hi i hi,h2]
    intro l hl d hd r hr
    rw [hf.diag hm l hl d hd r hr,h3 l hl d hd r hr]
    ring
  by_cases h : j = i
  · exact h.symm ▸ hci
  refine Stage.read (hf.drop hm) ((hs.mul hs).mul hci) ?_ j (mem_erase.mpr ⟨h,hj⟩)
  intro a ha b hb
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  obtain ⟨_,hb⟩ := mem_erase.mp hb
  simp [dropAt,hI i hi i hi,hI a ha b hb,hI a ha i hi,hne]
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hi


theorem Stage.least_eq [Infinite k] (h : Rules D U V) (hz : z ∈ Subgroup.closure (gens D U V))
    (hf : Stage D U V w c S s F) (hi : least w S i) (hs : Read D U V z s)
    (hc : Read D U V z (fun d => c d i)) : F z i i = 1 :=
  value h hz (hs.mul hc) (hf.reg i i) (hf.diag hi)

theorem Stage.zero [Infinite k] (h : Rules D U V) (hz : z ∈ Subgroup.closure (gens D U V))
    (hf : Stage D U V w c S s F) (hi : least w S i) (j : Fin n) (hj : j ≠ i)
    (hw : w j ≤ w i) : F z i j = 0 := by
  apply dense h (hf.reg i j) _ hz
  rintro _ ⟨l,hl,d,hd,r,hr,rfl⟩
  obtain ⟨L,R,hL,hR,eq⟩ := hf.shape l hl d hd r hr
  rw [eq,first_row hi hL,hR.2 j i hj hw,mul_zero,mul_zero]

def applyRow (B : Arr n k) (v : Fin n → k) (a : Fin n) :=
  ∑ b, B a b * v b

omit [Group A] in
theorem drop_apply {v : Fin n → k} (he : F z i i = 1) (hz : applyRow (F z) v i = 0)
    (a : Fin n) : applyRow (dropAt F i z) v a = applyRow (F z) v a := by
  unfold applyRow at hz ⊢
  simp only [dropAt,he,one_mul,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,hz,mul_zero,sub_zero]

/-- No denominator is evaluated at a singular parameter. The conclusion
    also applies to weight blocks of dimension greater than one. -/
theorem Stage.pivot [Infinite k] (h : Rules D U V) (hz : z ∈ Subgroup.closure (gens D U V))
    {S : Finset (Fin n)} {s : A → k} {F : A → Arr n k}
    (hf : Stage D U V w c S s F) (hs : Read D U V z s)
    (hc : ∀ j, Read D U V z (fun d => c d j))
    (v : Fin n → k) (a : Fin n) (ha : a ∈ S)
    (hv : ∀ j, w a < w j → v j = 0)
    (h0 : ∀ j, w j < w a → applyRow (F z) v j = 0) :
    applyRow (F z) v a = v a := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image S w ⟨a,ha⟩
  have hm : least w S i := ⟨hi,hmin⟩
  by_cases hw : w i < w a
  · have he := hf.least_eq h hz hm hs (hc i)
    have hd := drop_apply he (h0 i hw)
    rw [← hd a]
    refine Stage.pivot h hz (hf.drop hm) ((hs.mul hs).mul (hc i)) hc v a
      (mem_erase.mpr ⟨fun e => hw.ne (congrArg w e.symm),ha⟩) hv ?_
    intro j hj
    rw [hd,h0 j hj]
  have hm' : least w S a := ⟨ha,fun j hj => (le_of_not_gt hw).trans (hmin j hj)⟩
  unfold applyRow
  rw [sum_eq_single_of_mem a (mem_univ a)]
  · rw [hf.least_eq h hz hm' hs (hc a),one_mul]
  intro j _ hj
  rcases le_or_gt (w j) (w a) with hle|hgt
  · rw [hf.zero h hz hm' j hj hle,zero_mul]
  · rw [hv j hgt,mul_zero]
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hi


theorem Read.congr {f g : A → k} (hf : Read D U V z f) (he : ∀ d ∈ D, f d = g d) :
    Read D U V z g := by
  obtain ⟨p,q,hp,hq,h1,h2,h3⟩ := hf
  exact ⟨p,q,hp,hq,h1,h2,fun l hl d hd r hr => by rw [← he d hd,h3 l hl d hd r hr]⟩

theorem Read.inv {f : A → k} (hf : Read D U V z f) (he : ∀ d ∈ D, f d ≠ 0) :
    Read D U V z (fun d => (f d)⁻¹) := by
  obtain ⟨p,q,hp,hq,h1,h2,h3⟩ := hf
  refine ⟨q,p,hq,hp,h2,h1,?_⟩
  intro l hl d hd r hr
  rw [h3 l hl d hd r hr,inv_mul_cancel_left₀ (he d hd)]

theorem Read.pow {f : A → k} (hf : Read D U V z f) (a : ℕ) :
    Read D U V z (fun d => f d ^ a) := by
  induction a with
  | zero => simpa only [pow_zero] using (read_one (D := D) (U := U) (V := V) (z := z))
  | succ a ih => simpa only [pow_succ] using ih.mul hf

theorem Read.zpow {f : A → k} (hf : Read D U V z f) (he : ∀ d ∈ D, f d ≠ 0) (a : ℤ) :
    Read D U V z (fun d => f d ^ a) := by
  cases a with
  | ofNat n => simpa using (hf.pow n)
  | negSucc n => simpa [zpow_negSucc,inv_pow] using (hf.inv he).pow (n+1)


theorem read_prod {f : Fin n → A → k} (hf : ∀ i, Read D U V z (f i)) (s : Finset (Fin n)) :
    Read D U V z (fun d => ∏ i ∈ s, f i d) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using (read_one (D := D) (U := U) (V := V) (z := z))
  | @insert i s hi ih => simpa only [prod_insert hi] using (hf i).mul ih

/-- Fraction-free comparison across the two sides of the paired word.
    Only the first projection is required to equal the identity. -/
theorem kernel_pivot [Infinite k] {m : ℕ} {b : A → Fin m → k} {t : Fin m → ℤ}
    {Y : A → Arr m k} (h : Rules D U V) (hz : z ∈ Subgroup.closure (gens D U V))
    (hf : Stage D U V w c univ (fun _ => 1) F)
    (hy : Stage D U V t b univ (fun _ => 1) Y)
    (hI : ∀ i j, F z i j = if i=j then 1 else 0)
    (hne : ∀ d ∈ D, ∀ i, c d i ≠ 0)
    (hrel : ∀ j, ∃ e : Fin n → ℤ, ∀ d ∈ D, b d j = ∏ i, c d i ^ e i)
    (v : Fin m → k) (a : Fin m) (hv : ∀ j, t a < t j → v j = 0)
    (h0 : ∀ j, t j < t a → applyRow (Y z) v j = 0) : applyRow (Y z) v a = v a := by
  have hc (i : Fin n) : Read D U V z (fun d => c d i) :=
    hf.read read_one (fun x _ y _ => hI x y) i (mem_univ i)
  refine hy.pivot h hz read_one ?_ v a (mem_univ a) hv h0
  intro j
  obtain ⟨e,he⟩ := hrel j
  have hh := read_prod (f := fun i d => c d i ^ e i)
    (fun i => (hc i).zpow (fun d hd => hne d hd i) (e i)) univ
  exact hh.congr (fun d hd => (he d hd).symm)

end
end PinWord
