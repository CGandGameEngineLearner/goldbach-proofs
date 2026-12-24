import Mathlib
import Conjectures.AiFoundations.ReluCoverTransfer

/-!
Superpolynomial width for the pair-feature dictionary.

First transfer the identity to a face where each nonlinear row has a bounded
vertex cover. At every subsequent stage we restrict and identify variables
by an alternating sum. Each original row has only boundedly many possible
sets of surviving centers. We arrange a common sequence of groupings using
these sets alone, independently of the possibly exponential expansion of
the identity. One center per stage is lost. The final odd part is linear.

The initial change of coordinates is adapted from my cover-transfer consumer.
The linear extension of eventual evaluation is adapted from my proof of
ReluMaxAllArities. Both are included here to minimize imports.
-/
namespace PairGate
open Finset Equiv Filter
noncomputable section

variable {m n q r : ℕ} {T : Finset (Fin n)}

abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

def full (U : Mat n) (x : Fin n → ℝ) :=
  ∑ i, ∑ j, U i j * max (x i) (x j)

def face (U : Mat n) (T : Finset (Fin n)) (x : Fin n → ℝ) :=
  ∑ i ∈ T, ∑ j, if j ∈ T then U i j * max (x i) (x j) else (U i j + U j i) * x i

def frame (U : Mat n) (T : Finset (Fin n)) (k : ℕ) :=
  ∃ C : Finset (Fin n), #C ≤ k ∧ ∀ i ∈ T, ∀ j ∈ T,
    (i ≠ j ∧ U i j + U j i ≠ 0) → i ∈ C ∨ j ∈ C

def Realizes (U : Fin q → Mat m) (b v : Fin q → ℝ) :=
  ∀ x, ∃ i, (∀ j, x j ≤ x i) ∧
      (∑ t, b t * full (U t) x) + (∑ t, v t * max 0 (full (U t) x)) = x i

def Framed (k : ℕ) (U : Fin q → Mat m) (v : Fin q → ℝ) :=
  ∀ i, v i ≠ 0 → frame (U i) univ k ∧ full (U i) (fun _ => 1) = 0

def bounded (m k q : ℕ) :=
  ∃ U : Fin q → Mat m, ∃ b v : Fin q → ℝ, Framed k U v ∧ Realizes U b v

variable (e : Fin m ≃ T)

def relabel (U : Mat n) : Mat m := fun i j =>
  U (e i) (e j) + if i = j then ∑ a ∈ Tᶜ, (U (e i) a + U a (e i)) else 0

theorem sum_change (f : Fin n → ℝ) :
    ∑ i, f (e i) = ∑ j ∈ T, f j := by
  rw [← sum_attach T f]
  exact e.sum_comp (fun v => f v)

theorem relabel_val (U : Mat n) (x : Fin m → ℝ)
    (y : Fin n → ℝ) (hy : ∀ i, y (e i) = x i) :
    full (relabel e U) x = face U T y := by
  unfold full face
  rw [← sum_change e]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_sum_compl T (fun j =>
    if j ∈ T then U (e i) j * max (y (e i)) (y j) else (U (e i) j + U j (e i)) * y (e i))]
  rw [← sum_change e]
  simp only [relabel,add_mul,ite_mul,zero_mul,sum_add_distrib,
    show ∀ j, (e j).val ∈ T from fun j => (e j).property,ite_true,hy,sum_ite_eq,mem_univ,max_self]
  apply congrArg (_ + ·)
  rw [sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [ite_eq_right (mem_compl.mp hj)]

theorem relabel_frame (U : Mat n) (h : frame U T r) : frame (relabel e U) univ r := by
  obtain ⟨C,hc,he⟩ := h
  let D := univ.filter fun i => (e i).val ∈ C
  have inj : Function.Injective (fun i => (e i).val) :=
    fun _ _ eq => e.injective (Subtype.ext eq)
  have hd : #D ≤ #C := by
    rw [← card_image_of_injective D inj]
    exact card_le_card (image_subset_iff.mpr fun i hi => (mem_filter.mp hi).2)
  refine ⟨D,hd.trans hc,fun i _ j _ hij => ?_⟩
  have ne := hij.1
  have nz : U (e i) (e j) + U (e j) (e i) ≠ 0 := by
    simpa [relabel,ne,ne.symm] using hij.2
  have z := he _ (e i).property _ (e j).property ⟨inj.ne ne,nz⟩
  simpa [D] using z


theorem on_fin (U : Fin q → Mat n) (b v : Fin q → ℝ) (L : Finset (Fin q))
    (ht : #T = m)
    (hl : ∀ k ∈ L, face (U k) T (fun _ => 1) = 0 ∧ frame (U k) T r)
    (hf : ∀ x, ∃ i ∈ T, (∀ j ∈ T, x j ≤ x i) ∧
      (∑ t, b t * face (U t) T x) + (∑ t ∈ L, v t * max 0 (face (U t) T x)) = x i) :
    bounded m r q := by
  let g : Fin m ≃ T := (Fintype.equivFinOfCardEq (by simpa using ht : Fintype.card T = m)).symm
  refine ⟨fun t => relabel g (U t),b,fun t => if t ∈ L then v t else 0,?_,?_⟩
  · intro t hv
    have h : t ∈ L := by by_contra hn;simp [hn] at hv
    refine ⟨relabel_frame g _ (hl t h).2,?_⟩
    rw [relabel_val g _ _ (fun _ => 1) (fun _ => rfl),(hl t h).1]
  intro x
  let y : Fin n → ℝ := fun i => if h : i ∈ T then x (g.symm ⟨i,h⟩) else 0
  have e : ∀ i, y (g i) = x i := fun i => by simp [y,(g i).property]
  obtain ⟨i,hi,hx,eq⟩ := hf y
  refine ⟨g.symm ⟨i,hi⟩,fun j => ?_,?_⟩
  · have h := hx _ (g j).property
    rwa [e,show y i = x (g.symm ⟨i,hi⟩) by simp [y,hi]] at h
  simp only [fun t => relabel_val g (U t) x y e,ite_mul,zero_mul,← sum_filter,
    filter_mem_eq_inter,univ_inter,eq]
  simp [y,hi]

def Exact (n q : ℕ) :=
  ∃ U : Fin q → Fin n → Fin n → ℝ, ∃ v : Fin q → ℝ,
    ∀ x : Fin n → ℝ, ∃ i : Fin n, (∀ j, x j ≤ x i) ∧
    (∑ t, v t * max 0 (∑ a, ∑ b, U t a b * max (x a) (x b))) = x i

def C (r m : ℕ) : ℕ :=
  let B := 8*(2*r+1)
  B * (8*m*(2*B+1)^2)^r

theorem localize (hm : 5 ≤ m) (hn : m ≤ n) (hr : 2 ≤ r) (hrm : r ≤ m)
    (he : Exact n q) (h : C r m * q < n^r) : 2 < r ∧ bounded m (r-1) q := by
  classical
  obtain ⟨U,v,he⟩ := he
  have t := Conjectures.AiFoundations.ReluCoverTransfer n q m r hm hn hr hrm U v (fun _ => 0)
  dsimp only at t
  simp only [zero_mul,sum_const_zero,zero_add] at t
  have step := t he
  have flt (p : Fin q → Prop) [DecidablePred p] :
      C r m * #(univ.filter p) < n^r :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _
      ((card_filter_le _ _).trans (by simp : #(univ : Finset (Fin q)) ≤ q))) h
  obtain ⟨h₂,T,ht,L,hl,b,hb⟩ := step (flt _)
  refine ⟨h₂,on_fin U b v L ht (fun k hk => ?_) hb⟩
  obtain ⟨_,hz,A,ha,hh⟩ := hl k hk
  exact ⟨hz,A,by omega,hh⟩


variable {k : ℕ}

/-- A witness in dimension m^8 with at most m^k rows would already give an
m-dimensional witness of the same length with k centers per active row. -/
theorem compress (hm : 60 ≤ m) (hk : 2 ≤ k) (hkm : k+1 ≤ m)
    (hq : q ≤ m^k) (he : Exact (m^8) q) : bounded m k q := by
  have hp : 1 < m := by omega
  have le : m ≤ m^8 := Nat.le_self_pow (by decide) m
  apply (localize (by omega : 5 ≤ m) le (by omega : 2 ≤ k+1) hkm he ?_).2
  let B := 8*(2*(k+1)+1)
  have hB : 2*B+1 ≤ m^2 := by
    have : 60*m ≤ m*m := Nat.mul_le_mul_right m hm
    rw [pow_two]
    unfold B
    omega
  have h0 : 8*m*(2*B+1)^2 ≤ m^6 := by
    calc
      _ ≤ m*m*(m^2)^2 := Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_left hB _)
      _ = _ := by ring
  calc
    C (k+1) m * q ≤ m^2 * (m^6)^(k+1) * m^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega : B ≤ m^2) (Nat.pow_le_pow_left h0 _)) hq
    _ = m^(2+6*(k+1)+k) := by rw [← pow_mul,← pow_add,← pow_add]
    _ < m^(8*(k+1)) := Nat.pow_lt_pow_right hp (by omega)
    _ = (m^8)^(k+1) := pow_mul _ _ _


end
end PairGate

namespace PairErasure
noncomputable section
open Filter Finset
open scoped Classical

abbrev FunR (I : Type) := (I → ℝ) → ℝ

variable {I J : Type} {n m k q : ℕ}

def low (i j : I) : FunR I := fun x => min (x i) (x j)
def plain (I : Type) : Submodule ℝ (FunR I) :=
  Submodule.span ℝ {f | ∃ i j, f = low i j}

theorem low_mem (i j : I) : low i j ∈ plain I :=
  Submodule.subset_span ⟨i, j, rfl⟩

theorem coord_mem (i : I) : (fun x : I → ℝ => x i) ∈ plain I := by
  have h : low i i = (fun x => x i) := by funext x; simp [low]
  rw [← h]
  exact low_mem i i

def hinge (f : FunR I) : FunR I := fun x => max 0 (f x)

def pre (h : I → J) : FunR I →ₗ[ℝ] FunR J where
  toFun f x := f (x ∘ h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pre_mem (h : I → J) {f : FunR I} (hf : f ∈ plain I) :
    pre h f ∈ plain J := by
  change f ∈ (plain J).comap (pre h)
  refine (Submodule.span_le.mpr ?_ : plain I ≤ _) hf
  rintro _ ⟨i, j, rfl⟩
  exact low_mem (h i) (h j)

theorem eventuallyLinear (F : Filter ℝ) [F.NeBot] :
    ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ f : ℝ → ℝ, ∀ c, (∀ᶠ t in F, f t = c) → L f = c := by
  let Z : Submodule ℝ (ℝ → ℝ) := by
    refine ⟨⟨⟨{f | ∀ᶠ t in F, f t = 0},?_⟩,Eventually.of_forall fun _ => rfl⟩,?_⟩
    · intro f g hf hg
      change ∀ᶠ t in F, (f + g) t = 0
      filter_upwards [show ∀ᶠ t in F, f t = 0 from hf, show ∀ᶠ t in F, g t = 0 from hg]
        with t ht hu using by simp [ht,hu]
    · intro c f hf
      change ∀ᶠ t in F, (c • f) t = 0
      filter_upwards [show ∀ᶠ t in F, f t = 0 from hf] with t ht using by simp [ht]
  have hn : (fun _ : ℝ => (1 : ℝ)) ∉ Z := by
    intro h
    obtain ⟨_,hx⟩ := (show ∀ᶠ _t in F, (1:ℝ) = 0 from h).exists
    exact one_ne_zero hx
  obtain ⟨l,hl,hz⟩ := Submodule.exists_le_ker_of_notMem hn
  refine ⟨(l (fun _ => 1))⁻¹ • l,fun f c hc => ?_⟩
  have hmem : f - c • (fun _ : ℝ => (1 : ℝ)) ∈ Z := by
    change ∀ᶠ t in F, (f - c • (fun _ : ℝ => (1 : ℝ))) t = 0
    filter_upwards [hc] with t ht using by simp [ht]
  have h := LinearMap.mem_ker.mp (hz hmem)
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h
  rw [LinearMap.smul_apply,smul_eq_mul,h,mul_comm c,← mul_assoc,inv_mul_cancel₀ hl,one_mul]

def ev (F : Filter ℝ) [F.NeBot] := (eventuallyLinear F).choose

theorem ev_of {F : Filter ℝ} [F.NeBot] {f : ℝ → ℝ} {c : ℝ}
    (hc : ∀ᶠ t in F, f t = c) : ev F f = c :=
  (eventuallyLinear F).choose_spec f c hc


/-- The linear constant-term operator for eventual affine functions of t. -/
def ct : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ev atTop (fun t => 2 * f t - f (2*t))
  map_add' f g := by rw [← map_add]; congr 1; funext x; simp only [Pi.add_apply]; ring
  map_smul' c f := by
    change _ = c • ev atTop _
    rw [← map_smul]; congr 1; funext x; simp only [Pi.smul_apply,smul_eq_mul]; ring

theorem ct_of {f : ℝ → ℝ} {a b : ℝ} (h : ∀ᶠ t in atTop, f t = a*t+b) : ct f = b := by
  apply ev_of
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop 0] with t ht ht'
  rw [hT t ht,hT (2*t) (by linarith)]
  ring

def down (i : I) (x : I → ℝ) (t : ℝ) : I → ℝ := fun j => if j = i then -t else x j

def drop (i : I) : FunR I →ₗ[ℝ] FunR I where
  toFun f x := ct (fun t => f (down i x t))
  map_add' f g := by funext x; exact map_add ct (fun t => f (down i x t)) (fun t => g (down i x t))
  map_smul' c f := by funext x; exact map_smul ct c (fun t => f (down i x t))


theorem low_down (i j l : I) (x : I → ℝ) (t : ℝ)
    (hj : -t ≤ x j) (hl : -t ≤ x l) :
    low j l (down i x t) = if j = i ∨ l = i then -t else low j l x := by
  by_cases h : j = i
  · by_cases g : l = i <;> simp [low,down,h,g,min_eq_left hl]
  by_cases g : l = i <;> simp [low,down,h,g,min_eq_right hj]

theorem drop_mem (i : I) {f : FunR I} (hf : f ∈ plain I) : drop i f ∈ plain I := by
  change f ∈ (plain I).comap (drop i)
  refine (Submodule.span_le.mpr ?_ : plain I ≤ _) hf
  rintro _ ⟨j,l,rfl⟩
  change drop i (low j l) ∈ plain I
  have e : drop i (low j l) = if j = i ∨ l = i then 0 else low j l := by
    funext x
    apply ct_of (a := if j = i ∨ l = i then -1 else 0)
    filter_upwards [eventually_ge_atTop (-x j),eventually_ge_atTop (-x l)] with t hj hl
    rw [low_down i j l x t (by linarith) (by linarith)]
    split <;> simp
  rw [e]
  split
  · exact Submodule.zero_mem _
  · exact low_mem j l

def peak (s : Finset I) : FunR I := fun x =>
  if h : s.Nonempty then s.sup' h x else 0

theorem peak_spec {s : Finset I} (h : s.Nonempty) (x : I → ℝ) :
    ∃ i ∈ s, (∀ j ∈ s, x j ≤ x i) ∧ peak s x = x i := by
  obtain ⟨i,hi,e⟩ := exists_mem_eq_sup' h x
  exact ⟨i,hi,fun j hj => (le_sup' x hj).trans_eq e,by rw [peak,dite_eq_left h,e]⟩

theorem drop_peak (i : I) (s : Finset I) (h : (s.erase i).Nonempty) :
    drop i (peak s) = peak (s.erase i) := by
  funext x
  obtain ⟨j,hj,hmax,e⟩ := peak_spec h x
  apply ct_of (a := 0)
  filter_upwards [eventually_ge_atTop (-x j)] with t ht
  obtain ⟨l,hl,hm,el⟩ := peak_spec (h.mono (erase_subset i s)) (down i x t)
  rw [e,zero_mul,zero_add,el]
  apply le_antisymm
  · unfold down
    split
    · linarith
    · exact hmax l (mem_erase.mpr ⟨by assumption,hl⟩)
  · simpa only [down,ite_eq_right (mem_erase.mp hj).1] using hm j (mem_of_mem_erase hj)

/-- A row is oriented towards a fixed set of centers. Coordinates outside
that set may carry arbitrary linear coefficients. -/
structure Root (n : ℕ) where
  C : Finset (Fin n)
  a : Fin n → ℝ
  b : Fin n → Fin n → ℝ

variable (R : Root n) (S K : Finset (Fin n)) (p : Fin n → I)

def piece (u : Fin n) (x : I → ℝ) :=
  R.a u * x (p u) + ∑ j ∈ K, R.b u j * min (x (p u)) (x (p j))

def row : FunR I := fun x => ∑ u ∈ S, piece R K p u x

def slope (u : Fin n) := R.a u + ∑ j ∈ K, R.b u j

def cut (A : Finset (Fin n)) (p : Fin n → I) (D : Finset I) := A.filter fun u => p u ∉ D

def part (A : Finset (Fin n)) (p : Fin n → I) (i : I) := A.filter fun u => p u = i

def bottom (i : I) := ∑ u ∈ part S p i, slope R K u

theorem row_mem : row R S K p ∈ plain I := by
  change (fun x => ∑ u ∈ S, piece R K p u x) ∈ plain I
  rw [← show (∑ u ∈ S, piece R K p u) = (fun x => ∑ u ∈ S, piece R K p u x) from
    funext fun x => Finset.sum_apply x _ _]
  refine Submodule.sum_mem _ fun u _ => ?_
  have e : piece R K p u = R.a u • (fun x => x (p u)) +
      ∑ j ∈ K, R.b u j • low (p u) (p j) := by
    funext x
    simp only [piece,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,low]
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (coord_mem _))
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (low_mem _ _))


/-- The slope at the negative end of coordinate i, measured in x_i. -/
def drift (i : I) :=
  ∑ u ∈ S, ((if p u = i then R.a u else 0) +
    ∑ j ∈ K, if p u = i ∨ p j = i then R.b u j else 0)

theorem drift_eq (i : I) (h : ∀ j ∈ K, p j ≠ i) :
    drift R S K p i = bottom R S K p i := by
  unfold drift bottom part
  rw [sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : p u = i
  · simp [hu,slope]
  simp only [hu, false_or, ite_false]
  rw [sum_eq_zero (fun j hj => ite_eq_right (h j hj)),add_zero]

theorem row_down (i : I) (x : I → ℝ) :
    ∀ᶠ t in atTop, row R S K p (down i x t) =
      -drift R S K p i * t + row R (cut S p {i}) (cut K p {i}) p x := by
  have he : ∀ᶠ t in atTop, ∀ u, -t ≤ x (p u) :=
    eventually_all.2 fun u => (eventually_ge_atTop (-x (p u))).mono fun t ht => by linarith
  filter_upwards [he] with t ht
  simp only [row,drift,cut,sum_filter,mem_singleton,neg_mul,← sum_neg_distrib,
    sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  have e (j : Fin n) : min (down i x t (p u)) (down i x t (p j)) =
      if p u = i ∨ p j = i then -t else min (x (p u)) (x (p j)) :=
    low_down i (p u) (p j) x t (ht u) (ht j)
  simp only [piece,sum_filter,e]
  by_cases hu : p u = i
  · simp [hu,down,add_mul,sum_mul,sum_neg_distrib,add_comm]
  simp only [hu,down,ite_false,not_false_eq_true,ite_true,false_or,zero_add,sum_mul,
    ← sum_neg_distrib]
  rw [← add_assoc,add_comm _ (R.a u * _),add_assoc]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : p j = i <;> simp [hj]

theorem drop_hinge (i : I) :
    drop i (hinge (row R S K p)) = if drift R S K p i = 0 then
      hinge (row R (cut S p {i}) (cut K p {i}) p) else
      if drift R S K p i < 0 then row R (cut S p {i}) (cut K p {i}) p else 0 := by
  let d := drift R S K p i
  let y := row R (cut S p {i}) (cut K p {i}) p
  funext x
  have a := row_down R S K p i x
  rcases lt_trichotomy d 0 with h|h|h
  · rw [ite_eq_right h.ne,ite_eq_left h]
    apply ct_of (a := -d)
    filter_upwards [a,eventually_ge_atTop (-y x / -d)] with t ht hb
    rw [hinge,ht]
    apply max_eq_right
    have := (div_le_iff₀ (neg_pos.mpr h)).mp hb
    change 0 ≤ -d*t+y x
    linarith
  · rw [ite_eq_left h]
    apply ct_of (a := 0)
    filter_upwards [a] with t ht
    simp only [hinge,ht,show drift R S K p i = 0 from h,neg_zero,zero_mul,zero_add]
  rw [ite_eq_right h.ne',ite_eq_right h.not_gt]
  apply ct_of (a := 0)
  filter_upwards [a,eventually_ge_atTop (y x / d)] with t ht hb
  rw [hinge,ht,zero_mul,zero_add,Pi.zero_apply]
  apply max_eq_left
  have := (div_le_iff₀ h).mp hb
  change -d*t+y x ≤ 0
  linarith


def fixed (K : Finset (Fin n)) (p : Fin n → I) (D : Finset I) :=
  ∀ j ∈ K, p j ∉ D

theorem cut_fixed {K : Finset (Fin n)} {p : Fin n → I} {D : Finset I}
    (h : fixed K p D) : cut K p D = K := filter_true_of_mem h

theorem cut_insert (i : I) (D : Finset I) :
    cut (cut S p D) p {i} = cut S p (insert i D) := by
  ext u
  simp only [cut,mem_filter,mem_singleton,mem_insert]
  tauto

theorem bottom_cut {i : I} {D : Finset I} (hi : i ∉ D) :
    bottom R (cut S p D) K p i = bottom R S K p i := by
  have e : part (cut S p D) p i = part S p i := by
    ext u
    simp only [part,cut,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hi⟩,h.2⟩⟩
  rw [bottom,e,bottom]

def quiet (D : Finset I) := ∀ i ∈ D, bottom R S K p i = 0

structure Erases (D : Finset I) (L : FunR I →ₗ[ℝ] FunR I) : Prop where
  ordinary : ∀ f ∈ plain I, L f ∈ plain I
  target : ∀ s : Finset I, (s \ D).Nonempty → L (peak s) = peak (s \ D)
  eitherRow : ∀ (R : Root n) S K (p : Fin n → I),
    L (hinge (row R S K p)) ∈ plain I ∨
    L (hinge (row R S K p)) = hinge (row R (cut S p D) (cut K p D) p)
  leaves : ∀ (R : Root n) S K (p : Fin n → I), fixed K p D →
    if quiet R S K p D then L (hinge (row R S K p)) = hinge (row R (cut S p D) K p)
    else L (hinge (row R S K p)) ∈ plain I

theorem eraser (n : ℕ) (D : Finset I) :
    ∃ L, Erases (n := n) D L := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨LinearMap.id,fun _ h => h,?_,?_,?_⟩
    · simp
    · intros; right; simp [cut]
    · simp [quiet,cut]
  | @insert i D hi ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨(drop i).comp L,fun f hf => drop_mem _ (hL.ordinary _ hf),?_,?_,?_⟩
    · intro s hs
      rw [sdiff_insert] at hs ⊢
      rw [LinearMap.comp_apply,hL.target _ (hs.mono (erase_subset _ _)),drop_peak _ _ hs]
    · intro R S K p
      rw [LinearMap.comp_apply]
      rcases hL.eitherRow R S K p with h|h
      · exact .inl (drop_mem i h)
      rw [h,drop_hinge,cut_insert,cut_insert]
      split
      · exact .inr rfl
      left
      split
      · exact row_mem _ _ _ _
      · exact Submodule.zero_mem _
    intro R S K p h
    have hD : fixed K p D := fun j hj hd => h j hj (mem_insert_of_mem hd)
    have hj : ∀ j ∈ K, p j ≠ i := fun j hj e => h j hj (mem_insert.mpr (.inl e))
    have eq : quiet R S K p (insert i D) ↔ quiet R S K p D ∧ bottom R S K p i = 0 := by
      simp [quiet,and_comm]
    have h₀ := hL.leaves R S K p hD
    rw [LinearMap.comp_apply]
    by_cases hs : quiet R S K p D
    · rw [ite_eq_left hs] at h₀
      have hk : cut K p {i} = K :=
        cut_fixed (fun j hg he => hj j hg (mem_singleton.mp he))
      rw [h₀,drop_hinge,drift_eq _ _ _ _ _ hj,bottom_cut _ _ _ _ hi,cut_insert,hk]
      by_cases hz : bottom R S K p i = 0
      · rw [ite_eq_left (eq.mpr ⟨hs,hz⟩),ite_eq_left hz]
      rw [ite_eq_right (fun hc => hz (eq.mp hc).2),ite_eq_right hz]
      split
      · exact row_mem _ _ _ _
      · exact Submodule.zero_mem _
    rw [ite_eq_right hs] at h₀
    rw [ite_eq_right (fun hc => hs (eq.mp hc).1)]
    exact drop_mem _ h₀

def eraseOp (n : ℕ) (D : Finset I) : FunR I →ₗ[ℝ] FunR I := (eraser n D).choose

theorem eraseOp_spec (n : ℕ) (D : Finset I) : Erases (n := n) D (eraseOp n D) :=
  (eraser n D).choose_spec


/-! The signed operation. Every new coordinate is represented by at least
one old one in every nonzero summand, so this operation fixes the maximum. -/
variable {G B : Type}

abbrev Stage (G J B : Type) := G ⊕ (J × B)

def proj [Nonempty J] : Stage G J B → J
  | .inl _ => Classical.arbitrary _
  | .inr jb => jb.1

def sign (s : Finset B) : ℝ := (if s = ∅ then 1 else 0) - (-1)^#s

theorem sign_total [Fintype B] [Nonempty B] :
    ∑ s : Finset B, sign s = 1 := by
  have e : ∑ s : Finset B, (-1 : ℝ)^#s = 0 := by
    have h := prod_one_add (f := fun _ : B => (-1 : ℝ)) univ
    have he : (univ : Finset B).powerset = univ := by ext; simp
    rw [he] at h
    simpa [Fintype.card_ne_zero] using h.symm
  simp [sign,sum_sub_distrib,e]

def weight [Fintype J] (T : J → Finset B) := ∏ j, sign (T j)

theorem weight_total [Fintype J] [Fintype B] [Nonempty B] :
    ∑ T : J → Finset B, weight T = 1 := by
  have h := Fintype.prod_sum (κ := fun _ : J => Finset B) (fun _ => sign)
  simpa only [sign_total,prod_const_one,weight] using h.symm

theorem hit [Fintype J] {T : J → Finset B} (h : weight T ≠ 0) (j : J) :
    (T j).Nonempty := by
  apply nonempty_of_ne_empty
  intro he
  exact h (prod_eq_zero (mem_univ j) (by simp [he,sign]))

variable [Fintype G] [Fintype J] [Fintype B]

def gone (G : Type) [Fintype G] (T : J → Finset B) : Finset (Stage G J B) :=
  univ.filter <| Sum.elim (fun _ => True) (fun w => w.2 ∉ T w.1)

@[simp] theorem guard_gone (T : J → Finset B) (g : G) :
    Sum.inl g ∈ gone G T := by simp [gone]

@[simp] theorem right_gone (T : J → Finset B) (j : J) (b : B) :
    Sum.inr (j,b) ∈ gone G T ↔ b ∉ T j := by simp [gone]

variable [Nonempty J]

theorem peak_pre [Fintype I] (f : I → J) (D : Finset I)
    (hh : ∀ j, ∃ i ∉ D, f i = j) :
    (univ \ D).Nonempty ∧ pre f (peak (univ \ D)) = peak univ := by
  have ne : (univ \ D).Nonempty := by
    obtain ⟨i,hi,_⟩ := hh (Classical.arbitrary _)
    exact ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨ne,?_⟩
  funext x
  obtain ⟨j,hj,hx,e⟩ := peak_spec univ_nonempty x
  obtain ⟨i,hi,hy,d⟩ := peak_spec ne (x ∘ f)
  obtain ⟨v,hv,hf⟩ := hh j
  change peak _ (x ∘ f) = _
  rw [e,d]
  refine le_antisymm (hx _ (mem_univ _)) ?_
  simpa [hf] using hy v (mem_sdiff.mpr ⟨mem_univ _,hv⟩)

def bundle (G : Type) [Fintype G] (n : ℕ) (T : J → Finset B) :
    FunR (Stage G J B) →ₗ[ℝ] FunR J :=
  (pre proj).comp (eraseOp n (gone G T))

def alternate (G J B : Type) [Fintype G] [Fintype J] [Fintype B] [Nonempty J] (n : ℕ) :
    FunR (Stage G J B) →ₗ[ℝ] FunR J :=
  ∑ T : J → Finset B, weight T • bundle G n T

theorem alternate_peak [Nonempty B] (n : ℕ) :
    alternate G J B n (peak univ) = peak univ := by
  rw [alternate,LinearMap.sum_apply]
  trans ∑ T : J → Finset B, weight T • (peak univ : FunR J)
  · refine sum_congr rfl fun T _ => ?_
    rw [LinearMap.smul_apply]
    by_cases h : weight T = 0
    · rw [h,zero_smul,zero_smul]
    have pe := peak_pre proj (gone G T) (fun j => by
      obtain ⟨b,hb⟩ := hit h j
      exact ⟨Sum.inr (j,b),by simpa using hb,rfl⟩)
    rw [bundle,LinearMap.comp_apply,(eraseOp_spec n _).target _ pe.1,pe.2]
  rw [← Finset.sum_smul, weight_total,one_smul]

theorem alternate_plain (n : ℕ) {f : FunR (Stage G J B)} (h : f ∈ plain _) :
    alternate G J B n f ∈ plain J := by
  rw [alternate,LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun T _ => ?_
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (pre_mem proj ((eraseOp_spec n (gone G T)).ordinary f h))


def flipBit (b : B) (s : Finset B) := if b ∈ s then s.erase b else insert b s

omit [Fintype B] in
theorem flipBit_twice (b : B) (s : Finset B) : flipBit b (flipBit b s) = s := by
  by_cases h : b ∈ s <;> simp [flipBit,h]

omit [Fintype B] in
theorem flip_sign (b : B) (s : Finset B) (h : s.Nonempty) (h' : (flipBit b s).Nonempty) :
    sign (flipBit b s) = -sign s := by
  rw [sign,sign,ite_eq_right h.ne_empty,ite_eq_right h'.ne_empty]
  unfold flipBit
  split
  next hb =>
    rw [← card_erase_add_one hb,pow_succ]
    ring
  next hb =>
    rw [card_insert_of_notMem hb,pow_succ]
    ring

def toggle (j : J) (b : B) (T : J → Finset B) :=
  Function.update T j (flipBit b (T j))

omit [Fintype J] [Nonempty J] [Fintype B] in
theorem toggle_twice (j : J) (b : B) : Function.Involutive (toggle j b) := by
  intro T
  simp [toggle,flipBit_twice]

omit [Nonempty J] in
theorem gone_iff (T : J → Finset B) (j : J) (b : B) (i : Stage G J B)
    (hi : i ≠ Sum.inr (j,b)) : i ∈ gone G (toggle j b T) ↔ i ∈ gone G T := by
  rcases i with g|⟨l,c⟩
  · simp
  by_cases hl : l = j
  · subst l
    have hc : c ≠ b := by rintro rfl; contradiction
    by_cases hb : b ∈ T j <;> simp [toggle,flipBit,hb,hc]
  simp [toggle,hl]

omit [Nonempty J] [Fintype B] in
theorem toggle_weight (T : J → Finset B) (j : J) (b : B)
    (h : (T j).Nonempty) (h' : (toggle j b T j).Nonempty) :
    weight (toggle j b T) = -weight T := by
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase _ (fun i => sign (T i)) (mem_univ j)]
  have he : toggle j b T j = flipBit b (T j) := by simp [toggle]
  rw [he] at h' ⊢
  rw [flip_sign b _ h h',neg_mul]
  congr 2
  refine prod_congr rfl fun l hl => ?_
  simp [toggle,(mem_erase.mp hl).1]

/-- The nonlinear part to cancel when all centers are retained. -/
def mainTerm (p : Fin n → Stage G J B) (T : J → Finset B) : FunR J :=
  if fixed K p (gone G T) ∧ quiet R S K p (gone G T) then
    hinge (row R (cut S p (gone G T)) K (proj ∘ p))
  else 0

theorem bottom_zero (i : I) (hz : ∀ u ∈ S, p u = i → slope R K u = 0) :
    bottom R S K p i = 0 :=
  sum_eq_zero fun u hu => hz u (mem_filter.mp hu).1 (mem_filter.mp hu).2

theorem piece_zero (x : I → ℝ) (u : Fin n)
    (hs : slope R K u = 0) (hx : ∀ v ∈ K, x (p u) ≤ x (p v)) :
    piece R K p u x = 0 := by
  rw [piece,← zero_mul (x (p u)),← hs,slope,add_mul,sum_mul]
  refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
  rw [min_eq_left (hx j hj)]


theorem main_swap (p : Fin n → Stage G J B) (x : J → ℝ) (j : J) (b : B)
    (hmin : ∀ u ∈ K, x j ≤ x (proj (p u)))
    (hcen : ∃ v ∈ K, proj (p v) = j)
    (hfree : ∀ u ∈ K, p u ≠ Sum.inr (j,b))
    (hz : ∀ u ∈ S, p u = Sum.inr (j,b) → slope R K u = 0)
    (T : J → Finset B) :
    weight (toggle j b T) * mainTerm R S K p (toggle j b T) x =
      -(weight T * mainTerm R S K p T x) := by
  let i : Stage G J B := Sum.inr (j,b)
  have hq : quiet R S K p (gone G (toggle j b T)) ↔ quiet R S K p (gone G T) := by
    have h0 := bottom_zero R S K p i hz
    constructor
    · intro h l hl
      by_cases he : l = i
      · exact he.symm ▸ h0
      exact h l ((gone_iff T j b l he).mpr hl)
    · intro h l hl
      by_cases he : l = i
      · exact he.symm ▸ h0
      exact h l ((gone_iff T j b l he).mp hl)
  have hf : fixed K p (gone G (toggle j b T)) ↔ fixed K p (gone G T) := by
    unfold fixed
    exact forall_congr' fun u => forall_congr' fun hu =>
      not_congr (gone_iff T j b (p u) (hfree u hu))
  simp only [mainTerm,hq,hf]
  split
  next hp =>
    have hh (V : J → Finset B) (h : fixed K p (gone G V)) : (V j).Nonempty := by
      obtain ⟨v,hv,e⟩ := hcen
      specialize h v hv
      cases ha : p v with
      | inl g => rw [ha] at h; exact (h (guard_gone V g)).elim
      | inr w =>
        obtain ⟨l,c⟩ := w
        rw [ha] at h e
        change l = j at e
        subst l
        exact ⟨c,by simpa using h⟩
    rw [toggle_weight _ _ _ (hh _ hp.1) (hh _ (hf.mpr hp.1)),neg_mul]
    suffices row R (cut S p (gone G (toggle j b T))) K (proj ∘ p) x =
        row R (cut S p (gone G T)) K (proj ∘ p) x by rw [hinge,hinge,this]
    simp only [row,cut,sum_filter]
    refine sum_congr rfl fun u hu => ?_
    by_cases he : p u = i
    · have hx : piece R K (proj ∘ p) u x = 0 :=
        piece_zero _ _ _ _ _ (hz u hu he) (by
          intro y hy
          simp only [Function.comp_apply,he]
          exact hmin y hy)
      simp [hx]
    by_cases hh : p u ∈ gone G T <;> simp [gone_iff T j b (p u) he,hh]
  simp

theorem vanish_clean (p : Fin n → Stage G J B) (hne : K.Nonempty)
    (h : ∀ j : J, ∃ b : B, (∀ u ∈ K, p u ≠ Sum.inr (j,b)) ∧
      ∀ u ∈ S, p u = Sum.inr (j,b) → slope R K u = 0) :
    ∑ T, weight T • mainTerm R S K p T = 0 := by
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  obtain ⟨v,hv,hm⟩ := exists_min_image K (fun u => x (proj (p u))) hne
  let j := proj (p v)
  obtain ⟨b,hf,hz⟩ := h j
  let f := fun T => weight T * mainTerm R S K p T x
  have e : ∑ T, f T = ∑ T, -f T := Fintype.sum_equiv (toggle_twice j b).toPerm f _
    (fun T => by
      change f T = -f (toggle j b T)
      rw [show f (toggle j b T) = -f T from
        main_swap R S K p x j b hm ⟨v,hv,rfl⟩ hf hz T,neg_neg])
  rw [sum_neg_distrib] at e
  change ∑ T, f T = 0
  linarith


/-! The support invariant stores original sets, even after repeated
identifications. There is no bound on the number of intermediate summands. -/
structure Fits (X : I → Finset (Fin n)) (S K : Finset (Fin n)) (p : Fin n → I) : Prop where
  sub : K ⊆ S
  onto : ∀ i, (part S p i).Nonempty
  loc : ∀ u ∈ S, u ∈ X (p u)

def space (U : Fin q → Root n) (X : I → Finset (Fin n)) (k : ℕ) :
    Submodule ℝ (FunR I) :=
  plain I ⊔ Submodule.span ℝ {f | ∃ t S K p, K ⊆ (U t).C ∧ #K ≤ k ∧
    Fits X S K p ∧ f = hinge (row (U t) S K p)}

variable {U : Fin q → Root n}

theorem plain_le (U : Fin q → Root n) (X : I → Finset (Fin n)) (k : ℕ) :
    plain I ≤ space U X k := le_sup_left

theorem gen_mem {X : I → Finset (Fin n)} (t : Fin q)
    (hs : K ⊆ (U t).C) (hk : #K ≤ k) (hg : Fits X S K p) :
    hinge (row (U t) S K p) ∈ space U X k :=
  (le_sup_right : _ ≤ space U X k) (Submodule.subset_span ⟨t,S,K,p,hs,hk,hg,rfl⟩)

theorem mem_part {A : Finset (Fin n)} {p : Fin n → I} {i : I} {u : Fin n} :
    u ∈ part A p i ↔ u ∈ A ∧ p u = i := mem_filter

theorem mem_cut {A : Finset (Fin n)} {p : Fin n → I} {D : Finset I} {u : Fin n} :
    u ∈ cut A p D ↔ u ∈ A ∧ p u ∉ D := mem_filter

theorem cut_mono {A A' : Finset (Fin n)} (p : Fin n → I) (D : Finset I)
    (h : A ⊆ A') : cut A p D ⊆ cut A' p D := filter_subset_filter _ h

theorem cut_sub (A : Finset (Fin n)) (p : Fin n → I) (D : Finset I) :
    cut A p D ⊆ A := filter_subset _ _

def joinCells (X : Stage G J B → Finset (Fin n)) (j : J) :=
  univ.biUnion fun b => X (Sum.inr (j,b))

theorem fits_next {X : Stage G J B → Finset (Fin n)} (p : Fin n → Stage G J B)
    (T : J → Finset B) (h : Fits X S K p) (hw : weight T ≠ 0) :
    Fits (joinCells X) (cut S p (gone G T)) (cut K p (gone G T)) (proj ∘ p) := by
  constructor
  · exact cut_mono _ _ h.sub
  · intro j
    obtain ⟨b,hb⟩ := hit hw j
    obtain ⟨u,hu⟩ := h.onto (Sum.inr (j,b))
    obtain ⟨hs,he⟩ := mem_part.mp hu
    refine ⟨u,mem_part.mpr ⟨mem_cut.mpr ⟨hs,by simp [he,hb]⟩,?_⟩⟩
    rw [Function.comp_apply,he]
    rfl
  intro u hu
  obtain ⟨hs,hd⟩ := mem_cut.mp hu
  have hl := h.loc u hs
  cases he : p u with
  | inl g => exact (hd (by simp [he])).elim
  | inr v =>
    rw [Function.comp_apply,he]
    rw [he] at hl
    exact mem_biUnion.mpr ⟨v.2,mem_univ _,hl⟩

/-- Positive and negative guard classes. A center may be marked positive,
since keeping all centers already excludes it from every guard. -/
def posClass := univ.filter fun u => u ∈ K ∨ 0 < slope R K u

def negClass := univ.filter fun u => slope R K u < 0

def safe (X : Stage G J B → Finset (Fin n)) : Prop :=
  (∃ g, X (Sum.inl g) ⊆ posClass R K) ∨ (∃ g, X (Sum.inl g) ⊆ negClass R K) ∨
    ∀ j : J, ∃ b : B, X (Sum.inr (j,b)) ⊆ (posClass R K ∪ negClass R K)ᶜ

def good (U : Fin q → Root n) (X : Stage G J B → Finset (Fin n)) : Prop :=
  ∀ t, ∀ K ∈ (U t).C.powerset, safe (U t) K X

theorem vanish_guard (p : Fin n → Stage G J B) (g : G)
    (hne : (part S p (Sum.inl g)).Nonempty)
    (hg : (∀ u ∈ part S p (Sum.inl g), u ∈ K ∨ 0 < slope R K u) ∨
          (∀ u ∈ part S p (Sum.inl g), slope R K u < 0)) :
    ∑ T, weight T • mainTerm R S K p T = 0 := by
  refine sum_eq_zero fun T _ => ?_
  rw [mainTerm]
  split
  next hp =>
    have he := hp.2 (Sum.inl g) (guard_gone T g)
    unfold bottom at he
    rcases hg with hl|hr
    · have hpos : ∀ u ∈ part S p (Sum.inl g), 0 < slope R K u := by
        intro u hu
        exact (hl u hu).resolve_left fun hk => hp.1 u hk (by rw [(mem_part.mp hu).2];simp)
      exact ((sum_pos hpos hne).ne' he).elim
    exact ((sum_neg hr hne).ne he).elim
  exact smul_zero _


theorem vanish (p : Fin n → Stage G J B)
    {X : Stage G J B → Finset (Fin n)} (h : Fits X S K p) (hk : K.Nonempty)
    (hg : safe R K X) :
    ∑ T, weight T • mainTerm R S K p T = 0 := by
  have hl (u i) (hu : u ∈ part S p i) : u ∈ X i := by
    obtain ⟨hs,he⟩ := mem_part.mp hu
    rw [← he]
    exact h.loc _ hs
  rcases hg with ⟨g,hg⟩|⟨g,hg⟩|hc
  · exact vanish_guard _ _ _ _ g (h.onto _) (.inl fun u hu => (mem_filter.mp (hg (hl _ _ hu))).2)
  · exact vanish_guard _ _ _ _ g (h.onto _) (.inr fun u hu => (mem_filter.mp (hg (hl _ _ hu))).2)
  apply vanish_clean _ _ _ _ hk
  intro j
  obtain ⟨b,hb⟩ := hc j
  have he (u) (hu : u ∈ S) (e : p u = Sum.inr (j,b)) : u ∉ K ∧ slope R K u = 0 := by
    have hz := hb (hl u _ (mem_part.mpr ⟨hu,e⟩))
    simp only [posClass,negClass,mem_compl,mem_union,mem_filter,mem_univ,true_and,
      not_or,not_lt] at hz
    exact ⟨hz.1.1,le_antisymm hz.1.2 hz.2⟩
  exact ⟨b,fun u hu e => (he u (h.sub hu) e).1 hu,fun u hu e => (he u hu e).2⟩


variable {X : Stage G J B → Finset (Fin n)}

theorem bundle_small (p : Fin n → Stage G J B) (t : Fin q) (T : J → Finset B)
    (h : Fits X S K p) (hw : weight T ≠ 0) (hs : K ⊆ (U t).C)
    (hk : #(cut K p (gone G T)) ≤ k) :
    bundle G n T (hinge (row (U t) S K p)) ∈ space U (joinCells X) k := by
  rw [bundle,LinearMap.comp_apply]
  rcases (eraseOp_spec n (gone G T)).eitherRow (U t) S K p with h₀|h₀
  · exact plain_le _ _ _ (pre_mem proj h₀)
  rw [h₀]
  exact gen_mem _ _ _ t ((cut_sub _ _ _).trans hs) hk (fits_next S K p T h hw)

theorem bundle_diff (p : Fin n → Stage G J B) (t : Fin q) (T : J → Finset B)
    (h : Fits X S K p) (hw : weight T ≠ 0) (hs : K ⊆ (U t).C) (hk : #K ≤ k + 1) :
    bundle G n T (hinge (row (U t) S K p)) - mainTerm (U t) S K p T ∈
      space U (joinCells X) k := by
  by_cases hf : fixed K p (gone G T)
  · have he := (eraseOp_spec n (gone G T)).leaves (U t) S K p hf
    rw [bundle,LinearMap.comp_apply,mainTerm]
    by_cases hq : quiet (U t) S K p (gone G T)
    · rw [ite_eq_left hq] at he
      rw [ite_eq_left ⟨hf,hq⟩,he]
      change hinge (row (U t) (cut S p (gone G T)) K (proj ∘ p)) - _ ∈ _
      rw [sub_self]; exact Submodule.zero_mem _
    rw [ite_eq_right hq] at he
    rw [ite_eq_right (fun h' => hq h'.2),sub_zero]
    exact plain_le _ _ _ (pre_mem proj he)
  rw [mainTerm,ite_eq_right (fun h' => hf h'.1),sub_zero]
  have hlt : #(cut K p (gone G T)) < #K := by
    apply card_lt_card
    refine ⟨cut_sub _ _ _,fun hc => hf fun u hu => (mem_cut.mp (hc hu)).2⟩
  exact bundle_small S K p t T h hw hs (by omega)

theorem alternate_row (p : Fin n → Stage G J B) (t : Fin q) (h : Fits X S K p)
    (hs : K ⊆ (U t).C) (hk : #K ≤ k + 1) (hg : safe (U t) K X) :
    alternate G J B n (hinge (row (U t) S K p)) ∈ space U (joinCells X) k := by
  rw [alternate,LinearMap.sum_apply]
  by_cases h' : #K ≤ k
  · refine Submodule.sum_mem _ fun T _ => ?_
    rw [LinearMap.smul_apply]
    by_cases hw : weight T = 0
    · rw [hw,zero_smul]; exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _
      (bundle_small S K p t T h hw hs ((card_le_card (cut_sub _ _ _)).trans h'))
  have hv := vanish (U t) S K p h (card_pos.mp (by omega)) hg
  rw [← sub_zero (∑ T : J → Finset B, _),← hv,← sum_sub_distrib]
  refine Submodule.sum_mem _ fun T _ => ?_
  rw [LinearMap.smul_apply,← smul_sub]
  by_cases hw : weight T = 0
  · rw [hw,zero_smul]; exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (bundle_diff S K p t T h hw hs hk)

def Can [Fintype I] (U : Fin q → Root n) (X : I → Finset (Fin n)) (k : ℕ) : Prop :=
  peak univ ∈ space U X k

theorem reduce [Nonempty B] (hg : good U X) (h : Can U X (k+1)) :
    Can U (joinCells X) k := by
  have hs : space U X (k+1) ≤ (space U (joinCells X) k).comap (alternate G J B n) := by
    refine sup_le (fun f hf => plain_le _ _ _ (alternate_plain n hf)) (Submodule.span_le.mpr ?_)
    rintro f ⟨t,S,K,p,hc,hk,hp,rfl⟩
    exact alternate_row S K p t hp hc hk (hg t K (mem_powerset.mpr hc))
  have hm : alternate G J B n (peak univ) ∈ space U (joinCells X) k := hs h
  rwa [alternate_peak] at hm


/-- On three inputs the odd part of the maximum is not additive. -/
def oddPart (f : FunR I) (x : I → ℝ) := f x - f (-x)

def oddSpace (I : Type) : Submodule ℝ (FunR I) := by
  refine ⟨⟨⟨{f | ∀ x y, oddPart f (x + y) = oddPart f x + oddPart f y},?_⟩,?_⟩,?_⟩
  · intro f g hf hg x y
    have e (z : I → ℝ) : oddPart (f + g) z = oddPart f z + oddPart g z := by
      simp only [oddPart,Pi.add_apply]; ring
    rw [e,e,e,hf x y,hg x y]
    ring
  · intro x y; simp [oddPart]
  · intro c f hf x y
    have e (z : I → ℝ) : oddPart (c • f) z = c * oddPart f z := by
      simp only [oddPart,Pi.smul_apply,smul_eq_mul]; ring
    rw [e,e,e,hf x y,mul_add]

theorem plain_odd : plain I ≤ oddSpace I := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,rfl⟩ x y
  have e (z : I → ℝ) : oddPart (low i j) z = z i + z j := by
    rcases le_total (z i) (z j) with h|h
    · simp only [oddPart,low,Pi.neg_apply,min_eq_left h,min_eq_right (neg_le_neg h),sub_neg_eq_add]
    simp only [oddPart,low,Pi.neg_apply,min_eq_right h,min_eq_left (neg_le_neg h),sub_neg_eq_add]
    exact add_comm _ _
  rw [e,e,e,Pi.add_apply,Pi.add_apply]
  ring

theorem space_zero (U : Fin q → Root n) (X : I → Finset (Fin n)) :
    space U X 0 ≤ oddSpace I := by
  refine sup_le plain_odd (Submodule.span_le.mpr ?_)
  rintro _ ⟨t,A,D,v,_,hd,_,rfl⟩ x y
  have h : D = ∅ := card_eq_zero.mp (by omega)
  subst D
  have e (z : I → ℝ) : oddPart (hinge (row (U t) A ∅ v)) z = row (U t) A ∅ v z := by
    have hh : row (U t) A ∅ v (-z) = -row (U t) A ∅ v z := by
      simp [row,piece,sum_neg_distrib]
    simp only [oddPart,hinge,hh]
    rcases le_total 0 (row (U t) A ∅ v z) with hp|hp
    · rw [max_eq_right hp,max_eq_left (neg_nonpos.mpr hp),sub_zero]
    rw [max_eq_left hp,max_eq_right (neg_nonneg.mpr hp),zero_sub,neg_neg]
  rw [e,e,e]
  simp [row,piece,mul_add,sum_add_distrib]

theorem peak_eq {s : Finset I} {x : I → ℝ} {i : I} (hi : i ∈ s)
    (hm : ∀ j ∈ s, x j ≤ x i) : peak s x = x i := by
  obtain ⟨v,hv,h,e⟩ := peak_spec ⟨i,hi⟩ x
  exact e.trans (le_antisymm (hm v hv) (h i hi))

theorem impossible (U : Fin q → Root n) (X : Fin 3 → Finset (Fin n)) :
    ¬ Can U X 0 := by
  intro h
  let x : Fin 3 → ℝ := ![1,0,0]
  let y : Fin 3 → ℝ := ![0,1,0]
  have e := space_zero U X h x y
  unfold oddPart at e
  rw [peak_eq (x := x+y) (mem_univ 0) (by intro j _; fin_cases j <;> norm_num [x,y]),
      peak_eq (x := -(x+y)) (mem_univ 2) (by intro j _; fin_cases j <;> norm_num [x,y]),
      peak_eq (x := x) (mem_univ 0) (by intro j _; fin_cases j <;> norm_num [x]),
      peak_eq (x := -x) (mem_univ 2) (by intro j _; fin_cases j <;> norm_num [x]),
      peak_eq (x := y) (mem_univ 1) (by intro j _; fin_cases j <;> norm_num [y]),
      peak_eq (x := -y) (mem_univ 2) (by intro j _; fin_cases j <;> norm_num [y])] at e
  norm_num [x,y] at e


/-! Entering the invariant from a framed representation. -/
open PairGate

theorem same_sum {A : Type} [Fintype A] (f g : A → A → ℝ)
    (h : ∀ i j, f i j + f j i = g i j + g j i) :
    ∑ i, ∑ j, f i j = ∑ i, ∑ j, g i j := by
  have hf : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := sum_comm
  have hg : ∑ i, ∑ j, g j i = ∑ i, ∑ j, g i j := sum_comm
  have e : ∑ i, ∑ j, (f i j + f j i) = ∑ i, ∑ j, (g i j + g j i) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j
  simp only [sum_add_distrib,hf,hg] at e
  linarith

def topEntry (A : Mat n) (i j : Fin n) := if i = j then A i i else A i j + A j i

def orient (A : Mat n) (C : Finset (Fin n)) : Root n where
  C := C
  a i := ∑ j, topEntry A i j
  b i j := if i = j then 0 else if i ∈ C then -A i j else -(A i j + A j i)

theorem oriented {A : Mat n} {C : Finset (Fin n)}
    (hc : ∀ i ∈ (univ : Finset (Fin n)), ∀ j ∈ (univ : Finset (Fin n)),
      (i ≠ j ∧ A i j + A j i ≠ 0) → i ∈ C ∨ j ∈ C) :
    full A = row (orient A C) univ C id := by
  funext x
  let f (i j : Fin n) := topEntry A i j * x i +
    if j ∈ C then (orient A C).b i j * min (x i) (x j) else 0
  trans ∑ i, ∑ j, f i j
  · apply same_sum
    intro i j
    by_cases he : i = j
    · subst j; simp [f,topEntry,orient]
    have h : max (x i) (x j) = x i + x j - min (x i) (x j) := by
      linarith [min_add_max (x i) (x j)]
    have nz (hi : i ∉ C) (hj : j ∉ C) : A i j + A j i = 0 := by
      by_contra ht
      exact (hc i (mem_univ _) j (mem_univ _) ⟨he,ht⟩).elim hi hj
    simp only [f,topEntry,orient,ite_eq_right he,ite_eq_right (Ne.symm he),max_comm (x j) (x i),h,
      min_comm (x j) (x i)]
    by_cases hi : i ∈ C <;> by_cases hj : j ∈ C <;> simp only [hi,hj,ite_true,ite_false]
    · ring
    · ring
    · ring
    · rw [show A j i = -A i j by linarith [nz hi hj]]
      ring
  simp only [row,piece,f,id_eq,sum_add_distrib,sum_ite_mem,univ_inter,orient,sum_mul]

theorem full_mem (A : Mat n) : full A ∈ plain (Fin n) := by
  have e := oriented (A := A) (C := univ) (fun i hi _ _ _ => .inl hi)
  rw [e]
  exact row_mem _ _ _ _

def solitary (f : I → Fin n) (i : I) : Finset (Fin n) := {f i}

theorem sample [Fintype I] [Nonempty I] {f : I → Fin n} (hf : Function.Injective f)
    (hall : Can U (solitary id) k) : Can U (solitary f) k := by
  let D := (univ.image f)ᶜ
  let p := Function.invFun f
  have hip : Function.LeftInverse p f := Function.leftInverse_invFun hf
  have pe := peak_pre p D fun i => ⟨f i,by simp [D],hip i⟩
  let L := (pre p).comp (eraseOp n D)
  have he := eraseOp_spec n D
  have h₀ : space U (solitary id) k ≤ (space U (solitary f) k).comap L := by
    refine sup_le (fun g hg => plain_le _ _ _ (pre_mem p (he.ordinary _ hg))) (Submodule.span_le.mpr ?_)
    rintro _ ⟨t,A,B',r,hc,hk',h,rfl⟩
    have hr (i : Fin n) : r i = i ∧ i ∈ A := by
      obtain ⟨v,hv⟩ := h.onto i
      obtain ⟨ha,hv⟩ := mem_part.mp hv
      have hv' : v = i := by simpa [solitary,hv] using h.loc v ha
      subst v
      exact ⟨hv,ha⟩
    have ha : A = univ := eq_univ_of_forall fun i => (hr i).2
    have hv : r = id := funext fun i => (hr i).1
    subst A r
    change pre p (eraseOp n D _) ∈ space U (solitary f) k
    rcases he.eitherRow (U t) univ B' id with hh|hh
    · exact plain_le _ _ _ (pre_mem p hh)
    rw [hh]
    refine gen_mem (cut univ id D) (cut B' id D) p t ((cut_sub _ _ _).trans hc)
      ((card_le_card (cut_sub _ _ _)).trans hk') ⟨cut_mono _ _ (subset_univ _),?_,?_⟩
    · exact fun i => ⟨f i,mem_part.mpr ⟨mem_cut.mpr ⟨mem_univ _,by simp [D]⟩,hip i⟩⟩
    intro u hu
    have ha' : u ∈ univ.image f := by simpa [D] using (mem_cut.mp hu).2
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha'
    simp [solitary,hip v]
  have hm : pre p (eraseOp n D (peak univ)) ∈ space U (solitary f) k := h₀ hall
  rwa [he.target _ pe.1,pe.2] at hm


theorem produce (hb : bounded n k q) :
    ∃ U : Fin q → Root n, (∀ t, #(U t).C ≤ k) ∧ Can U (solitary id) k := by
  obtain ⟨A,b,v,hf,hr⟩ := hb
  have he (t : Fin q) : ∃ R : Root n, #R.C ≤ k ∧
      (v t ≠ 0 → full (A t) = row R univ R.C id) := by
    by_cases hv : v t ≠ 0
    · obtain ⟨C,hc,hh⟩ := (hf t hv).1
      exact ⟨orient (A t) C,hc,fun _ => oriented hh⟩
    exact ⟨orient (A t) ∅,Nat.zero_le _,fun h => (hv h).elim⟩
  choose U hu ht using he
  refine ⟨U,hu,?_⟩
  have e : (peak (univ : Finset (Fin n))) = (∑ t, b t • full (A t)) +
      (∑ t, v t • hinge (full (A t))) := by
    funext x
    obtain ⟨i,hi,hx⟩ := hr x
    rw [peak_eq (mem_univ i) (fun j _ => hi j)]
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hinge,hx]
  unfold Can
  rw [e]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun t _ =>
    Submodule.smul_mem _ _ (plain_le _ _ _ (full_mem _))) (Submodule.sum_mem _ fun t _ => ?_)
  by_cases hv : v t = 0
  · rw [hv,zero_smul]; exact Submodule.zero_mem _
  rw [ht t hv]
  apply Submodule.smul_mem
  exact gen_mem _ _ _ t (Subset.rfl) (hu t) ⟨subset_univ _,
    fun i => ⟨i,mem_part.mpr ⟨mem_univ _,rfl⟩⟩,fun u _ => mem_singleton_self _⟩


/-! A finite sampling lemma. We use uniform counting throughout. -/
section Counting
variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ]

def flag (p : Prop) : ℝ := if p then 1 else 0

def pr (P : Ω → Prop) : ℝ := (∑ w, flag (P w)) / Fintype.card Ω

theorem pr_nonneg (P : Ω → Prop) : 0 ≤ pr P :=
  div_nonneg (sum_nonneg fun _ _ => by unfold flag;split <;> simp) (by positivity)

theorem pr_congr {P Q : Ω → Prop} (h : ∀ w, P w ↔ Q w) : pr P = pr Q :=
  congrArg pr (funext fun w => propext (h w))

theorem pr_mono {P Q : Ω → Prop} (h : ∀ w, P w → Q w) : pr P ≤ pr Q := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro w _
  by_cases hp : P w
  · simp [flag,hp,h w hp]
  simp only [flag,ite_eq_right hp]
  split <;> simp

theorem pr_or {P Q Z : Ω → Prop} (h : ∀ w, P w → Q w ∨ Z w) :
    pr P ≤ pr Q + pr Z := by
  unfold pr
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun w _ => ?_
  specialize h w
  unfold flag
  split_ifs <;> norm_num
  tauto

theorem pr_cover {P : Ω → Prop} (D : Finset I) (E : I → Ω → Prop)
    (h : ∀ w, P w → ∃ i ∈ D, E i w) :
    pr P ≤ ∑ i ∈ D, pr (E i) := by
  unfold pr
  rw [← sum_div,sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun w _ => ?_
  have hn (i : I) (_ : i ∈ D) : 0 ≤ flag (E i w) := by unfold flag;split <;> simp
  by_cases hw : P w
  · obtain ⟨i,hi,he⟩ := h w hw
    exact le_trans (show flag (P w) ≤ flag (E i w) by simp [flag,hw,he])
      (single_le_sum hn hi)
  rw [flag,ite_eq_right hw]
  exact sum_nonneg hn

theorem pr_zero {P : Ω → Prop} (h : ∀ w, ¬ P w) : pr P = 0 := by simp [pr,flag,h]

theorem pr_one [Nonempty Ω] {P : Ω → Prop} (h : ∀ w, P w) : pr P = 1 := by
  simp [pr,flag,h,Fintype.card_ne_zero]

theorem pr_not [Nonempty Ω] (P : Ω → Prop) : pr (fun w => ¬ P w) = 1 - pr P := by
  have h : ∀ w, flag (¬ P w) = 1 - flag (P w) := by
    intro w
    by_cases hp : P w <;> simp [flag,hp]
  simp [pr,h,sum_sub_distrib,sub_div,Fintype.card_ne_zero]

theorem pr_equiv (e : Ω ≃ Λ) (P : Λ → Prop) :
    pr (fun w => P (e w)) = pr P := by
  unfold pr
  rw [Fintype.card_congr e, e.sum_comp (fun w => flag (P w))]

theorem pr_both (P : Ω → Prop) (Q : Λ → Prop) :
    pr (fun w : Ω × Λ => P w.1 ∧ Q w.2) = pr P * pr Q := by
  have h (w : Ω) (z : Λ) : flag (P w ∧ Q z) = flag (P w) * flag (Q z) := by
    by_cases hp : P w <;> simp [flag,hp]
  simp only [pr,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,h,
    ← mul_sum,← sum_mul,div_mul_div_comm]

theorem pr_all [Fintype I] (P : I → Ω → Prop) :
    pr (fun x : I → Ω => ∀ i, P i (x i)) = ∏ i, pr (P i) := by
  have h (x : I → Ω) : flag (∀ i, P i (x i)) = ∏ i, flag (P i (x i)) := by
    simp only [flag,prod_boole,mem_univ,forall_const]
    split <;> simp_all
  simp only [pr,h,prod_div_distrib,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow,
    Fintype.prod_sum (κ := fun _ : I => Ω) (fun i w => flag (P i w))]

theorem pr_const (I : Type) [Fintype I] (P : Ω → Prop) :
    pr (fun x : I → Ω => ∀ i, P (x i)) = pr P ^ Fintype.card I := by
  simpa using pr_all (fun _ : I => P)


variable [Nonempty Ω]

theorem pr_at [Fintype I] (i : I) (P : Ω → Prop) :
    pr (fun x : I → Ω => P (x i)) = pr P := by
  let E (j : I) (w : Ω) := j = i → P w
  have h (j) : pr (E j) = if j = i then pr P else 1 := by
    by_cases hj : j = i
    · subst j; simp [E]
    rw [ite_eq_right hj]
    exact pr_one fun _ he => (hj he).elim
  rw [pr_congr (Q := fun x => ∀ j, E j (x j)) (fun x => by simp [E]),pr_all E]
  simp only [h,prod_ite_eq',mem_univ,ite_true]

def splitSample (G J B Ω : Type) :
    (Stage G J B → Ω) ≃ (G → Ω) × (J → B → Ω) :=
  (Equiv.sumArrowEquivProdArrow G (J × B) Ω).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.curry J B Ω))

omit [Nonempty J] in
theorem pr_regroup (P : (J → B → Ω) → Prop) :
    pr (fun x : Stage G J B → Ω => P (fun j b => x (Sum.inr (j,b)))) = pr P := by
  let E := fun w : (G → Ω) × (J → B → Ω) => True ∧ P w.2
  calc
    _ = pr (fun x => E (splitSample G J B Ω x)) :=
      pr_congr (fun _ => ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩)
    _ = pr E := pr_equiv _ _
    _ = pr (fun _ : G → Ω => True) * pr P := pr_both (fun _ : G → Ω => True) P
    _ = pr P := by rw [pr_one (fun _ => trivial),one_mul]

omit [Nonempty J] in
theorem pr_rectangle (G B : Type) [Fintype G] [Fintype B]
    (j : J) (P Q : Ω → Prop) :
    pr (fun x : Stage G J B → Ω =>
      (∀ g, P (x (Sum.inl g))) ∧ ∀ b, Q (x (Sum.inr (j,b)))) =
      pr P ^ Fintype.card G * pr Q ^ Fintype.card B := by
  let Y (z : B → Ω) := ∀ b, Q (z b)
  let E := fun w : (G → Ω) × (J → B → Ω) => (∀ g, P (w.1 g)) ∧ Y (w.2 j)
  calc
    _ = pr E := pr_equiv (splitSample G J B Ω) E
    _ = pr (fun z : G → Ω => ∀ g, P (z g)) * pr (fun w : J → B → Ω => Y (w j)) :=
      pr_both (fun z : G → Ω => ∀ g, P (z g)) (fun w : J → B → Ω => Y (w j))
    _ = _ := by rw [pr_const,pr_at j Y,show pr Y = _ from pr_const B Q]

omit [Nonempty Ω] in
theorem pr_point (w : Ω) : pr (· = w) = 1 / (Fintype.card Ω : ℝ) := by
  simp [pr,flag]

theorem pr_pair [Fintype I] (i j : I) (h : i ≠ j) (v : Ω) :
    pr (fun x : I → Ω => x i = v ∧ x j = v) = (1 / (Fintype.card Ω : ℝ))^2 := by
  let E (l : I) (w : Ω) := l = i ∨ l = j → w = v
  have he (l) : pr (E l) = if l = i ∨ l = j then 1 / (Fintype.card Ω : ℝ) else 1 := by
    by_cases hl : l = i ∨ l = j
    · rw [ite_eq_left hl]
      simpa [E,hl] using pr_point v
    rw [ite_eq_right hl]
    exact pr_one fun _ ha => (hl ha).elim
  rw [pr_congr (Q := fun x => ∀ l, E l (x l)) (fun x => ?_),pr_all E]
  · have hf : (univ.filter fun l => l = i ∨ l = j) = {i,j} := by ext; simp
    simp only [he,prod_ite,hf,prod_const_one,mul_one,prod_const,card_insert_of_notMem
      (show i ∉ ({j} : Finset I) by simpa using h),card_singleton]
  exact ⟨fun z l hl => hl.elim (fun e => e.symm ▸ z.1) (fun e => e.symm ▸ z.2),
    fun z => ⟨z i (.inl rfl),z j (.inr rfl)⟩⟩


theorem pr_collision (I Ω : Type) [Fintype I] [Fintype Ω] [Nonempty Ω] :
    pr (fun x : I → Ω => ¬ Function.Injective x) ≤
      (Fintype.card I : ℝ)^2 / (Fintype.card Ω : ℝ) := by
  let H (i j : I) (x : I → Ω) := i ≠ j ∧ x i = x j
  have he (i j : I) : pr (H i j) ≤ 1 / (Fintype.card Ω : ℝ) := by
    by_cases hij : i = j
    · rw [pr_zero (fun _ h => h.1 hij)]
      positivity
    have he' : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
    apply le_trans (pr_cover univ (fun v x => x i = v ∧ x j = v)
      (fun x hx => ⟨x j,mem_univ _,hx.2,rfl⟩))
    simp only [pr_pair i j hij,sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (by field_simp)
  let E (i : I) (x : I → Ω) := ∃ j ∈ (univ : Finset I), H i j x
  have ha (x : I → Ω) (hx : ¬ Function.Injective x) : ∃ i ∈ univ, E i x := by
    unfold Function.Injective at hx
    push Not at hx
    obtain ⟨i,j,h,hn⟩ := hx
    exact ⟨i,mem_univ _,j,mem_univ _,hn,h⟩
  calc
    _ ≤ ∑ i, pr (E i) := pr_cover univ E ha
    _ ≤ ∑ _ : I, ∑ _ : I, 1 / (Fintype.card Ω : ℝ) := sum_le_sum fun i _ =>
      (pr_cover univ (H i) (fun _ h => h)).trans (sum_le_sum fun j _ => he i j)
    _ = _ := by simp [nsmul_eq_mul];ring

/-- A cell of size l may be filled with repeats. This single equation for
each set is the only information about the distribution used in the induction. -/
def uniformCell (l : ℕ) (A : Ω → Finset (Fin n)) : Prop :=
  ∀ Y : Finset (Fin n), pr (fun w => A w ⊆ Y) = ((#Y : ℝ) / n)^l

omit [Nonempty Ω] in
theorem uniform_single (n : ℕ) : uniformCell 1 (solitary (id : Fin n → Fin n)) := by
  intro Y
  simp [pr,flag,solitary]

def combined (B : Type) [Fintype B] (A : Ω → Finset (Fin n)) (w : B → Ω) :=
  univ.biUnion fun b => A (w b)

omit [Nonempty Ω] in
theorem uniform_next {l : ℕ} {A : Ω → Finset (Fin n)} (h : uniformCell l A) (B : Type)
    [Fintype B] : uniformCell (l * Fintype.card B) (combined B A) := by
  intro Y
  rw [pr_congr (Q := fun w => ∀ b, A (w b) ⊆ Y) (fun w => by simp [combined])]
  rw [pr_const B (fun w => A w ⊆ Y),h,pow_mul]


theorem guard_bound {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) {t : ℕ} (ht : 0 < t) :
    (1-z)^t * z ≤ 1/(t : ℝ) := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < t)]
  have h₁ : t * z ≤ (1+z)^t := by
    linarith [one_add_mul_le_pow (a := z) (by linarith) t]
  have hn : 0 ≤ 1-z := sub_nonneg.mpr hz'
  calc
    _ = (1-z)^t * (t*z) := by ring
    _ ≤ (1-z)^t * (1+z)^t := mul_le_mul_of_nonneg_left h₁ (pow_nonneg hn _)
    _ ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg z])

/-- If a color is rare, few fibers are contaminated throughout. If it is
common, many guards can test for it. The product estimate needs no cutoff. -/
theorem trade {p r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : r ≤ 2*p) (a l : ℕ) {t : ℕ} (ht : 0 < t) :
    (1-p^l)^(t*a) * (1-(1-r)^l)^(l*a) ≤ (2*l : ℝ)^(l*a) / (t : ℝ)^a := by
  have hpw := pow_le_one₀ (n := l) hp hp'
  have hf : 0 ≤ 1-(1-r)^l :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hr') (by linarith))
  have hf' : 1-(1-r)^l ≤ (2*l : ℝ)*p := by
    have hw := one_add_mul_le_pow (a := -r) (by linarith) l
    rw [← sub_eq_add_neg] at hw
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ l)]
  calc
    _ ≤ (1-p^l)^(t*a) * ((2*l : ℝ)*p)^(l*a) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf hf' _) (pow_nonneg (sub_nonneg.mpr hpw) _)
    _ = (2*l : ℝ)^(l*a) * ((1-p^l)^t * p^l)^a := by rw [mul_pow,mul_pow,pow_mul,pow_mul];ring
    _ ≤ (2*l : ℝ)^(l*a) * (1/(t : ℝ))^a := by
      have hn := sub_nonneg.mpr hpw
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (guard_bound (by positivity) hpw ht) a) (by positivity)
    _ = _ := by rw [div_pow,one_pow,mul_one_div]

variable {a l t d : ℕ}

theorem freq [NeZero n] (Y : Finset (Fin n)) :
    (#Y : ℝ)/n ≤ 1 := by
  have hn := NeZero.pos n
  rw [div_le_one (by positivity)]
  exact_mod_cast (card_le_univ Y).trans (Fintype.card_fin n).le

theorem freq_compl [NeZero n] (Y : Finset (Fin n)) :
    (#Yᶜ : ℝ)/n = 1-(#Y : ℝ)/n := by
  have hn := NeZero.pos n
  rw [card_compl,Nat.cast_sub (card_le_univ _),Fintype.card_fin,sub_div,div_self (by positivity)]

theorem pr_transport {Ω : Type} {F F' : Fintype Ω} {P Q : Ω → Prop}
    (h : ∀ x, P x ↔ Q x) : @pr Ω F P = @pr Ω F' Q := by
  cases Subsingleton.elim F F'
  exact pr_congr h

omit [Nonempty J] in
theorem guard_or_clear [NeZero n] {A : Ω → Finset (Fin n)} (hu : uniformCell l A)
    (ht : 0 < t) (a : ℕ) (j : J) (Y Z : Finset (Fin n)) (he : #Z ≤ 2 * #Y) :
    pr (fun x : Stage (Fin (t*a)) J (Fin (l*a)) → Ω =>
      (∀ g, ¬ A (x (Sum.inl g)) ⊆ Y) ∧ ∀ b, ¬ A (x (Sum.inr (j,b))) ⊆ Zᶜ) ≤
      (2*l : ℝ)^(l*a) / (t : ℝ)^a := by
  have hr := pr_rectangle (Fin (t*a)) (Fin (l*a)) j (fun w => ¬ A w ⊆ Y) (fun w => ¬ A w ⊆ Zᶜ)
  refine le_trans (le_of_eq ((pr_transport fun _ => Iff.rfl).trans hr)) ?_
  rw [pr_not (fun w => A w ⊆ Y),pr_not (fun w => A w ⊆ Zᶜ),hu,hu,
    Fintype.card_fin,Fintype.card_fin,freq_compl]
  refine trade (by positivity) (freq _) (by positivity) (freq _) ?_ _ _ ht
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity)


omit [Nonempty J] in
theorem row_failure [NeZero n] {A : Ω → Finset (Fin n)} (hu : uniformCell l A)
    (ht : 0 < t) (a : ℕ) :
    pr (fun x : Stage (Fin (t*a)) J (Fin (l*a)) → Ω => ¬ safe R K (A ∘ x)) ≤
      (Fintype.card J : ℝ) * ((2*l : ℝ)^(l*a) / (t : ℝ)^a) := by
  let Z := posClass R K ∪ negClass R K
  have hy : ∃ Y, (Y = posClass R K ∨ Y = negClass R K) ∧ #Z ≤ 2 * #Y := by
    have h : #Z ≤ #(posClass R K) + #(negClass R K) := card_union_le _ _
    rcases le_total #(posClass R K) #(negClass R K) with hc|hc
    · exact ⟨_,.inr rfl,by omega⟩
    exact ⟨_,.inl rfl,by omega⟩
  obtain ⟨Y,hy,he⟩ := hy
  let E (j : J) (x : Stage (Fin (t*a)) J (Fin (l*a)) → Ω) :=
    (∀ g, ¬ A (x (Sum.inl g)) ⊆ Y) ∧ ∀ b, ¬ A (x (Sum.inr (j,b))) ⊆ Zᶜ
  have hh (x : Stage (Fin (t*a)) J (Fin (l*a)) → Ω)
      (h : ¬ safe R K (A ∘ x)) : ∃ j ∈ univ, E j x := by
    unfold safe at h
    push Not at h
    obtain ⟨hp,hn,j,hj⟩ := h
    refine ⟨j,mem_univ _,?_,hj⟩
    rcases hy with rfl|rfl
    · exact hp
    exact hn
  refine (pr_cover univ E hh).trans ?_
  calc
    _ ≤ ∑ _ : J, (2*l : ℝ)^(l*a) / (t : ℝ)^a :=
      sum_le_sum fun j _ => guard_or_clear hu ht a j Y Z he
    _ = _ := by simp

omit [Nonempty J] in
theorem bad_stage [NeZero n] {A : Ω → Finset (Fin n)} (hu : uniformCell l A)
    (hc : ∀ i, #(U i).C ≤ d) (ht : 0 < t) (a : ℕ) :
    pr (fun x : Stage (Fin (t*a)) J (Fin (l*a)) → Ω => ¬ good U (A ∘ x)) ≤
      (q : ℝ) * (2^d * (Fintype.card J * ((2*l : ℝ)^(l*a) / (t : ℝ)^a))) := by
  let L := Fintype.card J * ((2*l : ℝ)^(l*a) / (t : ℝ)^a)
  let F (i : Fin q) (K : Finset (Fin n)) (x : Stage (Fin (t*a)) J (Fin (l*a)) → Ω) :=
    ¬ safe (U i) K (A ∘ x)
  let E (i : Fin q) (x : Stage (Fin (t*a)) J (Fin (l*a)) → Ω) :=
    ∃ K ∈ (U i).C.powerset, F i K x
  have he (i) : pr (E i) ≤ 2^d * L := by
    refine (pr_cover (U i).C.powerset (F i) (fun _ h => h)).trans ?_
    calc
      _ ≤ ∑ _K ∈ (U i).C.powerset, L := sum_le_sum fun K _ => row_failure (U i) K hu ht a
      _ = (2:ℝ)^#(U i).C * L := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (hc i)) (by unfold L; positivity)
  have hh (x : Stage (Fin (t*a)) J (Fin (l*a)) → Ω) (h : ¬ good U (A ∘ x)) :
      ∃ i ∈ univ, E i x := by
    unfold good at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact ⟨i,mem_univ _,hi⟩
  refine (pr_cover univ E hh).trans ?_
  calc
    _ ≤ ∑ _ : Fin q, 2^d * L := sum_le_sum fun i _ => he i
    _ = _ := by simp [L]


theorem step_pr [NeZero n] {A : Ω → Finset (Fin n)} (hu : uniformCell l A)
    (hc : ∀ i, #(U i).C ≤ d) (ht : 0 < t) (hb : 0 < l*a) (k : ℕ) :
    pr (fun x : Stage (Fin (t*a)) J (Fin (l*a)) → Ω => Can U (A ∘ x) (k+1)) ≤
      (q : ℝ) * (2^d * (Fintype.card J * ((2*l : ℝ)^(l*a) / (t : ℝ)^a))) +
      pr (fun y : J → Fin (l*a) → Ω => Can U (combined (Fin (l*a)) A ∘ y) k) := by
  let P (y : J → Fin (l*a) → Ω) := Can U (combined (Fin (l*a)) A ∘ y) k
  let F (x : Stage (Fin (t*a)) J (Fin (l*a)) → Ω) := P (fun j b => x (Sum.inr (j,b)))
  have hf : pr F = pr P := by
    have h := pr_regroup (G := Fin (t*a)) P
    exact (pr_transport fun _ => Iff.rfl).trans (h.trans (pr_transport fun _ => Iff.rfl))
  have : Nonempty (Fin (l*a)) := ⟨⟨0,hb⟩⟩
  have he (x : Stage (Fin (t*a)) J (Fin (l*a)) → Ω) (hx : Can U (A ∘ x) (k+1)) :
      ¬ good U (A ∘ x) ∨ F x := by
    by_cases hg : good U (A ∘ x)
    · right
      have eq : combined (Fin (l*a)) A ∘ (fun j b => x (Sum.inr (j,b))) =
          joinCells (A ∘ x) := rfl
      unfold F P
      rw [eq]
      exact reduce (U := U) (k := k) (X := A ∘ x) hg hx
    exact .inl hg
  exact (pr_or he).trans (add_le_add (bad_stage hu hc ht a) hf.le)

end Counting

/-- For each number k of stages and fixed exponents d,a the number of
initial slots is O(t). The probability of representing the maximum on a
random filling is O(q*t/t^a). The constants do not depend on n or q. -/
theorem rare (d a k l : ℕ) (ha : 0 < a) (hl : 0 < l) :
    ∃ D : ℕ, ∀ (n q t : ℕ) [NeZero n] (U : Fin q → Root n), (∀ i, #(U i).C ≤ d) →
    0 < t → ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (A : Ω → Finset (Fin n)),
    uniformCell l A →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I), Fintype.card I ≤ D*t ∧
      pr (fun x : I → Ω => Can U (A ∘ x) k) ≤ (D : ℝ) * q * t / (t : ℝ)^a := by
  induction k generalizing l with
  | zero =>
    refine ⟨3,?_⟩
    intro n q t _ U hc ht Ω _ _ A hu
    refine ⟨Fin 3,inferInstance,inferInstance,by simp;omega,?_⟩
    apply le_trans ((pr_transport fun _ => Iff.rfl).trans (pr_zero
      (P := fun x : Fin 3 → Ω => Can U (A ∘ x) 0) (fun _ => impossible _ _))).le
    positivity
  | succ k ih =>
    have hb := Nat.mul_pos hl ha
    obtain ⟨C,hC⟩ := ih (l*(l*a)) (Nat.mul_pos hl hb)
    let D := 2^d*C*(2*l)^(l*a)+C+(a+C*(l*a))
    refine ⟨D,?_⟩
    intro n q t _ U hc ht Ω _ _ A hu
    have hy : uniformCell (l*(l*a)) (combined (Fin (l*a)) A) := by
      intro Y
      have h := uniform_next hu (Fin (l*a)) Y
      rw [Fintype.card_fin] at h
      exact (pr_transport fun _ => Iff.rfl).trans h
    obtain ⟨J,fi,ne,hJ,hp⟩ := hC n q t U hc ht _ _ hy
    let I := Stage (Fin (t*a)) J (Fin (l*a))
    have : Nonempty I := ⟨Sum.inl ⟨0,Nat.mul_pos ht ha⟩⟩
    refine ⟨I,inferInstance,inferInstance,?_,?_⟩
    · simp only [I,Stage,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod]
      calc
        _ ≤ t*a + C*t*(l*a) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hJ) _
        _ = (a+C*(l*a))*t := by ring
        _ ≤ D*t := Nat.mul_le_mul_right _ (by unfold D;omega)
    have hJ' : (Fintype.card J : ℝ) ≤ (C:ℝ)*t := by exact_mod_cast hJ
    calc
      _ ≤ _ := (pr_transport fun _ => Iff.rfl).le.trans (step_pr (J := J) hu hc ht hb k)
      _ ≤ (q : ℝ) * (2^d * (C*t * ((2*l : ℝ)^(l*a) / (t : ℝ)^a))) +
          (C : ℝ)*q*t/(t : ℝ)^a := add_le_add (by gcongr) hp
      _ = ((2:ℝ)^d*C*(2*l)^(l*a)+C)*q*t/(t : ℝ)^a := by ring
      _ ≤ _ := by
        have he : (2:ℝ)^d*C*(2*l)^(l*a)+C ≤ D := by
          exact_mod_cast (show 2^d*C*(2*l)^(l*a)+C ≤ D from Nat.le_add_right _ _)
        gcongr


theorem small_error {D r t k q : ℕ} (ht : D^2 + D < t) (hr : r ≤ D*t) (hq : q ≤ (t^4)^k) :
    (r : ℝ)^2 / (t : ℝ)^4 + (D : ℝ)*q*t/(t : ℝ)^(4*k+3) < 1 := by
  have ht₀ : 0 < t := by omega
  have htp : (0:ℝ) < t := by positivity
  have ht' : (D:ℝ)^2 + D < (t:ℝ)^2 := by
    exact_mod_cast ht.trans_le (Nat.le_self_pow (by decide : 2 ≠ 0) t)
  have hr' : (r : ℝ) ≤ D*(t:ℝ) := by exact_mod_cast hr
  have hq' : (q : ℝ) ≤ ((t:ℝ)^4)^k := by exact_mod_cast hq
  calc
    _ ≤ ((D:ℝ)*t)^2 / (t : ℝ)^4 + (D : ℝ)*((t:ℝ)^4)^k*t/(t : ℝ)^(4*k+3) := by gcongr
    _ = ((D:ℝ)^2+D)/(t:ℝ)^2 := by
      rw [pow_add,← pow_mul]
      field_simp
    _ < 1 := (div_lt_one (by positivity)).mpr ht'

/-- The support bound and the row count may have different exponents. -/
theorem no_framed (d k : ℕ) :
    ∃ N : ℕ, ∀ t ≥ N, ∀ q ≤ (t^4)^k, ¬ bounded (t^4) d q := by
  obtain ⟨D,hD⟩ := rare d (4*k+3) d 1 (by omega) (by decide)
  refine ⟨D^2+D+1,?_⟩
  intro t ht q hq hb
  have ht₀ : 0 < t := by omega
  have : NeZero (t^4) := ⟨by positivity⟩
  obtain ⟨U,hc,hall⟩ := produce hb
  obtain ⟨I,fi,ne,hi,hp⟩ := hD _ q t U hc ht₀ _ _ (uniform_single _)
  have he (f : I → Fin (t^4)) (_ : True) :
      ¬ Function.Injective f ∨ Can U (solitary id ∘ f) d := by
    by_cases hf : Function.Injective f
    · exact .inr (sample hf hall)
    exact .inl hf
  have hlo := (pr_or he).trans (add_le_add (pr_collision I (Fin (t^4))) hp)
  rw [pr_one (fun _ => trivial),Fintype.card_fin,Nat.cast_pow] at hlo
  exact (small_error (by omega : D^2+D < t) hi hq).not_ge hlo

theorem barrier (k N : ℕ) :
    ∃ n ≥ 2, N ≤ n ∧ ∀ q ≤ n^k, ¬ Exact n q := by
  let d := 8*k+2
  obtain ⟨M,hm⟩ := no_framed d d
  let t := M + N + d + 60
  have ht : t ≤ t^4 := Nat.le_self_pow (by decide) _
  have hn : t^4 ≤ (t^4)^8 := Nat.le_self_pow (by decide) _
  refine ⟨(t^4)^8,by unfold t at *;omega,by unfold t at *;omega,?_⟩
  intro q hq he
  have hq' : q ≤ (t^4)^d := by
    rw [← pow_mul] at hq
    exact hq.trans (Nat.pow_le_pow_right (by unfold t at *;omega) (by unfold d;omega))
  exact hm t (by unfold t;omega) q hq' (compress (by unfold t at *;omega)
    (by unfold d;omega) (by unfold t at *;omega) hq' he)

end
end PairErasure

theorem Conjectures.AiFoundations.ReluPairFeatureBarrier : (by
  classical
  exact
    ¬ (∃ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, 2 ≤ n → N ≤ n →
    ∃ q : ℕ, q ≤ n^k ∧
    ∃ U : Fin q → Fin n → Fin n → ℝ, ∃ v : Fin q → ℝ,
    ∀ x : Fin n → ℝ, ∃ i : Fin n, (∀ j, x j ≤ x i) ∧
    (∑ t, v t * max 0 (∑ a, ∑ b, U t a b * max (x a) (x b))) = x i)) := by
  rintro ⟨k,N,h⟩
  obtain ⟨n,h₂,hN,hn⟩ := PairErasure.barrier k N
  obtain ⟨q,hq,hw⟩ := h n h₂ hN
  exact hn q hq hw
