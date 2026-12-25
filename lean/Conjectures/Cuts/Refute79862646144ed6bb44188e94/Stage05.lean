import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage04
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

section ArchiveLatticeWalk
section PartSquareGraph

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

abbrev Coord := ℤ × ℤ

def box (m : ℕ) := Icc (-(m:ℤ)) m ×ˢ Icc (-(m:ℤ)) m
abbrev V (m : ℕ) := {p : Coord // p ∈ box m}
abbrev E (m : ℕ) := V m × V m

variable {m : ℕ} {h : ℝ}

theorem mem_box {p : Coord} : p ∈ box m ↔
    (-(m:ℤ) ≤ p.1 ∧ p.1 ≤ m) ∧ (-(m:ℤ) ≤ p.2 ∧ p.2 ≤ m) := by
  simp [box]

def east (p : Coord) : Coord := (p.1+1,p.2)
def north (p : Coord) : Coord := (p.1,p.2+1)
def west (p : Coord) : Coord := (p.1-1,p.2)
def south (p : Coord) : Coord := (p.1,p.2-1)

def rate (h : ℝ) := (4+h^4)⁻¹
theorem rate_pos (h : ℝ) : 0 < rate h := by unfold rate; positivity

theorem rate_upper (hh : 0 < h) : 4 * rate h < 1 := by
  rw [rate,←div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  linarith only [show 0 < h^4 by positivity]

theorem rate_lower (hh : 0 < h) (ht : h ≤ 1) : 1/5 ≤ rate h := by
  rw [rate,←one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [pow_le_one₀ hh.le ht (n := 4)])

def wire (h : ℝ) (x y : Coord) :=
  (if y = east x then rate h else 0) + (if y = north x then rate h else 0)

def graph (m : ℕ) (h : ℝ) : Network (E m) (V m) where
  u := Prod.fst
  v := Prod.snd
  c := fun i => wire h i.1.val i.2.val
  nonneg := fun _ => add_nonneg (ite_nonneg (rate_pos _).le le_rfl)
    (ite_nonneg (rate_pos _).le le_rfl)

def pad (f : V m → ℝ) (p : Coord) := if hp : p ∈ box m then f ⟨p,hp⟩ else 0

theorem pad_sum (f : V m → ℝ) (p : Coord) :
    ∑ y : V m, (if y.val = p then f y else 0) = pad f p := by
  by_cases hp : p ∈ box m
  · rw [pad,dite_eq_left hp,sum_eq_single (⟨p,hp⟩ : V m)]
    · simp
    · exact fun y _ hy => ite_eq_right (fun h => hy (Subtype.ext h))
    · simp
  · rw [pad,dite_eq_right hp]
    exact sum_eq_zero fun y _ => ite_eq_right (fun h : y.val = p => hp (h ▸ y.property))

theorem step_pairs (h : ℝ) (f : V m → ℝ) (x : V m) :
    (graph m h).step univ f x =
      (∑ y : V m, wire h x.val y.val * f y) +
      (∑ y : V m, wire h y.val x.val * f y) := by
  unfold graph
  simp only [Network.step,Network.link,mem_univ,ite_true,Fintype.sum_prod_type,
    mul_add,sum_add_distrib]
  rw [sum_comm]
  simp only [mul_ite,mul_zero,Fintype.sum_ite_eq']

theorem step_east (h : ℝ) (f : V m → ℝ) (x : V m) :
    ∑ y : V m, wire h x.val y.val * f y =
      rate h * (pad f (east x.val) + pad f (north x.val)) := by
  rw [←pad_sum,←pad_sum,mul_add,mul_sum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp [wire,add_mul,ite_mul,mul_ite]

theorem step_west (h : ℝ) (f : V m → ℝ) (x : V m) :
    ∑ y : V m, wire h y.val x.val * f y =
      rate h * (pad f (west x.val) + pad f (south x.val)) := by
  rw [←pad_sum,←pad_sum,mul_add,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e : x.val = east i.val ↔ i.val = west x.val := by
    simp only [east,west,Prod.ext_iff]; omega
  have n : x.val = north i.val ↔ i.val = south x.val := by
    simp only [north,south,Prod.ext_iff]; omega
  simp [wire,e,n,add_mul,ite_mul,mul_ite]

theorem step (h : ℝ) (f : V m → ℝ) (x : V m) :
    (graph m h).step univ f x = rate h *
      (pad f (east x.val) + pad f (north x.val) + (pad f (west x.val) + pad f (south x.val))) := by
  rw [step_pairs,step_east,step_west,←mul_add]

theorem safe (m : ℕ) (hh : 0 < h) : (graph m h).Safe (4 * rate h) := by
  refine ⟨rate_upper hh,fun x => ?_⟩
  have hp (p : Coord) : pad (m := m) (fun _ => 1) p ≤ 1 := by
    unfold pad
    split <;> norm_num
  rw [step,mul_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (rate_pos _).le
  linarith only [hp (east x.val),hp (north x.val),hp (west x.val),hp (south x.val)]

end PeresOne.Lattice
end
end PartSquareGraph

section PartDirections4

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

variable {m : ℕ} {h : ℝ}

def next (x : Coord) (d : Compass) :=
  if d.1 then (if d.2 then east x else west x)
  else (if d.2 then north x else south x)

def target (x : V m) (d : Compass) : V m :=
  if hv : next x.val d ∈ box m then ⟨_,hv⟩ else x

def live (x : V m) (d : Compass) := decide (next x.val d ∈ box m)

theorem target_val (x : V m) (d : Compass) (hd : live x d) :
    (target x d).val = next x.val d := by
  have he : next x.val d ∈ box m := of_decide_eq_true hd
  rw [target,dite_eq_left he]

def edge (x : V m) (d : Compass) : E m :=
  if d.2 then (x,target x d) else (target x d,x)

theorem along (h : ℝ) (x : V m) (d : Compass) :
    (graph m h).Along (edge x d) x (target x d) := by
  unfold edge
  split
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

theorem next_injective (x : Coord) : Function.Injective (next x) := by
  rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ he <;>
    simp [next,east,north,west,south] at he ⊢ <;> omega

theorem edge_unique (x : V m) (d e : Compass) (hd : live x d) (he : live x e)
    (hu : edge x d = edge x e) : d = e := by
  have hm : target x d = target x e := by
    unfold edge at hu
    split at hu <;> split at hu <;> simp only [Prod.mk.injEq] at hu
    · exact hu.2
    · exact hu.2.trans hu.1
    · exact hu.1.trans hu.2
    · exact hu.1
  apply next_injective x.val
  rw [←target_val x d hd,←target_val x e he,hm]

theorem edge_rate (h : ℝ) (x : V m) (d : Compass) (hd : live x d) :
    (graph m h).c (edge x d) = rate h := by
  have he := target_val x d hd
  rcases d with ⟨_|_,_|_⟩ <;>
    simp [graph,edge,wire,he,next,east,west,north,south,Prod.ext_iff]

def driver (m : ℕ) (hh : 0 < h) : (graph m h).Driver Compass where
  c := rate h
  nonneg := (rate_pos h).le
  sub := by
    rw [show Fintype.card Compass = 4 by decide]
    exact_mod_cast (rate_upper hh).le
  go := target
  live := live
  edge := edge
  unique := edge_unique
  joins := fun x d _ => along _ x d
  enough := fun x d hd => (edge_rate h x d hd).ge

def coord (h : ℝ) (p : Coord) : ℂ := (h * (p.1:ℝ) : ℝ) + (h * (p.2:ℝ) : ℝ)*Complex.I

def site (h : ℝ) (x : V m) := coord h x.val

@[simp] theorem coord_re (h : ℝ) (p : Coord) : (coord h p).re = h * p.1 := by simp [coord]
@[simp] theorem coord_im (h : ℝ) (p : Coord) : (coord h p).im = h * p.2 := by simp [coord]

theorem coord_next (h : ℝ) (p : Coord) (d : Compass) :
    coord h (next p d) = coord h p + delta h d := by
  rcases d with ⟨_|_,_|_⟩ <;> simp [coord,east,west,north,south,next,delta] <;> ring

def region (m : ℕ) (h : ℝ) (z : ℂ) := |z.re| ≤ h*m ∧ |z.im| ≤ h*m

theorem coord_in (hh : 0 < h) (p : Coord) :
    region m h (coord h p) ↔ p ∈ box m := by
  rw [region,coord_re,coord_im,abs_mul,abs_mul,abs_of_pos hh,
    mul_le_mul_iff_right₀ hh,mul_le_mul_iff_right₀ hh,mem_box,abs_le,abs_le]
  norm_cast

theorem driver_embeds (m : ℕ) (hh : 0 < h) :
    (driver m hh).Embeds (site h) (delta h) (region m h) := by
  intro x d hd
  rw [site,←coord_next] at hd
  have hv : live x d := decide_eq_true ((coord_in hh _).mp hd)
  refine ⟨hv,?_⟩
  change coord h (target x d).val = coord h x.val + delta h d
  rw [target_val _ _ hv,coord_next]

end PeresOne.Lattice
end
end PartDirections4

section PartLatticeModel

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

variable {m k : ℕ} {h : ℝ}

def label (hk : k ≤ m+1) : (Fin k × Fin k) ↪ V m where
  toFun := fun p => ⟨((p.1.val:ℤ), (p.2.val:ℤ)), by
    exact mem_box.mpr (by dsimp; omega)⟩
  inj' := by
    intro x y he
    have hu : ((x.1.val:ℤ),(x.2.val:ℤ)) = ((y.1.val:ℤ),(y.2.val:ℤ)) :=
      congrArg Subtype.val he
    simp only [Prod.mk.injEq,Int.ofNat_inj] at hu
    exact Prod.ext (Fin.ext hu.1) (Fin.ext hu.2)

def starts (hk : k ≤ m+1) := univ.map (label hk)

theorem starts_nonempty (hk : k ≤ m+1) (hp : 0 < k) : (starts hk).Nonempty :=
  ⟨_,mem_map.mpr ⟨(⟨0,hp⟩,⟨0,hp⟩),mem_univ _,rfl⟩⟩

theorem label_site (hk : k ≤ m+1) (p : Fin k × Fin k) (h : ℝ) :
    site h (label hk p) = point 0 (Quadrature.atGrid h p.1.val,Quadrature.atGrid h p.2.val) := by
  change coord h ((p.1.val:ℤ),(p.2.val:ℤ)) = _
  simp [coord,point,Quadrature.atGrid]

theorem start_bound (hk : k ≤ m+1) (hh : 0 < h) (hs : h*k = 1)
    {x : V m} (hx : x ∈ starts hk) :
    |(site h x).re| ≤ 1 ∧ |(site h x).im| ≤ 1 := by
  obtain ⟨p,_,rfl⟩ := mem_map.mp hx
  have he (j : Fin k) : h*j.val ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr j.isLt.le) hh.le).trans_eq hs
  rw [label_site]
  simpa [point,Quadrature.atGrid,abs_of_pos hh,abs_mul] using And.intro (he p.1) (he p.2)

theorem start_buffer (hk : k ≤ m+1) (hh : 0 < h) (hs : h*k = 1)
    {R : ℝ} (hr : 1+R ≤ h*m) (x : V m) (hx : x ∈ starts hk) (z : ℂ) (hz : ‖z‖ < R) :
    region m h (site h x + z) := by
  obtain ⟨hx₁,hx₂⟩ := start_bound hk hh hs hx
  exact ⟨(abs_add_le _ _).trans ((add_le_add hx₁ ((Complex.abs_re_le_norm z).trans hz.le)).trans hr),
    (abs_add_le _ _).trans ((add_le_add hx₂ ((Complex.abs_im_le_norm z).trans hz.le)).trans hr)⟩

variable {J : Type} [Fintype J] (hh : 0 < h) (r a : ℝ) (W : Windows J (V m))

def model : Model J ℂ where
  V := V m
  I := E m
  G := graph m h
  θ := 4 * rate h
  safe := safe m hh
  b := fun _ => h^2
  source := fun _ => sq_nonneg _
  W := W
  D := {S | LongChain (site h) h a S}
  near := fun v z => dist z (site h v) < r
  scale := Real.sqrt (4+h^4)
  positive := by positivity

variable (hk : k ≤ m+1) (hp : 0 < k)

def trial (hk : k ≤ m+1) (hp : 0 < k) : (model hh r a W).GridTrial where
  site := site h
  U := starts hk
  nonempty := starts_nonempty hk hp
  driver := driver m hh
  h := h
  positive := hh
  price := fun _ => le_rfl
  edge := rfl

def square (hs : h*k = 1) (T : ℝ) : ((trial hh r a W hk hp).plan T).Square 0 1 where
  size := k
  side := hs
  label := label hk
  injective := (label hk).injective
  support := rfl
  embedding := fun i => label_site hk i _

def interior (hs : h*k = 1) {R : ℝ} (hr : 1+R ≤ h*m) : (trial hh r a W hk hp).Inside R r a where
  good := region m h
  rule := driver_embeds m hh
  starts := start_buffer hk hh hs hr
  near := fun _ _ he => he
  accept := fun _ he => he

end PeresOne.Lattice
end
end PartLatticeModel

section PartMeshFamily

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

def gap (n : ℕ) := 1 / ((n:ℝ)+1)
def size (b n : ℕ) := b*(n+1)+n

theorem gap_pos (n : ℕ) : 0 < gap n := by unfold gap; positivity
theorem gap_le (n : ℕ) : gap n ≤ 1 := by
  rw [gap,div_le_iff₀ (by positivity)]
  simp

theorem gap_limit : Tendsto gap atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem gap_unit (n : ℕ) : gap n * ((n+1:ℕ):ℝ) = 1 := by
  simp only [gap,Nat.cast_succ]
  field_simp

theorem size_ge (b n : ℕ) : n+1 ≤ size b n + 1 := by unfold size; omega

theorem outer (b n : ℕ) : gap n * ((size b n : ℝ)+1) = b+1 := by
  have he : size b n + 1 = (b+1)*(n+1) := by unfold size; ring
  rw [←Nat.cast_add_one,he,Nat.cast_mul,mul_left_comm,gap_unit,mul_one,Nat.cast_add_one]

theorem inner (b n : ℕ) : (b:ℝ) ≤ gap n * size b n := by
  have ho := outer b n
  linarith only [ho,gap_le n]

variable {J : Type} [Fintype J] (b : ℕ) (r a : ℝ)
  (W : ∀ n : ℕ, Windows J (V (size b n)))

def family (n : ℕ) : Model J ℂ :=
  model (gap_pos n) r a (W n)

def experiments (n : ℕ) : (family b r a W n).GridTrial :=
  trial (gap_pos n) r a (W n) (size_ge b n) (Nat.succ_pos _)

def unit_starts (n : ℕ) : ((experiments b r a W n).plan 1).Square 0 1 :=
  square (gap_pos n) r a (W n) (size_ge b n) (Nat.succ_pos _) (gap_unit n) 1

variable {b r a} {p R : ℝ} {K : Set (Set ℂ)}

def confined (hb : 1+R ≤ (b:ℝ)) (n : ℕ) : (experiments b r a W n).Inside R r a :=
  interior (gap_pos n) r a (W n) (size_ge b n) (Nat.succ_pos _) (gap_unit n)
    (hb.trans (inner b n))

theorem lower (h : Brownian.Evidence K a R p) (hr : 0 < r) (ha : r ≤ a/2)
    (hb : 1+R ≤ (b:ℝ)) : ∀ᶠ i in atTop, p/8 ≤ (family b r a W i).onePair K :=
  h.2.2.2.2 J _ (experiments b r a W) r hr ha gap_limit (unit_starts b r a W)
    (Eventually.of_forall fun i => ⟨confined W hb i⟩)

theorem block (h : Brownian.Evidence K a R p) (hr : 0 < r) (ha : r ≤ a/2)
    (hb : 1+R ≤ (b:ℝ)) {μ : ProbabilityMeasure (Twin J)} {A : J → J → ℝ}
    {q : J → ℂ → Prop} {N : ℕ} {B C H : ℝ}
    (hμ : GaussianTwin μ (twinQuad A)) (hm : Model.Consistent (family b r a W) A)
    (hC : 0 ≤ C) (hs : ∀ᶠ n in atTop, (family b r a W n).Setup q N B C H) (k : ℕ) :
    (μ : Measure (Twin J)).real (MeshEvent K q (Model.allowance B H k))ᶜ ≤
      (1 - Model.factor H (p/8))^k + 4*C*(1/2:ℝ)^N :=
  h.block (experiments b r a W) hr ha gap_limit (unit_starts b r a W)
    (Eventually.of_forall fun i => ⟨confined W hb i⟩) hμ hm hC hs k

end PeresOne.Lattice
end
end PartMeshFamily

section PartConcreteLower

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

open ProbabilityTheory

def mass (K : Set (Set ℂ)) (b n : ℕ) (r a : ℝ) :=
  let G := graph (size b n) (gap n)
  let near := fun v : V (size b n) => fun z : ℂ => dist z (site (gap n) v) < r
  let allowed := {S : Finset (V (size b n)) | LongChain (site (gap n)) (gap n) a S}
  PeresOne.two (G.rates (fun _ => (gap n)^2)) (G.edgeMatch allowed (Approx K near))

private def noTests (m : ℕ) : Windows Empty (V m) where
  sites := Empty.elim
  k := Empty.elim
  a := Empty.elim
  r := Empty.elim
  k_nonneg := fun j => nomatch j
  a_pos := fun j => nomatch j
  r_pos := fun j => nomatch j

theorem concrete_lower {K : Set (Set ℂ)} {a R p : ℝ}
    (h : Brownian.Evidence K a R p) {b : ℕ} (hb : 1+R ≤ (b:ℝ))
    {r : ℝ} (hr : 0 < r) (ha : r ≤ a/2) :
    ∀ᶠ n in atTop, p/8 ≤ mass K b n r a :=
  lower (fun n => noTests (size b n)) h hr ha hb

variable {P : Measure Brownian.Path} [IsProbabilityMeasure P]

theorem concrete_event (hP : IsBrownianReal Brownian.evaluate P)
    (hp : 0 < Brownian.two P Brownian.event) :
    ∃ (m b₀ : ℕ) (a c : ℝ), 0 < a ∧ 0 < c ∧
      ∀ b ≥ b₀, ∀ r : ℝ, 0 < r → r ≤ a/2 →
        ∀ᶠ n in atTop, c ≤ mass (Brownian.large m) b n r a := by
  obtain ⟨m,a,R,p,h⟩ := Brownian.evidence_of_event hP hp
  obtain ⟨b₀,hb⟩ := exists_nat_gt (1+R)
  refine ⟨m,b₀,a,p/8,h.1,div_pos h.2.2.1 (by norm_num),?_⟩
  intro b hb' r hr hra
  exact concrete_lower h (hb.le.trans (Nat.cast_le.mpr hb')) hr hra

theorem concrete_pattern (hP : IsBrownianReal Brownian.evaluate P)
    {K : Set (Set ℂ)} {a p : ℝ}
    (hk : ∀ C ∈ K, IsCompact C) (ha : 0 < a)
    (hd : ∀ C ∈ K, ∃ x ∈ C, ∃ y ∈ C, 2*a ≤ dist x y)
    (hp : p < (Brownian.two P).real (Brownian.hitEvent 1 K)) (hp0 : 0 < p)
    {b : ℕ} (hb : 1 + 4/Real.sqrt p ≤ (b:ℝ))
    {r : ℝ} (hr : 0 < r) (hra : r ≤ a/2) :
    ∀ᶠ n in atTop, p/8 ≤ mass K b n r a :=
  concrete_lower (Brownian.evidence_of_cover hP hk ha hd hp hp0) hb hr hra

end PeresOne.Lattice
end
end PartConcreteLower
end ArchiveLatticeWalk

section ArchiveLatticeGeometry
section PartRoof

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

variable {m : ℕ} {h D : ℝ}

theorem vertices (m : ℕ) : Fintype.card (V m) = (2*m+1)^2 := by
  have hc : (Icc (-(m:ℤ)) m).card = 2*m+1 := by rw [Int.card_Icc]; omega
  rw [Fintype.card_coe (box m),box,card_product,hc,sq]

theorem total_source (hh : 0 < h) (hd : h*((m:ℝ)+1) = D) :
    ∑ _x : V m, h^2 ≤ 4 * D^2 := by
  rw [sum_const,card_univ,vertices,nsmul_eq_mul,Nat.cast_pow,←mul_pow]
  have hu : ((2*m+1:ℕ):ℝ)*h ≤ 2*D := by
    push_cast
    linarith
  refine (pow_le_pow_left₀ (by positivity) hu 2).trans_eq ?_
  ring

def roof (D h : ℝ) (p : Coord) := (5/2:ℝ) * (D^2 - (h * p.1)^2)

theorem roof_nonneg (hh : 0 < h) (hd : h*((m:ℝ)+1) = D) {p : Coord}
    (hx : -(m:ℤ)-1 ≤ p.1 ∧ p.1 ≤ m+1) : 0 ≤ roof D h p := by
  have hl : -((m:ℝ)+1) ≤ (p.1:ℝ) := by
    rw [neg_add]
    exact_mod_cast hx.1
  have hu : (p.1:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hx.2
  have he : |h * p.1| ≤ D := by
    rw [abs_mul,abs_of_pos hh,←hd]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hl,hu⟩) hh.le
  unfold roof
  refine mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2

theorem roof_sum (D h : ℝ) (p : Coord) :
    roof D h (east p) + roof D h (north p) + (roof D h (west p) + roof D h (south p)) =
      4 * roof D h p - 5*h^2 := by
  simp only [roof,east,north,west,south,Int.cast_add,Int.cast_one,Int.cast_sub]
  ring

theorem roof_step (hh : 0 < h) (hd : h*((m:ℝ)+1) = D) (x : V m) :
    (graph m h).step univ (fun y => roof D h y.val) x ≤
      rate h * (4 * roof D h x.val - 5*h^2) := by
  have he (p : Coord) (hx : -(m:ℤ)-1 ≤ p.1 ∧ p.1 ≤ m+1) :
      pad (m := m) (fun y => roof D h y.val) p ≤ roof D h p := by
    unfold pad
    split
    · exact le_rfl
    · exact roof_nonneg hh hd hx
  have hx := (mem_box.mp x.property).1
  rw [step,←roof_sum]
  apply mul_le_mul_of_nonneg_left _ (rate_pos _).le
  exact add_le_add (add_le_add (he _ (by unfold east; dsimp; omega))
    (he _ (by unfold north; dsimp; omega)))
    (add_le_add (he _ (by unfold west; dsimp; omega))
      (he _ (by unfold south; dsimp; omega)))

theorem barrier (hh : 0 < h) (ht : h ≤ 1) (hd : h*((m:ℝ)+1) = D) :
    (graph m h).Barrier (fun _ => h^2) (4*D^2) := by
  have hp (x : V m) : 0 ≤ roof D h x.val := by
    have hu := (mem_box.mp x.property).1
    exact roof_nonneg hh hd (by omega)
  refine ⟨fun x => roof D h x.val,hp,?_,?_⟩
  · intro x
    unfold roof
    nlinarith only [sq_nonneg D,sq_nonneg (h * (x.val.1:ℝ))]
  · intro x
    refine le_trans (add_le_add_right (roof_step hh hd x) _) ?_
    have h1 := mul_le_mul_of_nonneg_right (rate_upper hh).le (hp x)
    have h2 := mul_le_mul_of_nonneg_right (rate_lower hh ht) (sq_nonneg h)
    linarith only [h1,h2]

end PeresOne.Lattice
end
end PartRoof

section PartGridChart

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

variable {m l : ℕ} {h : ℝ} (v : V m)
def X (u : V m) := u.val.1 - v.val.1
def Y (u : V m) := u.val.2 - v.val.2
def translate (x y : ℤ) := (v.val.1+x,v.val.2+y)
def atXY (x y : ℤ) : V m :=
  if he : translate v x y ∈ box m then ⟨_,he⟩ else v

def Clearance (l : ℕ) := ∀ x y, radius x y ≤ l → translate v x y ∈ box m

variable {v}
theorem atXY_val (hl : Clearance v l) {x y : ℤ} (hr : radius x y ≤ l) :
    (atXY v x y).val = translate v x y := by
  rw [atXY,dite_eq_left (hl x y hr)]

theorem recover (v u : V m) : atXY v (X v u) (Y v u) = u := by
  have he : translate v (X v u) (Y v u) = u.val := by
    ext <;> simp [translate,X,Y]
  have hv : translate v (X v u) (Y v u) ∈ box m := he.symm ▸ u.property
  exact Subtype.ext (by rw [atXY,dite_eq_left hv]; exact he)

theorem coords (hl : Clearance v l) (x y : ℤ) (hr : radius x y ≤ l) :
    X v (atXY v x y) = x ∧ Y v (atXY v x y) = y := by
  simp [X,Y,atXY_val hl hr,translate]

theorem right (hl : Clearance v l) (x y : ℤ) (hr : radius x y ≤ l) (hx : x < l) :
    (atXY v (x+1) y).val = east (atXY v x y).val := by
  have h : radius (x+1) y ≤ l := by unfold radius at *; omega
  rw [atXY_val hl h,atXY_val hl hr]
  simp [translate,east,add_assoc]

theorem up (hl : Clearance v l) (x y : ℤ) (hr : radius x y ≤ l) (hy : y < l) :
    (atXY v x (y+1)).val = north (atXY v x y).val := by
  have h : radius x (y+1) ≤ l := by unfold radius at *; omega
  rw [atXY_val hl h,atXY_val hl hr]
  simp [translate,north,add_assoc]

def chart (hl : Clearance v l) (hh : 0 < h) (ht : h ≤ 1) : (graph m h).Chart l (1/5) where
  X := X v
  Y := Y v
  point := atXY v
  recover := fun u _ => recover v u
  coord := coords hl
  horiz := fun x y => (atXY v x y,atXY v (x+1) y)
  vert := fun x y => (atXY v x y,atXY v x (y+1))
  right := by
    intro x y hr hx
    refine ⟨Or.inl ⟨rfl,rfl⟩,?_⟩
    change 1/5 ≤ wire h _ _
    rw [wire,ite_eq_left (right hl x y hr hx)]
    exact (rate_lower hh ht).trans (le_add_of_nonneg_right
      (ite_nonneg (rate_pos _).le le_rfl))
  up := by
    intro x y hr hy
    refine ⟨Or.inl ⟨rfl,rfl⟩,?_⟩
    change 1/5 ≤ wire h _ _
    rw [wire,ite_eq_left (up hl x y hr hy)]
    exact (rate_lower hh ht).trans (le_add_of_nonneg_left
      (ite_nonneg (rate_pos _).le le_rfl))

theorem chart_center (hl : Clearance v l) (hh : 0 < h) (ht : h ≤ 1) :
    (chart hl hh ht).point 0 0 = v := by
  change atXY v 0 0 = v
  simpa only [X,Y,sub_self] using recover v v

end PeresOne.Lattice
end
end PartGridChart

section PartChartDist

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

variable {m l : ℕ} {h : ℝ} {v : V m}

def layer (x y : V m) := radius (X x y) (Y x y)

theorem layer_eq (hh : 0 < h) (x y : V m) :
    h * layer x y = max |(site h y - site h x).re| |(site h y - site h x).im| := by
  simp only [layer,radius,Nat.cast_max,mul_max_of_nonneg _ _ hh.le,Nat.cast_natAbs,
    Int.cast_abs,X,Y,Int.cast_sub,Complex.sub_re,Complex.sub_im,site,coord_re,coord_im,
    ←mul_sub,abs_mul,abs_of_pos hh]

theorem layer_lower (hh : 0 < h) (x y : V m) :
    h * layer x y ≤ dist (site h x) (site h y) := by
  rw [layer_eq hh,dist_comm,Complex.dist_eq]
  exact max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

theorem layer_upper (hh : 0 < h) (x y : V m) :
    dist (site h x) (site h y) ≤ 2 * (h * layer x y) := by
  rw [layer_eq hh,dist_comm,Complex.dist_eq,two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (le_max_left _ _) (le_max_right _ _))

theorem layer_step (hh : 0 < h) (x y : V m) (hs : dist (site h x) (site h y) ≤ h) :
    layer v y ≤ layer v x + 1 := by
  have he : layer x y ≤ 1 := by
    have hu := (layer_lower hh x y).trans hs
    have hp : (layer x y : ℝ) ≤ 1 := (mul_le_mul_iff_right₀ hh).mp (by simpa using hu)
    exact_mod_cast hp
  unfold layer radius X Y at *
  omega

theorem layer_far (hh : 0 < h) {a : ℝ} (hl : h*l ≤ a/4) (x : V m)
    (hd : a/2 ≤ dist (site h v) (site h x)) : l ≤ layer v x := by
  have hu := hd.trans (layer_upper hh v x)
  have he : h*l ≤ h*layer v x := by linarith
  exact_mod_cast (mul_le_mul_iff_right₀ hh).mp he

theorem clearance_of_dist (hh : 0 < h)
    (he : ‖site h v‖ + h*l ≤ h*m) : Clearance v l := by
  intro x y hxy
  have hx : |(x:ℝ)| ≤ l ∧ |(y:ℝ)| ≤ l := by
    have hu : (radius x y:ℝ) ≤ l := by exact_mod_cast hxy
    simpa only [radius,Nat.cast_max,max_le_iff,Nat.cast_natAbs,Int.cast_abs] using hu
  rw [←coord_in hh]
  have h1 := (Complex.abs_re_le_norm (site h v)).trans (show ‖site h v‖ ≤ h*m - h*l by linarith)
  have h2 := (Complex.abs_im_le_norm (site h v)).trans (show ‖site h v‖ ≤ h*m - h*l by linarith)
  simp only [site,coord_re,coord_im] at h1 h2
  simp only [region,coord_re,coord_im,translate,Int.cast_add,mul_add]
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul h (x:ℝ),abs_of_pos hh]
    linarith only [h1,mul_le_mul_of_nonneg_left hx.1 hh.le]
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul h (y:ℝ),abs_of_pos hh]
    linarith only [h2,mul_le_mul_of_nonneg_left hx.2 hh.le]

theorem chain_spans (hh : 0 < h) (ht : h ≤ 1) (hc : Clearance v l)
    {a : ℝ} (hl : h*l ≤ a/4) {S : Finset (V m)}
    (hs : LongChain (site h) h a S) (hv : v ∈ S) :
    (chart hc hh ht).Spans S := by
  refine hs.spans _ ((chart_center hc hh ht).symm ▸ hv) ?_ ?_
  · exact fun x y he => layer_step (v := v) hh x y he
  · rw [chart_center]
    exact fun x hd => layer_far (v := v) hh hl x hd

end PeresOne.Lattice
end
end PartChartDist
end ArchiveLatticeGeometry

section ArchiveWindowGrid
section PartGridIntegral

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

open Quadrature
variable {m : ℕ} {h D : ℝ} {f : ℂ → ℝ}

def inSquare (D : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((p.1-D:ℝ):ℂ) + ((p.2-D:ℝ):ℂ)*Complex.I

def area (D : ℝ) (f : ℂ → ℝ) := plane (2*D) (f ∘ inSquare D)

def Vanishes (D : ℝ) (f : ℂ → ℝ) := ∀ z : ℂ, z.re = -D ∨ z.im = -D → f z = 0

def width (m : ℕ) := 2*m+1

theorem interior_sum (m : ℕ) (g : Coord → ℝ) :
    ∑ x : V m, g x.val =
      ∑ i ∈ range (width m), ∑ j ∈ range (width m), g ((i:ℤ)-m,(j:ℤ)-m) := by
  let L (n : ℕ) := (n:ℤ) - m
  have he (F : ℤ → ℝ) :
      ∑ i ∈ Icc (-(m:ℤ)) m, F i = ∑ i ∈ range (width m), F (L i) := by
    symm
    refine sum_bij (fun i _ => L i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      simp only [mem_range,width] at hi
      rw [mem_Icc]
      unfold L
      omega
    · intro i _ j _ e
      unfold L at e
      omega
    · intro x hx
      rw [mem_Icc] at hx
      refine ⟨(x + m).toNat,mem_range.mpr ?_,?_⟩
      · unfold width; omega
      · unfold L; omega
  rw [univ_eq_attach,sum_attach,box,sum_product,he]
  exact sum_congr rfl fun i _ => he (fun j => g (L i,j))

theorem grid_sum (hd : h*((m:ℝ)+1) = D) (hz : Vanishes D f) :
    grid (width m + 1) h (f ∘ inSquare D) = ∑ x : V m, f (site h x) := by
  have hx (y : ℝ) : f (inSquare D (atGrid h 0,y)) = 0 :=
    hz _ (Or.inl (by simp [inSquare,atGrid]))
  have hy (x : ℝ) : f (inSquare D (x,atGrid h 0)) = 0 :=
    hz _ (Or.inr (by simp [inSquare,atGrid]))
  rw [grid,sum_range_succ']
  simp only [Function.comp_apply,hx,sum_const_zero,add_zero]
  unfold site
  rw [interior_sum m (fun p => f (coord h p))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range_succ',hy,add_zero]
  refine sum_congr rfl fun j _ => ?_
  have he (i : ℕ) : atGrid h (i+1) - D = h * (((i:ℤ)-m:ℤ):ℝ) := by
    rw [atGrid,←hd]
    push_cast
    ring
  simp only [inSquare,coord,he]

theorem mesh_area (b : ℕ) (f : ℂ → ℝ) (hf : Continuous f)
    (hz : Vanishes ((b:ℝ)+1) f) :
    Tendsto (fun n => (gap n)^2 * ∑ x : V (size b n), f (site (gap n) x)) atTop
      (𝓝 (area ((b:ℝ)+1) f)) := by
  have he (n : ℕ) : gap n * ((width (size b n) + 1 : ℕ):ℝ) = 2*((b:ℝ)+1) := by
    unfold width
    push_cast
    linarith only [outer b n]
  have hc : Continuous (f ∘ inSquare ((b:ℝ)+1)) := hf.comp (by unfold inSquare; fun_prop)
  have ht := plane_limit (N := fun n => width (size b n) + 1) (by positivity)
    gap_limit (Eventually.of_forall fun n => ⟨(gap_pos n).le,he n⟩) hc
  simp_rw [fun n => grid_sum (outer b n) hz,smul_eq_mul] at ht
  exact ht

end PeresOne.Lattice
end
end PartGridIntegral

section PartWindowData

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

structure Profile (B : ℝ) where
  n : ℕ
  hn : 0 < n
  center : ℂ
  tol : ℝ
  R : ℕ → ℝ
  pos : ∀ i, 0 < R i
  half : ∀ i, R (i+1) = R i / 2
  f : ℕ → ℂ → ℝ
  cont : ∀ i < n, Continuous (f i)
  nn : ∀ i < n, ∀ z, 0 ≤ f i z
  height : ∀ i < n, ∀ z, f i z ≤ B / (R i)^2
  support : ∀ i < n, ∀ z, f i z ≠ 0 → dist center z ≤ R i

theorem norm_center (x z : ℂ) : ‖z‖ ≤ ‖x‖ + dist x z := by
  rw [dist_eq_norm]
  exact norm_le_norm_add_norm_sub _ _

namespace Profile
variable {B a r h : ℝ} {b m : ℕ} (F : Profile B)

def mean (z : ℂ) : ℝ := (∑ i ∈ range F.n, F.f i z) / F.n

theorem mean_nonneg (z : ℂ) : 0 ≤ F.mean z :=
  div_nonneg (sum_nonneg fun i hi => F.nn i (mem_range.mp hi) z) (Nat.cast_nonneg _)

theorem mean_cont : Continuous F.mean :=
  (continuous_finsetSum (range F.n) fun i hi => F.cont i (mem_range.mp hi)).div_const _

def weights (h : ℝ) (v : V m) : ℝ := h^2 * F.mean (site h v)

theorem weights_nn (h : ℝ) (v : V m) : 0 ≤ F.weights h v :=
  mul_nonneg (sq_nonneg _) (F.mean_nonneg _)

theorem average (h : ℝ) (v : V m) :
    (F.n : ℝ) * F.weights h v = ∑ i ∈ range F.n, h^2 * F.f i (site h v) := by
  rw [weights,mean,←mul_sum,mul_left_comm,mul_div_cancel₀ _ (by exact_mod_cast F.hn.ne')]

structure Fits (b : ℕ) (a r : ℝ) : Prop where
  near : r ≤ F.tol
  offset : ∀ i < F.n, 2 * F.tol ≤ F.R i
  extent : ∀ i < F.n, F.R i ≤ a/12
  margin : ‖F.center‖ + 2 * F.tol + a/4 ≤ (b:ℝ)
  normal : ∀ i < F.n, area ((b:ℝ)+1) (F.f i) ≤ 1

def Light (m : ℕ) (h : ℝ) : Prop :=
  ∀ i ∈ range F.n, ∑ v : V m, h^2 * F.f i (site h v) ≤ 2

variable {F}

theorem Fits.vanish (s : F.Fits b a r) (hr : 0 < r) {i : ℕ} (hi : i < F.n) :
    Vanishes ((b:ℝ)+1) (F.f i) := by
  intro z hz
  by_contra he
  have hc := (norm_center F.center z).trans (add_le_add le_rfl (F.support i hi z he))
  have hl : (b:ℝ) + 1 ≤ ‖z‖ := by
    rcases hz with h | h
    · simpa only [h,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)+1)]
        using Complex.abs_re_le_norm z
    · simpa only [h,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)+1)]
        using Complex.abs_im_le_norm z
  linarith only [s.extent i hi,s.margin,s.near,hr,hc,hl,F.pos i]

theorem Fits.mean_vanish (s : F.Fits b a r) (hr : 0 < r) :
    Vanishes ((b:ℝ)+1) F.mean := by
  intro z hz
  rw [mean,sum_eq_zero (fun i hi => s.vanish hr (mem_range.mp hi) z hz),zero_div]

theorem Fits.light (s : F.Fits b a r) (hr : 0 < r) :
    ∀ᶠ n in atTop, F.Light (size b n) (gap n) := by
  unfold Light
  rw [Finset.eventually_all]
  intro i hi
  have hi' := mem_range.mp hi
  have ht := mesh_area b _ (F.cont i hi') (s.vanish hr hi')
  simp_rw [←mul_sum]
  exact (ht.eventually_lt_const ((s.normal i hi').trans_lt (by norm_num : (1:ℝ)<2))).mono
    fun _ e => e.le

theorem Light.mass (s : F.Light m h) : ∑ v : V m, F.weights h v ≤ 2 := by
  have hn : (0:ℝ) < F.n := by exact_mod_cast F.hn
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_sum]
  simp_rw [F.average]
  rw [sum_comm]
  exact (sum_le_sum s).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

end Profile

end PeresOne.Lattice
end
end PartWindowData

section PartWindowChart

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

variable {m b l : ℕ} {a r B h : ℝ} {F : Profile B} {v : V m}

theorem depth_exists (hh : 0 < h) (hp : h ≤ a/12) :
    ∃ l : ℕ, a/6 ≤ h*l ∧ h*l ≤ a/4 := by
  let l := ⌊(a/4)/h⌋₊
  have ha : 0 < a := by linarith
  have hu : (l:ℝ) ≤ (a/4)/h := Nat.floor_le (by positivity)
  have hl : (a/4)/h < (l:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨l,by linarith only [hp,(div_lt_iff₀ hh).mp hl],
    by linarith only [(le_div_iff₀ hh).mp hu]⟩

namespace Profile

def watches (F : Profile B) (z : ℂ) : Prop := dist F.center z < F.tol

def sites (F : Profile B) (m : ℕ) (h : ℝ) : Finset (V m) :=
  univ.filter (fun v => dist F.center (site h v) < 2 * F.tol)

theorem at_site : v ∈ F.sites m h ↔ dist F.center (site h v) < 2 * F.tol := by
  simp [sites]

theorem Fits.reach (s : F.Fits b a r) {z : ℂ}
    (hv : dist z (site h v) < r) (hz : F.watches z) : v ∈ F.sites m h := by
  rw [at_site,two_mul]
  exact (dist_triangle F.center z (site h v)).trans_lt (add_lt_add hz (hv.trans_le s.near))

theorem Fits.clear (s : F.Fits b a r) (hh : 0 < h)
    (hb : (b:ℝ) ≤ h*m) (hl : h*l ≤ a/4) (hv : v ∈ F.sites m h) :
    Clearance v l :=
  clearance_of_dist hh ((add_le_add
    ((norm_center _ _).trans (add_le_add le_rfl (at_site.mp hv).le)) hl).trans
      (s.margin.trans hb))

def Fits.smoothing (s : F.Fits b a r) (hh : 0 < h) (ht : h ≤ 1) (hl : a/6 ≤ h*l)
    (hc : Clearance v l) (hv : v ∈ F.sites m h) (hm : F.Light m h) :
    (chart hc hh ht).Smoothing (F.weights h) F.n B where
  R := fun i => F.R i / h
  pos := fun i => div_pos (F.pos i) hh
  half := fun i => by rw [F.half]; ring
  fits := by
    intro i hi
    rw [←mul_div_assoc,div_le_iff₀ hh]
    linarith only [hl,s.extent i hi]
  w := fun i u => h^2 * F.f i (site h u)
  height := by
    intro i hi u
    refine (mul_le_mul_of_nonneg_left (F.height i hi (site h u)) (sq_nonneg h)).trans_eq ?_
    have hp := F.pos i
    field_simp
  mass := fun i hi => hm i (mem_range.mpr hi)
  range_bound := by
    intro i hi u he
    have hu := F.support i hi (site h u) (right_ne_zero_of_mul he)
    have hd := (layer_lower hh v u).trans (dist_triangle _ F.center _)
    rw [dist_comm (site h v)] at hd
    change (layer v u : ℝ) ≤ 2 * (F.R i / h)
    rw [←mul_div_assoc,le_div_iff₀ hh]
    linarith only [hd,at_site.mp hv,hu,s.offset i hi]
  average := F.average h

end Profile

end PeresOne.Lattice
end
end PartWindowChart

section PartWindowSetup

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

variable {J : Type} [Fintype J] {B C a r : ℝ} {b N : ℕ} (F : J → Profile B)

def windows (hB : 0 < B) (m : ℕ) (h : ℝ) : Windows J (V m) where
  sites := fun j => (F j).sites m h
  k := fun j => (F j).weights h
  a := fun _ => levelCutoff (7680*B) (2^25)
  r := fun j => 7680*B / (F j).n
  k_nonneg := fun j => (F j).weights_nn h
  a_pos := fun _ => levelCutoff_pos (by positivity) (by norm_num)
  r_pos := fun j => by have := (F j).hn; positivity

def tests (hB : 0 < B) (b n : ℕ) := windows F hB (size b n) (gap n)
def trigger (j : J) : ℂ → Prop := (F j).watches
def limitBound (b : ℕ) : ℝ := 4*((b:ℝ)+1)^2

structure Admissible (b N : ℕ) (a r C : ℝ) : Prop where
  positive : 0 < B
  start : 0 < N
  const : 0 ≤ C
  after : ∀ j, N ≤ (F j).n
  count : ∀ n ≥ N, ((univ.filter (fun j => (F j).n = n)).card : ℝ) ≤ C * ((2:ℝ)^25)^n
  fits : ∀ j, (F j).Fits b a r

variable {F}

theorem Admissible.schedule (s : Admissible F b N a r C) (n : ℕ) :
    (tests F s.positive b n).Schedule (fun j => (F j).n) N (7680*B) (2^25) C :=
  ⟨s.start,mul_pos (by norm_num) s.positive,by norm_num,s.const,s.after,s.count,
    fun _ => rfl,fun _ => rfl⟩

theorem Admissible.square (s : Admissible F b N a r C) (n : ℕ) (hp : gap n ≤ a/12)
    (hm : ∀ j, (F j).Light (size b n) (gap n)) :
    (graph (size b n) (gap n)).SquareTests (tests F s.positive b n)
      {S | LongChain (site (gap n)) (gap n) a S} (fun j => (F j).n) B := by
  intro S hs v hv j hj
  obtain ⟨l,hl,hu⟩ := depth_exists (gap_pos n) hp
  have hc := (s.fits j).clear (gap_pos n) (inner b n) hu (v := v) hj
  exact ⟨l,chart hc (gap_pos n) (gap_le n),
    chain_spans (gap_pos n) (gap_le n) hc hu hs hv,
    ⟨(s.fits j).smoothing (gap_pos n) (gap_le n) hl hc hj (hm j)⟩⟩

theorem Admissible.setup (s : Admissible F b N a r C) (hr : 0 < r) (ha : 0 < a) :
    ∀ᶠ n in atTop, (family b r a (tests F s.positive b) n).Setup
      (trigger F) N B C (limitBound b) := by
  have hm : ∀ᶠ n in atTop, ∀ j, (F j).Light (size b n) (gap n) :=
    Filter.eventually_all.mpr fun j => (s.fits j).light hr
  filter_upwards [hm,gap_limit.eventually_lt_const (show 0 < a/12 by positivity)] with n hn hp
  refine ⟨by unfold limitBound; positivity,
    barrier (gap_pos n) (gap_le n) (outer b n),total_source (gap_pos n) (outer b n),
    fun j => (hn j).mass,?_,?_,⟨_,s.square n hp.le hn,s.schedule n⟩⟩
  · change 1 ≤ Real.sqrt (4+(gap n)^4)
    exact Real.one_le_sqrt.mpr (by linarith only [show 0 ≤ (gap n)^4 by positivity])
  · exact fun v z j hv hz => (s.fits j).reach (v := v) (h := gap n) hv hz

theorem profiled_block (s : Admissible F b N a r C) {K : Set (Set ℂ)} {R p : ℝ}
    (h : Brownian.Evidence K a R p) (hr : 0 < r) (hra : r ≤ a/2) (hb : 1+R ≤ (b:ℝ))
    {μ : ProbabilityMeasure (Twin J)} {A : J → J → ℝ}
    (hμ : GaussianTwin μ (twinQuad A))
    (hm : Model.Consistent (family b r a (tests F s.positive b)) A) (k : ℕ) :
    (μ : Measure (Twin J)).real
      (MeshEvent K (trigger F) (Model.allowance B (limitBound b) k))ᶜ ≤
      (1 - Model.factor (limitBound b) (p/8))^k + 4*C*(1/2:ℝ)^N :=
  block (tests F s.positive b) h hr hra hb hμ hm s.const (s.setup hr h.1) k

end PeresOne.Lattice
end
end PartWindowSetup
end ArchiveWindowGrid

section ArchiveWindowSizes
section PartWindowKernel

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

variable {B D r : ℝ} {φ : ℂ → ℝ}

structure Kernel (φ : ℂ → ℝ) (B : ℝ) : Prop where
  positive : 0 < B
  cont : Continuous φ
  nn : ∀ z, 0 ≤ φ z
  height : ∀ z, φ z ≤ B
  mass : (∫ z, φ z) = 1
  support : ∀ z, φ z ≠ 0 → ‖z‖ ≤ 1

def scaled (φ : ℂ → ℝ) (x : ℂ) (r : ℝ) (z : ℂ) :=
  φ (r⁻¹ • (x-z)) / r^2

theorem Kernel.scaled_mass (h : Kernel φ B) (x : ℂ) (hr : 0 < r) :
    (∫ z, scaled φ x r z) = 1 := by
  unfold scaled
  rw [integral_div,integral_sub_left_eq_self (fun z => φ (r⁻¹ • z)) volume x,
    Measure.integral_comp_inv_smul_of_nonneg volume φ hr.le,Complex.finrank_real_complex,
    smul_eq_mul,h.mass,mul_one,div_self (by positivity)]

theorem Kernel.scaled_support (h : Kernel φ B) (x : ℂ) (hr : 0 < r)
    (z : ℂ) (hz : scaled φ x r z ≠ 0) : dist x z ≤ r := by
  have he : φ (r⁻¹ • (x-z)) ≠ 0 := by
    intro ht
    exact hz (by rw [scaled,ht,zero_div])
  have ht := h.support _ he
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_le_iff₀ hr,mul_one] at ht
  exact dist_eq_norm x z ▸ ht

theorem square_mass {f : ℂ → ℝ} (hD : 0 < D) (hn : ∀ z, 0 ≤ f z)
    (hm : (∫ z, f z) = 1) : area D f ≤ 1 := by
  let g := f ∘ inSquare D
  have he : (∫ z : ℝ × ℝ, g z) = 1 := by
    rw [←Complex.volume_preserving_equiv_real_prod.integral_comp' g]
    have hu (z : ℂ) : inSquare D (Complex.measurableEquivRealProd z) =
        z - ((D:ℂ) + (D:ℂ)*Complex.I) := by
      apply Complex.ext <;> simp [inSquare]
    simp only [g,Function.comp_apply,hu,integral_sub_right_eq_self,hm]
  have hi : Integrable g (volume.prod volume) := by
    by_contra ht
    have hu := integral_undef ht
    exact zero_ne_one (hu.symm.trans he)
  let A := Set.Ioc 0 (2*D)
  have hl := setIntegral_le_integral (s := A ×ˢ A) hi (Eventually.of_forall fun z => hn _)
  rw [setIntegral_prod g hi.integrableOn] at hl
  have hd : 0 ≤ 2*D := by positivity
  unfold area Quadrature.plane
  simp_rw [intervalIntegral.integral_of_le hd]
  exact hl.trans_eq he

theorem Kernel.area_le (h : Kernel φ B) (x : ℂ) (hr : 0 < r) (hD : 0 < D) :
    area D (scaled φ x r) ≤ 1 :=
  square_mass hD (fun _ => div_nonneg (h.nn _) (sq_nonneg _)) (h.scaled_mass x hr)

end Window

end PeresOne.Lattice
end
end PartWindowKernel

section PartWindowScale

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Window

variable {B a : ℝ} {φ : ℂ → ℝ} {n i : ℕ} {t : ℤ}

def shifts (n : ℕ) := Icc (-((n:ℤ)/4)) ((n:ℤ)/4)
def rad (n : ℕ) (t : ℤ) (i : ℕ) := (1/2:ℝ)^(((n:ℤ)-t).toNat+i)
def tol (n : ℕ) := 4 * (1/2:ℝ)^(12*n)

theorem shifts_size (hn : 0 < n) : (shifts n).card ≤ n := by
  rw [shifts,Int.card_Icc]
  omega

theorem rad_pos (n : ℕ) (t : ℤ) (i : ℕ) : 0 < rad n t i := by
  unfold rad; positivity

theorem tol_pos (n : ℕ) : 0 < tol n := by unfold tol; positivity

theorem rad_half (n : ℕ) (t : ℤ) (i : ℕ) : rad n t (i+1) = rad n t i / 2 := by
  rw [rad,rad,←add_assoc,pow_succ]
  ring

theorem rad_upper (ht : t ∈ shifts n) (i : ℕ) :
    rad n t i ≤ (1/2:ℝ)^(n/2) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem rad_lower (ht : t ∈ shifts n) (hi : i < n) :
    (1/2:ℝ)^(3*n) ≤ rad n t i := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem tol_le (ht : t ∈ shifts n) (hi : i < n) : 2*tol n ≤ rad n t i := by
  refine le_trans ?_ (rad_lower ht hi)
  have he : (1/2:ℝ)^(12*n) ≤ (1/2:ℝ)^(3*n+3) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_add] at he
  unfold tol
  linarith

theorem onset (ha : 0 < a) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ t ∈ shifts n, ∀ i, rad n t i ≤ a/12 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨u,hu⟩ := eventually_atTop.mp (ht.eventually_lt_const (show 0 < a/12 by positivity))
  exact ⟨2*u+1,by omega,fun n hn _ h i => (rad_upper h i).trans (hu (n/2) (by omega)).le⟩

def profile (h : Kernel φ B) (hn : 0 < n) (t : ℤ) (x : ℂ) : Profile B where
  n := n
  hn := hn
  center := x
  tol := tol n
  R := rad n t
  pos := rad_pos n t
  half := rad_half n t
  f := fun i => scaled φ x (rad n t i)
  cont := fun _ _ => (h.cont.comp (by fun_prop)).div_const _
  nn := fun _ _ _ => div_nonneg (h.nn _) (sq_nonneg _)
  height := fun _ _ _ => div_le_div_of_nonneg_right (h.height _) (sq_nonneg _)
  support := fun i _ => h.scaled_support x (rad_pos n t i)

theorem profile_fits (h : Kernel φ B) (hn : 0 < n) (ht : t ∈ shifts n)
    (hs : ∀ i, rad n t i ≤ a/12) {x : ℂ} {b : ℕ}
    (hx : ‖x‖ + a/3 ≤ (b:ℝ)) :
    (profile h hn t x).Fits b a (tol n) := by
  refine ⟨le_rfl,fun _ hi => tol_le ht hi,fun i _ => hs i,?_,
    fun i _ => h.area_le x (rad_pos n t i) (by positivity)⟩
  change ‖x‖ + 2*tol n + a/4 ≤ (b:ℝ)
  linarith only [tol_le ht hn,hs 0,hx]

end Window

end PeresOne.Lattice
end
end PartWindowScale
end ArchiveWindowSizes

section ArchiveSpectrum
section PartSineModes

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Sine
open Real

variable {D h : ℝ} {k l : ℤ}

def freq (D : ℝ) (k : ℤ) := (k:ℝ)*π/(2*D)
def tone (D : ℝ) (k : ℤ) (x : ℝ) := sin (freq D k * (x+D))
def basis (D : ℝ) (k l : ℤ) (z : ℂ) := tone D k z.re * tone D l z.im
def value (D : ℝ) (k l : ℤ) := freq D k ^ 2 + freq D l ^ 2
def ratePart (w h : ℝ) := w^2 * sinc (w*h/2)^2
def symbol (D : ℝ) (k l : ℤ) (h : ℝ) :=
  h^2 + ratePart (freq D k) h + ratePart (freq D l) h

theorem basis_cont (D : ℝ) (k l : ℤ) : Continuous (basis D k l) := by
  unfold basis tone
  fun_prop

theorem basis_abs (D : ℝ) (k l : ℤ) (z : ℂ) : |basis D k l z| ≤ 1 := by
  rw [basis,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (abs_sin_le_one _)

theorem tone_edge (hD : 0 < D) (k : ℤ) {x : ℝ} (hx : |x| = D) : tone D k x = 0 := by
  rcases le_total 0 x with hp | hp
  · rw [abs_of_nonneg hp] at hx
    rw [tone,hx,show freq D k * (D+D) = k*π by unfold freq; field_simp; ring,
      sin_int_mul_pi]
  · rw [abs_of_nonpos hp] at hx
    simp [tone,show x = -D by linarith]

theorem basis_edge (hD : 0 < D) (k l : ℤ) {z : ℂ} (hz : |z.re| = D ∨ |z.im| = D) :
    basis D k l z = 0 := by
  rcases hz with h | h
  · rw [basis,tone_edge hD _ h,zero_mul]
  · rw [basis,tone_edge hD _ h,mul_zero]

theorem tone_sum (D : ℝ) (k : ℤ) (x h : ℝ) :
    tone D k (x+h) + tone D k (x-h) = 2 * cos (freq D k*h) * tone D k x := by
  unfold tone
  rw [show freq D k * (x+h+D) = freq D k * (x+D) + freq D k*h by ring,
    show freq D k * (x-h+D) = freq D k * (x+D) - freq D k*h by ring,sin_add,sin_sub]
  ring

theorem ratePart_eq (w h : ℝ) : h^2 * ratePart w h = 2 - 2*cos (w*h) := by
  let t := w*h/2
  have ht : t*sinc t = sin t := by
    by_cases h0 : t = 0
    · simp [h0]
    · rw [sinc_of_ne_zero h0,mul_div_cancel₀ _ h0]
  have hc : cos (w*h) = cos t^2 - sin t^2 := by
    conv_lhs => rw [show w*h = 2*t by unfold t; ring]
    exact cos_two_mul' t
  rw [show h^2 * ratePart w h = 4*(t*sinc t)^2 by unfold ratePart t; ring,ht,hc]
  linarith only [sin_sq_add_cos_sq t]

theorem symbol_eq (D : ℝ) (k l : ℤ) (h : ℝ) :
    h^2 * symbol D k l h = 4+h^4 - 2*cos (freq D k*h) - 2*cos (freq D l*h) := by
  rw [symbol,mul_add,mul_add,ratePart_eq,ratePart_eq]
  ring

theorem value_pos (hD : 0 < D) (hk : k ≠ 0) : 0 < value D k l := by
  have ht : freq D k ≠ 0 := by unfold freq; positivity
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) (sq_nonneg _)

theorem symbol_pos (hh : 0 < h) (D : ℝ) (k l : ℤ) : 0 < symbol D k l h := by
  unfold symbol ratePart
  positivity

theorem symbol_limit (D : ℝ) (k l : ℤ) :
    Tendsto (fun n => symbol D k l (gap n)) atTop (𝓝 (value D k l)) := by
  have hc : Continuous (symbol D k l) := by unfold symbol ratePart; fun_prop
  have he : symbol D k l 0 = value D k l := by simp [symbol,ratePart,value]
  rw [←he]
  exact (hc.tendsto 0).comp gap_limit

end Sine

end PeresOne.Lattice
end
end PartSineModes

section PartSineGrid

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Sine
open Real

variable {D h : ℝ} {m : ℕ}

theorem coord_border (hh : 0 < h) (hd : h*((m:ℝ)+1) = D) {u : ℤ}
    (hu : |u| = (m:ℤ)+1) : |h * (u:ℝ)| = D := by
  rw [abs_mul,abs_of_pos hh,←Int.cast_abs,hu,Int.cast_add,Int.cast_natCast,Int.cast_one,hd]

theorem basis_pad (hh : 0 < h) (hd : h*((m:ℝ)+1) = D) (k l : ℤ) {p : Coord}
    (hp : p ∈ box (m+1)) :
    pad (m := m) (fun v => basis D k l (site h v)) p = basis D k l (coord h p) := by
  unfold pad
  split
  · rfl
  · next he =>
    have hD : 0 < D := hd ▸ (show 0 < h*((m:ℝ)+1) by positivity)
    symm
    apply basis_edge hD
    rw [coord_re,coord_im]
    rw [mem_box] at he hp
    have hu : |p.1| = (m:ℤ)+1 ∨ |p.2| = (m:ℤ)+1 := by
      simp only [abs_eq_max_neg]
      omega
    exact hu.imp (coord_border hh hd) (coord_border hh hd)

theorem basis_sum (D h : ℝ) (k l : ℤ) (p : Coord) :
    basis D k l (coord h (east p)) + basis D k l (coord h (north p)) +
      (basis D k l (coord h (west p)) + basis D k l (coord h (south p))) =
    (2*cos (freq D k*h) + 2*cos (freq D l*h)) * basis D k l (coord h p) := by
  simp only [basis,coord_re,coord_im,east,north,west,south,Int.cast_add,Int.cast_sub,
    Int.cast_one,mul_add,mul_sub,mul_one]
  linear_combination
    tone D l (h*p.2) * tone_sum D k (h*p.1) h + tone D k (h*p.1) * tone_sum D l (h*p.2) h

theorem basis_operator (hh : 0 < h) (hd : h*((m:ℝ)+1) = D) (k l : ℤ) (x : V m) :
    (4+h^4) * (graph m h).operator (fun v => basis D k l (site h v)) x =
      h^2 * symbol D k l h * basis D k l (site h x) := by
  have hx := mem_box.mp x.property
  have he : (4+h^4) * rate h = 1 := mul_inv_cancel₀ (by positivity)
  rw [operator,step,basis_pad hh hd k l (p := east x.val) (by rw [mem_box]; unfold east; dsimp; omega),
    basis_pad hh hd k l (p := north x.val) (by rw [mem_box]; unfold north; dsimp; omega),
    basis_pad hh hd k l (p := west x.val) (by rw [mem_box]; unfold west; dsimp; omega),
    basis_pad hh hd k l (p := south x.val) (by rw [mem_box]; unfold south; dsimp; omega),
    basis_sum,mul_sub,←mul_assoc (4+h^4) (rate h),he,one_mul,symbol_eq,site]
  ring

end Sine

end PeresOne.Lattice
end
end PartSineGrid

section PartSinePair

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Sine
open Real

variable {D h B a r : ℝ} {m b : ℕ} (F : Profile B)

def row (m : ℕ) (h : ℝ) : (ℂ → ℝ) →ₗ[ℝ] ℝ where
  toFun g := pair ((graph m h).mean (F.weights h) univ)
    (fun x => h^2 * g (site h x)) / (4+h^4)
  map_add' x y := by simp [pair,mul_add,sum_add_distrib,add_div]
  map_smul' t x := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,pair,←mul_div_assoc,mul_sum]
    apply congrArg (fun z : ℝ => z / (4+h^4))
    exact sum_congr rfl fun _ _ => by ring

def probe (b n : ℕ) := row F (size b n) (gap n)

theorem row_basis (hh : 0 < h) (hd : h*((m:ℝ)+1) = D) (k l : ℤ) :
    row F m h (basis D k l) =
      (h^2 * ∑ x : V m, F.mean (site h x) * basis D k l (site h x)) / symbol D k l h := by
  let u := fun x : V m => basis D k l (site h x)
  let v := fun x : V m => h^2 * u x
  let G := graph m h
  have he : (4+h^4) • G.operator u = symbol D k l h • v := by
    ext x
    simp only [Pi.smul_apply,smul_eq_mul,G,u,v]
    rw [basis_operator hh hd]
    ring
  have hu : pair u (F.weights h) =
      h^2 * ∑ x : V m, F.mean (site h x) * basis D k l (site h x) := by
    rw [pair,mul_sum]
    exact sum_congr rfl fun x _ => by unfold u Profile.weights; ring
  have ht := congrArg (pair (G.mean (F.weights h) univ)) he
  rw [scaled_pair,scaled_pair,G.green_test (safe m hh) (F.weights_nn h),hu] at ht
  change pair (G.mean (F.weights h) univ) v / (4+h^4) = _
  rw [div_eq_div_iff (by positivity) (symbol_pos hh D k l).ne']
  linarith only [ht]

theorem probe_basis (b : ℕ) (k l : ℤ) :
    Tendsto (fun n => probe F b n (basis ((b:ℝ)+1) k l)) atTop
      (𝓝 (area ((b:ℝ)+1) (fun z => F.mean z * basis ((b:ℝ)+1) k l z) /
        value ((b:ℝ)+1) k l)) := by
  by_cases hk : k = 0
  · have hz : basis ((b:ℝ)+1) k l = 0 := by ext; simp [basis,tone,freq,hk]
    simp [hz,area,Quadrature.plane]
  have hv : Vanishes ((b:ℝ)+1) (fun z => F.mean z * basis ((b:ℝ)+1) k l z) := by
    intro z h
    dsimp only
    rw [basis_edge (by positivity : 0 < (b:ℝ)+1) k l (z := z) (by
      rcases h with e|e
      · exact Or.inl (by rw [e,abs_neg,abs_of_pos (by positivity)])
      · exact Or.inr (by rw [e,abs_neg,abs_of_pos (by positivity)])),mul_zero]
  simp_rw [probe,fun n => row_basis F (gap_pos n) (outer b n) k l]
  exact (mesh_area b _ (F.mean_cont.mul (basis_cont _ k l)) hv).div
    (symbol_limit _ k l) (value_pos (by positivity) hk).ne'

theorem matrix_probe {J : Type} [Fintype J] (F : J → Profile B) (hB : 0 < B)
    (b n : ℕ) (r a : ℝ) (i j : J) :
    (family b r a (tests F hB b) n).matrix i j = probe (F i) b n (F j).mean := by
  change _ / (√(4+(gap n)^4))^2 = _
  rw [Real.sq_sqrt (by positivity)]
  rfl

end Sine

end PeresOne.Lattice
end
end PartSinePair
end ArchiveSpectrum

section ArchiveDirichlet
section PartSineBox

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Sine
open Real

variable {D : ℝ}

def solid (D : ℝ) : Set ℂ := {z | |z.re| ≤ D ∧ |z.im| ≤ D}

theorem solid_compact (D : ℝ) : IsCompact (solid D) := by
  refine (isCompact_closedBall (0:ℂ) (2*D)).of_isClosed_subset ?_ ?_
  · exact (isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)
  · intro z hz
    rw [Metric.mem_closedBall,dist_zero_right,two_mul]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hz.1 hz.2)

def modes (D : ℝ) : Submodule ℝ (ℂ → ℝ) :=
  Submodule.span ℝ (Set.range fun p : ℤ × ℤ => basis D p.1 p.2)

theorem mem_modes (D : ℝ) (k l : ℤ) : basis D k l ∈ modes D :=
  Submodule.subset_span ⟨(k,l),rfl⟩

def angle (D x : ℝ) := freq D 1 * (x+D)

theorem angle_order (hD : 0 < D) : StrictMono (angle D) := by
  intro x y he
  exact mul_lt_mul_of_pos_left (add_lt_add_left he D) (by unfold freq; norm_num; positivity)

theorem angle_left (D : ℝ) : angle D (-D) = 0 := by simp [angle]

theorem angle_right (hD : 0 < D) : angle D D = π := by
  unfold angle freq
  push_cast
  field_simp
  ring

theorem angle_range (hD : 0 < D) {x : ℝ} (h : |x| ≤ D) : angle D x ∈ Set.Icc 0 π := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  exact ⟨(angle_left D).symm.trans_le ((angle_order hD).monotone hl),
    ((angle_order hD).monotone hu).trans_eq (angle_right hD)⟩

theorem tone_strict (hD : 0 < D) {x : ℝ} (h : |x| < D) : 0 < tone D 1 x := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  exact sin_pos_of_pos_of_lt_pi ((angle_left D).symm.trans_lt (angle_order hD hl))
    ((angle_order hD hu).trans_eq (angle_right hD))

def cx (D : ℝ) (z : ℂ) := cos (angle D z.re)
def cy (D : ℝ) (z : ℂ) := cos (angle D z.im)

theorem cos_shift (D : ℝ) (k : ℤ) (x : ℝ) :
    cos (angle D x) * tone D k x = (1/2:ℝ) * (tone D (k-1) x + tone D (k+1) x) := by
  have hm : freq D (k-1) * (x+D) = freq D k * (x+D) - angle D x := by
    unfold angle freq; push_cast; ring
  have hp : freq D (k+1) * (x+D) = freq D k * (x+D) + angle D x := by
    unfold angle freq; push_cast; ring
  unfold tone
  rw [hm,hp,←two_mul_sin_mul_cos]
  ring

theorem cx_basis (D : ℝ) (k l : ℤ) : cx D * basis D k l ∈ modes D := by
  rw [show cx D * basis D k l = (1/2:ℝ) • (basis D (k-1) l + basis D (k+1) l) by
    ext z; simp only [Pi.mul_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,cx,basis,
      ←mul_assoc (cos _) (tone _ _ _) (tone _ _ _), cos_shift]; ring]
  exact (modes D).smul_mem _ ((modes D).add_mem (mem_modes _ _ _) (mem_modes _ _ _))

theorem cy_basis (D : ℝ) (k l : ℤ) : cy D * basis D k l ∈ modes D := by
  rw [show cy D * basis D k l = (1/2:ℝ) • (basis D k (l-1) + basis D k (l+1)) by
    ext z; simp only [Pi.mul_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,cy,basis]
    rw [mul_left_comm, cos_shift]; ring]
  exact (modes D).smul_mem _ ((modes D).add_mem (mem_modes _ _ _) (mem_modes _ _ _))

theorem multiplier {u : ℂ → ℝ} (h : ∀ k l, u * basis D k l ∈ modes D) :
    ∀ f ∈ modes D, u * f ∈ modes D := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨⟨k,l⟩,rfl⟩; exact h k l
  | zero => rw [mul_zero]; exact (modes D).zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact (modes D).add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact (modes D).smul_mem a hx

end Sine

end PeresOne.Lattice
end
end PartSineBox

section PartSineAlgebra

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Sine
open Real

variable {D : ℝ}

def multipliers (D : ℝ) : Subalgebra ℝ C(↥(solid D),ℝ) := by
  refine { carrier := {g | ∃ u : ℂ → ℝ, (∀ z : solid D, g z = u z) ∧
    ∀ f ∈ modes D, u * f ∈ modes D}, add_mem' := ?sumClosed, mul_mem' := ?productClosed, algebraMap_mem' := ?unitClosed }
  case sumClosed =>
    rintro g g' ⟨u,hu,he⟩ ⟨v,hv,hf⟩
    refine ⟨u+v,fun z => by simp [hu,hv],fun f h => ?_⟩
    rw [add_mul]
    exact (modes D).add_mem (he f h) (hf f h)
  case productClosed =>
    rintro g g' ⟨u,hu,he⟩ ⟨v,hv,hf⟩
    refine ⟨u*v,fun z => by simp [hu,hv],fun f h => ?_⟩
    rw [mul_assoc]
    exact he _ (hf f h)
  case unitClosed =>
    intro t
    refine ⟨fun _ => t,fun _ => rfl,fun f h => ?_⟩
    exact (modes D).smul_mem t h

def projX (D : ℝ) : C(↥(solid D),ℝ) :=
  ⟨fun x => cx D x.val,by unfold cx angle; fun_prop⟩
def projY (D : ℝ) : C(↥(solid D),ℝ) :=
  ⟨fun x => cy D x.val,by unfold cy angle; fun_prop⟩

theorem cos_inj (hD : 0 < D) {x y : ℝ} (hx : |x| ≤ D) (hy : |y| ≤ D)
    (he : cos (angle D x) = cos (angle D y)) : x = y :=
  (angle_order hD).injective
    (strictAntiOn_cos.injOn (angle_range hD hx) (angle_range hD hy) he)

theorem separates (hD : 0 < D) : (multipliers D).SeparatesPoints := by
  intro x y he
  by_cases hx : projX D x = projX D y
  · refine ⟨projY D,⟨projY D,⟨cy D,fun _ => rfl,multiplier (cy_basis D)⟩,rfl⟩,?_⟩
    intro hy
    exact he (Subtype.ext (Complex.ext (cos_inj hD x.property.1 y.property.1 hx)
      (cos_inj hD x.property.2 y.property.2 hy)))
  · exact ⟨projX D,⟨projX D,⟨cx D,fun _ => rfl,multiplier (cx_basis D)⟩,rfl⟩,hx⟩

end Sine

end PeresOne.Lattice
end
end PartSineAlgebra

section PartSineDensity

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Sine
open Real

variable {D d a r B : ℝ} {b : ℕ} {F : Profile B} {f : ℂ → ℝ}

theorem first_ne (hD : 0 < D) {z : ℂ} (hz : ‖z‖ < D) : basis D 1 1 z ≠ 0 :=
  mul_ne_zero (tone_strict hD ((Complex.abs_re_le_norm z).trans_lt hz)).ne'
    (tone_strict hD ((Complex.abs_im_le_norm z).trans_lt hz)).ne'

theorem desingularize (hD : 0 < D) (hd : d < D) (hf : Continuous f)
    (hz : ∀ z, d < ‖z‖ → f z = 0) : Continuous (f / basis D 1 1) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases he : ‖z‖ < D
  · exact hf.continuousAt.div (basis_cont D 1 1).continuousAt (first_ne hD he)
  · apply (continuousAt_const (y := (0:ℝ))).congr
    have hu := hd.trans_le (le_of_not_gt he)
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hu] with y hy
    simp [hz y hy]

theorem approximate (hD : 0 < D) (hd : d < D) (hf : Continuous f)
    (hz : ∀ z, d < ‖z‖ → f z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ modes D, ∀ z ∈ solid D, |f z - g z| ≤ ε := by
  let : CompactSpace (solid D) := isCompact_iff_compactSpace.mp (solid_compact D)
  let q := f / basis D 1 1
  have hc : Continuous q := desingularize hD hd hf hz
  obtain ⟨g,hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints (multipliers D)
      (separates hD) (fun z => q z.val) (hc.comp continuous_subtype_val) ε hε
  obtain ⟨u,hu,hm⟩ := g.property
  refine ⟨u * basis D 1 1,hm _ (mem_modes D 1 1),?_⟩
  intro z h
  have he : q z * basis D 1 1 z = f z := by
    by_cases hlt : ‖z‖ < D
    · exact div_mul_cancel₀ _ (first_ne hD hlt)
    · simp [q,hz z (hd.trans_le (le_of_not_gt hlt))]
  have hl := hg ⟨z,h⟩
  rw [hu,Real.norm_eq_abs,abs_sub_comm] at hl
  rw [Pi.mul_apply,←he,←sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (basis_abs D 1 1 z)).trans hl.le

theorem mean_outside (s : F.Fits b a r) (hr : 0 < r) (z : ℂ) (hz : (b:ℝ) < ‖z‖) :
    F.mean z = 0 := by
  have he : ∀ i ∈ range F.n, F.f i z = 0 := by
    intro i hi
    have hi' := mem_range.mp hi
    by_contra ht
    have hl := (norm_center F.center z).trans (add_le_add le_rfl (F.support i hi' z ht))
    linarith only [s.extent i hi',s.margin,s.near,hr,hz,hl,F.pos i]
  rw [Profile.mean,sum_eq_zero he,zero_div]

theorem mean_approx (s : F.Fits b a r) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ modes ((b:ℝ)+1), ∀ z ∈ solid ((b:ℝ)+1), |F.mean z - g z| ≤ ε :=
  approximate (by positivity) (by linarith : (b:ℝ) < b+1) F.mean_cont (mean_outside s hr) hε

end Sine

end PeresOne.Lattice
end
end PartSineDensity

section PartSineBound

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Sine
open Real

variable {D h B a r ε : ℝ} {m b : ℕ} {F : Profile B}

theorem site_solid (hh : 0 < h) (hd : h*((m:ℝ)+1) = D) (v : V m) :
    site h v ∈ solid D := by
  obtain ⟨hl,hu⟩ := (coord_in hh v.val).mpr v.property
  have he : h*m ≤ D := by linarith
  exact ⟨hl.trans he,hu.trans he⟩

theorem signed_pair {X : Type} [Fintype X] {u y f : X → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hy : ∀ i, 0 ≤ y i) (hf : ∀ i, |f i| ≤ ε) :
    |pair u (fun i => y i * f i)| ≤ ε * pair u y := by
  rw [pair,pair,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [abs_mul,abs_of_nonneg (hu v),abs_mul,abs_of_nonneg (hy v)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf v) (hy v)) (hu v)).trans_eq
    (by ring)

theorem signed_green {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (G : Network I X) {k y f : X → ℝ} {θ H s : ℝ} (hs : G.Safe θ)
    (hb : G.Barrier y H) (hH : 0 ≤ H) (hn : ∀ i, 0 ≤ k i) (hp : ∀ i, 0 ≤ y i)
    (hm : ∑ i, k i ≤ 2) (ht : 1 ≤ s) (hε : 0 ≤ ε) (hf : ∀ v, |f v| ≤ ε) :
    |pair (G.mean k univ) (fun x => y x * f x) / s| ≤ ε * (2*H) := by
  have hu : pair (G.mean k univ) y ≤ 2*H := by
    rw [G.reciprocity hs hn hp]
    simpa using G.shift_bound y hs hp hb hH hn hm 1
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le ht)]
  exact (div_le_self (abs_nonneg _) ht).trans ((signed_pair (G.mean_nonneg hs hn univ) hp hf).trans
    (mul_le_mul_of_nonneg_left hu hε))

theorem row_bound (hh : 0 < h) (ht : h ≤ 1) (hd : h*((m:ℝ)+1) = D)
    (hs : F.Light m h) {f : ℂ → ℝ} (hε : 0 ≤ ε) (hf : ∀ z ∈ solid D, |f z| ≤ ε) :
    |row F m h f| ≤ ε * (2*(4*D^2)) := by
  exact signed_green (k := F.weights h) (graph m h) (safe m hh) (barrier hh ht hd) (by positivity)
    (F.weights_nn h) (fun _ => sq_nonneg h) hs.mass (f := fun v => f (site h v))
    (by linarith only [show 0 ≤ h^4 by positivity] : 1 ≤ 4+h^4) hε
    (fun v => hf _ (site_solid hh hd v))

theorem probe_bound (s : F.Fits b a r) (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ {ε : ℝ}, 0 ≤ ε → ∀ f : ℂ → ℝ,
      (∀ z ∈ solid ((b:ℝ)+1), |f z| ≤ ε) →
      |probe F b n f| ≤ ε * (2*limitBound b) :=
  (s.light hr).mono fun n hn _ hε _ hf =>
    row_bound (gap_pos n) (gap_le n) (outer b n) hn hε hf

theorem probe_sub (s : F.Fits b a r) (hr : 0 < r) {f g : ℂ → ℝ}
    (hε : 0 ≤ ε) (he : ∀ z ∈ solid ((b:ℝ)+1), |f z - g z| ≤ ε) :
    ∀ᶠ n in atTop, |probe F b n f - probe F b n g| ≤ ε * (2*limitBound b) := by
  filter_upwards [probe_bound s hr] with n hn
  rw [←map_sub]
  exact hn hε _ he

end Sine

end PeresOne.Lattice
end
end PartSineBound

section PartSineCoeff

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Sine
open Real

def coefficient (D : ℝ) (f : ℂ → ℝ) (k l : ℤ) :=
  area D (fun z => f z * basis D k l z) / value D k l

def polynomials (D : ℝ) (f : ℂ → ℝ) : Submodule ℝ ((ℂ → ℝ) × ℝ) :=
  Submodule.span ℝ (Set.range fun p : ℤ × ℤ =>
    (basis D p.1 p.2,coefficient D f p.1 p.2))

def Green (D : ℝ) (f g : ℂ → ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p ∈ polynomials D f,
    (∀ z ∈ solid D, |g z - p.1 z| ≤ ε) ∧ |x - p.2| ≤ ε

variable {B a r D : ℝ} {F : Profile B} {b : ℕ}

theorem lift_mode {g : ℂ → ℝ} (h : g ∈ modes D) (f : ℂ → ℝ) :
    ∃ x : ℝ, (g,x) ∈ polynomials D f := by
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨k,l⟩,rfl⟩ := hu
    exact ⟨coefficient D f k l,Submodule.subset_span ⟨(k,l),rfl⟩⟩
  | zero => exact ⟨0,(polynomials D f).zero_mem⟩
  | add u v _ _ hu hv =>
    obtain ⟨x,hx⟩ := hu
    obtain ⟨y,hy⟩ := hv
    exact ⟨x+y,(polynomials D f).add_mem hx hy⟩
  | smul t u _ hu =>
    obtain ⟨x,hx⟩ := hu
    exact ⟨t*x,(polynomials D f).smul_mem t hx⟩

theorem poly_limit {p : (ℂ → ℝ) × ℝ} (h : p ∈ polynomials ((b:ℝ)+1) F.mean) :
    Tendsto (fun n => probe F b n p.1) atTop (𝓝 p.2) := by
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨k,l⟩,rfl⟩ := hu
    exact probe_basis F b k l
  | zero => simp
  | add u v _ _ hu hv =>
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    exact hu.add hv
  | smul t u _ hu =>
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul]
    exact hu.const_mul t

theorem poly_error (s : F.Fits b a r) (hr : 0 < r)
    {p : (ℂ → ℝ) × ℝ} (h : p ∈ polynomials ((b:ℝ)+1) F.mean)
    {g : ℂ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (he : ∀ z ∈ solid ((b:ℝ)+1), |g z - p.1 z| ≤ δ) :
    ∀ᶠ n in atTop, |probe F b n g - p.2| ≤ δ * (2*limitBound b + 1) := by
  filter_upwards [probe_sub s hr hδ.le he,(Metric.tendsto_nhds.mp (poly_limit h)) δ hδ]
    with n hn hm
  rw [Real.dist_eq] at hm
  exact (abs_sub_le _ (probe F b n p.1) _).trans
    ((add_le_add hn hm.le).trans_eq (by ring))

end Sine

end PeresOne.Lattice
end
end PartSineCoeff

section PartSineLimit

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Sine
open Real

variable {B a r B' : ℝ} {F : Profile B} {U : Profile B'} {b : ℕ}

theorem tolerance (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε/4 ∧ δ * (2*limitBound b + 1) = ε/4 := by
  have hh : 0 ≤ limitBound b := by unfold limitBound; positivity
  have hp : 0 < 2*limitBound b + 1 := by positivity
  exact ⟨(ε/4)/(2*limitBound b + 1),by positivity,div_le_self (by positivity) (by linarith),
    div_mul_cancel₀ _ hp.ne'⟩

theorem poly_close (s : F.Fits b a r) (t : U.Fits b a r) (hr : 0 < r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ polynomials ((b:ℝ)+1) F.mean,
      (∀ z ∈ solid ((b:ℝ)+1), |U.mean z - p.1 z| ≤ ε) ∧
      ∀ᶠ n in atTop, |probe F b n U.mean - p.2| ≤ ε/4 := by
  obtain ⟨δ,hδ,hl,heq⟩ := tolerance b hε
  obtain ⟨g,hg,hgu⟩ := mean_approx t hr hδ
  obtain ⟨x,hx⟩ := lift_mode hg F.mean
  refine ⟨(g,x),hx,fun z hz => (hgu z hz).trans (by linarith),?_⟩
  rw [←heq]
  exact poly_error s hr hx hδ hgu

theorem probe_cauchy (s : F.Fits b a r) (t : U.Fits b a r) (hr : 0 < r) :
    CauchySeq (fun n => probe F b n U.mean) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨p,_,_,hp⟩ := poly_close s t hr hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 hp
  refine ⟨N,?_⟩
  intro m hm n hn
  rw [Real.dist_eq]
  exact (abs_sub_le _ p.2 _).trans_lt ((add_le_add (hN m hm)
    ((abs_sub_comm _ _).trans_le (hN n hn))).trans_lt (by linarith))

theorem green_of_limit (s : F.Fits b a r) (t : U.Fits b a r) (hr : 0 < r)
    {x : ℝ} (h : Tendsto (fun n => probe F b n U.mean) atTop (𝓝 x)) :
    Green ((b:ℝ)+1) F.mean U.mean x := by
  intro ε hε
  obtain ⟨p,hp,he,hu⟩ := poly_close s t hr hε
  exact ⟨p,hp,he,(le_of_tendsto (h.sub_const p.2).abs hu).trans (by linarith)⟩

theorem Green.limit (s : F.Fits b a r) (hr : 0 < r) {g : ℂ → ℝ} {x : ℝ}
    (h : Green ((b:ℝ)+1) F.mean g x) :
    Tendsto (fun n => probe F b n g) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hl,heq⟩ := tolerance b hε
  obtain ⟨p,hp,he,hu⟩ := h δ hδ
  filter_upwards [poly_error s hr hp hδ he] with n hn
  rw [Real.dist_eq]
  exact (abs_sub_le _ p.2 _).trans_lt ((add_le_add hn
    ((abs_sub_comm _ _).trans_le hu)).trans_lt (by linarith only [heq,hl,hε]))

theorem green_unique (s : F.Fits b a r) (t : U.Fits b a r) (hr : 0 < r) :
    ∃! x : ℝ, Green ((b:ℝ)+1) F.mean U.mean x := by
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (probe_cauchy s t hr)
  exact ⟨x,green_of_limit s t hr hx,fun y hy => tendsto_nhds_unique (hy.limit s hr) hx⟩

open scoped Classical in
def green (D : ℝ) (f g : ℂ → ℝ) := sSup {x | Green D f g x}

theorem green_spec (s : F.Fits b a r) (t : U.Fits b a r) (hr : 0 < r) :
    Green ((b:ℝ)+1) F.mean U.mean (green ((b:ℝ)+1) F.mean U.mean) := by
  obtain ⟨x,hx,he⟩ := green_unique s t hr
  have hu : {y | Green ((b:ℝ)+1) F.mean U.mean y} = {x} := by
    ext y
    exact ⟨he y, fun h => (show y=x from h) ▸ hx⟩
  rw [green,hu,csSup_singleton]
  exact hx

theorem probe_limit (s : F.Fits b a r) (t : U.Fits b a r) (hr : 0 < r) :
    Tendsto (fun n => probe F b n U.mean) atTop
      (𝓝 (green ((b:ℝ)+1) F.mean U.mean)) :=
  (green_spec s t hr).limit s hr

end Sine

end PeresOne.Lattice
end
end PartSineLimit
end ArchiveDirichlet

section ArchiveFiniteField
section PartLimitGaussian

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal
namespace PeresOne.Network
variable {J : Type} [Fintype J] {μ : ProbabilityMeasure (Twin J)}
    {μs : ℕ → ProbabilityMeasure (Twin J)} {v : Twin J → ℝ} {vs : ℕ → Twin J → ℝ}

theorem GaussianTwin.ext {ν : ProbabilityMeasure (Twin J)}
    (h : GaussianTwin μ v) (g : GaussianTwin ν v) : μ = ν := by
  have he : μ.map pack = ν.map pack := by
    apply Subtype.ext
    change (μ.map pack : Measure (Packed J)) = (ν.map pack : Measure (Packed J))
    apply Measure.ext_of_charFun
    exact funext fun w => (h.char w).trans (g.char w).symm
  rw [←unpack_measure μ,←unpack_measure ν,he]

theorem GaussianTwin.closed (hs : ∀ n, GaussianTwin (μs n) (vs n))
    (hv : ∀ w, Tendsto (fun n => vs n w) atTop (𝓝 (v w)))
    (ht : Tendsto μs atTop (𝓝 μ)) : GaussianTwin μ v := by
  intro w
  have hp := le_of_tendsto_of_tendsto' tendsto_const_nhds (hv w) (fun n => (hs n w).choose)
  let u : ℝ≥0 := ⟨v w,hp⟩
  have := instIsProbabilityMeasureGaussianReal 0 u
  refine ⟨hp,?_⟩
  change _ = gaussianReal 0 u
  apply Measure.ext_of_charFun
  have hu := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht
    (projection_continuous w)
  ext t : 1
  have hl := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hu t
  simp only [ProbabilityMeasure.toMeasure_map] at hl
  have he (n : ℕ) : charFun ((μs n : Measure (Twin J)).map (projection w)) t =
      Complex.exp ((t:ℂ) * (↑(0:ℝ)) * Complex.I - (vs n w:ℂ) * (t:ℂ)^2 / 2) := by
    obtain ⟨hn,en⟩ := hs n w
    rw [en]
    exact charFun_gaussianReal (μ := 0) (v := (⟨vs n w,hn⟩ : ℝ≥0)) t
  simp_rw [he] at hl
  rw [charFun_gaussianReal]
  exact tendsto_nhds_unique hl
    (tendsto_const_nhds.sub (((hv w).ofReal.mul_const ((t:ℂ)^2)).div_const (2:ℂ))).cexp

theorem GaussianTwin.exists_limit (hs : ∀ n, GaussianTwin (μs n) (vs n))
    (hv : ∀ w, Tendsto (fun n => vs n w) atTop (𝓝 (v w))) (hc : Continuous v) :
    ∃! μ, GaussianTwin μ v := by
  let seq := fun n => (μs n).map pack
  let f := fun t : Packed J => Complex.exp (-(v (unpack t) : ℂ) / 2)
  have hf : Continuous f := by
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (hc.comp unpack_continuous)).neg.div_const (2:ℂ))
  have he (t : Packed J) :
      Tendsto (fun n => charFun (seq n : Measure (Packed J)) t) atTop (𝓝 (f t)) := by
    simp_rw [seq,fun n => (hs n).char t]
    exact ((hv (unpack t)).ofReal.neg.div_const (2:ℂ)).cexp
  have ht := isTightMeasureSet_of_tendsto_charFun
    (μ := fun n => (seq n : Measure (Packed J))) hf.continuousAt he
  have hk : IsCompact (closure (Set.range seq)) :=
    isCompact_closure_of_isTightMeasureSet (by simp; exact ht)
  obtain ⟨ν,_,φ,hφ,hν⟩ := hk.tendsto_subseq (x := seq)
    (fun n => subset_closure (Set.mem_range_self n))
  have hu := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν unpack_continuous
  simp only [Function.comp_apply,seq,unpack_measure] at hu
  have hg : GaussianTwin (ν.map unpack) v :=
    GaussianTwin.closed (μs := μs ∘ φ) (vs := vs ∘ φ) (fun n => hs (φ n))
      (fun w => (hv w).comp hφ.tendsto_atTop) hu
  exact ⟨_,hg,fun _ h => GaussianTwin.ext h hg⟩

theorem Model.exists_gaussian {X : Type} {Ms : ℕ → Model J X} {A : J → J → ℝ}
    (hc : ∀ i j, Tendsto (fun n => (Ms n).matrix i j) atTop (𝓝 (A i j))) :
    ∃! μ, GaussianTwin μ (twinQuad A) :=
  GaussianTwin.exists_limit (fun n => (Ms n).law_gaussian) (twinQuad_limit hc)
    (by unfold twinQuad quadratic; fun_prop)

end PeresOne.Network
end
end PartLimitGaussian

section PartMarginals

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace PeresOne.Network
variable {J L : Type} [Fintype J] [Fintype L]

def readTwin (e : J → L) (x : Twin L) : Twin J := (x.1 ∘ e,x.2 ∘ e)

omit [Fintype J] [Fintype L] in
theorem read_cont (e : J → L) : Continuous (readTwin e) :=
  Continuous.prodMk (continuous_pi fun j => (continuous_apply (e j)).comp continuous_fst)
    (continuous_pi fun j => (continuous_apply (e j)).comp continuous_snd)

open scoped Classical in
def collapse (e : J → L) (w : J → ℝ) (i : L) :=
  ∑ j : J, if e j = i then w j else 0

theorem collapse_sum (e : J → L) (w : J → ℝ) (f : L → ℝ) :
    ∑ i, f i * collapse e w i = ∑ j, f (e j) * w j := by
  classical
  simp only [collapse,mul_sum]
  rw [sum_comm]
  simp [mul_ite]

theorem collapse_pair (e : J → L) (w : J → ℝ) (f : L → ℝ) :
    pair f (collapse e w) = pair (f ∘ e) w := collapse_sum e w f

theorem collapse_quadratic (e : J → L) (w : J → ℝ) (A : L → L → ℝ) :
    quadratic A (collapse e w) = quadratic (fun i j => A (e i) (e j)) w := by
  have qa {X : Type} [Fintype X] (g : X → ℝ) (a : X → X → ℝ) :
      quadratic a g = ∑ i, (∑ j, a i j * g j) * g i := by
    unfold quadratic
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [qa,qa,collapse_sum e w (fun i => ∑ j, A i j * collapse e w j)]
  simp_rw [fun i => collapse_sum e w (A (e i))]

theorem GaussianTwin.read {μ : ProbabilityMeasure (Twin L)} {A : L → L → ℝ}
    (h : GaussianTwin μ (twinQuad A)) (e : J → L) :
    GaussianTwin (μ.map (readTwin e)) (twinQuad (fun i j => A (e i) (e j))) := by
  intro w
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map
    (projection_continuous w).measurable (read_cont e).measurable]
  have he : projection w ∘ readTwin e = projection (collapse e w.1,collapse e w.2) := by
    ext x
    simp only [Function.comp_apply,projection,readTwin,collapse_pair]
  rw [he]
  have hw := h (collapse e w.1,collapse e w.2)
  simpa only [twinQuad,collapse_quadratic] using hw

end PeresOne.Network
end
end PartMarginals

section PartSineBlock

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

open ProbabilityTheory
variable {J : Type} [Fintype J] {B C a r p R : ℝ} {F : J → Profile B} {b N : ℕ}
    {K : Set (Set ℂ)} {P : Measure Brownian.Path} [IsProbabilityMeasure P]

def greenMatrix (b : ℕ) (F : J → Profile B) (i j : J) :=
  Sine.green ((b:ℝ)+1) (F i).mean (F j).mean

def FieldLaw (b : ℕ) (F : J → Profile B) (μ : ProbabilityMeasure (Twin J)) : Prop :=
  GaussianTwin μ (twinQuad (greenMatrix b F))

theorem matrix_limit (hB : 0 < B) (hf : ∀ j, (F j).Fits b a r) (hr : 0 < r) (i j : J) :
    Tendsto (fun n => (family b r a (tests F hB b) n).matrix i j) atTop
      (𝓝 (greenMatrix b F i j)) := by
  simp_rw [Sine.matrix_probe]
  exact Sine.probe_limit (hf i) (hf j) hr

theorem field_exists (hB : 0 < B) (hf : ∀ j, (F j).Fits b a r) (hr : 0 < r) :
    ∃! μ, FieldLaw b F μ :=
  Model.exists_gaussian (Ms := family b r a (tests F hB b)) (matrix_limit hB hf hr)

theorem factor_small (h : Brownian.Evidence K a R p) (H : ℝ) :
    Model.factor H (p/8) ≤ 1 := by
  have hp := h.2.2.1
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ H^2/2))
  exact (mul_le_of_le_one_left (by positivity : 0 ≤ p/8)
    (pow_le_one₀ (Real.exp_pos _).le he (n := 2))).trans (by linarith only [h.2.2.2.1])

def SuccessBound (b N : ℕ) (F : J → Profile B) (K : Set (Set ℂ)) (C p : ℝ)
    (μ : ProbabilityMeasure (Twin J)) : Prop :=
  ∀ k : ℕ, (μ : Measure (Twin J)).real
    (MeshEvent K (trigger F) (Model.allowance B (limitBound b) k))ᶜ ≤
    (1 - Model.factor (limitBound b) (p/8))^k + 4*C*(1/2:ℝ)^N

theorem field_bound (h : Brownian.Evidence K a R p) (hb : 1+R ≤ (b:ℝ))
    (hr : 0 < r) (hra : r ≤ a/2) (s : Admissible F b N a r C)
    {μ : ProbabilityMeasure (Twin J)} (hμ : FieldLaw b F μ) :
    SuccessBound b N F K C p μ := by
  intro k
  exact Model.finite_block (Ms := family b r a (tests F s.positive b))
    hμ (matrix_limit s.positive s.fits hr) s.const (factor_small h _) (s.setup hr h.1)
    (lower _ h hr hra hb).frequently k

theorem square_block (h : Brownian.Evidence K a R p) (hb : 1+R ≤ (b:ℝ))
    (hr : 0 < r) (hra : r ≤ a/2) (s : Admissible F b N a r C) :
    ∃! μ, FieldLaw b F μ ∧ SuccessBound b N F K C p μ := by
  obtain ⟨μ,hμ,hu⟩ := field_exists s.positive s.fits hr
  exact ⟨μ,⟨hμ,field_bound h hb hr hra s hμ⟩,fun ν hν => hu ν hν.1⟩

theorem pattern_block (hP : IsBrownianReal Brownian.evaluate P)
    (hk : ∀ E ∈ K, IsCompact E) (ha : 0 < a)
    (hd : ∀ E ∈ K, ∃ x ∈ E, ∃ y ∈ E, 2*a ≤ dist x y)
    (hp : p < (Brownian.two P).real (Brownian.hitEvent 1 K)) (hp0 : 0 < p)
    (hb : 1 + 4/Real.sqrt p ≤ (b:ℝ))
    (hr : 0 < r) (hra : r ≤ a/2) (s : Admissible F b N a r C) :
    ∃! μ, FieldLaw b F μ ∧ SuccessBound b N F K C p μ :=
  square_block (Brownian.evidence_of_cover hP hk ha hd hp hp0) hb hr hra s

theorem event_blocks (hP : IsBrownianReal Brownian.evaluate P)
    (hp : 0 < Brownian.two P Brownian.event) :
    ∃ (m b₀ : ℕ) (a p : ℝ), 0 < a ∧ 0 < p ∧
      ∀ b ≥ b₀, ∀ (J : Type) [Fintype J] (B C r : ℝ) (N : ℕ) (F : J → Profile B),
        0 < r → r ≤ a/2 → Admissible F b N a r C →
          ∃! μ, FieldLaw b F μ ∧ SuccessBound b N F (Brownian.large m) C p μ := by
  obtain ⟨m,a,R,p,h⟩ := Brownian.evidence_of_event hP hp
  obtain ⟨b₀,hb⟩ := exists_nat_gt (1+R)
  refine ⟨m,b₀,a,p,h.1,h.2.2.1,?_⟩
  intro b hb' J _ B C r N F hr ha s
  exact square_block h (hb.le.trans (Nat.cast_le.mpr hb')) hr ha s

end PeresOne.Lattice
end
end PartSineBlock
end ArchiveFiniteField
