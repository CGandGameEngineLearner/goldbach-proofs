import Conjectures.EdgePublic.FerroTrueOrbitDensity.SpinBlock
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulseLocal

noncomputable section
namespace FTOD.Pulse
open Finset Equiv
open scoped Classical

variable {l r : ℕ}

def prev (z : X l) (i : Fin 3) : X l := fun j => z j - if j = i then 1 else 0

theorem next_ne (z : X l) (i : Fin 3) : z ≠ FSM.tip (z,i) := by
  intro e
  have he := congrFun e i
  have : Fact (1 < l+3) := ⟨by omega⟩
  simp [FSM.tip] at he

theorem next_iff (z x : X l) (i : Fin 3) : FSM.tip (z,i) = x ↔ z = prev x i := by
  simp only [funext_iff,FSM.tip,prev,eq_sub_iff_add_eq]

def bond (x y : X l) (i : Fin 3) (z : X l) : SpinOp (X l) :=
  FSM.T (tau l (z,i)) * FSM.T (swap x y) - FSM.T (swap x y) * FSM.T (tau l (z,i))

theorem bond_zero (x y : X l) (i : Fin 3) (z : X l)
    (h : z ≠ x) (h' : z ≠ y) (u : z ≠ prev x i) (u' : z ≠ prev y i) :
    bond x y i z = 0 := by
  rw [bond, FSM.T_mul, FSM.T_mul, tau, FSM.tau, mul_swap_eq_swap_mul (swap x y),
    swap_apply_of_ne_of_ne h h',swap_apply_of_ne_of_ne (mt (next_iff z x i).mp u)
      (mt (next_iff z y i).mp u'),sub_self]

theorem bond_hit (x y : X l) (i : Fin 3) (z : X l) :
    bond x y i z =
      ((if z = x then bond x y i z else 0) + (if z = prev x i then bond x y i z else 0)) +
      ((if z = y then bond x y i z else 0) + (if z = prev y i then bond x y i z else 0)) := by
  by_cases hb : bond x y i z = 0
  · simp [hb]
  have hxy : x ≠ y := by
    rintro rfl
    apply hb
    rw [bond,FSM.T_mul,FSM.T_mul,show swap x x = 1 from swap_self _,mul_one,one_mul,sub_self]
  have hn := next_ne z i
  have hx : z = x → z ≠ prev y i := by
    intro hz hy
    have he := (next_iff z y i).mpr hy
    apply hb
    simp [bond,tau,FSM.tau,← hz,← he]
  have hy : z = y → z ≠ prev x i := by
    intro hz hx'
    have he := (next_iff z x i).mpr hx'
    apply hb
    simp [bond,tau,FSM.tau,← hz,← he,swap_comm z (FSM.tip (z,i))]
  have h1 : z = x → z ≠ prev x i := fun e e' => hn (e.trans ((next_iff z x i).mpr e').symm)
  have h2 : z = y → z ≠ prev y i := fun e e' => hn (e.trans ((next_iff z y i).mpr e').symm)
  have h3 : z = prev x i → z ≠ prev y i := fun e e' =>
    hxy (((next_iff z x i).mpr e).symm.trans ((next_iff z y i).mpr e'))
  by_cases e : z = x
  · simp only [ite_eq_left e,ite_eq_right (e ▸ hxy : z ≠ y),ite_eq_right (h1 e),ite_eq_right (hx e),add_zero]
  by_cases e' : z = y
  · simp only [ite_eq_right e,ite_eq_left e',ite_eq_right (h2 e'),ite_eq_right (hy e'),add_zero,zero_add]
  by_cases e₁ : z = prev x i
  · simp only [ite_eq_right e,ite_eq_right e',ite_eq_left e₁,ite_eq_right (h3 e₁),add_zero,zero_add]
  have e₂ : z = prev y i := by_contra fun hf => hb (bond_zero x y i z e e' e₁ hf)
  simp only [ite_eq_right e,ite_eq_right e',ite_eq_right e₁,ite_eq_left e₂,zero_add]

theorem sum_bond (x y : X l) (i : Fin 3) :
    ∑ z, bond x y i z = (bond x y i x + bond x y i (prev x i)) +
      (bond x y i y + bond x y i (prev y i)) := by
  conv_lhs => arg 2; ext z; rw [bond_hit]
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

abbrev Site (r : ℕ) := ∀ l : ℕ, X (r+l)
abbrev Pair (r : ℕ) := Site r × Site r
abbrev Fam (r : ℕ) := ∀ l : ℕ, SpinOp (X (r+l))

def up (z : Site r) (i : Fin 3) : Site r := fun l => FSM.tip (z l,i)
def down (z : Site r) (i : Fin 3) : Site r := fun l => prev (z l) i
def edge (z : Site r) (i : Fin 3) : Pair r := (z,up z i)
def sw (p : Pair r) : Fam r := fun l => FSM.T (swap (p.1 l) (p.2 l))
def hh (r : ℕ) (g : ℝ) : Fam r := fun l => g • ∑ e, FSM.T (tau (r+l) e)

def act (p : Pair r) (z : Site r) : Site r := fun l => swap (p.1 l) (p.2 l) (z l)
def turn (p q : Pair r) : Pair r := (act p q.1,act p q.2)

theorem sw_sq (p : Pair r) : sw p * sw p = 1 := by
  funext l
  simp only [Pi.mul_apply,sw,FSM.T_mul,swap_mul_self,Pi.one_apply]
  ext u v
  simp [FSM.T,Matrix.one_apply,eq_comm]

theorem sw_conj (p q : Pair r) : sw p * sw q * sw p = sw (turn p q) := by
  funext l
  simp only [Pi.mul_apply,sw,FSM.T_mul, mul_swap_eq_swap_mul (swap (p.1 l) (p.2 l)) (q.1 l)
    (q.2 l),mul_assoc,swap_mul_self,mul_one,turn,act]

abbrev Nb := Fin 3 × Bool × Bool

def anchor (p : Pair r) (n : Nb) : Site r :=
  let z := if n.2.1 then p.1 else p.2
  if n.2.2 then z else down z n.1

def near (p : Pair r) (n : Nb) : Pair r := edge (anchor p n) n.1

theorem ad_swap (g : ℝ) (p : Pair r) :
    hh r g * sw p - sw p * hh r g =
    g • ∑ n : Nb, (sw (near p n) * sw p - sw p * sw (near p n)) := by
  funext l
  simp only [Pi.sub_apply,Pi.mul_apply,hh,smul_mul_assoc,mul_smul_comm,← smul_sub,Pi.smul_apply,
    sum_mul,mul_sum,← sum_sub_distrib,Finset.sum_apply]
  congr 1
  rw [Fintype.sum_prod_type, sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  exact sum_bond (p.1 l) (p.2 l) i


def localAlg (r : ℕ) : Subalgebra ℝ (Fam r) := Algebra.adjoin ℝ (Set.range sw)
abbrev Loc (r : ℕ) := ↥(localAlg r)

def gen (p : Pair r) : Loc r := ⟨sw p, Algebra.subset_adjoin (Set.mem_range_self _)⟩

def adr (g : ℝ) : Op (Fam r) where
  toFun y := hh r g * y - y * hh r g
  map_add' y z := by simp only [mul_add,add_mul]; abel
  map_smul' c y := by simp only [mul_smul_comm,smul_mul_assoc,smul_sub,RingHom.id_apply]

theorem adr_closed (g : ℝ) (y : Fam r) (hy : y ∈ localAlg r) : adr g y ∈ localAlg r := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨p,rfl⟩ := hy
    change hh r g * sw p - sw p * hh r g ∈ localAlg r
    rw [ad_swap]
    apply Subalgebra.smul_mem
    exact Subalgebra.sum_mem _ fun n _ => Subalgebra.sub_mem _
      (Subalgebra.mul_mem _ (gen (near p n)).property (gen p).property)
      (Subalgebra.mul_mem _ (gen p).property (gen (near p n)).property)
  | algebraMap c =>
    change hh r g * algebraMap ℝ (Fam r) c - algebraMap ℝ (Fam r) c * hh r g ∈ localAlg r
    rw [Algebra.commutes,sub_self]
    exact (localAlg r).zero_mem
  | add y z _ _ hy hz => rw [map_add]; exact (localAlg r).add_mem hy hz
  | mul y z hy hz iy iz =>
    rw [show adr g (y*z) = adr g y * z + y * adr g z by
      change hh r g * (y*z) - (y*z) * hh r g =
        (hh r g * y - y * hh r g) * z + y * (hh r g * z - z * hh r g)
      noncomm_ring]
    exact (localAlg r).add_mem ((localAlg r).mul_mem iy hz) ((localAlg r).mul_mem hy iz)

def ad (g : ℝ) : Op (Loc r) :=
  (adr g).restrict (p := (localAlg r).toSubmodule) (q := (localAlg r).toSubmodule) (adr_closed g)

theorem ad_one (g : ℝ) : ad g (1 : Loc r) = 0 := by
  apply Subtype.ext
  change hh r g * 1 - 1 * hh r g = 0
  rw [mul_one,one_mul,sub_self]

theorem ad_mul (g : ℝ) (u v : Loc r) :
    ad g (u*v) = ad g u * v + u * ad g v := by
  apply Subtype.ext
  change hh r g * (u.val*v.val) - (u.val*v.val) * hh r g =
    (hh r g * u.val - u.val * hh r g) * v.val + u.val * (hh r g * v.val - v.val * hh r g)
  noncomm_ring

theorem ad_gen (g : ℝ) (p : Pair r) : ad g (gen p) =
    g • ∑ n : Nb, (gen (near p n) * gen p - gen p * gen (near p n)) := by
  have hv : Function.Injective (localAlg r).val.toLinearMap := fun _ _ hh' => Subtype.ext hh'
  apply hv
  rw [map_smul,map_sum]
  exact ad_swap g p

theorem gen_sq (p : Pair r) : gen p * gen p = 1 := Subtype.ext (sw_sq p)

theorem gen_conj (p q : Pair r) : gen p * gen q * gen p = gen (turn p q) :=
  Subtype.ext (sw_conj p q)

def left (p : Pair r) : Op (Loc r) := Algebra.lmul ℝ _ (gen p)

theorem left_apply (p : Pair r) (v : Loc r) : left p v = gen p * v := rfl

theorem left_sq (p : Pair r) (a : ℝ) (v : Loc r) :
    (a • left p) ((a • left p) v) = (a^2:ℝ) • v := by
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,left_apply,left_apply,
      ← mul_assoc,gen_sq,one_mul,smul_smul,pow_two]

theorem left_conj (p q : Pair r) (a : ℝ) :
    (a • left p) (left q ((a • left p) 1)) = (a^2:ℝ) • left (turn p q) 1 := by
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul,left_apply,left_apply,
    left_apply,left_apply,mul_one,mul_one,← mul_assoc,gen_conj,smul_smul,pow_two]

theorem left_ad (g : ℝ) (p : Pair r) (a : ℝ) :
    (a • left p) (ad g ((a • left p) 1)) =
      (a^2*g) • ∑ n : Nb, (gen (turn p (near p n)) - gen (near p n)) := by
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul,left_apply p 1,mul_one,ad_gen,
    map_smul,map_sum,smul_smul,smul_smul,pow_two]
  apply congrArg (fun v : Loc r => (a*a*g) • v)
  refine sum_congr rfl fun n _ => ?_
  rw [left_apply,mul_sub,← mul_assoc (gen p) (gen p),gen_sq p,one_mul,← mul_assoc,gen_conj]

def word (w : List (Pair r)) : Loc r := (w.map gen).prod

theorem word_nil : word (r := r) [] = 1 := rfl
theorem word_cons (p : Pair r) (w : List (Pair r)) : word (p::w) = gen p * word w := rfl
theorem word_append (u v : List (Pair r)) : word (u ++ v) = word u * word v := by
  simp [word]

end FTOD.Pulse
