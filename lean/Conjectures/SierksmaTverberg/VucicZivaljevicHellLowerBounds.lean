import Conjectures.SierksmaTverberg.SignedWeightTransportEngine
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial

/- Finite signed-path proof of the affine Vucic-Zivaljevic / Hell estimates.
   Reference for the statement and the double count: S. Hell,
   On the number of Tverberg partitions in the prime power case (2007).
   Instead of invoking equivariant obstruction theory, the proof builds
   an explicit balanced cycle. It uses coefficients in a ring of operators.
   The geometry uses the previously verified signed flux construction. -/
open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV


/- A signed sum of Hamilton paths. The ring need not be commutative. -/

variable {G R : Type} [Ring R]

structure OrderSign (G : Type) where
  lt : G → G → Prop
  diag : ∀ x, ¬ lt x x
  flip : ∀ {x y}, x ≠ y → (lt x y ↔ ¬ lt y x)

def pos (o : OrderSign G) (S : Finset G) (x : G) :=
  (S.filter (fun z => o.lt z x)).card

def sg (o : OrderSign G) (S : Finset G) (x : G) : R := (-1) ^ pos o S x

lemma sg_alt (o : OrderSign G) (S : Finset G) (x : G) :
    sg o S x = (1:R) ∨ sg o S x = (-1:R) := by
  unfold sg
  rcases Nat.even_or_odd (pos o S x) with h|h
  · left; simp [h.neg_one_pow]
  right; simp [h.neg_one_pow]

lemma sg_comm (o : OrderSign G) (S : Finset G) (x : G) (a : R) :
    sg o S x * a = a * sg o S x := by
  rcases sg_alt (R := R) o S x with h|h <;> rw [h] <;> simp

@[simp] lemma sg_sq (o : OrderSign G) (S : Finset G) (x : G) :
    sg o S x * sg o S x = (1 : R) := by
  rcases sg_alt (R := R) o S x with h|h <;> rw [h] <;> simp

variable [DecidableEq G]

lemma sg_add (o : OrderSign G) {S : Finset G} {x : G} (h : x ∉ S) (y : G) :
    sg o (insert x S) y = (if o.lt x y then (-1:R) else 1) * sg o S y := by
  unfold sg pos
  by_cases hx : o.lt x y
  · simp [filter_insert,hx,card_insert_of_notMem, show x ∉ S.filter (fun z => o.lt z y) by simp [h],pow_succ']
  simp [filter_insert,hx]

lemma sg_del (o : OrderSign G) {S : Finset G} {x : G} (h : x ∈ S) (y : G) :
    sg o (S.erase x) y = (if o.lt x y then (-1:R) else 1) * sg o S y := by
  have ha := sg_add (R := R) o (notMem_erase x S) y
  rw [insert_erase h] at ha
  rw [ha]
  split <;> simp

lemma sg_turn (o : OrderSign G) {S : Finset G} {x y : G} (h : x ∉ S) (hy : y ∈ S) :
    sg o (insert x S) x * sg o (insert x S) y =
      - (sg o S y * sg o (insert x (S.erase y)) x : R) := by
  have he : x ≠ y := by rintro rfl; contradiction
  rw [sg_add o h, sg_add o h,sg_add o (show x ∉ S.erase y by simp [h]),sg_del o hy]
  rw [if_neg (o.diag x),one_mul,one_mul,sg_comm o S x]
  by_cases hl : o.lt x y
  · simp [hl,(o.flip he).mp hl]
  simp [hl, (o.flip he.symm).mpr hl]

def walk (o : OrderSign G) (B : G → G → R) (x : G) (S : Finset G) : R :=
  if h : S.Nonempty then
    ∑ y ∈ S.attach, sg o S y.val * B x y.val * walk o B y.val (S.erase y.val)
  else 1
termination_by S.card
decreasing_by exact card_erase_lt_of_mem y.property

@[simp] lemma walk_nil (o : OrderSign G) (B : G → G → R) (x : G) :
    walk o B x ∅ = 1 := by rw [walk]; simp

lemma walk_sum (o : OrderSign G) (B : G → G → R) (x : G) {S : Finset G} (h : S.Nonempty) :
    walk o B x S = ∑ y ∈ S, sg o S y * B x y * walk o B y (S.erase y) := by
  rw [walk,dif_pos h]
  exact Finset.sum_attach S (fun y => sg o S y * B x y * walk o B y (S.erase y))

variable [Fintype G]

def tour (o : OrderSign G) (B : G → G → R) (x : G) : R :=
  sg o univ x * walk o B x (univ.erase x)

structure Cycle (B : G → G → R) : Prop where
  left : ∀ y, ∑ x, B x y = 0
  right : ∀ x, ∑ y, B x y = 0
  square : ∀ x z, ∑ y, B x y * B y z = 0

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [Ring R] [DecidableEq G] [Fintype G]
variable {o : OrderSign G} {B : G → G → R}

lemma Cycle.total (h : Cycle B) (o : OrderSign G) (x : G) (S : Finset G) :
    ∑ z, B x z * walk o B z S = 0 := by
  rcases S.eq_empty_or_nonempty with rfl|hn
  · simp [h.right]
  simp_rw [walk_sum o B _ hn, Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  simp_rw [← mul_assoc, show ∀ z, B x z * sg o S y = sg o S y * B x z from fun z =>
    (sg_comm ..).symm, mul_assoc (sg o S y)]
  rw [← Finset.mul_sum, ← Finset.sum_mul,
      h.square,zero_mul,mul_zero]

lemma Cycle.boundary (h : Cycle B) (o : OrderSign G) (x : G) (S : Finset G) :
    ∑ z ∈ Sᶜ, sg o (insert z S) z * walk o B x (insert z S) = 0 := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    have ext (z : G) (hz : z ∈ Sᶜ) :
        sg o (insert z S) z * walk o B x (insert z S) =
        B x z * walk o B z S -
          ∑ y ∈ S, sg o S y * B x y *
             (sg o (insert z (S.erase y)) z * walk o B y (insert z (S.erase y))) := by
      have hn := mem_compl.mp hz
      rw [walk_sum _ _ _ (insert_nonempty z S),sum_insert hn,mul_add,← mul_assoc,
        ← mul_assoc,sg_sq,one_mul,erase_insert hn,Finset.mul_sum,sub_eq_add_neg,← sum_neg_distrib]
      congr 1
      apply sum_congr rfl
      intro y hy
      have hne : y ≠ z := by rintro rfl; contradiction
      rw [erase_insert_of_ne hne.symm, ← mul_assoc,← mul_assoc,sg_turn o hn hy]
      rw [neg_mul,neg_mul, mul_assoc (sg o S y),sg_comm _ _ z (B x y)]
      simp only [mul_assoc]
    rw [sum_congr rfl ext, sum_sub_distrib,sum_comm]
    have term (y : G) (hy : y ∈ S) :
        (∑ z ∈ Sᶜ, sg o S y * B x y *
          (sg o (insert z (S.erase y)) z * walk o B y (insert z (S.erase y)))) =
             -(B x y * walk o B y S) := by
      have hh := ih (S.erase y) (erase_ssubset hy) y
      have hc : (S.erase y)ᶜ = insert y Sᶜ := by ext; simp [or_comm,imp_iff_not_or]
      rw [hc, sum_insert (by simp [hy]),insert_erase hy] at hh
      rw [← Finset.mul_sum,eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hh),mul_neg,
        mul_assoc,← mul_assoc (B x y),← sg_comm,← mul_assoc,← mul_assoc,sg_sq,one_mul]
    rw [sum_congr rfl term,sum_neg_distrib,sub_neg_eq_add,add_comm, sum_add_sum_compl]
    exact h.total o x S

lemma Cycle.anchor (h : Cycle B) (o : OrderSign G) (x y z : G) :
    sg o univ y * walk o B x (univ.erase y) =
    sg o univ z * walk o B x (univ.erase z) := by
  by_cases he : y = z
  · subst z; rfl
  have ht := h.boundary o x ((univ.erase z).erase y)
  have hm : ((univ.erase z).erase y)ᶜ = ({y,z} : Finset G) := by
    ext; simp [or_comm]
  have hy : y ∈ (univ : Finset G).erase z := by simp [he]
  have hz : z ∈ (univ : Finset G).erase y := by simp [Ne.symm he]
  rw [hm, sum_pair he, insert_erase hy, erase_right_comm, insert_erase hz,
    sg_del o (mem_univ z), sg_del o (mem_univ y)] at ht
  by_cases hl : o.lt y z
  · simp only [if_neg ((o.flip he).mp hl), if_pos hl,one_mul,neg_one_mul,neg_mul,
      ← sub_eq_add_neg, sub_eq_zero] at ht
    rcases sg_alt (R := R) o univ y with a|a <;> rcases sg_alt (R := R) o univ z with b|b <;> simp [a,b] at ht ⊢ <;> grind
  simp only [if_neg hl, if_pos ((o.flip (Ne.symm he)).mpr hl),one_mul,neg_one_mul,neg_mul,
    neg_add_eq_zero] at ht
  rcases sg_alt (R := R) o univ y with a|a <;> rcases sg_alt (R := R) o univ z with b|b <;> simp [a,b] at ht ⊢ <;> grind

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [Ring R] [DecidableEq G] [Fintype G]
variable {o : OrderSign G} {B : G → G → R}

lemma sg_cross {S : Finset G} {x y : G} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    sg o S x * sg o (S.erase x) y = -(sg o S y * sg o (S.erase y) x : R) := by
  rw [sg_del o hx, sg_del o hy]
  by_cases h : o.lt x y
  · simp [h,(o.flip hne).mp h,sg_comm o S x (sg o S y : R)]
  simp [h,(o.flip hne.symm).mpr h,sg_comm o S x (sg o S y : R)]

variable (o) (e : Equiv.Perm G)
def delta (S : Finset G) : R :=
  if h : S.Nonempty then
    sg o (S.map e.toEmbedding) (e h.choose) * sg o S h.choose *
      delta (S.erase h.choose)
  else 1
termination_by S.card
decreasing_by exact card_erase_lt_of_mem h.choose_spec

lemma delta_step {S : Finset G} {x : G} (hx : x ∈ S) :
    delta o e S =
      sg o (S.map e.toEmbedding) (e x) * sg o S x * delta (R := R) o e (S.erase x) := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    let h : S.Nonempty := ⟨x,hx⟩
    rw [delta,dif_pos h]
    let y := h.choose
    have hy : y ∈ S := h.choose_spec
    change sg o _ (e y) * sg o S y * delta o e (S.erase y) = _
    by_cases he : y = x
    · rw [he]
    rw [ih _ (erase_ssubset hy) (mem_erase.mpr ⟨Ne.symm he,hx⟩),
        ih _ (erase_ssubset hx) (mem_erase.mpr ⟨he,hy⟩),erase_right_comm (a := y) (b := x)]
    have ex : e x ∈ S.map e.toEmbedding := mem_map_of_mem _ hx
    have ey : e y ∈ S.map e.toEmbedding := mem_map_of_mem _ hy
    simp only [map_erase,Equiv.coe_toEmbedding]
    simp only [← mul_assoc]
    have cross (a b c d : R) (hc : Commute b c) : a*b*c*d = (a*c)*(b*d) := by
      rw [mul_assoc a b,hc.eq,← mul_assoc, mul_assoc (a*c)]
    rw [cross _ _ _ _ (show Commute (sg o S y) _ from sg_comm ..),
        cross _ (sg o S x) _ _ (show Commute _ _ from sg_comm ..),
        sg_cross ey ex (e.injective.ne (show y ≠ x from he)),sg_cross hy hx he,neg_mul_neg]

lemma delta_alt (S : Finset G) : delta o e S = (1:R) ∨ delta o e S = (-1:R) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · rw [delta]; simp
    rw [delta_step o e hx]
    rcases sg_alt (R := R) o (S.map e.toEmbedding) (e x) with a|a <;>
      rcases sg_alt (R := R) o S x with b|b <;>
      rcases ih _ (erase_ssubset hx) with c|c <;> simp [a,b,c]

lemma walk_map (h : ∀ x y, B (e x) (e y) = B x y) (x : G) (S : Finset G) :
    walk o B (e x) (S.map e.toEmbedding) = delta o e S * walk o B x S := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · rw [delta]; simp
    rw [walk_sum _ _ _ (hn.map (f := e.toEmbedding)),walk_sum _ _ _ hn, sum_map,Finset.mul_sum]
    apply sum_congr rfl
    intro y hy
    rw [← map_erase]; simp only [Equiv.coe_toEmbedding,h, ih _ (erase_ssubset hy)]
    rw [delta_step o e hy]
    rcases sg_alt (R := R) o S y with a|a <;>
      rcases delta_alt (R := R) o e (S.erase y) with b|b <;> simp [a,b,mul_assoc]

lemma tour_map (h : ∀ x y, B (e x) (e y) = B x y) (x : G) :
    tour o B (e x) = delta o e univ * tour o B x := by
  have hm := walk_map o e h x (univ.erase x)
  rw [map_erase,map_univ_equiv,Equiv.coe_toEmbedding] at hm
  rw [tour,hm,tour,delta_step o e (mem_univ x),map_univ_equiv]
  rcases sg_alt (R := R) o univ x with a|a <;>
    rcases delta_alt (R := R) o e (univ.erase x) with b|b <;> simp [a,b,mul_assoc]

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [Ring R] [DecidableEq G] [Fintype G]
variable {o : OrderSign G} {B : G → G → R}

variable {p : ℕ} [Fact p.Prime] [CharP R p]

lemma minus_two (h : p = 2) (x : R) : -x = x := by
  apply neg_eq_of_add_eq_zero_left
  have hp := CharP.cast_eq_zero R p
  rw [h,Nat.cast_ofNat] at hp
  rw [← two_mul,hp,zero_mul]

lemma card_even_sign {n : ℕ} (hn : n + 1 = p) : (-1:R)^n = 1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with hp|hp
  · rw [minus_two hp,one_pow]
  exact Even.neg_one_pow (Nat.even_iff.mpr (by omega : n % 2 = 0))

variable [AddCommGroup G]

structure Regular (p : ℕ) (o : OrderSign G) (B : G → G → R) : Prop extends Cycle B where
  period : ∀ g : G, p • g = 0
  shift : ∀ x y c, B (x+c) (y+c) = B x y
  top : ∀ n : ℕ, (tour o B 0)^n ≠ 0

lemma Regular.constant (h : Regular p o B) (x : G) :
    tour o B x = tour o B 0 := by
  let e := Equiv.addRight x
  have hh (y : G) : tour o B (y+x) = delta o e univ * tour o B y :=
    tour_map o e (fun a b => h.shift a b x) y
  have hi (n : ℕ) : tour o B (n • x) = delta o e univ ^ n * tour o B 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,hh,ih,pow_succ',mul_assoc]
  have hx := hi p
  rw [h.period] at hx
  have hy := hh 0
  rw [zero_add] at hy
  rcases delta_alt (R := R) o e univ with he|he
  · simpa [he] using hy
  rcases (Fact.out : Nat.Prime p).eq_two_or_odd with hp|hp
  · simpa [he,minus_two hp] using hy
  rw [he,(Nat.odd_iff.mpr hp).neg_one_pow] at hx
  rw [hy,he,hx.symm]

abbrev Op (R : Type) [Ring R] := Module.End ℤ (ℕ → R)

lemma op_char [Nontrivial R] : CharP (Op R) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  ext f i
  change ((p:Op R) f) i = (0:R)
  rw [← nsmul_one,LinearMap.smul_apply,Module.End.one_apply,Pi.smul_apply,
    nsmul_eq_mul,CharP.cast_eq_zero R p,zero_mul]

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [Ring R] [DecidableEq G] [Fintype G]
variable {o : OrderSign G} {B : G → G → R}
variable {p : ℕ} [Fact p.Prime]

def axis (p : ℕ) [Fact p.Prime] : OrderSign (ZMod p) where
  lt x y := x.val < y.val
  diag _ := lt_irrefl _
  flip := by
    intro x y h
    have ht := (ZMod.val_injective p).ne h
    omega

def edge (i : ℕ) (a b : ZMod p) : R :=
  if p = 2 ∨ i % 2 = 0 then 1
  else (if b = a+1 then 1 else 0) - (if b = a then 1 else 0)

lemma edge_shift (i : ℕ) (a b c : ZMod p) :
    (edge i (a+c) (b+c) : R) = edge i a b := by
  simp [edge,add_right_comm a c 1]

lemma edge_comm (i : ℕ) (a b : ZMod p) (v : R) :
    edge i a b * v = v * edge i a b := by
  unfold edge
  split_ifs <;> simp

lemma edge_one (i : ℕ) (a b : ZMod p) (hi : i % 2 = 0) : (edge i a b : R) = 1 := by
  simp [edge,hi]

def hop (a b : ZMod p) : Op R :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun f i => edge i a b * f (i+1)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [mul_add] }

def hold (v : R) : Op R :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun f i => (-1)^i * v * f i
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [mul_add] }

lemma hop_val (a b : ZMod p) (f : ℕ → R) (i : ℕ) :
    (hop a b : Op R) f i = edge i a b * f (i+1) := rfl

lemma hold_val (v : R) (f : ℕ → R) (i : ℕ) :
    hold v f i = (-1)^i * v * f i := rfl

lemma hop_hold (a b : ZMod p) (v : R) :
    hop a b * hold v + hold v * hop a b = 0 := by
  ext f i
  simp only [LinearMap.add_apply,Pi.add_apply, Module.End.mul_apply,hop_val,hold_val,
    LinearMap.zero_apply,Pi.zero_apply,pow_succ, mul_neg_one,neg_mul,mul_neg]
  rw [← mul_assoc (edge ..) _ _,edge_comm]
  simp [mul_assoc]

lemma hold_sum {I : Type} (S : Finset I) (f : I → R) (hf : ∑ i ∈ S, f i = 0) :
    ∑ i ∈ S, hold (f i) = 0 := by
  ext v t
  simp only [LinearMap.sum_apply,Finset.sum_apply,hold_val,← Finset.sum_mul,
    ← Finset.mul_sum,hf,mul_zero,zero_mul,LinearMap.zero_apply,Pi.zero_apply]

lemma hold_sq (a c : G) (h : Cycle B) :
    ∑ b, hold (B a b) * hold (B b c) = 0 := by
  ext f i
  have hh (x y z : R) : (-1)^i * x * ((-1)^i * y * z) = x*y*z := by
    rcases Nat.even_or_odd i with he|he <;> simp [he.neg_one_pow,mul_assoc]
  simp only [LinearMap.sum_apply,Finset.sum_apply,Module.End.mul_apply,hold_val,hh,
    ← Finset.sum_mul,h.square,zero_mul,LinearMap.zero_apply,Pi.zero_apply]

variable [CharP R p]

lemma edge_row (a : ZMod p) (i : ℕ) : ∑ b, (edge i a b : R) = 0 := by
  by_cases h : p = 2 ∨ i % 2 = 0
  · simp [edge,h,ZMod.card,CharP.cast_eq_zero R p]
  simp [edge,h,sum_sub_distrib]

lemma edge_col (b : ZMod p) (i : ℕ) : ∑ a, (edge i a b : R) = 0 := by
  by_cases h : p = 2 ∨ i % 2 = 0
  · simp [edge,h,ZMod.card,CharP.cast_eq_zero R p]
  simp [edge,h,sum_sub_distrib,← sub_eq_iff_eq_add]

lemma edge_sq (a c : ZMod p) (i : ℕ) : ∑ b, (edge i a b : R) * edge (i+1) b c = 0 := by
  by_cases h : i % 2 = 0
  · simp_rw [edge_one _ _ _ h,one_mul]
    exact edge_col _ _
  simp_rw [edge_one (i+1) _ _ (by omega),mul_one]
  exact edge_row _ _

lemma hop_cycle : Cycle (hop (p := p) (R := R)) := by
  constructor
  · intro y
    ext f i
    simp only [LinearMap.sum_apply,Finset.sum_apply,hop_val,← Finset.sum_mul,edge_col,zero_mul,
      LinearMap.zero_apply,Pi.zero_apply]
  · intro x
    ext f i
    simp only [LinearMap.sum_apply,Finset.sum_apply,hop_val,← Finset.sum_mul,edge_row,zero_mul,
      LinearMap.zero_apply,Pi.zero_apply]
  intro x z
  ext f i
  simp only [LinearMap.sum_apply,Finset.sum_apply,Module.End.mul_apply,hop_val,← mul_assoc,
    ← Finset.sum_mul,edge_sq,zero_mul,LinearMap.zero_apply,Pi.zero_apply]

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [Ring R] [DecidableEq G] [Fintype G]
variable {o : OrderSign G} {B : G → G → R}
variable {p : ℕ} [Fact p.Prime]

def lex (p : ℕ) [Fact p.Prime] (o : OrderSign G) : OrderSign (ZMod p × G) where
  lt u v := u.1.val < v.1.val ∨ u.1 = v.1 ∧ o.lt u.2 v.2
  diag _ := by simp [o.diag]
  flip := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    dsimp
    by_cases h : a = b
    · subst b
      have hxy : x ≠ y := by intro e; simp [e] at he
      simpa using o.flip hxy
    have hd := (ZMod.val_injective p).ne (show a ≠ b from h)
    simp only [h, Ne.symm h,false_and,or_false]
    omega

def braid (p : ℕ) [Fact p.Prime] (B : G → G → R) (u v : ZMod p × G) : Op R :=
  (if u.2 = v.2 then hop u.1 v.1 else 0) + (if u.1 = v.1 then hold (B u.2 v.2) else 0)

lemma braid_eq (a b : ZMod p) (x y : G) :
    braid p B (a,x) (b,y) =
      (if x = y then hop a b else 0) + (if a = b then hold (B x y) else 0) := rfl

variable [CharP R p]

lemma Cycle.braid (h : Cycle B) (p : ℕ) [Fact p.Prime] [CharP R p] :
    Cycle (VH.braid p B) := by
  have hj := hop_cycle (R := R) (p := p)
  constructor
  · rintro ⟨b,y⟩
    rw [Fintype.sum_prod_type]
    simp only [braid_eq,sum_add_distrib]
    rw [sum_comm (f := fun a x => if a = b then hold (B x y) else 0)]
    simp [hj.left,hold_sum _ _ (h.left y)]
  · rintro ⟨a,x⟩
    rw [Fintype.sum_prod_type]
    simp only [braid_eq,sum_add_distrib]
    rw [sum_comm (f := fun b y => if a = b then hold (B x y) else 0)]
    simp [hj.right,hold_sum _ _ (h.right x)]
  rintro ⟨a,x⟩ ⟨c,z⟩
  rw [Fintype.sum_prod_type]
  simp only [braid_eq,add_mul,mul_add,sum_add_distrib,ite_mul,zero_mul,mul_ite,mul_zero]
  simp only [Fintype.sum_ite_eq,Fintype.sum_ite_eq']
  simp [sum_ite_irrel, sum_add_distrib, hj.square,hold_sq x z h,add_comm (hold _ * _),hop_hold]

lemma braid_shift [AddCommGroup G] (h : Regular p o B) (a b c : ZMod p × G) :
    braid p B (a+c) (b+c) = braid p B a b := by
  have hm : (hop (a.1+c.1) (b.1+c.1) : Op R) = hop a.1 b.1 := by
    ext f i; rw [hop_val,edge_shift,hop_val]
  simp [braid,hm,h.shift]

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [Ring R] [DecidableEq G] [Fintype G]
variable {o : OrderSign G} {B : G → G → R}
variable {p : ℕ} [Fact p.Prime]

def starts (S : Finset (ZMod p)) := S.filter (fun y => y+1 ∈ S)
def cut (S : Finset (ZMod p)) (y : ZMod p) := (S.erase y).erase (y+1)

@[simp] lemma cut_mem {S : Finset (ZMod p)} {a y : ZMod p} :
    a ∈ cut S y ↔ a ≠ y+1 ∧ a ≠ y ∧ a ∈ S := by simp [cut]

lemma cut_card {S : Finset (ZMod p)} {y : ZMod p} (hy : y ∈ starts S) :
    (cut S y).card + 2 = S.card := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hy
  have h3 : y+1 ∈ S.erase y := mem_erase.mpr ⟨by simp,h2⟩
  unfold cut
  have := card_erase_add_one h3
  have := card_erase_add_one h1
  omega

lemma cut_lt {S : Finset (ZMod p)} {y : ZMod p} (hy : y ∈ starts S) : (cut S y).card < S.card := by
  have := cut_card hy
  omega

lemma cut_comm (S : Finset (ZMod p)) (x y : ZMod p) :
    cut (cut S x) y = cut (cut S y) x := by
  ext; simp; tauto

def orders (S : Finset (ZMod p)) : ℕ :=
  if S = ∅ then 1 else ∑ y ∈ (starts S).attach, orders (cut S y.val)
termination_by S.card
decreasing_by exact lt_of_le_of_lt (card_le_card (erase_subset ..)) (card_erase_lt_of_mem (mem_filter.mp y.property).1)

lemma orders_sum {S : Finset (ZMod p)} (hs : S.Nonempty) :
    orders S = ∑ y ∈ starts S, orders (cut S y) := by
  rw [orders,if_neg hs.ne_empty]
  exact sum_attach (starts S) (fun y => orders (cut S y))

lemma forced {n : ℕ} {S : Finset (ZMod p)} (hc : S.card = 2*(n+1)) {x : ZMod p}
    (hx : x ∈ S) (h : ∀ y ∈ S, y+1 ≠ x) :
    orders S = if x+1 ∈ S then (n+1) * orders (cut S x) else 0 := by
  induction n generalizing S with
  | zero =>
    rw [orders_sum ⟨x,hx⟩]
    have eq (y : ZMod p) (hy : y ∈ starts S) : y = x := by
      by_contra hne
      have hm : x ∈ cut S y := cut_mem.mpr ⟨(h y (mem_filter.mp hy).1).symm,Ne.symm hne,hx⟩
      have := card_pos.mpr ⟨x,hm⟩
      have := cut_card hy
      omega
    split
    next he =>
      rw [sum_eq_single_of_mem x (show x ∈ starts S from mem_filter.mpr ⟨hx,he⟩) (by
        intro y hy hne; exact False.elim (hne (eq y hy))),zero_add,one_mul]
    next he =>
      apply sum_eq_zero
      intro y hy
      subst_vars
      rw [eq y hy] at hy
      exact (he (mem_filter.mp hy).2).elim
  | succ n ih =>
    have aux (y : ZMod p) (hy : y ∈ starts S) (hne : y ≠ x) :
        orders (cut S y) = if x+1 ∈ cut S y then (n+1)*orders (cut (cut S y) x) else 0 := by
      apply ih (by have := cut_card hy; omega)
      · exact cut_mem.mpr ⟨(h y (mem_filter.mp hy).1).symm,hne.symm,hx⟩
      intro z hz
      exact h z (cut_mem.mp hz).2.2
    rw [orders_sum ⟨x,hx⟩]
    by_cases he : x+1 ∈ S
    · have m : x ∈ starts S := mem_filter.mpr ⟨hx,he⟩
      have ct := cut_card m
      have ns : (cut S x).Nonempty := card_pos.mp (by omega)
      rw [if_pos he, ← add_sum_erase _ _ m, Nat.succ_mul, add_comm _ (orders (cut S x))]
      congr 1
      rw [sum_congr rfl (fun y hy => aux y (mem_erase.mp hy).2 (mem_erase.mp hy).1),
        ← sum_filter,orders_sum ns,Finset.mul_sum]
      have same : ((starts S).erase x).filter (fun y => x+1 ∈ cut S y) = starts (cut S x) := by
        ext y
        simp only [starts,mem_filter,mem_erase,cut_mem,ne_eq,add_left_inj]
        grind
      rw [same]
      exact sum_congr rfl (fun y _ => by rw [cut_comm])
    rw [if_neg he]
    apply sum_eq_zero
    intro y hy
    have hne : y ≠ x := by rintro rfl; exact he (mem_filter.mp hy).2
    rw [aux y hy hne,if_neg (by simp [he])]

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [Ring R] [DecidableEq G] [Fintype G]
variable {o : OrderSign G} {B : G → G → R}
variable {p : ℕ} [Fact p.Prime]

lemma next_val {y : ZMod p} (h : y + 1 ≠ 0) : (y+1).val = y.val+1 := by
  have hv := y.val_lt
  have hn : y.val+1 < p := by
    by_contra hn
    have he : y.val+1 = p := by omega
    apply h
    exact (ZMod.val_injective p) (by simp [ZMod.val_add,ZMod.val_one,he])
  simpa [ZMod.val_add,ZMod.val_one, Nat.mod_eq_of_lt hn]

lemma tails (n : ℕ) (S : Finset (ZMod p)) (hc : S.card = 2*n) (a : ℕ) (ha : 1 ≤ a)
    (hh : a + 2*n = p) (hs : ∀ y, y ∈ S ↔ a ≤ y.val) :
    orders S = n.factorial := by
  induction n generalizing S a with
  | zero =>
    rw [Nat.mul_zero,card_eq_zero] at hc
    rw [hc,orders]; simp
  | succ n ih =>
    let x : ZMod p := a
    have hx : x.val = a := by
      rw [show x = (a:ZMod p) by rfl,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    have hu : (x+1).val = a+1 := by
      rw [ZMod.val_add,ZMod.val_one,hx,Nat.mod_eq_of_lt (by omega)]
    have hm : x ∈ S := (hs x).mpr hx.ge
    have hj : x+1 ∈ S := (hs _).mpr (by omega)
    have hnone (y) (hy : y ∈ S) : y+1 ≠ x := by
      intro he
      have hz : x ≠ 0 := by intro eq; simp [eq] at hx; omega
      have hv := next_val (show y+1 ≠ 0 by rwa [he])
      rw [he] at hv
      have := (hs _).mp hy
      omega
    rw [forced hc hm hnone,if_pos hj,Nat.factorial_succ]
    congr 1
    apply ih _ (by have := cut_card (show x ∈ starts S from mem_filter.mpr ⟨hm,hj⟩); omega)
      (a+2) (by omega) (by omega)
    intro y
    rw [cut_mem,hs,← (ZMod.val_injective p).ne_iff,← (ZMod.val_injective p).ne_iff (x := y) (y := x)]
    omega

lemma orders_all (h : p ≠ 2) : orders ((univ : Finset (ZMod p)).erase 0) = ((p-1)/2).factorial := by
  have he := (Fact.out : Nat.Prime p).eq_two_or_odd
  have hp := (Fact.out : Nat.Prime p).two_le
  apply tails _ _ _ 1 (by omega) (by omega)
  · intro y
    simp only [mem_erase,mem_univ,and_true]
    have hv : y.val = 0 ↔ y = 0 := by simp
    simp only [ne_eq,← hv]
    omega
  rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  omega

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [Ring R] [DecidableEq G] [Fintype G]
variable {o : OrderSign G} {B : G → G → R}
variable {p : ℕ} [Fact p.Prime]

def out (i : ℕ) (x : ZMod p) (S : Finset (ZMod p)) : R :=
  if _h : S.Nonempty then
    ∑ y ∈ S.attach, sg (axis p) S y.val * edge i x y.val * out (i+1) y.val (S.erase y.val)
  else 1
termination_by S.card
decreasing_by exact card_erase_lt_of_mem y.property

@[simp] lemma out_nil (i : ℕ) (x : ZMod p) : out i x ∅ = (1:R) := by rw [out]; simp

lemma out_sum (i : ℕ) (x : ZMod p) {S : Finset (ZMod p)} (hs : S.Nonempty) :
    out (R := R) i x S = ∑ y ∈ S, sg (axis p) S y * edge i x y * out (i+1) y (S.erase y) := by
  rw [out,dif_pos hs]
  exact sum_attach S (fun y => sg (axis p) S y * edge i x y * out (R := R) (i+1) y (S.erase y))

lemma out_comm (i : ℕ) (x : ZMod p) (S : Finset (ZMod p)) (a : R) :
    out i x S * a = a * out i x S := by
  induction S using Finset.strongInductionOn generalizing i x with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp
    rw [out_sum i x hn,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro y hy
    rw [mul_assoc _ (out ..),ih _ (erase_ssubset hy),← mul_assoc, mul_assoc _ (edge ..),
      edge_comm,← mul_assoc,sg_comm (axis p) S y a]
    simp only [mul_assoc]

lemma sg_domino {S : Finset (ZMod p)} (hn : 0 ∉ S) {y : ZMod p} (hy : y ∈ S) (hz : y+1 ∈ S) :
    sg (axis p) (S.erase y) (y+1) = sg (R := R) (axis p) S y := by
  have hv := next_val (show y+1 ≠ 0 by rintro he; rw [he] at hz; contradiction)
  have hh : ((S.erase y).filter (fun z => (axis p).lt z (y+1))) = S.filter (fun z => (axis p).lt z y) := by
    ext z
    rw [mem_filter,mem_filter,mem_erase,← (ZMod.val_injective p).ne_iff (x := z) (y := y)]
    simp only [axis]
    by_cases he : z ∈ S <;> simp [he] <;> omega
  unfold sg pos
  exact congrArg (fun a => (-1:R)^a) (congrArg Finset.card hh)

lemma out_even (hp : p ≠ 2) {S : Finset (ZMod p)} (hs : 0 ∉ S)
    (hc : S.card % 2 = 0) (x : ZMod p) (i : ℕ) (hi : i % 2 = 0) :
    out (R := R) i x S = (orders S : R) := by
  induction S using Finset.strongInductionOn generalizing x i with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · rw [orders]; simp
    rw [out_sum i x hn,orders_sum hn,starts,sum_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro y hy
    have hm := card_erase_add_one hy
    have he : (S.erase y).Nonempty := card_pos.mp (by omega)
    rw [edge_one _ _ _ hi,mul_one,out_sum (i+1) y he]
    have hj (z : ZMod p) (hz : z ∈ S.erase y) :
        (edge (i+1) y z : R) = if z = y+1 then 1 else 0 := by
      simp only [edge,if_neg (show ¬(p = 2 ∨ (i+1) % 2 = 0) by omega),if_neg (mem_erase.mp hz).1,sub_zero]
    rw [sum_congr rfl (show ∀ z ∈ S.erase y, _ from fun z hz => by rw [hj z hz])]
    simp only [mul_ite,ite_mul,mul_zero,mul_one,zero_mul,sum_ite_eq',mem_erase,ne_eq,
      show ¬(y+1 = y) by simp,not_false_eq_true,true_and]
    by_cases hz : y+1 ∈ S
    · have hys : y ∈ starts S := mem_filter.mpr ⟨hy,hz⟩
      have hsub : cut S y ⊂ S := ssubset_iff_of_subset
        (fun _ h => (cut_mem.mp h).2.2) |>.mpr ⟨y,hy,by simp⟩
      rw [if_pos hz,if_pos hz,sg_domino hs hy hz,← mul_assoc,sg_sq,one_mul]
      exact ih _ hsub (by simp [hs]) (by have := cut_card hys; omega) _ _ (by omega)
    simp [hz]

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [Ring R] [DecidableEq G] [Fintype G]
variable {o : OrderSign G} {B : G → G → R}
variable {p : ℕ} [Fact p.Prime]

lemma out_zero [CharP R p] (i : ℕ) (hi : p = 2 ∨ i % 2 = 0) :
    out (R := R) i (0 : ZMod p) (univ.erase 0) = (((p-1)/2).factorial : R) := by
  by_cases ht : p = 2
  · have hu : (univ : Finset (ZMod p)).erase 0 = {1} := by
      subst p; ext x; simp only [mem_erase,mem_univ,and_true,mem_singleton]
      have hx := x.val_lt
      rw [← (ZMod.val_injective 2).ne_iff, ← (ZMod.val_injective 2).eq_iff (a := x) (b := 1),ZMod.val_zero,ZMod.val_one]
      omega
    rw [hu,out_sum _ _ (singleton_nonempty _),sum_singleton,erase_singleton,out_nil]
    have he : (sg (axis p) {1} 1 : R) = 1 := by
      rcases sg_alt (R := R) (axis p) {1} 1 with h|h
      · exact h
      rw [h,minus_two ht]
    rw [he, show (edge i (0 : ZMod p) 1 : R) = 1 by simp [edge,hi],
      show (p-1)/2 = 0 by omega,Nat.factorial_zero,Nat.cast_one,one_mul,one_mul]
  rw [out_even ht (notMem_erase _ _) _ _ i (hi.resolve_left ht),orders_all ht]
  rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  have := (Fact.out : p.Prime).eq_two_or_odd
  omega

lemma unit_out [CharP R p] : IsUnit ((((p-1)/2).factorial):R) := by
  have hp := (Fact.out : p.Prime)
  rw [CharP.isUnit_natCast_iff hp,hp.dvd_factorial]
  have := hp.two_le
  omega

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [Ring R] [DecidableEq G] [Fintype G]
variable {o : OrderSign G} {B : G → G → R}
variable {p : ℕ} [Fact p.Prime]

def bed (a : ZMod p) (L : Finset G) (A : Finset (ZMod p)) :=
  ({a} ×ˢ L) ∪ (A ×ˢ (univ : Finset G))

@[simp] lemma mem_bed {a b : ZMod p} {y : G} {L : Finset G} {A : Finset (ZMod p)} :
    (b,y) ∈ bed a L A ↔ b = a ∧ y ∈ L ∨ b ∈ A := by simp [bed] <;> grind

@[simp] lemma bed_empty (a : ZMod p) (A : Finset (ZMod p)) :
    bed a (∅ : Finset G) A = A ×ˢ univ := by simp [bed]

lemma bed_card {a : ZMod p} (L : Finset G) {A : Finset (ZMod p)} (ha : a ∉ A) :
    (bed a L A).card = L.card + A.card * Fintype.card G := by
  have hd : Disjoint ({a} ×ˢ L) (A ×ˢ (univ : Finset G)) := by
    simp [disjoint_left,ha]
  rw [bed,card_union_of_disjoint hd]
  simp

lemma bed_del {a : ZMod p} (L : Finset G) {A : Finset (ZMod p)} (ha : a ∉ A) (y : G) :
    (bed a L A).erase (a,y) = bed a (L.erase y) A := by
  ext ⟨b,z⟩
  by_cases h : b = a <;> simp [mem_bed,h,ha] <;> tauto

lemma bed_start {a : ZMod p} {A : Finset (ZMod p)} (ha : a ∈ A) (y : G) :
    (A ×ˢ (univ : Finset G)).erase (a,y) = bed a (univ.erase y) (A.erase a) := by
  ext ⟨b,z⟩
  by_cases h : b = a <;> simp [mem_bed,h,ha]

lemma bed_rank (o : OrderSign G) {a : ZMod p} {L : Finset G}
    {A : Finset (ZMod p)} (ha : a ∉ A) (y : G) :
    pos (lex p o) (bed a L A) (a,y) =
      pos o L y + pos (axis p) A a * Fintype.card G := by
  have he : (bed a L A).filter (fun w => (lex p o).lt w (a,y)) =
      bed a (L.filter (fun z => o.lt z y)) (A.filter (fun b => (axis p).lt b a)) := by
    ext ⟨b,z⟩
    rw [mem_filter,mem_bed,mem_bed,mem_filter,mem_filter]
    by_cases h : b = a <;> simp [lex,axis,h,ha]
  unfold pos
  rw [he,bed_card _ (by simp [ha])]

lemma slab_rank (o : OrderSign G) {a : ZMod p} {A : Finset (ZMod p)}
    (ha : a ∈ A) (y : G) :
    pos (lex p o) (A ×ˢ univ) (a,y) =
      pos o univ y + pos (axis p) A a * Fintype.card G := by
  have he : (A ×ˢ (univ : Finset G)).filter (fun w => (lex p o).lt w (a,y)) =
      bed a (univ.filter (fun z => o.lt z y)) (A.filter (fun b => (axis p).lt b a)) := by
    ext ⟨b,z⟩
    rw [mem_filter,mem_bed,mem_filter,mem_filter]
    by_cases h : b = a <;> simp [lex,axis,h,ha]
  unfold pos
  rw [he,bed_card _ (by simp [(axis p).diag])]

def Par (p : ℕ) (G : Type) [Fintype G] := p = 2 ∨ Odd (Fintype.card G)

lemma Par.red [CharP R p] (h : Par p G) : (-1:R)^Fintype.card G = -1 := by
  rcases h with h|h
  · rw [minus_two h,one_pow]
  exact h.neg_one_pow

lemma Par.triv [CharP R p] (h : Par p G) {n : ℕ} (hn : n+1 = Fintype.card G) :
    (-1:R)^n = 1 := by
  have hm := h.red (R := R)
  rw [← hn,pow_succ,mul_neg_one,neg_inj] at hm
  exact hm

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [Ring R] [DecidableEq G] [Fintype G]
variable {o : OrderSign G} {B : G → G → R}
variable {p : ℕ} [Fact p.Prime]

lemma sign_op {X : Type} (w : OrderSign X) (S : Finset X) (x : X)
    (f : ℕ → R) (i : ℕ) : (sg w S x : Op R) f i = sg w S x * f i := by
  unfold sg
  rcases Nat.even_or_odd (pos w S x) with h|h <;>
    simp [h.neg_one_pow,Module.End.one_apply]

lemma roll (a : ZMod p) (x : G) {S : Finset (ZMod p × G)} (hn : S.Nonempty)
    (f : ℕ → R) (i : ℕ) :
    (walk (lex p o) (braid p B) (a,x) S) f i =
      ∑ v ∈ S, sg (lex p o) S v * (braid p B (a,x) v (walk (lex p o) (braid p B) v (S.erase v) f)) i := by
  rw [walk_sum _ _ _ hn,LinearMap.sum_apply,Finset.sum_apply]
  simp only [Module.End.mul_apply,sign_op]

lemma move_val (a b : ZMod p) (x y : G) (f : ℕ → R) (i : ℕ) :
    braid p B (a,x) (b,y) f i =
      (if x = y then edge i a b * f (i+1) else 0) +
      (if a = b then (-1)^i * B x y * f i else 0) := by
  rw [braid_eq,LinearMap.add_apply,Pi.add_apply]
  split_ifs <;> simp only [hop_val,hold_val,LinearMap.zero_apply,Pi.zero_apply]

lemma vanish (o : OrderSign G) (B : G → G → R) {a : ZMod p} (x : G)
    {S : Finset (ZMod p × G)} {A : Finset (ZMod p)} (ha : a ∉ A)
    (hs : ∀ b ∈ A, ∃ y, (b,y) ∈ S)
    (f : ℕ → R) (i : ℕ) (hf : ∀ j, i + A.card ≤ j → f j = 0) :
    walk (lex p o) (braid p B) (a,x) S f i = 0 := by
  induction S using Finset.strongInductionOn generalizing a x A i with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · have he : A = ∅ := by
        by_contra h
        obtain ⟨b,hb⟩ := nonempty_iff_ne_empty.mpr h
        simpa using hs b hb
      rw [walk_nil,Module.End.one_apply, hf _ (by simp [he])]
    rw [roll a x hn]
    apply sum_eq_zero
    rintro ⟨b,y⟩ hb
    have nh (c : ZMod p) (hc : c ∈ A.erase b) : ∃ z, (c,z) ∈ S.erase (b,y) := by
      obtain ⟨z,hz⟩ := hs c (mem_erase.mp hc).2
      exact ⟨z,mem_erase.mpr ⟨by simp [(mem_erase.mp hc).1],hz⟩⟩
    have hit : walk (lex p o) (braid p B) (b,y) (S.erase (b,y)) f (i+1) = 0 := by
      apply ih _ (erase_ssubset hb) _ (notMem_erase _ _) nh
      intro j hj; apply hf
      by_cases he : b ∈ A
      · have := card_erase_add_one he; omega
      rw [erase_eq_of_notMem he] at hj
      omega
    rw [move_val,hit,mul_zero,ite_self,zero_add]
    by_cases he : a = b
    · subst b
      rw [erase_eq_of_notMem ha] at nh
      rw [if_pos rfl,ih _ (erase_ssubset hb) _ ha nh _ hf,mul_zero,mul_zero]
    rw [if_neg he,mul_zero]

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [Ring R] [DecidableEq G] [Fintype G]
variable {o : OrderSign G} {B : G → G → R}
variable {p : ℕ} [Fact p.Prime]

def twist (i : ℕ) (A : Finset (ZMod p)) (a : ZMod p) : R :=
  sg (axis p) A a * (-1)^i

lemma tw_alt (i : ℕ) (A : Finset (ZMod p)) (a : ZMod p) :
    twist i A a = (1:R) ∨ twist i A a = (-1:R) := by
  rcases sg_alt (R := R) (axis p) A a with he|he <;>
    rcases Nat.even_or_odd i with h|h <;> simp [twist,he,h.neg_one_pow]

lemma tw_erase [CharP R p] (i : ℕ) (A : Finset (ZMod p)) (a : ZMod p)
    (h : Par p G) (x : G) : (twist i A a : R)^((univ : Finset G).erase x).card = 1 := by
  rcases tw_alt (R := R) i A a with he|he
  · rw [he,one_pow]
  rw [he]
  exact h.triv (by rw [card_erase_add_one (mem_univ _),card_univ])

lemma twist_in {S : Finset G} {y : G} (hy : y ∈ S)
    (i : ℕ) (A : Finset (ZMod p)) (a : ZMod p) (o : OrderSign G)
    (u v z : R) :
    (sg o S y * sg (axis p) A a) *
        ((-1)^i * u * ((twist i A a)^(S.erase y).card * v * z)) =
      (twist i A a)^S.card * (sg o S y * u * v) * z := by
  have pow : ∀ n, Commute u ((twist i A a : R)^n) := by
    apply Commute.pow_right
    rcases tw_alt (R := R) i A a with h|h <;> rw [h] <;> simp
  let t : R := twist i A a
  have e1 : Commute (sg o S y) (t ^ S.card) := sg_comm ..
  have e2 : t ^ S.card = t * (t ^ (S.erase y).card) := by
    rw [card_erase_of_mem hy,← pow_succ', Nat.sub_add_cancel (card_pos.mpr ⟨y,hy⟩)]
  have hx : t ^ S.card * (sg o S y * u * v) * z = sg o S y * (t^S.card * (u * v * z)) := by
    rw [← mul_assoc,← mul_assoc,← e1.eq]
    simp only [mul_assoc]
  rw [hx,e2]
  simp only [mul_assoc,← mul_assoc u ((twist i A a) ^ (S.erase y).card), (pow _).eq]
  simp only [t,twist,mul_assoc]

lemma twist_out (i : ℕ) (a b : ZMod p) (A : Finset (ZMod p)) (o : OrderSign G) (x : G)
    (D T z : R) (he : sg o univ x * D = T) :
    (sg o univ x * sg (axis p) A b) *
        (edge i a b * (D * (out (i+1) b (A.erase b) * z))) =
      (sg (axis p) A b * edge i a b * out (i+1) b (A.erase b)) * (T * z) := by
  rw [← he]
  have hh (w : R) : Commute (sg (axis p) A b * edge i a b * out (i+1) b (A.erase b)) w :=
    Commute.mul_left (Commute.mul_left (sg_comm ..) (edge_comm ..)) (out_comm ..)
  rw [← mul_assoc _ (sg o univ x * D), (hh _).eq, mul_assoc (sg o univ x)]
  simp only [mul_assoc]
  rw [← mul_assoc D (sg ..), ← sg_comm, mul_assoc (sg ..) D, ← mul_assoc D (edge ..), ← edge_comm]
  simp only [mul_assoc]

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [Ring R] [DecidableEq G] [Fintype G]
variable {o : OrderSign G} {B : G → G → R}
variable {p : ℕ} [Fact p.Prime]

lemma cannot_depart (o : OrderSign G) (B : G → G → R) {a b : ZMod p} {A : Finset (ZMod p)}
    (ha : a ∉ A) (hb : b ∈ A) {L : Finset G} (hl : L.Nonempty)
    (x y : G) (f : ℕ → R) (i : ℕ) (hf : ∀ j, i + A.card < j → f j = 0) :
    braid p B (a,x) (b,y) (walk (lex p o) (braid p B) (b,y) ((bed a L A).erase (b,y)) f) i = 0 := by
  have ne : a ≠ b := by rintro rfl; contradiction
  rw [move_val,if_neg ne,add_zero]
  split
  · have ht (c) (hc : c ∈ insert a (A.erase b)) : ∃ z, (c,z) ∈ (bed a L A).erase (b,y) := by
      obtain ⟨z,hz⟩ := hl
      rcases mem_insert.mp hc with rfl|h
      · exact ⟨z,by simp [ne,hz]⟩
      exact ⟨z,by simp [(mem_erase.mp h).1, (mem_erase.mp h).2]⟩
    rw [vanish _ _ _ (show b ∉ insert a (A.erase b) by simp [ne.symm]) ht _ _ (by
      rw [card_insert_of_notMem (by simp [ha]),card_erase_add_one hb]
      intro j hj; apply hf; omega), mul_zero]
  rfl

lemma inside (o : OrderSign G) (B : G → G → R) {a : ZMod p} {A : Finset (ZMod p)}
    (ha : a ∉ A) {L : Finset G} (hl : L.Nonempty)
    (x : G) (hx : x ∉ L) (f : ℕ → R) (i : ℕ) (hf : ∀ j, i + A.card < j → f j = 0) :
    (walk (lex p o) (braid p B) (a,x) (bed a L A)) f i =
      ∑ y ∈ L, sg (lex p o) (bed a L A) (a,y) * ((-1)^i * B x y *
        (walk (lex p o) (braid p B) (a,y) (bed a (L.erase y) A) f i)) := by
  have hn : (bed a L A).Nonempty := by
    obtain ⟨y,hy⟩ := hl
    exact ⟨(a,y),by simp [hy]⟩
  rw [roll a x hn]
  have hd : Disjoint ({a} ×ˢ L) (A ×ˢ (univ : Finset G)) := by simp [disjoint_left,ha]
  nth_rw 1 [bed]
  rw [sum_union hd]
  have hz : ∀ z ∈ A ×ˢ (univ : Finset G),
      sg (lex p o) (bed a L A) z *
        braid p B (a,x) z (walk (lex p o) (braid p B) z ((bed a L A).erase z) f) i = 0 := by
    rintro ⟨b,y⟩ hb
    rw [cannot_depart _ _ ha (mem_product.mp hb).1 hl _ _ _ _ hf,mul_zero]
  rw [sum_eq_zero hz,add_zero,sum_product,sum_singleton]
  apply sum_congr rfl
  intro y hy
  have ne : x ≠ y := by rintro rfl; contradiction
  rw [bed_del L ha,move_val,if_neg ne,zero_add,if_pos rfl]

lemma outside (o : OrderSign G) (B : G → G → R) {a : ZMod p} {A : Finset (ZMod p)}
    (ha : a ∉ A) (hn : A.Nonempty) (x : G) (f : ℕ → R) (i : ℕ) :
    (walk (lex p o) (braid p B) (a,x) (bed a ∅ A)) f i =
      ∑ b ∈ A, sg (lex p o) (A ×ˢ univ) (b,x) * (edge i a b *
        (walk (lex p o) (braid p B) (b,x) (bed b (univ.erase x) (A.erase b)) f (i+1))) := by
  have hh : (A ×ˢ (univ : Finset G)).Nonempty := hn.product ⟨x,mem_univ _⟩
  rw [bed_empty,roll a x hh,sum_product]
  apply sum_congr rfl
  intro b hb
  have ne : a ≠ b := by rintro rfl; contradiction
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · rw [move_val,bed_start hb,if_neg ne,if_pos rfl,add_zero]
  intro y _ hy
  rw [move_val,if_neg ne,if_neg (Ne.symm hy),add_zero,mul_zero]

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [Ring R] [DecidableEq G] [Fintype G]
variable {o : OrderSign G} {B : G → G → R}
variable {p : ℕ} [Fact p.Prime]

variable [CharP R p] [AddCommGroup G]

lemma bed_sign (h : Par p G) {a : ZMod p} {A : Finset (ZMod p)} (ha : a ∉ A)
    (o : OrderSign G) (L : Finset G) (x : G) :
    (sg (lex p o) (bed a L A) (a,x) : R) = sg o L x * sg (axis p) A a := by
  unfold sg
  rw [bed_rank o ha,pow_add,Nat.mul_comm, pow_mul,h.red]

lemma slab_sign (h : Par p G) {a : ZMod p} {A : Finset (ZMod p)} (ha : a ∈ A)
    (o : OrderSign G) (x : G) :
    (sg (lex p o) (A ×ˢ univ) (a,x) : R) = sg o univ x * sg (axis p) A a := by
  unfold sg
  rw [slab_rank o ha,pow_add,Nat.mul_comm, pow_mul,h.red]

set_option maxHeartbeats 1000000 in
lemma compute (h : Regular p o B) (hc : Par p G)
    {a : ZMod p} {A : Finset (ZMod p)} (ha : a ∉ A) (x : G) {L : Finset G}
    (hx : x ∉ L) (f : ℕ → R) (i : ℕ) (hf : ∀ j, i + A.card < j → f j = 0) :
    walk (lex p o) (braid p B) (a,x) (bed a L A) f i =
      twist i A a ^ L.card * walk o B x L *
        (out i a A * ((tour o B 0)^A.card * f (i+A.card))) := by
  induction A using Finset.strongInductionOn generalizing a x L i with
  | _ A ih =>
    induction L using Finset.strongInductionOn generalizing x with
    | _ L il =>
      rcases L.eq_empty_or_nonempty with rfl|hl
      · rcases A.eq_empty_or_nonempty with rfl|hn
        · simp [Module.End.one_apply]
        rw [outside _ _ ha hn,card_empty,pow_zero,walk_nil,one_mul,one_mul,
          out_sum i a hn, Finset.sum_mul]
        apply sum_congr rfl
        intro b hb
        have hi : i+1+(A.erase b).card = i+A.card := by
          have := card_erase_add_one hb
          omega
        have hv := ih _ (erase_ssubset hb) (notMem_erase _ _) x (notMem_erase _ univ) (i+1)
          (fun j hj => hf _ (hi ▸ hj))
        rw [hv,tw_erase _ _ _ hc,one_mul,hi,slab_sign hc hb]
        have hp : (tour o B 0)^A.card = (tour o B 0) * (tour o B 0)^(A.erase b).card := by
          rw [← pow_succ',card_erase_add_one hb]
        rw [hp,mul_assoc (tour o B 0)]
        exact twist_out i a b A o x _ _ _ (h.constant x)
      rw [inside _ _ ha hl x hx _ _ hf,walk_sum _ _ _ hl,Finset.mul_sum,Finset.sum_mul]
      apply sum_congr rfl
      intro y hy
      rw [il _ (erase_ssubset hy) y (notMem_erase _ _),bed_sign hc ha]
      exact twist_in hy .. 

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [Ring R] [DecidableEq G] [Fintype G]
variable {o : OrderSign G} {B : G → G → R}
variable {p : ℕ} [Fact p.Prime]

variable [AddCommGroup G]

lemma turn (o : OrderSign G) (B : G → G → R) {f : ℕ → R} {i : ℕ}
    (hf : ∀ j, i + (p-1) ≤ j → f j = 0) :
    (tour (lex p o) (braid p B) 0) f i = 0 := by
  rw [tour,Module.End.mul_apply,sign_op]
  have hs (b : ZMod p) (hb : b ∈ univ.erase 0) :
      ∃ y, (b,y) ∈ (univ : Finset (ZMod p × G)).erase 0 :=
    ⟨0,by simp [Prod.mk.injEq,(mem_erase.mp hb).1,Prod.ext_iff]⟩
  have hz := vanish (a := (0:ZMod p)) o B 0 (notMem_erase _ _) hs f i
    (by simpa [card_erase_of_mem,ZMod.card] using hf)
  exact mul_eq_zero_of_right _ hz

variable [CharP R p]

lemma stack (h : Regular p o B) (hc : Par p G)
    (f : ℕ → R) (i : ℕ) (hi : p = 2 ∨ i % 2 = 0)
    (hf : ∀ j, i + (p-1) < j → f j = 0) :
    (tour (lex p o) (braid p B) 0) f i =
      (((p-1)/2).factorial : R) * (tour o B 0)^p * f (i+(p-1)) := by
  have he : (sg (axis p) univ 0 : R) = 1 := by
    simp [sg,pos,axis]
  have nn := (Fact.out : p.Prime).pos
  rw [tour,Module.End.mul_apply,sign_op, show (0:ZMod p × G) = (0,0) by rfl,
    ← univ_product_univ, slab_sign hc (mem_univ _),he,mul_one,bed_start (mem_univ _),
    compute h hc (notMem_erase _ _) 0 (notMem_erase _ _) f i (by
      simpa [card_erase_of_mem,ZMod.card] using hf),
    tw_erase _ _ _ hc,one_mul,out_zero i hi,
    card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  rw [← mul_assoc,← tour,← mul_assoc,← (Nat.cast_commute _ (tour o B 0)).eq,
    mul_assoc _ (tour o B 0),← mul_assoc (tour o B 0),
    ← pow_succ', Nat.sub_add_cancel nn,mul_assoc]

lemma cascade (h : Regular p o B) (hc : Par p G) (n : ℕ)
    (f : ℕ → R) (hf : ∀ j, n*(p-1) < j → f j = 0) :
    ((tour (lex p o) (braid p B) 0)^n) f 0 =
      ((((p-1)/2).factorial : R) * (tour o B 0)^p)^n * f (n*(p-1)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h1 (j : ℕ) (hj : n*(p-1) < j) : (tour (lex p o) (braid p B) 0) f j = 0 :=
      turn o B (by intro k hk; apply hf; rw [Nat.succ_mul]; omega)
    have h2 : p = 2 ∨ n*(p-1) % 2 = 0 := by
      rcases (Fact.out : Nat.Prime p).eq_two_or_odd with h2|h2
      · exact Or.inl h2
      right
      rw [Nat.mul_mod,show (p-1) % 2 = 0 from by omega,mul_zero]; simp
    rw [pow_succ,Module.End.mul_apply,ih _ h1,stack h hc f _ h2 (by
      simpa only [Nat.succ_mul] using hf),Nat.succ_mul,pow_succ]
    simp only [mul_assoc]

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [Ring R] [DecidableEq G] [Fintype G]
variable {o : OrderSign G} {B : G → G → R}
variable {p : ℕ} [Fact p.Prime]

lemma rise [CharP R p] [AddCommGroup G] (h : Regular p o B) (hc : Par p G) :
    Regular p (lex p o) (braid p B) := by
  refine ⟨h.toCycle.braid _, ?_,braid_shift h,?_⟩
  · intro g
    ext
    · simp [nsmul_eq_mul,CharP.cast_eq_zero (ZMod p) p]
    simp [h.period]
  intro n hn
  let f : ℕ → R := fun k => if k = n * (p-1) then 1 else 0
  have hm := cascade h hc n f (by intro j hj; simp [f,ne_of_gt hj])
  rw [hn,LinearMap.zero_apply,Pi.zero_apply,
    (Nat.cast_commute _ _).mul_pow,← pow_mul,show f (n*(p-1)) = 1 by simp [f],mul_one] at hm
  exact h.top (p*n) ((unit_out (p := p) (R := R) |>.pow n).mul_left_cancel
    (hm.symm.trans (mul_zero _).symm))

def Generates {G : Type} [AddCommGroup G] (A : Finset G) : Prop :=
  0 ∈ A ∧ ∀ P : G → Prop, P 0 → (∀ x a, a ∈ A → P x → P (x+a)) → ∀ y, P y

def next {G : Type} [AddCommGroup G] [DecidableEq G] (p : ℕ) [Fact p.Prime] (A : Finset G) :
    Finset (ZMod p × G) :=
  insert (1,0) (A.image (fun a => (0,a)))

lemma next_gen [AddCommGroup G] {A : Finset G} (hg : Generates A) :
    Generates (next p A) := by
  constructor
  · exact mem_insert_of_mem (mem_image.mpr ⟨0,hg.1,rfl⟩)
  intro P hz hadd y
  have h1 (x : G) : P (0,x) := by
    refine hg.2 (fun a => P (0,a)) hz ?_ x
    intro u v hv hu
    simpa only [Prod.mk_add_mk,zero_add] using
      hadd (0,u) (0,v) (mem_insert_of_mem (mem_image.mpr ⟨v,hv,rfl⟩)) hu
  have h2 (n : ℕ) : P (n,y.2) := by
    induction n with
    | zero => simpa using h1 y.2
    | succ n ih =>
      simpa only [Prod.mk_add_mk,Nat.cast_succ,add_zero] using
        hadd (n,y.2) (1,0) (mem_insert_self ..) ih
  simpa using h2 y.1.val

structure FrameData (p a : ℕ) where
  G : Type
  [group : AddCommGroup G]
  [ft : Fintype G]
  [de : DecidableEq G]
  R : Type
  [ring : Ring R]
  [ch : CharP R p]
  [nt : Nontrivial R]
  o : OrderSign G
  B : G → G → R
  reg : Regular p o B
  size : Fintype.card G = p^a
  A : Finset G
  gen : Generates A
  small : A.card ≤ a+1

def trivialSign : OrderSign Unit where
  lt _ _ := False
  diag _ := id
  flip := by intros x y h; exact (h (Subsingleton.elim _ _)).elim

def basic (p : ℕ) [Fact p.Prime] : FrameData p 0 where
  G := Unit
  R := ZMod p
  o := trivialSign
  B := fun _ _ => 0
  reg := by
    refine ⟨⟨by simp,by simp,by simp⟩, fun _ => Subsingleton.elim _ _, by simp, ?_⟩
    intro n
    have hu : (univ : Finset Unit) = {0} := by ext x; simp
    simp [tour,hu,sg,pos,trivialSign]
  size := by simp
  A := {0}
  gen := by simp [Generates]; intros P h y; cases y; exact h
  small := by simp

def enlarge {a : ℕ} (s : FrameData p a) : FrameData p (a+1) :=
  letI := s.group
  letI := s.ft
  letI := s.de
  letI := s.ring
  letI := s.ch
  letI := s.nt
  letI := op_char (p := p) (R := s.R)
  { G := ZMod p × s.G
    R := Op s.R
    o := lex p s.o
    B := braid p s.B
    reg := rise s.reg (by
      rcases (Fact.out : p.Prime).eq_two_or_odd with he|he
      · exact Or.inl he
      exact Or.inr (s.size.symm ▸ (Nat.odd_iff.mpr he).pow))
    size := by rw [Fintype.card_prod,ZMod.card,s.size,pow_succ']
    A := next p s.A
    gen := next_gen s.gen
    small := by
      exact (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans s.small) _) }

def system (p : ℕ) [Fact p.Prime] : (a : ℕ) → FrameData p a
  | 0 => basic p
  | a+1 => enlarge (system p a)

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {I G R : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]

open Function

def Bal (W : (I → G) → R) : Prop := ∀ q i, ∑ c, W (update q i c) = 0

def InvW (W : (I → G) → R) : Prop := ∀ q c, W (fun i => q i + c) = W q

def fixed (a : I) : Finset (I → G) := univ.filter (fun q => q a = 0)

@[simp] lemma in_fixed {a : I} {q : I → G} : q ∈ fixed a ↔ q a = 0 := by simp [fixed]

def test (J W : (I → G) → R) (a : I) := ∑ q ∈ fixed a, J q * W q

lemma test_move {J W : (I → G) → R} (hJ : InvW J) (hW : InvW W) (a b : I) :
    test J W a = test J W b := by
  let sh := fun c (q : I → G) (i : I) => q i + -q c
  have hi (j k : I) (q : I → G) (hq : q ∈ fixed j) : sh j (sh k q) = q := by
    funext l
    simp [sh,in_fixed.mp hq]
  unfold test
  exact sum_bij' (fun q _ => sh b q) (fun q _ => sh a q)
    (fun q _ => in_fixed.mpr (add_neg_cancel _)) (fun q _ => in_fixed.mpr (add_neg_cancel _))
    (fun q h => hi a b q h) (fun q h => hi b a q h)
    (fun q _ => (congrArg₂ (· * ·) (hJ q (-q b)) (hW q (-q b))).symm)

lemma vanish_fiber (i : I) (A : Finset (I → G))
    (hi : ∀ q c, update q i c ∈ A ↔ q ∈ A)
    (u : (I → G) → R) (hu : ∀ q, ∑ c, u (update q i c) = 0) :
    ∑ q ∈ A, u q = 0 := by
  let T := A.filter fun q => q i = 0
  let f := fun t : (I → G) × G => update t.1 i t.2
  rw [← sum_bij' (s := T ×ˢ (univ : Finset G)) (fun p _ => f p)
      (fun q _ => (update q i 0,q i)) _ _ _ _ (fun _ _ => rfl :
        ∀ p (_ : p ∈ T ×ˢ (univ : Finset G)), u (f p) = u (f p))]
  · simp [sum_product,f,hu]
  · rintro ⟨q,c⟩ hp
    exact (hi _ _).mpr (mem_filter.mp (mem_product.mp hp).1).1
  · intro q hq
    simp [T,hi,hq]
  · rintro ⟨q,c⟩ hp
    have hq : q i = 0 := (mem_filter.mp (mem_product.mp hp).1).2
    simp [f,hq]
  · intro q _
    simp [f]

def orbit (W : (I → G) → R) (q : I → G) := ∑ c : G, W (fun i => q i + c)

lemma orbit_inv (W : (I → G) → R) : InvW (orbit W) := by
  intro q c
  simp only [orbit,add_assoc]
  exact Equiv.sum_comp (Equiv.addLeft c) (fun d : G => W (fun i => q i + d))

lemma orbit_bal {W : (I → G) → R} (hw : Bal W) : Bal (orbit W) := by
  intro q i
  simp only [orbit]
  rw [sum_comm]
  apply sum_eq_zero
  intro c _
  have he (d : G) : (fun j => update q i d j + c) = update (fun j => q j+c) i (d+c) := by
    funext j
    by_cases h : j = i <;> simp [h]
  simp_rw [he]
  exact (Equiv.sum_comp (Equiv.addRight c) (fun d => W (update (fun j => q j+c) i d))).trans (hw _ _)

lemma orbit_sum {J : (I → G) → R} (hj : InvW J) (W : (I → G) → R) (a : I) :
    test J (orbit W) a = ∑ q, J q * W q := by
  unfold test orbit
  simp_rw [Finset.mul_sum]
  rw [← sum_product']
  refine sum_bij' (fun t _ i => t.1 i + t.2) (fun q _ => ((fun i => q i + -q a),q a))
    (fun _ _ => mem_univ _) (fun q _ => mem_product.mpr ⟨in_fixed.mpr (add_neg_cancel _),mem_univ _⟩)
    ?_ ?_ ?_
  · rintro ⟨q,c⟩ h
    have hq : q a = 0 := in_fixed.mp (mem_product.mp h).1
    simp [hq]
  · intro q _; simp
  · rintro ⟨q,c⟩ _
    simp [hj q c]

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {I G R : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]

open Function

def rim (r s x : G) : R := (if x = r then 1 else 0) - (if x = s then 1 else 0)

lemma rim_sum (r s : G) : ∑ x, (rim r s x : R) = 0 := by
  simp [rim,sum_sub_distrib]

lemma rim_cases {r s x : G} (h : (rim r s x : R) ≠ 0) : x = r ∨ x = s := by
  by_contra! he
  simp [rim,he.1,he.2] at h

def patchAt (q : I → G) (i j : I) (d : G) := update (update q i 0) j d

def tile (W : (I → G) → R) (i j : I) (d u m : G) (q : I → G) :=
  rim 0 u (q i) * rim d m (q j) * W (patchAt q i j d)

lemma tile_bal {W : (I → G) → R} (hw : Bal W) {i j : I} (h : i ≠ j) (d u m : G) :
    Bal (tile W i j d u m) := by
  intro q k
  by_cases he : k = i
  · subst k
    simp only [tile,patchAt,update_self,update_of_ne h.symm,update_idem,← Finset.sum_mul,
      rim_sum,zero_mul]
  by_cases he' : k = j
  · subst k
    simp only [tile,patchAt,update_self,update_of_ne h,update_comm h.symm,update_idem,
      ← Finset.sum_mul,← Finset.mul_sum,rim_sum,mul_zero,zero_mul]
  have hm (c : G) : patchAt (update q k c) i j d = update (patchAt q i j d) k c := by
    rw [patchAt,patchAt,update_comm he,update_comm he']
  simp only [tile,update_of_ne (Ne.symm he),update_of_ne (Ne.symm he'),hm,← Finset.mul_sum,hw _ k,mul_zero]

lemma tile_ne {W : (I → G) → R} {q : I → G} {i j : I} {d u m : G} (ht : tile W i j d u m q ≠ 0) :
    (q i = 0 ∨ q i = u) ∧ (q j = d ∨ q j = m) ∧ W (patchAt q i j d) ≠ 0 := by
  exact ⟨rim_cases (R := R) (fun e => ht (by simp [tile,e])),
    rim_cases (R := R) (fun e => ht (by simp [tile,e])),
    fun e => ht (by simp [tile,e])⟩

lemma tile_orbit {W : (I → G) → R} (hw : InvW W) {i j : I} (hij : i ≠ j)
    {q : I → G} {d u m : G} (hu : u ≠ 0) (hm : m ≠ d) (hu' : m-u ≠ d)
    (hq : q j - q i = d) : orbit (tile W i j d u m) q = W q := by
  have he : q j + -q i = d := by rwa [← sub_eq_add_neg]
  unfold orbit
  rw [sum_eq_single_of_mem (-q i) (mem_univ _)]
  · have hv : patchAt (fun t => q t + -q i) i j d = (fun t => q t + -q i) := by
      unfold patchAt
      rw [show update (fun t => q t + -q i) i 0 = (fun t => q t + -q i) from
        (show (fun t => q t + -q i) i = 0 from add_neg_cancel _).symm ▸ update_eq_self ..]
      rw [← he]
      exact update_eq_self ..
    simp only [tile,hv,add_neg_cancel,he,hw q (-q i),rim,if_true,if_neg hu.symm,if_neg hm.symm,
      sub_zero,one_mul]
  intro c _ hc
  by_contra hn
  obtain ⟨hi,hj,_⟩ := tile_ne hn
  rcases hi with hi|hi
  · exact hc (eq_neg_of_add_eq_zero_right hi)
  have ht : q j+c-(q i+c) = d := by simpa using hq
  rw [hi] at ht
  rcases hj with hj|hj
  · rw [hj] at ht; exact hu (sub_eq_self.mp ht)
  rw [hj] at ht; exact hu' ht

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {I G R : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]

structure Law (J : (I → G) → R) : Prop where
  inv : InvW J
  flat : ∀ W, Bal W → ∑ q, J q * W q = 0

def Witness (J : (I → G) → R) (a : I) (P : (I → G) → Prop) : Prop :=
  ∃ W, Bal W ∧ InvW W ∧ test J W a ≠ 0 ∧ ∀ q, W q ≠ 0 → P q

def FreeAt (P : (I → G) → Prop) (i j : I) : Prop :=
  ∀ q r c, (∀ k, k ≠ i → k ≠ j → r k = q k + c) → P r → P q

variable {J : (I → G) → R} {a i j : I} {P : (I → G) → Prop}

lemma shrink (hj : Law J) (hij : i ≠ j) (hp : FreeAt P i j)
    (b u v : G) (S : Finset G) (hb : b ∈ S) (hu : b + u ∈ S) (hv : b + v ∈ S)
    (h : Witness J a (fun q => P q ∧ q j - q i ∈ insert (b+u+v) S)) :
    Witness J a (fun q => P q ∧ q j - q i ∈ S) := by
  let d := b+u+v
  let m := b+u
  by_cases hd : d ∈ S
  · rw [insert_eq_of_mem hd] at h; exact h
  have hm : m-u ∈ S := by simpa [m]
  have hd' : d-u ∈ S := by simpa [d,add_right_comm b u v]
  have nu : u ≠ 0 := by intro he; exact hd (by simpa [d,he])
  have nm : m ≠ d := by intro he; exact hd (he ▸ hu)
  have nw : m-u ≠ d := by intro he; exact hd (he ▸ hm)
  obtain ⟨W,hw,hi,ht,hq⟩ := h
  let Z := tile W i j d u m
  let U := orbit Z
  have hz : Bal Z := tile_bal hw hij _ _ _
  refine ⟨fun q => W q - U q,?_,?_,?_,?_⟩
  · intro q k
    rw [sum_sub_distrib,hw q k,orbit_bal hz q k,sub_zero]
  · intro q c
    exact congrArg₂ (· - ·) (hi q c) (orbit_inv Z q c)
  · have he : test J U a = 0 := (orbit_sum hj.inv Z a).trans (hj.flat _ hz)
    simpa only [test,mul_sub,sum_sub_distrib, show (∑ q ∈ fixed a, J q * U q) = 0 from he,sub_zero]
      using ht
  intro q hne
  change W q - U q ≠ 0 at hne
  have diff : q j - q i ≠ d := by
    intro e
    exact hne (sub_eq_zero.mpr (tile_orbit hi hij nu nm nw e).symm)
  by_cases hw' : W q = 0
  · have ht' : U q ≠ 0 := by intro e; exact hne (by rw [hw',e,sub_zero])
    obtain ⟨c,_,hc⟩ := exists_ne_zero_of_sum_ne_zero ht'
    obtain ⟨e1,e2,hz'⟩ := tile_ne hc
    refine ⟨hp q _ c ?_ (hq _ hz').1,?_⟩
    · intro k hk hl
      simp [patchAt,Function.update_of_ne hk,Function.update_of_ne hl]
    have ee : q j+c-(q i+c) = q j-q i := by simp
    rw [← ee]
    change q i+c = 0 ∨ q i+c = u at e1
    change q j+c = d ∨ q j+c = m at e2
    rcases e1 with e1|e1 <;> rcases e2 with e2|e2 <;> rw [e1,e2]
    · exact False.elim (diff (by rw [← ee,e1,e2,sub_zero]))
    · rw [sub_zero]; exact hu
    · exact hd'
    exact hm
  exact ⟨(hq _ hw').1,(mem_insert.mp (hq _ hw').2).resolve_left diff⟩

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {I G R : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]

variable {J : (I → G) → R} {a i j : I} {P : (I → G) → Prop}

lemma Witness.imply {Q : (I → G) → Prop} (h : Witness J a P) (h' : ∀ q, P q → Q q) :
    Witness J a Q := by
  obtain ⟨W,hw,hi,ht,hq⟩ := h
  exact ⟨W,hw,hi,ht,fun q h => h' q (hq _ h)⟩

lemma restrict_pair (hj : Law J) (hij : i ≠ j) (hp : FreeAt P i j)
    {A : Finset G} (ha : Generates A) (b : G) (h : Witness J a P) :
    Witness J a (fun q => P q ∧ q j - q i - b ∈ A) := by
  have core (S : Finset G) (hs : ∀ u ∈ A, b+u ∈ S) :
      Witness J a (fun q => P q ∧ q j - q i ∈ S) := by
    revert hs
    refine Finset.strongDownwardInductionOn (n := Fintype.card G) S ?_ (card_le_univ _)
    · intro S ih _ hs
      have hb : b ∈ S := by simpa using hs 0 ha.1
      by_cases hc : ∀ u v, b+u ∈ S → v ∈ A → b+u+v ∈ S
      · have hu (u : G) : b+u ∈ S :=
          ha.2 (fun x => b+x ∈ S) (by simpa) (fun x y hy hx => by rw [← add_assoc]; exact hc x y hx hy) u
        refine h.imply fun q hq => ⟨hq,?_⟩
        simpa using hu (q j - q i - b)
      push Not at hc
      obtain ⟨u,v,hu,hv,hd⟩ := hc
      refine shrink hj hij hp b u v S hb hu (hs _ hv) (ih (card_le_univ _) (ssubset_insert hd) ?_)
      exact fun x hx => mem_insert_of_mem (hs _ hx)

  refine (core (A.image (fun x => b+x)) (fun x hx => mem_image_of_mem _ hx)).imply ?_
  rintro q ⟨hq,he⟩
  obtain ⟨x,hx,he⟩ := mem_image.mp he
  exact ⟨hq,by rw [← he,add_sub_cancel_left]; exact hx⟩

lemma restrict_pairs {D : Type} [Fintype D] (e : D × Bool ↪ I)
    (hj : Law J) {A : Finset G} (ha : Generates A)
    (h : Witness J a (fun _ => True)) (b : D → G) (S : Finset D) :
    Witness J a (fun q => ∀ k ∈ S, q (e (k,true)) - q (e (k,false)) - b k ∈ A) := by
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert k S hk ih =>
    have hn : e (k,false) ≠ e (k,true) := e.injective.ne (by simp)
    apply (restrict_pair hj hn _ ha (b k) ih).imply
    · intro q hq l hl
      rcases mem_insert.mp hl with rfl|hl
      · exact hq.2
      exact hq.1 _ hl
    intro q r c he hp l hl
    have hne : l ≠ k := by rintro rfl; contradiction
    have hm (t : Bool) : r (e (l,t)) = q (e (l,t)) + c :=
      he _ (e.injective.ne (by simp [hne])) (e.injective.ne (by simp [hne]))
    simpa [hm] using hp l hl

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {I G R : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]

theorem quota {J : (I → G) → R} {a : I} (hj : Law J)
    {A : Finset G} (ha : Generates A) (h : Witness J a (fun _ => True))
    (U : Finset (I → G)) (hu : ∀ q ∈ fixed a, J q ≠ 0 → q ∈ U) :
    Fintype.card G ^ (Fintype.card I / 2) ≤ A.card ^ (Fintype.card I / 2) * U.card := by
  let D := Fin (Fintype.card I / 2)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := D × Bool) (β := I) (by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]; omega)
  let f : (D → ↥A) × ↥U → D → G := fun w k =>
    w.2.val (e (k,true)) - w.2.val (e (k,false)) - (w.1 k).val
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨W,_,_,ht,hq⟩ := restrict_pairs e hj ha h b univ
    obtain ⟨q,h1,h2⟩ := exists_ne_zero_of_sum_ne_zero ht
    have h3 := hq q (right_ne_zero_of_mul h2)
    refine ⟨(fun k => ⟨_,h3 k (mem_univ _)⟩,⟨q,hu q h1 (left_ne_zero_of_mul h2)⟩),?_⟩
    funext k
    simp [f]
  simpa only [Fintype.card_prod,Fintype.card_fun,D,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_surjective f hf

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {I G R : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]

variable {o : OrderSign G} {B : G → G → R}

def trail (B : G → G → R) (x : G) : List G → R
  | [] => 1
  | y::l => B x y * trail B y l

lemma trail_shift (c : G) (hb : ∀ x y, B (x+c) (y+c) = B x y) (x : G) (l : List G) :
    trail B (x+c) (l.map (· + c)) = trail B x l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp only [List.map_cons,trail,hb,ih]

lemma trail_cancel (hb : Cycle B) (x : G) (l r : List G) :
    ∑ y : G, trail B x (l ++ y :: r) = 0 := by
  induction l generalizing x with
  | nil =>
    cases r with
    | nil => simpa [trail] using hb.right x
    | cons z r =>
      simp only [List.nil_append,trail,← mul_assoc,← Finset.sum_mul,hb.square,zero_mul]
  | cons z l ih => simp [trail,← Finset.mul_sum,ih]

def paint (B : G → G → R) (a : I) (l : List I) (q : I → G) := trail B (q a) (l.map q)

lemma painting {p : ℕ} (h : Regular p o B) (a : I) (l : List I) : InvW (paint B a l) := by
  intro q c
  simpa [paint,List.map_map,Function.comp_def] using trail_shift c (fun x y => h.shift x y c)
    (q a) (l.map q)

lemma map_upd {l : List I} {i : I} (h : i ∉ l) (q : I → G) (y : G) :
    l.map (Function.update q i y) = l.map q :=
  List.map_congr_left fun k hk => Function.update_of_ne (by rintro rfl; contradiction) _ _

lemma paint_bal {a : I} {l : List I} (h : Cycle B)
    (hn : (a::l).Nodup) (hs : ∀ i, i ∈ a::l) (hl : l ≠ []) : Bal (paint B a l) := by
  intro q i
  rcases List.nodup_cons.mp hn with ⟨ha,hn⟩
  rcases List.mem_cons.mp (hs i) with rfl|hi
  · simp only [paint,map_upd ha,Function.update_self]
    cases l with
    | nil => contradiction
    | cons b l => simp only [List.map_cons,trail,← Finset.sum_mul,h.left,zero_mul]
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hi
  simp only [List.nodup_append,List.nodup_cons] at hn
  have hne : a ≠ i := by rintro rfl; contradiction
  have h1 : i ∉ l := fun h => hn.2.2 _ h _ (List.mem_cons_self ..) rfl
  simp only [paint,Function.update_of_ne hne,List.map_append,List.map_cons,Function.update_self,
    map_upd h1,map_upd hn.2.1.1,trail_cancel h]

def mark (o : OrderSign G) (S : Finset G) : List G → R
  | [] => 1
  | x::l => if x ∈ S then sg o S x * mark o (S.erase x) l else 0

def stamps (o : OrderSign G) (q : I → G) : List (List I) → R
  | [] => 1
  | l::L => mark o (univ.erase 0) (l.map q) * stamps o q L

def Full (S : Finset G) (l : List G) : Prop := l.Nodup ∧ ∀ x ∈ l, x ∈ S

lemma mark_range (o : OrderSign G) {S : Finset G} {l : List G} (h : Full S l) :
    (mark o S l : R) = 1 ∨ (mark o S l : R) = -1 := by
  induction l generalizing S with
  | nil => simp [mark]
  | cons x l ih =>
    have hx := h.2 x (List.mem_cons_self ..)
    obtain ⟨hm,hn⟩ := List.nodup_cons.mp h.1
    have ht : Full (S.erase x) l :=
      ⟨hn,fun y hy => mem_erase.mpr ⟨by rintro rfl; contradiction,h.2 y (.tail _ hy)⟩⟩
    rcases sg_alt (R := R) o S x with a|a <;> rcases ih ht with b|b <;> simp [mark,hx,a,b]

lemma mark_full {S : Finset G} {l : List G} (h : (mark o S l : R) ≠ 0) : Full S l := by
  induction l generalizing S with
  | nil => simp [Full]
  | cons x l ih =>
    rw [mark] at h
    split at h
    next hx =>
      have ht := ih (right_ne_zero_of_mul h)
      exact ⟨List.nodup_cons.mpr ⟨fun hx => (notMem_erase _ _) (ht.2 _ hx),ht.1⟩,
        by intro y hy; rcases List.mem_cons.mp hy with rfl|hy
           · exact hx
           exact (mem_erase.mp (ht.2 _ hy)).2⟩
    contradiction

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {I G R : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]

lemma mark_next (o : OrderSign G) (S : Finset G) (x y : G) (l : List G) :
    (mark o S (x::y::l) : R) = -mark o S (y::x::l) := by
  by_cases he : x = y
  · subst y
    by_cases hx : x ∈ S <;> simp [mark,hx]
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · simp only [mark, if_pos hx, if_pos hy,if_pos (mem_erase.mpr ⟨Ne.symm he,hy⟩),
        if_pos (mem_erase.mpr ⟨he,hx⟩),← mul_assoc]
      rw [sg_cross hx hy he,erase_right_comm (a := x),neg_mul]
    simp [mark,hy]
  simp [mark,hx]

lemma mark_swap (o : OrderSign G) (S : Finset G) (x y : G) (m l : List G) :
    (mark o S (x::(m++y::l)) : R) = -mark o S (y::(m++x::l)) := by
  induction m generalizing S with
  | nil => exact mark_next o S _ _ _
  | cons z m ih =>
    rw [List.cons_append,List.cons_append,mark_next o S x z,mark_next o S y z]
    simp only [mark.eq_2 (y := z)]
    split <;> simp only [ih,mul_neg,neg_neg,neg_zero]

lemma map_other {l : List I} {i j : I} (hi : i ∉ l) (hj : j ∉ l) (q : I → G) :
    l.map (q ∘ Equiv.swap i j) = l.map q :=
  List.map_congr_left fun k hk => congrArg q
    (Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction) (by rintro rfl; contradiction))

lemma swap_head (o : OrderSign G) (S : Finset G) (q : I → G) {i j : I}
    {l : List I} (hn : (i::l).Nodup) (hj : j ∈ l) :
    (mark o S ((i::l).map (q ∘ Equiv.swap i j)) : R) = -mark o S ((i::l).map q) := by
  obtain ⟨m,r,rfl⟩ := List.append_of_mem hj
  obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
  simp only [List.mem_append,List.mem_cons,not_or] at hi
  obtain ⟨_,hd,hp⟩ := List.nodup_append.mp hn
  have hjm : j ∉ m := fun h => hp _ h _ (List.mem_cons_self ..) rfl
  simp only [List.map_cons,List.map_append,map_other hi.1 hjm,map_other hi.2.2 (List.nodup_cons.mp hd).1,
    Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
  exact mark_swap o S _ _ _ _

lemma mark_change (o : OrderSign G) (S : Finset G) (q : I → G) {i j : I}
    (hij : i ≠ j) {l : List I} (hn : l.Nodup) (hi : i ∈ l) (hj : j ∈ l) :
    (mark o S (l.map (q ∘ Equiv.swap i j)) : R) = -mark o S (l.map q) := by
  induction l generalizing S with
  | nil => contradiction
  | cons k l ih =>
    rcases List.mem_cons.mp hi with rfl|hi
    · exact swap_head _ _ _ hn ((List.mem_cons.mp hj).resolve_left hij.symm)
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [Equiv.swap_comm]
      exact swap_head _ _ _ hn ((List.mem_cons.mp hi).resolve_left hij)
    obtain ⟨hk,hd⟩ := List.nodup_cons.mp hn
    have he : k ≠ i := by rintro rfl; contradiction
    have he' : k ≠ j := by rintro rfl; contradiction
    simp only [List.map_cons,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne he he',mark]
    split <;> simp [ih _ hd hi hj]

lemma change (o : OrderSign G) (q : I → G) {i j : I} (hij : i ≠ j)
    {L : List (List I)} (hn : L.flatten.Nodup)
    (h : ∃ l ∈ L, i ∈ l ∧ j ∈ l) :
    (stamps o (q ∘ Equiv.swap i j) L : R) = -stamps o q L := by
  induction L with
  | nil => simp at h
  | cons l L ih =>
    obtain ⟨hl,hL,hs⟩ := List.nodup_append.mp (by simpa using hn)
    obtain ⟨m,hm,hi,hj⟩ := h
    rw [stamps,stamps]
    rcases List.mem_cons.mp hm with rfl|hm
    · have hh : stamps o (q ∘ Equiv.swap i j) L = (stamps o q L : R) := by
        clear ih hL hn hm
        induction L with
        | nil => rfl
        | cons v L ih =>
          simp only [List.flatten_cons,List.mem_append] at hs
          rw [stamps,stamps,map_other (fun he => hs i hi i (.inl he) rfl)
            (fun he => hs j hj j (.inl he) rfl)]
          congr 1
          apply ih
          exact fun a ha b hb => hs a ha b (.inr hb)
      rw [hh,mark_change o _ _ hij hl hi hj,neg_mul]
    rw [map_other (fun he => hs _ he i (List.mem_flatten.mpr ⟨m,hm,hi⟩) rfl)
      (fun he => hs _ he j (List.mem_flatten.mpr ⟨m,hm,hj⟩) rfl),ih hL ⟨m,hm,hi,hj⟩,mul_neg]

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {I G R : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]
variable {o : OrderSign G} {B : G → G → R} {a : I} {L : List (List I)}

structure Layout (a : I) (L : List (List I)) (k : ℕ) : Prop where
  uniq : (a::L.flatten).Nodup
  cover : ∀ i, i ∈ a::L.flatten
  len : ∀ l ∈ L, l.length = k

def valid (L : List (List I)) (q : I → G) :=
  ∀ l ∈ L, Full (univ.erase 0) (l.map q)

lemma stamp_full {q : I → G} (h : (stamps o q L : R) ≠ 0) : valid L q := by
  induction L with
  | nil => simp [valid]
  | cons l L ih =>
    rw [stamps] at h
    intro m hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact mark_full (left_ne_zero_of_mul h)
    exact ih (right_ne_zero_of_mul h) _ hm

lemma stamp_alt (o : OrderSign G) {q : I → G} (h : valid L q) :
    (stamps o q L : R) = 1 ∨ (stamps o q L : R) = -1 := by
  induction L with
  | nil => simp [stamps]
  | cons l L ih =>
    have he := mark_range (R := R) o (h l (List.mem_cons_self ..))
    have hu : valid L q := fun m hm => h m (.tail _ hm)
    rcases he with e|e <;> rcases ih hu with u|u <;> simp [stamps,e,u]

lemma valid_inj {q : I → G} (h : valid L q) {l : List I} (hl : l ∈ L) (hn : L.flatten.Nodup) :
    ∀ i ∈ l, ∀ j ∈ l, q i = q j → i = j :=
  (List.nodup_map_iff_inj_on ((List.nodup_flatten.mp hn).1 _ hl)).mp (h l hl).1

lemma valid_ne {q : I → G} (h : valid L q) {l : List I} (hl : l ∈ L) {i : I} (hi : i ∈ l) :
    q i ≠ 0 := (mem_erase.mp ((h l hl).2 _ (List.mem_map.mpr ⟨i,hi,rfl⟩))).1

lemma valid_onto {q : I → G} (h : valid L q) {l : List I} (hl : l ∈ L)
    (hlen : l.length = Fintype.card G - 1) {c : G} (hc : c ≠ 0) :
    ∃ j ∈ l, q j = c := by
  have he : (l.map q).toFinset = (univ : Finset G).erase 0 := by
    apply eq_of_subset_of_card_le (fun x hx => (h l hl).2 _ (List.mem_toFinset.mp hx))
    rw [List.toFinset_card_of_nodup (h l hl).1,List.length_map,hlen,
      card_erase_of_mem (mem_univ _),card_univ]
  apply List.mem_map.mp
  rw [← List.mem_toFinset,he]
  simp [hc]

structure Principal (a : I) (L : List (List I)) (J : (I → G) → R) : Prop where
  only : ∀ q ∈ fixed a, J q ≠ 0 → valid L q
  flip : ∀ q, ∀ i j : I, i ≠ j → (∃ l ∈ L, i ∈ l ∧ j ∈ l) → J (q ∘ Equiv.swap i j) = -J q
  base : ∃ q ∈ fixed a, J q = 1 ∨ J q = -1

lemma mismatch {q r : I → G} {i j : I} (h : q i ≠ r i) (he : q j = r i)
    (h' : r j ≠ r i) :
    (univ.filter (fun k => (q ∘ Equiv.swap i j) k ≠ r k)) ⊂
      univ.filter (fun k => q k ≠ r k) := by
  refine (ssubset_iff_of_subset ?_).mpr ⟨i,by simp [h],by simp [he]⟩
  intro k hk
  have hd := (mem_filter.mp hk).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_cases hi : k = i
  · exact hi.symm ▸ h
  by_cases hj : k = j
  · subst k; rw [he]; exact h'.symm
  simpa [Equiv.swap_apply_of_ne_of_ne hi hj] using hd

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {I G R : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]
variable {o : OrderSign G} {B : G → G → R} {a : I} {L : List (List I)}

variable {J : (I → G) → R} [Nontrivial R]

lemma Principal.ratio (h : Principal a L J) (o : OrderSign G)
    (d : Layout a L (Fintype.card G - 1))
    {r : I → G} (hr : r ∈ fixed a) (hv : valid L r)
    {q : I → G} (hq : q ∈ fixed a) (hu : valid L q) :
    J q * stamps o q L = J r * stamps o r L := by
  let dif (s : I → G) := univ.filter fun k => s k ≠ r k
  generalize he : dif q = S
  induction S using Finset.strongInductionOn generalizing q with
  | _ S ih =>
    by_cases heq : q = r
    · rw [heq]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp heq
    have ha : a ≠ i := by
      rintro rfl; exact hi ((in_fixed.mp hq).trans (in_fixed.mp hr).symm)
    obtain ⟨l,hl,hli⟩ := List.mem_flatten.mp ((List.mem_cons.mp (d.cover i)).resolve_left ha.symm)
    obtain ⟨j,hlj,hj⟩ := valid_onto hu hl (d.len _ hl) (valid_ne hv hl hli)
    have hij : i ≠ j := by rintro rfl; contradiction
    have hn := (List.nodup_cons.mp d.uniq).2
    have hne : r j ≠ r i := fun e => hij (valid_inj hv hl hn i hli j hlj e.symm)
    have hs : dif (q ∘ Equiv.swap i j) ⊂ S := by rw [← he]; exact mismatch hi hj hne
    have hp : ∃ m ∈ L, i ∈ m ∧ j ∈ m := ⟨l,hl,hli,hlj⟩
    have hx := VH.change (R := R) o q hij hn hp
    have hn' : (q ∘ Equiv.swap i j) ∈ fixed a := by
      have haj : a ≠ j := fun e => (List.nodup_cons.mp d.uniq).1 (List.mem_flatten.mpr
        ⟨l,hl,e.symm ▸ hlj⟩)
      simpa [Equiv.swap_apply_of_ne_of_ne ha haj] using hq
    have ht : valid L (q ∘ Equiv.swap i j) := by
      apply stamp_full (R := R) (o := o)
      rcases stamp_alt (R := R) o hu with hh|hh <;> simp [hx,hh]
    have hz := ih _ hs hn' ht rfl
    rwa [hx,h.flip q _ _ hij hp,neg_mul_neg] at hz

lemma Principal.coef (h : Principal a L J) (o : OrderSign G)
    (d : Layout a L (Fintype.card G - 1)) :
    ∃ c : R, (c = 1 ∨ c = -1) ∧ ∀ q ∈ fixed a, J q = c * stamps o q L := by
  obtain ⟨r,hr,hj⟩ := h.base
  have hv := h.only r hr (by rcases hj with e|e <;> simp [e])
  refine ⟨J r * stamps o r L,?_,?_⟩
  · rcases hj with e|e <;> rcases stamp_alt (R := R) o hv with u|u <;> simp [e,u]
  intro q hq
  by_cases hu : valid L q
  · rw [← h.ratio o d hr hv hq hu]
    rcases stamp_alt (R := R) o hu with e|e <;> simp [e]
  have hj' : J q = 0 := by by_contra hn; exact hu (h.only q hq hn)
  have hm : (stamps o q L : R) = 0 := by by_contra hn; exact hu (stamp_full hn)
  rw [hj',hm,mul_zero]

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {I G R : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]
variable {o : OrderSign G} {B : G → G → R} {a : I} {L : List (List I)}

def room (l : List I) (q : I → G) : Finset (I → G) :=
  univ.filter (fun r => ∀ i, i ∉ l → r i = q i)

@[simp] lemma room_mem {l : List I} {q r : I → G} :
    r ∈ room l q ↔ ∀ i, i ∉ l → r i = q i := by simp [room]

@[simp] lemma room_nil (q : I → G) : room [] q = {q} := by
  ext r; simp [funext_iff]

lemma room_cons {i : I} {l : List I} (h : i ∉ l) (q : I → G) (y : G) :
    (room (i::l) q).filter (fun r => r i = y) = room l (Function.update q i y) := by
  ext r
  rw [mem_filter,room_mem,room_mem]
  constructor
  · rintro ⟨hr,he⟩ j hj
    by_cases e : j = i
    · simp [e,he]
    rw [Function.update_of_ne e,hr j (by simp [e,hj])]
  intro hr
  exact ⟨fun j hj => by
    simp only [List.mem_cons,not_or] at hj
    rw [hr j hj.2,Function.update_of_ne hj.1], by simpa using hr _ h⟩

lemma Layout.fixed_room {k : ℕ} (d : Layout a L k) :
    fixed (G := G) a = room L.flatten (fun _ => 0 : I → G) := by
  ext q
  rw [in_fixed,room_mem]
  constructor
  · intro h i hi
    rw [(List.mem_cons.mp (d.cover i)).resolve_right hi,h]
  exact fun h => h a (List.nodup_cons.mp d.uniq).1

lemma stamps_comm (o : OrderSign G) (q : I → G) (L : List (List I)) (v : R) :
    stamps o q L * v = v * stamps o q L := by
  by_cases h : (stamps o q L : R) = 0
  · simp [h]
  rcases stamp_alt (R := R) o (stamp_full h) with e|e <;> simp [e]

lemma mark_comm (o : OrderSign G) (S : Finset G) (l : List G) (v : R) :
    mark o S l * v = v * mark o S l := by
  by_cases h : (mark o S l : R) = 0
  · simp [h]
  rcases mark_range (R := R) o (mark_full h) with e|e <;> simp [e]

def bill (o : OrderSign G) (B : G → G → R) (x : G) (S : Finset G)
    (l : List I) (L : List (List I)) (q : I → G) :=
  mark o S (l.map q) * stamps o q L * trail B x ((l ++ L.flatten).map q)

lemma bill_cons (o : OrderSign G) (B : G → G → R) (x : G) (S : Finset G)
    (i : I) (l : List I) (L : List (List I)) (q : I → G) :
    bill o B x S (i::l) L q = if q i ∈ S then sg o S (q i) * B x (q i) *
      bill o B (q i) (S.erase (q i)) l L q else 0 := by
  simp only [bill,List.cons_append,List.map_cons,mark,trail]
  split
  · simp only [mul_assoc]
    rw [← mul_assoc (stamps ..),stamps_comm, mul_assoc (B ..),
      ← mul_assoc (mark ..) (B ..),mark_comm]
    simp only [mul_assoc]
  simp

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {I G R : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]
variable {o : OrderSign G} {B : G → G → R} {a : I} {L : List (List I)}

def stages (o : OrderSign G) (B : G → G → R) (x : G) (L : List (List I)) (q : I → G) :=
  ∑ r ∈ room L.flatten q, stamps o r L * trail B x (L.flatten.map r)

lemma one_block {t : R} (hu : ∀ x q, stages o B x L q = t) {S : Finset G}
    {l : List I} (hn : (l ++ L.flatten).Nodup) (hs : l.length = S.card) (x : G) (q : I → G) :
    (∑ r ∈ room (l ++ L.flatten) q, bill o B x S l L r) = walk o B x S * t := by
  induction l generalizing S x q with
  | nil =>
    have he : S = ∅ := card_eq_zero.mp hs.symm
    subst S
    simpa [bill,mark,stages] using hu x q
  | cons i l ih =>
    rw [List.cons_append,List.nodup_cons] at hn
    have hS : S.Nonempty := card_pos.mp (by simp [← hs])
    rw [List.cons_append,← sum_fiberwise _ (fun r => r i),walk_sum o B x hS,Finset.sum_mul,
      ← sum_filter_of_ne (s := univ) (p := fun y => y ∈ S) (f := fun y =>
        ∑ r ∈ (room (i :: (l ++ L.flatten)) q).filter (fun r => r i = y),
          bill o B x S (i::l) L r) (by
        intro y _ hne
        by_contra hy
        exact hne (sum_eq_zero fun r hr => by rw [bill_cons,(mem_filter.mp hr).2,if_neg hy]))]
    simp only [filter_mem_eq_inter,univ_inter]
    apply sum_congr rfl
    intro y hy
    have he := ih hn.2 (S := S.erase y)
      (by rw [List.length_cons] at hs; have := card_erase_add_one hy; omega)
      y (Function.update q i y)
    rw [room_cons hn.1, mul_assoc,← he,Finset.mul_sum]
    apply sum_congr rfl
    intro r hr
    have hy' : r i = y := by simpa using room_mem.mp hr i hn.1
    rw [bill_cons,hy',if_pos hy]

lemma all_blocks {p : ℕ} [Fact p.Prime] [CharP R p] (h : Regular p o B)
    (hn : L.flatten.Nodup) (hl : ∀ l ∈ L, List.length l = Fintype.card G - 1) (x : G) (q : I → G) :
    stages o B x L q = walk o B 0 (univ.erase 0) ^ L.length := by
  induction L generalizing x q with
  | nil => simp [stages,stamps,trail]
  | cons l L ih =>
    rw [List.flatten_cons] at hn
    have hu := one_block (l := l) (S := univ.erase 0)
      (ih (List.nodup_append.mp hn).2.1 (fun m hm => hl m (.tail _ hm))) hn
      (by simpa [card_erase_of_mem] using hl l (List.mem_cons_self ..)) x q
    have ht := h.anchor o x 0 x
    have hx := h.constant x
    have ha : sg o (univ : Finset G) 0 * walk o B x (univ.erase 0) = tour o B 0 :=
      ht.trans hx
    have hm : walk o B x (univ.erase 0) = walk o B 0 (univ.erase 0) := by
      unfold tour at ha
      rcases sg_alt (R := R) o univ (0:G) with he|he <;> simpa [he] using ha
    rw [List.length_cons,pow_succ']
    rw [hm] at hu
    unfold stages
    rw [List.flatten_cons]
    simp only [stamps]
    exact hu

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {I G R : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]
variable {o : OrderSign G} {B : G → G → R} {a : I} {L : List (List I)}

lemma nonzero {p : ℕ} [Fact p.Prime] [CharP R p] [Nontrivial R] (h : Regular p o B)
    (d : Layout a L (Fintype.card G - 1))
    {J : (I → G) → R} (hj : Principal a L J) :
    test J (paint B a L.flatten) a ≠ 0 := by
  obtain ⟨c,hc,he⟩ := hj.coef o d
  have t : test J (paint B a L.flatten) a =
      c * stages o B 0 L (fun _ => 0) := by
    unfold test stages
    rw [← d.fixed_room,Finset.mul_sum]
    apply sum_congr rfl
    intro q hq
    rw [he _ hq,paint,in_fixed.mp hq,mul_assoc]
  rw [t,all_blocks h (List.nodup_cons.mp d.uniq).2 d.len]
  have hz : walk o B 0 (univ.erase 0) ^ L.length ≠ 0 := by
    intro hn
    apply h.top L.length
    have hm : Commute (sg o univ 0) (walk o B 0 (univ.erase 0)) := sg_comm ..
    rw [tour,hm.mul_pow,hn,mul_zero]
  rcases hc with rfl|rfl <;> simpa using hz

lemma abstract_bound {p : ℕ} [Fact p.Prime] [CharP R p] [Nontrivial R] (h : Regular p o B)
    (d : Layout a L (Fintype.card G - 1)) (hl : L.flatten ≠ [])
    {J K : (I → G) → R} (hj : Principal a L J)
    (hk : Law K)
    (ht : ∀ W, Bal W → InvW W → test K W a = test J W a)
    (U : Finset (I → G)) (hu : ∀ q ∈ fixed a, K q ≠ 0 → q ∈ U)
    {A : Finset G} (ha : Generates A) :
    Fintype.card G ^ (Fintype.card I / 2) ≤ A.card ^ (Fintype.card I / 2) * U.card := by
  apply quota hk ha _ U hu
  have hb := paint_bal h.toCycle d.uniq d.cover hl
  have hi := painting h a L.flatten
  refine ⟨_,hb,hi,?_,by simp⟩
  rw [ht _ hb hi]
  exact nonzero h d hj

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]
variable {d k p : ℕ}

open Matrix

def permute (d : ℕ) (e : Equiv.Perm (Col k)) : Coeff (Index d k) →ₗ[ℝ] Coeff (Index d k) where
  toFun t := fun
    | none => t none
    | some (a,b) => ∑ j : Fin k, t (some (a,j)) * vec (e j.castSucc) b
  map_add' t u := by
    funext i
    rcases i with _|⟨a,b⟩
    · rfl
    simp [add_mul,sum_add_distrib]
  map_smul' r t := by
    funext i
    rcases i with _|⟨a,b⟩
    · rfl
    simp [Finset.mul_sum,mul_assoc]

lemma pv (e : Equiv.Perm (Col k)) (c : Col k) (b : Fin k) :
    (∑ j : Fin k, vec c j * vec (e j.castSucc) b) = vec (e c) b := by
  induction c using Fin.lastCases with
  | last =>
    have hz := (Equiv.sum_comp e (fun i => vec i b)).trans (vec_sum b)
    rw [Fin.sum_univ_castSucc] at hz
    simpa using neg_eq_of_add_eq_zero_right hz
  | cast c => simp [ite_mul]

def mat (d : ℕ) (e : Equiv.Perm (Col k)) : Sq (Index d k) :=
  LinearMap.toMatrix' (permute d e)

lemma cloud_perm (P : Config d k) (q : Painting d k) (e : Equiv.Perm (Col k)) :
    aug (cloud P (e ∘ q)) = mat d e * aug (cloud P q) := by
  ext i j
  change _ = (mat d e *ᵥ (fun i => aug (cloud P q) i j)) i
  rw [mat,LinearMap.toMatrix'_mulVec]
  rcases i with _|⟨a,b⟩
  · rfl
  simp [permute,aug,cloud,tensor,mul_assoc,← Finset.mul_sum,pv]

lemma sol_perm {P : Config d k} {q : Painting d k} (e : Equiv.Perm (Col k))
    {t : Coeff (Index d k)} (ht : solves (cloud P q) t) :
    solves (cloud P (e ∘ q)) t := by
  refine ⟨ht.1,?_⟩
  rw [cloud_perm,← Matrix.mulVec_mulVec,ht.2,mat,LinearMap.toMatrix'_mulVec]
  funext i
  rcases i with _|⟨a,b⟩
  · rfl
  simp [permute,unitCol]

lemma feas_perm (P : Config d k) (q : Painting d k) (e : Equiv.Perm (Col k)) :
    feasible (cloud P (e ∘ q)) ↔ feasible (cloud P q) := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,by simpa [← Function.comp_assoc] using sol_perm e.symm h⟩
  rintro ⟨t,h⟩
  exact ⟨t,sol_perm e h⟩

abbrev Tint (d k : ℕ) (G : Type) := Free d k → G

def color (E : G ≃ Col k) (q : Tint d k G) : Painting d k := E ∘ q

def turnE (E : G ≃ Col k) (c : G) : Equiv.Perm (Col k) :=
  E.symm.trans ((Equiv.addRight c).trans E)

lemma color_shift (E : G ≃ Col k) (q : Tint d k G) (c : G) :
    color E (fun i => q i + c) = turnE E c ∘ color E q := by
  funext i
  simp [turnE,color]

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]
variable {d k p : ℕ}

def chi (a : ℝ) : ℤ := if 0 < a then 1 else if a < 0 then -1 else 0

lemma chi_neg (a : ℝ) : chi (-a) = -chi a := by
  unfold chi
  split_ifs <;> first | norm_num; done | exfalso; linarith

lemma chi_alt {a : ℝ} (h : a ≠ 0) : chi a = 1 ∨ chi a = -1 := by
  rcases lt_or_gt_of_ne h with ha|ha <;> simp [chi,ha,not_lt_of_gt ha]

def wt (v : Vectors (Index d k)) : R :=
  if feasible v then (chi (aug v).det : R) else 0

def faceZ (v : Vectors (Index d k)) (z : Index d k → ℝ) (i : Free d k) : ℤ :=
  if hit v z i then chi (cofs v i) else 0

lemma face_real (v : Vectors (Index d k)) (z : Index d k → ℝ) (i : Free d k) :
    (faceZ v z i : ℝ) = face v z i := by
  unfold faceZ face chi sgn
  split_ifs <;> simp

lemma face_same (v w : Vectors (Index d k)) (z : Index d k → ℝ) (i : Free d k)
    (h : ∀ j, j ≠ i → v j = w j) : faceZ v z i = faceZ w z i := by
  apply Int.cast_injective (α := ℝ)
  rw [face_real,face_real,face_congr _ _ _ _ h]

lemma wt_faces {v : Vectors (Index d k)} {z : Index d k → ℝ} (hc : calibrated v)
    (hr : regular v z) : wt v = ∑ i, (faceZ v z i : R) := by
  have h : (if feasible v then chi (aug v).det else (0:ℤ)) = ∑ i, faceZ v z i := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_sum]
    simp only [face_real,← face_sum,calibrated_flux hc hr]
    unfold chi sgn
    split_ifs <;> simp
  simpa only [wt,apply_ite,Int.cast_zero,Int.cast_sum] using congrArg (Int.cast (R := R)) h

def value (E : G ≃ Col k) (P : Config d k) (q : Tint d k G) : R :=
  wt (cloud P (color E q))

def Generic (P : Config d k) := ∀ q, calibrated (cloud P q)

variable [Fact p.Prime] [CharP R p]

lemma value_inv (h : ∀ c : G, p • c = 0) (E : G ≃ Col k) (P : Config d k) :
    InvW (value (R := R) E P) := by
  intro q c
  simp only [value,wt,color_shift,feas_perm]
  split
  · let det (b : G) := (aug (cloud P (color E (fun i => q i + b)))).det
    let D := (aug (cloud P (color E q))).det
    let r := (mat d (turnE E c)).det
    have hd (n : ℕ) : det (n • c) = r^n * D := by
      induction n with
      | zero => simp [det,D]
      | succ n ih =>
        rw [succ_nsmul,pow_succ',mul_assoc,← ih]
        unfold det r
        simp only [← add_assoc,color_shift,cloud_perm,Matrix.det_mul]
    have hp := hd p
    rw [h,show det 0 = D from by simp [det,D]] at hp
    rw [cloud_perm,Matrix.det_mul]
    change (chi (r * D) : R) = (chi D : R)
    by_cases he : D = 0
    · simp [he]
    have hr : r^p = 1 := mul_right_cancel₀ he (hp.symm.trans (one_mul D).symm)
    rcases (Fact.out : p.Prime).eq_two_or_odd with h2|h2
    · rw [h2] at hr
      rcases sq_eq_one_iff.mp hr with hr|hr
      · simp [hr]
      rw [hr, neg_one_mul, chi_neg, Int.cast_neg,minus_two h2]
    rw [(Nat.odd_iff.mpr h2).pow_inj.mp (hr.trans (one_pow p).symm),one_mul]
  rfl

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]
variable {d k p : ℕ}

variable {P Q : Config d k} {W : Tint d k G → R}

def faceG (E : G ≃ Col k) (P : Config d k) (z : Index d k → ℝ)
    (i : Free d k) (q : Tint d k G) : R := (faceZ (cloud P (color E q)) z i : R)

lemma total_face (E : G ≃ Col k) (hp : Generic P)
    (z : Index d k → ℝ) (hz : ∀ q, regular (cloud P (color E q)) z)
    (W : Tint d k G → R) (S : Finset (Tint d k G)) :
    (∑ q ∈ S, value E P q * W q) = ∑ i, ∑ q ∈ S, faceG E P z i q * W q := by
  simp only [value,faceG,fun q => wt_faces (R := R) (hp _) (hz q),Finset.sum_mul]
  rw [sum_comm]

lemma face_fiber (E : G ≃ Col k) (P : Config d k)
    (z : Index d k → ℝ) (i : Free d k) (hw : Bal W)
    (S : Finset (Tint d k G)) (hs : ∀ q c, Function.update q i c ∈ S ↔ q ∈ S) :
    ∑ q ∈ S, faceG E P z i q * W q = 0 := by
  apply vanish_fiber i S hs
  intro q
  have he (c : G) : faceG E P z i (Function.update q i c) = (faceG E P z i q : R) := by
    unfold faceG
    congr 1
    apply face_same
    intro j hj
    simp only [cloud,color,Function.comp_apply,Function.update_of_ne hj]
  simp only [he,← Finset.mul_sum,hw q i,mul_zero]

lemma anchor_value (E : G ≃ Col k) (hp : Generic P)
    (z : Index d k → ℝ) (hz : ∀ q, regular (cloud P (color E q)) z)
    (hw : Bal W) (a : Free d k) :
    test (value E P) W a = test (faceG E P z a) W a := by
  rw [test,total_face E hp z hz]
  apply sum_eq_single_of_mem a (mem_univ _)
  intro i _ h
  exact face_fiber E P z i hw _ (fun q c => by simp [Function.update_of_ne h.symm])

variable [Fact p.Prime] [CharP R p]

lemma law (E : G ≃ Col k) (hg : ∀ c : G, p • c = 0) (hp : Generic P) :
    Law (value (R := R) E P) := by
  refine ⟨value_inv hg E P,?_⟩
  intro W hw
  obtain ⟨z,hz⟩ := common_ray (fun q => cloud P (color E q))
  rw [total_face E hp z hz]
  exact sum_eq_zero fun i _ => face_fiber E P z i hw univ (by simp)

lemma move (E : G ≃ Col k) (hg : ∀ c : G, p • c = 0) (hp : Generic P) (hq : Generic Q)
    (hw : Bal W) (hi : InvW W) (a i : Free d k) (h : ∀ j, j ≠ i → P j = Q j) :
    test (value E P) W a = test (value E Q) W a := by
  obtain ⟨z,hz⟩ := common_ray (fun w : Bool × Tint d k G =>
    cloud (if w.1 then P else Q) (color E w.2))
  rw [test_move (value_inv hg E P) hi a i,test_move (value_inv hg E Q) hi a i,
    anchor_value E hp z (fun q => hz (true,q)) hw,anchor_value E hq z (fun q => hz (false,q)) hw]
  refine sum_congr rfl fun q _ => congrArg (fun s : ℤ => (s:R) * W q) ?_
  exact face_same _ _ _ _ fun j hj => by simp only [cloud,h j hj]

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]
variable {d k p : ℕ}

lemma cont_cloud (q : Painting d k) (i : Free d k) (l : Index d k) : Continuous (fun P : Config d k => cloud P q i l) := by
  unfold cloud tensor lift
  by_cases h : l.1.val < d <;> simp [h] <;> fun_prop

lemma open_generic : IsOpen {P : Config d k | Generic P} := by
  let Δ := stdSimplex ℝ (Free d k)
  letI : CompactSpace Δ := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Free d k))
  let bad (qi : Painting d k × Free d k) := {p : Config d k × ↥Δ |
      Tver.lin (cloud p.1 qi.1) p.2.val = 0 ∧ p.2.val qi.2 = 0}
  have cw (i : Free d k) : Continuous fun p : Config d k × ↥Δ => p.2.val i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hc (qi) : IsClosed (bad qi) := by
    refine (isClosed_eq ?_ continuous_const).inter (isClosed_eq (cw qi.2) continuous_const)
    apply continuous_pi
    intro l
    simp only [Tver.lin_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact continuous_finsetSum _ fun i _ => (cw i).mul ((cont_cloud qi.1 i l).comp continuous_fst)
  suffices he : {P : Config d k | Generic P} = ⋂ qi, (Prod.fst '' bad qi)ᶜ by
    rw [he]
    exact isOpen_iInter_of_finite fun qi => (isClosedMap_fst_of_compactSpace _ (hc qi)).isOpen_compl
  ext P
  rw [Set.mem_iInter]
  constructor
  · rintro (h : Generic P) ⟨q,i⟩ ⟨⟨Q,w⟩,⟨hw,hi⟩,rfl⟩
    exact (h q w ((solves_iff _ _).mpr ⟨w.property.1,w.property.2,hw⟩)).2 i |>.ne' <| hi
  intro h q
  apply calibrate
  intro w hw i
  obtain ⟨hw₀,hw₁,he⟩ := (solves_iff _ _).mp hw
  refine (hw₀ i).lt_of_ne fun hi => h (q,i) ?_
  exact ⟨(P,⟨w,hw₀,hw₁⟩),⟨he,hi.symm⟩,rfl⟩

def mix (s : Finset (Free d k)) (p : Config d k × Config d k) : Config d k :=
  fun i => if i ∈ s then p.2 i else p.1 i

lemma cont_mix (s : Finset (Free d k)) : Continuous (mix s) := by
  apply continuous_pi
  intro i
  unfold mix
  by_cases h : i ∈ s <;> simp only [h,if_true,if_false] <;> fun_prop

lemma open_mix (s : Finset (Free d k)) : IsOpenMap (mix s) := by
  let m (p : Config d k × Config d k) := (mix s p,mix s p.swap)
  have hc : Continuous m := (cont_mix s).prodMk ((cont_mix s).comp continuous_swap)
  have hi : Function.Involutive m := by
    rintro ⟨P,Q⟩
    ext i j <;> by_cases h : i ∈ s <;> simp [m,mix,h]
  let e : (Config d k × Config d k) ≃ₜ (Config d k × Config d k) := ⟨hi.toPerm,hc,hc⟩
  exact isOpenMap_fst.comp e.isOpenMap

def ready (P : Config d k) : Set (Config d k) := ⋂ s, {Q | Generic (mix s (P,Q))}

lemma ready_open (P : Config d k) : IsOpen (ready P) :=
  isOpen_iInter_of_finite fun s => open_generic.preimage
    ((cont_mix s).comp (continuous_const.prodMk continuous_id))

lemma self_ready {P : Config d k} (hP : Generic P) : P ∈ ready P := by
  apply Set.mem_iInter.mpr
  intro s
  change Generic (mix s (P,P))
  rwa [show mix s (P,P) = P from funext fun i => by simp [mix]]

variable [Fact p.Prime] [CharP R p]

lemma march (E : G ≃ Col k) (hg : ∀ c : G, p • c = 0) {P Q : Config d k} (hr : Q ∈ ready P)
    {W : Tint d k G → R} (hw : Bal W) (hi : InvW W) (a : Free d k) :
    test (value E P) W a = test (value E Q) W a := by
  have hgen (s : Finset (Free d k)) : Generic (mix s (P,Q)) := Set.mem_iInter.mp hr s
  have h (s : Finset (Free d k)) : test (value E P) W a = test (value E (mix s (P,Q))) W a := by
    induction s using Finset.induction_on with
    | empty => rw [show mix ∅ (P,Q) = P from funext fun i => by simp [mix]]
    | @insert i s _ ih =>
      refine ih.trans (move E hg (hgen _) (hgen _) hw hi a i ?_)
      intro j hj
      simp [mix,hj]
  simpa only [show mix univ (P,Q) = Q from funext fun i => by simp [mix]] using h univ

lemma transport (E : G ≃ Col k) (hg : ∀ c : G, p • c = 0) {P Q : Config d k} (hP : Generic P) (hQ : Generic Q)
    {W : Tint d k G → R} (hw : Bal W) (hi : InvW W) (a : Free d k) :
    test (value E P) W a = test (value E Q) W a := by
  have hd : Dense {P : Config d k | Generic P} := dense_general (d := d) (k := k)
  have hm : Dense (⋂ s : Finset (Free d k), mix s ⁻¹' {P : Config d k | Generic P}) :=
    dense_iInter_of_isOpen (fun s => open_generic.preimage (cont_mix s))
      (fun s => hd.preimage (open_mix s))
  obtain ⟨⟨U,V⟩,hm,hu,hv⟩ := hm.exists_mem_open ((ready_open P).prod (ready_open Q))
    ⟨(P,Q),self_ready hP,self_ready hQ⟩
  have hvu : V ∈ ready U := Set.mem_iInter.mpr fun s => Set.mem_iInter.mp hm s
  exact (march E hg hu hw hi a).trans ((march E hg hvu hw hi a).trans (march E hg hv hw hi a).symm)

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]
variable {d k p : ℕ}

def x (i : Fin (d+1)) (b : Fin k) : Free d k := some (i,b)

def center : Config d k
  | none => 0
  | some (i,_) => fun j => (if i = j.castSucc then 1 else 0) -
      (if i = Fin.last d then 1 else 0)

def row (q : Painting d k) (t : Coeff (Index d k)) (b : Fin k) (i : Fin (d+1)) : ℝ :=
  ∑ j : Fin k, t (x i j) * vec (k := k) (q (x i j)) b

lemma center_coord (q : Painting d k) (t : Coeff (Index d k)) (b : Fin k) (a : Fin d) :
    Tver.lin (cloud center q) t (a.castSucc,b) =
    row q t b a.castSucc - row q t b (Fin.last d) := by
  simp only [Tver.lin_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Fintype.sum_option,Fintype.sum_prod_type,cloud,tensor,lift,Fin.val_castSucc,
      dif_pos a.isLt,center,Pi.zero_apply,zero_mul,mul_zero,zero_add]
  simp only [sub_mul,ite_mul,one_mul,zero_mul,mul_sub,mul_ite,mul_zero,sum_sub_distrib]
  simp [row,x,← ite_sum_zero]

lemma center_end (q : Painting d k) (t : Coeff (Index d k)) (b : Fin k) :
    Tver.lin (cloud center q) t (Fin.last d,b) =
    t none * vec (k := k) (q none) b + ∑ i, row q t b i := by
  simp [Tver.lin_apply,Finset.sum_apply,Fintype.sum_option,Fintype.sum_prod_type,
    cloud,tensor,lift,row,x]

lemma row_eq (q : Painting d k) (t : Coeff (Index d k)) (h : Tver.lin (cloud center q) t = 0)
    (b : Fin k) (i : Fin (d+1)) :
    ((d:ℝ)+1) * row q t b i + t none * vec (k := k) (q none) b = 0 := by
  have hu (j : Fin (d+1)) : row q t b j = row q t b (Fin.last d) := by
    induction j using Fin.lastCases with
    | last => rfl
    | cast j => rw [← sub_eq_zero,← center_coord,h]; rfl
  have he := center_end q t b
  simp only [h,Pi.zero_apply,hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [hu i]
  rw [add_comm]
  simpa using he.symm


end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]
variable {d k p : ℕ}

def packet (i : Fin (d+1)) : Col k → Free d k :=
  Fin.lastCases (motive := fun _ => Free d k) none (fun j => x i j)

@[simp] lemma packet_cast (i : Fin (d+1)) (j : Fin k) : packet i j.castSucc = x i j :=
  Fin.lastCases_castSucc _

@[simp] lemma packet_end (i : Fin (d+1)) : packet i (Fin.last k) = (none : Free d k) :=
  Fin.lastCases_last

lemma equal_weights (f : Col k → Col k) (w : Col k → ℝ)
    (hn : ∀ a, 0 ≤ w a) (hz : ∀ b : Fin k, ∑ a, w a * vec (f a) b = 0) :
    (∀ a, w a = 0) ∨ Function.Bijective f ∧ ∀ a, 0 < w a := by
  let u (c : Col k) := ∑ a, if f a = c then w a else 0
  have he (c : Col k) : u c = u (Fin.last k) := by
    induction c using Fin.lastCases with
    | last => rfl
    | cast b =>
      apply sub_eq_zero.mp
      simpa only [u,vec_indicator,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib] using hz b
  by_cases h : ∀ a, w a = 0
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hp (c : Col k) : 0 < u c := by
    rw [he c,← he (f i)]
    exact sum_pos' (fun a _ => ite_nonneg (hn a) le_rfl)
      ⟨i,mem_univ _,by simpa using (hn i).lt_of_ne (Ne.symm hi)⟩
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,rfl⟩
    intro c
    obtain ⟨a,_,h⟩ := exists_ne_zero_of_sum_ne_zero (hp c).ne'
    exact ⟨a,by by_contra e; simp [e] at h⟩
  refine ⟨hf,fun a => ?_⟩
  simpa [u,hf.1.eq_iff] using hp (f a)

lemma packet_mass {q : Painting d k} {t : Coeff (Index d k)} (h : solves (cloud center q) t)
    (i : Fin (d+1)) :
    (t none = 0 ∧ ∀ j, t (x i j) = 0) ∨
    (0 < t none ∧ (∀ j, 0 < t (x i j)) ∧ Function.Bijective (q ∘ packet i)) := by
  let w : Col k → ℝ := Fin.lastCases (motive := fun _ => ℝ) (t none)
    (fun j => ((d:ℝ)+1) * t (x i j))
  have hn (a : Col k) : 0 ≤ w a := by
    induction a using Fin.lastCases with
    | last => simp [w,h.1]
    | cast j => simp [w,mul_nonneg (by positivity : 0 ≤ (d:ℝ)+1) (h.1 _)]
  have hh (b : Fin k) : ∑ a, w a * vec ((q ∘ packet i) a) b = 0 := by
    rw [Fin.sum_univ_castSucc]
    simpa only [w,Fin.lastCases_last,Fin.lastCases_castSucc,Function.comp_apply,
      packet_cast,packet_end,mul_assoc,row,Finset.mul_sum] using
      row_eq q t ((solves_iff _ _).mp h).2.2 b i
  rcases equal_weights (q ∘ packet i) w hn hh with e|⟨he,hw⟩
  · left
    exact ⟨by simpa [w] using e (Fin.last k),fun j => (mul_eq_zero.mp (show
      ((d:ℝ)+1) * t (x i j) = 0 by simpa [w] using e j.castSucc)).resolve_left (by positivity)⟩
  right
  refine ⟨by simpa [w] using hw (Fin.last k),?_,he⟩
  intro j
  exact pos_of_mul_pos_right (show 0 < ((d:ℝ)+1) * t (x i j) by simpa [w] using hw j.castSucc)
    (by positivity)

lemma rainbow {q : Painting d k} {t : Coeff (Index d k)} (h : solves (cloud center q) t) :
    (∀ i : Free d k, 0 < t i) ∧ ∀ i : Fin (d+1), Function.Bijective (q ∘ packet i) := by
  have hm : 0 < t none := by
    refine (h.1 none).lt_of_ne fun hz => ?_
    have ht : t = 0 := by
      funext i
      rcases i with _|⟨a,b⟩
      · exact hz.symm
      exact ((packet_mass h a).resolve_right (fun e => e.1.ne hz)).2 b
    have := ((solves_iff _ _).mp h).2.1
    simp [ht] at this
  have hh i := (packet_mass h i).resolve_left (fun e => hm.ne' e.1)
  refine ⟨?_,fun i => (hh i).2.2⟩
  rintro (_|⟨i,j⟩)
  · exact hm
  exact (hh i).2.1 j

lemma center_generic : Generic (center : Config d k) :=
  fun _ => calibrate (fun _ ht => (rainbow ht).1)

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]
variable {d k p : ℕ}

def plain (d k : ℕ) : Painting d k
  | none => Fin.last k
  | some (_,j) => j.castSucc

def coeff (d k : ℕ) : Coeff (Index d k)
  | none => 1 / ((k:ℝ)+1)
  | some _ => 1 / (((k:ℝ)+1)*((d:ℝ)+1))

lemma example_sol (d k : ℕ) : solves (cloud center (plain d k)) (coeff d k) := by
  rw [solves_iff]
  refine ⟨?_,?_,?_⟩
  · rintro (_|i) <;> simp [coeff] <;> positivity
  · rw [Fintype.sum_option]
    simp [coeff,Index]
    field_simp
    <;> ring
  have he (b : Fin k) (i : Fin (d+1)) :
      row (plain d k) (coeff d k) b i = 1 / (((k:ℝ)+1)*((d:ℝ)+1)) := by
    simp [row,x,coeff,plain,mul_ite]
  funext ⟨a,b⟩
  induction a using Fin.lastCases with
  | last =>
    rw [center_end]
    simp [he,coeff,plain]
    field_simp
    <;> ring
  | cast j => rw [center_coord,he,he,sub_self]; rfl

def bunch (k : ℕ) (i : Fin (d+1)) := (List.finRange k).map (x i)

def bins (d k : ℕ) := (List.finRange (d+1)).map (bunch k)

@[simp] lemma bins_set {l : List (Free d k)} : l ∈ bins d k ↔ ∃ i, bunch k i = l := by
  simp [bins]

@[simp] lemma bunch_mem {l : Free d k} {i : Fin (d+1)} :
    l ∈ bunch k i ↔ ∃ j, x i j = l := by simp [bunch]

lemma in_bins {l : Free d k} : l ∈ (bins d k).flatten ↔ l ≠ none := by
  rcases l with _|⟨i,j⟩ <;> simp [List.mem_flatten,bunch_mem,x,bins,bunch]

lemma layout (d k : ℕ) : Layout none (bins d k) k := by
  constructor
  · rw [List.nodup_cons,List.nodup_flatten]
    refine ⟨by rw [in_bins]; simp,?_,?_⟩
    · intro l hl
      obtain ⟨i,rfl⟩ := bins_set.mp hl
      exact (List.nodup_finRange k).map (show Function.Injective (x i (k := k)) by
        intro a b; simp [x])
    rw [bins,List.pairwise_map]
    apply (List.nodup_finRange _).imp
    intro i j hij z hi hj
    obtain ⟨a,rfl⟩ := bunch_mem.mp hi
    obtain ⟨b,h⟩ := bunch_mem.mp hj
    simp [x] at h
    exact hij h.1.symm
  · intro i; rw [List.mem_cons,in_bins]; exact em _
  intro l hl
  obtain ⟨i,rfl⟩ := bins_set.mp hl
  simp [bunch]

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]
variable {d k p : ℕ}

lemma solves_perm (v : Vectors (Index d k)) (e : Equiv.Perm (Free d k)) (t : Coeff (Index d k)) :
    solves (v ∘ e) (t ∘ e) ↔ solves v t := by
  rw [solves_iff,solves_iff,show ∑ i, (t ∘ e) i = ∑ i, t i from Equiv.sum_comp e t,Tver.lin_apply,Tver.lin_apply]
  have he : ∑ i, (t ∘ e) i • (v ∘ e) i = ∑ i, t i • v i :=
    Equiv.sum_comp e (fun i => t i • v i)
  rw [he]
  exact and_congr_left' ⟨fun h i => by simpa using h (e.symm i),fun h i => h (e i)⟩


lemma wt_flip (v : Vectors (Index d k)) {u w : Free d k} (h : u ≠ w) :
    wt (v ∘ Equiv.swap u w) = -(wt v : R) := by
  let e := Equiv.swap u w
  have hf : feasible (v ∘ e) ↔ feasible v := by
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨t ∘ e.symm,(solves_perm v e _).mp (by simpa [Function.comp_assoc] using ht)⟩
    · rintro ⟨t,ht⟩
      exact ⟨_,(solves_perm v e _).mpr ht⟩
  have he : aug (v ∘ e) = (aug v).submatrix id e := by
    ext i j
    cases i <;> rfl
  change wt (v ∘ e) = -(wt v : R)
  unfold wt
  rw [he,Matrix.det_permute',hf]
  split <;> simp [e,Equiv.Perm.sign_swap h,chi_neg]

lemma principal (E : G ≃ Col k) (hE : E 0 = Fin.last k) (d : ℕ) :
    Principal none (bins d k) (value (R := R) E center) := by
  constructor
  · intro q hq hn l hl
    obtain ⟨i,rfl⟩ := bins_set.mp hl
    have hf : feasible (cloud center (color E q)) := by
      by_contra hu; simp [value,wt,hu] at hn
    obtain ⟨t,ht⟩ := hf
    have hh := ((rainbow ht).2 i).1
    have hi : Function.Injective (q ∘ x (k := k) i) := by
      intro j m h
      have he : j.castSucc = m.castSucc := hh (by simpa [color] using congrArg E h)
      exact Fin.castSucc_injective _ he
    constructor
    · rw [bunch,List.map_map]
      exact (List.nodup_finRange k).map hi
    intro b hb
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
    obtain ⟨j,rfl⟩ := bunch_mem.mp hu
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro hz
    exact Fin.castSucc_ne_last j (hh (by simp [color,hz,in_fixed.mp hq]))
  · intro q u w hne ht
    obtain ⟨l,hl,h1,h2⟩ := ht
    obtain ⟨i,rfl⟩ := bins_set.mp hl
    obtain ⟨j,rfl⟩ := bunch_mem.mp h1
    obtain ⟨b,rfl⟩ := bunch_mem.mp h2
    have same : (center : Config d k) (x i j) = center (x i b) := rfl
    have eq (u : Free d k) : center (Equiv.swap (x i j) (x i b) u) = center u := by
      by_cases he : u = x i j
      · rw [he,Equiv.swap_apply_left,same]
      by_cases he' : u = x i b
      · rw [he',Equiv.swap_apply_right,same]
      rw [Equiv.swap_apply_of_ne_of_ne he he']
    unfold value
    rw [← wt_flip _ hne]
    congr 1
    funext u
    simp [cloud,color,eq]
  let q : Tint d k G := E.symm ∘ plain d k
  have he : color E q = plain d k := by funext i; simp [q,color]
  refine ⟨q,in_fixed.mpr (by simp [q,plain,← hE]),?_⟩
  rw [value,he,wt,if_pos (show feasible _ from ⟨_,example_sol d k⟩)]
  rcases chi_alt (center_generic _ _ (example_sol d k)).1 with he|he <;> simp [he]

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]
variable {d k p : ℕ}

def fromFree (hk : 0 < k) (P : Config d k) (i : Labels d k) :=
  P ((positions d hk).symm i)

def active (E : G ≃ Col k) (P : Config d k) : Finset (Tint d k G) :=
  (fixed none).filter (fun q => feasible (cloud P (color E q)))

lemma count (hk : 0 < k) (E : G ≃ Col k) (hE : E 0 = Fin.last k) (P : Config d k) :
    (active E P).card ≤ k.factorial * Tver.countT (k+1) (fromFree hk P) := by
  let b : Base d k := P ∘ some
  have hp : space b (P none) = P := by funext i; cases i <;> rfl
  have he : fromFree hk P = assembly hk b (P none) := by
    funext i; rw [fromFree,assembly_eq,hp]
  rw [he]
  apply le_trans _ (count_bound b (P none) hk)
  let f : Tint d k G → Paint d k := fun q i => E (q (some i))
  have hr {q : Tint d k G} (hq : q ∈ active E P) : q none = 0 := in_fixed.mp (mem_filter.mp hq).1
  apply card_le_card_of_injOn f
  · intro q hq
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have hu : coloring (f q) = color E q := by
      funext i
      cases i with
      | none => simp [color,coloring,hr hq,hE]
      | some i => rfl
    rw [lifted,hp,hu]
    exact (mem_filter.mp hq).2
  intro q hq r hr' heq
  funext i
  cases i with
  | none => rw [hr hq,hr hr']
  | some i => exact E.injective (congrFun heq i)

def half (d k : ℕ) := (k*(d+1)+1)/2

lemma pack_card (d k : ℕ) : Fintype.card (Free d k) / 2 = half d k := by
  simp [Free,Index,half,mul_comm]

lemma generic_bound [Fact p.Prime] [CharP R p] [Nontrivial R]
    {o : OrderSign G} {B : G → G → R} (hr : Regular p o B)
    {A : Finset G} (ha : Generates A)
    (hk : 0 < k) (E : G ≃ Col k) (hE : E 0 = Fin.last k) (P : Config d k) (hp : Generic P) :
    (k+1) ^ half d k ≤ A.card ^ half d k * k.factorial * Tver.countT (k+1) (fromFree hk P) := by
  have hg : Fintype.card G = k+1 := (Fintype.card_congr E).trans (Fintype.card_fin _)
  have hd : Layout none (bins d k) (Fintype.card G - 1) := by rw [hg,Nat.add_sub_cancel]; exact layout _ _
  have hl : (bins d k).flatten ≠ [] := by
    have hh := (in_bins (l := (some (0,⟨0,hk⟩) : Free d k))).mpr (by simp)
    intro e; simp [e] at hh
  have hu : ∀ q ∈ fixed (none : Free d k), value (R := R) E P q ≠ 0 → q ∈ active E P := by
    intro q hq he
    exact mem_filter.mpr ⟨hq,by by_contra hh; simp [value,wt,hh] at he⟩
  have hx := abstract_bound hr hd hl (principal E hE d) (law E hr.period hp)
    (fun _ hw hi => transport E hr.period hp center_generic hw hi none) _ hu ha
  rw [pack_card,hg] at hx
  rw [mul_assoc]
  exact hx.trans (Nat.mul_le_mul_left _ (count hk E hE P))

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV

variable {G R : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]
variable {d k p : ℕ}

lemma all_bound [Fact p.Prime] [CharP R p] [Nontrivial R]
    {o : OrderSign G} {B : G → G → R} (hr : Regular p o B)
    {A : Finset G} (ha : Generates A)
    (hk : 0 < k) (E : G ≃ Col k) (hE : E 0 = Fin.last k) (P : Labels d k → Tver.Pt d) :
    (k+1) ^ half d k ≤ A.card ^ half d k * k.factorial * Tver.countT (k+1) P := by
  by_contra! he
  let m := Tver.countT (k+1) P + 1
  have hd : Dense {P : Config d k | Generic P} := dense_general
  have hm {Q : Config d k} (hq : Generic Q) :
      m ≤ Tver.countT (k+1) (fromFree hk Q) := by
    by_contra! hn
    apply he.not_ge
    exact (generic_bound hr ha hk E hE Q hq).trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ hn))
  have hc : Continuous (fromFree (d := d) hk) :=
    continuous_pi fun i => continuous_apply _
  have hu : m ≤ Tver.countT (k+1) (fromFree hk (P ∘ positions d hk)) :=
    ((Tver.closed_count d (k+1) m).preimage hc).closure_subset
      (closure_mono (show {Q : Config d k | Generic Q} ⊆
        fromFree hk ⁻¹' {Q | m ≤ Tver.countT (k+1) Q} from fun _ h => hm h)
        (hd (P ∘ positions d hk)))
  have h0 : fromFree hk (P ∘ positions d hk) = P := by
    funext i; simp [fromFree]
  rw [h0] at hu
  exact Nat.not_succ_le_self _ hu

lemma from_system [Fact p.Prime] {a : ℕ} (s : FrameData p a)
    (hs : p^a = k+1) (hk : 0 < k) (P : Labels d k → Tver.Pt d) :
    (k+1) ^ half d k ≤ (a+1) ^ half d k * k.factorial * Tver.countT (k+1) P := by
  letI := s.group
  letI := s.ft
  letI := s.de
  letI := s.ring
  letI := s.ch
  letI := s.nt
  let e : s.G ≃ Col k := Fintype.equivOfCardEq ((s.size.trans hs).trans (Fintype.card_fin _).symm)
  let E := e.trans (Equiv.swap (e 0) (Fin.last k))
  have hE : E 0 = Fin.last k := Equiv.swap_apply_left _ _
  exact (all_bound s.reg s.gen hk E hE P).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left s.small _)))

end VH
end

open Finset
open scoped Classical
noncomputable section
namespace VH
open Filter SignedTV


def exponent (d r : ℕ) := ((r-1)*(d+1)+1)/2

lemma main (d p a : ℕ) (_ : 1 ≤ d) (hp : Nat.Prime p) (ha : 1 ≤ a)
    (P : Tver.Labels d (p^a) → Tver.Pt d) :
    (p^a) ^ exponent d (p^a) ≤ (a+1) ^ exponent d (p^a) *
      (p^a-1).factorial * Tver.countT (p^a) P := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have he : 1 < p^a := one_lt_pow₀ hp.one_lt (by omega)
  generalize hs : p^a = r at *
  cases r with
  | zero => omega
  | succ k =>
    simp only [exponent,Nat.add_sub_cancel]
    exact from_system (system p a) hs (by omega) P

lemma prime (d p : ℕ) (hd : 1 ≤ d) (hp : Nat.Prime p) :
    ∀ P : Tver.Labels d p → Tver.Pt d,
      p ^ exponent d p ≤ 2 ^ exponent d p * (p-1).factorial * Tver.countT p P := by
  have h := main d p 1 hd hp le_rfl
  rw [pow_one] at h
  exact h

lemma minimum_bound (d p a : ℕ) (hd : 1 ≤ d) (hp : Nat.Prime p) (ha : 1 ≤ a) :
    (p^a) ^ exponent d (p^a) ≤ (a+1) ^ exponent d (p^a) *
      (p^a-1).factorial * Tver.minimum d (p^a) := by
  have hm : {m : ℕ | ∃ P : Tver.Labels d (p^a) → Tver.Pt d, Tver.countT (p^a) P = m}.Nonempty :=
    ⟨_,0,rfl⟩
  obtain ⟨P,he⟩ := Nat.sInf_mem hm
  rw [Tver.minimum,← he]
  exact main d p a hd hp ha P

lemma numbers : 4 ≤ Tver.minimum 4 3 ∧ 2 ≤ Tver.minimum 4 4 ∧
    64 ≤ Tver.minimum 3 5 ∧ 110 ≤ Tver.minimum 2 7 := by
  have a := minimum_bound 4 3 1 (by decide) (by decide) (by decide)
  have b := minimum_bound 4 2 2 (by decide) (by decide) (by decide)
  have c := minimum_bound 3 5 1 (by decide) (by decide) (by decide)
  have d := minimum_bound 2 7 1 (by decide) (by decide) (by decide)
  norm_num [exponent,Nat.factorial] at a b c d
  omega

end VH
end


theorem Conjectures.SierksmaTverberg.VucicZivaljevicHellLowerBounds : (by
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  let TverbergMin : (ℕ → ℕ → ℕ) :=
    fun d r =>
      sInf {m : ℕ | ∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), TverbergCount d r P = m}
  exact
    (∀ (d p α : ℕ), 1 ≤ d → Nat.Prime p → 1 ≤ α →
      ∀ P : Fin ((p ^ α - 1) * (d + 1) + 1) → (Fin d → ℝ),
        (p ^ α) ^ (((p ^ α - 1) * (d + 1) + 1) / 2) ≤
          (α + 1) ^ (((p ^ α - 1) * (d + 1) + 1) / 2) *
          (p ^ α - 1).factorial * TverbergCount d (p ^ α) P) ∧
    (∀ (d p : ℕ), 1 ≤ d → Nat.Prime p →
      ∀ P : Fin ((p - 1) * (d + 1) + 1) → (Fin d → ℝ),
        p ^ (((p - 1) * (d + 1) + 1) / 2) ≤
          2 ^ (((p - 1) * (d + 1) + 1) / 2) *
          (p - 1).factorial * TverbergCount d p P) ∧
    (∀ (d p α : ℕ), 1 ≤ d → Nat.Prime p → 1 ≤ α →
      (p ^ α) ^ (((p ^ α - 1) * (d + 1) + 1) / 2) ≤
        (α + 1) ^ (((p ^ α - 1) * (d + 1) + 1) / 2) *
        (p ^ α - 1).factorial * TverbergMin d (p ^ α)) ∧
    (4 ≤ TverbergMin 4 3 ∧ 2 ≤ TverbergMin 4 4 ∧
      64 ≤ TverbergMin 3 5 ∧ 110 ≤ TverbergMin 2 7)) := by
  exact ⟨VH.main, VH.prime, VH.minimum_bound, VH.numbers⟩
